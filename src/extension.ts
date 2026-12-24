// EliteSyncopations (with Joplin Sync support): a Joplin sync folder's notes as files and folders of the Explorer, at
// joplin://<sync folder, base32>/<notebook>/<title>.md. Part 1 reads and writes Joplin's format (independently: Joplin's
// code is AGPL); part 2 shows it in VS Code. Nothing decrypted is written to disk, except by an export.
import * as vscode from 'vscode';
import * as fs from 'fs';
import { promises as fsp } from 'fs';
import type { FileHandle } from 'fs/promises';
import * as path from 'path';
import * as crypto from 'crypto';
import * as os from 'os';
import * as childProcess from 'child_process';
import * as zlib from 'zlib';
import * as http from 'http';
import type { AddressInfo } from 'net';
import { promisify } from 'util';
import { once } from 'events';
import { isUtf8 } from 'buffer';
import { Worker } from 'worker_threads';
import { base32 } from 'rfc4648';
// Loaded when first used (VS Code loads this extension for every Markdown preview).
const lib = { sjcl: () => require('sjcl'), picomatch: () => require('picomatch') as typeof import('picomatch'), dmp: () => new (require('diff-match-patch') as typeof import('diff-match-patch'))() };

export const TYPE_NOTE = 1, TYPE_FOLDER = 2, TYPE_RESOURCE = 4, TYPE_TAG = 5, TYPE_NOTE_TAG = 6, TYPE_REVISION = 13;
const SHOWN = [TYPE_NOTE, TYPE_FOLDER, TYPE_RESOURCE, TYPE_TAG, TYPE_NOTE_TAG]; // (others, such as revisions, are read only when asked for)
export const TRASH_DIR = '🗑 Trash', CONFLICTS_DIR = '⚠ Conflicts', TAGS_DIR = '# Tags';
const VIRTUAL_ORDER = [CONFLICTS_DIR, TAGS_DIR, TRASH_DIR];
export const CLIP = '📎\uFE0E'; // (\uFE0E: a plain symbol; Windows 11 draws the emoji as Clippy)
const PIN = '📌\uFE0E', PIN_TAG = 'pinned';
const LONG = 1 << 20, BIG = 8 << 20; // a long text, in characters; a big file, in bytes: read block by block
const MINUTE = 60_000, DAY = 86_400_000, LOCK_TTL = 3 * MINUTE; // (as Joplin's)

// ---------------------------------------------------------------- Helpers

const why = (e: unknown) => (e as Error)?.message ?? String(e);
/** A message ending as a sentence, as every one shown does. */
const sentence = (text: string) => text.replace(/([^.?!…])$/, '$1.');
const codeOf = (e: unknown) => (e as NodeJS.ErrnoException)?.code ?? '';
const quiet = <T>(p: Thenable<T>) => Promise.resolve(p).catch(() => undefined);
type Progress = (done: number, total: number) => void;
/** VS Code's turn: its extensions all share this thread, so long work stops now and then. */
const pause = () => new Promise(resolve => setImmediate(resolve));
const sleep = (ms: number) => new Promise(resolve => setTimeout(resolve, ms));
/** Runs `f` on a long text in parts of ~4M characters, with a pause between: cut after whitespace, so no word, emoji or ID is split. */
async function inParts(t: string, f: (part: string) => void) {
	for (let a = 0, ws = /\s/g; a < t.length; await pause()) {
		ws.lastIndex = a + (1 << 22);
		const b = ws.lastIndex < t.length && ws.exec(t) ? ws.lastIndex : t.length;
		f(t.substring(a, b)); a = b;
	}
}
/** Runs `fn` on each item, at most `limit` at once. A failure is thrown once those under way have finished. */
export async function mapLimit<T>(items: T[], limit: number, fn: (item: T) => Promise<unknown>) {
	let next = 0, failed: { e: unknown } | undefined;
	await Promise.all(Array.from({ length: Math.min(limit, items.length) }, async () => { while (!failed && next < items.length) await fn(items[next++]).catch(e => { failed ??= { e }; }); }));
	if (failed) throw failed.e;
}
/** Runs what it's given one at a time, in order. */
function serial() {
	let last: Promise<unknown> = Promise.resolve();
	return <T>(fn: () => Promise<T>): Promise<T> => { const run = last.then(fn); last = run.then(() => undefined, () => undefined); return run; }; // (only its end is kept, not its result, often a note)
}
const listIn = <K, V>(m: Map<K, V[]>, k: K) => { let l = m.get(k); if (!l) m.set(k, l = []); return l; };
const setIn = <K, V>(m: Map<K, Set<V>>, k: K) => { let l = m.get(k); if (!l) m.set(k, l = new Set()); return l; };

/** Joplin's item ids: 32 hexadecimal characters. Checked before an id is ever used in a file name. */
export const isId = (id: unknown): id is string => typeof id === 'string' && /^[0-9a-f]{32}$/.test(id);
export const newId = () => crypto.randomBytes(16).toString('hex');
function fileOf(id: string) {
	if (!isId(id)) throw new Error(`Invalid item id: ${String(id).substring(0, 40)}`);
	return `${id}.md`;
}
const idOf = (file: string) => file.substring(0, 32);
/** The notes and attachments a text links to (":/id"). */
const linkedIds = (text: string) => [...new Set([...text.matchAll(/:\/([0-9a-f]{32})/g)].map(m => m[1]))];
const iso = (t: number) => (t ? new Date(t).toISOString() : '');
/** An independent copy of a string: engines keep the whole decrypted item in memory for any part taken from it. Short ones are copies already. */
const own = (s: string) => (s.length < 13 ? s : (` ${s}`).slice(1));
const escapeRegex = (s: string) => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');

type Stamp = { mtimeMs: number; size: number };
const sameFile = (a?: Stamp, b?: Stamp) => !!a && !!b && a.mtimeMs === b.mtimeMs && a.size === b.size;
const statOf = (p: string) => quiet(fsp.stat(p));
const isGone = (e: unknown) => codeOf(e) === 'ENOENT';
/** A folder's entries; none if it isn't there. */
const listDir = (dir: string) => fsp.readdir(dir).catch(e => { if (isGone(e)) return [] as string[]; throw e; });
const itemFiles = async (folder: string) => (await fsp.readdir(folder)).filter(f => /^[0-9a-f]{32}\.md$/.test(f));
const deflate = promisify(zlib.deflateRaw), inflate = promisify(zlib.inflateRaw), pbkdf2 = promisify(crypto.pbkdf2);
const hkdf = (secret: string | Buffer, salt: Buffer, purpose: string) => Buffer.from(crypto.hkdfSync('sha256', secret, salt, purpose, 32));
// For thousands of small files, about a third lighter than fs.promises' FileHandle.
const fd = { open: promisify(fs.open), stat: promisify(fs.fstat), read: promisify(fs.read), close: promisify(fs.close), statPath: promisify(fs.stat) };
async function withFile<T>(file: string, fn: (h: number) => Promise<T>): Promise<T> {
	const h = await fd.open(file, 'r');
	try { return await fn(h); } finally { await fd.close(h); }
}
/** Reads parts of an open file as text (a character per byte: encrypted data is ASCII), up to 4 MB ahead. */
function fileReader(h: number, size: number) {
	let win = Buffer.alloc(0), from = 0, len = 0;
	return async (pos: number, n: number) => {
		if (pos < from || pos + n > from + len) {
			if (win.length < n || !win.length) win = Buffer.allocUnsafe(Math.max(n, Math.min(size, 1 << 22)));
			from = pos; len = (await fd.read(h, win, 0, win.length, pos)).bytesRead;
		}
		return win.toString('latin1', pos - from, Math.min(pos - from + n, len));
	};
}

/** Makes a folder in one that must exist: never the sync folder itself, which, for an unplugged drive, would be made on this computer's disk. */
async function mkdirIn(dir: string) {
	await fsp.mkdir(dir).catch(e => {
		if (isGone(e)) throw new Error(`${path.dirname(dir)} isn't there: is its drive connected?`);
		if (codeOf(e) !== 'EEXIST') throw e;
	});
}
/** Writes `target` all at once or not at all: into `tmp` (forced to disk, then its date), swapped in; `tmp` removed on failure. */
async function writeAtomic(tmp: string, target: string, write: (fh: FileHandle) => Promise<unknown>, o: { mtime?: Date; mode?: number } = {}) {
	await mkdirIn(path.dirname(tmp));
	try {
		const fh = await fsp.open(tmp, 'w', o.mode);
		try { await write(fh); await fh.sync(); } finally { await fh.close(); }
		if (o.mtime) await fsp.utimes(tmp, new Date(), o.mtime);
		for (let i = 0; ; i++) { // (on Windows it fails while an antivirus or a cloud drive's app has the file open)
			try { return await fsp.rename(tmp, target); } catch (e) { if (i >= 20 || !['EPERM', 'EBUSY', 'EACCES'].includes(codeOf(e))) throw e; }
			await sleep(25 + i * 10);
		}
	} catch (e) { await quiet(fsp.rm(tmp, { force: true })); throw e; }
}
/** This window's temporary file for a sync folder's file, in Joplin's own temp folder (see cleanTemp). */
const tempIn = (folder: string, name: string, ext: string) => path.join(folder, 'temp', `${name}.${process.pid}.${ext}`);
const blobIn = (folder: string, id: string) => path.join(folder, '.resource', id);

// ================================================================ Encryption
// "JED", 2-hex version, 6-hex metadata length, metadata (2-hex method, 32-hex master key ID), then chunks: 6-hex length, data.
// Methods 8 (keys), 9 (files), 10 (text): AES-256-GCM, its key made by PBKDF2-SHA512 from the master key's text and the
// chunk's salt; a chunk is JSON {salt, iv, ct}, the tag at the end of ct. 1–7: older SJCL blobs.

type Keys = Map<string, string>; // master key id -> decrypted key text
export interface MasterKeyInfo { id: string; encryption_method: number | string; content: string; checksum?: string; enabled?: number }
/** A sync folder's info.json (format 3): encryption on or off, its keys, and the sharing key (ppk), encrypted with the password. */
interface Info { version?: number; e2ee?: { value?: boolean }; activeMasterKeyId?: { value?: string }; masterKeys?: MasterKeyInfo[]; ppk?: { value?: { privateKey?: { ciphertext: string; encryptionMethod?: number } } | null; updatedTime?: number } }
async function readInfo(folder: string): Promise<{ text: string; info: Info }> {
	const text = await fsp.readFile(path.join(folder, 'info.json'), 'utf8').catch(() => { throw new Error(`No info.json in ${folder}: not a Joplin sync folder.`); });
	let info: Info | undefined;
	try { info = JSON.parse(text); } catch { /* below */ }
	if (!info || typeof info !== 'object' || (info.masterKeys !== undefined && !Array.isArray(info.masterKeys))) throw new Error(`The info.json in ${folder} is damaged: it can't be read.`);
	if (info.version !== 3) throw new Error(`Sync format ${info.version}; only version 3 is supported.`);
	return { text, info };
}
export class LockedError extends Error { public constructor() { super('This note is locked with a separate password in Joplin'); } }
const SJCL = new Set([1, 2, 3, 4, 5, 7]);

/** AES-256-GCM, its 16-byte tag after the data: everything encrypted here (Joplin's items and keys, the cache, passkeys). */
function gcmSeal(key: Buffer, iv: Buffer, data: Buffer) {
	const c = crypto.createCipheriv('aes-256-gcm', key, iv, { authTagLength: 16 });
	return Buffer.concat([c.update(data), c.final(), c.getAuthTag()]);
}
function gcmOpen(key: Buffer, iv: Buffer, data: Buffer) {
	if (data.length < 16) throw new Error('Encrypted data is too short');
	const d = crypto.createDecipheriv('aes-256-gcm', key, iv, { authTagLength: 16 });
	d.setAuthTag(data.subarray(data.length - 16));
	return Buffer.concat([d.update(data.subarray(0, data.length - 16)), d.final()]);
}
/** Joplin's encrypted block: JSON {salt, iv, ct}, its key made from a password and the salt (PBKDF2-SHA512): 220,000 rounds for a master key, 3 for a chunk of an item (those done directly: faster than through Node's thread pool). */
const KEY_ROUNDS = 220000, CHUNK_ROUNDS = 3;
const blockKey = (password: string, salt: Buffer, rounds: number) => (rounds === CHUNK_ROUNDS ? crypto.pbkdf2Sync(password, salt, rounds, 32, 'sha512') : pbkdf2(password, salt, rounds, 32, 'sha512'));
const gcmBlob = (key: Buffer, salt: Buffer, data: Buffer, iv = crypto.randomBytes(12)) => JSON.stringify({ salt: salt.toString('base64'), iv: iv.toString('base64'), ct: gcmSeal(key, iv, data).toString('base64') });
const gcmDecrypt = async (password: string, blob: { salt: string; iv: string; ct: string }, rounds: number) =>
	gcmOpen(await blockKey(password, Buffer.from(blob.salt, 'base64'), rounds), Buffer.from(blob.iv, 'base64'), Buffer.from(blob.ct, 'base64'));

function sjclDecrypt(key: string, text: string): string {
	let iter: unknown;
	try { iter = JSON.parse(text).iter; } catch { /* reported below */ }
	if (iter !== undefined && !(Number(iter) <= 100000)) throw new Error('Decryption failed: unexpected key-stretching count'); // (Joplin uses 101 to 10,000; a huge one would freeze VS Code)
	try { return lib.sjcl().decrypt(key, text); } catch (e) { throw new Error(`Decryption failed: ${why(e)}`); }
}

/** Decrypts one master key with the master password; returns the key's text. */
export async function decryptMasterKey(mk: MasterKeyInfo, password: string): Promise<string> {
	const method = Number(mk.encryption_method);
	if (method === 8) return (await gcmDecrypt(password, JSON.parse(mk.content), KEY_ROUNDS)).toString('hex');
	if (!SJCL.has(method)) throw new Error(`Unsupported master key encryption method: ${method}`);
	const plain = sjclDecrypt(password, mk.content);
	if (method === 2 && mk.checksum && crypto.createHash('sha256').update(plain, 'utf8').digest('hex') !== mk.checksum) throw new Error('Master key checksum mismatch');
	return plain;
}

const DAMAGED = 'Damaged: the encrypted data can\'t be read (cut short or altered).'; // whatever failed within
/** The length of encrypted data's metadata, from its first 11 characters. */
function jedLength(head: string) {
	if (head.startsWith('JLD')) throw new LockedError();
	if (!head.startsWith('JED') || parseInt(head.substring(3, 5), 16) !== 1) throw new Error('Data is not in Joplin\'s encrypted format');
	const n = parseInt(head.substring(5, 11), 16);
	if (!n) throw new Error(DAMAGED);
	return n;
}
/** The metadata: method (2 hex) and master key ID, whose key must be unlocked. */
function jedKey(md: string, keys: Keys) {
	const id = md.substring(2, 34), key = keys.get(id);
	if (!key) throw new Error(isId(id) ? `Master key ${id} is not unlocked` : DAMAGED);
	return { method: parseInt(md.substring(0, 2), 16), key };
}

/** Decrypts Joplin's encrypted text of `length` characters, read part by part. An attachment's blocks come as base64. */
async function decryptChunks(read: (pos: number, n: number) => string | Promise<string>, length: number, keys: Keys, onChunk: (plain: string) => void) {
	const mdSize = jedLength(await read(0, 11)), { method, key } = jedKey(await read(11, mdSize), keys);
	for (let pos = 11 + mdSize, n = 0; pos < length;) {
		const len = parseInt(await read(pos, 6), 16);
		if (isNaN(len) || pos + 6 + len > length) throw new Error(DAMAGED);
		if (len) onChunk(await decryptBlock(method, key, await read(pos + 6, len)));
		pos += 6 + len;
		if (++n % 32 === 0) await pause();
	}
}
async function decryptText(read: Parameters<typeof decryptChunks>[0], length: number, keys: Keys) {
	const parts: string[] = [];
	await decryptChunks(read, length, keys, p => parts.push(p));
	return parts.join('');
}
export const decryptString = (text: string, keys: Keys) => decryptText((pos, n) => text.substring(pos, pos + n), text.length, keys);

async function decryptBlock(method: number, key: string, block: string): Promise<string> {
	const gcm = method === 9 || method === 10; // (8 is for master keys only: 220,000 rounds a block)
	if (!gcm && !SJCL.has(method)) throw new Error(Number.isNaN(method) ? DAMAGED : `Unsupported encryption method: ${method}`);
	try {
		if (gcm) return (await gcmDecrypt(key, JSON.parse(block), CHUNK_ROUNDS)).toString(method === 10 ? 'utf16le' : 'base64');
		const out = sjclDecrypt(key, block);
		return method === 5 || method === 7 ? unescape(out) : out;
	} catch { throw new Error(DAMAGED); }
}

/** An encrypted attachment's data, decrypted block by block from its file into place, given the size Joplin recorded (no second copy). */
const decryptBlob = (file: string, keys: Keys, sizeHint: number) => withFile(file, async h => {
	const { size } = await fd.stat(h), out = Buffer.allocUnsafe(Math.max(0, Math.min(sizeHint, size))), more: Buffer[] = [];
	let filled = 0;
	await decryptChunks(fileReader(h, size), size, keys, b64 => {
		const part = Buffer.from(b64, 'base64');
		if (!more.length && filled + part.length <= out.length) filled += part.copy(out, filled); else more.push(part); // (bigger than recorded: kept apart)
	});
	return more.length ? Buffer.concat([out.subarray(0, filled), ...more]) : out.subarray(0, filled);
});

const isEncrypted = (item: Item) => getProp(item, 'encryption_applied') === '1';
/** An item file, through an open handle: its outer properties, and its text (decrypted) when asked. A big one is read block by block, for memory. */
async function openItem(h: number, size: number, keys: Keys): Promise<{ outer: Item; text: () => Promise<string> }> {
	if (size > BIG) { // (the encrypted text is one line among the properties)
		const at = fileReader(h, size), head = await at(0, 1 << 16), tail = await at(size - (1 << 16), 1 << 16), m = /(?:^|\n)encryption_cipher_text: *(?=JED)/.exec(head), nl = tail.indexOf('\n');
		const from = m ? m.index + m[0].length : 0, to = size - tail.length + nl - (tail[nl - 1] === '\r' ? 1 : 0);
		const outer = m && nl >= 0 && to > from ? parseItem(Buffer.from(head.substring(0, from) + tail.substring(nl), 'latin1').toString()) : undefined;
		if (outer && isEncrypted(outer)) return { outer, text: () => decryptText((p, n) => at(from + p, Math.min(n, to - from - p)), to - from, keys) };
	} // (otherwise, or not in that form: read whole)
	const buf = Buffer.allocUnsafe(size), content = buf.toString('utf8', 0, (await fd.read(h, buf, 0, size, 0)).bytesRead), outer = parseItem(content), cipher = getProp(outer, 'encryption_cipher_text') ?? '';
	return { outer, text: async () => (isEncrypted(outer) ? decryptString(cipher, keys) : content) };
}

/** Encrypts as Joplin's apps do: a header, then chunks, each AES-256-GCM with a key from the master key and its own salt. */
function* encryptChunks(keyText: string, keyId: string, method: number, count: number, chunk: (i: number) => Buffer): Generator<string> {
	const md = `${method.toString(16).padStart(2, '0')}${keyId}`;
	yield `JED01${md.length.toString(16).padStart(6, '0')}${md}`;
	for (let i = 0; i < count; i++) {
		const salt = crypto.randomBytes(32), block = gcmBlob(blockKey(keyText, salt, CHUNK_ROUNDS) as Buffer, salt, chunk(i));
		yield block.length.toString(16).padStart(6, '0') + block;
	}
}
/** Text: method StringV1, 65,536 characters per chunk. */
const stringChunks = (keyText: string, keyId: string, plain: string) => encryptChunks(keyText, keyId, 10, Math.ceil(plain.length / 65536), i => Buffer.from(plain.substring(i * 65536, (i + 1) * 65536), 'utf16le'));
export const encryptString = (keyText: string, keyId: string, plain: string) => [...stringChunks(keyText, keyId, plain)].join('');
/** An attachment's data: method FileV1, 65,535 bytes per chunk (a multiple of 3, so the chunks' base64 joins cleanly). */
const BLOB_CHUNK = 65535;

// ================================================================ Items
// An item's text: title, blank line, body (notes), blank line, then "key: value" lines.

export interface Item { title?: string; body?: string; props: [string, string][] }

/** Parses an item, keeping property order and the stored (escaped) values. */
export function parseItem(content: string): Item {
	// Properties are the last lines, up to a blank one, read from the end (the text before isn't split into lines).
	const props: [string, string][] = [];
	let end = content.length, blank = -1;
	for (;;) {
		const start = end ? content.lastIndexOf('\n', end - 1) + 1 : 0, line = content.substring(start, end).trim();
		if (line === '') { blank = start; break; }
		const p = line.indexOf(':');
		if (p < 0) throw new Error('Not a Joplin item (a line that isn\'t a property where they should be).'); // (its text isn't quoted: in a folder without encryption it may be a note's)
		const val = line.substring(p + 1).trim();
		props.push([line.substring(0, p).trim(), val.length * 2 < content.length ? own(val) : val]); // (not copied when it's nearly all of the text)
		if (!start) break;
		end = start - 1;
	}
	props.reverse();
	if (blank <= 0) return { props };
	const first = content.indexOf('\n'), second = content.indexOf('\n', first + 1);
	// (The body isn't copied: it is nearly all of the text, which it may keep, rather than be a copy of it.)
	return { title: own(content.substring(0, first)), body: second < 0 || second + 2 > blank ? '' : content.substring(second + 1, blank - 1), props };
}

export function serializeItem(r: Item): string {
	const parts: string[] = [];
	if (r.title !== undefined) parts.push(r.title.replace(/[\r\n]+/g, ' '));
	if (r.body) parts.push(r.body);
	parts.push(r.props.map(([k, v]) => `${k}: ${v}`).join('\n'));
	return parts.join('\n\n');
}

const getProp = (r: Item, k: string) => r.props.find(p => p[0] === k)?.[1];
function setProp(r: Item, k: string, v: string) {
	const p = r.props.find(x => x[0] === k);
	if (p) p[1] = v; else r.props.splice(Math.max(0, r.props.findIndex(x => x[0] === 'type_')), 0, [k, v]);
}
const propsOf = (r: Item): Record<string, string> => Object.fromEntries(r.props);
/** Joplin's escaping of line breaks in titles and properties, and its reverse (exactly as Joplin does). */
export const escapeProp = (v: string) => v.replace(/\\n/g, '\\\\n').replace(/\\r/g, '\\\\r').replace(/\n/g, '\\n').replace(/\r/g, '\\r');
const UNESCAPE: [RegExp, string][] = [[/\\n/g, '\n'], [/\\r/g, '\r'], [/\\\n/g, '\\n'], [/\\\r/g, '\\r']];
const unescapeProp = (v: string) => UNESCAPE.reduce((s, [re, to]) => s.replace(re, to), v);
/** A revision's title_diff or body_diff: Joplin writes them JSON-quoted, then escaped as any other property. */
async function diffProp(v = ''): Promise<string> {
	let s: string = v.startsWith('"') ? JSON.parse(v) : v;
	for (const [re, to] of UNESCAPE) { if (s.length > LONG) await pause(); s = s.replace(re, to); } // (each a pass over the text, which can be a long note's)
	return s;
}
const parseTime = (v: string | undefined) => (!v ? 0 : /^\d{1,15}$/.test(v) ? Number(v) : Date.parse(v) || 0); // (15 digits: within what a date can hold; a longer number is no time)

interface Dated { id: string; title: string; parentId: string; createdTime: number; updatedTime: number; deletedTime: number }
export interface Folder extends Dated { icon: string }
export interface Note extends Dated {
	body: string; isTodo: boolean; todoCompleted: boolean; todoDue: number; isConflict: boolean; isHtml: boolean; locked: boolean; order: number;
	conflictOriginalId: string; // for a conflict copy: the note it is a copy of ('' if unknown)
	sourceUrl?: string; location?: [number, number, number]; // (only if set: where it was saved from; latitude, longitude, altitude)
}
export interface Tag { id: string; title: string }
export interface Resource { id: string; title: string; mime: string; fileExtension: string; blobEncrypted: boolean; size: number }
/** What one file of the sync folder holds, once decrypted. 0: something not shown here, kept unread (k: its type). */
export type Entity = { t: 1; v: Note } | { t: 2; v: Folder } | { t: 4; v: Resource } | { t: 5; v: Tag } | { t: 6; v: { noteId: string; tagId: string; time?: number } } | { t: 0; k?: number };

/** What an item holds. `id`: its file's, which an item read is checked to carry (see innerItem). */
function toEntity(item: Item, id: string): Entity {
	const p = propsOf(item), title = unescapeProp(item.title || '');
	const dated = () => ({ id, title, parentId: p.parent_id || '', createdTime: parseTime(p.user_created_time || p.created_time), updatedTime: parseTime(p.user_updated_time || p.updated_time), deletedTime: parseTime(p.deleted_time) });
	switch (Number(p.type_)) {
	case TYPE_FOLDER: return { t: 2, v: { ...dated(), icon: p.icon || '' } };
	case TYPE_NOTE: {
		const body = item.body || '', locked = body.startsWith('JLD') || p.is_locked === '1', isConflict = p.is_conflict === '1', [lat, long, alt] = [p.latitude, p.longitude, p.altitude].map(x => Number(x) || 0);
		return { t: 1, v: {
			...dated(), body: locked ? '' : body, isTodo: p.is_todo === '1', todoCompleted: !!parseTime(p.todo_completed), todoDue: parseTime(p.todo_due), isConflict,
			isHtml: p.markup_language === '2', locked, order: Number(p.order) || 0, conflictOriginalId: isConflict && isId(p.conflict_original_id) ? p.conflict_original_id : '',
			...(p.source_url ? { sourceUrl: unescapeProp(p.source_url) } : {}), ...(lat || long ? { location: [lat, long, alt] } : {}),
		} };
	}
	case TYPE_TAG: return { t: 5, v: { id, title } };
	case TYPE_NOTE_TAG: return isId(p.tag_id) && isId(p.note_id) ? { t: 6, v: { noteId: p.note_id, tagId: p.tag_id, time: parseTime(p.created_time) } } : { t: 0 };
	case TYPE_RESOURCE: return { t: 4, v: { id, title, mime: /^[\w.+-]+\/[\w.+-]+$/.test(p.mime || '') ? p.mime : 'application/octet-stream', fileExtension: p.file_extension || '', blobEncrypted: p.encryption_blob_encrypted === '1', size: Number(p.size) || 0 } };
	default: return { t: 0, k: Number(p.type_) || undefined };
	}
}

// ================================================================ The vault: reading, the notes tree

/** rank: its place in its folder. sig, of a note: a number that changes when its date or size does. Both are what VS Code's file events go by (see treeChanges). */
interface Placed { name: string; rank?: number; sig?: number; hidden?: boolean }
export interface DirEntry extends Placed { kind: 'dir'; children: Map<string, Entry>; folderId?: string; tagId?: string }
export interface NoteEntry extends Placed { kind: 'note'; noteId: string }
type Entry = DirEntry | NoteEntry;
const newDir = (name: string): DirEntry => ({ kind: 'dir', name, children: new Map() });
function lookupIn(root: DirEntry, p: string) {
	let cur: Entry | undefined = root;
	for (const part of p.split('/').filter(Boolean)) cur = cur?.kind === 'dir' ? cur.children.get(part) : undefined;
	return cur;
}

/** The same choices as Joplin's View → Sort notes by / Sort notebooks by. */
export interface SortOptions {
	notesField: 'updated' | 'created' | 'title' | 'custom'; notesReverse: boolean; uncompletedTodosOnTop: boolean; showCompletedTodos: boolean;
	notebooksField: 'title' | 'lastNoteUpdated'; notebooksReverse: boolean; tagsField: 'title' | 'noteCount'; tagsReverse: boolean;
}
export const DEFAULT_SORT: SortOptions = {
	notesField: 'updated', notesReverse: true, uncompletedTodosOnTop: true, showCompletedTodos: true,
	notebooksField: 'title', notebooksReverse: false, tagsField: 'title', tagsReverse: false,
};

let intlCollator: Intl.Collator | undefined; // (made when first needed: it loads the language data, ~20 ms)
const compareText = (a: string, b: string) => (intlCollator ??= new Intl.Collator(undefined, { numeric: true, sensitivity: 'base' })).compare(a, b);
const byId = (a: { id: string }, b: { id: string }) => (a.id < b.id ? -1 : 1);
const byTitle = <T extends { title: string; id: string }>(a: T, b: T) => compareText(a.title, b.title) || byId(a, b);
/** A note shown in its notebook: not in the Trash, not a conflicting version. */
const inNotebook = (n: Note) => !n.deletedTime && !n.isConflict;
const noteExt = (html: boolean) => (html ? '.html' : '.md');
const customOrder = (a: Note, b: Note) => (b.order - a.order) || (b.createdTime - a.createdTime); // (highest first, as Joplin)
// The Explorer sorts only by name or date: each entry's date encodes its place in Joplin's order, plus a small part that
// changes with the note, so VS Code notices edits.
const MTIME_BASE = 3_000_000_000_000, MTIME_STEP = 1_000_000;
const CACHE_MAGIC = 'JVC5'; // (change it with the cache's format)

function safeName(title: string, fallback: string) {
	if (title && title.length <= 150 && title.isWellFormed() && !/[\r\n\t/\\]|^\s|\s$|^\.\.?$/.test(title)) return title; // (most: nothing to change)
	const t = (title || '').replace(/[\r\n\t]+/g, ' ').replace(/\//g, '∕').replace(/\\/g, '⧵').trim().substring(0, 150).toWellFormed(); // (no half of a character, left by the cut or there before: an address with one can't be written)
	return !t || t === '.' || t === '..' ? fallback : t;
}

/** An item as read or written; `item`: what saving it again needs, kept for long notes and the last ones written (so they aren't decrypted again). */
type Known = Stamp & { e: Entity; item?: Item };
type Unsaved = { note: Note; body: string };
type CacheExtra = [string | undefined, [string, string][]] | null; // (an item's title and properties as stored)

export class Vault {
	public folders = new Map<string, Folder>();
	public notes = new Map<string, Note>();
	public tags = new Map<string, Tag>();
	public resources = new Map<string, Resource>();
	public noteTags = new Map<string, Set<string>>(); // tag id -> note ids
	public noteTagIds = new Map<string, string>(); // "noteId tagId" -> note-tag item id
	private tagsByNote = new Map<string, Set<string>>();
	private lastNoteUpdated = new Map<string, number>();
	public errors: string[] = [];
	public root = newDir('');
	public notePaths = new Map<string, string>();
	public folderPaths = new Map<string, string>();
	public sort: SortOptions = { ...DEFAULT_SORT };
	/** Notes pinned to the top of their notebooks: those with Joplin's tag "pinned" (so on every device), with when (their order). */
	public pinned = new Map<string, number>();
	/** How many files the last load() had to read and decrypt. */
	public lastReadCount = 0;
	public written = new Map<string, Note>(); // the notes as in the sync folder (without drafts)
	/** Note texts saved in the editor but not yet written to the sync folder, shown instead of the written ones. */
	public drafts = new Map<string, { body: string }>();
	/** Drafts whose note was deleted elsewhere before they could be written: saved as conflict copies (see refresh). */
	public orphans: Unsaved[] = [];
	/** Unsaved edits found in the encrypted cache (VS Code closed before they could be written): see restoreUnsaved. */
	private restored: Unsaved[] = [];
	public get unsaved() { return this.drafts.size + this.orphans.length; }
	/** Changes whenever notes do (a rebuild, or an unsaved edit): for caches of what's derived from them. */
	public version = 0;

	private keys: Keys = new Map();
	private activeKeyId = '';
	private itemCache = new Map<string, Known>(); // by file name
	private recent = new Set<string>(); // files whose `item` is kept (see Known), the last written last
	/** Whether an item changed since the last rebuild. */
	private stale = true;
	/** Which note each revision file is about (so a note's history decrypts only its own revisions the next time). */
	private revisionIndex = new Map<string, Stamp & { noteId: string }>();
	/** Changes on every lock: work started before it must not put decrypted data back. */
	private generation = 0;
	private loading = serial();

	public constructor(public readonly folder: string) {}

	/** Whether new and changed items are written encrypted (as Joplin does while its encryption is on). */
	public encrypting = true;
	public get unlocked() { return this.keys.size > 0; }
	/** A sync folder without encryption keys: nothing to unlock with a password or passkey. */
	public get plain() { return this.unlocked && !this.activeKeyId; }

	private readInfo = async () => (await readInfo(this.folder)).info;

	/** Decrypts the master keys with the password (in parallel). Throws if none can be decrypted. */
	public async unlock(password: string) {
		const info = await this.readInfo();
		const masterKeys = info.masterKeys ?? [];
		if (!masterKeys.length) throw new Error('No encryption keys (is encryption on in Joplin?).');
		const keys = new Map<string, string>();
		// A key made with an old, different password stays undecrypted: notes encrypted with it stay unreadable.
		await Promise.all(masterKeys.map(async mk => { try { keys.set(mk.id, await decryptMasterKey(mk, password)); } catch { /* see above */ } }));
		if (!keys.size) throw new Error('Wrong master password.');
		this.setKeys(keys, info);
	}

	/** Opens a sync folder that Joplin syncs without encryption (no keys); false if it has keys. */
	public async unlockPlain(): Promise<boolean> {
		const info = await this.readInfo();
		if (info.e2ee?.value !== false || info.masterKeys?.length) return false;
		this.setKeys(new Map([['', '']]), info);
		this.activeKeyId = '';
		return true;
	}

	/** Unlocks with master keys decrypted earlier (sealed by a passkey); false if the folder's active key isn't among them. */
	public async unlockWithKeys(saved: Record<string, string>): Promise<boolean> {
		const info = await this.readInfo();
		const ids = new Set((info.masterKeys ?? []).map(k => k.id));
		const keys = new Map(Object.entries(saved).filter(([id]) => ids.has(id))), active = info.activeMasterKeyId?.value;
		if (!keys.size || (active && !keys.has(active))) return false;
		this.setKeys(keys, info);
		return true;
	}

	/** Before each write: follows Joplin's encryption switch (read again from info.json). A plain folder that became encrypted must be unlocked again. */
	public async followInfo() {
		this.encrypting = (await this.readInfo()).e2ee?.value !== false;
		if (this.encrypting && this.plain) throw new LockedVaultError('Encryption was turned on in Joplin: run "Unlock with Password" to keep saving.');
	}

	public exportKeys(): Record<string, string> { return Object.fromEntries(this.keys); }

	private setKeys(keys: Map<string, string>, info: Info) {
		this.keys = keys;
		this.encrypting = info.e2ee?.value !== false;
		const active = info.activeMasterKeyId?.value;
		this.activeKeyId = active && keys.has(active) ? active : [...keys.keys()][0];
	}

	/** What writing needs: the active encryption key. */
	public writeKey(): { keyId: string; keyText: string } {
		this.mustBeOpen();
		return { keyId: this.activeKeyId, keyText: this.keys.get(this.activeKeyId)! };
	}
	private mustBeOpen(generation = this.generation) { if (!this.unlocked || generation !== this.generation) throw new Error('Vault is locked'); }

	public lock() {
		this.generation++;
		for (const m of [this.keys, this.itemCache, this.folders, this.notes, this.tags, this.resources, this.noteTags, this.noteTagIds,
			this.notePaths, this.folderPaths, this.drafts, this.tagsByNote, this.written, this.revisionIndex, this.pinned, this.recent]) m.clear();
		this.root = newDir('');
		this.orphans = []; this.restored = []; this.errors = [];
	}

	// ---- Encrypted cache: the decrypted items, so that the next unlock reads only notes changed since. Compressed, encrypted
	// with a key from the master key: a header line, then per item [file, date, size, entity, title and properties, 1 if its text is apart].

	private cacheHeader = () => CACHE_MAGIC + this.activeKeyId.padEnd(32, '0').substring(0, 32);
	private cacheKey = (salt: Buffer) => hkdf(this.keys.get(this.activeKeyId)!, salt, 'elite-syncopations cache v1');
	private seal(data: Buffer) { const salt = crypto.randomBytes(16), iv = crypto.randomBytes(12); return Buffer.concat([Buffer.from(this.cacheHeader(), 'latin1'), salt, iv, gcmSeal(this.cacheKey(salt), iv, data)]); }
	private unseal(data: Buffer) {
		if (data.subarray(0, 36).toString('latin1') !== this.cacheHeader()) throw new Error('another key');
		return gcmOpen(this.cacheKey(data.subarray(36, 52)), data.subarray(52, 64), data.subarray(64));
	}
	/** A long note's file beside the cache: named by its item file and that file's date and size, so kept while the note is unchanged. */
	private apartFile = (cacheFile: string, file: string, c: Stamp) => `${cacheFile}.${idOf(file)}.${Math.round(c.mtimeMs)}.${c.size}`;

	/** Fills the item cache from a file written by saveCache(); false for a missing or invalid one. */
	public async loadCache(cacheFile: string): Promise<boolean> {
		try {
			const z = zlib.createInflateRaw({ chunkSize: 1 << 16 }).setEncoding('utf8'), apart: [string, CacheExtra][] = [];
			z.end(this.unseal(await fsp.readFile(cacheFile)));
			let head: { folder?: string; unsaved?: Unsaved[] } | undefined, pieces: string[] = [];
			const itemOf = (e: Entity, x: CacheExtra): Item | undefined => (x && e.t === 1 ? { title: x[0], body: e.v.body, props: x[1] } : undefined);
			const take = () => {
				const line = JSON.parse(pieces.join(''));
				pieces = [];
				if (!head) { head = line; return head!.folder === path.resolve(this.folder); }
				const [file, mtimeMs, size, e, x, isApart] = line as [string, number, number, Entity, CacheExtra, 1?];
				if (isApart) apart.push([file, x]);
				this.itemCache.set(file, { mtimeMs, size, e, item: isApart ? undefined : itemOf(e, x) });
				return true;
			};
			for await (const chunk of z as AsyncIterable<string>) { // (a long line is joined once)
				let from = 0;
				for (let at = chunk.indexOf('\n'); at >= 0; from = at + 1, at = chunk.indexOf('\n', from)) {
					pieces.push(chunk.substring(from, at));
					if (!take()) return false;
				}
				pieces.push(chunk.substring(from));
			}
			if (!take()) return false;
			for (const [file, x] of apart) {
				const c = this.itemCache.get(file)!, body = await quiet(fsp.readFile(this.apartFile(cacheFile, file, c)).then(d => inflate(this.unseal(d))));
				if (body && c.e.t === 1) { c.e.v.body = body.toString('utf8'); c.item = itemOf(c.e, x); } else this.itemCache.delete(file); // (gone or damaged: read again from the sync folder)
			}
			this.restored = head!.unsaved ?? [];
			return true;
		} catch { return false; }
	}

	/** Writes the decrypted items to an encrypted cache file. */
	public async saveCache(cacheFile: string) {
		if (!this.unlocked) return;
		// Compressed item by item as it is written (never all the text as one string), pausing now and then for VS Code.
		const generation = this.generation, z = zlib.createDeflateRaw({ level: 6 }), parts: Buffer[] = [], ended = once(z, 'end'), dir = path.dirname(cacheFile);
		const write = (file: string, data: Buffer) => writeAtomic(`${file}.${process.pid}.${crypto.randomBytes(4).toString('hex')}.tmp`, file, fh => fh.writeFile(data), { mode: 0o600 }); // (two saves at once: each its own)
		z.on('data', (b: Buffer) => parts.push(b));
		const unsaved = [...[...this.drafts].map(([id, d]) => ({ note: this.written.get(id), body: d.body })).filter(u => u.note), ...this.orphans];
		z.write(JSON.stringify({ folder: path.resolve(this.folder), unsaved }));
		let batch = '';
		const flush = async () => { // (false: locked meanwhile, so stopped)
			if (!z.write(batch)) await once(z, 'drain'); else await pause();
			batch = '';
			return generation === this.generation || (z.destroy(), false);
		};
		const kept = new Set<string>(); // (long notes' files still used)
		await fsp.mkdir(dir, { recursive: true });
		for (const [file, { mtimeMs, size, e, item }] of [...this.itemCache]) {
			const body = e.t === 1 ? e.v.body : '', x: CacheExtra = item?.body === body ? [item.title, item.props] : null;
			let line: unknown[] = [file, mtimeMs, size, e, x];
			if (e.t === 1 && body.length > LONG) { // its text in a file of its own, written only when the note changes
				const apart = this.apartFile(cacheFile, file, { mtimeMs, size });
				kept.add(path.basename(apart));
				if (!await statOf(apart)) { const data = await deflate(Buffer.from(body, 'utf8'), { level: 3 }); if (generation !== this.generation) return z.destroy(); await write(apart, this.seal(data)); } // (level 3: 2.5 times faster, 4% larger)
				line = [file, mtimeMs, size, { ...e, v: { ...e.v, body: '' } }, x, 1];
			}
			batch += `\n${JSON.stringify(line)}`;
			if (batch.length >= 65536 && !await flush()) return;
		}
		if (batch && !await flush()) return;
		z.end();
		await ended;
		if (generation !== this.generation) return;
		await write(cacheFile, this.seal(Buffer.concat(parts)));
		for (const f of await fsp.readdir(dir)) if (f.startsWith(`${path.basename(cacheFile)}.`) && /\.\d+\.\d+$/.test(f) && !kept.has(f)) await fsp.rm(path.join(dir, f), { force: true });
	}

	// ---- Reading

	/** An item file (any kind): its outer properties, and its full text as Joplin wrote it, decrypted, unless `want` refuses them. */
	public itemFile(file: string, want = (_outer: Item) => true): Promise<{ outer: Item; text?: string }> {
		return withFile(path.join(this.folder, file), async h => { const r = await openItem(h, (await fd.stat(h)).size, this.keys); return { outer: r.outer, text: want(r.outer) ? await r.text() : undefined }; });
	}

	/** Reads an item through one open file: its date and size are those of the text read (and it costs no separate stat). */
	private async loadItem(file: string) {
		const generation = this.generation;
		const known = await withFile(path.join(this.folder, file), async (h): Promise<Known> => {
			const { mtimeMs, size } = await fd.stat(h), unread = (k: number): Known => ({ mtimeMs, size, e: { t: 0, k } });
			if (size > MAX_ITEM) throw new Error(`${megabytes(size)}: too large for an item (not read)`);
			if (size > LONG) { // of a kind not shown (e.g. a long note's revision), by its last line: the rest isn't read
				const k = Number(/\ntype_: (\d+)\s*$/.exec(await fileReader(h, 256)(size - 256, 256))?.[1]);
				if (k && !SHOWN.includes(k)) return unread(k);
			}
			const r = await openItem(h, size, this.keys), id = idOf(file), type = Number(getProp(wholeItem(r.outer, id), 'type_'));
			if (isEncrypted(r.outer) && !SHOWN.includes(type)) return unread(type);
			const item = innerItem(r.outer, await r.text(), id), e = toEntity(item, id);
			return { mtimeMs, size, e, item: e.t === 1 && !e.v.locked && e.v.body.length > LONG ? item : undefined };
		});
		if (generation === this.generation) this.itemCache.set(file, known); // (else locked meanwhile: kept nowhere)
	}

	/** Reads the sync folder (files changed since last read; with `only`, just those and new ones) and rebuilds. Returns changed notes. */
	public load(onProgress?: Progress, only?: Set<string>): Promise<Set<string>> { return this.loading(() => this.loadNow(onProgress, only)); }

	private async loadNow(onProgress?: Progress, only?: Set<string>): Promise<Set<string>> {
		this.mustBeOpen();
		const generation = this.generation;
		await this.readInfo();
		const files = await itemFiles(this.folder), present = new Set(files), had = this.itemCache.size, errors: string[] = [];
		for (const f of [...this.itemCache.keys()]) if (!present.has(f)) this.itemCache.delete(f);
		let done = 0, read = 0;
		const check = only ? files.filter(f => only.has(f) || !this.itemCache.has(f)) : files;
		await mapLimit(check, 32, async file => {
			if (generation !== this.generation) return; // locked meanwhile: the rest isn't read
			try {
				const c = this.itemCache.get(file);
				if (!c || !sameFile(c, await fd.statPath(path.join(this.folder, file)))) { read++; await this.loadItem(file); } // (an item not seen before: just read)
			} catch (e) { if (!isGone(e)) errors.push(`${file}: ${why(e)}`); } // (deleted meanwhile: gone)
			onProgress?.(++done, check.length);
		});
		this.mustBeOpen(generation); // locked while reading: keep nothing
		this.lastReadCount = read;
		const checked = new Set(check); // (an item read again, e.g. one that couldn't be read: its earlier report goes)
		this.errors = [...this.errors.filter(x => !checked.has(x.substring(0, 35)) && present.has(x.substring(0, 35))), ...errors];
		if (read || had !== this.itemCache.size) this.stale = true;
		return this.stale ? this.rebuild() : new Set();
	}

	/** Rebuilds notes, notebooks, tags and the tree from the decrypted items. Returns the notes changed in the sync folder. */
	public rebuild(): Set<string> {
		const folders = new Map<string, Folder>(), notes = new Map<string, Note>(), tags = new Map<string, Tag>(), resources = new Map<string, Resource>();
		const noteTags = new Map<string, Set<string>>(), noteTagIds = new Map<string, string>(), tagsByNote = new Map<string, Set<string>>();
		for (const [file, { e }] of this.itemCache) {
			if (e.t === 1) notes.set(e.v.id, e.v);
			else if (e.t === 2) folders.set(e.v.id, e.v);
			else if (e.t === 4) resources.set(e.v.id, e.v);
			else if (e.t === 5) tags.set(e.v.id, e.v);
			else if (e.t === 6) {
				const { noteId, tagId } = e.v;
				setIn(noteTags, tagId).add(noteId); setIn(tagsByNote, noteId).add(tagId);
				noteTagIds.set(`${noteId} ${tagId}`, idOf(file));
			}
		}
		const changed = new Set<string>(), before = this.written;
		for (const [id, n] of notes) if (before.get(id) !== n) changed.add(id);
		for (const id of before.keys()) if (!notes.has(id)) changed.add(id);
		this.written = new Map(notes);
		// Unwritten text replaces the written one, in a copy (the cached item stays as in the sync folder).
		for (const [id, d] of this.drafts) {
			const n = notes.get(id);
			if (n) notes.set(id, { ...n, body: d.body });
			else { const old = before.get(id); if (old) this.orphans.push({ note: old, body: d.body }); this.drafts.delete(id); }
		}
		Object.assign(this, { folders, notes, tags, resources, noteTags, noteTagIds, tagsByNote });
		this.buildTree();
		this.stale = false;
		return changed;
	}

	/** After loading: unsaved edits from the cache become drafts again (returned, to be written), or orphans if their note changed since. */
	public restoreUnsaved(): string[] {
		const ids: string[] = [];
		for (const u of this.restored.splice(0)) {
			const cur = this.written.get(u.note.id);
			if (cur?.body === u.body || this.drafts.has(u.note.id)) continue;
			if (cur?.updatedTime === u.note.updatedTime) { this.setDraft(cur.id, u.body); ids.push(cur.id); } else this.orphans.push(u);
		}
		return ids;
	}

	/** Shows `body` as the note's text until it is written (see drafts). */
	public setDraft(noteId: string, body: string) {
		const n = this.written.get(noteId);
		if (!n) return;
		this.drafts.set(noteId, { body });
		this.version++;
		this.notes.set(noteId, { ...n, body: this.drafts.get(noteId)!.body }); // the note keeps its place (and date) until written
	}

	public knownStat(id: string): Known | undefined { return this.itemCache.get(`${id}.md`); }

	/** Records an item just written (so it isn't read again), or removed. */
	public recordWrite(id: string, known?: Known) {
		const file = fileOf(id);
		this.recent.delete(file);
		if (known) { this.itemCache.set(file, known); this.recent.add(file); } else this.itemCache.delete(file);
		if (this.recent.size > 20) { const [oldest] = this.recent, old = this.itemCache.get(oldest); this.recent.delete(oldest); if (old) old.item = undefined; }
		this.stale = true;
	}

	public setSort(sort: SortOptions) {
		this.sort = { ...sort };
		if (this.unlocked) this.buildTree();
	}

	// ---- The tree: notebooks as folders, notes as files, then Conflicts, Tags (a folder per tag) and the Trash.

	private buildTree() {
		const notePaths = new Map<string, string>(), folderPaths = new Map<string, string>(), dirFor = new Map<string, DirEntry>();
		const add = <T extends Entry>(dir: DirEntry, base: string, id: string, ext: string, entry: T): T => {
			entry.name = base + ext;
			if (dir.children.has(entry.name) && dir.children.has(entry.name = `${base} (${id.substring(0, 6)})${ext}`)) entry.name = `${base} (${id})${ext}`; // (the whole ID if its start is taken too: never two notes in one place)
			dir.children.set(entry.name, entry);
			return entry;
		};
		const noteIn = (d: DirEntry, n: Note) => add(d, safeName(n.title, 'Untitled'), n.id, noteExt(n.isHtml), { kind: 'note', name: '', noteId: n.id });
		const trash = newDir(TRASH_DIR), conflicts = newDir(CONFLICTS_DIR), tags = newDir(TAGS_DIR), root = newDir('');
		for (const d of [conflicts, tags, trash]) root.children.set(d.name, d); // (first, so a notebook of the same name is shown beside them)
		this.pinned = new Map(); // (two devices may each make the tag; the earliest counts)
		for (const t of this.pinTags()) for (const id of this.noteTags.get(t.id) ?? []) this.pinned.set(id, Math.min(this.linkTime(id, t.id), this.pinned.get(id) ?? Infinity));

		// A deleted notebook is in the Trash; one whose parent is also deleted stays inside it, as Joplin shows it.
		const childrenOf = new Map<string, Folder[]>(), folders = [...this.folders.values()].sort(byTitle), place = (deleted: unknown, parentId: string) => `${deleted ? 'T' : 'L'}:${parentId}`;
		for (const f of folders) {
			const parent = this.folders.get(f.parentId);
			listIn(childrenOf, place(f.deletedTime, parent && !!parent.deletedTime === !!f.deletedTime ? f.parentId : '')).push(f);
		}
		const addFolder = (d: DirEntry, dirPath: string, f: Folder, depth: number) => {
			if (depth > 50 || dirFor.has(f.id)) return; // (against cycles)
			const entry = add(d, safeName(f.title, 'Untitled notebook'), f.id, '', { ...newDir(''), folderId: f.id }), p = `${dirPath}/${entry.name}`;
			folderPaths.set(f.id, p); dirFor.set(f.id, entry);
			for (const c of childrenOf.get(place(f.deletedTime, f.id)) ?? []) addFolder(entry, p, c, depth + 1);
		};
		const addTop = (f: Folder) => addFolder(f.deletedTime ? trash : root, f.deletedTime ? `/${TRASH_DIR}` : '', f, 0);
		[...childrenOf.get(place(0, '')) ?? [], ...childrenOf.get(place(1, '')) ?? []].forEach(addTop);
		folders.forEach(addTop); // in a loop of parents: shown at the top

		// Tags: folders of the same notes again (their own path stays in notePaths), also tags without notes, so one can be dropped on.
		const withNotes = this.sortedTags(), listed = new Set(withNotes), tagDirs = new Map<string, DirEntry>();
		for (const t of [...withNotes, ...[...this.tags.values()].filter(t => !listed.has(t)).sort(byTitle)]) tagDirs.set(t.id, add(tags, safeName(t.title, 'Untitled tag'), t.id, '', { ...newDir(''), tagId: t.id }));
		for (const n of [...this.notes.values()].sort(byId)) { // (by ID: same-named notes get the same suffix each time, in every folder; applySort orders)
			const parent = !!this.folders.get(n.parentId)?.deletedTime === !!n.deletedTime ? dirFor.get(n.parentId) : undefined;
			const [d, p] = n.isConflict && !n.deletedTime ? [conflicts, `/${CONFLICTS_DIR}`] : parent ? [parent, folderPaths.get(n.parentId)!] : n.deletedTime ? [trash, `/${TRASH_DIR}`] : [root, ''];
			notePaths.set(n.id, `${p}/${noteIn(d, n).name}`);
			if (!n.deletedTime && !this.hides(n)) for (const t of this.tagsByNote.get(n.id) ?? []) { const tag = tagDirs.get(t); if (tag) noteIn(tag, n); }
		}
		if (!conflicts.children.size) root.children.delete(CONFLICTS_DIR);
		this.applySort(root);
		Object.assign(this, { root, notePaths, folderPaths });
		this.version++;
	}

	/** When a note was given a tag (its note-tag item's time): the order of pins. */
	public linkTime(noteId: string, tagId: string) { const e = this.knownStat(this.noteTagIds.get(`${noteId} ${tagId}`) ?? '')?.e; return e?.t === 6 ? e.v.time ?? 0 : 0; }
	public pinTags = () => [...this.tags.values()].filter(t => t.title.toLowerCase() === PIN_TAG);
	/** The pinned notes of a notebook, in their order. */
	public pinsIn = (folderId: string) => [...this.pinned.keys()].map(id => this.notes.get(id)!).filter(n => n?.parentId === folderId && inNotebook(n)).sort(this.compareNotes).map(n => n.id);

	public compareNotes = (a: Note, b: Note): number => {
		const o = this.sort, pa = this.pinned.get(a.id) ?? Infinity, pb = this.pinned.get(b.id) ?? Infinity; // pinned first, whatever the order, in the order pinned
		if (pa !== pb) return pa < pb ? -1 : 1;
		if (pa !== Infinity) return byId(a, b);
		if (o.uncompletedTodosOnTop) { const d = (a.isTodo && !a.todoCompleted ? 0 : 1) - (b.isTodo && !b.todoCompleted ? 0 : 1); if (d) return d; }
		let c = o.notesField === 'title' ? compareText(a.title, b.title) : o.notesField === 'created' ? a.createdTime - b.createdTime
			: o.notesField === 'custom' ? customOrder(a, b) : a.updatedTime - b.updatedTime;
		if (o.notesReverse && o.notesField !== 'custom') c = -c; // (custom order has no reverse in Joplin)
		return c || compareText(a.title, b.title) || byId(a, b);
	};

	public compareFolders = (a: Folder, b: Folder): number => {
		const c = this.sort.notebooksField === 'lastNoteUpdated' ? (this.lastNoteUpdated.get(b.id) || 0) - (this.lastNoteUpdated.get(a.id) || 0) : compareText(a.title, b.title);
		return (this.sort.notebooksReverse ? -c : c) || byId(a, b);
	};

	/** The tags of notes not in the Trash, in the order set. */
	public sortedTags(): Tag[] {
		const counts = new Map([...this.tags.values()].map(t => [t, [...this.noteTags.get(t.id) ?? []].filter(id => this.notes.get(id)?.deletedTime === 0).length]));
		return [...counts.keys()].filter(t => counts.get(t)).sort((a, b) => {
			const c = this.sort.tagsField === 'noteCount' ? counts.get(b)! - counts.get(a)! : compareText(a.title, b.title);
			return (this.sort.tagsReverse ? -c : c) || compareText(a.title, b.title);
		});
	}

	/** A completed to-do, while those are hidden. */
	private hides = (n: Note) => !this.sort.showCompletedTodos && n.isTodo && n.todoCompleted;

	public tagsOfNote(noteId: string): Tag[] {
		return [...this.tagsByNote.get(noteId) ?? []].map(id => this.tags.get(id)).filter((t): t is Tag => !!t);
	}
	public tagTitles = (noteId: string) => this.tagsOfNote(noteId).map(t => t.title).sort();

	/** Puts every folder's entries in Joplin's order (notebooks, notes, then Conflicts, Tags, Trash), and hides completed to-dos if so set. */
	private applySort(top: DirEntry) {
		if (this.sort.notebooksField === 'lastNoteUpdated') {
			// Per notebook: the update time of its most recent note, its sub-notebooks' included (at most 50 levels up).
			const m = new Map<string, number>();
			for (const n of this.notes.values()) for (let f = this.folders.get(n.parentId), i = 0; f && i < 50 && (m.get(f.id) || 0) < n.updatedTime; f = this.folders.get(f.parentId), i++) m.set(f.id, n.updatedTime);
			this.lastNoteUpdated = m;
		}
		const walk = (d: DirEntry) => { for (const e of this.sortDir(d)) if (e.kind === 'dir') walk(e); }; // (the tree is no deeper than buildTree made it)
		walk(top);
	}

	/** One folder's entries in Joplin's order, each with its rank and sig; completed to-dos hidden if so set. */
	private sortDir(d: DirEntry) {
		const entries = [...d.children.values()].sort((a, b) => {
			if (a.kind !== b.kind) return a.kind === 'dir' ? -1 : 1;
			if (a.kind === 'note') return this.compareNotes(this.notes.get(a.noteId)!, this.notes.get((b as NoteEntry).noteId)!);
			const bd = b as DirEntry, sa = a.folderId ? 0 : 1, sb = bd.folderId ? 0 : 1;
			if (sa !== sb) return sa - sb;
			return sa ? VIRTUAL_ORDER.indexOf(a.name) - VIRTUAL_ORDER.indexOf(bd.name) : this.compareFolders(this.folders.get(a.folderId!)!, this.folders.get(bd.folderId!)!);
		});
		d.children.clear();
		entries.forEach((e, i) => {
			const n = e.kind === 'note' ? this.notes.get(e.noteId)! : undefined;
			d.children.set(e.name, e);
			e.rank = i;
			if (n) { e.hidden = this.hides(n); e.sig = (n.updatedTime % 99991) * 5120 + n.body.length % 5120; } // (what mtimeOf goes by, and more of the size; small enough to be stored as an integer)
		});
		return entries;
	}

	/** The date reported to VS Code; see MTIME_BASE. */
	public mtimeOf(e: Entry): number {
		const n = e.kind === 'note' ? this.notes.get(e.noteId) : undefined;
		return MTIME_BASE - (e.rank ?? 0) * MTIME_STEP + (n ? (n.updatedTime % 99991) * 10 + (n.body.length % 10) : 0);
	}

	public lookup(p: string) { return lookupIn(this.root, p); }

	public noteText(note: Note): string {
		return note.locked ? `<!-- "${note.title}" is locked with its own password in Joplin. Unlock it in Joplin to read it. -->\n` : note.body;
	}

	// ---- Attachments

	/** Decrypts an attachment (not kept in memory). */
	public async resourceData(id: string): Promise<Buffer> {
		const res = this.resources.get(id);
		if (!res || !isId(id)) throw new Error(`Unknown attachment ${id}`);
		return res.blobEncrypted ? decryptBlob(blobIn(this.folder, id), this.keys, res.size) : fsp.readFile(blobIn(this.folder, id));
	}

	/** Removes this extension's own temporary files left in the sync folder's temp folder by a crash (over an hour old). */
	public async cleanTemp() {
		for (const f of (await listDir(path.join(this.folder, 'temp'))).filter(x => /^([0-9a-f]{32}\.\d+\.(tmp|blob)|info\.\d+\.json)$/.test(x))) {
			const full = path.join(this.folder, 'temp', f), st = await statOf(full);
			if (st && Date.now() - st.mtimeMs > 60 * MINUTE) await quiet(fsp.rm(full, { force: true }));
		}
	}

	/** A note's earlier versions, oldest first, as Joplin's desktop and mobile apps keep them: each a patch from the one before. Read only when asked. */
	public async revisionsOf(noteId: string): Promise<Revision[]> {
		const generation = this.generation, out: Revision[] = [];
		const files = [...this.itemCache].filter(([file, c]) => {
			const known = this.revisionIndex.get(file); // (known to be another note's, unchanged: skipped)
			return c.e.t === 0 && (c.e.k ?? TYPE_REVISION) === TYPE_REVISION && !(known && sameFile(known, c) && known.noteId !== noteId);
		});
		await smallThenBig(files, ([, c]) => c.size, async ([file, { mtimeMs, size }]) => {
			try {
				const { outer, text } = await this.itemFile(file, o => Number(getProp(o, 'type_')) === TYPE_REVISION);
				if (text === undefined || generation !== this.generation) return;
				const p = propsOf(innerItem(outer, text, idOf(file)));
				this.revisionIndex.set(file, { mtimeMs, size, noteId: p.item_id });
				if (p.item_id === noteId && p.item_type === String(TYPE_NOTE)) out.push({ id: p.id, parentId: p.parent_id || '', time: parseTime(p.item_updated_time), titleDiff: await diffProp(p.title_diff), bodyDiff: await diffProp(p.body_diff), size });
			} catch { /* unreadable: left out */ }
		});
		this.mustBeOpen(generation);
		return out.sort((a, b) => a.time - b.time);
	}
}
/** Reads many files several at a time, but big ones (e.g. a long note's whole text) one by one, for memory. */
async function smallThenBig<T>(files: T[], size: (f: T) => number, read: (f: T) => Promise<void>) {
	await mapLimit(files.filter(f => size(f) <= BIG), 16, read);
	await mapLimit(files.filter(f => size(f) > BIG), 1, read);
}

// ================================================================ Writing
// As Joplin's apps do: each item encrypted and written as <id>.md, dated with its update time, while holding a sync lock.

export class ConflictError extends Error { public constructor() { super('Changed on another device since it was read.'); } }
export class LockedVaultError extends Error {}

const queues = new Map<string, ReturnType<typeof serial>>(); // per sync folder: writes run one at a time

/** Runs `fn` with our lock file in place (type 1: sync, 2: exclusive; client type 1: desktop app), kept fresh as Joplin does, then removed. */
async function holdLock<T>(folder: string, type: 1 | 2, clientId: string, fn: () => Promise<T>): Promise<T> {
	const lockFile = path.join(folder, 'locks', `${type}_1_${clientId}.json`), touch = () => fsp.writeFile(lockFile, JSON.stringify({ type, clientType: 1, clientId, updatedTime: Date.now() }));
	await mkdirIn(path.dirname(lockFile));
	let touching: Promise<unknown> = Promise.resolve(), keep: NodeJS.Timeout | undefined;
	try {
		await (touching = touch()); // (inside: a lock half-written is removed too)
		keep = setInterval(() => { touching = quiet(touch()); }, LOCK_TTL / 3); // (a long job)
		return await fn();
	} finally { clearInterval(keep); await quiet(touching); await quiet(fsp.rm(lockFile, { force: true })); }
}

/** The locks Joplin apps (and this one) hold on a sync folder now. type: 1 sync, 2 exclusive; client: 1 desktop, 2 phone, 3 terminal. */
async function activeLocks(folder: string) {
	const out: { type: string; client: string; id: string }[] = [];
	for (const name of await listDir(path.join(folder, 'locks'))) {
		const m = /^([12])_(\d+)_(.+)\.json$/.exec(name), st = m && await statOf(path.join(folder, 'locks', name));
		if (m && st && Date.now() - st.mtimeMs < LOCK_TTL) out.push({ type: m[1], client: m[2], id: m[3] });
	}
	return out;
}

/** Runs `fn` holding a Joplin sync lock. Ours is written before looking for exclusive ones, which wait for sync locks to end: none can start unseen in between. */
export function withSyncLock<T>(v: Vault, clientId: string, fn: () => Promise<T>): Promise<T> {
	if (!queues.has(v.folder)) queues.set(v.folder, serial());
	return queues.get(v.folder)!(() => holdLock(v.folder, 1, clientId, async () => {
		if ((await activeLocks(v.folder)).some(l => l.type === '2')) throw new LockedVaultError('Joplin is upgrading this sync folder. Try again in a few minutes.');
		await v.followInfo();
		return fn();
	}));
}

/** Other Joplin apps syncing with this folder right now ("Joplin (phone) syncing", …). */
export const otherClients = async (folder: string, ownClientId: string) => (await activeLocks(folder)).filter(l => l.id !== ownClientId)
	.map(l => `Joplin (${({ 1: 'desktop', 2: 'phone', 3: 'terminal' } as Record<string, string>)[l.client] ?? 'app'}) ${l.type === '2' ? 'upgrading the folder' : 'syncing'}`);

/** Throws ConflictError if an item's file changed (or vanished) since it was last read here; what is known of it otherwise. */
async function checkUnchanged(v: Vault, id: string, mustExist: boolean) {
	const st = await statOf(path.join(v.folder, fileOf(id))), known = v.knownStat(id);
	if (st ? known && !sameFile(known, st) : mustExist) throw new ConflictError();
	return known;
}

/** An item read from its file, if whole (Joplin writes its type last). One cut short is reported: never shown as gone, never written over. */
function wholeItem(item: Item, id: string) {
	if (!getProp(item, 'type_') || getProp(item, 'id') !== id) throw new Error('Not a whole Joplin item (cut short, or still being written?): left as it is.');
	return item;
}

/** The item a file holds, given the file's own text (`outer`) and, if that is encrypted, the decrypted one: both checked whole, as a block of encrypted text can go missing unnoticed. The readable update time counts, as in Joplin. */
function innerItem(outer: Item, text: string, id: string): Item {
	if (!isEncrypted(wholeItem(outer, id))) return outer;
	const inner = wholeItem(parseItem(text), id);
	setProp(inner, 'updated_time', getProp(outer, 'updated_time') || getProp(inner, 'updated_time') || '');
	return inner;
}

/** An item as it is now in the sync folder, decrypted (from memory if kept there, see Known). */
async function readCurrent(v: Vault, id: string): Promise<Item> {
	const mine = (await checkUnchanged(v, id, true))?.item;
	if (mine) return { ...mine, props: mine.props.map(([k, x]) => [k, x]) };
	const r = await v.itemFile(fileOf(id));
	return innerItem(r.outer, r.text!, id);
}

// Properties kept readable on an encrypted item (links between items and times, which Joplin's sync needs).
const KEEP = new Set(['id', 'note_id', 'tag_id', 'parent_id', 'share_id', 'updated_time', 'deleted_time', 'type_', 'is_locked', 'extracted_resource_ids']);

/** Writes an item, encrypted, through Joplin's temp folder (so no half-written item is ever seen), and records it. */
export async function writeItem(v: Vault, inner: Item): Promise<Entity> {
	const id = getProp(inner, 'id')!, full = path.join(v.folder, fileOf(id));
	if (!v.encrypting) { setProp(inner, 'encryption_applied', '0'); setProp(inner, 'encryption_cipher_text', ''); }
	const plain = serializeItem(inner);
	let write = (fh: FileHandle): Promise<unknown> => fh.writeFile(plain, 'utf8');
	if (v.encrypting) {
		const { keyId, keyText } = v.writeKey(), mark = `@cipher-${crypto.randomUUID()}@`;
		const outer: Item = { props: inner.props.map(([k, val]) => [k, KEEP.has(k) ? val : '']) };
		setProp(outer, 'encryption_cipher_text', mark); // (added if the item had no such fields)
		setProp(outer, 'encryption_applied', '1');
		// Checked before it replaces anything: the text around the encrypted item must carry it whole, where Joplin reads it (a
		// mistake here would lose a note everywhere).
		const text = serializeItem(outer), check = propsOf(parseItem(text)), [head, tail, extra] = text.split(mark);
		if (check.encryption_cipher_text !== mark || check.encryption_applied !== '1' || check.id !== id || tail === undefined || extra !== undefined) throw new Error(`Item ${id} could not be encrypted correctly; nothing was written.`);
		write = async fh => { await fh.write(head); for (const block of stringChunks(keyText, keyId, plain)) await fh.write(block); await fh.write(tail); };
	}
	await writeAtomic(tempIn(v.folder, id, 'tmp'), full, write, { mtime: new Date(Date.parse(getProp(inner, 'updated_time') || '') || Date.now()) });
	const item = parseItem(plain), e = toEntity(item, id), { mtimeMs, size } = await fsp.stat(full); // (a note's body here is the note's own: kept once)
	v.recordWrite(id, { mtimeMs, size, e, item });
	return e;
}

export const MAX_ATTACHMENT = 200 * 1048576, MAX_ITEM = 500 * 1048576; // (500 MB: about the most one string can hold)
const MIME: Record<string, string> = { png: 'image/png', jpg: 'image/jpeg', jpeg: 'image/jpeg', gif: 'image/gif', webp: 'image/webp', svg: 'image/svg+xml', bmp: 'image/bmp',
	pdf: 'application/pdf', txt: 'text/plain', md: 'text/markdown', csv: 'text/csv', json: 'application/json', html: 'text/html', zip: 'application/zip',
	mp3: 'audio/mpeg', m4a: 'audio/mp4', wav: 'audio/wav', mp4: 'video/mp4', webm: 'video/webm', docx: 'application/vnd.openxmlformats-officedocument.wordprocessingml.document',
	xlsx: 'application/vnd.openxmlformats-officedocument.spreadsheetml.sheet', pptx: 'application/vnd.openxmlformats-officedocument.presentationml.presentation' };

/** Writes an attachment's data, encrypted 64 KB at a time as `piece` gives it (never all of it as text). */
const writeBlob = (v: Vault, id: string, size: number, piece: (at: number, n: number) => Buffer) => writeAtomic(tempIn(v.folder, id, 'blob'), blobIn(v.folder, id), async fh => {
	const { keyId, keyText } = v.writeKey();
	for (const part of encryptChunks(keyText, keyId, 9, Math.max(1, Math.ceil(size / BLOB_CHUNK)), i => piece(i * BLOB_CHUNK, BLOB_CHUNK))) await fh.write(part);
});

/** Adds a file as a Joplin attachment: its data in .resource, then its item. Returns its ID, for a ":/id" link. */
export async function createAttachment(v: Vault, name: string, data: Buffer): Promise<string> {
	const ext = path.extname(name).substring(1).toLowerCase().replace(/[^\w]/g, '').substring(0, 10);
	const item = newItem(TYPE_RESOURCE, name.substring(0, 200), undefined, { mime: MIME[ext] ?? 'application/octet-stream', filename: '', file_extension: ext,
		encryption_blob_encrypted: v.encrypting ? '1' : '0', size: String(data.length), share_id: '', master_key_id: '', user_data: '', blob_updated_time: String(Date.now()),
		ocr_text: '', ocr_details: '', ocr_status: '0', ocr_error: '', ocr_driver_id: '1', is_locked: '0' }); // (the fields Joplin 3.7 writes; blob_updated_time in ms)
	const id = getProp(item, 'id')!;
	await mkdirIn(path.dirname(blobIn(v.folder, id)));
	await (v.encrypting ? writeBlob(v, id, data.length, (at, n) => data.subarray(at, at + n)) : writeAtomic(tempIn(v.folder, id, 'blob'), blobIn(v.folder, id), fh => fh.writeFile(data)));
	await writeItem(v, item);
	return id;
}

async function removeItem(v: Vault, id: string) {
	await checkUnchanged(v, id, false);
	await fsp.rm(path.join(v.folder, fileOf(id)), { force: true });
	v.recordWrite(id);
}

/** A new item with the properties Joplin writes for its type. */
export function newItem(type: number, title: string | undefined, body: string | undefined, props: Record<string, string>): Item {
	const now = iso(Date.now());
	const all = { id: newId(), ...props, created_time: now, updated_time: now, user_created_time: now, user_updated_time: now, encryption_cipher_text: '', encryption_applied: '0', is_shared: '0', type_: String(type) };
	return { title: title === undefined ? undefined : escapeProp(title), body, props: Object.entries(all) };
}
const noteProps = (parentId: string, x: Record<string, string> = {}) => ({
	parent_id: parentId, is_conflict: '0', latitude: '0.00000000', longitude: '0.00000000', altitude: '0.0000', author: '', source_url: '',
	is_todo: '0', todo_due: '0', todo_completed: '0', source: 'elite-syncopations', source_application: 'elite-syncopations', application_data: '',
	order: String(Date.now()), markup_language: '1', share_id: '', conflict_original_id: '', master_key_id: '', user_data: '', deleted_time: '0',
	is_locked: '0', extracted_resource_ids: '', ...x,
});

// ---- Operations (call inside withSyncLock)

const written = async <T>(v: Vault, item: Item) => ((await writeItem(v, item)) as { v: unknown }).v as T;
const flag = (b?: boolean) => (b ? '1' : '0');

export function createNote(v: Vault, parentId: string, title: string, body: string, o: { isTodo?: boolean; html?: boolean; created?: number; updated?: number; id?: string; completed?: boolean } = {}): Promise<Note> {
	const item = newItem(TYPE_NOTE, title, body, noteProps(parentId, { is_todo: flag(o.isTodo), markup_language: o.html ? '2' : '1', todo_completed: o.completed ? String(Date.now()) : '0', ...(o.id ? { id: o.id } : {}) }));
	if (o.created) setProp(item, 'user_created_time', iso(o.created)); // (the user's dates, e.g. from an import)
	if (o.updated) setProp(item, 'user_updated_time', iso(o.updated));
	return written(v, item);
}

export const createFolder = (v: Vault, parentId: string, title: string) => written<Folder>(v, newItem(TYPE_FOLDER, title, undefined, { parent_id: parentId, share_id: '', master_key_id: '', icon: '', user_data: '', deleted_time: '0' }));

const tagNamed = (v: Vault, title: string) => [...v.tags.values()].find(t => t.title.toLowerCase() === title.toLowerCase());
/** Makes a tag with no notes yet (Joplin keeps such tags; its sidebar lists only tags with notes). */
export async function createTag(v: Vault, title: string) {
	if (tagNamed(v, title)) throw new Error('There is already a tag with that name.'); // (no title: this message is also logged, and logs are on disk)
	return written<Tag>(v, newItem(TYPE_TAG, title, undefined, { parent_id: '', user_data: '' }));
}
const addTag = (v: Vault, noteId: string, tagId: string) => writeItem(v, newItem(TYPE_NOTE_TAG, undefined, undefined, { note_id: noteId, tag_id: tagId }));
async function removeTag(v: Vault, noteId: string, tagId: string) {
	const link = v.noteTagIds.get(`${noteId} ${tagId}`);
	if (link) await removeItem(v, link);
}

/** Saves `body` as a conflict copy of a note (in Joplin's Conflicts), keeping the other device's version as the note. */
export const saveConflictCopy = (v: Vault, original: Note, body: string) => written<Note>(v, newItem(TYPE_NOTE, original.title, body,
	noteProps(original.parentId, { is_conflict: '1', conflict_original_id: original.id, is_todo: flag(original.isTodo), markup_language: original.isHtml ? '2' : '1' })));

/** Changes to a note, notebook or tag (each where it applies). icon: Joplin's icon JSON, '' for none. notConflict: an ordinary note again. */
export interface NoteChanges { title?: string; body?: string; parentId?: string; deletedTime?: number; todoCompleted?: boolean; todoDue?: number; order?: number; isTodo?: boolean; icon?: string; notConflict?: boolean }

/** Changes an item. Throws ConflictError if its file changed since it was last read here. */
export async function updateItem(v: Vault, id: string, c: NoteChanges): Promise<Entity> {
	const inner = await readCurrent(v, id), now = Date.now();
	if (inner.body?.startsWith('JLD')) throw new Error('Locked with its own password: change it in Joplin.');
	if (c.title !== undefined) inner.title = escapeProp(c.title);
	if (c.body !== undefined) inner.body = c.body;
	const set: Record<string, string | false | undefined> = {
		parent_id: c.parentId, deleted_time: c.deletedTime?.toString(), is_todo: c.isTodo !== undefined && flag(c.isTodo), todo_completed: c.todoCompleted !== undefined && (c.todoCompleted ? String(now) : '0'),
		todo_due: c.todoDue?.toString(), order: c.order?.toString(), icon: c.icon !== undefined && escapeProp(c.icon), ...(c.notConflict ? { is_conflict: '0', conflict_original_id: '' } : {}),
		updated_time: iso(now), user_updated_time: Object.keys(c).join() !== 'order' && iso(now), // (reordering keeps the user's date, as Joplin)
	};
	for (const [k, val] of Object.entries(set)) if (typeof val === 'string') setProp(inner, k, val);
	return writeItem(v, inner);
}

/** A due date as typed: "2026-12-20 14:30", "2026-12-20" (9:00), "today 18:00", "tomorrow", "+3d", "+2h", "+1w"; empty: none (0). undefined if not understood. */
export function parseDue(text: string, now = new Date()): number | undefined {
	const t = text.trim().toLowerCase(), rel = /^\+(\d+)\s*([hdw])$/.exec(t);
	if (!t) return 0;
	if (rel) return now.getTime() + +rel[1] * { h: 60 * MINUTE, d: DAY, w: 7 * DAY }[rel[2] as 'h' | 'd' | 'w'];
	const m = /^(today|tomorrow|(\d{4})-(\d{1,2})-(\d{1,2}))(?:[ t]+(\d{1,2}):(\d{2}))?$/.exec(t);
	if (!m) return undefined;
	const d = m[2] ? new Date(+m[2], +m[3] - 1, +m[4]) : new Date(now.getFullYear(), now.getMonth(), now.getDate() + (m[1] === 'tomorrow' ? 1 : 0)), h = +(m[5] ?? 9), min = +(m[6] ?? 0);
	return (m[2] && d.getMonth() !== +m[3] - 1) || h > 23 || min > 59 ? undefined : d.setHours(h, min, 0, 0); // (no 31 February, no 25:00)
}

export interface Revision { id: string; parentId: string; time: number; titleDiff: string; bodyDiff: string; size: number } // (size: its file's, in the sync folder)
/** Applies a revision's patch as Joplin does: its old text format ("@@ …") or its JSON one. */
function applyPatch(text: string, patch: string, dmp = lib.dmp()): string {
	const patches: { diffs: { 0: number; 1: string }[]; start2: number }[] = patch.startsWith('@@') ? dmp.patch_fromText(patch) : patch ? JSON.parse(patch) : [];
	// In place, the text between copied once: the library copies it all for each patch. Its fuzzy matching only if one doesn't fit.
	const out: string[] = [], part = (p: (typeof patches)[0], skip: number) => p.diffs.filter(d => d[0] !== skip).map(d => d[1]).join('');
	let from = 0, shift = 0;
	for (const p of patches) {
		const before = part(p, 1), after = part(p, -1), at = p.start2 - shift; // (start2: where it goes once the ones before are applied)
		if (at < from || text.substr(at, before.length) !== before) return dmp.patch_apply(patches as never, text)[0];
		out.push(text.substring(from, at), after);
		from = at + before.length; shift += after.length - before.length;
	}
	return out.join('') + text.substring(from);
}
type Version = { id: string; title: string; body: string };
/** A revision's title and text: its ancestors' patches (from the first, or from `known`, one already rebuilt), then its own. undefined if one is damaged. */
export function revisionText(revs: Revision[], index: number, known?: Version): Version | undefined {
	const chain = [revs[index]];
	for (let i = index - 1; i >= 0 && chain[0].parentId && chain[0].parentId !== known?.id; i--) if (revs[i].id === chain[0].parentId) chain.unshift(revs[i]);
	let { title, body } = known && chain[0].parentId === known.id ? known : { title: '', body: '' };
	try { for (const r of chain) { title = applyPatch(title, r.titleDiff); body = applyPatch(body, r.bodyDiff); } } catch { return undefined; }
	return { id: revs[index].id, title, body };
}
/** Every version, each from the one before (so every patch is applied once), oldest first, with a pause between. */
async function* versionsOf(revs: Revision[]) {
	let last: Version | undefined;
	for (const [i, r] of revs.entries()) { await pause(); yield { i, r, x: last = revisionText(revs, i, last) }; }
}

/** Text shown as itself in Markdown. */
const md = (t: string) => t.replace(/[\\`*_[\]<>#|~]/g, '\\$&');
/** A note as the log names it (the log is kept on disk: never a title). Search finds it: id:1a2b3c4d. */
const ref = (id: string) => `note ${id.substring(0, 8)}`;
/** A Joplin link to a note or an attachment. */
const joplinLink = (title: string, id: string) => `[${title.replace(/[[\]]/g, '')}](:/${id})`;
const megabytes = (n: number) => (n < 1048576 ? `${Math.ceil(n / 1024)} KB` : `${(n / 1048576).toFixed(1)} MB`);
const count = (n: number, what = '') => `${n.toLocaleString()}${what && ` ${what}${n === 1 ? '' : 's'}`}`;
const dateTime = (t?: number) => (t ? new Date(t).toLocaleString() : '—');

/** A text's statistics, as Joplin's (its Countable library), counted in parts. */
async function statistics(t: string): Promise<[string, string][]> {
	let lines = t ? 1 : 0, words = 0, pairs = 0, spaces = 0; // (pairs: two halves of one character, e.g. an emoji)
	await inParts(t, x => {
		const all = (re: RegExp) => { let n = 0; while (re.exec(x)) n++; return n; };
		lines += all(/\n/g);
		pairs += all(/[\uD800-\uDBFF][\uDC00-\uDFFF]/g);
		words += all(/[^\s'";:,.?¿\-!¡]\S*/g); // (as Countable: this punctuation dropped, then split at spaces; so, from a word's first other character to its end)
		spaces += all(/\s/g);
	});
	return [['Lines', count(lines)], ['Words', count(words)], ['Characters', count(t.length - pairs)], ['Characters excluding spaces', count(t.length - pairs - spaces)], ['Read time', `${Math.round(words / 250)} min`]];
}

/** A note's or notebook's details, as Markdown (shown read-only by "Show Info"): times, sizes, history, attachments, links. */
export async function infoText(v: Vault, id: string): Promise<string> {
	const link = (x: { id: string; title: string }) => `[${md(x.title || 'Untitled')}](:/${x.id})`, list = (head: string, items: string[]) => [`## ${head} (${items.length})`, ...items.map(x => `- ${x}`), ''];
	const table = (rows: (string[] | false | undefined)[], head = ['', '']) => [`| ${head.join(' | ')} |`, `|${'---|'.repeat(head.length)}`, ...rows.filter(r => !!r).map(r => `| ${(r as string[]).join(' | ')} |`), ''];
	const attachments = (ids: string[]) => ids.flatMap(r => { const a = v.resources.get(r); return a ? [`${link(a)} — ${a.mime}, ${megabytes(a.size)}`] : []; });
	const sizes = (notes: Note[]) => ['Size', `${count(notes.reduce((a, n) => a + n.body.length, 0))} characters; ${megabytes(notes.reduce((a, n) => a + (v.knownStat(n.id)?.size ?? 0), 0))} in the sync folder`];
	const page = (x: Dated, kind: string, p: string | undefined, rows: (string[] | false | undefined)[]) => [`# ${md(x.title || 'Untitled')}`, '', `${kind} in ${md(parentPath(p ?? '').substring(1)) || 'the top level'}, as of ${dateTime(Date.now())}`, '',
		...table([['Created', dateTime(x.createdTime)], ['Updated', dateTime(x.updatedTime)], ...rows, ['ID', `\`${id}\``]])];
	const f = v.folders.get(id), n = v.notes.get(id);
	if (n) {
		const ids = linkedIds(n.body), revs = await v.revisionsOf(id), versions: string[][] = [], url = n.sourceUrl, [lat, long, alt] = n.location ?? [];
		for await (const { r, x } of versionsOf(revs)) versions.unshift([x ? `[${dateTime(r.time)}](../../.history/${id}/${r.id})` : dateTime(r.time), x ? count(x.body.length) : 'damaged', megabytes(r.size)]); // (a link: that version beside the note as it is now)
		return [...page(n, n.isTodo ? 'To-do' : 'Note', v.notePaths.get(id), [sizes([n]), n.isTodo && ['To-do', `${n.todoCompleted ? 'done' : 'not done'}${n.todoDue ? `, due ${dateTime(n.todoDue)}` : ''}`],
			['Tags', v.tagTitles(id).map(md).join(', ') || '—'], ['URL', !url ? '—' : /^(https?|mailto):[^\s<>]*$/i.test(url) ? `[${md(url)}](<${url}>)` : md(url)],
			['Location', !n.location ? '—' : `${lat}, ${long}${alt ? `, altitude ${alt} m` : ''} ([map](https://www.openstreetmap.org/?mlat=${lat}&mlon=${long}#map=15/${lat}/${long}))`],
			['Kind', `${n.isHtml ? 'HTML' : 'Markdown'}${n.isConflict ? ', a conflicting version' : ''}${n.deletedTime ? `, in the Trash since ${dateTime(n.deletedTime)}` : ''}${n.locked ? ', locked in Joplin' : ''}`]]),
		'## Statistics', '', ...table(await statistics(n.body)),
		...list('Attachments', attachments(ids)), ...list('Links to notes', ids.flatMap(x => { const t = v.notes.get(x); return t ? [link(t)] : []; })), ...list('Linked from', backlinks(v, id).map(link)),
		`## History (${revs.length}, ${megabytes(revs.reduce((a, r) => a + r.size, 0))} in the sync folder)`, '', ...(revs.length ? table(versions, ['Version', 'Characters', 'In the sync folder']) : ['Joplin\'s desktop and mobile apps keep earlier versions.', ''])].join('\n');
	}
	if (!f) throw new Error('Choose a note or a notebook.');
	const { folders, notes } = descendants(v, id), inside = notes.map(x => v.notes.get(x)!), live = inside.filter(x => !x.deletedTime), todos = live.filter(x => x.isTodo);
	return [...page(f, 'Notebook', v.folderPaths.get(id), [['Notebooks inside', `${count(folders.length - 1)} (all levels)`],
		['Notes', `${count(live.length)} (all levels), of which ${count(todos.length, 'to-do')} (${count(todos.filter(x => x.todoCompleted).length)} done); ${count(inside.length - live.length)} more in the Trash`], sizes(live)]),
	...list('Attachments used by its notes', attachments([...new Set(live.flatMap(x => linkedIds(x.body)))]))].join('\n');
}

/** Notes that link to a note (":/id" in their text), not in the Trash; remembered until notes change (with the vault: gone when it's locked). */
const backlinkCache = new WeakMap<Vault, { key: string; notes: Note[] }>();
function backlinks(v: Vault, id: string): Note[] {
	const key = `${v.version}:${id}`, hit = backlinkCache.get(v);
	if (hit?.key === key) return hit.notes;
	const notes = [...v.notes.values()].filter(n => n.id !== id && !n.deletedTime && n.body.includes(`:/${id}`)).sort(v.compareNotes);
	backlinkCache.set(v, { key, notes });
	return notes;
}

function descendants(v: Vault, folderId: string): { folders: string[]; notes: string[] } {
	if (!v.folders.has(folderId)) return { folders: [], notes: [] }; // (gone meanwhile, e.g. deleted on another device: nothing left to do)
	const kids = new Map<string, string[]>(), set = new Set([folderId]);
	for (const f of v.folders.values()) listIn(kids, f.parentId).push(f.id);
	for (const id of set) for (const k of kids.get(id) ?? []) set.add(k); // (each notebook once, also in a loop of parents)
	return { folders: [...set], notes: [...v.notes.values()].filter(n => set.has(n.parentId)).map(n => n.id) };
}

/** Moves a note or a notebook (with everything in it) to Joplin's trash. */
export async function trash(v: Vault, id: string) {
	const deletedTime = Date.now(), { folders, notes } = v.notes.has(id) ? { folders: [], notes: [id] } : descendants(v, id);
	await mapLimit(notes.filter(n => n === id || !v.notes.get(n)!.deletedTime), 8, n => updateItem(v, n, { deletedTime })); // (8 at once: while one waits for the disk, another is encrypted)
	for (const f of folders.reverse()) if (!v.folders.get(f)!.deletedTime) await updateItem(v, f, { deletedTime });
}

/** Takes a note or notebook out of the trash (with the notebooks it is in, so it shows again, and what was deleted with it). */
export async function restore(v: Vault, id: string, newParentId?: string) {
	const item = v.notes.get(id) ?? v.folders.get(id);
	if (!item) return;
	const { folders, notes } = descendants(v, id), deletedTime = 0, together = (x?: Dated) => x!.deletedTime === item.deletedTime;
	await updateItem(v, id, { deletedTime, ...(newParentId !== undefined ? { parentId: newParentId } : {}) });
	for (const f of folders.slice(1)) if (together(v.folders.get(f))) await updateItem(v, f, { deletedTime });
	await mapLimit(notes.filter(n => together(v.notes.get(n))), 8, n => updateItem(v, n, { deletedTime }));
	for (let f = v.folders.get(newParentId ?? item.parentId), i = 0; f && i < 100; f = v.folders.get(f.parentId), i++) if (f.deletedTime) await updateItem(v, f.id, { deletedTime });
}

/** Deletes notes and notebooks for good. Of a notebook in the Trash, only what is in the Trash too: a note another device added to it is shown outside, and stays. */
export async function deletePermanently(v: Vault, ...ids: string[]) {
	const folders = new Set<string>(), notes = new Set<string>();
	for (const id of ids) {
		if (v.notes.has(id)) { notes.add(id); continue; }
		const all = descendants(v, id), goes = (x?: Dated) => !v.folders.get(id)!.deletedTime || !!x!.deletedTime;
		for (const f of all.folders) if (goes(v.folders.get(f))) folders.add(f);
		for (const n of all.notes) if (goes(v.notes.get(n))) notes.add(n);
	}
	const links = new Map<string, string[]>(); // note -> its note-tag items
	for (const [key, link] of v.noteTagIds) listIn(links, key.substring(0, 32)).push(link);
	await mapLimit([...notes], 8, async n => { for (const link of links.get(n) ?? []) await removeItem(v, link); await removeItem(v, n); });
	for (const f of folders) await removeItem(v, f);
}

/** Sets a note's tags by title, creating tags that don't exist yet. */
export async function setNoteTags(v: Vault, noteId: string, titles: string[]) {
	const wanted = new Map(titles.map(t => [t.trim().toLowerCase(), t.trim()] as [string, string]).filter(([k]) => k));
	const byName = new Map([...v.tags.values()].map(t => [t.title.toLowerCase(), t])), current = new Set(v.tagsOfNote(noteId).map(t => t.id));
	for (const [key, title] of wanted) {
		const tag = byName.get(key) ?? await createTag(v, title);
		if (!current.delete(tag.id)) await addTag(v, noteId, tag.id);
	}
	for (const tagId of current) await removeTag(v, noteId, tagId);
}

/** Moves pinned notes of one notebook among its pins: before `before`, or last. A pin's place is the time of its link to the tag. */
export async function placePins(v: Vault, ids: string[], before?: string) {
	const pins = v.pinsIn(v.notes.get(ids[0])?.parentId ?? ''), moving = pins.filter(id => ids.includes(id)), rest = pins.filter(id => !moving.includes(id)), at = before ? rest.indexOf(before) : -1;
	const order = at < 0 ? [...rest, ...moving] : [...rest.slice(0, at), ...moving, ...rest.slice(at)], base = Math.min(...pins.map(id => v.pinned.get(id)!));
	for (const [i, id] of order.entries()) for (const g of v.pinTags()) {
		const nt = v.noteTagIds.get(`${id} ${g.id}`);
		if (!nt || v.linkTime(id, g.id) === base + i) continue;
		const item = newItem(TYPE_NOTE_TAG, undefined, undefined, { id: nt, note_id: id, tag_id: g.id });
		setProp(item, 'created_time', iso(base + i)); setProp(item, 'user_created_time', iso(base + i));
		await writeItem(v, item);
	}
}

/** Deletes a tag: removes it from every note, then the tag itself. */
export async function deleteTag(v: Vault, tagId: string) {
	await mapLimit([...v.noteTagIds].filter(([key]) => key.endsWith(` ${tagId}`)), 8, ([, ntId]) => removeItem(v, ntId));
	await removeItem(v, tagId);
}

// ================================================================ New vaults, passwords

/** True if a folder is missing or holds only files that systems or cloud apps put in folders by themselves. */
const isEmptyFolder = async (folder: string) => (await listDir(folder)).every(e => ['desktop.ini', '.ds_store', 'thumbs.db', '.localized'].includes(e.toLowerCase()));

/** Creates an empty encrypted sync folder in `folder` (made if missing), for Joplin's "File system" sync target. */
export async function createEmptyVault(folder: string, password: string) {
	if (!password) throw new Error('A master password is required.');
	if (!(await isEmptyFolder(folder))) throw new Error('The folder is not empty.');
	const mk = await newMasterKey(password, false), now = mk.created_time, never = 0;
	const info = { version: 3, e2ee: { value: true, updatedTime: now }, activeMasterKeyId: { value: mk.id, updatedTime: now }, masterKeys: [mk], noteLockKey: null,
		syncMigrationId: '', ppk: { value: null, updatedTime: never }, appMinVersion: '3.0.0', revisionServiceEnabled: { value: true, updatedTime: never }, revisionServiceTtlDays: { value: 90, updatedTime: never } };
	for (const d of ['.resource', '.sync']) await fsp.mkdir(path.join(folder, d), { recursive: true });
	await fsp.writeFile(path.join(folder, '.sync', 'version.txt'), '2'); // as Joplin's own folders: tells very old Joplin versions to upgrade
	await fsp.writeFile(path.join(folder, '.sync', 'readme.txt'), 'Created by EliteSyncopations (with Joplin Sync support). The sync format version is in /info.json.');
	await putInfo(folder, info); // last: until then, not a vault
}

/** A master key's text encrypted with a password as Joplin does (KeyV1: PBKDF2-SHA512, 220,000 rounds, AES-256-GCM). */
async function encryptKeyV1(password: string, keyHex: string): Promise<string> {
	const salt = crypto.randomBytes(32);
	return gcmBlob(await blockKey(password, salt, KEY_ROUNDS), salt, Buffer.from(keyHex, 'hex'));
}
/** A new master key, as Joplin makes them: 256 random bytes, whose hex text encrypts the notes; KeyV1 with `password`. */
const newMasterKey = async (password: string, hasBeenUsed: boolean, now = Date.now()) => ({ checksum: '', encryption_method: 8, content: await encryptKeyV1(password, crypto.randomBytes(256).toString('hex')),
	created_time: now, updated_time: now, source_application: 'elite-syncopations', hasBeenUsed, id: newId() });

/**
 * Changes the master password as Joplin does: the keys it opens, and the sharing key (ppk), encrypted with the new one;
 * notes are unchanged. Under Joplin's exclusive lock; info.json copied to `backup` first, and checked. Returns how many keys changed.
 */
export async function changeMasterPassword(folder: string, clientId: string, oldPassword: string, newPassword: string, backup: string): Promise<number> {
	if (!newPassword) throw new Error('The new password is empty.');
	return withExclusiveLock(folder, clientId, async () => {
		const { text, info } = await readInfo(folder), now = Date.now(), changed = new Map<string, string>();
		for (const mk of info.masterKeys ?? []) {
			let key: string;
			try { key = await decryptMasterKey(mk, oldPassword); } catch (e) {
				if (mk.enabled === 0) continue; // (a disabled key, whose password may be forgotten: left, as Joplin does)
				throw new Error(`Key ${mk.id} can't be opened with the current password: nothing was changed.`);
			}
			Object.assign(mk, { checksum: '', encryption_method: 8, content: await encryptKeyV1(newPassword, key), updated_time: now });
			changed.set(mk.id, key);
		}
		if (!changed.size) throw new Error('The current password opens no key: nothing was changed.');
		const pk = info.ppk?.value?.privateKey;
		if (pk) { // (for notebooks shared through Joplin Cloud)
			let plain: string;
			try { plain = sjclDecrypt(oldPassword, pk.ciphertext); } catch { throw new Error('The sharing key can\'t be opened with the current password: nothing was changed.'); }
			info.ppk = { ...info.ppk, value: { ...info.ppk!.value, privateKey: { encryptionMethod: 4, ciphertext: lib.sjcl().json.encrypt(newPassword, plain, { v: 1, iter: 10000, ks: 256, ts: 64, mode: 'ccm', cipher: 'aes' }) } }, updatedTime: now };
		}
		await writeInfo(folder, text, info, backup);
		// Checked as written: every changed key opens with the new password; if not, the old info.json is put back.
		const back = await readInfo(folder).then(r => new Map((r.info.masterKeys ?? []).map(k => [k.id, k])), () => new Map<string, MasterKeyInfo>());
		const ok = await Promise.all([...changed].map(([id, key]) => (back.has(id) ? decryptMasterKey(back.get(id)!, newPassword) : Promise.resolve('')).then(k => k === key, () => false)));
		if (!ok.every(Boolean)) { await putInfo(folder, text); throw new Error('The new keys could not be checked; the old info.json was put back.'); }
		return changed.size;
	});
}

/** Runs `fn` holding Joplin's exclusive lock (no Joplin app syncs meanwhile; refused if one is syncing), kept fresh. */
async function withExclusiveLock<T>(folder: string, clientId: string, fn: () => Promise<T>): Promise<T> {
	const alone = async () => { if ((await otherClients(folder, clientId)).length) throw new Error('A Joplin app is syncing with this folder; try again in a few minutes.'); };
	await alone();
	return holdLock(folder, 2, clientId, async () => { await alone(); return fn(); });
}

/** Writes info.json (its text, or what it holds) all at once or not at all. */
const putInfo = (folder: string, info: unknown) => writeAtomic(tempIn(folder, 'info', 'json'), path.join(folder, 'info.json'), fh => fh.writeFile(typeof info === 'string' ? info : JSON.stringify(info, null, '\t')));
/** Writes a changed info.json, after copying the previous text to `backup` (outside the sync folder). */
async function writeInfo(folder: string, previous: string, info: unknown, backup: string) {
	await fsp.mkdir(path.dirname(backup), { recursive: true });
	await fsp.writeFile(backup, previous, { mode: 0o600 });
	await putInfo(folder, info);
}

/**
 * Turns on encryption as Joplin does: a new master key in info.json, then every item and attachment written again
 * encrypted, under Joplin's exclusive lock. If interrupted, running it again finishes. Returns how many items it encrypted.
 */
export async function enableEncryption(folder: string, clientId: string, password: string, backup: string, progress?: Progress): Promise<number> {
	return withExclusiveLock(folder, clientId, async () => {
		const { text, info } = await readInfo(folder), now = Date.now();
		if (info.e2ee?.value !== true) {
			const mk = await newMasterKey(password, true, now);
			await writeInfo(folder, text, { ...info, e2ee: { value: true, updatedTime: now }, activeMasterKeyId: { value: mk.id, updatedTime: now }, masterKeys: [...(info.masterKeys ?? []), mk] }, backup);
		}
		const v = new Vault(folder);
		await v.unlock(password); // (the new key, or, when finishing, the one made then)
		await v.followInfo();
		let done = 0, encrypted = 0;
		const files = await itemFiles(folder);
		await mapLimit(files, 8, async file => { // (several at once: while one waits for the disk, another is encrypted)
			const id = idOf(file), item = parseItem(await fsp.readFile(path.join(folder, file), 'utf8')), type = Number(getProp(item, 'type_'));
			progress?.(++done, files.length);
			if (isEncrypted(item) || type === 9) return; // (9: a master key of an old format)
			if (type === TYPE_RESOURCE && getProp(item, 'encryption_blob_encrypted') !== '1' && await statOf(blobIn(folder, id))) {
				await withFile(blobIn(folder, id), async h => { // (its data first: if stopped between the two, "JED01" tells it's done)
					const { size } = await fd.stat(h), piece = Buffer.alloc(BLOB_CHUNK);
					if (size && await fileReader(h, 5)(0, 5) !== 'JED01') await writeBlob(v, id, size, (at, n) => piece.subarray(0, fs.readSync(h, piece, 0, n, at)));
				});
				setProp(item, 'encryption_blob_encrypted', '1');
			}
			await writeItem(v, item);
			encrypted++;
		});
		v.lock();
		return encrypted;
	});
}

// ================================================================ Unused attachments
// Deleting here deletes from every device, so this errs on the side of keeping:
// - An attachment is in use if its ID appears in any other item (notes, their history, settings…) or in text not yet written.
// - If any item can't be read, nothing is deleted: it might use any attachment.
// - Only attachments older than `minAgeMs` by every date they have go (a new note on another device may use one).
// - Nothing happens while another Joplin app syncs, and everything is checked again under a sync lock.
// - Files are copied to a backup, checked, then deleted; they can be put back.

export interface Attachment { id: string; title: string; mime: string; size: number; newest: number; mtimeMs: number; mdSize: number }

export async function scanAttachments(v: Vault, extraTexts: string[], minAgeMs: number, now = Date.now()): Promise<{ unused: Attachment[]; problems: string[]; items: number }> {
	const files = await itemFiles(v.folder), used = new Set<string>(), resources: Attachment[] = [], problems: string[] = [];
	const mention = (text: string) => inParts(text, x => { for (const id of x.match(/[0-9a-f]{32}/g) ?? []) used.add(id); });
	for (const t of extraTexts) await mention(t);
	await smallThenBig(files, f => v.knownStat(idOf(f))?.size ?? 0, async file => {
		try {
			const id = idOf(file), st = await fsp.stat(path.join(v.folder, file)), known = v.knownStat(id), e = sameFile(known, st) ? known!.e : undefined;
			if (e?.t === 1 && !e.v.locked) return await mention(e.v.body); // (unchanged since read: what's in memory, not decrypted again)
			if (e?.t === 2) return await mention(e.v.icon);
			if (e?.t === 5 || e?.t === 6) return;
			if (st.size > MAX_ITEM) throw new Error('too large to read; it might use any attachment');
			const { outer, text = '' } = await v.itemFile(file), item = innerItem(outer, text, id), p = propsOf(item);
			if (Number(p.type_) !== TYPE_RESOURCE) { // (not the encrypted text: IDs there are chance)
				await mention(text);
				if (isEncrypted(outer)) await mention(outer.props.filter(x => x[0] !== 'encryption_cipher_text').join('\n'));
				return;
			}
			const blob = await statOf(blobIn(v.folder, id)), newest = Math.max(parseTime(p.created_time), parseTime(p.updated_time), st.mtimeMs, blob?.mtimeMs ?? 0);
			resources.push({ id, title: item.title?.trim() || id, mime: p.mime, size: blob?.size ?? 0, newest, mtimeMs: st.mtimeMs, mdSize: st.size });
		} catch (e) { problems.push(`${file}: ${e instanceof LockedError ? 'a note locked with its own password' : why(e)}`); }
	});
	return { unused: resources.filter(r => !used.has(r.id) && now - r.newest > minAgeMs).sort((a, b) => b.size - a.size), problems, items: files.length };
}

/** Copies an attachment's files to `backupDir`, checks the copies, then deletes the item file and then the data. */
export async function deleteAttachment(v: Vault, a: Attachment, backupDir: string) {
	const item = path.join(v.folder, fileOf(a.id)), blob = blobIn(v.folder, a.id), st = await fsp.stat(item);
	if (!sameFile(st, { mtimeMs: a.mtimeMs, size: a.mdSize })) throw new Error('changed since it was checked; kept');
	const files = [item, ...(await statOf(blob) ? [blob] : [])]; // first the item, so a device never sees an item whose data is gone
	await fsp.mkdir(backupDir, { recursive: true });
	for (const f of files) {
		const copy = path.join(backupDir, path.basename(f));
		await fsp.copyFile(f, copy);
		if ((await fsp.stat(copy)).size !== (await fsp.stat(f)).size) throw new Error('the backup copy could not be checked; kept');
	}
	for (const f of files) await fsp.rm(f);
}

/** Puts back attachments from a backup folder (data first, then the item, with a new date); skips ones there again. */
export async function restoreAttachments(v: Vault, backupDir: string): Promise<{ restored: number; skipped: number }> {
	let restored = 0, skipped = 0;
	const put = async (id: string, from: string, to: string) => { const data = await fsp.readFile(from); await writeAtomic(tempIn(v.folder, id, 'blob'), to, fh => fh.writeFile(data)); };
	for (const f of await itemFiles(backupDir)) {
		const id = idOf(f), data = path.join(backupDir, id);
		if (await statOf(path.join(v.folder, f))) { skipped++; continue; }
		if (await statOf(data)) await put(id, data, blobIn(v.folder, id));
		await put(id, path.join(backupDir, f), path.join(v.folder, f));
		restored++;
	}
	return { restored, skipped };
}

// ================================================================ Export as Markdown files

export interface ExportOptions { trash: boolean; conflicts: boolean; frontMatter: boolean; attachments: boolean }
export interface ExportResult { notes: number; notebooks: number; attachments: number; skipped: string[] }
const RESOURCES = '_resources';

/** A file or folder name that works on Windows, macOS and Linux. */
export function portableName(name: string, fallback: string): string {
	let n = [...name.toWellFormed().replace(/[<>:"/\\|?*\u0000-\u001f]/g, '_').trim()].slice(0, 100).join('').replace(/[. ]+$/, ''); // (cut first: no dot or space is left at the end, and a long run of them costs nothing)
	if (!n || n === '.' || n === '..') n = fallback;
	return /^(con|prn|aux|nul|com\d|lpt\d)$/i.test(n.split('.')[0]) ? `_${n}` : n;
}

/** Names unique in a folder, also where letter case doesn't count (Windows, macOS). */
function uniqueNames(reserved: string[] = []) {
	const taken = new Set(reserved.map(r => r.toLowerCase())), next = new Map<string, number>(); // (where counting resumes for a name: thousands alike stay fast)
	return (stem: string, ext: string) => {
		const key = (stem + ext).toLowerCase();
		let name = stem + ext, i = next.get(key) ?? 2;
		while (taken.has(name.toLowerCase())) name = `${stem} (${i++})${ext}`;
		next.set(key, i);
		taken.add(name.toLowerCase());
		return name;
	};
}
/** The address of `to` relative to the file `from`, each part URL-encoded (spaces and brackets too). */
const relativeLink = (from: string, to: string) => (path.posix.relative(path.posix.dirname(from), to) || path.posix.basename(to)).split('/').map(p => encodeURIComponent(p).replace(/\(/g, '%28').replace(/\)/g, '%29')).join('/');

/** Writes the notes under `from` ('/' for all; or one note) into `dest` (new or empty). Notes locked with their own password are skipped. */
export async function exportMarkdown(v: Vault, from: string, dest: string, o: ExportOptions, progress?: Progress, cancelled?: () => boolean): Promise<ExportResult> {
	const found = v.lookup(from), start = found?.kind === 'note' ? { ...newDir(''), children: new Map([[found.name, found]]) } : found; // (one note: as in a folder of its own)
	if (!start) throw new Error('Nothing to export there.');
	await fsp.mkdir(dest, { recursive: true });
	if ((await fsp.readdir(dest)).length) throw new Error(`${dest} is not empty.`);
	const result: ExportResult = { notes: 0, notebooks: 0, attachments: 0, skipped: [] };
	const files = new Map<string, string>(), folders: string[] = [], notes: Note[] = [], resources: string[] = []; // files: by note's or attachment's ID
	const top: Record<string, string> = { [TAGS_DIR]: '', [TRASH_DIR]: o.trash ? 'Trash' : '', [CONFLICTS_DIR]: o.conflicts ? 'Conflicts' : '' };
	const walk = (d: DirEntry, rel: string) => {
		const pick = uniqueNames(rel ? [] : [RESOURCES]);
		for (const e of d.children.values()) {
			if (e.kind === 'dir') {
				const name = rel || from !== '/' ? e.name : top[e.name] ?? e.name; // ('': not asked for)
				if (!name) continue;
				const sub = rel + pick(portableName(name, 'Untitled notebook'), '');
				folders.push(sub);
				if (e.folderId) result.notebooks++;
				walk(e, `${sub}/`);
				continue;
			}
			const n = v.notes.get(e.noteId);
			if (n?.locked) result.skipped.push(`${ref(n.id)} (locked with its own password in Joplin)`);
			else if (n) { files.set(n.id, rel + pick(portableName(n.title, 'Untitled'), noteExt(n.isHtml))); notes.push(n); }
		}
	};
	walk(start, '');
	const pickResource = uniqueNames();
	if (o.attachments) for (const id of new Set(notes.flatMap(n => linkedIds(n.body)))) {
		const r = v.resources.get(id);
		if (!r) continue;
		const ext = (r.fileExtension || path.extname(r.title).substring(1)).replace(/[^\w]/g, '').substring(0, 10);
		files.set(id, `${RESOURCES}/${pickResource(portableName(r.title.replace(/\.[^.]*$/, ''), id), ext ? `.${ext}` : '')}`);
		resources.push(id);
	}
	const header = (n: Note) => {
		const tags = v.tagTitles(n.id);
		return ['---', `title: ${JSON.stringify(n.title)}`, n.createdTime && `created: ${iso(n.createdTime)}`, n.updatedTime && `updated: ${iso(n.updatedTime)}`,
			tags.length && `tags: [${tags.map(t => JSON.stringify(t)).join(', ')}]`, n.isTodo && `completed: ${n.todoCompleted}`, '---\n'].filter(Boolean).join('\n');
	};
	let done = 0;
	const each = <T>(items: T[], limit: number, work: (x: T) => Promise<unknown>) => mapLimit(items, limit, async x => { if (cancelled?.()) return; await work(x); progress?.(++done, notes.length + resources.length); });
	for (const f of [...folders, ...(resources.length ? [RESOURCES] : [])]) await fsp.mkdir(path.join(dest, f), { recursive: true });
	await each(notes, 8, async n => {
		const file = files.get(n.id)!, full = path.join(dest, file), body = n.body.replace(/:\/([0-9a-f]{32})/g, (whole, id: string) => (files.has(id) ? relativeLink(file, files.get(id)!) : whole));
		await fsp.writeFile(full, (o.frontMatter && !n.isHtml ? header(n) : '') + body, 'utf8');
		if (n.updatedTime) await quiet(fsp.utimes(full, new Date(), new Date(n.updatedTime)));
		result.notes++;
	});
	await each(resources, 4, async id => {
		try { await fsp.writeFile(path.join(dest, files.get(id)!), await v.resourceData(id)); result.attachments++; } catch (e) { result.skipped.push(`attachment ${id}: ${why(e)}`); }
	});
	if (cancelled?.()) throw new Error('Export cancelled; files written so far remain.');
	return result;
}

// ================================================================ Import Markdown files

/** Front matter (as Export as Markdown writes it, and other apps do): title, tags, created, updated, completed. */
export function frontMatter(text: string): { body: string; title?: string; tags: string[]; created?: number; updated?: number; completed?: boolean } {
	const m = /^---\r?\n([\s\S]*?)\r?\n---[ \t]*(?:\r?\n|$)/.exec(text), out: ReturnType<typeof frontMatter> = { body: text, tags: [] };
	if (!m) return out;
	const value = (v: string) => { v = v.trim(); try { return v.startsWith('"') ? JSON.parse(v) : v.replace(/^'(.*)'$/, '$1'); } catch { return v; } };
	let known = false, list = '';
	for (const line of m[1].split(/\r?\n/)) {
		const kv = /^([A-Za-z_]+):\s*(.*)$/.exec(line), item = /^\s*-\s+(.+)$/.exec(line);
		if (item && list === 'tags') { out.tags.push(String(value(item[1]))); continue; }
		if (!kv) continue;
		const [, key, raw] = kv, k = key.toLowerCase();
		list = k;
		if (k === 'title') out.title = String(value(raw));
		else if (k === 'tags') out.tags.push(...raw.replace(/^\[|\]$/g, '').split(',').map(t => String(value(t))).filter(Boolean));
		else if (k === 'created' || k === 'updated') { const t = Date.parse(String(value(raw))); if (t) out[k] = t; }
		else if (k === 'completed' || k === 'completed?') out.completed = /^(true|yes|1)$/i.test(raw.trim());
		else continue;
		known = true;
	}
	return known ? { ...out, body: text.substring(m[0].length) } : { body: text, tags: [] }; // (otherwise just a rule at the top)
}

type ImportResult = ExportResult;
/** Imports Markdown files into notebook `parentId`; with `root`, a folder, as notebooks. Links to imported files become note links; linked existing files, attachments. */
export async function importMarkdown(v: Vault, files: string[], parentId: string, root?: string, progress?: Progress): Promise<ImportResult> {
	const result: ImportResult = { notes: 0, notebooks: 0, attachments: 0, skipped: [] }, folders = new Map<string, string>(), notes = new Map<string, string>();
	const notebook = async (dir: string): Promise<string> => { // (a folder's notebook, made with those above it)
		if (!root) return parentId;
		const rel = path.relative(root, dir);
		if (!folders.has(rel)) { folders.set(rel, (await createFolder(v, rel ? await notebook(path.dirname(dir)) : parentId, path.basename(dir))).id); result.notebooks++; }
		return folders.get(rel)!;
	};
	/** A file's text, if it is one (at most 150 MB: about 400 MB encrypted, within an item's 500). Read when it's needed, so one file is in memory at a time, however many are imported. */
	const textOf = async (file: string) => { const data = await fsp.readFile(file); return data.length > 150 * 1048576 || data.includes(0) || !isUtf8(data) ? undefined : data.toString('utf8').replace(/^\uFEFF/, ''); };
	for (const file of files) { // (IDs first: links to later notes are written once)
		if (await textOf(file) === undefined) result.skipped.push(`${file}: not a text file, or over 150 MB`); else notes.set(path.resolve(file), newId());
	}
	const attached = new Map<string, string>(), tagged: { id: string; tags: string[] }[] = [];
	for (const file of files) { // links: to imported notes, else to existing files (attached once each)
		const noteId = notes.get(path.resolve(file)), text = noteId && await textOf(file);
		if (!noteId || text === undefined) { if (noteId) result.skipped.push(`${file}: changed while it was imported`); continue; }
		const fm = frontMatter(text), title = fm.title || path.basename(file).replace(/\.(md|markdown|txt)$/i, '');
		const links = [...fm.body.matchAll(/(\]\(\s*)(<[^>\n]{1,2048}>|[^)\s]+)|(\bsrc=["'])([^"'\n]{1,2048})/g)], left = (reason: string) => result.skipped.push(`a link in ${ref(noteId)} to a file ${reason}: left as it was`); // (each search starts at "](" or src=: linear, whatever the text)
		const parts: string[] = []; // (the text between links, each copied once: a note may hold thousands)
		let from = 0;
		for (const l of links) {
			const to = l[2] ?? l[4], bare = to.replace(/^<|>$/g, ''), [rel, anchor = ''] = bare.split('#');
			if (/^[a-z][a-z0-9+.-]*:/i.test(bare) || !rel) continue; // (web links, ":/id", "#heading")
			let full: string;
			try { full = path.resolve(path.dirname(file), decodeURIComponent(rel.split('?')[0])); } catch { continue; }
			let id = notes.get(full) ?? attached.get(full);
			const st = id ? undefined : await statOf(full);
			if (st?.isFile()) {
				if (st.size > MAX_ATTACHMENT) { left(`over 200 MB (${rel})`); continue; }
				// Only files inside what is imported, also behind symbolic links: a downloaded note linking to "../../.ssh/id_rsa"
				// mustn't copy it into the notes, which sync.
				const real = path.relative(await fsp.realpath(root ?? path.dirname(file)), await fsp.realpath(full));
				if (real.startsWith('..') || path.isAbsolute(real)) { left(`outside the import (${rel})`); continue; }
				id = await createAttachment(v, path.basename(full), await fsp.readFile(full)); attached.set(full, id); result.attachments++;
			}
			if (id) { const at = l.index! + (l[1] ?? l[3]).length; parts.push(fm.body.substring(from, at), `:/${id}${anchor ? `#${anchor}` : ''}`); from = at + to.length; }
		}
		await createNote(v, await notebook(path.dirname(file)), title, parts.join('') + fm.body.substring(from), { ...fm, id: noteId, isTodo: fm.completed !== undefined, html: /\.html?$/i.test(file) });
		result.notes++;
		if (fm.tags.length) tagged.push({ id: noteId, tags: fm.tags });
		progress?.(result.notes, notes.size);
	}
	// New tags made first, all of them, then known with one rebuild (not one per note bringing a new tag: 1,000 took 40 s).
	const known = new Set([...v.tags.values()].map(t => t.title.toLowerCase())), size = known.size;
	for (const t of tagged.flatMap(m => m.tags).map(x => x.trim())) if (t && !known.has(t.toLowerCase())) { known.add(t.toLowerCase()); await createTag(v, t); }
	if (known.size > size) v.rebuild();
	for (const m of tagged) await setNoteTags(v, m.id, m.tags);
	return result;
}

// ================================================================ Search (titles and text, in memory)

export interface SearchOptions { caseSensitive: boolean; wholeWord: boolean; regex: boolean; includeTrash: boolean }
/** start/end are columns in the line; text is the part of the line from column textOffset. */
export interface LineMatch { line: number; start: number; end: number; text: string; textOffset: number }
export interface NoteResult { note: Note; titleMatch: boolean; matches: LineMatch[] }
export interface SearchLimits { maxMatches?: number; include?: (note: Note) => boolean; cancelled?: () => boolean }

export function buildRegex(query: string, o: SearchOptions): RegExp {
	let source = o.regex ? query : escapeRegex(query);
	// A leading ".*" or ".+" is tried only where a line starts: the same matches, much faster on a long line.
	if (o.regex && !o.wholeWord && /^\.[*+](?![?*+{])/.test(source) && !/\\[^wdS\W]|\[\^/.test(source.substring(2))) source = `(?<!.)${source}`;
	return new RegExp(o.wholeWord ? `(?<![\\p{L}\\p{N}_])(?:${source})(?![\\p{L}\\p{N}_])` : source, `gu${o.caseSensitive ? '' : 'i'}`);
}

/** One regex per word, all of which must match (for Go to Note). */
const wordRegexes = (query: string) => query.split(/\s+/).filter(Boolean).map(w => new RegExp(escapeRegex(w), 'iu'));

/** Per text, whether its title matches, and its matches as [index, length] pairs. Self-contained: it also runs in a worker thread. */
function scanTexts(source: string, flags: string, titles: string[], bodies: string[], max: number, until = Infinity): { title: boolean[]; hits: number[][]; truncated: boolean } {
	const re = new RegExp(source, flags), out = { title: [] as boolean[], hits: [] as number[][], truncated: false };
	let total = 0;
	for (let k = 0; k < bodies.length; k++) {
		if (Date.now() > until) { out.truncated = true; break; } // (what was found so far)
		re.lastIndex = 0;
		const title = re.test(titles[k]), hits: number[] = [], body = bodies[k];
		let m: RegExpExecArray | null;
		re.lastIndex = 0;
		while (total + hits.length / 2 < max && (m = re.exec(body))) {
			if (!m[0].length) { if (++re.lastIndex > body.length) break; continue; }
			hits.push(m.index, m[0].length);
		}
		out.title.push(title); out.hits.push(hits);
		total += hits.length / 2 + (title && !hits.length ? 1 : 0);
		if (total >= max) { out.truncated = true; break; }
	}
	return out;
}

/** Searches titles and text. */
export async function searchNotes(v: Vault, query: string, o: SearchOptions, limits: SearchLimits = {}): Promise<{ notes: NoteResult[]; total: number; truncated: boolean; error?: string }> {
	const max = limits.maxMatches ?? 10000, out: Awaited<ReturnType<typeof searchNotes>> = { notes: [], total: 0, truncated: false };
	if (!query && !limits.include) return out;
	const notes = [...v.notes.values()].filter(n => !n.locked && (o.includeTrash || !n.deletedTime) && (!limits.include || limits.include(n))).sort(v.compareNotes);
	if (!query) return { notes: notes.slice(0, max).map(note => ({ note, titleMatch: true, matches: [] })), total: Math.min(notes.length, max), truncated: notes.length > max }; // filters only (e.g. "tag:work")
	let re: RegExp;
	try { re = buildRegex(query, o); } catch (e) { return { ...out, error: why(e) }; }
	const args = [re.source, re.flags, notes.map(n => n.title), notes.map(n => n.body), max] as const;
	// A regular expression that could backtrack for long goes to a worker, which stops at 2.5 s with what it found.
	const risky = o.regex && /[*+{]|\\[1-9]|\\k</.test(query);
	const found = !risky ? scanTexts(...args) : await new Promise<ReturnType<typeof scanTexts> | undefined>(resolve => {
		let w: Worker;
		try { w = new Worker(`require('worker_threads').parentPort.postMessage((${scanTexts.toString()})(...require('worker_threads').workerData))`, { eval: true, workerData: [...args, Date.now() + 2500] }); }
		catch (e) { out.error = `This regular expression needs a worker thread: ${why(e)}`; return resolve(undefined); }
		const stop = () => { clearInterval(watch); w.terminate(); resolve(undefined); }, t0 = Date.now();
		const watch = setInterval(() => { if (limits.cancelled?.() || Date.now() - t0 > 3500) stop(); }, 50); // (one note alone took too long)
		w.once('message', r => { clearInterval(watch); w.terminate(); resolve(r); });
		w.once('error', e => { out.error = e.message; stop(); });
	});
	if (!found) { out.truncated = !out.error; return out; } // cancelled, or one note too slow: no results rather than a frozen VS Code
	out.truncated = found.truncated;
	found.hits.forEach((hits, k) => {
		const note = notes[k], body = note.body, matches: LineMatch[] = [];
		let line = 0, lineStart = 0; // counted along the text, in place (no copies of the note)
		for (let h = 0; h < hits.length; h += 2) {
			const index = hits[h];
			for (let i = body.indexOf('\n', lineStart); i !== -1 && i < index; i = body.indexOf('\n', i + 1)) { line++; lineStart = i + 1; }
			let lineEnd = body.indexOf('\n', index);
			if (lineEnd === -1) lineEnd = body.length;
			const start = index - lineStart, end = Math.min(index + hits[h + 1], lineEnd) - lineStart, from = Math.max(0, start - 60);
			matches.push({ line, start, end, text: own(body.substring(lineStart + from, Math.min(lineEnd, lineStart + end + 140))), textOffset: from }); // a short piece of the line
		}
		if (found.title[k] || matches.length) {
			out.notes.push({ note, titleMatch: found.title[k], matches });
			out.total += matches.length + (found.title[k] && !matches.length ? 1 : 0);
		}
	});
	return out;
}

const FILTERS = new Set(['tag', 'notebook', 'title', 'body', 'type', 'iscompleted', 'created', 'updated', 'due', 'resource', 'id', 'any']);
/** Where a date filter starts: YYYY, YYYYMM, YYYYMMDD, or day/week/month/year with an offset ("day-2", "month-0", "day+7"). */
function filterDate(value: string, now = new Date()): number | undefined {
	const abs = /^(\d{4})(\d{2})?(\d{2})?$/.exec(value);
	if (abs) return new Date(+abs[1], abs[2] ? +abs[2] - 1 : 0, abs[3] ? +abs[3] : 1).getTime();
	const rel = /^(day|week|month|year)([+-]\d+)$/.exec(value);
	if (!rel) return undefined;
	const d = new Date(now.getFullYear(), rel[1] === 'year' ? 0 : now.getMonth(), rel[1] === 'year' || rel[1] === 'month' ? 1 : now.getDate()), n = +rel[2];
	if (rel[1] === 'day') d.setDate(d.getDate() + n); else if (rel[1] === 'week') d.setDate(d.getDate() - d.getDay() + 7 * n);
	else if (rel[1] === 'month') d.setMonth(d.getMonth() + n); else d.setFullYear(d.getFullYear() + n);
	return d.getTime();
}

/** Joplin's search filters (joplinapp.org/help/apps/search); "-" negates (on a date: before it), "*" is a wildcard. Returns the rest of the text, and a test for notes if there were filters. */
export function parseFilters(query: string, v: Vault): { text: string; test?: (n: Note) => boolean } {
	const rest: string[] = [], tests: ((n: Note) => boolean)[] = [], notebooks: ((n: Note) => boolean)[] = [];
	let any = false;
	for (const m of query.matchAll(/(-?)([a-z]+):("[^"]*"|\S+)|("[^"]*"|\S+)/gi)) {
		const name = m[2]?.toLowerCase(), value = (m[3] ?? '').replace(/^"|"$/g, ''), lower = value.toLowerCase(), not = !!m[1];
		if (!FILTERS.has(name) || !value) { rest.push(m[0]); continue; }
		if (name === 'any') { any = value === '1'; continue; }
		const glob = new RegExp(`^${escapeRegex(value).replace(/\\\*/g, '.*')}$`, 'iu'), words = new RegExp(escapeRegex(value), 'iu'), at = filterDate(value);
		const date = (of: (n: Note) => number) => (n: Note) => at !== undefined && (not ? of(n) < at : of(n) >= at); // ("-": before it; a date not understood: nothing)
		const byDate: Record<string, (n: Note) => boolean> = { created: date(n => n.createdTime), updated: date(n => n.updatedTime), due: n => n.isTodo && n.todoDue > 0 && date(x => x.todoDue)(n) };
		const byText: Record<string, (n: Note) => boolean> = {
			tag: n => v.tagsOfNote(n.id).some(x => glob.test(x.title)), title: n => words.test(n.title), body: n => words.test(n.body), id: n => n.id.startsWith(lower),
			notebook: n => { for (let f = v.folders.get(n.parentId), i = 0; f && i < 50; f = v.folders.get(f.parentId), i++) if (glob.test(f.title)) return true; return false; },
			type: n => n.isTodo === (lower === 'todo'), iscompleted: n => n.isTodo && n.todoCompleted === (value === '1'), resource: n => linkedIds(n.body).some(x => glob.test(v.resources.get(x)?.mime ?? '')),
		};
		(name === 'notebook' && !not ? notebooks : tests).push(byDate[name] ?? (not ? n => !byText[name](n) : byText[name]));
	}
	if (!tests.length && !notebooks.length) return { text: query.trim() };
	return { text: rest.join(' '), test: n => (!notebooks.length || notebooks.some(t => t(n))) && (!tests.length || (any ? tests.some(t => t(n)) : tests.every(t => t(n)))) };
}

/** A test for VS Code's search globs ("*.md" in any folder, "/x" from the top); a folder matches what it holds. */
export function globMatcher(glob: string): (p: string) => boolean {
	const g = glob.trim().replace(/\\/g, '/'), m = lib.picomatch()(g.startsWith('/') ? g.substring(1) : g.includes('/') ? g : `**/${g}`, { nocase: true, dot: true });
	return p => p.split('/').some((_, i, a) => m(a.slice(0, i + 1).join('/')));
}

// ================================================================ Passkey unlock
// VS Code can't call WebAuthn, so a one-time page on http://localhost asks the browser for a passkey; its PRF secret, made by
// the authenticator for our salt and never stored, encrypts the sync folder's keys.

/** attachment: 'platform' (built into this device) or 'cross-platform' (security key, phone), if the browser says. */
export interface CeremonyResult { credentialId: string; prf: Buffer; attachment?: string }

export interface CeremonyOptions {
	mode: 'register' | 'unlock';
	salt: Buffer; // 32 bytes, stored with the sealed keys
	credentialIds?: string[]; // base64url. Unlock: those that may answer; register: those already added
	open: (url: string) => Promise<unknown> | unknown; // opens the URL in the user's browser
	timeoutMs?: number; // how long VS Code waits for an answer (default 2 minutes)
	cancel?: Promise<void>; // resolves to stop waiting
	label?: string; // the sync folder's name
}

const oneLine = (label = '') => label.replace(/[\u0000-\u001f\u007f]+/g, ' ').trim();
/** The name a passkey is saved under in the authenticator (device, security key, phone, password manager). */
export const accountName = (label?: string) => (oneLine(label) ? `Elite Syncopations: ${[...oneLine(label)].slice(0, 44).join('')}` : 'Elite Syncopations');

export class PasskeyError extends Error {
	public constructor(message: string, public code: 'cancelled' | 'timeout' | 'unsupported' | 'failed' | 'password') { super(message); }
}

function page(nonce: string, config: object): string {
	return `<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><title>EliteSyncopations (with Joplin Sync support): passkey</title>
<meta name="viewport" content="width=device-width,initial-scale=1">
<style>
body{font:16px/1.5 system-ui,sans-serif;max-width:34em;margin:12vh auto;padding:0 1em;color:#222;background:#fafafa}
@media (prefers-color-scheme:dark){body{color:#ddd;background:#1e1e1e}}
h1{font-size:2em;margin:0}.sub{opacity:.7;margin:.1em 0 2em}h2{font-size:1.25em;margin:0}.key{font-weight:normal;opacity:.6;font-size:.8em}#msg{margin-top:1em}.ok{color:#2a7}.err{color:#d33}
button{font:inherit;padding:.4em 1.2em;margin-top:1em}.help{margin-top:3em;font-size:.9em;opacity:.8}.help li{margin:.3em 0}
</style></head><body>
<h1>EliteSyncopations (with Joplin Sync support)</h1>
<p class="sub">Visual Studio Code extension · passkey page (on this computer only)</p>
<h2 id="title"></h2>
<p id="msg">Starting…</p>
<button id="go" hidden></button> <button id="pw" hidden>Use password instead</button>
<div class="help"><b>If it doesn’t work</b><ul>
<li><b>No passkey prompt?</b> Click this page so it’s in front, or refresh it.</li>
<li><b>An error?</b> Refresh this page (F5): it often helps. Then try again.</li>
<li><b>Still failing?</b> A password manager’s browser extension may be handling passkeys: turn that off for localhost, or use another browser (setting “Passkey: Browser Command”).</li>
<li><b>Page expired?</b> Close it and start again from VS Code<span id="orpw">, or use your password</span>.</li>
</ul></div>
<script nonce="${nonce}">
const cfg = ${JSON.stringify(config).replace(/</g, '\\u003c')}, registering = cfg.mode === 'register', here = location.pathname.replace(/\\/$/, '');
const $ = id => document.getElementById(id), show = (id, text) => Object.assign($(id), { textContent: text, hidden: !text });
const msg = (text, cls = '') => { $('msg').textContent = text; $('msg').className = cls; };
const failure = (text, code) => Object.assign(new Error(text), { code });
const enc = s => Uint8Array.from(atob(s.replace(/-/g,'+').replace(/_/g,'/')), c => c.charCodeAt(0)).buffer;
const dec = b => btoa(String.fromCharCode(...new Uint8Array(b))).replace(/\\+/g,'-').replace(/\\//g,'_').replace(/=+$/,'');
const rand = n => crypto.getRandomValues(new Uint8Array(n)).buffer;
const [folder, key] = cfg.label.split(' · ');
$('title').textContent = (registering ? 'Add a passkey for the notes in ' : 'Unlock the notes in ') + '“' + folder + '”';
if (key) $('title').append(Object.assign(document.createElement('span'), { className: 'key', textContent: ' · key ' + key }));
$('orpw').hidden = $('pw').hidden = registering;

// Some browsers (Firefox, notably with a password manager) refuse binary values now and then: each request is tried with
// an ArrayBuffer and a typed array, then through the browser's own functions, from a blank frame, past any extension's wrapper.
let ownFunctions;
function browserOwn() {
	if (!ownFunctions) {
		const { get, create } = document.body.appendChild(Object.assign(document.createElement('iframe'), { hidden: true })).contentWindow.CredentialsContainer.prototype;
		ownFunctions = { get: o => get.call(navigator.credentials, o), create: o => create.call(navigator.credentials, o) };
	}
	return ownFunctions;
}
async function request(method, options) {
	let cause;
	for (const api of [() => navigator.credentials, browserOwn]) for (const form of [x => x, x => new Uint8Array(x)]) {
		try { return await api()[method]({ publicKey: { challenge: form(rand(32)), timeout: cfg.promptTimeout, ...options(form) } }); } catch (e) { if (e.name !== 'TypeError') throw e; cause = e; }
	}
	throw Object.assign(new Error('The browser couldn’t take the request. Refresh this page; if that doesn’t help, see below.'), { cause });
}
const list = (ids, bin) => ids.map(id => ({ type: 'public-key', id: bin(enc(id)) })), prfInput = bin => ({ eval: { first: bin(enc(cfg.salt)) } });
const answer = (c, prf) => ({ credentialId: dec(c.rawId), prf: dec(prf), attachment: c.authenticatorAttachment || '' });

async function unlock(ids) {
	const c = await request('get', bin => ({ rpId: 'localhost', userVerification: 'required', allowCredentials: list(ids, bin), extensions: { prf: prfInput(bin) } }));
	const prf = c.getClientExtensionResults().prf?.results?.first;
	if (!prf) throw failure('This passkey did not return a key (it does not support the PRF extension).', 'unsupported');
	return answer(c, prf);
}
async function register() {
	const create = withKey => request('create', bin => ({
		rp: { id: 'localhost', name: 'EliteSyncopations (with Joplin Sync support)' }, user: { id: bin(rand(16)), name: cfg.account, displayName: cfg.account },
		pubKeyCredParams: [-7, -257].map(alg => ({ type: 'public-key', alg })), authenticatorSelection: { userVerification: 'required', residentKey: 'preferred' },
		excludeCredentials: list(cfg.credentialIds, bin), extensions: { prf: withKey ? prfInput(bin) : {} },
	}));
	const c = await create(true).catch(e => { if (!e.cause) throw e; return create(false); }); // (a browser that can't take the key input yet: created, then asked for the key)
	const prf = c.getClientExtensionResults().prf;
	if (!prf || prf.enabled === false) throw failure('This passkey can’t derive keys (no PRF support). Try this device’s own passkeys, a recent security key, or your phone.', 'unsupported');
	if (prf.results?.first) return answer(c, prf.results.first);
	msg('Passkey created. Confirm once more to finish setting it up…');
	return { ...await unlock([dec(c.rawId)]), attachment: c.authenticatorAttachment || '' };
}

let busy = false, finished = false, autoRetries = 0;
async function send(body) {
	const r = await fetch(here + '/result', { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(body) });
	if (!r.ok) throw new Error('VS Code did not accept the answer (' + r.status + ').');
}
function finish(text, cls) {
	finished = true; show('pw', ''); show('go', ''); msg(text, cls);
	if (cls === 'ok') setTimeout(() => window.close(), 1500);
}
// Browsers refuse a passkey request at once from a tab that isn't in front of a focused window.
const inFront = () => document.hasFocus() && document.visibilityState === 'visible';
function whenInFront(fn) {
	if (inFront()) return fn();
	const timer = setInterval(() => { if (inFront()) { clearInterval(timer); fn(); } }, 200);
}
async function run() {
	if (busy || finished) return;
	busy = true; show('go', '');
	const asked = Date.now();
	try {
		if (!(await fetch(here + '/alive', { cache: 'no-store' }).catch(() => ({}))).ok) return finish('This page has expired. Close it and start again from VS Code.', 'err');
		msg('Waiting for your passkey…');
		if (!window.PublicKeyCredential) throw failure('This browser does not support passkeys.', 'unsupported');
		const result = await (registering ? register() : unlock(cfg.credentialIds));
		if (finished) return; // "Use password" was chosen meanwhile
		await send(result);
		finish(registering ? 'Passkey added. You can close this tab.' : 'Unlocked. You can close this tab.', 'ok');
	} catch (e) {
		if (finished) return;
		const again = text => { msg(text, 'err'); show('go', 'Try again'); }, reloads = Number(new URLSearchParams(location.search).get('reload') || 0);
		if (e.name === 'NotAllowedError' && Date.now() - asked < 1500 && autoRetries++ < 3) { // faster than anyone could answer: the tab wasn't ready yet
			msg('Getting ready…');
			setTimeout(() => whenInFront(run), 300);
		} else if (e.name === 'InvalidStateError') again('This authenticator already has a passkey for these notes. Try again with another one.');
		else if (e.cause && reloads < 2) { // refused in both forms: a freshly opened tab may not be ready yet, and reloading has been seen to fix it
			finish('Getting ready…');
			setTimeout(() => location.replace(location.pathname + '?reload=' + (reloads + 1)), 300);
		} else if (e.code === 'unsupported') { finish(e.message, 'err'); await send({ error: e.message, code: e.code }).catch(() => {}); }
		else again(e.name === 'NotAllowedError' || e.name === 'AbortError' ? 'Cancelled or timed out. Click Try again, or refresh this page.' : e.message + ' Refresh this page to try again.');
	} finally { busy = false; }
}
$('go').onclick = run;
$('pw').onclick = async () => { // (VS Code then asks for the master password)
	finish('Enter the master password in VS Code. You can close this tab.', 'ok');
	await send({ error: 'use password', code: 'password' }).catch(e => msg(e.message, 'err'));
};
if (!inFront()) { msg('Click the button to continue.'); show('go', registering ? 'Add the passkey' : 'Unlock'); }
whenInFront(run);
</script></body></html>`;
}

/** Runs one registration or unlock in the browser. Resolves with the authenticator's secret. */
export async function runCeremony(o: CeremonyOptions): Promise<CeremonyResult> {
	const base = `/elite-syncopations/${o.mode}/${crypto.randomBytes(24).toString('base64url')}`, nonce = crypto.randomBytes(16).toString('base64'), timeout = o.timeoutMs ?? 2 * MINUTE;
	let port = 0, settled = false, resolve!: (r: CeremonyResult) => void, reject!: (e: PasskeyError) => void;
	const done = new Promise<CeremonyResult>((yes, no) => { resolve = r => { settled = true; yes(r); }; reject = e => { settled = true; no(e); }; });
	quiet(done); // a late cancel or timeout must not surface as an unhandled rejection

	const answer = (body: string) => { // (throws if it isn't one)
		const r = JSON.parse(body), prf = Buffer.from(String(r.prf), 'base64url');
		if (r.error) return reject(new PasskeyError(r.code === 'password' ? 'Password chosen instead.' : String(r.error), r.code === 'unsupported' || r.code === 'password' ? r.code : 'failed'));
		if (prf.length < 32 || !r.credentialId) throw new Error('bad answer');
		resolve({ credentialId: String(r.credentialId), prf, attachment: r.attachment ? String(r.attachment) : undefined });
	};
	const handler: http.RequestListener = (req, res) => {
		const reply = (status: number, body = '', type = 'text/plain') => {
			res.writeHead(status, { 'Content-Type': `${type}; charset=utf-8`, 'Cache-Control': 'no-store', 'Referrer-Policy': 'no-referrer', 'X-Content-Type-Options': 'nosniff',
				'Content-Security-Policy': `default-src 'none'; script-src 'nonce-${nonce}'; style-src 'unsafe-inline'; connect-src 'self'` });
			res.end(body);
		};
		const url = (req.url || '').split('?')[0], route = url.startsWith(base) ? `${req.method} ${url.substring(base.length) || '/'}` : '';
		if (route === 'GET /') {
			if (req.headers.host !== `localhost:${port}`) return reply(400, 'Open this page through localhost.');
			return reply(200, page(nonce, { mode: o.mode, salt: o.salt.toString('base64url'), credentialIds: o.credentialIds || [], promptTimeout: MINUTE, account: accountName(o.label), label: oneLine(o.label) || 'notes' }), 'text/html');
		}
		if (route === 'GET /alive') return reply(settled ? 410 : 200);
		if (route !== 'POST /result') return reply(404);
		if (settled || req.headers.origin !== `http://localhost:${port}`) return reply(settled ? 410 : 403);
		let body = '';
		req.on('data', (c: Buffer) => { body += c; if (body.length > 10000) req.destroy(); });
		req.on('end', () => { try { answer(body); reply(200, 'ok'); } catch { reply(400); } });
	};

	// Loopback only, on the same port over IPv4 and IPv6, either of which the browser may use: no other program can then
	// receive its request.
	const servers = [http.createServer(handler), http.createServer(handler)], [v4, v6] = servers;
	const listen = async (server: http.Server, host: string) => { server.listen(port, host); await once(server, 'listening'); };
	for (let attempt = 0; ; attempt++) {
		port = 0;
		await listen(v4, '127.0.0.1');
		port = (v4.address() as AddressInfo).port;
		try { await listen(v6, '::1'); break; } catch (e) {
			if (['EADDRNOTAVAIL', 'EAFNOSUPPORT'].includes(codeOf(e))) break; // no IPv6 on this computer
			await new Promise(r => v4.close(r));
			if (attempt >= 20) throw new PasskeyError('Could not get a free local port for the passkey page.', 'failed');
		}
	}
	for (const s of servers) s.on('error', () => undefined); // (after listening, e.g. a dropped connection: not fatal)
	const timer = setTimeout(() => reject(new PasskeyError(`no answer from the browser within ${Math.round(timeout / 1000)} seconds`, 'timeout')), timeout);
	o.cancel?.then(() => reject(new PasskeyError('Cancelled.', 'cancelled')));
	try {
		await o.open(`http://localhost:${port}${base}/`);
		return await done;
	} finally {
		clearTimeout(timer);
		for (const s of servers) { s.close(); s.closeAllConnections(); }
	}
}

const kek = (prf: Buffer) => hkdf(prf, Buffer.alloc(0), 'elite-syncopations passkey unlock v1');
export interface Sealed { iv: string; ct: string }
/** Encrypts the vault's keys with a key derived from the passkey's secret (AES-256-GCM). */
export function seal(secret: string, prf: Buffer): Sealed {
	const iv = crypto.randomBytes(12);
	return { iv: iv.toString('base64'), ct: gcmSeal(kek(prf), iv, Buffer.from(secret, 'utf8')).toString('base64') };
}
export const unseal = (s: Sealed, prf: Buffer) => gcmOpen(kek(prf), Buffer.from(s.iv, 'base64'), Buffer.from(s.ct, 'base64')).toString('utf8');
// ================================================================ Part 2: VS Code
const { Created, Changed, Deleted } = vscode.FileChangeType;
const SCHEME = 'joplin', VERSION_SCHEME = 'joplin-version'; // (the second: earlier versions of notes, see compareVersion)
const LOCKED_NAME = '🔒 Locked (open to unlock)', LOCKED_PATH = `/${LOCKED_NAME}`; // what a locked sync folder shows: opening it unlocks
const LOCKED_ROOT: DirEntry = { ...newDir(''), children: new Map([[LOCKED_NAME, { kind: 'note', name: LOCKED_NAME, noteId: '' }]]) };
const LOCKED_TEXT = 'Locked. Unlock with the passkey or password prompt; this tab then closes.\n';
const WRITE_DELAY = 3000;

/** One sync folder, with its own address joplin://<id>/…: each is unlocked, locked, cached and refreshed on its own. */
interface VState {
	id: string; folder: string; name: string;
	vault: Vault | null; // null while locked
	lastNotebook?: string; // the notebook of the note last open in an editor
	status: { saved?: number; incoming?: { at: number; notes: number }; others?: string[]; error?: { at: number; text: string } };
	reportedErrors?: string; changedFiles?: Set<string>; fullReadAt?: number; watcher?: vscode.FileSystemWatcher; refreshTimer?: NodeJS.Timeout; cacheTimer?: NodeJS.Timeout; unlocking?: Promise<void>;
}
/** What a command may be given: the item right-clicked in the Explorer, a row of the extension's section, or a sync folder's ID. */
type Arg = vscode.Uri | { s?: VState } | string;

const states = new Map<string, VState>();
const newState = (id: string, folder: string, name: string, vault: Vault | null = null) => { states.set(id, { id, folder, name, vault, status: {} }); };
const pendingWrites = new Map<string, { s: VState; noteId: string; timer: NodeJS.Timeout }>(); // drafts to write (see flushNote)
const fileChanges = new vscode.EventEmitter<vscode.FileChangeEvent[]>();
const notesChanged = new vscode.EventEmitter<vscode.Uri[] | undefined | void>(); // the Explorer's marks: of some notes, or all
let context: vscode.ExtensionContext, output: vscode.OutputChannel, joplinFs: JoplinFs;
let statusItem: vscode.StatusBarItem | undefined, tagStatus: vscode.StatusBarItem | undefined, panel: Panel | undefined;
let lastActivity = Date.now();
/** The unlock as the notes window opens, until it's done (see JoplinFs.whenReady). */
let startupUnlock: Promise<void> | undefined;

// ---------------------------------------------------------------- Talking to the user

const FsError = vscode.FileSystemError;
const exec = <T = unknown>(command: string, ...args: unknown[]) => vscode.commands.executeCommand<T>(command, ...args);
const cfg = () => vscode.workspace.getConfiguration('eliteSyncopations');
/** One of the extension's settings (its default is in package.json). */
const setting = <T>(key: string) => cfg().get<T>(key) as T;
/** Shows a message; its buttons, each with what it does. */
const say = (kind: 'Information' | 'Warning' | 'Error') => (message: string, buttons: Record<string, () => unknown> = {}): undefined =>
	background(Promise.resolve(vscode.window[`show${kind}Message`](message, ...Object.keys(buttons))).then(b => b && buttons[b]?.()));
const info = say('Information'), warn = say('Warning'), fail = say('Error');
const showLog = { 'Show Log': () => output.show(true) };
const confirm = async (message: string, action: string, detail?: string) => (await vscode.window.showWarningMessage(message, { modal: true, detail }, action)) === action;
const ask = async (title: string, value = '', prompt?: string) => (await vscode.window.showInputBox({ title, prompt, value, ignoreFocusOut: true }))?.trim();
const askPassword = (title: string, prompt?: string, check?: (x: string) => string | undefined) => vscode.window.showInputBox({ title, prompt, password: true, ignoreFocusOut: true, validateInput: check });
/** Runs `work` under a notification showing its progress. */
const busy = <T>(title: string, work: (step: Progress, token: vscode.CancellationToken) => Promise<T>, cancellable = false) =>
	vscode.window.withProgress({ location: vscode.ProgressLocation.Notification, title, cancellable }, (p, token) => work((done, total) => { if (done % 50 === 0 || done === total) p.report({ message: `${done} / ${total}` }); }, token));
const home = (name = '') => vscode.Uri.file(path.join(os.homedir(), name));
const pickFiles = (title: string, openLabel: string, o: vscode.OpenDialogOptions = {}) => vscode.window.showOpenDialog({ defaultUri: home(), title, openLabel, ...o });
const pickFolder = async (title: string, openLabel: string) => (await pickFiles(title, openLabel, { canSelectFolders: true, canSelectFiles: false }))?.[0]?.fsPath;

/** A text without what may hold a title: a note's address, and a path outside the sync folders and the extension's storage (an export, an import), each cut after its start. Errors carry both. */
function untitled(text: string) {
	const ours = [context.globalStorageUri.fsPath, ...[...states.values()].map(s => s.folder)].map(p => path.resolve(p));
	return text.replace(/\b(joplin(?:-version)?:\/\/[a-z2-7]*)\/[^\n]*/g, '$1/…').replace(/'((?:[A-Za-z]:)?[\\/][^\n]*)/g, (all, p: string) => (ours.some(o => p.startsWith(o)) ? all : '\'…\''));
}
/** Writes to the log; an error also becomes the sync folder's last error. VS Code keeps it on disk: notes appear by ID only (ref), never by title. */
function log(s: VState | undefined, text: string, error = false) {
	output.appendLine(`[${new Date().toLocaleString()}] ${s ? `${s.name}: ` : ''}${untitled(text)}`);
	if (s && error) { s.status.error = { at: Date.now(), text }; updateStatus(); }
}
/** Shows and logs a result, with what was skipped. `where` is shown only: a folder that may be named after a note. */
function report(s: VState, message: string, skipped: string[] = [], buttons?: Record<string, () => unknown>, where = '') {
	if (skipped.length) message += ` ${count(skipped.length)} skipped (see the log).`;
	log(s, [message, ...skipped.map(x => `  skipped: ${x}`)].join('\n'));
	info(message + where, buttons);
}
/** Work started by an event, which nobody awaits: a failure goes to the log (not lost as an unhandled rejection). */
const background = (p: Thenable<unknown>): undefined => { Promise.resolve(p).catch(e => log(undefined, `background task failed: ${why(e)}`)); return undefined; };
/** Runs a command, reporting an error once (conflicts are reported where they're found). */
async function run(what: string, work: () => unknown) {
	try { return await work(); } catch (e) {
		if (!/Changed on another device/.test(why(e))) fail(sentence(`${what}: ${why(e).replace(/^\w+ \(FileSystemError\): /, '').replace(/^[A-Za-z]+: /, '')}`));
	}
}

// ---------------------------------------------------------------- Addresses

const touch = () => { lastActivity = Date.now(); };
const stateOf = (uri?: vscode.Uri) => (uri?.scheme === SCHEME ? states.get(uri.authority) : undefined);
const unlockedStates = () => [...states.values()].filter((s): s is VState & { vault: Vault } => !!s.vault);
const activeUri = () => vscode.window.activeTextEditor?.document.uri;
const uriIn = (s: VState, p: string) => vscode.Uri.from({ scheme: SCHEME, authority: s.id, path: p });
const noteUri = (s: VState, noteId: string) => { const p = s.vault?.notePaths.get(noteId); return p ? uriIn(s, p) : undefined; };
/** The file or folder at an address, if its sync folder is unlocked. */
function entryAt(uri?: vscode.Uri) {
	const s = stateOf(uri), v = s?.vault, e = v?.lookup(uri!.path);
	return s && v && e ? { s, v, e } : undefined;
}
/** Attachments open read-only at joplin://<id>/.attachments/<attachment id>/<name> (not listed in the Explorer). */
const attachmentUri = (s: VState, res: Resource) => uriIn(s, `/.attachments/${res.id}/${safeName(res.title, res.id)}`);
function attachmentAt(uri: vscode.Uri): { v: Vault; res: Resource } | undefined {
	const v = stateOf(uri)?.vault, res = v?.resources.get(/^\/\.attachments\/([0-9a-f]{32})\//.exec(uri.path)?.[1] ?? '');
	return v && res && !v.lookup(uri.path) ? { v, res } : undefined; // (a notebook named ".attachments" wins)
}
/** "Show Info" pages and earlier versions of notes, by address: kept in memory while shown. */
const pageTexts = new Map<string, string>();
/** On a "Show Info" page, history entries link to empty files, opened as that version beside the note. */
const HISTORY_LINK = /^\/\.history\/([0-9a-f]{32})\/([0-9a-f]{32})$/;
const infoPage = (uri: vscode.Uri) => (uri.path.startsWith('/.info/') ? pageTexts.get(uri.toString()) : HISTORY_LINK.test(uri.path) ? '' : undefined);
const hash = (folder: string) => crypto.createHash('sha256').update(path.resolve(folder).toLowerCase()).digest('hex').substring(0, 24);
/** A sync folder's place in the extension's own storage. */
const storage = (kind: string, folder: string, ext = '') => path.join(context.globalStorageUri.fsPath, kind, hash(folder) + ext);
const fileTime = () => new Date().toISOString().replace(/[:.]/g, '-');
const isIn = (dir: string) => (p: string) => p === `/${dir}` || p.startsWith(`/${dir}/`);
const inTrash = isIn(TRASH_DIR), inConflicts = isIn(CONFLICTS_DIR), inTags = isIn(TAGS_DIR);
const outside = (p: string) => inTrash(p) || inConflicts(p) || inTags(p); // not in a notebook
const parentPath = (p: string) => p.substring(0, p.lastIndexOf('/')) || '/';
/** The notebook a note is in, as shown to the user ("Projects/Sub"). */
const placeOf = (v: Vault, noteId: string) => parentPath(v.notePaths.get(noteId) ?? '').substring(1);
const baseName = (p: string) => p.substring(p.lastIndexOf('/') + 1);
const noteTitleOf = (name: string) => name.replace(/\.(md|html)$/i, '');
const isNoteName = (name: string) => noteTitleOf(name) !== name, isHtmlName = (name: string) => /\.html$/i.test(name);
const child = (dir: vscode.Uri, name: string) => dir.with({ path: `${dir.path === '/' ? '' : dir.path}/${name}` });
const time = (t: number) => new Date(t).toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' });

// ---------------------------------------------------------------- Sync folders in the workspace

// The workspace's own folder list says which sync folders it shows; base32 survives any normalisation of the address.
export const encodeFolder = (folder: string) => base32.stringify(Buffer.from(path.resolve(folder), 'utf8'), { pad: false }).toLowerCase();
export function decodeFolder(authority: string): string | undefined {
	try { const f = /^[a-z2-7]+$/.test(authority || '') ? Buffer.from(base32.parse(authority.toUpperCase(), { loose: true })).toString('utf8') : ''; return path.isAbsolute(f) ? f : undefined; } catch { return undefined; }
}
export const folderUri = (folder: string) => vscode.Uri.from({ scheme: SCHEME, authority: encodeFolder(folder), path: '/' });
const defaultName = (folder: string) => path.basename(path.resolve(folder)) || folder;

export function isJoplinSyncFolder(folder: string): boolean {
	try {
		const info = JSON.parse(fs.readFileSync(path.join(folder, 'info.json'), 'utf8'));
		return info?.version === 3 && Array.isArray(info.masterKeys) && fs.existsSync(path.join(folder, '.resource'));
	} catch { return false; }
}

/** Brings `states` in line with the workspace's joplin:// folders. */
function syncStates() {
	const wanted = new Map<string, vscode.WorkspaceFolder>();
	for (const f of vscode.workspace.workspaceFolders || []) if (f.uri.scheme === SCHEME && decodeFolder(f.uri.authority)) wanted.set(f.uri.authority, f);
	for (const [id, s] of states) if (!wanted.has(id)) { forget(id); background(lockState(s, true)); states.delete(id); }
	for (const [id, f] of wanted) { const s = states.get(id); if (s) s.name = f.name; else newState(id, decodeFolder(id)!, f.name); }
	updateContext();
	notesChanged.fire();
}

const contextValues = new Map<string, string>();
/** Sets what the menus' conditions depend on (only when changed: each is a message to VS Code's window). */
function setContext(key: string, value: unknown) {
	const json = JSON.stringify(value);
	if (contextValues.get(key) !== json) { contextValues.set(key, json); exec('setContext', `eliteSyncopations.${key}`, value); }
}
function updateContext() {
	setContext('unlocked', unlockedStates().length > 0);
	setContext('conflictsNoteGone', unlockedStates().flatMap(({ vault: v }) => [...v.notes.values()].filter(n => n.isConflict && !n.deletedTime && !v.notes.has(n.conflictOriginalId)).map(n => v.notePaths.get(n.id))));
	panel?.update();
}

/** The sync folder a command is for (see Arg), or the only candidate, or one the user picks (or all, if `all` names that choice). */
async function pickStates(arg: Arg | undefined, title: string, candidates: VState[], all?: string): Promise<VState[]> {
	const given = typeof arg === 'string' ? states.get(arg) : arg && 'scheme' in arg ? stateOf(arg) : arg?.s;
	if (given) return [given];
	if (candidates.length <= 1) return candidates;
	const items = candidates.map(s => ({ label: `$(${s.vault ? 'unlock' : 'lock'}) ${s.name}`, description: s.folder, states: [s] }));
	return (await vscode.window.showQuickPick([...(all ? [{ label: all, description: '', states: candidates }] : []), ...items], { title }))?.states ?? [];
}
const pickState = async (arg: Arg | undefined, title: string): Promise<VState | undefined> => (await pickStates(arg, title, [...states.values()]))[0];
/** The same, unlocked first if needed (asking); undefined if it stays locked. */
async function pickOpen(arg: Arg | undefined, title: string): Promise<{ s: VState; v: Vault } | undefined> {
	const s = await pickState(arg, title);
	if (s) await unlock(s);
	return s?.vault ? { s, v: s.vault } : undefined;
}
async function ensureSomeUnlocked() {
	if (!unlockedStates().length) await unlockCommand();
	return unlockedStates().length > 0;
}

const SORT_SETTINGS: Record<keyof SortOptions, string> = { notesField: 'notes.sortBy', notesReverse: 'notes.reverseSortOrder', uncompletedTodosOnTop: 'notes.uncompletedTodosOnTop',
	showCompletedTodos: 'notes.showCompletedTodos', notebooksField: 'notebooks.sortBy', notebooksReverse: 'notebooks.reverseSortOrder', tagsField: 'tags.sortBy', tagsReverse: 'tags.reverseSortOrder' };
const sortOptions = () => Object.fromEntries(Object.entries(SORT_SETTINGS).map(([k, key]) => [k, setting(key)])) as unknown as SortOptions;

/** What VS Code is told when one tree became another: every entry made, gone or changed (its rank or sig). Hidden ones count as absent. */
function treeChanges(before: DirEntry, after: DirEntry, add: (type: vscode.FileChangeType, p: string) => void, p = '') {
	const sub = (e?: Entry) => (e?.kind === 'dir' ? e : newDir(''));
	const one = (name: string, a?: Entry, b?: Entry) => {
		if (a?.hidden) a = undefined;
		if (b?.hidden) b = undefined;
		if (!a !== !b || a?.rank !== b?.rank || a?.sig !== b?.sig) add(!a ? Created : !b ? Deleted : Changed, `${p}/${name}`);
		if (a?.kind === 'dir' || b?.kind === 'dir') treeChanges(sub(a), sub(b), add, `${p}/${name}`);
	};
	for (const [name, a] of before.children) one(name, a, after.children.get(name));
	for (const [name, b] of after.children) if (!before.children.has(name)) one(name, undefined, b);
}

/** Runs a change to a sync folder and tells VS Code which files and folders changed (also if it failed halfway). */
async function changeVault(s: VState, change: () => unknown) {
	const tree = () => s.vault?.root ?? LOCKED_ROOT, before = tree(), paths = s.vault?.notePaths ?? new Map<string, string>(); // (as they are now: a rebuild makes new ones)
	try { await change(); } finally {
		const events: vscode.FileChangeEvent[] = [], add = (type: vscode.FileChangeType, p: string) => { events.push({ type, uri: uriIn(s, p) }); };
		// A note now at another place: its old address leads to it, and its editors follow (saving there mustn't make a copy).
		for (const [id, p] of paths) { const q = s.vault?.notePaths.get(id); if (q && q !== p) redirect(uriIn(s, p), uriIn(s, q)); }
		treeChanges(before, tree(), add);
		if (events.length) { add(Changed, '/'); fileChanges.fire(events); }
		updateContext();
		notesChanged.fire();
		panel?.refreshSoon(!s.vault); // at once when locking, so no results of locked notes stay
	}
}

// ---------------------------------------------------------------- Sync status

const pendingCount = (s?: VState) => [...pendingWrites.values()].filter(p => !s || p.s === s).length;
function noteSaved(s: VState) {
	s.status.saved = Date.now();
	if (!pendingCount(s)) s.status.error = undefined; // saved since: the problem is over
	updateStatus();
}

function statusLine(s: VState): string {
	const { error, saved } = s.status, pending = pendingCount(s);
	return s.unlocking ? 'unlocking…' : !s.vault ? 'locked' : error ? `error at ${time(error.at)}` : pending ? `saving ${count(pending, 'note')}…` : saved ? `saved ${time(saved)}` : 'up to date';
}
/** A sync folder's status in Markdown: its state, changes from other devices, Joplin apps syncing now, the last error. */
const details = (s: VState) => [`**${md(s.name)}**: ${statusLine(s)}`, s.status.incoming && `- From other devices: ${time(s.status.incoming.at)} (${count(s.status.incoming.notes, 'note')})`,
	...(s.status.others ?? []).map(o => `- Now: ${md(o)}`), s.status.error && `- ${md(s.status.error.text)}`].filter(Boolean).join('\n');

/** The status bar: whether changes reached the sync folders; its tooltip says more for each. */
function updateStatus() {
	if (!statusItem) return;
	const all = [...states.values()], error = all.some(s => s.status.error);
	if (!all.length) return statusItem.hide();
	statusItem.text = error ? '$(warning) Notes: error' : all.some(s => s.unlocking) ? '$(sync~spin) Notes: unlocking' : pendingCount() ? '$(sync~spin) Notes: saving'
		: !unlockedStates().length ? '$(lock) Notes: locked' : '$(check) Notes: saved';
	statusItem.backgroundColor = error ? new vscode.ThemeColor('statusBarItem.warningBackground') : undefined;
	statusItem.tooltip = new vscode.MarkdownString(`${all.map(details).join('\n\n')}\n\nClick for the log.`, true);
	statusItem.show();
	panel?.update();
}

/** Other Joplin apps syncing a sync folder now (from Joplin's lock files). */
async function checkOthers(s: VState) {
	if (!s.vault) return;
	const others = await otherClients(s.folder, clientId());
	if (others.join() !== (s.status.others ?? []).join()) { s.status.others = others; updateStatus(); }
}

/** Runs `fn` holding this window's Joplin sync lock. */
const underLock = <T>(v: Vault, fn: () => Promise<T>) => withSyncLock(v, clientId(), fn);
/** This window's name in Joplin's lock files (hex only): an ID of this VS Code profile, plus the process, so two windows count as two writers. */
function clientId(): string {
	let id = context.globalState.get<string>('eliteSyncopations.clientId');
	if (!id) context.globalState.update('eliteSyncopations.clientId', id = crypto.randomBytes(16).toString('hex'));
	return id + process.pid.toString(16).padStart(8, '0');
}

// ---------------------------------------------------------------- Writing

/** Editing needs auto-save within 1 s (unless manualSave): VS Code backs up unsaved editors to disk, unencrypted; a note saved into memory first has nothing to back up. */
function ensureWritable(s: VState, uri = uriIn(s, '/')): Vault {
	if (!s.vault) throw FsError.Unavailable(`"${s.name}" is locked. Run "EliteSyncopations (with Joplin Sync support): Unlock".`);
	const c = vscode.workspace.getConfiguration(undefined, { uri, languageId: 'markdown' }), mode = c.get<string>('files.autoSave'), delay = c.get<number>('files.autoSaveDelay') ?? 1000;
	const problem = setting('manualSave') ? undefined : mode !== 'afterDelay' ? `"files.autoSave" is "${mode}"` : delay > 1000 ? `"files.autoSaveDelay" is ${delay} ms` : undefined;
	if (!problem) return s.vault;
	const message = `Editing needs auto-save within 1000 ms (${problem}); otherwise VS Code backs up unsaved notes unencrypted.`;
	if (Date.now() - unsafeWarned > MINUTE) { // (it comes with every save: said once a minute)
		unsafeWarned = Date.now();
		warn(message, { 'Turn On Auto-Save Here': async () => { await ensureWorkspaceSettings(); info('Auto-save is on. You can edit now.'); } });
	}
	throw FsError.NoPermissions(message);
}
let unsafeWarned = 0;
function writableAt(uri: vscode.Uri) { const s = stateOf(uri); if (!s) throw FsError.FileNotFound(uri); return { s, v: ensureWritable(s, uri) }; }
/** A note's size in bytes, remembered per note and text: VS Code asks often, and a long note takes a while to measure (~20 ms for 30 MB). */
const byteSizes = new WeakMap<Note, { text: string; size: number }>();
const byteSize = (n: Note, text: string) => { let c = byteSizes.get(n); if (c?.text !== text) byteSizes.set(n, c = { text, size: Buffer.byteLength(text) }); return c.size; };

/** Runs write operations on a sync folder under a Joplin sync lock, then updates VS Code's views. */
async function write(s: VState, ops: (v: Vault) => Promise<unknown>) {
	const v = ensureWritable(s);
	await flushPending(s);
	try {
		await changeVault(s, async () => { try { await underLock(v, () => ops(v)); } finally { v.rebuild(); } });
	} catch (e) {
		if (!(e instanceof ConflictError)) { log(s, `could not write: ${why(e)}`, true); throw e; }
		await refresh(s);
		log(s, 'nothing done: changed on another device meanwhile');
		warn(`"${s.name}" changed on another device meanwhile; nothing was done. Try again.`);
		throw FsError.Unavailable('Changed on another device meanwhile; try again.');
	}
	log(s, 'saved changes to the sync folder');
	noteSaved(s);
	scheduleCacheSave(s);
}

/** Refreshes the Explorer's marks of one note: at its place and in its tags' folders. */
function markChanged(s: VState, noteId: string) {
	const uris = [noteUri(s, noteId)], v = s.vault, tags = v && dirAt(v, `/${TAGS_DIR}`);
	for (const d of tags?.children.values() ?? []) if (d.kind === 'dir' && v!.noteTags.get(d.tagId!)?.has(noteId)) for (const e of d.children.values()) if (e.kind === 'note' && e.noteId === noteId) uris.push(uriIn(s, `/${TAGS_DIR}/${d.name}/${e.name}`));
	notesChanged.fire(uris.every(Boolean) ? uris as vscode.Uri[] : undefined);
}

/** Writes a note's draft a few seconds after the last change (so a cloud drive's app isn't asked to upload on every keystroke). */
function scheduleWrite(s: VState, noteId: string) {
	const key = `${s.id}:${noteId}`, old = pendingWrites.get(key);
	clearTimeout(old?.timer);
	pendingWrites.set(key, { s, noteId, timer: setTimeout(() => quiet(flushNote(s, noteId)), WRITE_DELAY) });
	if (!old) { updateStatus(); markChanged(s, noteId); } // its mark: not yet written
}

/** Writes a note's draft. If the note changed elsewhere meanwhile, the latest text becomes a conflict copy. With `rethrow` (manual saving), a failure is thrown. */
async function flushNote(s: VState, noteId: string, rethrow = false) {
	const key = `${s.id}:${noteId}`, p = pendingWrites.get(key);
	if (!p) return;
	clearTimeout(p.timer);
	pendingWrites.delete(key);
	markChanged(s, noteId);
	const v = s.vault, n = v?.notes.get(noteId), draft = v?.drafts.get(noteId);
	if (!v || !n || !draft) return;
	const save = () => underLock(v, () => updateItem(v, noteId, { body: draft.body }));
	const keepBoth = async () => {
		await underLock(v, () => saveConflictCopy(v, n, v.drafts.get(noteId)?.body ?? draft.body)); // all of the text, also what was typed meanwhile
		clearTimeout(pendingWrites.get(key)?.timer);
		pendingWrites.delete(key);
		v.drafts.delete(noteId);
		await refresh(s); // shows the other device's version
		log(s, `${ref(noteId)} also changed elsewhere: yours kept as a conflicting version`);
		warn(`"${n.title}" also changed on another device. Its version is now the note; yours is in ${CONFLICTS_DIR}.`);
		failing.delete(key);
		noteSaved(s);
	};
	try {
		try { await save(); } catch (e) {
			if (!(e instanceof ConflictError)) throw e;
			await changeVault(s, () => v.load(undefined, new Set([fileOf(noteId)])));
			if (!v.written.has(noteId)) { failing.delete(key); return await refresh(s); } // deleted elsewhere: the edit, now an orphan, is kept there as a conflicting version (once)
			if (v.written.get(noteId)!.updatedTime !== n.updatedTime) return await keepBoth(); // edited elsewhere
			await save(); // the same version (only its file's date changed)
		}
		if (v.drafts.get(noteId) === draft) v.drafts.delete(noteId);
		if (v.unlocked) await changeVault(s, () => v.rebuild());
		failing.delete(key);
		log(s, `saved ${ref(noteId)} to the sync folder`); // (no cache save: the next unlock just reads the few notes written since)
		noteSaved(s);
	} catch (e) { // tried again in a few seconds
		log(s, `could not save ${ref(noteId)}: ${why(e)}`, true);
		scheduleWrite(s, noteId);
		scheduleCacheSave(s); // (the encrypted cache keeps unsaved edits too, in case VS Code closes first)
		if (rethrow) throw FsError.Unavailable(`Could not save "${n.title}": ${why(e)}`);
		if (!failing.has(key)) fail(`Could not save "${n.title}": ${sentence(why(e))} Retrying soon.`);
		failing.add(key); // (said once until it works; every try is in the log)
	}
}

const failing = new Set<string>(); // notes whose last write failed

async function flushPending(s?: VState) {
	for (const p of [...pendingWrites.values()]) if (!s || p.s === s) await flushNote(p.s, p.noteId);
}

// ---------------------------------------------------------------- The file system: notes as files, notebooks as folders

const dirAt = (v: Vault, p: string) => { const e = v.lookup(p); return e?.kind === 'dir' ? e : undefined; };
const tagAt = (v: Vault, p: string) => (inTags(p) ? dirAt(v, p)?.tagId : undefined);
/** The notebook a folder stands for: '' for the top level, a folder id, or undefined if notes can't go there. */
const notebookAt = (v: Vault, p: string) => (p === '/' || p === '' ? '' : dirAt(v, p)?.folderId);

/** Where a new note goes when none was given: the active note's notebook, else the last one used, else the first. */
function currentNotebook(s: VState): string | undefined {
	const v = s.vault!, active = activeUri();
	const usable = (p?: string) => { const id = p && !outside(p) ? notebookAt(v, p) : undefined; return id && !v.folders.get(id)?.deletedTime ? id : undefined; };
	return (stateOf(active) === s ? usable(parentPath(active!.path)) : undefined) ?? usable(s.lastNotebook) ?? [...v.root.children.keys()].map(name => usable(`/${name}`)).find(Boolean);
}

// A note made or moved elsewhere than the address asked for: that address leads to it for a while, and editors opened on it
// are replaced. Notes opened from Tags also open at their own place, so a note never has two editors.
const redirects = new Map<string, { to: vscode.Uri; until: number }>();
const aliasOf = (uri: vscode.Uri) => { const r = redirects.get(uri.toString()); return r && r.until > Date.now() ? r.to : undefined; };
function redirectOf(uri: vscode.Uri): vscode.Uri | undefined {
	const at = inTags(uri.path) ? entryAt(uri) : undefined;
	return aliasOf(uri) ?? (at?.e.kind === 'note' ? noteUri(at.s, at.e.noteId) : undefined);
}
let redirecting: NodeJS.Timeout | undefined;
function redirect(from: vscode.Uri, to: vscode.Uri) {
	redirects.set(from.toString(), { to, until: Date.now() + 30_000 });
	redirecting ??= setTimeout(() => { // (once for many: a notebook moved)
		redirecting = undefined;
		for (const [k, r] of redirects) if (r.until < Date.now()) redirects.delete(k);
		background(replaceRedirectedTabs());
	}, 100);
}
async function replaceRedirectedTabs() {
	for (const group of vscode.window.tabGroups.all) for (const tab of group.tabs) {
		const uri = tab.input instanceof vscode.TabInputText ? tab.input.uri : undefined, to = uri?.scheme === SCHEME ? redirectOf(uri) : undefined;
		if (!to || to.toString() === uri!.toString()) continue;
		redirects.delete(uri!.toString());
		await vscode.window.tabGroups.close(tab, true);
		await vscode.window.showTextDocument(to, { viewColumn: group.viewColumn, preview: tab.isPreview });
	}
}
/** Closes the tabs showing matching documents (also in diffs), and with `previews` every Markdown preview (they don't say which note they show). */
async function closeTabs(match: (uri?: vscode.Uri) => boolean, previews = false) {
	const tabs = vscode.window.tabGroups.all.flatMap(g => g.tabs).filter(({ input: i }) => (i instanceof vscode.TabInputTextDiff ? match(i.original) || match(i.modified)
		: i instanceof vscode.TabInputWebview ? previews && /markdown\.preview/i.test(i.viewType) : match((i as { uri?: vscode.Uri } | undefined)?.uri))); // (any other kind with an address: text, or a custom editor, as previews and images can be)
	if (tabs.length) await quiet(vscode.window.tabGroups.close(tabs, true));
}

const fileStat = (size: number, readonly: boolean, mtime = 0, ctime = 0, type = vscode.FileType.File): vscode.FileStat => ({ type, ctime, mtime, size, permissions: readonly ? vscode.FilePermission.Readonly : undefined });
const dirStat = (mtime = 0, readonly = false) => fileStat(0, readonly, mtime, 0, vscode.FileType.Directory);
const NOTEBOOK_PLACE = 'Notebooks go at the top level or inside another notebook.';
const DELETE_FOR_GOOD = 'Delete for Good', forGood = (what: string) => `Delete ${what} from every device, for good?`;

export class JoplinFs implements vscode.FileSystemProvider {
	public onDidChangeFile = fileChanges.event;
	/** The date last reported for each open note, kept while it has unsaved changes: it moves when other notes change, and VS Code would then refuse to save. */
	private reported = new Map<string, number>();

	private find = (v: Vault, uri: vscode.Uri) => v.lookup(uri.path) ?? v.lookup(aliasOf(uri)?.path ?? '\0');
	/** What is at an address (also a note's old one). A locked sync folder (no `v`) holds one file, LOCKED_NAME. */
	private entry(uri: vscode.Uri): { v?: Vault; e: Entry } {
		const s = stateOf(uri), v = s?.vault ?? undefined, e = v ? this.find(v, uri) : s && lookupIn(LOCKED_ROOT, uri.path);
		if (s && !v && !e) ensureWritable(s, uri); // (throws: locked)
		if (!e) throw FsError.FileNotFound(uri);
		return { v, e };
	}

	/** Answers a request made while the sync folder is being unlocked (e.g. tabs restored as VS Code starts) once that's done. It never starts an unlock. */
	private whenReady<T>(uri: vscode.Uri, answer: () => T | Thenable<T>): T | Thenable<T> {
		const s = stateOf(uri), wait = s && !s.vault && !lookupIn(LOCKED_ROOT, uri.path) ? s.unlocking ?? startupUnlock : undefined;
		return wait ? wait.then(answer, answer) : answer();
	}

	public stat(uri: vscode.Uri): vscode.FileStat | Thenable<vscode.FileStat> {
		return this.whenReady(uri, () => {
			const page = infoPage(uri), attachment = attachmentAt(uri);
			if (page !== undefined || attachment) return fileStat(attachment?.res.size ?? Buffer.byteLength(page!), true);
			const { v, e } = this.entry(uri);
			if (!v) { this.reported.clear(); return e.kind === 'dir' ? dirStat() : fileStat(LOCKED_TEXT.length, true); }
			let mtime = v.mtimeOf(e);
			if (e.kind === 'dir') return dirStat(mtime, inTrash(uri.path));
			const key = uri.toString(), doc = vscode.workspace.textDocuments.find(d => d.uri.toString() === key), last = this.reported.get(key), n = v.notes.get(e.noteId)!;
			if (doc?.isDirty && last !== undefined) mtime = last; else if (doc) this.reported.set(key, mtime); else this.reported.delete(key);
			return fileStat(byteSize(n, v.noteText(n)), inTrash(uri.path) || n.locked, mtime, n.createdTime);
		});
	}

	public readDirectory(uri: vscode.Uri): [string, vscode.FileType][] | Thenable<[string, vscode.FileType][]> {
		return this.whenReady(uri, () => {
			const { e } = this.entry(uri);
			if (e.kind !== 'dir') throw FsError.FileNotADirectory(uri);
			return [...e.children.values()].filter(c => !c.hidden).map((c): [string, vscode.FileType] => [c.name, c.kind === 'dir' ? vscode.FileType.Directory : vscode.FileType.File]);
		});
	}

	public readFile(uri: vscode.Uri): Uint8Array | Thenable<Uint8Array> {
		return this.whenReady<Uint8Array>(uri, () => {
			const page = infoPage(uri), attachment = attachmentAt(uri);
			if (page !== undefined) return Buffer.from(page, 'utf8');
			if (attachment) return attachment.v.resourceData(attachment.res.id); // decrypted in memory, for VS Code's own viewers
			touch();
			const { v, e } = this.entry(uri);
			if (e.kind !== 'note') throw FsError.FileIsADirectory(uri);
			if (!v) background(unlock(stateOf(uri)!));
			return Buffer.from(v ? v.noteText(v.notes.get(e.noteId)!) : LOCKED_TEXT, 'utf8');
		});
	}

	public watch(): vscode.Disposable { return new vscode.Disposable(() => undefined); }

	public async writeFile(uri: vscode.Uri, content: Uint8Array, opts: { create: boolean; overwrite: boolean }) {
		touch();
		const { s, v } = writableAt(uri), e = this.find(v, uri), text = Buffer.from(content.buffer, content.byteOffset, content.byteLength).toString('utf8'); // (decoded where it is: no copy of a long note's bytes)
		if (e) {
			if (e.kind === 'dir') throw FsError.FileIsADirectory(uri);
			if (!opts.overwrite) throw FsError.FileExists(uri);
			if (inTrash(uri.path)) throw FsError.NoPermissions('Notes in the Trash can\'t be edited; restore it first.');
			const n = v.notes.get(e.noteId)!;
			if (n.locked) throw FsError.NoPermissions('Locked with its own password: edit it in Joplin.');
			if (text !== n.body) { v.setDraft(n.id, text); panel?.refreshSoon(); scheduleWrite(s, n.id); } // no other file changed
			if (setting('manualSave')) await flushNote(s, n.id, true); // Ctrl+S writes the encrypted note now
			return;
		}
		if (!opts.create) throw FsError.FileNotFound(uri);
		if (content.includes(0) || !isUtf8(content)) throw FsError.NoPermissions('Not a note: drop or paste files into a note, or use "Attach File…", to attach them.'); // (binary: e.g. another extension copying an image here)
		// A new note: outside a notebook, it goes into the current one (or a new "Main"); in a tag's folder, it gets that tag.
		const name = baseName(uri.path), dir = parentPath(uri.path), tagId = tagAt(v, dir), notebook = (outside(dir) ? undefined : notebookAt(v, dir)) || currentNotebook(s);
		let id = '';
		await write(s, async w => {
			id = (await createNote(w, notebook || (await createFolder(w, '', 'Main')).id, noteTitleOf(name), text, { html: isHtmlName(name) })).id;
			if (tagId) await addTag(w, id, tagId);
		});
		const real = noteUri(s, id);
		if (real && real.path !== uri.path) redirect(uri, real);
	}

	public async createDirectory(uri: vscode.Uri) {
		const { s, v } = writableAt(uri), dir = parentPath(uri.path), name = baseName(uri.path), parentId = notebookAt(v, dir);
		if (v.lookup(uri.path)) throw FsError.FileExists(uri);
		if (dir === `/${TAGS_DIR}`) return write(s, w => createTag(w, name)); // a new folder in Tags is a new tag
		if (parentId === undefined || outside(dir)) throw FsError.NoPermissions(inTags(dir) ? 'Tags can\'t be inside other tags.' : NOTEBOOK_PLACE);
		await write(s, w => createFolder(w, parentId, name));
	}

	/** Moves to the Trash; in the Trash, deletes for good; in Tags, removes the tag. What can't be undone is confirmed here: VS Code's own question is off. */
	public async delete(uri: vscode.Uri) {
		const { s, v } = writableAt(uri), e = v.lookup(uri.path), tagId = tagAt(v, e?.kind === 'dir' ? uri.path : parentPath(uri.path));
		if (!e) throw FsError.FileNotFound(uri);
		const id = e.kind === 'note' ? e.noteId : e.folderId, sure = async (question: string, yes: string) => { if (!(await confirm(question, yes))) throw FsError.Unavailable('Not deleted.'); };
		if (uri.path === `/${TRASH_DIR}`) { if (!(await emptyTrash(s))) throw FsError.Unavailable('Not deleted.'); return; }
		if (tagId && e.kind === 'note') return write(s, w => removeTag(w, e.noteId, tagId));
		if (tagId) { await sure(`Delete the tag "${e.name}"? It's removed from every note.`, 'Delete Tag'); return write(s, w => deleteTag(w, tagId)); }
		if (!id) throw FsError.NoPermissions('This folder can\'t be deleted.');
		if (!inTrash(uri.path)) return write(s, w => trash(w, id));
		await sure(forGood(`"${e.name}"${e.kind === 'dir' ? ' and its contents' : ''}`), DELETE_FOR_GOOD);
		await write(s, w => deletePermanently(w, id));
	}

	/** Renames and moves; into or out of the Trash deletes or restores; out of Conflicts makes an ordinary note; see renameInTags. */
	public async rename(from: vscode.Uri, to: vscode.Uri, opts: { overwrite: boolean }) {
		const s = stateOf(from);
		if (!s || stateOf(to) !== s) throw FsError.NoPermissions('Notes can only move within their sync folder.');
		const v = ensureWritable(s, from);
		await flushPending(s);
		const src = v.lookup(from.path), fromDir = parentPath(from.path), toDir = parentPath(to.path), newName = baseName(to.path);
		if (!src) throw FsError.FileNotFound(from);
		if (v.lookup(to.path) && from.path !== to.path) throw opts.overwrite ? FsError.NoPermissions('Choose a name that isn\'t taken.') : FsError.FileExists(to);
		if (src.kind === 'note' && !isNoteName(newName)) throw FsError.NoPermissions('Note names end in .md or .html.');
		if (inTags(from.path) || inTags(toDir)) return renameInTags(s, v, src, from, to);
		const id = (src.kind === 'note' ? src.noteId : src.folderId) ?? '', item = v.notes.get(id) ?? v.folders.get(id), restoring = inTrash(fromDir);
		if (!item) throw FsError.NoPermissions('This folder can\'t be renamed or moved.');
		if (inConflicts(toDir) && !inConflicts(fromDir)) throw FsError.NoPermissions(`Notes can't be moved into ${CONFLICTS_DIR}.`);
		if (inTrash(toDir) && !restoring) {
			if (toDir !== `/${TRASH_DIR}`) throw FsError.NoPermissions('Move it onto the Trash itself.');
			return write(s, w => trash(w, id));
		}
		const parentId = notebookAt(v, toDir);
		if (parentId === undefined || (src.kind === 'note' && !parentId)) throw FsError.NoPermissions(src.kind === 'note' ? 'Notes go inside a notebook.' : NOTEBOOK_PLACE);
		if (src.kind === 'dir' && `${to.path}/`.startsWith(`${from.path}/`)) throw FsError.NoPermissions('A notebook can\'t be moved into itself.');
		const changes: NoteChanges = { ...(parentId !== item.parentId && !restoring ? { parentId } : {}), ...(baseName(from.path) !== newName ? { title: src.kind === 'note' ? noteTitleOf(newName) : newName } : {}),
			...(src.kind === 'note' && inConflicts(fromDir) ? { notConflict: true } : {}) };
		await write(s, async w => {
			if (restoring) await restore(w, id, parentId);
			if (Object.keys(changes).length) await updateItem(w, id, changes);
		});
	}
}

/** In Tags: a tag's folder renamed renames the tag; a note dropped on one gets that tag (and loses the one it came from); dragged into a notebook, it moves there. */
async function renameInTags(s: VState, v: Vault, src: Entry, from: vscode.Uri, to: vscode.Uri) {
	const fromDir = parentPath(from.path), toDir = parentPath(to.path), newName = baseName(to.path);
	if (src.kind === 'dir') {
		const tagId = src.tagId, same = tagNamed(v, newName);
		if (!tagId || fromDir !== toDir) throw FsError.NoPermissions(tagId ? 'A tag\'s folder can only be renamed.' : 'Notebooks can\'t go into Tags.');
		if (same && same.id !== tagId) throw FsError.NoPermissions(`There is already a tag "${newName}".`);
		return write(s, w => updateItem(w, tagId, { title: newName }));
	}
	const { noteId } = src, toTag = tagAt(v, toDir), fromTag = tagAt(v, fromDir), parentId = outside(toDir) ? undefined : notebookAt(v, toDir);
	if (fromDir === toDir) return write(s, w => updateItem(w, noteId, { title: noteTitleOf(newName) }));
	if (!inTags(toDir)) {
		if (!parentId) throw FsError.NoPermissions('From Tags, move a note into a notebook or onto another tag.');
		return write(s, w => updateItem(w, noteId, { parentId }));
	}
	if (!toTag) throw FsError.NoPermissions('Drop the note on a tag\'s folder.');
	if (inTrash(fromDir)) throw FsError.NoPermissions('Restore the note first.');
	await write(s, async w => {
		if (!w.noteTags.get(toTag)?.has(noteId)) await addTag(w, noteId, toTag);
		if (fromTag) await removeTag(w, noteId, fromTag);
	});
}

/** Deletes everything in the Trash for good, once confirmed; true if it did. */
async function emptyTrash(s: VState): Promise<boolean> {
	const entries = [...(s.vault && dirAt(s.vault, `/${TRASH_DIR}`))?.children.values() ?? []];
	if (!entries.length) info('The Trash is empty.');
	if (!entries.length || !(await confirm(forGood(`the ${count(entries.length, 'item')} in the Trash`), 'Empty Trash'))) return false;
	await write(s, w => deletePermanently(w, ...entries.map(c => (c.kind === 'note' ? c.noteId : c.folderId)!)));
	return true;
}

// ---------------------------------------------------------------- Marks in the Explorer and the status bar

/** A notebook's icon as set in Joplin: an emoji, an image, or a Font Awesome icon. */
function folderIcon(v: Vault, folderId?: string): { type?: number; emoji?: string } | undefined {
	try { const i = JSON.parse((folderId && v.folders.get(folderId)?.icon) || 'null'); return i && typeof i === 'object' ? i : undefined; } catch { return undefined; }
}
/** For a conflicting version: its note, if it still exists (not in the Trash). */
function original(v: Vault, copy: Note): Note | undefined {
	const n = copy.conflictOriginalId ? v.notes.get(copy.conflictOriginalId) : undefined;
	return n && !n.deletedTime ? n : undefined;
}

let graphemes: Intl.Segmenter | undefined; // (made when first needed: it takes ~20 ms)
const attachmentCounts = new WeakMap<Note, number>(); // per version of a note (a new text is a new object)
/** How many different attachments a note links to. */
function attachmentCount(v: Vault, n: Note): number {
	let c = attachmentCounts.get(n);
	if (c === undefined) attachmentCounts.set(n, c = linkedIds(n.body).filter(id => v.resources.has(id)).length);
	return c;
}

/** The Explorer's badges and tooltips. */
export class JoplinDecorations implements vscode.FileDecorationProvider {
	public onDidChangeFileDecorations = notesChanged.event as vscode.Event<vscode.Uri[] | undefined>;
	public provideFileDecoration(uri: vscode.Uri): vscode.FileDecoration | undefined {
		const at = entryAt(uri);
		if (!at) return undefined;
		const { s, v, e } = at;
		if (e.kind === 'dir') {
			if (e.tagId) { const n = e.children.size; return { badge: n > 99 ? '99' : String(n), tooltip: `${count(n, 'note')} with this tag` }; }
			const icon = folderIcon(v, e.folderId), emoji = icon?.type === 2 || icon?.type === 3 ? undefined : icon?.emoji;
			return emoji && [...(graphemes ??= new Intl.Segmenter(undefined, { granularity: 'grapheme' })).segment(emoji)].length === 1 ? { badge: emoji, tooltip: `Notebook icon ${emoji}` } : undefined;
		}
		const n = v.notes.get(e.noteId)!, o = n.isConflict ? original(v, n) : undefined;
		const [conflictBadge, conflict] = !n.isConflict ? [] : !o ? ['✕', v.notes.has(n.conflictOriginalId) ? 'note in the Trash' : 'note deleted for good'] : o.body === n.body ? ['=', 'same as the current version'] : ['≠', 'differs from the current version'];
		const pending = pendingWrites.has(`${s.id}:${n.id}`), tags = v.tagTitles(n.id), attachments = attachmentCount(v, n), pinned = v.pinned.has(n.id), overdue = n.isTodo && !n.todoCompleted && n.todoDue > 0 && n.todoDue < Date.now();
		const tooltip = [pending && 'Not yet saved', conflict && `Conflicting version: ${conflict}`, n.isTodo && (n.todoCompleted ? 'To-do: done' : 'To-do'), n.isTodo && n.todoDue && `${overdue ? 'Overdue since' : 'Due'} ${dateTime(n.todoDue)}`,
			n.locked && 'Locked in Joplin', pinned && 'Pinned', attachments && `${CLIP} ${count(attachments, 'attachment')}`, tags.length && `Tags: ${tags.join(', ')}`, `Created ${dateTime(n.createdTime)}`, `Updated ${dateTime(n.updatedTime)}`].filter(Boolean).join(' · ');
		const badge = pending ? '●' : conflictBadge ?? (n.locked ? '🔒' : n.isTodo ? (n.todoCompleted ? '✓' : '☐') : pinned ? PIN : attachments ? CLIP : undefined);
		return { badge, tooltip, color: pending ? new vscode.ThemeColor('gitDecoration.modifiedResourceForeground') : overdue ? new vscode.ThemeColor('list.errorForeground') : undefined };
	}
}

/** Status bar: the tags of the note in the active editor; click to edit them. */
function updateTagStatus() {
	const at = entryAt(activeUri());
	if (!tagStatus) return;
	if (at?.e.kind !== 'note') { tagStatus.text = ''; return tagStatus.hide(); } // (no tag names kept once locked)
	Object.assign(tagStatus, { text: `$(tag) ${at.v.tagTitles(at.e.noteId).join(', ') || 'No tags'}`, tooltip: 'Tags of this note: click to edit', command: 'eliteSyncopations.editTags' }).show();
}

// ---------------------------------------------------------------- The EliteSyncopations (with Joplin Sync support) section: sync folders, search, commands

/** A row of the section: what VS Code shows, the rows under it (made when it's opened), and the sync folder it stands for. */
type Row = vscode.TreeItem & { children?: () => Row[]; s?: VState };
const row = (label: string | vscode.TreeItemLabel, icon: string | undefined, more: Partial<Row> = {}, open = true): Row => Object.assign(
	new vscode.TreeItem(label, !more.children ? vscode.TreeItemCollapsibleState.None : open ? vscode.TreeItemCollapsibleState.Expanded : vscode.TreeItemCollapsibleState.Collapsed), icon ? { iconPath: new vscode.ThemeIcon(icon) } : {}, more);
const does = (command: string, ...args: unknown[]): vscode.Command => ({ title: '', command, arguments: args });
const opens = (uri?: vscode.Uri, options?: vscode.TextDocumentShowOptions) => (uri ? does('vscode.open', uri, options) : undefined);
/** One of the extension's commands, as declared in package.json: its name and icon are only there. */
const declared = (command: string) => (context.extension.packageJSON.contributes.commands as { command: string; title: string; icon: string }[]).find(c => c.command === `eliteSyncopations.${command}`)!;
const act = (command: string, args: unknown[] = [], label?: string) => { const c = declared(command); return row(label ?? c.title, c.icon.slice(2, -1), { command: does(c.command, ...args) }); };
const acts = (...commands: string[]) => commands.map(c => act(c));
const group = (id: string, label: string, icon: string, rows: Row[], more: Partial<Row> = {}, open = true) => row(label, icon, { id, children: () => rows, ...more }, open);
let nativeSearchOn = false;
/** Whether this build declares VS Code's proposed search APIs: the GitHub build does, the Marketplace build can't. */
let nativeSearchAvailable = false;

export class Panel implements vscode.TreeDataProvider<Row> {
	private changes = new vscode.EventEmitter<void>();
	public onDidChangeTreeData = this.changes.event;
	public query = '';
	public options: SearchOptions = { caseSensitive: false, wholeWord: false, regex: false, includeTrash: false };
	private results: { s: VState; r: NoteResult }[] = [];
	private summary = '';
	private runs = 0;
	private timer?: NodeJS.Timeout;
	private pending?: NodeJS.Timeout;

	public run(query: string, options = this.options) { this.query = query; this.options = options; background(this.search()); }
	public update() { this.pending ??= setTimeout(() => { this.pending = undefined; this.changes.fire(); }, 30); } // several changes at once: drawn once

	/** Searches again after changes, at most once a second; at once if asked (when locking). */
	public refreshSoon(now = false) {
		if (!this.query) return;
		clearTimeout(this.timer);
		if (now) this.run(this.query); else this.timer = setTimeout(() => this.run(this.query), 1000);
	}

	private async search() {
		const open = unlockedStates(), run = ++this.runs, results: typeof this.results = [], o = this.options;
		this.results = this.results.filter(x => x.s.vault); // a locked folder's results go at once, not after the search
		this.changes.fire();
		let total = 0, truncated = false, error: string | undefined;
		if (this.query) for (const s of open) {
			const f = o.regex ? { text: this.query } : parseFilters(this.query, s.vault), r = await searchNotes(s.vault, f.text, o, { include: f.test }); // (a regular expression is taken as it is)
			if (run !== this.runs) return; // a newer search started meanwhile
			if (!states.get(s.id)?.vault) continue; // locked meanwhile: none of its notes shown
			error ??= r.error; total += r.total; truncated ||= r.truncated;
			for (const nr of r.notes) results.push({ s, r: nr });
		}
		this.results = results;
		const locked = states.size - open.length, flags = SEARCH_OPTIONS.filter(x => o[x.key]).map(x => x.short).join(', ');
		this.summary = error ?? `${count(total)} in ${count(results.length, 'note')}${flags ? ` (${flags})` : ''}${truncated ? ', partial' : ''}${locked ? `, ${locked} locked` : ''}`;
		this.changes.fire();
	}

	public getTreeItem(r: Row) { return r; }
	/** Search and Settings first, then most used; rarely used under Tools. */
	public getChildren(r?: Row): Row[] {
		if (r) return r.children?.() ?? [];
		return [this.searchRow(), row('Settings', 'gear', { command: does('workbench.action.openSettings', `@ext:${context.extension.id}`) }),
			group('folders', 'Sync Folders', 'repo', [...[...states.values()].map(s => row(s.name, s.vault ? 'unlock' : 'lock', { s, description: statusLine(s), contextValue: s.vault ? 'vault.open' : 'vault.locked',
				tooltip: new vscode.MarkdownString(`${details(s)}\n\n${md(s.folder)}`), command: does(`eliteSyncopations.${s.vault ? 'showLog' : 'unlockFolder'}`, s.id) })), ...acts('addSyncFolder', 'createVault', 'managePasskeys', 'showLog')]),
			...this.currentNote(), group('new', 'New', 'add', acts('newNote', 'newTodo', 'newNotebook')),
			group('tools', 'Tools', 'tools', acts('importMarkdown', 'exportMarkdown', 'cleanAttachments', 'restoreAttachments', ...(nativeSearchOn || !nativeSearchAvailable ? [] : ['enableNativeSearch'])), { description: 'import, export, attachments' }, false)];
	}

	/** The note in the active editor, with its commands. */
	private currentNote(): Row[] {
		const { t, n } = noteOf();
		if (!t || !n || inTrash(t.uri.path)) return [];
		const tags = t.v.tagTitles(n.id), links = backlinks(t.v, n.id), pinned = t.v.pinned.has(n.id);
		return [group('current', 'Current Note', 'note', [act('toggleTodo', [], n.isTodo ? (n.todoCompleted ? 'Mark as Not Done' : 'Mark as Done') : 'Make a To-do'), ...(n.isTodo ? [act('setDueDate', [], n.todoDue ? `Due ${dateTime(n.todoDue)}…` : undefined)] : []),
			act('togglePin', [], pinned ? 'Unpin' : 'Pin to Top'), ...acts('editTags', 'attachFile', 'showHistory'), act('showInfo', [t.uri]), act('copyLink'), act('exportMarkdown', [t.uri]),
			...(sortOptions().notesField === 'custom' || pinned ? acts('moveUp', 'moveDown') : []),
			...(links.length ? [group('links', `Linked from ${count(links.length, 'note')}`, 'references', links.map(x => row(x.title || 'Untitled', 'note', { command: opens(noteUri(t.s, x.id)) })), {}, false)] : []),
			...acts('moveItem', 'renameItem', 'trashItem')], { description: n.title, tooltip: tags.length ? `Tags: ${tags.join(', ')}` : 'No tags' })];
	}

	private searchRow() {
		const found = () => this.results.flatMap(({ s, r: { note, matches } }) => {
			const uri = noteUri(s, note.id), id = `s:${s.id}:${note.id}`;
			return uri ? [row(note.title || 'Untitled', undefined, { id, resourceUri: uri, command: opens(uri), description: `${matches.length || ''}  ${placeOf(s.vault!, note.id)}`.trim(),
				children: matches.length ? () => matches.map(m => this.matchRow(uri, id, m)) : undefined })] : [];
		});
		return row(this.query ? `“${this.query}”` : 'Search…', 'search', { id: `search:${this.query}`, description: this.query ? this.summary : 'titles and text', contextValue: this.query ? 'search.done' : 'search',
			command: does('eliteSyncopations.searchAll'), children: this.results.length ? found : undefined });
	}
	private matchRow(uri: vscode.Uri, id: string, m: LineMatch) {
		const text = m.text.trim(), lead = m.text.length - m.text.trimStart().length, prefix = m.textOffset > 0 || lead > 0 ? '…' : '', from = m.start - m.textOffset - lead + prefix.length;
		return row({ label: prefix + text, highlights: [[Math.max(prefix.length, from), Math.min(prefix.length + text.length, from + m.end - m.start)]] }, undefined,
			{ id: `${id}:${m.line}:${m.start}`, description: `line ${m.line + 1}`, command: opens(uri, { selection: new vscode.Range(m.line, m.start, m.line, m.end), preview: true }) });
	}
}

const SEARCH_OPTIONS: { key: keyof SearchOptions; icon: string; name: string; short: string }[] = [{ key: 'caseSensitive', icon: 'case-sensitive', name: 'Match Case', short: 'case' }, { key: 'wholeWord', icon: 'whole-word', name: 'Match Whole Word', short: 'word' },
	{ key: 'regex', icon: 'regex', name: 'Use Regular Expression', short: 'regex' }, { key: 'includeTrash', icon: 'trash', name: 'Include the Trash', short: 'trash' }];
/** Search: a search box with VS Code's toggles; results in the extension's section. */
async function searchAll() {
	touch();
	if (!setting('showSection')) return quickSearch(); // its results would go to the hidden section
	if (!(await ensureSomeUnlocked())) return;
	const tree = panel!, o = { ...tree.options }, input = vscode.window.createInputBox(), ed = vscode.window.activeTextEditor;
	const show = () => {
		input.buttons = SEARCH_OPTIONS.map(({ key, icon, name }) => ({ iconPath: new vscode.ThemeIcon(icon), tooltip: `${name}: ${o[key] ? 'on' : 'off'}`, key }));
		input.prompt = SEARCH_OPTIONS.filter(x => o[x.key]).map(x => x.name).join(' · ') || undefined;
	};
	Object.assign(input, { title: 'Search in all Joplin notes', placeholder: 'Text, or Joplin filters: tag:work notebook:books type:todo due:day+0 -tag:done …',
		value: ed && stateOf(ed.document.uri) && !ed.selection.isEmpty ? ed.document.getText(ed.selection).split('\n')[0] : tree.query });
	show();
	input.onDidTriggerButton(b => { const { key } = b as unknown as { key: keyof SearchOptions }; o[key] = !o[key]; show(); });
	input.onDidAccept(() => { input.hide(); tree.run(input.value, o); exec('eliteSyncopations.panel.focus'); });
	input.onDidHide(() => input.dispose());
	input.show();
}

/** Go to Note: type words (all must match a note's title or text), pick a note. */
async function quickSearch() {
	touch();
	if (!(await ensureSomeUnlocked())) return;
	type Item = vscode.QuickPickItem & { s: VState; noteId: string; line: number };
	const qp = vscode.window.createQuickPick<Item>();
	Object.assign(qp, { placeholder: 'Words in the title or text, or filters such as tag:work notebook:books', matchOnDescription: true, matchOnDetail: true });
	const all = unlockedStates().map(s => ({ s, v: s.vault, notes: [...s.vault.notes.values()].filter(x => !x.deletedTime).sort(s.vault.compareNotes) })); // sorted once, not per keystroke
	const search = (query: string) => {
		const items: Item[] = [];
		for (const { s, v, notes } of all) {
			const { text, test } = parseFilters(query, v), words = wordRegexes(text);
			for (const n of notes) {
				if (items.length >= 300) break;
				if (test && !test(n)) continue;
				const at = words.map(r => n.body.search(r)); // (each word looked for once in the text, also for where it is)
				if (!words.every((r, k) => at[k] >= 0 || r.test(n.title))) continue;
				const first = Math.min(...at.filter(i => i >= 0)), found = Number.isFinite(first), end = found ? n.body.indexOf('\n', first) : 0;
				let line = 0; // (counted in place, for long notes)
				for (let i = found ? n.body.indexOf('\n') : -1; i >= 0 && i < first; i = n.body.indexOf('\n', i + 1)) line++;
				items.push({ label: n.title || 'Untitled', description: `${states.size > 1 ? `${s.name}: ` : ''}${placeOf(v, n.id)}`, alwaysShow: true, s, noteId: n.id, line,
					detail: found ? n.body.substring(first && n.body.lastIndexOf('\n', first - 1) + 1, end < 0 ? undefined : end).trim().substring(0, 160) : '' });
			}
		}
		qp.items = items;
	};
	qp.onDidChangeValue(search);
	search('');
	const sel = (await quickPick(qp))?.[0], uri = sel && noteUri(sel.s, sel.noteId);
	if (uri) await vscode.window.showTextDocument(uri, { selection: new vscode.Range(sel.line, 0, sel.line, 0), preview: false });
}

/** A quick pick that resolves with the accepted items (undefined if dismissed). */
function quickPick<T extends vscode.QuickPickItem>(qp: vscode.QuickPick<T>): Promise<readonly T[] | undefined> {
	return new Promise(resolve => {
		qp.onDidAccept(() => { resolve(qp.selectedItems); qp.hide(); });
		qp.onDidHide(() => { resolve(undefined); qp.dispose(); });
		qp.show();
	});
}

// VS Code's Search view and Quick Open, through its "proposed" APIs (only for extensions named in argv.json); called once per sync folder.
export const nativeSearch = {
	async provideTextSearchResults(query: any, options: any, progress: vscode.Progress<any>, token: vscode.CancellationToken) {
		const s = stateOf(options.folder), v = s?.vault;
		if (!v) return { limitHit: false, message: { text: `${s ? `"${s.name}"` : 'This sync folder'} is locked.`, type: 2 } };
		touch();
		const [includes, excludes] = [options.includes, options.excludes].map((g: string[] = []) => g.map(globMatcher)), max = options.maxResults || 20000;
		const r = await searchNotes(v, query.pattern, { caseSensitive: !!query.isCaseSensitive, wholeWord: !!query.isWordMatch, regex: !!query.isRegExp, includeTrash: true }, {
			maxMatches: max + 1, cancelled: () => token.isCancellationRequested,
			include: n => {
				const p = v.notePaths.get(n.id), rel = p?.substring(1) ?? '';
				return !!p && !v.lookup(p)?.hidden && (!includes.length || includes.some(m => m(rel))) && !excludes.some(m => m(rel));
			},
		});
		let found = 0;
		for (const nr of r.notes) {
			const uri = noteUri(s, nr.note.id);
			if (uri) for (const m of nr.matches) if (found++ < max) progress.report({ uri, ranges: new vscode.Range(m.line, m.start, m.line, m.end), preview: { text: m.text, matches: new vscode.Range(0, m.start - m.textOffset, 0, Math.min(m.text.length, m.end - m.textOffset)) } });
		}
		const text = r.error ?? (r.truncated && !r.notes.length ? 'The search took too long and was stopped.' : undefined);
		return { limitHit: r.truncated || found > max, message: text && { text, type: 2 } };
	},
	provideFileSearchResults(query: any, options: any, token: vscode.CancellationToken) {
		const s = stateOf(options.folder), v = s?.vault, pattern = String(query.pattern || '').toLowerCase().replace(/\s+/g, ''), out: vscode.Uri[] = [];
		for (const [id, p] of v?.notePaths ?? []) {
			if (token.isCancellationRequested || out.length >= (options.maxResults || 2000)) break;
			const name = p.toLowerCase();
			let i = 0; // loose match (letters in order); VS Code ranks the results itself
			for (const ch of pattern) { i = name.indexOf(ch, i); if (i < 0) break; i++; }
			if (i >= 0 && !v!.lookup(p)?.hidden) out.push(noteUri(s!, id)!);
		}
		return out;
	},
};

function registerNativeSearch(): boolean {
	const ws = vscode.workspace as any;
	try { context.subscriptions.push(ws.registerTextSearchProvider(SCHEME, nativeSearch), ws.registerFileSearchProvider(SCHEME, nativeSearch)); return true; } catch (e) { log(undefined, `VS Code's own Search can't search notes: ${why(e)}`); return false; }
}

/** Opens VS Code's argv.json and, with the user's consent, adds this extension to "enable-proposed-api". */
async function setUpNativeSearch() {
	const id = context.extension.id, quit = { 'Quit VS Code': () => exec('workbench.action.quit') };
	await exec('workbench.action.configureRuntimeArguments');
	const doc = vscode.window.activeTextEditor?.document;
	if (!doc || !/argv\.json$/i.test(doc.fileName)) {
		await vscode.env.clipboard.writeText(`"enable-proposed-api": ["${id}"],`);
		return warn('Run "Preferences: Configure Runtime Arguments", paste the copied line inside the braces, and restart VS Code.');
	}
	const text = doc.getText(), arr = /"enable-proposed-api"\s*:\s*\[([^\]]*)\]/.exec(text), brace = text.indexOf('{'), edit = new vscode.WorkspaceEdit();
	if (arr?.[1].includes(`"${id}"`)) return info('Already set up. Quit VS Code (every window) and start it again.', quit);
	if (!arr && brace < 0) return fail('argv.json isn\'t a JSON object; add the line by hand.');
	if (!(await confirm(`Add "${id}" to "enable-proposed-api" so VS Code's Search and Quick Open find notes?`, 'Add It'))) return;
	if (arr) edit.insert(doc.uri, doc.positionAt(arr.index + arr[0].indexOf('[') + 1), `"${id}"${arr[1].trim() ? ', ' : ''}`);
	else edit.insert(doc.uri, doc.positionAt(brace + 1), `\n\t// Lets EliteSyncopations (with Joplin Sync support) feed VS Code's Search view and Quick Open\n\t"enable-proposed-api": ["${id}"],`);
	await vscode.workspace.applyEdit(edit);
	await doc.save();
	info('Done. Quit VS Code (every window) and start it again.', quit);
}

// ---------------------------------------------------------------- The notes workspace

/**
 * The notes workspace's settings: Joplin's line endings and order, no Git, auto-save (or, with manual saving, no hot exit, so
 * unsaved notes aren't kept on disk at closing), no VS Code delete question (it says "permanently"; see JoplinFs.delete).
 * `undefined` removes a setting from the workspace.
 */
function workspaceSettings(): Record<string, unknown> {
	const manual = setting<boolean>('manualSave'), schemes = vscode.workspace.getConfiguration().get<string[]>('cSpell.allowedSchemas') ?? [];
	return {
		'files.eol': '\n', 'explorer.confirmDelete': false, 'explorer.sortOrder': 'modified', 'explorer.sortOrderReverse': false, 'git.enabled': false, 'git.autoRepositoryDetection': false, 'markdown.editor.drop.enabled': 'never', 'markdown.editor.filePaste.enabled': 'never', 'markdown.validate.enabled': false,
		'search.exclude': { [`${TRASH_DIR}/**`]: true }, 'files.autoSave': manual ? 'off' : 'afterDelay', 'files.autoSaveDelay': manual ? undefined : Math.min(1000, Math.max(100, setting<number>('autoSaveDelay'))), 'files.autoSaveWorkspaceFilesOnly': manual ? undefined : true,
		...(manual ? { 'files.hotExit': 'off' } : {}),
		...(vscode.extensions.getExtension('streetsidesoftware.code-spell-checker') && !schemes.includes(SCHEME) ? { 'cSpell.allowedSchemas': [...schemes, SCHEME] } : {}),
	};
}

/** Puts those settings into the workspace file (saved, or untitled); never into a .vscode folder. Objects are merged with the user's. */
async function ensureWorkspaceSettings() {
	if (!vscode.workspace.workspaceFile) return;
	const c = vscode.workspace.getConfiguration(), isObject = (x: unknown): x is object => !!x && typeof x === 'object' && !Array.isArray(x);
	for (const [key, ours] of Object.entries(workspaceSettings())) {
		const current = c.inspect(key)?.workspaceValue, value = isObject(ours) ? { ...(isObject(current) ? current : {}), ...ours } : ours;
		if (JSON.stringify(current) !== JSON.stringify(value)) await quiet(c.update(key, value, vscode.ConfigurationTarget.Workspace));
	}
}

/** Manual saving turned on (once the user accepts VS Code's unencrypted backups) or off. */
async function manualSaveChanged() {
	const manual = setting('manualSave'), c = vscode.workspace.getConfiguration();
	if (manual && !(await confirm('Save notes yourself with Ctrl+S?', 'Save Manually', 'Until you save, VS Code keeps an unencrypted backup of unsaved notes on this computer (for every unsaved file; it can\'t be turned off).'))) {
		return cfg().update('manualSave', false, vscode.ConfigurationTarget.Global);
	}
	if (!manual && c.inspect('files.hotExit')?.workspaceValue === 'off') await c.update('files.hotExit', undefined, vscode.ConfigurationTarget.Workspace);
	await ensureWorkspaceSettings();
}

type Named = { folder: string; name: string };
const writeWorkspace = (file: vscode.Uri, folders: Named[]) => vscode.workspace.fs.writeFile(file, Buffer.from(JSON.stringify({ folders: folders.map(f => ({ uri: folderUri(f.folder).toString(), name: f.name })), settings: workspaceSettings() }, null, '\t'), 'utf8'));

async function askForSyncFolder(): Promise<string | undefined> {
	const folder = await pickFolder('Choose a Joplin sync folder (the folder that holds Joplin\'s info.json)', 'Use This Sync Folder');
	return !folder || isJoplinSyncFolder(folder) ? folder : fail('Not a Joplin sync folder (it needs info.json and .resource).');
}

/** Adds a sync folder to this workspace and unlocks it; from an empty window, opens the notes workspace with it. */
async function addSyncFolder(given?: string) {
	const folder = given ?? await askForSyncFolder();
	if (!folder) return;
	const uri = folderUri(folder);
	if (!states.has(uri.authority)) {
		const typed = await ask('Name this sync folder', defaultName(folder), folder), name = typed || defaultName(folder), open = vscode.workspace.workspaceFolders?.length ?? 0;
		if (typed === undefined) return;
		if (!open && !vscode.workspace.workspaceFile) return openNotesWindow({ folder, name });
		vscode.workspace.updateWorkspaceFolders(open, 0, { uri, name });
		syncStates();
	}
	const s = states.get(uri.authority);
	if (s) await unlock(s);
}

/** Renames a sync folder in the workspace's list, or (without a name) takes it out. */
function setWorkspaceFolder(s: VState, name?: string) {
	const all = vscode.workspace.workspaceFolders ?? [], i = all.findIndex(f => stateOf(f.uri) === s);
	if (i >= 0) vscode.workspace.updateWorkspaceFolders(i, 1, ...(name ? [{ uri: all[i].uri, name }] : []));
}

async function removeSyncFolder(arg?: Arg) {
	const s = await pickState(arg, 'Remove which sync folder?');
	if (!s || !(await confirm(`Remove "${s.name}" from this workspace?`, 'Remove', 'Its files and passkeys stay.')) || !(await lockState(s))) return; // (unwritten changes: kept unlocked, and said so)
	await removeCache(s.folder);
	setWorkspaceFolder(s);
	syncStates();
}

async function renameSyncFolder(arg?: Arg) {
	const s = await pickState(arg, 'Rename which sync folder?'), name = s && await ask('Rename sync folder', s.name, s.folder);
	if (s && name) setWorkspaceFolder(s, name);
}

/** Opens a notes workspace (kept in the extension's storage, never in a sync folder): the chosen sync folder plus those of the last one. */
async function openWorkspace() {
	const folder = await askForSyncFolder();
	if (folder) await openNotesWindow({ folder, name: defaultName(folder) });
}

/** Opens the notes workspace with `add` in it, in a new window (turning an open one into it leaves VS Code's extensions marked "Restart Required"). This one closes if empty, or if `rawFolder`. */
async function openNotesWindow(add: Named, rawFolder = false) {
	const file = vscode.Uri.joinPath(context.globalStorageUri, 'Notes.code-workspace'), folders: Named[] = [];
	await vscode.workspace.fs.createDirectory(context.globalStorageUri);
	try {
		for (const f of JSON.parse(Buffer.from(await vscode.workspace.fs.readFile(file)).toString('utf8')).folders) {
			const p = decodeFolder(vscode.Uri.parse(f.uri).authority);
			if (p) folders.push({ folder: p, name: f.name || defaultName(p) });
		}
	} catch { /* none yet */ }
	if (!folders.some(f => encodeFolder(f.folder) === encodeFolder(add.folder))) folders.push(add);
	await writeWorkspace(file, folders);
	await exec('vscode.openFolder', file, { forceNewWindow: true });
	if (!vscode.workspace.workspaceFile && (rawFolder || (!vscode.workspace.workspaceFolders?.length && !vscode.window.tabGroups.all.some(g => g.tabs.length)))) await exec('workbench.action.closeWindow');
}

/** Saves a notes workspace file where the user chooses, never inside a sync folder. */
async function saveWorkspaceAs() {
	const folder = states.size ? undefined : await askForSyncFolder(), folders: Named[] = folder ? [{ folder, name: defaultName(folder) }] : [...states.values()];
	if (!folders.length) return;
	const target = await vscode.window.showSaveDialog({ title: 'Save a notes workspace', saveLabel: 'Create Workspace', filters: { 'VS Code workspace': ['code-workspace'] }, defaultUri: home('Notes.code-workspace') });
	if (!target) return;
	if (inSyncFolder(target.fsPath)) return fail('Not inside a sync folder: it would sync to your devices.');
	await writeWorkspace(target, folders);
	info(`Saved ${path.basename(target.fsPath)} (no notes in it, only links).`, { 'Open It Now': () => exec('vscode.openFolder', target, { forceNewWindow: true }) }); // (see openNotesWindow)
}

/** True if `p` is a Joplin sync folder or inside one (anything written there would be synced). */
function inSyncFolder(p: string): boolean {
	for (let d = path.resolve(p), up = ''; d !== up; up = d, d = path.dirname(d)) {
		if (isJoplinSyncFolder(d) || [...states.values()].some(s => path.resolve(s.folder).toLowerCase() === d.toLowerCase())) return true;
	}
	return false;
}

/** Creates a new, empty, encrypted sync folder where the user chooses. */
async function createVault() {
	const picked = await pickFolder('Choose an empty folder for the new sync folder, or one to create it in', 'Create It Here');
	if (!picked) return;
	let folder = picked;
	if (!(await isEmptyFolder(folder))) {
		if (isJoplinSyncFolder(folder)) return fail('That is already a sync folder: use Add Sync Folder.');
		const name = await ask('That folder is not empty', 'Joplin notes', `Create the sync folder in a new folder inside ${path.basename(folder)}, named:`);
		if (!name) return;
		folder = path.join(folder, name);
		if (!(await isEmptyFolder(folder))) return fail(`${folder} already exists and is not empty.`);
	}
	const password = await askNewPassword('New sync folder', 'Encrypts everything in it. Joplin asks for it on each device. It can\'t be recovered if forgotten.');
	if (!password) return;
	await busy('Creating the sync folder', () => createEmptyVault(folder, password));
	const add = 'Add It to VS Code', copy = 'Copy the Folder Path', a = await vscode.window.showInformationMessage(`Created a sync folder in ${folder}. In Joplin, sync to it as a "File system" target.`, { modal: true }, add, copy);
	if (a === copy) await vscode.env.clipboard.writeText(folder);
	if (a === add) await addSyncFolder(folder);
}

// ---------------------------------------------------------------- Passkeys, passwords, encryption
// A passkey's secret seals the sync folder's decrypted master keys, in SecretStorage. Its passkeys share one salt, so a
// single browser prompt can offer all of them.

interface PasskeyEntry extends Sealed { credentialId: string; name: string; created: number; lastUsed?: number }
interface PasskeyStore { v: 2; folder: string; salt: string; passkeys: PasskeyEntry[] }
type SavedKeys = Record<string, string>;
type SecretKind = 'passkeys' | 'osKeys';
const secretKey = (kind: SecretKind, folder: string) => `eliteSyncopations.${kind}.${hash(folder)}`;
async function getSecret<T>(kind: SecretKind, folder: string): Promise<T | undefined> {
	try { return JSON.parse((await context.secrets.get(secretKey(kind, folder))) || 'null') ?? undefined; } catch { return undefined; }
}
const setSecret = (kind: SecretKind, folder: string, value?: unknown) => (value ? context.secrets.store(secretKey(kind, folder), JSON.stringify(value)) : context.secrets.delete(secretKey(kind, folder)));
const getPasskeys = (folder: string) => getSecret<PasskeyStore>('passkeys', folder);
const savePasskeys = (store: PasskeyStore) => setSecret('passkeys', store.folder, store.passkeys.length ? store : undefined);
// Optional: the decrypted master keys in the system's secure store, so this computer unlocks without asking.
const getOsKeys = async (folder: string) => { const j = await getSecret<{ folder: string; keys: SavedKeys }>('osKeys', folder); return j?.folder === folder ? j.keys : undefined; };
const setOsKeys = (folder: string, v?: Vault) => setSecret('osKeys', folder, v && { folder, keys: v.exportKeys() });

/** Opens a page in the default browser, or with the command in eliteSyncopations.passkey.browserCommand (machine setting; ${url} for the address). */
async function openInBrowser(url: string) {
	const command = (setting<string>('passkey.browserCommand') ?? '').trim();
	if (command) try {
		const p = childProcess.spawn(command.includes('${url}') ? command.split('${url}').join(url) : `${command} ${url}`, { shell: true, detached: true, stdio: 'ignore' });
		await once(p, 'spawn'); // (throws if it can't start)
		return p.unref();
	} catch (e) { log(undefined, `browser command "${command}" failed (${why(e)}); using the default browser.`); }
	await vscode.env.openExternal(vscode.Uri.parse(url, true));
}

/** The name passkeys are saved under: the folder's name and the start of its key's ID (so same-named folders differ). */
async function passkeyLabel(s: VState): Promise<string> {
	const keyId = (await quiet(readInfo(s.folder)))?.info.activeMasterKeyId?.value ?? '', name = [...s.name].slice(0, 35).join('');
	return isId(keyId) ? `${name} · ${keyId.substring(0, 6)}` : name;
}

let ceremonyRunning = false;
/** Runs the browser part, with a cancellable notification while waiting; one at a time. */
async function ceremony(mode: 'register' | 'unlock', s: VState, store: PasskeyStore) {
	if (ceremonyRunning) throw new PasskeyError('another passkey page is open; finish or cancel it first', 'failed');
	ceremonyRunning = true;
	try {
		const label = await passkeyLabel(s);
		return await busy(mode === 'register' ? 'Add a passkey in your browser' : 'Unlock with your passkey in the browser', (_step, token) => runCeremony({ mode, label, salt: Buffer.from(store.salt, 'base64'),
			credentialIds: store.passkeys.map(p => p.credentialId), open: openInBrowser, cancel: new Promise<void>(resolve => token.onCancellationRequested(() => resolve())) }), true);
	} finally { ceremonyRunning = false; }
}
function passkeyFailure(what: string, e: unknown): string {
	const code = e instanceof PasskeyError ? e.code : '';
	return code === 'timeout' ? `${what} timed out (${why(e)}).` : code === 'cancelled' ? `${what} was cancelled.` : sentence(`${what} failed: ${why(e)}`);
}
const sealKeys = (v: Vault, prf: Buffer) => seal(JSON.stringify({ v: 2, keys: v.exportKeys() }), prf);

/** True for a folder without encryption, saying why a command has no use there. */
const saidPlain = ({ s, v }: { s: VState; v: Vault }, so: string) => { if (v.plain) info(`"${s.name}" isn't encrypted, so it ${so}.`); return v.plain; };

/** Adds a passkey for an unlocked sync folder: its master keys are sealed with the new passkey's secret. */
async function addPasskey(arg?: Arg) {
	const o = await pickOpen(arg, 'Add a passkey for which sync folder?');
	if (!o || saidPlain(o, 'opens without a passkey')) return;
	const { s, v } = o, store: PasskeyStore = (await getPasskeys(v.folder)) ?? { v: 2, folder: v.folder, salt: crypto.randomBytes(32).toString('base64'), passkeys: [] };
	try {
		const r = await ceremony('register', s, store), kind = r.attachment === 'platform' ? `This device (${os.hostname()})` : r.attachment === 'cross-platform' ? 'Security key or phone' : 'Passkey';
		let suggestion = kind;
		for (let i = 2; store.passkeys.some(p => p.name === suggestion); i++) suggestion = `${kind} ${i}`;
		const name = await ask(`Name this passkey (for "${s.name}")`, suggestion, 'E.g. "Laptop", "YubiKey", "Phone"') || suggestion;
		if (!v.unlocked) throw new PasskeyError('the notes were locked meanwhile; unlock and try again', 'failed');
		store.passkeys.push({ credentialId: r.credentialId, name, created: Date.now(), ...sealKeys(v, r.prf) });
		await savePasskeys(store);
		info(`Passkey "${name}" added for "${s.name}".`, { 'Add Another': () => addPasskey(s.id) });
	} catch (e) { warn(`${passkeyFailure('Adding the passkey', e)} No passkey was added.`, { 'Try Again': () => addPasskey(s.id) }); }
}

/** Turns "unlock without asking on this computer" on (after a normal unlock and a warning) or off. */
async function toggleOsUnlock(arg?: Arg) {
	const s = await pickState(arg, 'Which sync folder?');
	if (!s) return;
	if (await getOsKeys(s.folder)) {
		if (!(await confirm(`Ask again to unlock "${s.name}" on this computer?`, 'Ask Again', 'Its keys are removed from this computer\'s secure store.'))) return;
		await setOsKeys(s.folder);
		return info(`"${s.name}" asks for a passkey or password again.`);
	}
	const o = await pickOpen(s.id, '');
	if (!o || saidPlain(o, 'opens without asking already')) return;
	const store = { win32: 'Windows Credential Manager', darwin: 'macOS Keychain' }[process.platform as string] ?? 'your keyring: GNOME Keyring, KWallet or another Secret Service. Without one, VS Code keeps secrets only weakly protected';
	if (!(await confirm(`Unlock "${s.name}" on this computer without asking?`, 'Unlock Without Asking', `Its encryption keys are kept in this computer's secure store (${store}). Anyone who can use your account here can then read these notes, as with Joplin's own "save password". Other devices still ask.`))) return;
	await setOsKeys(s.folder, o.v);
	report(s, `"${s.name}" now unlocks without asking on this computer (keys in the secure store). Turn it off in Passkeys and Unlocking…`);
}

/** A new master password, typed twice (at least 8 characters, not `current`); undefined if cancelled or mistyped (said so). */
async function askNewPassword(who: string, prompt: string, current?: string): Promise<string | undefined> {
	const p = await askPassword(`${who}: new master password`, prompt, x => (x.length < 8 ? 'At least 8 characters (a long passphrase is best).' : x === current ? 'That is the current one.' : undefined));
	return !p || (await askPassword(`${who}: repeat the new master password`)) === p ? p : fail('The passwords don\'t match; nothing was changed.');
}
/** Where info.json is copied before it is changed (outside the sync folder). */
const infoBackup = (folder: string) => path.join(storage('info-backups', folder), `info-${fileTime()}.json`);

/** "Change Master Password…": asks for the current one and the new one, then changes it (see changeMasterPassword). */
async function changePassword(arg?: Arg) {
	const o = await pickOpen(arg, 'Change the master password of which sync folder?');
	if (!o || saidPlain(o, 'has no master password')) return;
	const { s } = o, who = `"${s.name}"`, current = await askPassword(`${who}: current master password`);
	const next = current && await askNewPassword(who, 'Every Joplin app syncing with this folder then asks for it once.', current);
	if (!next || !(await confirm(`Change the master password of ${who}?`, 'Change', 'Notes stay as they are; only the keys are encrypted again. Each Joplin app asks for the new password at its next sync. Passkeys and "unlock without asking" keep working.'))) return;
	ensureWritable(s);
	await flushPending(s);
	const n = await busy(`${who}: changing the master password`, () => changeMasterPassword(s.folder, clientId(), current, next, infoBackup(s.folder)));
	await fsp.rm(storage('info-backups', s.folder), { recursive: true, force: true }); // written and checked: its backups (the keys under the old password) go
	report(s, `${who}: master password changed (${count(n, 'key')}). Each Joplin app asks for it at its next sync.`);
}

/** "Turn On Encryption…": a plain sync folder encrypted with a new master password (see enableEncryption); also finishes an interrupted one. */
async function turnOnEncryption(arg?: Arg) {
	const s = await pickState(arg, 'Encrypt which sync folder?');
	if (!s) return;
	const who = `"${s.name}"`, finishing = (await readInfo(s.folder)).info.e2ee?.value === true;
	if (finishing && !(await confirm(`${who} is already encrypted. Encrypt any items still left unencrypted?`, 'Encrypt the Rest', 'For a folder whose encryption was turned on here but stopped before it finished.'))) return;
	const password = finishing ? await askPassword(`${who}: master password`) : await askNewPassword(who, 'Encrypts every note and attachment. Joplin asks for it on each device. It can\'t be recovered if forgotten.');
	if (!password) return;
	if (!finishing && !(await confirm(`Encrypt every note and attachment in ${who}?`, 'Encrypt', 'Every Joplin app syncing with this folder then needs this password (each asks at its next sync). Keep VS Code open until it finishes; if it stops, run this again to finish.'))) return;
	if (!(await lockState(s))) return; // (unsaved notes are written first; if they can't be, nothing happens)
	const backup = infoBackup(s.folder);
	try {
		const n = await busy(`${who}: encrypting`, step => enableEncryption(s.folder, clientId(), password, backup, step));
		log(s, `the previous info.json is kept in ${backup}`);
		report(s, `${who} is encrypted (${count(n, 'item')}). Unlock it with the new password.`);
	} catch (e) { return fail(`${sentence(`${who}: encryption stopped: ${why(e)}`)}${finishing ? '' : ' Run "Turn On Encryption" again to finish.'}`); }
	await unlock(s, true);
}

/** Lists a sync folder's passkeys: rename or remove one, add another, or remove all; and the other ways to unlock. */
async function managePasskeys(arg?: Arg) {
	const s = await pickState(arg, 'Passkeys of which sync folder?');
	if (!s) return;
	const store = await getPasskeys(s.folder), keys = store?.passkeys ?? [], auto = !!(await getOsKeys(s.folder)), date = (t?: number) => (t ? new Date(t).toLocaleDateString() : 'never');
	const remove = async (question: string, yes: string, left: PasskeyEntry[], done: string) => {
		if (!(await confirm(question, yes))) return;
		store!.passkeys = left;
		await savePasskeys(store!);
		info(`${done} removed. (Delete it on its device too.)`);
	};
	const manage = async (p: PasskeyEntry) => {
		const action = await vscode.window.showQuickPick(['Rename', 'Remove'], { title: p.name }), name = action === 'Rename' && await ask('Rename passkey', p.name);
		if (name) { p.name = name; await savePasskeys(store!); }
		if (action === 'Remove') await remove(`Remove the passkey "${p.name}"?`, 'Remove', keys.filter(x => x !== p), `Passkey "${p.name}"`);
	};
	const pick = await vscode.window.showQuickPick<vscode.QuickPickItem & { run: () => unknown }>([
		...keys.map(p => ({ label: `$(key) ${p.name}`, description: `added ${date(p.created)}, last used ${date(p.lastUsed)}`, run: () => manage(p) })),
		{ label: '$(add) Add Passkey…', run: () => addPasskey(s.id) },
		...(keys.length ? [{ label: '$(trash) Remove All Passkeys', run: () => remove(`Remove all ${count(keys.length, 'passkey')} of "${s.name}"?`, 'Remove All', [], `All passkeys of "${s.name}"`) }] : []),
		s.vault?.plain ? { label: '$(lock) Turn On Encryption…', run: () => turnOnEncryption(s.id) } : { label: '$(lock) Change Master Password…', run: () => changePassword(s.id) },
		{ label: auto ? '$(circle-slash) Ask Again on This Computer…' : '$(device-desktop) Unlock Without Asking on This Computer…', description: auto ? 'now: unlocks without asking' : 'keys in the system\'s secure store', run: () => toggleOsUnlock(s.id) },
	], { title: `Passkeys and unlocking for "${s.name}"`, placeHolder: keys.length ? 'Choose a passkey to rename or remove' : 'No passkeys yet' });
	await pick?.run();
}

// ---------------------------------------------------------------- Unlock, lock, refresh, encrypted cache

const cacheFile = (folder: string) => storage('cache', folder, '.bin');
/** Deletes a sync folder's cache, with its long notes' files. */
const removeCache = async (folder: string) => { const f = cacheFile(folder), dir = path.dirname(f); for (const x of await listDir(dir)) if (x.startsWith(path.basename(f))) await fsp.rm(path.join(dir, x), { force: true }); };
const deleteCaches = async () => { for (const s of states.values()) await removeCache(s.folder); };

/** Saves a sync folder's encrypted cache 30 s after its notes first changed (see Vault.saveCache); changes meanwhile join that save. */
function scheduleCacheSave(s: VState) {
	const v = s.vault;
	if (!setting('cache') || !v || s.cacheTimer) return; // at most every 30 s: saving takes ~0.1 s per 6,000 items
	s.cacheTimer = setTimeout(() => {
		s.cacheTimer = undefined;
		const t0 = Date.now();
		if (v.unlocked) v.saveCache(cacheFile(v.folder)).then(() => log(s, `saved the encrypted cache in ${Date.now() - t0} ms`), e => log(s, `could not save the cache: ${why(e)}`));
	}, 30000);
}

/** Saves unwritten edits into the encrypted cache (before locking or closing); true if it did. */
const keepUnsaved = async (v: Vault) => !!v.unsaved && setting<boolean>('cache') && v.saveCache(cacheFile(v.folder)).then(() => true, () => false);

function reportErrors(s: VState) {
	const errors = s.vault?.errors ?? [], key = errors.join('\n');
	if (key === s.reportedErrors || !(s.reportedErrors = key)) return; // only when they change, not after every refresh
	log(s, `${count(errors.length, 'item')} could not be read:\n  ${errors.join('\n  ')}`);
	const newKey = errors.some(e => /Master key \S+ is not unlocked/.test(e)); // (a key made on another device: the password opens it)
	warn(`${s.name}: ${count(errors.length, 'Joplin item')} could not be read.${newKey ? ' Some use a new key from another device: unlock again with the password to read them.' : ''}`,
		{ ...(newKey ? { 'Unlock with Password': async () => { if (await lockState(s)) await unlock(s, true); } } : {}), ...showLog });
}

/** Reads the sync folder again (only files changed since), and reports what came from other devices. */
async function refresh(s: VState, { progress = false, only }: { progress?: boolean; only?: Set<string> } = {}) {
	const v = s.vault;
	if (!v) return;
	await flushPending(s);
	const t0 = Date.now();
	if (!only) s.fullReadAt = t0;
	let changed = 0;
	await changeVault(s, async () => { changed = (await (progress ? busy(`Reading "${s.name}"`, step => v.load(step, only)) : v.load(undefined, only))).size; });
	log(s, `read the sync folder in ${Date.now() - t0} ms: ${count(v.lastReadCount, 'file')} read, ${count(changed, 'note')} changed`);
	if (changed) s.status.incoming = { at: Date.now(), notes: changed };
	quiet(checkOthers(s));
	updateStatus();
	if (v.lastReadCount) scheduleCacheSave(s);
	reportErrors(s);
	for (const o of [...v.orphans]) { // edits to notes deleted elsewhere: kept as conflict copies, as Joplin does
		try { await underLock(v, () => saveConflictCopy(v, o.note, o.body)); } catch (e) { log(s, `could not keep your edits to ${ref(o.note.id)} yet: ${why(e)}`, true); continue; }
		v.orphans.splice(v.orphans.indexOf(o), 1);
		noteSaved(s);
		warn(`"${o.note.title}" changed or was deleted on another device before your edits were saved; they're in ${CONFLICTS_DIR}.`);
		await changeVault(s, () => v.rebuild());
	}
}

/** With unlockGraceMinutes: the decrypted master keys stay in memory that long after an unlock, so unlocking again doesn't ask. The Lock commands forget them. */
const remembered = new Map<string, { keys: SavedKeys; timer: NodeJS.Timeout }>();
function remember(s: VState, v: Vault) {
	forget(s.id);
	const minutes = Math.min(1440, Math.max(0, setting<number>('unlockGraceMinutes')));
	if (minutes) remembered.set(s.id, { keys: v.exportKeys(), timer: setTimeout(() => forget(s.id), minutes * MINUTE) });
}
function forget(id?: string) {
	for (const [k, r] of remembered) if (!id || k === id) { clearTimeout(r.timer); remembered.delete(k); }
}

/** Unlocks one sync folder; calls made while its unlock is under way join it. */
async function unlock(s: VState, withPassword = false) {
	touch();
	if (s.vault && !(withPassword && s.vault.plain)) return; // (a plain folder may have become encrypted)
	s.unlocking ??= doUnlock(s, withPassword).finally(() => {
		s.unlocking = undefined;
		updateStatus(); quiet(checkOthers(s)); notesChanged.fire();
		if (s.vault) background(closeTabs(uri => stateOf(uri) === s && uri?.path === LOCKED_PATH));
	});
	updateStatus();
	await s.unlocking;
}

/** The Unlock commands: the given sync folder, or the one locked, or a choice when several are. */
async function unlockCommand(arg?: Arg, withPassword = false) {
	if (!states.size) return addSyncFolder();
	const locked = [...states.values()].filter(s => !s.vault || (withPassword && s.vault.plain)); // (a plain folder may have become encrypted)
	for (const s of await pickStates(arg, 'Unlock which sync folder?', locked, '$(unlock) All locked sync folders')) await unlock(s, withPassword);
}

type Opened = { how: string; ask?: boolean; keep?: () => Promise<unknown> };
/** Opens a sync folder's keys, asking if needed; undefined if it stays locked. `ask`: a real unlock; `keep`: updates the keys kept elsewhere. */
async function openKeys(s: VState, v: Vault, withPassword: boolean): Promise<Opened | undefined> {
	if (await v.unlockPlain().catch(() => false)) return { how: 'not encrypted' };
	const osKeys = await getOsKeys(s.folder), kept = remembered.get(s.id), store = await getPasskeys(s.folder);
	let keep: Opened['keep'] = async () => { if (osKeys) await setOsKeys(s.folder, v); }; // (a new key: kept up to date)
	if (!withPassword) {
		if (osKeys && await v.unlockWithKeys(osKeys)) return { how: 'keys from this computer\'s secure store', ask: true };
		if (kept && await v.unlockWithKeys(kept.keys)) return { how: 'within eliteSyncopations.unlockGraceMinutes', keep };
		if (store?.passkeys.length) try {
			const r = await ceremony('unlock', s, store), entry = store.passkeys.find(p => p.credentialId === r.credentialId); // one prompt: the browser offers every passkey of this sync folder
			if (!entry) throw new PasskeyError('the browser answered with an unknown passkey', 'failed');
			const { keys } = JSON.parse(unseal(entry, r.prf)) as { keys?: SavedKeys };
			if (!keys) throw new PasskeyError(`the passkey "${entry.name}" holds no keys; add it again`, 'failed');
			const current = await v.unlockWithKeys(keys), keepOs = keep;
			keep = async () => { entry.lastUsed = Date.now(); if (!current) Object.assign(entry, sealKeys(v, r.prf)); await savePasskeys(store); await keepOs(); };
			if (current) return { how: 'with a passkey', ask: true, keep };
			info(`"${s.name}" has a new key: enter the password once to update passkey "${entry.name}".`);
		} catch (e) {
			if (!(e instanceof PasskeyError && e.code === 'password')) { // ("Use password instead" on the page: on to the password)
				log(s, passkeyFailure('Passkey unlock', e));
				return warn(`${passkeyFailure('Passkey unlock', e)} "${s.name}" is still locked.`, { 'Try Again': () => unlock(s), 'Use Password': () => unlock(s, true) });
			}
		}
	}
	const password = await askPassword(`Unlock "${s.name}"`, 'Joplin master password (Joplin: Tools → Options → Encryption)');
	if (!password) return undefined;
	await busy(`Unlocking "${s.name}"`, () => v.unlock(password));
	const dismissed = 'eliteSyncopations.passkeyOfferDismissed';
	return { how: 'with the password', ask: true, keep: async () => {
		await keep?.();
		if (!store?.passkeys.length && !context.globalState.get(dismissed)) info(`Unlock "${s.name}" with a passkey next time?`, { 'Set Up': () => addPasskey(s.id), 'Not Now': () => undefined, 'Don\'t Ask Again': () => context.globalState.update(dismissed, true) });
	} };
}

async function doUnlock(s: VState, withPassword: boolean) {
	if (!isJoplinSyncFolder(s.folder)) return fail(`"${s.name}": ${s.folder} is missing or not a Joplin sync folder.`, { 'Remove It from VS Code': () => removeSyncFolder(s.id) });
	const v = new Vault(s.folder);
	v.setSort(sortOptions());
	let opened: Opened | undefined;
	try {
		if (!(opened = await openKeys(s, v, withPassword))) return;
		const t0 = Date.now(), fromCache = setting<boolean>('cache') && await v.loadCache(cacheFile(s.folder));
		await busy(`${fromCache ? 'Checking' : 'Decrypting'} "${s.name}"`, step => v.load(step));
		log(s, `unlocked (${opened.how}): ${count(v.notes.size, 'note')} ready in ${Date.now() - t0} ms (${fromCache ? 'from the encrypted cache, ' : ''}${count(v.lastReadCount, 'file')} read)`);
		await opened.keep?.().catch(e => log(s, `could not update the keys kept: ${why(e)}`));
	} catch (e) {
		v.lock();
		return fail(sentence(`Could not unlock "${s.name}": ${why(e)}`), { 'Try Again': () => unlock(s, withPassword) });
	}
	if (states.get(s.id) !== s) return v.lock(); // removed meanwhile
	for (const [id, d] of s.vault?.drafts ?? []) v.drafts.set(id, d); // unsaved edits carry over
	let back: string[] = [];
	await changeVault(s, () => { s.vault = v; v.rebuild(); back = v.restoreUnsaved(); });
	if (opened.ask) remember(s, v); // the period counts from the last real unlock
	for (const id of back) scheduleWrite(s, id);
	if (back.length || v.orphans.length) log(s, `restored ${count(back.length + v.orphans.length, 'unsaved note')} from when VS Code last closed`);
	if (v.orphans.length) quiet(refresh(s)); // (saves them as conflict copies)
	if (v.lastReadCount) scheduleCacheSave(s);
	quiet(v.cleanTemp());
	quiet(exec('workbench.files.action.refreshFilesExplorer'));
	reportErrors(s);
	watch(s, v);
}

/** Changes synced in from other devices: read a few seconds after the sync folder's files change. */
function watch(s: VState, v: Vault) {
	s.watcher?.dispose();
	s.watcher = vscode.workspace.createFileSystemWatcher(new vscode.RelativePattern(vscode.Uri.file(s.folder), '*.md'));
	const later = (u: vscode.Uri) => background((async () => {
		const file = path.basename(u.fsPath), st = await statOf(u.fsPath), known = v.knownStat(idOf(file));
		if (s.vault !== v || (st ? sameFile(known, st) : !known)) return; // (just written by this extension, as recorded; or locked)
		(s.changedFiles ??= new Set()).add(file);
		clearTimeout(s.refreshTimer);
		s.refreshTimer = setTimeout(() => { const only = s.changedFiles; s.changedFiles = undefined; refresh(s, { only }).catch(e => log(s, `could not read the sync folder: ${why(e)}`, true)); }, 3000);
	})());
	s.watcher.onDidChange(later); s.watcher.onDidCreate(later); s.watcher.onDidDelete(later);
}

/** Locks a sync folder: clears its notes and keys from memory and closes its tabs. Unsaved notes are written first; if they can't be, it stays unlocked (unless `force`). */
async function lockState(s: VState, force = false): Promise<boolean> {
	if (!s.vault) return true;
	for (const d of vscode.workspace.textDocuments) if (d.isDirty && stateOf(d.uri) === s) await quiet(d.save());
	await quiet(flushPending(s));
	const v: Vault | null = s.vault;
	if (!v) return true;
	if (!force && v.unsaved) {
		const waiting = count(v.unsaved, 'note');
		log(s, `not locked: ${waiting} not yet written`, true);
		if (!lockRefusedWarned.has(s.id)) {
			lockRefusedWarned.add(s.id);
			background(vscode.window.showWarningMessage(`"${s.name}" stays unlocked until ${waiting} can be saved (see the log).`, 'Show Log').then(a => { lockRefusedWarned.delete(s.id); if (a) output.show(true); }));
		}
		return false;
	}
	s.lastNotebook = undefined; // (a notebook's title)
	await keepUnsaved(v);
	const attachments = [...v.resources.values()].map(r => ({ type: Deleted, uri: attachmentUri(s, r) }));
	await changeVault(s, () => { s.vault = null; });
	if (attachments.length) fileChanges.fire(attachments); // (so VS Code drops them, too, from its recent files)
	v.lock();
	s.watcher?.dispose(); s.watcher = undefined;
	clearTimeout(s.refreshTimer); clearTimeout(s.cacheTimer); s.cacheTimer = undefined;
	log(s, 'locked');
	updateStatus();
	await closeTabs(u => (u?.scheme === SCHEME || u?.scheme === VERSION_SCHEME) && u.authority === s.id, true);
	for (const m of [pageTexts, redirects]) for (const k of [...m.keys()]) if (k.includes(`://${s.id}/`)) m.delete(k); // earlier versions' text, and addresses (titles) too
	return true;
}
const lockRefusedWarned = new Set<string>();

let locking = false;
async function lockAll(reason: string) {
	if (locking) return; // (the inactivity timer can ask again while a lock is under way)
	locking = true;
	try {
		let locked = 0;
		for (const s of unlockedStates()) if (await lockState(s)) locked++;
		if (locked) info(reason);
	} finally { locking = false; }
}

// ---------------------------------------------------------------- Unused attachments (safety rules: see "Unused attachments" above)

const backupRoot = (s: VState) => storage('deleted-attachments', s.folder);
let cleaning = false;

async function cleanAttachments(arg?: Arg) {
	if (cleaning) return info('A clean-up is already under way.');
	const o = await pickOpen(arg, 'Clean which sync folder?');
	if (!o) return;
	cleaning = true;
	try { await cleanUp(o.s, o.v); } catch (e) {
		log(o.s, `clean-up stopped: ${why(e)}`, true);
		fail(sentence(`Clean-up stopped; nothing more deleted: ${why(e)}`));
	} finally { cleaning = false; }
}

async function cleanUp(s: VState, v: Vault) {
	ensureWritable(s);
	const minAge = Math.max(1, setting<number>('attachments.minAgeDays')) * DAY;
	const mustBeAlone = async () => { const others = await otherClients(s.folder, clientId()); if (others.length) throw new Error(`another Joplin app is using the sync folder (${others.join(', ')}). Try again later.`); };
	/** Counts text not yet written too. Throws if any item can't be read. */
	const scan = async () => {
		const notWritten = [...vscode.workspace.textDocuments.filter(d => stateOf(d.uri) && d.isDirty).map(d => d.getText()), ...[...v.drafts.values()].map(d => d.body)];
		const r = v.errors.length ? { problems: v.errors, unused: [], items: 0 } : await scanAttachments(v, notWritten, minAge);
		if (r.problems.length) throw new Error(`${count(r.problems.length, 'item')} can't be read and might use any attachment:\n  ${r.problems.join('\n  ')}`);
		return r;
	};
	await mustBeAlone();
	const { unused, items } = await busy(`"${s.name}": finding unused attachments…`, async () => { await refresh(s); return scan(); });
	if (!unused.length) return info(`"${s.name}": no unused attachments (${count(items, 'item')} checked).`);
	const picked = await vscode.window.showQuickPick(unused.map(a => ({ label: a.title, description: `${a.mime || 'unknown type'} · ${megabytes(a.size)}`, detail: `last changed ${new Date(a.newest).toLocaleDateString()}`, picked: true, a })),
		{ canPickMany: true, ignoreFocusOut: true, matchOnDescription: true, title: `${count(unused.length, 'unused attachment')}. Untick any to keep.` });
	if (!picked?.length || !(await confirm(`Delete ${count(picked.length, 'unused attachment')}, ${megabytes(picked.reduce((n, i) => n + i.a.size, 0))}, from "${s.name}"?`, 'Delete',
		'Every device removes them at its next sync. "Restore Deleted Attachments" puts them back.'))) return;
	const backupDir = path.join(backupRoot(s), fileTime()), skipped: string[] = [];
	let deleted = 0, freed = 0;
	await flushPending(s);
	await busy(`"${s.name}": deleting unused attachments…`, step => underLock(v, async () => {
		// Everything again, now that no Joplin app can start writing unseen: only what is still unused and unchanged goes.
		if (s.vault !== v) throw new Error('the notes were locked meanwhile');
		await mustBeAlone();
		await changeVault(s, () => v.load()); // (not refresh: writing pending notes needs this lock)
		const still = new Map((await scan()).unused.map(a => [a.id, a]));
		for (const [i, { a }] of picked.entries()) {
			const now = still.get(a.id);
			try {
				await mustBeAlone();
				if (now?.mtimeMs !== a.mtimeMs || now.mdSize !== a.mdSize) throw new Error('used or changed meanwhile');
				await deleteAttachment(v, now, backupDir);
				deleted++; freed += now.size;
				log(s, `deleted unused attachment ${a.id}`);
			} catch (e) { skipped.push(`attachment ${a.id}, kept: ${why(e)}`); }
			step(i + 1, picked.length);
		}
	}));
	await refresh(s);
	report(s, `Deleted ${count(deleted, 'unused attachment')} (${megabytes(freed)}).`, skipped, showLog);
}

async function restoreDeletedAttachments(arg?: Arg) {
	const o = await pickOpen(arg, 'Restore in which sync folder?');
	if (!o) return;
	const { s, v } = o, root = backupRoot(s), batches = (await listDir(root)).sort().reverse();
	ensureWritable(s);
	if (!batches.length) return info(`"${s.name}": no deleted attachments to restore.`);
	const pick = await vscode.window.showQuickPick(await Promise.all(batches.map(async batch => {
		const when = Date.parse(batch.replace(/T(\d\d)-(\d\d)-(\d\d)-(\d+)Z$/, 'T$1:$2:$3.$4Z'));
		return { label: when ? dateTime(when) : batch, description: count((await listDir(path.join(root, batch))).filter(f => f.endsWith('.md')).length, 'attachment'), batch };
	})), { title: `Restore attachments deleted from "${s.name}"` });
	if (!pick) return;
	const r = await underLock(v, () => restoreAttachments(v, path.join(root, pick.batch)));
	await refresh(s);
	report(s, `Restored ${count(r.restored, 'attachment')}${r.skipped ? `; ${count(r.skipped)} already there` : ''}.`);
}

// ---------------------------------------------------------------- Export and import

const resultText = (r: ExportResult) => [count(r.notes, 'note'), r.notebooks && `in ${count(r.notebooks, 'notebook')}`, r.attachments && `with ${count(r.attachments, 'attachment')}`].filter(Boolean).join(' ');

async function exportNotes(arg?: Arg) {
	const at = typeof arg === 'object' && 'scheme' in arg ? entryAt(arg) : undefined, open = await pickOpen(arg, 'Export which sync folder?');
	if (!open) return;
	const { s, v } = open, one = at?.e.kind === 'note' || at?.e.folderId ? at.e : undefined; // a right-clicked notebook or note: just that
	const what = !one ? `all notes of "${s.name}"` : `the ${one.kind === 'note' ? 'note' : 'notebook'} "${noteTitleOf(one.name)}"`;
	const choices: (vscode.QuickPickItem & { key: keyof ExportOptions })[] = [
		{ key: 'attachments', label: 'Attachments', description: 'in _resources, with working links', picked: true },
		{ key: 'frontMatter', label: 'Front matter', description: 'title, dates, tags, to-do state (YAML)' },
		...(one ? [] : [{ key: 'trash' as const, label: 'The Trash', description: 'as a folder "Trash"' }, { key: 'conflicts' as const, label: 'Conflicting versions', description: 'as a folder "Conflicts"' }]),
	];
	const picked = await vscode.window.showQuickPick(choices, { canPickMany: true, ignoreFocusOut: true, title: `Export ${what}: include` });
	if (!picked) return;
	const o: ExportOptions = { attachments: false, frontMatter: false, trash: false, conflicts: false };
	for (const p of picked) o[p.key] = true;
	const where = await pickFolder(`Export ${what}: a new folder goes in…`, 'Export Here');
	if (!where) return;
	if (inSyncFolder(where)) return fail('Not inside a sync folder: the unencrypted notes would sync.');
	const base = path.join(where, portableName(`Notes export - ${one ? noteTitleOf(one.name) : s.name} - ${new Date().toISOString().substring(0, 10)}`, 'Notes export'));
	let dest = base;
	for (let i = 2; fs.existsSync(dest); i++) dest = `${base} (${i})`;
	if (!(await confirm(`Export ${what}, unencrypted, to ${dest}?`, 'Export', 'Any program that can read that folder can read them.'))) return;
	const r = await busy(`Exporting ${what}`, (step, token) => exportMarkdown(v, one ? (arg as vscode.Uri).path : '/', dest, o, step, () => token.isCancellationRequested || !v.unlocked), true);
	report(s, `Exported ${resultText(r)}.`, r.skipped, { 'Open Folder': () => exec('revealFileInOS', vscode.Uri.file(dest)) }, ` Folder: ${dest}`);
}

/** "Import Markdown…": a folder (with its sub-folders, as notebooks) or some files, into a notebook the user picks. */
async function importNotes(arg?: Arg) {
	const o = await pickOpen(arg, 'Import into which sync folder?');
	if (!o) return;
	const { s, v } = o, kind = await vscode.window.showQuickPick([{ label: '$(folder) A Folder of Markdown Files', folder: true, description: 'its folders become notebooks' }, { label: '$(markdown) Markdown Files', folder: false }], { title: 'Import Markdown' });
	if (!kind) return;
	const picked = await pickFiles(kind.folder ? 'Import a folder of Markdown files' : 'Import Markdown files', 'Import',
		kind.folder ? { canSelectFolders: true, canSelectFiles: false } : { canSelectMany: true, filters: { Markdown: ['md', 'markdown', 'txt'] } });
	if (!picked?.length) return;
	if (picked.some(u => inSyncFolder(u.fsPath))) return fail('That is (in) a Joplin sync folder: open it with Add Sync Folder instead.');
	const files = kind.folder ? [] : picked.map(u => u.fsPath);
	const walk = async (dir: string, depth: number) => { // (hidden files and folders, such as .git, left out)
		for (const e of (await fsp.readdir(dir, { withFileTypes: true })).sort((a, b) => a.name.localeCompare(b.name))) {
			if (e.name.startsWith('.') || files.length >= 10000) continue;
			if (e.isDirectory() && depth < 20) await walk(path.join(dir, e.name), depth + 1); else if (e.isFile() && /\.(md|markdown)$/i.test(e.name)) files.push(path.join(dir, e.name));
		}
	};
	if (kind.folder) await walk(picked[0].fsPath, 0);
	if (!files.length) return info('No Markdown files (.md) there.');
	const first = (typeof arg === 'object' && 'scheme' in arg ? notebookAt(v, arg.path) : undefined) || currentNotebook(s);
	const where = await pickNotebook(`Import ${count(files.length, 'file')} into…`, { s, first, top: kind.folder, extra: kind.folder ? undefined : '$(new-folder) A New Notebook "Imported"' });
	if (!where) return;
	let r!: ImportResult;
	await busy(`Importing ${count(files.length, 'file')}`, step => write(s, async w => {
		r = await importMarkdown(w, files, where.id ?? (await createFolder(w, '', 'Imported')).id, kind.folder ? picked[0].fsPath : undefined, step);
	}));
	report(s, `Imported ${resultText(r)}.`, r.skipped);
}

// ---------------------------------------------------------------- Attachments in the preview, links between notes

/** Rewrites ":/id" links in the Markdown preview to the files they mean, relative to the note (images are decrypted in memory as the preview asks). */
export function markdownItPlugin(md: any) {
	const resolve = (src: string, env: any, image: boolean): string | undefined => {
		const id = /^:\/([0-9a-f]{32})/.exec(src || '')?.[1], doc = env?.currentDocument, s = stateOf(doc); // (only in notes: another Markdown file can't show your attachments)
		if (!id || !s?.vault) return undefined;
		const res = s.vault.resources.get(id), to = res ? attachmentUri(s, res) : image ? undefined : noteUri(s, id);
		return to ? relativeLink(doc.path, to.path) : image ? '' : '#'; // (the preview's link opener ignores a "joplin:" URL)
	};
	for (const [rule, ...attrs] of [['image', 'src'], ['link_open', 'href', 'data-href']]) { // (the preview opens a link's data-href, set before this runs)
		const base = md.renderer.rules[rule];
		md.renderer.rules[rule] = (tokens: any[], idx: number, options: any, env: any, self: any) => {
			const r = resolve(tokens[idx].attrGet(attrs[0]), env, rule === 'image');
			if (r !== undefined) for (const a of attrs) tokens[idx].attrSet(a, r);
			return base ? base(tokens, idx, options, env, self) : self.renderToken(tokens, idx, options);
		};
	}
	return md;
}

/** Ctrl+click on ":/id" in the editor opens that note, or that attachment (see openAttachment). */
const noteLinks: vscode.DocumentLinkProvider = {
	provideDocumentLinks(doc) {
		const s = stateOf(doc.uri), v = s?.vault;
		return !v ? [] : [...doc.getText().matchAll(/:\/([0-9a-f]{32})/g)].flatMap(m => {
			const res = v.resources.get(m[1]), start = doc.positionAt(m.index!);
			const target = res ? vscode.Uri.parse(`command:eliteSyncopations.openAttachment?${encodeURIComponent(JSON.stringify([s.id, m[1]]))}`) : noteUri(s, m[1]);
			return target ? [Object.assign(new vscode.DocumentLink(new vscode.Range(start, start.translate(0, m[0].length)), target), { tooltip: `Open "${(res ?? v.notes.get(m[1]))?.title}"` })] : [];
		});
	},
};

/** Links as you type: "[[" offers notes and becomes [Title](:/id); "(:/" offers notes and attachments, and inserts the ID. */
const linkCompletions: vscode.CompletionItemProvider = {
	provideCompletionItems(doc, pos) {
		const s = stateOf(doc.uri), v = s?.vault, line = doc.lineAt(pos).text, before = line.substring(Math.max(0, pos.character - 200), pos.character); // (the end of the line only: a long line can't slow typing)
		const wiki = /\[\[([^\]]*)$/.exec(before), m = wiki ?? /\(:\/([^)\s]*)$/.exec(before);
		if (!v || !m) return undefined;
		const close = wiki ? /^\]{0,2}/.exec(line.substring(pos.character))![0].length : 0, self = v.lookup(doc.uri.path); // (close: the "]]" VS Code typed for "[[")
		const range = new vscode.Range(pos.translate(0, -m[0].length + (wiki ? 0 : 3)), pos.translate(0, close));
		const item = (title: string, id: string, kind: vscode.CompletionItemKind, detail: string) => Object.assign(new vscode.CompletionItem(title || 'Untitled', kind),
			{ range, detail, filterText: wiki ? `[[${title}` : `${title} ${id}`, insertText: wiki ? joplinLink(title, id) : id });
		const notes = [...v.notes.values()].filter(n => inNotebook(n) && !(self?.kind === 'note' && self.noteId === n.id)).sort((a, b) => b.updatedTime - a.updatedTime);
		return [...notes.map(n => item(n.title, n.id, vscode.CompletionItemKind.File, placeOf(v, n.id))), ...(wiki ? [] : [...v.resources.values()].map(r => item(r.title, r.id, vscode.CompletionItemKind.Reference, `${CLIP} ${r.mime}`)))]
			.map((x, i) => Object.assign(x, { sortText: String(i).padStart(6, '0') }));
	},
};

/** Files that run or install something: shown, not opened, as they may come from any device that syncs (and lack Windows' "downloaded" mark). */
const RUNS = /\.(exe|com|scr|pif|cpl|msc|msi|msp|appx|msix|appinstaller|application|appref-ms|gadget|bat|cmd|ps1|psm1|psd1|ps1xml|vbs|vbe|js|jse|mjs|cjs|ws[fhc]?|sct|hta|chm|lnk|url|website|scf|reg|inf|settingcontent-ms|library-ms|diagcab|xll|xlam|xlsm|xltm|docm|dotm|pptm|potm|ppam|sldm|xbap|jar|jnlp|iso|img|vhdx?|sh|bash|zsh|command|terminal|tool|scpt|applescript|workflow|action|app|mpkg|prefpane|kext|desktop|appimage|flatpakref|snap|run|deb|rpm|dmg|pkg|apk|py|pyw|pl|rb)$/i;
/** Images and text open in VS Code (decrypted in memory only); other files as a decrypted copy saved where the user chooses. */
async function openAttachment(sid: string, id: string) {
	const s = states.get(sid), v = s?.vault, res = v?.resources.get(id);
	if (!v || !res) return;
	if (/^(image\/|text\/)|json$/.test(res.mime)) return exec('vscode.open', attachmentUri(s, res));
	const target = await vscode.window.showSaveDialog({ title: `Save "${res.title}" to open it`, saveLabel: 'Save and Open', defaultUri: home(portableName(res.title, 'attachment')) });
	if (!target) return;
	if (inSyncFolder(target.fsPath)) return fail('Not inside a sync folder: the copy would sync.');
	if (!v.plain && !(await confirm(`Save a decrypted copy of "${res.title}"?`, 'Save', 'Any program that can read that folder can read it; delete it when done.'))) return;
	await vscode.workspace.fs.writeFile(target, await v.resourceData(id));
	if (!RUNS.test(target.fsPath)) return vscode.env.openExternal(target);
	await quiet(exec('revealFileInOS', target)); // (VS Code in a browser can't)
	warn(`Saved "${path.basename(target.fsPath)}" but didn't open it: it can run programs. Open it yourself only if you trust it.`);
}

type Droppable = { name: string; data: () => Thenable<Uint8Array> };
/** A file on the disk, to attach (its size checked before reading it). */
const onDisk = (u: vscode.Uri): Droppable => ({ name: path.basename(u.fsPath), data: async () => { if ((await vscode.workspace.fs.stat(u)).size > MAX_ATTACHMENT) throw new Error('over 200 MB'); return vscode.workspace.fs.readFile(u); } });

/** Attaches files to the note's sync folder, one at a time, and returns the Markdown links to them, one per line. */
async function attach(s: VState, files: Droppable[]): Promise<string> {
	const links: string[] = [];
	for (const f of files) {
		const name = path.basename(f.name.replace(/\\/g, '/')) || 'attachment';
		await run(`"${name}" not attached`, async () => {
			const u8 = await f.data(), data = Buffer.from(u8.buffer, u8.byteOffset, u8.byteLength); // (the same memory, not a copy)
			if (data.length > MAX_ATTACHMENT) throw new Error('over 200 MB');
			let id = '';
			await write(s, async v => { id = await createAttachment(v, name, data); });
			links.push(`${s.vault?.resources.get(id)?.mime.startsWith('image/') ? '!' : ''}${joplinLink(name, id)}`);
		});
	}
	return links.join('\n');
}
/** The sync folder of a note that files can be attached to. */
const attachable = (uri?: vscode.Uri) => { const s = stateOf(uri); return s?.vault && !inTrash(uri!.path) ? s : undefined; };

/** What was dropped or pasted: files (and, dragged from the Explorer, notes, which become links). */
async function dropped(doc: vscode.TextDocument, dt: vscode.DataTransfer): Promise<string | undefined> {
	const s = attachable(doc.uri), files: Droppable[] = [], links: string[] = [];
	if (!s) return undefined;
	dt.forEach(item => { const f = item.asFile(); if (f) files.push({ name: f.name, data: () => f.data() }); });
	if (!files.length) for (const line of ((await dt.get('text/uri-list')?.asString()) ?? '').split(/\r?\n/).filter(l => l && !l.startsWith('#'))) {
		const u = vscode.Uri.parse(line), at = entryAt(u);
		if (at?.s === s && at.e.kind === 'note') links.push(joplinLink(at.v.notes.get(at.e.noteId)?.title || 'note', at.e.noteId));
		else if (u.scheme === 'file') files.push(onDisk(u));
	}
	return [...links, await attach(s, files)].filter(Boolean).join('\n') || undefined;
}

/** Pasting files or images into a note attaches them (VS Code 1.97 and later; its paste API isn't in older ones). */
function registerPaste(): vscode.Disposable[] {
	const api = vscode as any, Kind = api.DocumentDropOrPasteEditKind;
	if (!Kind || !api.languages.registerDocumentPasteEditProvider) return [];
	const kind = Kind.Empty.append('joplin', 'attachment');
	return [api.languages.registerDocumentPasteEditProvider({ scheme: SCHEME }, {
		provideDocumentPasteEdits: async (doc: vscode.TextDocument, _r: unknown, dt: vscode.DataTransfer) => {
			const text = [...dt].some(([, item]) => item.asFile()) ? await dropped(doc, dt) : undefined; // (ordinary text: VS Code pastes it)
			return text && [new api.DocumentPasteEdit(text, 'Attach to the note', kind)];
		},
	}, { providedPasteEditKinds: [kind], pasteMimeTypes: ['files', 'image/*'] })];
}

/** "Attach File…": files from the disk, linked at the cursor. */
async function attachFile() {
	const ed = vscode.window.activeTextEditor, s = attachable(ed?.document.uri);
	if (!ed || !s) return info('Open a note to attach files to.');
	const picked = await pickFiles('Attach files to the note', 'Attach', { canSelectMany: true }), text = picked && await attach(s, picked.map(onDisk));
	if (text) await ed.edit(b => b.insert(ed.selection.active, text));
}

// ---------------------------------------------------------------- Commands on notes, notebooks, tags and conflicts

interface Target { uri: vscode.Uri; s: VState; v: Vault; e: Entry; id: string }
/** The note or notebook a command is for: right-clicked, else in the active editor; through Tags, at its own place. */
function target(node?: vscode.Uri): Target | undefined {
	const uri = node?.scheme === SCHEME ? node : activeUri(), at = entryAt(uri), id = at?.e.kind === 'note' ? at.e.noteId : at?.e.folderId;
	return at && id ? { ...at, id, uri: (at.e.kind === 'note' && noteUri(at.s, id)) || uri! } : undefined;
}
/** Said by every command that needs a note or notebook and has none. */
const noneChosen = () => info('Choose a note or a notebook.');
const chosen = (node?: vscode.Uri) => target(node) ?? noneChosen();
const noteOf = (node?: vscode.Uri) => { const t = target(node); return { t, n: t?.e.kind === 'note' ? t.v.notes.get(t.id) : undefined }; };
/** The note a command is for; says so if there is none. */
function chosenNote(node?: vscode.Uri): { s: VState; v: Vault; n: Note } | undefined {
	const { t, n } = noteOf(node);
	return t && n ? { s: t.s, v: t.v, n } : info('Choose a note.');
}

/** What a command from the Explorer's menu acts on: the whole selection, or the one item. Items inside a selected notebook go with it. */
function targets(node?: vscode.Uri, all?: vscode.Uri[]): Target[] {
	const ts = (all && all.length > 1 ? all : [node]).map(target).filter((t): t is Target => !!t);
	if (!ts.length) noneChosen();
	return ts.filter(t => !ts.some(o => o !== t && o.s === t.s && o.e.kind === 'dir' && t.uri.path.startsWith(`${o.uri.path}/`)));
}
const many = (ts: Target[]) => (ts.length > 1 ? count(ts.length, 'item') : `"${ts[0].e.name}"`);
/** Changes the items chosen, in one write for each sync folder. */
async function writeEach(ts: Target[], ops: (v: Vault, ids: string[]) => Promise<unknown>) {
	for (const s of new Set(ts.map(t => t.s))) await write(s, v => ops(v, ts.filter(t => t.s === s).map(t => t.id)));
}

type NotebookItem = vscode.QuickPickItem & { s: VState; id?: string; uri: vscode.Uri };
/** A notebook the user picks, `first` leading the list. `top` offers the top level too (ID ''); `extra`, a choice without an ID. */
async function pickNotebook(title: string, o: { s?: VState; first?: string; top?: boolean; extra?: string } = {}): Promise<NotebookItem | undefined> {
	const items = unlockedStates().filter(s => !o.s || s === o.s).flatMap((s): NotebookItem[] => [...(o.top ? [{ label: `$(root-folder) ${s.name}`, description: 'top level', s, id: '', uri: uriIn(s, '/') }] : []),
		...[...s.vault.folderPaths].filter(([, p]) => !inTrash(p)).map(([id, p]) => ({ label: `$(folder) ${p.substring(1).split('/').join(' / ')}`, description: states.size > 1 ? s.name : undefined, s, id, uri: uriIn(s, p) })).sort((a, b) => Number(b.id === o.first) - Number(a.id === o.first)),
		...(o.extra ? [{ label: o.extra, s, uri: uriIn(s, '/') }] : [])]);
	return vscode.window.showQuickPick(items, { title, matchOnDescription: true });
}

/** The notebook of a right-clicked item: itself, or the one a note is in. */
const dirOf = (node?: vscode.Uri) => (!stateOf(node) ? undefined : entryAt(node)?.e.kind === 'dir' ? node : node!.with({ path: parentPath(node!.path) }));
const showNote = async (s: VState, noteId: string) => { const uri = noteUri(s, noteId); if (uri) await vscode.window.showTextDocument(uri, { preview: false }); };

async function newNote(node?: vscode.Uri, todo = false) {
	if (!(await ensureSomeUnlocked())) return;
	const dir = dirOf(node), given = stateOf(dir), id = dir && given?.vault && !outside(dir.path) ? notebookAt(given.vault, dir.path) : undefined, what = todo ? 'New to-do' : 'New note';
	const where = given && id ? { s: given, id } : await pickNotebook(`${what} in which notebook?`, { s: given }), title = where && await ask(what, what, 'Title');
	if (!title) return;
	let made = '';
	await write(where.s, async w => { made = (await createNote(w, where.id!, title, '', { isTodo: todo })).id; });
	await showNote(where.s, made);
}

async function newNotebook(node?: vscode.Uri) {
	if (!(await ensureSomeUnlocked())) return;
	const dir = dirOf(node), where = dir && !outside(dir.path) ? dir : (await pickNotebook('New notebook inside…', { s: stateOf(dir), top: true }))?.uri, name = where && await ask('New notebook', '', 'Name');
	if (name) await joplinFs.createDirectory(child(where, safeName(name, 'Untitled notebook')));
}

async function renameItem(node?: vscode.Uri) {
	const t = chosen(node);
	if (!t) return;
	const isNote = t.e.kind === 'note', current = (t.v.notes.get(t.id) ?? t.v.folders.get(t.id))!.title, title = await ask(isNote ? 'Rename note' : 'Rename notebook', current);
	if (title && title !== current) await renameUri(t.uri, child(t.uri.with({ path: parentPath(t.uri.path) }), safeName(title, 'Untitled') + (isNote ? noteExt(isHtmlName(t.e.name)) : '')));
}
/** Renames or moves through VS Code, which moves the open tabs (unsaved ones too) along, also those of notes in a notebook. */
async function renameUri(from: vscode.Uri, to: vscode.Uri) {
	const e = new vscode.WorkspaceEdit();
	e.renameFile(from, to);
	if (!(await vscode.workspace.applyEdit(e))) throw new Error('Not done: the name may be taken.');
}

async function moveItem(node?: vscode.Uri, all?: vscode.Uri[]) {
	const ts = targets(node, all), t = ts[0], dest = t && await pickNotebook(`Move ${many(ts)} to…`, { s: t.s, top: ts.some(x => x.e.kind === 'dir') });
	if (dest) for (const x of ts.filter(x => x.s === t.s)) await run(`Move "${x.e.name}"`, () => renameUri(x.uri, child(dest.uri, x.e.name))); // (one by one: one taken name stops only that one)
}

async function trashItem(node?: vscode.Uri, all?: vscode.Uri[]) {
	const ts = targets(node, all);
	if (ts.some(t => inTrash(t.uri.path))) return deleteForever(node, all);
	await writeEach(ts, async (v, ids) => { for (const id of ids) await trash(v, id); });
}
const restoreItem = (node?: vscode.Uri, all?: vscode.Uri[]) => writeEach(targets(node, all), async (v, ids) => { for (const id of ids) await restore(v, id); });

async function deleteForever(node?: vscode.Uri, all?: vscode.Uri[]) {
	const ts = targets(node, all);
	if (ts.length && await confirm(forGood(`${many(ts)}${ts.some(x => x.e.kind === 'dir') ? ' and their contents' : ''}`), DELETE_FOR_GOOD)) await writeEach(ts, (v, ids) => deletePermanently(v, ...ids));
}

/** A note's tags: tick existing ones, or type to add a new one. */
async function editTags(node?: vscode.Uri) {
	const c = chosenNote(node);
	if (!c) return;
	type Item = vscode.QuickPickItem & { title: string };
	const { s, v, n } = c, qp = vscode.window.createQuickPick<Item>(), current = new Set(v.tagsOfNote(n.id)), tags = [...v.tags.values()].sort(byTitle), base: Item[] = tags.map(x => ({ label: x.title, title: x.title }));
	Object.assign(qp, { canSelectMany: true, ignoreFocusOut: true, title: `Tags of "${n.title}"`, placeholder: 'Tick the tags; type to add a new one', items: base });
	qp.selectedItems = base.filter((_, i) => current.has(tags[i]));
	qp.onDidChangeValue(val => {
		const text = val.trim(), selected = qp.selectedItems, added = selected.filter(x => !base.includes(x));
		const isNew = text && ![...base, ...added].some(b => b.title.toLowerCase() === text.toLowerCase());
		qp.items = [...(isNew ? [{ label: `$(add) New tag "${text}"`, title: text, alwaysShow: true }] : []), ...added, ...base];
		qp.selectedItems = qp.items.filter(i => selected.includes(i));
	});
	const picked = await quickPick(qp);
	if (picked) await write(s, w => setNoteTags(w, n.id, picked.map(i => i.title)));
}
/** On a note in a tag's folder in Tags: removes that tag from the note. */
async function removeTagFromNote(node?: vscode.Uri) { if (node && inTags(node.path) && entryAt(node)?.e.kind === 'note') await joplinFs.delete(node); }

/** "Copy Link": the note as a Joplin link, [Title](:/id), to paste into another note. */
async function copyLink(node?: vscode.Uri) {
	const c = chosenNote(node);
	if (!c) return;
	await vscode.env.clipboard.writeText(joplinLink(c.n.title, c.n.id));
	vscode.window.setStatusBarMessage(`Copied a link to "${c.n.title}"`, 4000);
}

/** Moves a note up or down in Joplin's custom order (offering to switch to it); a pinned one among the pins, whatever the order. */
async function moveInOrder(by: number, node?: vscode.Uri) {
	const c = chosenNote(node);
	if (!c) return;
	const { s, v, n } = c, already = (among = '') => { vscode.window.setStatusBarMessage(`"${n.title}" is already ${by < 0 ? 'first' : 'last'}${among}.`, 4000); };
	if (n.deletedTime) return info('Choose a note in a notebook.');
	if (v.pinned.has(n.id)) {
		const pins = v.pinsIn(n.parentId), i = pins.indexOf(n.id);
		return pins[i + by] ? write(s, w => placePins(w, [n.id], pins[by < 0 ? i - 1 : i + 2])) : already(' among the pinned notes');
	}
	if (sortOptions().notesField !== 'custom') {
		if (!(await vscode.window.showInformationMessage('Notes are in a fixed order. Use Joplin\'s custom order, to arrange them yourself?', 'Use Custom Order'))) return;
		await cfg().update('notes.sortBy', 'custom', vscode.ConfigurationTarget.Global);
	}
	// Among the notes it is listed with: with "uncompleted to-dos on top", those to-dos and the other notes are apart (pinned ones too).
	const onTop = (x: Note) => sortOptions().uncompletedTodosOnTop && x.isTodo && !x.todoCompleted;
	const siblings = [...v.notes.values()].filter(x => x.parentId === n.parentId && inNotebook(x) && !v.pinned.has(x.id) && onTop(x) === onTop(n)).sort(customOrder), other = siblings[siblings.findIndex(x => x.id === n.id) + by];
	if (!other) return already(onTop(n) ? ' among the uncompleted to-dos (they stay on top)' : '');
	await write(s, async w => { // swapped, as Joplin does; with equal values, just past the neighbour
		await updateItem(w, n.id, { order: n.order !== other.order ? other.order : other.order - by });
		if (n.order !== other.order) await updateItem(w, other.id, { order: n.order });
	});
}

/** Pins notes to the top of their notebooks, or unpins them (if all are pinned): Joplin's tag "pinned", so on every device. */
async function togglePin(node?: vscode.Uri, all?: vscode.Uri[]) {
	const any = targets(node, all), ts = any.filter(x => x.e.kind === 'note'), pin = ts.some(x => !x.v.pinned.has(x.id));
	if (!ts.length) return any.length ? info('Choose a note.') : undefined;
	await writeEach(ts, async (v, ids) => {
		const tags = pin ? [v.pinTags()[0] ?? await createTag(v, PIN_TAG)] : v.pinTags(); // (made once: what is written here is in the vault's lists only after)
		for (const id of ids) for (const tag of tags) if (!pin) await removeTag(v, id, tag.id); else if (!v.pinned.has(id)) await addTag(v, id, tag.id);
	});
}

async function toggleTodo(node?: vscode.Uri) {
	const c = chosenNote(node);
	if (c) await write(c.s, w => updateItem(w, c.n.id, c.n.isTodo ? { todoCompleted: !c.n.todoCompleted } : { isTodo: true }));
}

const dueText = (ms: number) => { const d = new Date(ms), p = (x: number) => String(x).padStart(2, '0'); return `${d.getFullYear()}-${p(d.getMonth() + 1)}-${p(d.getDate())} ${p(d.getHours())}:${p(d.getMinutes())}`; };

/** A to-do's due date, as in Joplin (a note gets one by becoming a to-do). VS Code reminds when it comes, while unlocked. */
async function setDueDate(node?: vscode.Uri) {
	const c = chosenNote(node);
	if (!c) return;
	const text = await vscode.window.showInputBox({ title: `Due date of "${c.n.title}"`, value: c.n.todoDue ? dueText(c.n.todoDue) : '', ignoreFocusOut: true,
		prompt: 'E.g. 2026-12-20 14:30, tomorrow 9:00, +3d, +2h. Empty: no due date.',
		validateInput: x => { const ms = parseDue(x); return ms === undefined ? 'Not understood: try 2026-12-20 14:30, today 18:00, tomorrow, +3d' : { message: ms ? `Due ${dateTime(ms)}` : 'No due date', severity: vscode.InputBoxValidationSeverity.Info }; } });
	const todoDue = text === undefined ? undefined : parseDue(text);
	if (todoDue !== undefined) await write(c.s, w => updateItem(w, c.n.id, { todoDue, isTodo: true }));
}

let alarmsFrom = Date.now();
/** Every 20 s: to-dos that fell due since (not done, not in the Trash) are announced once. */
function announceDue() {
	const now = Date.now();
	for (const s of unlockedStates()) for (const n of s.vault.notes.values()) {
		if (!n.isTodo || n.todoCompleted || n.deletedTime || n.todoDue <= alarmsFrom || n.todoDue > now) continue;
		info(`To-do due: "${n.title}"`, { Open: () => showNote(s, n.id), 'Mark as Done': () => run('Mark as Done', () => write(s, w => updateItem(w, n.id, { todoCompleted: true }))) });
	}
	alarmsFrom = now;
}

// Earlier versions open read-only at joplin-version://<sync folder>/<note>/<revision>/<title>, decrypted in memory only.
const versionsProvider: vscode.TextDocumentContentProvider = { provideTextDocumentContent: uri => pageTexts.get(uri.toString()) ?? 'Locked.' };

/** "Note History…": the note's earlier versions (newest first) to compare with the current one, or to bring back (undoably). */
async function showHistory(node?: vscode.Uri) {
	const c = chosenNote(node);
	if (!c) return;
	type Item = vscode.QuickPickItem & { i: number };
	const { s, v, n } = c, items: Item[] = [], buttons = [{ iconPath: new vscode.ThemeIcon('discard'), tooltip: 'Bring back this version (Ctrl+Z in the note undoes it)' }];
	const revs = await busy(`Reading the history of "${n.title}"`, async () => {
		const all = await v.revisionsOf(n.id);
		for await (const { i, r, x } of versionsOf(all)) if (x) items.unshift({ i, label: dateTime(r.time), description: x.title !== n.title ? x.title : '', detail: `${count(x.body.length)} characters: ${x.body.substring(0, 400).replace(/\s+/g, ' ').substring(0, 80)}`, buttons });
		return all; // (items: newest first; damaged ones left out)
	});
	if (!revs.length) return info(`No earlier versions of "${n.title}" in the sync folder. Joplin's desktop and mobile apps keep them (Joplin: Note History).`);
	if (!items.length) return warn(`The earlier versions of "${n.title}" in the sync folder are damaged and can't be shown.`);
	const qp = vscode.window.createQuickPick<Item>();
	Object.assign(qp, { title: `History of "${n.title}"`, placeholder: 'Choose a version to compare with the current one', items, matchOnDetail: true });
	const bringBack = async (item: Item) => {
		const current = noteUri(s, n.id), x = revisionText(revs, item.i);
		if (!current || !x) return;
		const doc = await vscode.workspace.openTextDocument(current), ed = new vscode.WorkspaceEdit();
		ed.replace(current, new vscode.Range(doc.positionAt(0), doc.positionAt(doc.getText().length)), x.body);
		if (await vscode.workspace.applyEdit(ed)) { await vscode.window.showTextDocument(doc); info(`Brought back the version of ${item.label}. Ctrl+Z in the note undoes it.`); }
	};
	qp.onDidTriggerItemButton(({ item }) => { qp.hide(); background(run('Note History', () => bringBack(item))); });
	const picked = (await quickPick(qp))?.[0];
	if (picked) await compareVersion(s, n, revs, picked.i);
}

/** "Show Info": a note's or notebook's details, in the Markdown preview. */
async function showInfo(node?: vscode.Uri) {
	const t = chosen(node);
	if (!t) return;
	const text = await busy(`Reading "${t.e.name}"`, () => infoText(t.v, t.id)), uri = uriIn(t.s, `/.info/${t.id}/${safeName(noteTitleOf(t.e.name), 'Untitled')} (info).md`);
	if (!t.v.unlocked) return;
	pageTexts.set(uri.toString(), text);
	await exec('markdown.showPreview', uri);
}

/** An earlier version beside the note as it is now (its text kept in memory while shown). */
async function compareVersion(s: VState, n: Note, revs: Revision[], i: number) {
	const current = noteUri(s, n.id), x = revisionText(revs, i);
	if (!x || !current) return;
	const uri = vscode.Uri.from({ scheme: VERSION_SCHEME, authority: s.id, path: `/${n.id}/${revs[i].id}/${safeName(x.title, 'Untitled')}.md` });
	pageTexts.set(uri.toString(), x.body);
	await exec('vscode.diff', uri, current, `${n.title}: ${dateTime(revs[i].time)} ↔ now`);
}
/** From a history entry clicked in "Show Info": a note's earlier version (by its ID), beside the note as it is now. */
async function openVersion(s: VState, noteId: string, revisionId: string) {
	const n = s.vault?.notes.get(noteId), revs = n ? await s.vault!.revisionsOf(noteId) : [], i = revs.findIndex(r => r.id === revisionId);
	if (i >= 0) await compareVersion(s, n!, revs, i); else info('That version is no longer in the sync folder.');
}

/** A notebook's icon, as Joplin sets it: an emoji (picked, typed or pasted), or none. */
async function setNotebookIcon(node?: vscode.Uri) {
	const t = target(node);
	if (t?.e.kind !== 'dir') return info('Choose a notebook.');
	type Item = vscode.QuickPickItem & { value: string };
	const qp = vscode.window.createQuickPick<Item>();
	const base: Item[] = [{ label: '$(close) No icon', value: '' }, ...'📁 📂 📒 📓 📔 📕 📗 📘 📙 📚 📝 🗂️ 💼 🏠 🏢 💡 ⭐ ❤️ ✅ 📌 🔒 🔬 💻 🎓 🎨 🎵 ✈️ 🛒 💰 🍳 🏃 🌱 🐛 🚀 🧪 📅'.split(' ').map(c => ({ label: c, value: c }))];
	Object.assign(qp, { title: `Icon of "${t.e.name}"`, placeholder: 'Pick an emoji, or type or paste any emoji', items: base });
	qp.onDidChangeValue(val => {
		const text = val.trim();
		qp.items = text.length <= 16 && /^[\p{Extended_Pictographic}\p{Regional_Indicator}]/u.test(text) ? [{ label: text, description: 'use this', value: text, alwaysShow: true }, ...base] : base;
	});
	const picked = (await quickPick(qp))?.[0];
	if (picked) await write(t.s, w => updateItem(w, t.id, { icon: picked.value ? JSON.stringify({ emoji: picked.value, name: '', type: 1, dataUrl: '' }) : '' }));
}

// A conflicting version is a copy of a note, made when it changed on two devices; the note holds the current version.

interface Conflict { s: VState; v: Vault; copy: Note; current?: Note }
/** The conflicting version a command is for (right-clicked, or in the active editor, also the right side of a diff), with its note. */
function conflictOf(node?: vscode.Uri): Conflict | undefined {
	const { t, n } = noteOf(node);
	return t && n?.isConflict ? { s: t.s, v: t.v, copy: n, current: original(t.v, n) } : info(`Choose a note in ${CONFLICTS_DIR}.`);
}

/** VS Code's diff view: the current version (the note) on the left, the conflicting version on the right. */
async function compareConflict(node?: vscode.Uri) {
	const c = conflictOf(node);
	if (!c) return;
	const other = c.current ?? c.v.notes.get(c.copy.conflictOriginalId); // or the note in the Trash
	if (!other) return info(`"${c.copy.title}": note deleted for good; nothing to compare.`);
	await exec('vscode.diff', noteUri(c.s, other.id), noteUri(c.s, c.copy.id), `${other.title}: ${c.current ? 'current' : 'deleted'} version ↔ conflicting version`);
}

/** Puts the conflicting version's text into the note, and the conflicting version in the Trash; without a note, it becomes the note. */
async function keepConflict(node?: vscode.Uri) {
	const c = conflictOf(node);
	if (!c) return;
	const { s, copy, current } = c;
	if (!current) {
		await write(s, w => updateItem(w, copy.id, { notConflict: true }));
		return info(`"${copy.title}" is an ordinary note again.`);
	}
	if (await confirm(`Replace "${current.title}" with this version?`, 'Use This Version')) await endConflict(c, w => updateItem(w, current.id, { body: copy.body, ...(copy.title !== current.title ? { title: copy.title } : {}) }));
}
/** Keeps the current version: the conflicting version goes to the Trash. */
async function discardConflict(node?: vscode.Uri) { const c = conflictOf(node); if (c) await endConflict(c); }

/** Moves a conflicting version to the Trash (after `first`), and shows the note instead. */
async function endConflict({ s, copy, current }: Conflict, first?: (w: Vault) => Promise<unknown>) {
	const before = noteUri(s, copy.id)?.toString();
	await write(s, async w => { await first?.(w); await trash(w, copy.id); });
	await closeTabs(u => !!before && u?.toString() === before);
	if (current) await showNote(s, current.id);
}

// ---------------------------------------------------------------- Moving around: headings, notes, folding in the Explorer

/** The previous or next heading (from VS Code's Markdown outline), round from the last to the first. */
async function stepHeading(by: number) {
	const ed = vscode.window.activeTextEditor;
	if (!ed) return;
	type Sym = { range?: vscode.Range; location?: vscode.Location; children?: Sym[] };
	const flat = (l: Sym[]): number[] => l.flatMap(x => [(x.range ?? x.location!.range).start.line, ...flat(x.children ?? [])]);
	const lines = flat(await vscode.commands.executeCommand<Sym[]>('vscode.executeDocumentSymbolProvider', ed.document.uri) ?? []).sort((a, b) => a - b);
	const at = ed.selection.active.line, line = by > 0 ? lines.find(l => l > at) ?? lines[0] : lines.reverse().find(l => l < at) ?? lines[0];
	if (line === undefined) return;
	ed.selection = new vscode.Selection(line, 0, line, 0);
	ed.revealRange(ed.selection, vscode.TextEditorRevealType.AtTop);
}

/** The previous or next note visible in the Explorer: moves its focus row by row (skipping folders) until a note opens; at the end, round. */
let stepping = false;
async function stepNote(by: number) {
	const uri = activeUri();
	if (!stateOf(uri)?.vault || stepping) return;
	stepping = true;
	const from = uri!.toString(), dirs = (d: DirEntry): number => [...d.children.values()].reduce((n, e) => n + (e.kind === 'dir' ? 1 + dirs(e) : 0), 0);
	const rows = unlockedStates().reduce((n, x) => n + 1 + dirs(x.vault.root), 1), [step, wrap] = by > 0 ? ['list.focusDown', 'list.focusFirst'] : ['list.focusUp', 'list.focusLast']; // (rows: more than the folder rows between two notes)
	try {
		await exec('revealInExplorer', uri); // focuses the note's row
		for (let i = 0; i < 2 * rows && activeUri()?.toString() === from; i++) {
			await exec(i === rows ? wrap : step); // (past the end, round)
			await exec('filesExplorer.openFilePreserveFocus'); // (opens files only)
		}
	} finally {
		stepping = false;
		await exec('workbench.action.focusActiveEditorGroup');
	}
}

/** Folds or unfolds every notebook, or every tag, in the Explorer (alternately: first folds). */
const folded = { notebooks: false, tags: false };
async function foldAll(what: keyof typeof folded) {
	const fold = folded[what] = !folded[what], top = what === 'tags' ? `/${TAGS_DIR}` : '';
	if (fold) await exec('workbench.files.action.focusFilesExplorer'); // list.collapse acts on the focused list
	for (const s of unlockedStates()) {
		const dirs: [string, DirEntry][] = [];
		const walk = (d: DirEntry | undefined, p: string) => { for (const e of d?.children.values() ?? []) if (e.kind === 'dir' && (e.tagId || e.folderId)) { dirs.push([`${p}/${e.name}`, e]); walk(e, `${p}/${e.name}`); } };
		walk(dirAt(s.vault, top), top);
		// Folding goes from the innermost folder out; unfolding shows a folder's first item, which opens the folders above it.
		for (const [p, d] of fold ? dirs.reverse() : dirs) {
			const first = [...d.children.values()].find(e => !e.hidden);
			if (fold) { await exec('revealInExplorer', uriIn(s, p)); await exec('list.collapse'); } else if (first) await exec('revealInExplorer', uriIn(s, `${p}/${first.name}`));
		}
	}
}

// ---------------------------------------------------------------- For tests

export const __test = { setVault: (v: Vault, id: string, more = false) => { if (!more) states.clear(); newState(id, v.folder, id, v.unlocked ? v : null); }, setContext: (c: vscode.ExtensionContext) => { context = c; output = { appendLine: () => undefined } as unknown as vscode.OutputChannel; }, untitled,
	state: (id: string) => states.get(id)!, flush: () => flushPending(), lockState, unlock, refresh, workspaceSettings, stepHeading, dropped, links: linkCompletions, moveInOrder, toggleOsUnlock, keepConflict, trashItem, restoreItem, togglePin, quickSearch, backlinks, page, newMasterKey, fileChanges };

// ---------------------------------------------------------------- Activation

/** Registers commands by their names in package.json; an error in one is shown under its title there. */
const registerCommands = (commands: Record<string, (...args: any[]) => unknown>) => Object.entries(commands).map(([name, fn]) => vscode.commands.registerCommand(`eliteSyncopations.${name}`, (...args) => run(declared(name).title.replace(/…$/, ''), () => fn(...args))));

export function activate(ctx: vscode.ExtensionContext) {
	context = ctx;
	output = vscode.window.createOutputChannel('EliteSyncopations (with Joplin Sync support)');
	ctx.subscriptions.push(output, fileChanges, notesChanged, vscode.workspace.registerFileSystemProvider(SCHEME, joplinFs = new JoplinFs(), { isCaseSensitive: true }),
		vscode.window.registerFileDecorationProvider(new JoplinDecorations()), ...registerCommands({ openWorkspace, saveWorkspaceAs, createVault, addSyncFolder: () => addSyncFolder() }));

	// A raw sync folder in a workspace: offer to show it decrypted instead (anything VS Code writes into it would sync).
	const offerDecrypted = async (added: readonly vscode.WorkspaceFolder[]) => {
		for (const f of added.filter(x => x.uri.scheme === 'file' && isJoplinSyncFolder(x.uri.fsPath))) {
			if (!(await confirm(`"${f.name}" is a Joplin sync folder; anything VS Code writes there syncs. Show its notes instead?`, 'Show Decrypted Notes'))) continue;
			const all = vscode.workspace.workspaceFolders || [], index = all.findIndex(w => w.uri.toString() === f.uri.toString());
			if (all.length === 1) await openNotesWindow({ folder: f.uri.fsPath, name: f.name }, true); // (would make this window all-virtual)
			else if (index >= 0) vscode.workspace.updateWorkspaceFolders(index, 1, { uri: folderUri(f.uri.fsPath), name: f.name });
		}
	};
	let notesActive = false;
	const update = (added: readonly vscode.WorkspaceFolder[]) => {
		background(offerDecrypted(added));
		syncStates();
		if (!notesActive && states.size) { notesActive = true; activateNotes(); } // (the Markdown preview starts every extension that has a plugin for it)
	};
	ctx.subscriptions.push(vscode.workspace.onDidChangeWorkspaceFolders(e => update(e.added)));
	update(vscode.workspace.workspaceFolders || []);
	return { extendMarkdownIt: markdownItPlugin };
}

/** Everything a workspace showing Joplin sync folders needs. */
function activateNotes() {
	setContext('active', true);
	background(ensureWorkspaceSettings());
	setContext('nativeSearchAvailable', nativeSearchAvailable = !!context.extension.packageJSON?.enabledApiProposals?.length);
	setContext('nativeSearch', nativeSearchOn = nativeSearchAvailable && registerNativeSearch());
	panel = new Panel();
	const view = vscode.window.createTreeView('eliteSyncopations.panel', { treeDataProvider: panel, showCollapseAll: true });
	context.subscriptions.push(view, tagStatus = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left, 49),
		statusItem = Object.assign(vscode.window.createStatusBarItem('eliteSyncopations.syncStatus', vscode.StatusBarAlignment.Left, 50), { name: 'EliteSyncopations (with Joplin Sync support) status', command: 'eliteSyncopations.showLog' }),
		vscode.languages.registerDocumentLinkProvider({ scheme: SCHEME }, noteLinks), vscode.workspace.registerTextDocumentContentProvider(VERSION_SCHEME, versionsProvider),
		vscode.workspace.onDidCloseTextDocument(d => { pageTexts.delete(d.uri.toString()); }), // (kept only while shown)
		vscode.languages.registerCompletionItemProvider({ scheme: SCHEME }, linkCompletions, '[', '/'),
		vscode.languages.registerDocumentDropEditProvider({ scheme: SCHEME }, { provideDocumentDropEdits: async (doc, _p, dt) => { const t = await dropped(doc, dt); return t === undefined ? undefined : new vscode.DocumentDropEdit(t); } }),
		...registerPaste(), ...registerCommands({
			unlock: () => unlockCommand(), unlockFolder: (a?: Arg) => unlockCommand(a), unlockWithPassword: (a?: Arg) => unlockCommand(a, true),
			lock: () => { forget(); return lockAll('Notes locked and cleared from memory.'); }, lockFolder: async (a?: Arg) => { const s = await pickState(a, 'Lock which sync folder?'); if (s) { forget(s.id); await lockState(s); } },
			refresh: async () => { touch(); for (const s of unlockedStates()) await refresh(s, { progress: true }); },
			search: quickSearch, searchAll, clearSearch: () => panel!.run(''), enableNativeSearch: setUpNativeSearch, showLog: showLog['Show Log'], deleteCache: async () => { await deleteCaches(); info('Caches deleted.'); },
			setUpPasskey: addPasskey, managePasskeys, toggleOsUnlock, changePassword, turnOnEncryption, removeSyncFolder, renameSyncFolder, attachFile, openAttachment,
			newNote: (n?: vscode.Uri) => newNote(n), newTodo: (n?: vscode.Uri) => newNote(n, true), newNotebook, renameItem, moveItem, trashItem, restoreItem, deleteForever,
			emptyTrash: async (a?: Arg) => { const o = await pickOpen(a, 'Empty the Trash of which sync folder?'); if (o) await emptyTrash(o.s); },
			editTags, removeTagFromNote, toggleTodo, togglePin, setDueDate, showHistory, showInfo, copyLink, setNotebookIcon, moveUp: (n?: vscode.Uri) => moveInOrder(-1, n), moveDown: (n?: vscode.Uri) => moveInOrder(1, n),
			cleanAttachments, restoreAttachments: restoreDeletedAttachments, exportMarkdown: exportNotes, importMarkdown: importNotes, compareConflict, keepConflict, discardConflict,
			previousHeading: () => stepHeading(-1), nextHeading: () => stepHeading(1), previousNote: () => stepNote(-1), nextNote: () => stepNote(1), foldNotebooks: () => foldAll('notebooks'), foldTags: () => foldAll('tags'),
		}),
		notesChanged.event(updateTagStatus),
		vscode.workspace.onDidChangeConfiguration(e => {
			const changed = (key: string) => e.affectsConfiguration(`eliteSyncopations.${key}`);
			if (changed('cache') && !setting('cache')) background(deleteCaches());
			if (changed('manualSave')) background(manualSaveChanged());
			if (changed('autoSaveDelay')) background(ensureWorkspaceSettings());
			if (changed('unlockGraceMinutes') && !setting('unlockGraceMinutes')) forget();
			if (Object.values(SORT_SETTINGS).some(changed)) for (const s of unlockedStates()) background(changeVault(s, () => s.vault.setSort(sortOptions())));
		}),
		vscode.extensions.onDidChange(() => background(ensureWorkspaceSettings())), // e.g. Code Spell Checker installed
		vscode.window.onDidChangeActiveTextEditor(e => {
			touch(); updateTagStatus(); panel?.update();
			const s = stateOf(e?.document.uri);
			if (s) s.lastNotebook = parentPath(e!.document.uri.path);
		}),
		vscode.window.tabGroups.onDidChangeTabs(t => {
			if (t.opened.length) background(replaceRedirectedTabs());
			for (const tab of t.opened) { // (a history entry clicked in "Show Info")
				const uri = tab.input instanceof vscode.TabInputText ? tab.input.uri : undefined, s = stateOf(uri), m = s && HISTORY_LINK.exec(uri!.path);
				if (m) { background(vscode.window.tabGroups.close(tab)); background(openVersion(s, m[1], m[2])); }
			}
		}),
		vscode.window.onDidChangeTextEditorSelection(touch), vscode.window.onDidChangeWindowState(st => { if (st.focused) touch(); }),
		view.onDidChangeSelection(touch), view.onDidExpandElement(touch));

	const timer = setInterval(() => {
		const minutes = setting<number>('autoLockMinutes');
		if (unlockedStates().length && minutes > 0 && Date.now() - lastActivity > minutes * MINUTE) background(lockAll(`Notes locked after ${count(minutes, 'idle minute')}.`));
		announceDue();
		for (const s of unlockedStates()) {
			quiet(checkOthers(s));
			if (Date.now() - (s.fullReadAt ??= Date.now()) > 10 * MINUTE) quiet(refresh(s)); // all files now and then, in case the watcher missed one
		}
	}, 20000);
	context.subscriptions.push({ dispose: () => clearInterval(timer) });
	updateStatus();
	startupUnlock = sleep(500).then(async () => { for (const s of [...states.values()]) await quiet(unlock(s)); }) // unlock as the notes workspace opens
		.finally(() => { startupUnlock = undefined; });
}

export async function deactivate() {
	forget();
	await quiet(flushPending());
	for (const s of states.values()) {
		const v = s.vault;
		if (v?.unsaved) log(s, `${count(v.unsaved, 'note')} not written before closing${await keepUnsaved(v) ? '; kept in the encrypted cache for the next unlock' : ''}.`);
		s.vault = null;
		v?.lock();
	}
}
