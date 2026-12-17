// Elite Syncopations (Joplin Sync): a Joplin sync folder's notes as files and folders of the Explorer (addresses
// joplin://<sync folder, base32>/<notebook>/<title>.md), editable and searchable, written back in Joplin's format.
// Part 1 reads and writes Joplin's sync folder format directly (no VS Code; written from Joplin's documented and observed
// format, with no code from Joplin, which is AGPL); part 2 shows it in VS Code. Nothing decrypted is written to disk,
// except by an export, on request.
import * as vscode from 'vscode';
import * as fs from 'fs';
import { promises as fsp } from 'fs';
import * as path from 'path';
import * as crypto from 'crypto';
import * as os from 'os';
import * as childProcess from 'child_process';
import * as zlib from 'zlib';
import * as http from 'http';
import { promisify } from 'util';
import { once } from 'events';
import { isUtf8 } from 'buffer';
import { Worker } from 'worker_threads';
import { base32 } from 'rfc4648';
// Libraries needed only now and then, loaded when first used (VS Code loads this extension for every Markdown preview).
/* eslint-disable @typescript-eslint/no-var-requires */
const lib = { sjcl: () => require('sjcl'), picomatch: () => require('picomatch') as typeof import('picomatch'), dmp: () => new (require('diff-match-patch') as typeof import('diff-match-patch'))() };
/* eslint-enable @typescript-eslint/no-var-requires */

const pbkdf2 = promisify(crypto.pbkdf2);
export const TYPE_NOTE = 1, TYPE_FOLDER = 2, TYPE_RESOURCE = 4, TYPE_TAG = 5, TYPE_NOTE_TAG = 6, TYPE_REVISION = 13;
const SHOWN = [TYPE_NOTE, TYPE_FOLDER, TYPE_RESOURCE, TYPE_TAG, TYPE_NOTE_TAG]; // (the kinds of item read here; others, such as revisions, only when asked for)
export const TRASH_DIR = '🗑 Trash', CONFLICTS_DIR = '⚠ Conflicts', TAGS_DIR = '# Tags';
/** A paperclip in its plain text form (Windows 11 draws the emoji one as Clippy). */
const PIN = '📌\uFE0E', PIN_TAG = 'pinned'; // (\uFE0E: drawn as a plain symbol, not a colour emoji)
export const CLIP = '📎\uFE0E';
const VIRTUAL_ORDER = [CONFLICTS_DIR, TAGS_DIR, TRASH_DIR];
const LOCK_TTL = 3 * 60 * 1000; // Joplin treats a lock as active for 3 minutes after its file was last written
const ID = /[0-9a-f]{32}/g;
/** VS Code's turn: its extensions all share this thread, so long work stops now and then. */
const pause = () => new Promise(resolve => setImmediate(resolve));
/** Runs `f` on a long text in parts of ~4M characters, with a pause between: cut after whitespace, so no word, emoji or ID is split. */
async function inParts(t: string, f: (part: string) => void) {
	for (let a = 0, ws = /\s/g; a < t.length; await pause()) {
		ws.lastIndex = a + (1 << 22);
		const b = ws.lastIndex < t.length && ws.exec(t) ? ws.lastIndex : t.length;
		f(t.substring(a, b)); a = b;
	}
}

/** Joplin's item ids: 32 hexadecimal characters. Checked before an id is ever used in a file name. */
export const isId = (id: unknown): id is string => typeof id === 'string' && /^[0-9a-f]{32}$/.test(id);
export const newId = () => crypto.randomBytes(16).toString('hex');
const iso = (t: number) => (t ? new Date(t).toISOString() : '');
const statOf = (p: string) => fsp.stat(p).catch(() => undefined);
/** Node's callback functions, promisified: for thousands of small files, about a third lighter than fs.promises' FileHandle. */
const deflate = promisify(zlib.deflateRaw), inflate = promisify(zlib.inflateRaw);
type CacheExtra = [string | undefined, [string, string][]] | null | undefined; // (a note's title and properties as stored: saving needn't decrypt it, see lastWrite)
const fd = { open: promisify(fs.open), stat: promisify(fs.fstat), read: promisify(fs.read), close: promisify(fs.close), statPath: promisify(fs.stat) };
/** Writes `target` all at once or not at all: into `tmp` (forced to disk, then its date), swapped in; `tmp` removed on failure. */
/**
 * Makes a folder in one that must exist (the sync folder): never that folder itself, which, for an unplugged drive,
 * would be made on this computer's disk (where the drive's path then is taken, and the notes seem gone).
 */
async function mkdirIn(dir: string) {
	await fsp.mkdir(dir).catch((e: NodeJS.ErrnoException) => {
		if (e.code === 'ENOENT') throw new Error(`${path.dirname(dir)} isn't there: is its drive connected?`);
		if (e.code !== 'EEXIST') throw e;
	});
}

async function writeAtomic(tmp: string, target: string, write: (fh: Awaited<ReturnType<typeof fsp.open>>)=> Promise<unknown>, o: { mtime?: Date; mode?: number } = {}) {
	await mkdirIn(path.dirname(tmp));
	try {
		const fh = await fsp.open(tmp, 'w', o.mode);
		try { await write(fh); await fh.sync(); } finally { await fh.close(); }
		if (o.mtime) await fsp.utimes(tmp, new Date(), o.mtime);
		await replaceFile(tmp, target);
	} catch (e) { await fsp.rm(tmp, { force: true }).catch(() => undefined); throw e; }
}

/**
 * Renames `from` over `to`. On Windows that fails while another program has the file open for a moment (antivirus,
 * search indexing, a cloud drive's app), so it is tried again for about 2 s, as graceful-fs does.
 */
async function replaceFile(from: string, to: string) {
	for (let i = 0; ; i++) {
		try { return await fsp.rename(from, to); } catch (e) {
			if (i >= 20 || !['EPERM', 'EBUSY', 'EACCES'].includes((e as NodeJS.ErrnoException).code ?? '')) throw e;
			await new Promise(r => setTimeout(r, 25 + i * 10));
		}
	}
}

/**
 * An independent copy of a string: engines keep a whole string alive for any substring taken from it, so a date taken
 * from an item would keep the entire decrypted item (and the encrypted file) in memory. Short ones are copies already.
 */
export const own = (s: string) => (s.length < 13 ? s : (` ${s}`).slice(1));

export async function mapLimit<T>(items: T[], limit: number, fn: (item: T)=> Promise<void>) {
	let next = 0, failed: { e: unknown } | undefined; // (after a failure: none started, those under way finished, then it's thrown; never a write still going once a lock is let go)
	await Promise.all(Array.from({ length: Math.min(limit, items.length) }, async () => { while (!failed && next < items.length) await fn(items[next++]).catch(e => { failed ??= { e }; }); }));
	if (failed) throw failed.e;
}

// ================================================================ Encryption
// "JED" + 2-hex version + 6-hex metadata length + metadata (2-hex method + 32-hex master key id) + chunks of
// 6-hex length + data. Methods 8 (KeyV1), 9 (FileV1), 10 (StringV1): AES-256-GCM with a PBKDF2-SHA512 key from the
// master key text and a per-chunk salt, each chunk JSON {salt, iv, ct} (tag at the end of ct). 1–7: older SJCL blobs.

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
/** Joplin's encrypted block: JSON {salt, iv, ct}, the key made from a password and the salt (PBKDF2-SHA512). */
const gcmBlob = (key: Buffer, salt: Buffer, data: Buffer, iv = crypto.randomBytes(12)) => JSON.stringify({ salt: salt.toString('base64'), iv: iv.toString('base64'), ct: gcmSeal(key, iv, data).toString('base64') });
async function gcmDecrypt(password: string, blob: { salt: string; iv: string; ct: string }, iterations: number): Promise<Buffer> {
	const pw = Buffer.from(password, 'utf8'), salt = Buffer.from(blob.salt, 'base64');
	// A few iterations (per-chunk keys) are faster done directly than through Node's thread pool.
	const key = iterations < 1000 ? crypto.pbkdf2Sync(pw, salt, iterations, 32, 'sha512') : await pbkdf2(pw, salt, iterations, 32, 'sha512');
	return gcmOpen(key, Buffer.from(blob.iv, 'base64'), Buffer.from(blob.ct, 'base64'));
}

function sjclDecrypt(key: string, text: string): string {
	let iter: unknown;
	try { iter = JSON.parse(text).iter; } catch { /* reported below */ }
	if (iter !== undefined && !(Number(iter) <= 100000)) throw new Error('Decryption failed: unexpected key-stretching count'); // (Joplin uses 101 to 10,000; a huge one would freeze VS Code)
	try { return lib.sjcl().decrypt(key, text); } catch (e) { throw new Error(`Decryption failed: ${(e as Error)?.message ?? e}`); }
}

/** Decrypts one master key with the master password; returns the key's text. */
export async function decryptMasterKey(mk: MasterKeyInfo, password: string): Promise<string> {
	const method = Number(mk.encryption_method);
	if (method === 8) return (await gcmDecrypt(password, JSON.parse(mk.content), 220000)).toString('hex');
	if (!SJCL.has(method)) throw new Error(`Unsupported master key encryption method: ${method}`);
	const plain = sjclDecrypt(password, mk.content);
	if (method === 2 && mk.checksum && crypto.createHash('sha256').update(plain, 'utf8').digest('hex') !== mk.checksum) throw new Error('Master key checksum mismatch');
	return plain;
}

/** Encrypted data's first 11 characters ("JED", version 01, metadata length): the metadata's length. */
/** What decryption says of data that can't be read (an altered or cut-short file), whatever failed within. */
const DAMAGED = 'Damaged: the encrypted data can\'t be read (cut short or altered).';
function jedLength(head: string) {
	if (head.startsWith('JLD')) throw new LockedError();
	if (!head.startsWith('JED') || parseInt(head.substring(3, 5), 16) !== 1) throw new Error('Data is not in Joplin\'s encrypted format');
	const n = parseInt(head.substring(5, 11), 16);
	if (!n) throw new Error(DAMAGED);
	return n;
}
/** The metadata: method (2 hex) and master key ID, whose key must be unlocked. */
function jedKey(md: string, keys: Map<string, string>) {
	const id = md.substring(2, 34), key = keys.get(id);
	if (!key) throw new Error(/^[0-9a-f]{32}$/.test(id) ? `Master key ${id} is not unlocked` : DAMAGED);
	return { method: parseInt(md.substring(0, 2), 16), key };
}

/** Decrypts Joplin's encrypted text of `length` characters, read part by part through `read` (from a string, or a file). */
async function decryptChunks(read: (pos: number, n: number)=> string | Promise<string>, length: number, keys: Map<string, string>, onChunk: (plain: string)=> void) {
	const mdSize = jedLength(await read(0, 11)), { method, key } = jedKey(await read(11, mdSize), keys);
	for (let pos = 11 + mdSize, n = 0; pos < length;) {
		const len = parseInt(await read(pos, 6), 16);
		if (isNaN(len) || pos + 6 + len > length) throw new Error(DAMAGED);
		const block = await read(pos + 6, len);
		pos += 6 + len;
		if (len) onChunk(await decryptBlock(method, key, block));
		if (++n % 32 === 0) await pause(); // (VS Code's turn now and then: a 100 MB note held it for ~1 s)
	}
}

/** One encrypted block's text (for attachments, base64). */
async function decryptBlock(method: number, key: string, block: string): Promise<string> {
	// (method 8, KeyV1, is for master keys only: 220,000 rounds per block, so refused here, where an item could repeat it)
	if (method !== 9 && method !== 10 && !SJCL.has(method)) throw new Error(Number.isNaN(method) ? DAMAGED : `Unsupported encryption method: ${method}`);
	try {
		if (method !== 9 && method !== 10) { const out = sjclDecrypt(key, block); return method === 5 || method === 7 ? unescape(out) : out; }
		return (await gcmDecrypt(key, JSON.parse(block), 3)).toString(method === 10 ? 'utf16le' : 'base64');
	} catch { throw new Error(DAMAGED); }
}

/** An encrypted attachment's data, read and decrypted block by block from its file (never all of its text at once). */
export async function decryptBinaryFile(file: string, keys: Map<string, string>, sizeHint = 0): Promise<Buffer> {
	const fh = await fsp.open(file, 'r'), parts: Buffer[] = [];
	let filled = 0, out = Buffer.alloc(0);
	try {
		const size = (await fh.stat()).size;
		out = Buffer.allocUnsafe(Math.max(0, Math.min(sizeHint, size))); // the size Joplin recorded, filled in place (no second copy); never more than the file

		let pos = 0;
		const read = async (n: number) => {
			const b = Buffer.alloc(n), { bytesRead } = await fh.read(b, 0, n, pos);
			if (bytesRead < n) throw new Error('Encrypted data is cut short');
			pos += n;
			return b.toString('latin1');
		};
		const { method, key } = jedKey(await read(jedLength(await read(11))), keys);
		while (pos < size) {
			const len = parseInt(await read(6), 16);
			if (isNaN(len)) throw new Error(DAMAGED);
			if (!len) continue;
			const part = Buffer.from(await decryptBlock(method, key, await read(len)), 'base64');
			if (!parts.length && filled + part.length <= out.length) filled += part.copy(out, filled); else parts.push(part); // (bigger than recorded: kept apart)
		}
	} finally { await fh.close(); }
	return parts.length ? Buffer.concat([out.subarray(0, filled), ...parts]) : out.subarray(0, filled);
}

/**
 * Decrypts text in Joplin's format for items (StringV1, method 10); null for anything else or any problem, which
 * decryptChunks then handles (and reports). Self-contained: it runs in worker threads (see DecryptPool).
 */
function decryptV10(text: string, keys: Map<string, string>): string | null {
	const crypto = require('crypto') as typeof import('crypto'); // eslint-disable-line @typescript-eslint/no-var-requires
	const md = text.startsWith('JED01') ? parseInt(text.substring(5, 11), 16) : 0, key = keys.get(text.substring(13, 45)), out: string[] = [];
	if (!md || parseInt(text.substring(11, 13), 16) !== 10 || !key) return null;
	try {
		for (let pos = 11 + md, len = 0; pos < text.length; pos += 6 + len) {
			len = parseInt(text.substring(pos, pos + 6), 16);
			if (!len) { if (isNaN(len)) return null; continue; }
			const b = JSON.parse(text.substring(pos + 6, pos + 6 + len)), ct = Buffer.from(b.ct, 'base64');
			if (ct.length < 16) return null;
			const d = crypto.createDecipheriv('aes-256-gcm', crypto.pbkdf2Sync(Buffer.from(key, 'utf8'), Buffer.from(b.salt, 'base64'), 3, 32, 'sha512'), Buffer.from(b.iv, 'base64'), { authTagLength: 16 });
			d.setAuthTag(ct.subarray(ct.length - 16));
			out.push(Buffer.concat([d.update(ct.subarray(0, ct.length - 16)), d.final()]).toString('utf16le'));
		}
	} catch { return null; }
	return out.join('');
}

/**
 * Worker threads (one per spare core, at most 4) that decrypt items while many are read (a cold unlock): faster on
 * several cores, and VS Code's own thread stays free. If a worker fails, the rest is decrypted here.
 */
class DecryptPool {
	private workers: Worker[] = [];
	private waiting = new Map<number, (plain: string | null)=> void>();
	private next = 0;
	public constructor(keys: Map<string, string>) {
		for (let i = Math.min(4, Math.max(1, os.availableParallelism() - 1)); i > 0; i--) {
			let w: Worker;
			try {
				w = new Worker(`const { parentPort, workerData } = require('worker_threads'), decrypt = ${decryptV10.toString()};
					parentPort.on('message', ([id, text]) => parentPort.postMessage([id, decrypt(text, workerData)]));`, { eval: true, workerData: keys });
			} catch { break; } // (no worker threads: everything is decrypted here)
			w.on('message', ([id, plain]: [number, string | null]) => { this.waiting.get(id)?.(plain); this.waiting.delete(id); });
			w.on('error', () => this.close());
			this.workers.push(w);
		}
	}
	public decrypt(text: string): Promise<string | null> {
		if (!this.workers.length) return Promise.resolve(null);
		const id = this.next++;
		return new Promise(resolve => { this.waiting.set(id, resolve); this.workers[id % this.workers.length].postMessage([id, text]); });
	}
	public close() {
		for (const w of this.workers.splice(0)) w.terminate().catch(() => undefined);
		for (const resolve of this.waiting.values()) resolve(null);
		this.waiting.clear();
	}
}

export async function decryptString(text: string, keys: Map<string, string>): Promise<string> {
	const parts: string[] = [];
	await decryptChunks((pos, n) => text.substring(pos, pos + n), text.length, keys, p => parts.push(p));
	return parts.join('');
}

/**
 * An item file, through an open handle: its outer properties, and its text (decrypted if encrypted) when asked. A large
 * encrypted one is read a block at a time, never whole: a long note's file is 267 MB, which as text, beside its
 * decrypted parts and their join, took ~0.75 GB.
 */
async function openItem(h: number, size: number, keys: Map<string, string>): Promise<{ outer: Item; text: (pool?: DecryptPool)=> Promise<string> }> {
	let win: Buffer | undefined, from = 0, len = 0; // (read 4 MB ahead, ~25 blocks a read; positions in bytes: the encrypted text is ASCII)
	const at = async (pos: number, n: number) => {
		if (pos < from || pos + n > from + len) { win ??= Buffer.allocUnsafe(Math.max(n, 1 << 22)); if (n > win.length) win = Buffer.allocUnsafe(n); from = pos; len = (await fd.read(h, win, 0, win.length, pos)).bytesRead; }
		return win!.toString('latin1', pos - from, Math.min(pos - from + n, len));
	};
	if (size > 8 << 20) { // (the encrypted text is one line among the properties; the others are within the first and last 64 KB)
		const head = await at(0, 1 << 16), tail = await at(size - (1 << 16), 1 << 16), m = /(?:^|\n)encryption_cipher_text: *(?=JED)/.exec(head), nl = tail.indexOf('\n');
		const from = m ? m.index + m[0].length : 0, to = size - tail.length + nl - (tail[nl - 1] === '\r' ? 1 : 0);
		const outer = m && nl >= 0 && to > from ? parseItem(Buffer.from(head.substring(0, from) + tail.substring(nl), 'latin1').toString()) : undefined;
		if (outer && getProp(outer, 'encryption_applied') === '1') return { outer, text: async () => { const parts: string[] = []; await decryptChunks((p, n) => at(from + p, Math.min(n, to - from - p)), to - from, keys, x => parts.push(x)); return parts.join(''); } };
	} // (otherwise, or not in that form: read whole)
	const buf = Buffer.allocUnsafe(size), content = buf.toString('utf8', 0, (await fd.read(h, buf, 0, size, 0)).bytesRead), outer = parseItem(content), cipher = getProp(outer, 'encryption_cipher_text') ?? '';
	return { outer, text: async pool => (getProp(outer, 'encryption_applied') !== '1' ? content : (await pool?.decrypt(cipher)) ?? decryptString(cipher, keys)) };
}

/** Encrypts as Joplin's apps do: a header, then chunks, each AES-256-GCM with a key from the master key and its own salt. */
function* encryptChunks(keyText: string, keyId: string, method: number, count: number, chunk: (i: number)=> Buffer): Generator<string> {
	const md = `${method.toString(16).padStart(2, '0')}${keyId}`;
	yield `JED01${md.length.toString(16).padStart(6, '0')}${md}`;
	for (let i = 0; i < count; i++) {
		const salt = crypto.randomBytes(32), block = gcmBlob(crypto.pbkdf2Sync(Buffer.from(keyText, 'utf8'), salt, 3, 32, 'sha512'), salt, chunk(i));
		yield block.length.toString(16).padStart(6, '0') + block;
	}
}
/** Text: method StringV1, 65,536 characters per chunk. */
const stringChunks = (keyText: string, keyId: string, plain: string) => encryptChunks(keyText, keyId, 10, Math.ceil(plain.length / 65536), i => Buffer.from(plain.substring(i * 65536, (i + 1) * 65536), 'utf16le'));
export const encryptString = (keyText: string, keyId: string, plain: string) => [...stringChunks(keyText, keyId, plain)].join('');
/** An attachment's data: method FileV1, 65,535 bytes per chunk (a multiple of 3, so the chunks' base64 joins cleanly). */
export const encryptBinary = (keyText: string, keyId: string, data: Buffer) =>
	encryptChunks(keyText, keyId, 9, Math.max(1, Math.ceil(data.length / 65535)), i => data.subarray(i * 65535, (i + 1) * 65535));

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
		props.push([line.substring(0, p).trim(), val.length * 2 < content.length ? own(val) : val]); // (copied when it's a small part: an encrypted note's text is nearly all of it)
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
/** Joplin's escaping of line breaks in titles and properties, and its reverse (exactly as Joplin does). */
export const escapeProp = (v: string) => v.replace(/\\n/g, '\\\\n').replace(/\\r/g, '\\\\r').replace(/\n/g, '\\n').replace(/\r/g, '\\r');
const UNESCAPE: [RegExp, string][] = [[/\\n/g, '\n'], [/\\r/g, '\r'], [/\\\n/g, '\\n'], [/\\\r/g, '\\r']];
const unescapeProp = (v: string) => UNESCAPE.reduce((s, [re, to]) => s.replace(re, to), v);
/** A revision's title_diff or body_diff: Joplin writes them JSON-quoted, then escaped as any other property. */
const diffProp = async (v = '') => { // (each step a pass over the text: a long note's whole first version, ~0.1–0.3 s each, a pause between)
	const long = v.length > 1 << 20;
	let s: string = v.startsWith('"') ? (long && await pause(), JSON.parse(v)) : v;
	for (const [re, to] of UNESCAPE) { if (long) await pause(); s = s.replace(re, to); }
	return s;
};
const parseTime = (v: string | undefined) => (!v ? 0 : /^\d+$/.test(v) ? Number(v) : Date.parse(v) || 0);

export interface Folder { id: string; title: string; parentId: string; icon: string; deletedTime: number; createdTime?: number; updatedTime?: number }
export interface Note {
	id: string; title: string; body: string; parentId: string; createdTime: number; updatedTime: number;
	isTodo: boolean; todoCompleted: boolean; todoDue: number; isConflict: boolean; deletedTime: number; isHtml: boolean; locked: boolean; order: number;
	conflictOriginalId: string; // for a conflict copy: the note it is a copy of ('' if unknown)
	sourceUrl?: string; location?: [number, number, number]; // (only if set: where it was saved from, latitude, longitude, altitude)
}
export interface Tag { id: string; title: string }
export interface Resource { id: string; title: string; mime: string; fileExtension: string; blobEncrypted: boolean; size: number }
/** What one file of the sync folder holds, once decrypted. Kind 0: something not shown here (revisions, settings…). */
export type Entity = { t: 1; v: Note } | { t: 2; v: Folder } | { t: 4; v: Resource } | { t: 5; v: Tag } | { t: 6; v: { noteId: string; tagId: string; time?: number } } | { t: 0; k?: number }; // 0: kept unread; k: its type (13: a note's earlier version)

export function toEntity(item: Item, fileId: string): Entity {
	const p = Object.fromEntries(item.props);
	const id = isId(p.id) ? p.id : fileId, title = unescapeProp(item.title || '');
	switch (Number(p.type_)) {
	case TYPE_FOLDER: return { t: 2, v: { id, title, parentId: p.parent_id || '', icon: p.icon || '', deletedTime: parseTime(p.deleted_time), createdTime: parseTime(p.user_created_time || p.created_time), updatedTime: parseTime(p.user_updated_time || p.updated_time) } };
	case TYPE_NOTE: {
		const body = item.body || '', locked = body.startsWith('JLD') || p.is_locked === '1';
		return { t: 1, v: {
			id, title, body: locked ? '' : body, parentId: p.parent_id || '',
			createdTime: parseTime(p.user_created_time || p.created_time), updatedTime: parseTime(p.user_updated_time || p.updated_time),
			isTodo: p.is_todo === '1', todoCompleted: !!parseTime(p.todo_completed), todoDue: parseTime(p.todo_due), isConflict: p.is_conflict === '1', deletedTime: parseTime(p.deleted_time),
			isHtml: p.markup_language === '2', locked, order: Number(p.order) || 0,
			conflictOriginalId: p.is_conflict === '1' && isId(p.conflict_original_id) ? p.conflict_original_id : '',
			...(p.source_url ? { sourceUrl: unescapeProp(p.source_url) } : {}), ...(Number(p.latitude) || Number(p.longitude) ? { location: [Number(p.latitude), Number(p.longitude), Number(p.altitude) || 0] } : {}),
		} };
	}
	case TYPE_TAG: return { t: 5, v: { id, title } };
	case TYPE_NOTE_TAG: return isId(p.tag_id) && isId(p.note_id) ? { t: 6, v: { noteId: p.note_id, tagId: p.tag_id, time: parseTime(p.created_time) } } : { t: 0 };
	case TYPE_RESOURCE: return { t: 4, v: { id, title, mime: /^[\w.+-]+\/[\w.+-]+$/.test(p.mime || '') ? p.mime : 'application/octet-stream', fileExtension: p.file_extension || '', blobEncrypted: p.encryption_blob_encrypted === '1', size: Number(p.size) || 0 } };
	default: return { t: 0, k: Number(p.type_) || undefined };
	}
}

// ================================================================ The vault: reading, the notes tree

export interface DirEntry { kind: 'dir'; name: string; children: Map<string, DirEntry | NoteEntry>; folderId?: string; tagId?: string; rank?: number; hidden?: boolean }
export interface NoteEntry { kind: 'note'; name: string; noteId: string; rank?: number; hidden?: boolean }

/** The same choices as Joplin's View → Sort notes by / Sort notebooks by. */
export interface SortOptions {
	notesField: 'updated' | 'created' | 'title' | 'custom'; notesReverse: boolean; uncompletedTodosOnTop: boolean; showCompletedTodos: boolean;
	notebooksField: 'title' | 'lastNoteUpdated'; notebooksReverse: boolean; tagsField: 'title' | 'noteCount'; tagsReverse: boolean;
}
export const DEFAULT_SORT: SortOptions = {
	notesField: 'updated', notesReverse: true, uncompletedTodosOnTop: true, showCompletedTodos: true,
	notebooksField: 'title', notebooksReverse: false, tagsField: 'title', tagsReverse: false,
};

let intlCollator: Intl.Collator | undefined; // (made when first needed: creating one loads the language data, ~20 ms)
const collator = { compare: (a: string, b: string) => (intlCollator ??= new Intl.Collator(undefined, { numeric: true, sensitivity: 'base' })).compare(a, b) };
// The Explorer sorts only by name or date: each entry gets a date that encodes its place in Joplin's order (plus a
// small part that changes with the note, so VS Code notices edits).
const MTIME_BASE = 3_000_000_000_000, MTIME_STEP = 1_000_000;
const CACHE_MAGIC = 'JVC5'; // (5: tag links' times (pins' order); 4: notebooks' times, notes' URL and location; an older cache is read again from the sync folder once)

function safeName(title: string, fallback: string) {
	if (title && title.length <= 150 && !/[\r\n\t/\\]|^\s|\s$|^\.\.?$/.test(title)) return title; // (most: nothing to change)
	const t = (title || '').replace(/[\r\n\t]+/g, ' ').replace(/\//g, '∕').replace(/\\/g, '⧵').trim();
	return !t || t === '.' || t === '..' ? fallback : t.substring(0, 150);
}

export class Vault {
	public folders = new Map<string, Folder>();
	public notes = new Map<string, Note>();
	public tags = new Map<string, Tag>();
	public resources = new Map<string, Resource>();
	public noteTags = new Map<string, Set<string>>(); // tag id -> note ids
	public noteTagIds = new Map<string, string>(); // "noteId tagId" -> note-tag item id
	/** When a note was given a tag (its note-tag item's time): the order of pins. */
	public linkTime(noteId: string, tagId: string) { const e = this.itemCache.get(fileOf(this.noteTagIds.get(`${noteId} ${tagId}`) ?? ''))?.e; return e?.t === 6 ? e.v.time ?? 0 : 0; }
	public errors: string[] = [];
	public root: DirEntry = { kind: 'dir', name: '', children: new Map() };
	public notePaths = new Map<string, string>();
	public folderPaths = new Map<string, string>();
	public sort: SortOptions = { ...DEFAULT_SORT };
	/** Notes pinned to the top of their notebooks: those with Joplin's tag "pinned" (so on every device), with when (their order). */
	public pinned = new Map<string, number>();
	/** How many files the last load() had to read and decrypt. */
	public lastReadCount = 0;
	/** Note texts saved in the editor but not yet written to the sync folder, shown instead of the written ones. */
	public drafts = new Map<string, { body: string }>();
	/** Drafts whose note was deleted elsewhere before they could be written: saved as conflict copies (see refresh). */
	public orphans: { note: Note; body: string }[] = [];
	public get unsaved() { return this.drafts.size + this.orphans.length; }
	/** Changes whenever notes do (a rebuild, or an unsaved edit): for caches of what's derived from them. */
	public version = 0;
	/** Unsaved edits found in the encrypted cache (VS Code closed before they could be written): see restoreUnsaved. */
	private restored: { note: Note; body: string }[] = [];

	private keys = new Map<string, string>(); // master key id -> decrypted key text
	private activeKeyId = '';
	private itemCache = new Map<string, { mtimeMs: number; size: number; e: Entity }>(); // file name -> decrypted item
	public written = new Map<string, Note>(); // the notes as in the sync folder (without drafts)
	private tagsByNote = new Map<string, string[]>();
	private lastNoteUpdated = new Map<string, number>();
	/** Changes on every lock: work started before it (a read, an image) must not put decrypted data back. */
	private generation = 0;
	private loading: Promise<unknown> = Promise.resolve();

	public constructor(public readonly folder: string) {}

	/** Whether new and changed items are written encrypted (as Joplin does while its encryption is on). */
	public encrypting = true;
	public get unlocked() { return this.keys.size > 0; }
	/** A sync folder without encryption keys: nothing to unlock with a password or passkey. */
	public get plain() { return this.unlocked && !this.activeKeyId; }
	public get keyMap() { return this.keys; }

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
		if (!this.unlocked) throw new Error('Vault is locked');
		return { keyId: this.activeKeyId, keyText: this.keys.get(this.activeKeyId)! };
	}

	public lock() {
		this.generation++;
		this.quick = null;
		for (const m of [this.keys, this.itemCache, this.folders, this.notes, this.tags, this.resources, this.noteTags, this.noteTagIds,
			this.notePaths, this.folderPaths, this.drafts, this.tagsByNote, this.written, this.revisionIndex]) m.clear();
		this.orphans = []; this.restored = []; this.lastWrites.clear();
		this.sigs = { key: '', map: new Map() }; // (paths: note titles)
		this.root = { kind: 'dir', name: '', children: new Map() };
		this.errors = [];
	}

	// ---- Encrypted cache: the decrypted items, so that the next unlock reads only notes changed since.

	private cacheHeader = () => CACHE_MAGIC + this.activeKeyId.padEnd(32, '0').substring(0, 32);
	private cacheKey(salt: Buffer): Buffer {
		return Buffer.from(crypto.hkdfSync('sha256', Buffer.from(this.keys.get(this.activeKeyId)!, 'utf8'), salt, 'elite-syncopations cache v1', 32));
	}

	/** Fills the item cache from a file written by saveCache(); ignores a missing or invalid file. */
	public async loadCache(cacheFile: string): Promise<boolean> {
		this.quick = null;
		try {
			const data = await fsp.readFile(cacheFile);
			// A header line, then one line per item, decompressed and parsed piece by piece (never all of it at once).
			const z = zlib.createInflateRaw({ chunkSize: 1 << 16 }).setEncoding('utf8'), apart: [string, Entity, CacheExtra][] = [];
			z.end(this.unseal(data));
			let head: { folder?: string; unsaved?: { note: Note; body: string }[] } | undefined, pieces: string[] = [];
			const take = (line: string) => {
				if (!head) { head = JSON.parse(line); return head!.folder === path.resolve(this.folder); }
				const [file, mtimeMs, size, e, x, own] = JSON.parse(line) as [string, number, number, Entity, CacheExtra, 1?];
				if (own) apart.push([file, e, x]); // (a long note: its text in a file of its own, read below)
				this.itemCache.set(file, { mtimeMs, size, e });
				if (x && e.t === 1 && !own) this.lastWrites.set(file, { mtimeMs, size, item: { title: x[0], body: e.v.body, props: x[1] } });
				return true;
			};
			for await (const chunk of z as AsyncIterable<string>) { // (only the new piece is searched for the line's end: a long note's line is joined once)
				let from = 0;
				for (let at = chunk.indexOf('\n'); at >= 0; from = at + 1, at = chunk.indexOf('\n', from)) {
					pieces.push(chunk.substring(from, at));
					if (!take(pieces.join(''))) return false;
					pieces = [];
				}
				pieces.push(chunk.substring(from));
			}
			if (!take(pieces.join(''))) return false;
			for (const [file, e, x] of apart) {
				const c = this.itemCache.get(file)!, body = await fsp.readFile(this.apartFile(cacheFile, file, c)).then(d => inflate(this.unseal(d))).catch(() => undefined);
				if (body === undefined || e.t !== 1) { this.itemCache.delete(file); continue; } // (gone or damaged: read again from the sync folder)
				e.v.body = body.toString('utf8');
				if (x) this.lastWrites.set(file, { mtimeMs: c.mtimeMs, size: c.size, item: { title: x[0], body: e.v.body, props: x[1] } });
			}
			this.restored = head!.unsaved ?? [];
			return true;
		} catch { return false; }
	}

	/** Writes the decrypted items to an encrypted (AES-256-GCM) cache file, with a key derived from the master key. */
	public async saveCache(cacheFile: string) {
		if (!this.unlocked) return; // (a plain folder's cache is encrypted too, with a key from nothing secret: its notes are unencrypted anyway)
		// Compressed item by item as it is written (never all the text as one string), pausing now and then for VS Code.
		const generation = this.generation, z = zlib.createDeflateRaw({ level: 6 }), parts: Buffer[] = [];
		z.on('data', (b: Buffer) => parts.push(b));
		const ended = once(z, 'end');
		const unsaved = [...[...this.drafts].map(([id, d]) => ({ note: this.written.get(id), body: d.body })).filter(u => u.note), ...this.orphans];
		z.write(JSON.stringify({ folder: path.resolve(this.folder), unsaved }));
		let batch = '';
		const kept = new Set<string>(); // (long notes' files still used)
		await fsp.mkdir(path.dirname(cacheFile), { recursive: true });
		const put = async (text: string) => { // (then a pause; false: locked meanwhile, so stopped, nothing more of the notes handled)
			if (!z.write(text)) await once(z, 'drain'); else await pause();
			return generation === this.generation || (z.destroy(), false);
		};
		for (const [file, c] of [...this.itemCache, ['', undefined] as const]) { // (the last one: write what's left)
			const e = c?.e, body = e?.t === 1 ? e.v.body : '', w = this.lastWrites.get(file); // (and what saving needs of it, kept with it, see lastWrite)
			const x = w && c && w.mtimeMs === c.mtimeMs && w.size === c.size && w.item.body === body ? [[w.item.title, w.item.props]] : [];
			if (e?.t === 1 && body.length > 1 << 20) { // a long note: its text in a file of its own, written only when the note changed (not again at each save: 100 MB took 6.6 s)
				const own = this.apartFile(cacheFile, file, c!);
				kept.add(path.basename(own));
				if (!await statOf(own)) await writeAtomic(`${own}.${process.pid}.${crypto.randomBytes(4).toString('hex')}.tmp`, own, async fh => fh.writeFile(this.seal(await deflate(Buffer.from(body, 'utf8'), { level: 3 }))) /* (2.5 times faster than the default for 100 MB, 4% larger) */, { mode: 0o600 });
				if (generation !== this.generation) return z.destroy(); // locked meanwhile
				batch += `\n${JSON.stringify([file, c!.mtimeMs, c!.size, { ...e, v: { ...e.v, body: '' } }, x[0] ?? null, 1])}`;
			} else if (c) batch += `\n${JSON.stringify([file, c.mtimeMs, c.size, c.e, ...x])}`;
			if (batch.length < 65536 && c) continue;
			if (!await put(batch)) return;
			batch = '';
		}
		z.end();
		await ended;
		if (generation !== this.generation) return; // locked meanwhile
		const out = this.seal(Buffer.concat(parts));
		// (two saves at once: each its own temporary file; on disk before it replaces the old one, since it can hold unsaved edits)
		await writeAtomic(`${cacheFile}.${process.pid}.${crypto.randomBytes(4).toString('hex')}.tmp`, cacheFile, fh => fh.writeFile(out), { mode: 0o600 });
		for (const f of await fsp.readdir(path.dirname(cacheFile))) { // long notes' files no longer used (changed or gone)
			if (f.startsWith(`${path.basename(cacheFile)}.`) && /\.\d+\.\d+$/.test(f) && !kept.has(f)) await fsp.rm(path.join(path.dirname(cacheFile), f), { force: true });
		}
	}

	/** A long note's file beside the cache: named by its item file and that file's date and size, so kept while the note is unchanged. */
	private apartFile = (cacheFile: string, file: string, c: { mtimeMs: number; size: number }) => `${cacheFile}.${file.substring(0, 32)}.${Math.round(c.mtimeMs)}.${c.size}`;
	/** Cache data encrypted (AES-256-GCM, a key from the master key), with the header naming that key; and back (throws if not the same key or damaged). */
	private seal(data: Buffer) { const salt = crypto.randomBytes(16), iv = crypto.randomBytes(12); return Buffer.concat([Buffer.from(this.cacheHeader(), 'latin1'), salt, iv, gcmSeal(this.cacheKey(salt), iv, data)]); }
	private unseal(data: Buffer) {
		if (data.subarray(0, 36).toString('latin1') !== this.cacheHeader()) throw new Error('another key');
		return gcmOpen(this.cacheKey(data.subarray(36, 52)), data.subarray(52, 64), data.subarray(64));
	}

	// ---- Reading

	/** An item file (any kind): its outer properties, and its full text as Joplin wrote it, decrypted, unless `want` refuses them. */
	public async itemFile(file: string, want = (_outer: Item) => true): Promise<{ outer: Item; text?: string }> {
		const h = await fd.open(path.join(this.folder, file), 'r');
		try { const r = await openItem(h, (await fd.stat(h)).size, this.keys); return { outer: r.outer, text: want(r.outer) ? await r.text() : undefined }; } finally { await fd.close(h); }
	}

	/** Reads an item through one open file: its date and size are those of the text read (and it costs no separate stat). */
	private async loadItem(file: string, pool?: DecryptPool) {
		this.lastWrites.delete(file); // (changed elsewhere: what was written here last is no longer what's there)
		const generation = this.generation, h = await fd.open(path.join(this.folder, file), 'r');
		let st: fs.Stats, item: Item;
		try {
			st = await fd.stat(h);
			if (st.size > MAX_ITEM) throw new Error(`${Math.round(st.size / 1048576)} MB: too large for an item (not read)`);
			if (st.size > 1 << 20) { // a large item of a kind not shown (e.g. a long note's revision: its whole text): known by its last line, Joplin's type, without reading the rest
				const tail = Buffer.alloc(256), got = (await fd.read(h, tail, 0, 256, st.size - 256)).bytesRead, k = Number(/\ntype_: (\d+)\s*$/.exec(tail.toString('latin1', 0, got))?.[1]);
				if (k && !SHOWN.includes(k)) { this.itemCache.set(file, { mtimeMs: st.mtimeMs, size: st.size, e: { t: 0, k } }); return; }
			}
			const r = await openItem(h, st.size, this.keys), outer = Object.fromEntries(wholeItem(r.outer, file.substring(0, 32)).props);
			item = r.outer;
			if (outer.encryption_applied === '1') {
				// Only the kinds of item shown here are decrypted; revisions, settings and the like aren't.
				if (!SHOWN.includes(Number(outer.type_))) { this.itemCache.set(file, { mtimeMs: st.mtimeMs, size: st.size, e: { t: 0, k: Number(outer.type_) } }); return; } // (not the whole fs.Stats)
				item = parseItem(await r.text(st.size > 8 << 20 ? undefined : pool)); // (a large one here, a block at a time: not copied to a worker)
				setProp(item, 'updated_time', outer.updated_time); // as Joplin does: the unencrypted time counts
			}
		} finally { await fd.close(h); }
		const e = toEntity(item, file.substring(0, 32));
		if (generation !== this.generation) return; // locked meanwhile: kept nowhere
		this.itemCache.set(file, { mtimeMs: st.mtimeMs, size: st.size, e });
		if (e.t === 1 && !e.v.locked && e.v.body.length > 1 << 20) this.lastWrites.set(file, { mtimeMs: st.mtimeMs, size: st.size, item }); // (a long note: saved without decrypting it again, see lastWrite)
	}

	/** Reads the sync folder (only files changed since last read; with `only`, just those and new ones) and rebuilds; one read at a time. Returns changed notes. */
	public load(onProgress?: (done: number, total: number)=> void, only?: Set<string>): Promise<Set<string>> {
		const run = this.loading.catch(() => undefined).then(() => this.loadNow(onProgress, only));
		this.loading = run;
		return run;
	}

	private async loadNow(onProgress?: (done: number, total: number)=> void, only?: Set<string>): Promise<Set<string>> {
		if (!this.unlocked) throw new Error('Vault is locked');
		const generation = this.generation, settled = this.quick?.length === 0; // (the tree as the items are: nothing waiting)
		this.quick = null; // (items read from the sync folder: everything is rebuilt)
		await this.readInfo();
		const files = (await fsp.readdir(this.folder)).filter(f => /^[0-9a-f]{32}\.md$/.test(f));
		const present = new Set(files), had = this.itemCache.size;
		for (const f of [...this.itemCache.keys()]) if (!present.has(f)) this.itemCache.delete(f);
		const errors: string[] = [];
		let done = 0, read = 0;
		const check = only ? files.filter(f => only.has(f) || !this.itemCache.has(f)) : files;
		const pool = !this.plain && check.filter(f => !this.itemCache.has(f)).length > 300 ? new DecryptPool(this.keys) : undefined; // (many new items: worth the workers' start)
		try {
			await mapLimit(check, 32, async file => {
				if (generation !== this.generation) return; // locked meanwhile: the rest isn't read
				try {
					const c = this.itemCache.get(file), st = c && await fd.statPath(path.join(this.folder, file)); // (an item not seen before: just read)
					if (!c || c.mtimeMs !== st!.mtimeMs || c.size !== st!.size) { read++; await this.loadItem(file, pool); }
				} catch (e) { if ((e as NodeJS.ErrnoException).code !== 'ENOENT') errors.push(`${file}: ${(e as Error).message}`); } // (deleted meanwhile: gone)
				if (onProgress && (++done % 100 === 0 || done === check.length)) onProgress(done, check.length);
			});
		} finally { pool?.close(); } // (the workers, and their copies of the keys, end with the reading)
		if (generation !== this.generation) throw new Error('Vault is locked'); // locked while reading: keep nothing
		this.lastReadCount = read;
		this.errors = only ? [...this.errors.filter(x => !only.has(x.substring(0, 35)) && present.has(x.substring(0, 35))), ...errors] : errors;
		if (settled && !read && had === this.itemCache.size) { this.quick = []; return new Set(); } // nothing new, nothing gone: the same tree
		return this.rebuild();
	}

	/** Rebuilds notes, notebooks, tags and the tree from the decrypted items. Returns the notes changed in the sync folder. */
	public rebuild(): Set<string> {
		const quick = this.quickRebuild();
		if (quick) return quick;
		const folders = new Map<string, Folder>(), notes = new Map<string, Note>(), tags = new Map<string, Tag>(), resources = new Map<string, Resource>();
		const noteTags = new Map<string, Set<string>>(), noteTagIds = new Map<string, string>(), tagsByNote = new Map<string, string[]>();
		for (const [file, { e }] of this.itemCache) {
			if (e.t === 1) notes.set(e.v.id, e.v);
			else if (e.t === 2) folders.set(e.v.id, e.v);
			else if (e.t === 4) resources.set(e.v.id, e.v);
			else if (e.t === 5) tags.set(e.v.id, e.v);
			else if (e.t === 6) {
				if (!noteTags.has(e.v.tagId)) noteTags.set(e.v.tagId, new Set());
				noteTags.get(e.v.tagId)!.add(e.v.noteId);
				if (!tagsByNote.has(e.v.noteId)) tagsByNote.set(e.v.noteId, []);
				tagsByNote.get(e.v.noteId)!.push(e.v.tagId);
				noteTagIds.set(`${e.v.noteId} ${e.v.tagId}`, file.substring(0, 32));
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
		this.quick = [];
		return changed;
	}

	/**
	 * After loading: unsaved edits from the cache become drafts again (returned, to be written) if their note is unchanged
	 * since; if it changed or was deleted elsewhere, they're kept as conflict copies (orphans). Already written ones are dropped.
	 */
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

	public knownStat(file: string): { mtimeMs: number; size: number; e: Entity } | undefined { return this.itemCache.get(file); } // (and what it holds, as read)

	/** Records an item just written (so it isn't read again), or removed. */
	public recordWrite(file: string, st: { mtimeMs: number; size: number } | null, e?: Entity, item?: Item) {
		if (st && e) this.itemCache.set(file, { mtimeMs: st.mtimeMs, size: st.size, e }); else this.itemCache.delete(file);
		this.lastWrites.delete(file);
		if (st && item) this.lastWrites.set(file, { mtimeMs: st.mtimeMs, size: st.size, item });
		if (this.lastWrites.size > 20) this.lastWrites.delete(this.lastWrites.keys().next().value!);
		if (this.quick && e?.t === 1) this.quick.push(e.v); else this.quick = null;
	}
	/** The items this window wrote last (a few), and long notes as read, with their file's date and size: saving one again needn't decrypt it (see readCurrent). */
	private lastWrites = new Map<string, { mtimeMs: number; size: number; item: Item }>();
	public lastWrite(id: string, st: { mtimeMs: number; size: number }): Item | undefined {
		const w = this.lastWrites.get(fileOf(id));
		return w && w.mtimeMs === st.mtimeMs && w.size === st.size ? { title: w.item.title, body: w.item.body, props: w.item.props.map(([k, x]) => [k, x]) } : undefined;
	}
	/** Notes written here since the last rebuild, if nothing else changed (see quickRebuild); null: rebuild everything. */
	private quick: Note[] | null = null;

	/**
	 * After writes that changed only notes' text, dates or custom order (each still listed where and as it was): the
	 * notes replaced in place, and only the folders showing them sorted again. undefined if a full rebuild is needed.
	 */
	private quickRebuild(): Set<string> | undefined {
		const q = this.quick, k = (n: Note) => [n.title, n.parentId, n.isTodo, n.todoCompleted, n.isConflict, n.deletedTime, n.isHtml, n.locked, n.conflictOriginalId].join('\0');
		if (!q?.length || this.sort.notebooksField === 'lastNoteUpdated' || !q.every(n => { const old = this.written.get(n.id); return old && k(old) === k(n); })) return undefined;
		const dirs = new Set<DirEntry>(), tagsDir = this.root.children.get(TAGS_DIR) as DirEntry | undefined;
		for (const n of q) {
			const draft = this.drafts.get(n.id), p = this.notePaths.get(n.id) ?? '';
			this.written.set(n.id, n);
			this.notes.set(n.id, draft ? { ...n, body: draft.body } : n);
			dirs.add(this.lookup(p.substring(0, p.lastIndexOf('/'))) as DirEntry);
			for (const t of tagsDir?.children.values() ?? []) if (t.kind === 'dir' && this.noteTags.get(t.tagId!)?.has(n.id)) dirs.add(t);
		}
		for (const d of dirs) this.sortDir(d);
		this.quick = [];
		this.version++;
		return new Set(q.map(n => n.id));
	}

	public setSort(sort: SortOptions) {
		this.sort = { ...sort };
		if (this.unlocked) this.buildTree();
	}

	// ---- The tree: notebooks as folders, notes as files, then Conflicts, Tags (a folder per tag) and the Trash.

	private buildTree() {
		const notePaths = new Map<string, string>(), folderPaths = new Map<string, string>(), dirFor = new Map<string, DirEntry>();
		const add = (dir: DirEntry, base: string, id: string, ext: string, make: (name: string)=> DirEntry | NoteEntry) => {
			let name = base + ext;
			for (const suffix of [id.substring(0, 6), id]) if (dir.children.has(name)) name = `${base} (${suffix})${ext}`; // (the whole ID if its start is taken too: never two notes in one place)
			const entry = make(name);
			dir.children.set(name, entry);
			return entry;
		};
		const dir = (name: string): DirEntry => ({ kind: 'dir', name, children: new Map() });
		const noteIn = (d: DirEntry, n: Note) => add(d, safeName(n.title, 'Untitled'), n.id, n.isHtml ? '.html' : '.md', name => ({ kind: 'note', name, noteId: n.id }));
		const trash = dir(TRASH_DIR), conflicts = dir(CONFLICTS_DIR), tags = dir(TAGS_DIR);
		this.pinned = new Map(); // (every tag of that name: two devices may each make one; the earliest counts)
		for (const t of this.pinTags()) for (const id of this.noteTags.get(t.id) ?? []) { const at = this.linkTime(id, t.id); if (!(this.pinned.get(id)! <= at)) this.pinned.set(id, at); }
		// (their names taken first: a notebook called "# Tags" at the top is shown as "# Tags (id)", never hidden by them)
		const root: DirEntry = { kind: 'dir', name: '', children: new Map([[CONFLICTS_DIR, conflicts], [TAGS_DIR, tags], [TRASH_DIR, trash]]) };
		const byTitle = <T extends { title: string; id: string }>(a: T, b: T) => collator.compare(a.title, b.title) || (a.id < b.id ? -1 : 1);

		// A deleted notebook is in the Trash; one whose parent is also deleted stays inside it, as Joplin shows it.
		const childrenOf = new Map<string, Folder[]>();
		for (const f of this.folders.values()) {
			const parent = this.folders.get(f.parentId);
			const k = `${f.deletedTime ? 'T' : 'L'}:${parent && !!parent.deletedTime === !!f.deletedTime ? f.parentId : ''}`;
			if (!childrenOf.has(k)) childrenOf.set(k, []);
			childrenOf.get(k)!.push(f);
		}
		const walk = (parentId: string, inTrash: boolean, d: DirEntry, dirPath: string, depth: number) => {
			if (depth <= 50) for (const f of (childrenOf.get(`${inTrash ? 'T' : 'L'}:${parentId}`) || []).sort(byTitle)) if (!dirFor.has(f.id)) addFolder(d, dirPath, f, depth); // (50: against cycles)
		};
		const addFolder = (d: DirEntry, dirPath: string, f: Folder, depth: number) => {
			const entry = add(d, safeName(f.title, 'Untitled notebook'), f.id, '', name => ({ ...dir(name), folderId: f.id })) as DirEntry, p = `${dirPath}/${entry.name}`;
			folderPaths.set(f.id, p); dirFor.set(f.id, entry);
			walk(f.id, !!f.deletedTime, entry, p, depth + 1);
		};
		walk('', false, root, '', 0);
		walk('', true, trash, `/${TRASH_DIR}`, 0);
		// In a loop of parents (or its own parent): shown at the top, which breaks the loop.
		for (const f of [...this.folders.values()].sort(byTitle)) if (!dirFor.has(f.id)) addFolder(f.deletedTime ? trash : root, f.deletedTime ? `/${TRASH_DIR}` : '', f, 0);

		for (const n of [...this.notes.values()].sort((a, b) => (a.id < b.id ? -1 : 1))) { // (same-named notes: same suffix each time; applySort orders)
			const parent = dirFor.get(n.parentId), parentDeleted = !!this.folders.get(n.parentId)?.deletedTime;
			const [d, p] = n.isConflict && !n.deletedTime ? [conflicts, `/${CONFLICTS_DIR}`]
				: n.deletedTime ? (parent && parentDeleted ? [parent, folderPaths.get(n.parentId)!] : [trash, `/${TRASH_DIR}`])
					: parent && !parentDeleted ? [parent, folderPaths.get(n.parentId)!] : [root, ''];
			notePaths.set(n.id, `${p}/${noteIn(d, n).name}`);
		}
		if (!conflicts.children.size) root.children.delete(CONFLICTS_DIR);
		// Tags: the same notes again (their own path stays in notePaths), also tags without notes, so one can be dropped on.
		const withNotes = this.sortedTags(), listed = new Set(withNotes);
		for (const t of [...withNotes, ...[...this.tags.values()].filter(t => !listed.has(t)).sort(byTitle)]) {
			const d = add(tags, safeName(t.title, 'Untitled tag'), t.id, '', name => ({ ...dir(name), tagId: t.id })) as DirEntry;
			for (const n of this.notesOfTag(t.id)) noteIn(d, n);
		}
		this.applySort(root);
		Object.assign(this, { root, notePaths, folderPaths });
		this.version++;
	}

	public pinTags = () => [...this.tags.values()].filter(t => t.title.toLowerCase() === PIN_TAG);
	/** The pinned notes of a notebook, in their order. */
	public pinsIn = (folderId: string) => [...this.pinned.keys()].map(id => this.notes.get(id)!).filter(n => n?.parentId === folderId && !n.deletedTime && !n.isConflict).sort(this.compareNotes).map(n => n.id);

	public compareNotes = (a: Note, b: Note): number => {
		const o = this.sort, pa = this.pinned.get(a.id) ?? Infinity, pb = this.pinned.get(b.id) ?? Infinity; // pinned first, whatever the order, in the order pinned
		if (pa !== pb) return pa < pb ? -1 : 1;
		if (pa !== Infinity) return a.id < b.id ? -1 : 1;
		if (o.uncompletedTodosOnTop) { const d = (a.isTodo && !a.todoCompleted ? 0 : 1) - (b.isTodo && !b.todoCompleted ? 0 : 1); if (d) return d; }
		let c = o.notesField === 'title' ? collator.compare(a.title, b.title) : o.notesField === 'created' ? a.createdTime - b.createdTime
			: o.notesField === 'custom' ? (b.order - a.order) || (b.createdTime - a.createdTime) : a.updatedTime - b.updatedTime; // custom: highest first, as Joplin
		if (o.notesReverse && o.notesField !== 'custom') c = -c; // (custom order has no reverse in Joplin)
		return c || collator.compare(a.title, b.title) || a.id.localeCompare(b.id);
	};

	public compareFolders = (a: Folder, b: Folder): number => {
		let c = this.sort.notebooksField === 'lastNoteUpdated' ? (this.lastNoteUpdated.get(b.id) || 0) - (this.lastNoteUpdated.get(a.id) || 0) : collator.compare(a.title, b.title);
		if (this.sort.notebooksReverse) c = -c;
		return c || a.id.localeCompare(b.id);
	};

	public sortedTags(): Tag[] {
		const counts = new Map<string, number>();
		for (const t of this.tags.values()) {
			const c = [...this.noteTags.get(t.id) || []].filter(id => this.notes.get(id) && !this.notes.get(id)!.deletedTime).length;
			if (c) counts.set(t.id, c);
		}
		return [...this.tags.values()].filter(t => counts.has(t.id)).sort((a, b) => {
			let c = this.sort.tagsField === 'noteCount' ? counts.get(b.id)! - counts.get(a.id)! : collator.compare(a.title, b.title);
			if (this.sort.tagsReverse) c = -c;
			return c || collator.compare(a.title, b.title);
		});
	}

	public notesOfTag(tagId: string): Note[] {
		return [...this.noteTags.get(tagId) || []].map(id => this.notes.get(id))
			.filter((n): n is Note => !!n && !n.deletedTime && (this.sort.showCompletedTodos || !(n.isTodo && n.todoCompleted))).sort(this.compareNotes);
	}

	public tagsOfNote(noteId: string): Tag[] {
		return [...new Set(this.tagsByNote.get(noteId) ?? [])].map(id => this.tags.get(id)).filter((t): t is Tag => !!t);
	}

	/** Puts every folder's entries in Joplin's order (notebooks, notes, then Conflicts, Tags, Trash), and hides completed to-dos if so set. */
	private applySort(top: DirEntry) {
		if (this.sort.notebooksField === 'lastNoteUpdated') {
			// Per notebook: the update time of its most recent note, its sub-notebooks' included (at most 50 levels up).
			const m = new Map<string, number>();
			for (const n of this.notes.values()) for (let f = this.folders.get(n.parentId), i = 0; f && i < 50 && (m.get(f.id) || 0) < n.updatedTime; f = this.folders.get(f.parentId), i++) m.set(f.id, n.updatedTime);
			this.lastNoteUpdated = m;
		}
		const walk = (d: DirEntry, depth: number) => { for (const e of this.sortDir(d)) if (e.kind === 'dir' && depth < 60) walk(e, depth + 1); };
		walk(top, 0);
	}

	/** One folder's entries in Joplin's order, ranked; completed to-dos hidden if so set. */
	private sortDir(d: DirEntry) {
		const entries = [...d.children.values()].sort((a, b) => {
			if (a.kind !== b.kind) return a.kind === 'dir' ? -1 : 1;
			if (a.kind === 'note') return this.compareNotes(this.notes.get(a.noteId)!, this.notes.get((b as NoteEntry).noteId)!);
			const bd = b as DirEntry, sa = a.folderId ? 0 : 1, sb = bd.folderId ? 0 : 1;
			if (sa !== sb) return sa - sb;
			return sa ? VIRTUAL_ORDER.indexOf(a.name) - VIRTUAL_ORDER.indexOf(bd.name) : this.compareFolders(this.folders.get(a.folderId!)!, this.folders.get(bd.folderId!)!);
		});
		d.children = new Map(entries.map(e => [e.name, e]));
		entries.forEach((e, i) => {
			e.rank = i;
			if (e.kind === 'note') { const n = this.notes.get(e.noteId)!; e.hidden = !this.sort.showCompletedTodos && n.isTodo && n.todoCompleted; }
		});
		return entries;
	}

	/** The date reported to VS Code; see MTIME_BASE. */
	public mtimeOf(e: DirEntry | NoteEntry): number {
		const base = MTIME_BASE - (e.rank ?? 0) * MTIME_STEP;
		const n = e.kind === 'note' ? this.notes.get(e.noteId) : undefined;
		return base + (n ? (n.updatedTime % 99991) * 10 + (n.body.length % 10) : 0);
	}

	/** Every visible path with a signature that changes when the entry changes (for VS Code's file events); kept until notes change. */
	private sigs = { key: '', map: new Map<string, number>() };
	public signatures(): Map<string, number> {
		const key = `${this.generation}:${this.version}`;
		if (this.sigs.key === key) return this.sigs.map;
		const out = new Map<string, number>();
		const walk = (d: DirEntry, p: string, depth: number) => {
			for (const e of d.children.values()) {
				if (e.hidden) continue;
				out.set(`${p}/${e.name}`, e.kind === 'dir' ? -this.mtimeOf(e) : this.mtimeOf(e) * 1024 + (this.notes.get(e.noteId)?.body.length ?? 0) % 1024); // (a number, not text: exact, since dates stay below 2^42)
				if (e.kind === 'dir' && depth < 60) walk(e, `${p}/${e.name}`, depth + 1);
			}
		};
		if (this.unlocked) walk(this.root, '', 0);
		this.sigs = { key, map: out };
		return out;
	}

	public lookup(p: string): DirEntry | NoteEntry | undefined {
		let cur: DirEntry | NoteEntry | undefined = this.root;
		for (const part of p.split('/').filter(Boolean)) cur = cur?.kind === 'dir' ? cur.children.get(part) : undefined;
		return cur;
	}

	public noteText(note: Note): string {
		return note.locked ? `<!-- "${note.title}" is locked with its own password in Joplin. Unlock it in Joplin to read it. -->\n` : note.body;
	}

	// ---- Attachments

	/** Decrypts an attachment (not kept in memory). */
	public async resourceData(id: string): Promise<Buffer> {
		const res = this.resources.get(id);
		if (!res || !isId(id)) throw new Error(`Unknown attachment ${id}`);
		const blob = path.join(this.folder, '.resource', id);
		return res.blobEncrypted ? decryptBinaryFile(blob, this.keys, res.size) : fsp.readFile(blob);
	}

	/** Removes this extension's own temporary files left in the sync folder's temp folder by a crash (over an hour old). */
	public async cleanTemp() {
		const dir = path.join(this.folder, 'temp');
		for (const f of (await fsp.readdir(dir).catch(() => [] as string[])).filter(x => /^([0-9a-f]{32}\.\d+\.(tmp|blob)|info\.\d+\.json)$/.test(x))) {
			const st = await statOf(path.join(dir, f));
			if (st && Date.now() - st.mtimeMs > 3600000) await fsp.rm(path.join(dir, f), { force: true }).catch(() => undefined);
		}
	}

	/** Which note each revision file is about (so a note's history decrypts only its own revisions the next time). */
	private revisionIndex = new Map<string, { mtimeMs: number; size: number; noteId: string }>();

	/**
	 * A note's earlier versions, as Joplin's desktop and mobile apps keep them in the sync folder (each a patch from the
	 * one before), oldest first. Revisions are read only here, when asked: unlocking doesn't decrypt them.
	 */
	public async revisionsOf(noteId: string): Promise<Revision[]> {
		const generation = this.generation, out: Revision[] = [];
		const files = [...this.itemCache].filter(([file, c]) => {
			const known = this.revisionIndex.get(file); // (known to be another note's, unchanged: skipped)
			return c.e.t === 0 && (c.e.k ?? TYPE_REVISION) === TYPE_REVISION && !(known && known.mtimeMs === c.mtimeMs && known.size === c.size && known.noteId !== noteId);
		});
		const read = async ([file, c]: (typeof files)[0]) => {
			try {
				const { text } = await this.itemFile(file, o => Number(getProp(o, 'type_')) === TYPE_REVISION);
				if (text === undefined) return;
				const p = Object.fromEntries(parseItem(text).props);
				if (generation !== this.generation) return;
				this.revisionIndex.set(file, { mtimeMs: c.mtimeMs, size: c.size, noteId: p.item_id });
				if (p.item_id === noteId && p.item_type === String(TYPE_NOTE)) out.push({ id: p.id, parentId: p.parent_id || '', time: parseTime(p.item_updated_time), titleDiff: await diffProp(p.title_diff), bodyDiff: await diffProp(p.body_diff), size: c.size });
			} catch { /* unreadable: left out */ }
		};
		await mapLimit(files.filter(([, c]) => c.size <= 8 << 20), 16, read);
		for (const f of files.filter(([, c]) => c.size > 8 << 20)) await read(f); // (large ones, e.g. a long note's whole text, one at a time)
		if (generation !== this.generation) throw new Error('Vault is locked');
		return out.sort((a, b) => a.time - b.time);
	}
}

// ================================================================ Writing
// As Joplin's apps do: each item serialised, encrypted with the active master key, written as <id>.md with the item's
// update time as the file's date, while holding a Joplin sync lock (nothing is written while another app holds an
// exclusive one, used while upgrading the folder).

export class ConflictError extends Error { public constructor(public itemId: string) { super('Changed on another device since it was read.'); } }
export class LockedVaultError extends Error {}

const queues = new Map<string, Promise<unknown>>(); // per sync folder: writes run one at a time

/** Runs `fn` with our lock file in place (type 1: sync, 2: exclusive; client type 1: desktop app), kept fresh as Joplin does, then removed. */
async function holdLock<T>(folder: string, type: 1 | 2, clientId: string, fn: ()=> Promise<T>): Promise<T> {
	const lockFile = path.join(folder, 'locks', `${type}_1_${clientId}.json`), touch = () => fsp.writeFile(lockFile, JSON.stringify({ type, clientType: 1, clientId, updatedTime: Date.now() }));
	await mkdirIn(path.dirname(lockFile));
	let touching: Promise<unknown> = Promise.resolve(), keep: NodeJS.Timeout | undefined;
	try {
		await (touching = touch()); // (inside: a lock half-written, on a full disk say, is removed too: Joplin reads every lock)
		keep = setInterval(() => { touching = touch().catch(() => undefined); }, LOCK_TTL / 3); // (a long job)
		return await fn();
	} finally { clearInterval(keep); await touching.catch(() => undefined); await fsp.rm(lockFile, { force: true }).catch(() => undefined); }
}

/**
 * Runs `fn` holding a Joplin sync lock, after any write already under way here. Our lock is written before looking
 * for exclusive locks: an app that wants one waits for sync locks to end, so none can start unseen in between.
 */
export function withSyncLock<T>(v: Vault, clientId: string, fn: ()=> Promise<T>): Promise<T> {
	const run = () => holdLock(v.folder, 1, clientId, async () => {
		for (const name of await fsp.readdir(path.join(v.folder, 'locks'))) {
			const st = /^2_\d+_.+\.json$/.test(name) ? await statOf(path.join(v.folder, 'locks', name)) : undefined; // 2: exclusive
			if (st && Date.now() - st.mtimeMs < LOCK_TTL) throw new LockedVaultError('Joplin is upgrading this sync folder. Try again in a few minutes.');
		}
		await v.followInfo();
		return fn();
	});
	const result = (queues.get(v.folder) ?? Promise.resolve()).catch(() => undefined).then(run);
	queues.set(v.folder, result.then(() => undefined, () => undefined)); // (the next write waits for it; its result, often a note, isn't kept)
	return result;
}

/** Other Joplin apps syncing with this folder right now, from their lock files ("Joplin (phone) syncing", …). */
export async function otherClients(v: Vault, ownClientId: string): Promise<string[]> {
	const out: string[] = [];
	for (const name of await fsp.readdir(path.join(v.folder, 'locks')).catch(() => [] as string[])) {
		const m = /^([12])_(\d+)_(.+)\.json$/.exec(name);
		const st = m && m[3] !== ownClientId ? await statOf(path.join(v.folder, 'locks', name)) : undefined;
		if (m && st && Date.now() - st.mtimeMs < LOCK_TTL) out.push(`Joplin (${({ 1: 'desktop', 2: 'phone', 3: 'terminal' } as Record<string, string>)[m[2]] ?? 'app'}) ${m[1] === '2' ? 'upgrading the folder' : 'syncing'}`);
	}
	return out;
}

function fileOf(id: string) {
	if (!isId(id)) throw new Error(`Invalid item id: ${String(id).substring(0, 40)}`);
	return `${id}.md`;
}

/** Throws ConflictError if an item's file changed (or vanished) since it was last read here. */
async function checkUnchanged(v: Vault, id: string, mustExist: boolean) {
	const st = await statOf(path.join(v.folder, fileOf(id)));
	const known = v.knownStat(fileOf(id));
	if ((!st && mustExist) || (st && known && (known.mtimeMs !== st.mtimeMs || known.size !== st.size))) throw new ConflictError(id);
	return st;
}

/**
 * An item read from its file, if whole: Joplin writes its type last, and an item carries its file's ID. One cut short
 * (or still being written, or emptied) is reported and left as it is: never shown as gone, never written over.
 */
function wholeItem(item: Item, id: string) {
	const p = Object.fromEntries(item.props);
	if (!p.type_ || p.id !== id) throw new Error("Not a whole Joplin item (cut short, or still being written?): left as it is.");
	return item;
}

/** An item as it is now in the sync folder, decrypted: if this window wrote it last (and it's unchanged), as written, without reading it. */
async function readCurrent(v: Vault, id: string): Promise<Item> {
	const mine = v.lastWrite(id, (await checkUnchanged(v, id, true))!);
	if (mine) return mine;
	const r = await v.itemFile(fileOf(id)), outer = wholeItem(r.outer, id);
	if (getProp(outer, 'encryption_applied') !== '1') return outer;
	const inner = parseItem(r.text!);
	setProp(inner, 'updated_time', getProp(outer, 'updated_time') || getProp(inner, 'updated_time') || '');
	return inner;
}

// Properties kept readable on an encrypted item (links between items and times, which Joplin's sync needs).
const KEEP = new Set(['id', 'note_id', 'tag_id', 'parent_id', 'share_id', 'updated_time', 'deleted_time', 'type_', 'is_locked', 'extracted_resource_ids']);

/** Writes an item, encrypted, through Joplin's temp folder (so no half-written item is ever seen), and records it. */
export async function writeItem(v: Vault, inner: Item): Promise<Entity> {
	const id = getProp(inner, 'id')!, full = path.join(v.folder, fileOf(id));
	let plain: string, write: (fh: Awaited<ReturnType<typeof fsp.open>>)=> Promise<unknown>;
	if (v.encrypting) {
		const { keyId, keyText } = v.writeKey(), mark = `@cipher-${crypto.randomUUID()}@`;
		const outer: Item = { props: inner.props.map(([k, val]) => [k, KEEP.has(k) ? val : '']) };
		setProp(outer, 'encryption_cipher_text', mark); // (added if the item had no such fields)
		setProp(outer, 'encryption_applied', '1');
		// Before it replaces anything: the text written around the encrypted item must carry it whole, where Joplin reads it
		// (a mistake here would lose a note everywhere). It is then written in its blocks as they're made: never all at once in memory.
		const text = serializeItem(outer), check = Object.fromEntries(parseItem(text).props), [head, tail, extra] = text.split(mark);
		if (check.encryption_cipher_text !== mark || check.encryption_applied !== '1' || check.id !== id || tail === undefined || extra !== undefined) throw new Error(`Item ${id} could not be encrypted correctly; nothing was written.`);
		plain = serializeItem(inner);
		write = async fh => { await fh.write(head); for (const block of stringChunks(keyText, keyId, plain)) await fh.write(block); await fh.write(tail); };
	} else { // encryption off in Joplin: written as it is
		setProp(inner, 'encryption_applied', '0');
		setProp(inner, 'encryption_cipher_text', '');
		plain = serializeItem(inner);
		write = fh => fh.writeFile(plain, 'utf8');
	}
	await writeAtomic(path.join(v.folder, 'temp', `${id}.${process.pid}.tmp`), full, write, { mtime: new Date(Date.parse(getProp(inner, 'updated_time') || '') || Date.now()) });
	const item = parseItem(plain), e = toEntity(item, id), st = await fsp.stat(full); // (a note's body here is the note's own: kept once)
	v.recordWrite(fileOf(id), st, e, item);
	return e;
}

export const MAX_ATTACHMENT = 200 * 1048576, MAX_ITEM = 500 * 1048576; // (an item is a note's text: a 100-million-character note is 267 MB encrypted; 500 MB: about the most one string can hold)
const MIME: Record<string, string> = { png: 'image/png', jpg: 'image/jpeg', jpeg: 'image/jpeg', gif: 'image/gif', webp: 'image/webp', svg: 'image/svg+xml', bmp: 'image/bmp',
	pdf: 'application/pdf', txt: 'text/plain', md: 'text/markdown', csv: 'text/csv', json: 'application/json', html: 'text/html', zip: 'application/zip',
	mp3: 'audio/mpeg', m4a: 'audio/mp4', wav: 'audio/wav', mp4: 'video/mp4', webm: 'video/webm', docx: 'application/vnd.openxmlformats-officedocument.wordprocessingml.document',
	xlsx: 'application/vnd.openxmlformats-officedocument.spreadsheetml.sheet', pptx: 'application/vnd.openxmlformats-officedocument.presentationml.presentation' };

/**
 * Adds a file as a Joplin attachment, as Joplin does: first its data in .resource (encrypted if the folder is), through
 * the temp folder, then its item. Returns the attachment's ID, for a ":/id" link.
 */
export async function createAttachment(v: Vault, name: string, data: Buffer): Promise<string> {
	const ext = path.extname(name).substring(1).toLowerCase().replace(/[^\w]/g, '').substring(0, 10);
	const item = newItem(TYPE_RESOURCE, name.substring(0, 200), undefined, { mime: MIME[ext] ?? 'application/octet-stream', filename: '', file_extension: ext,
		encryption_blob_encrypted: v.encrypting ? '1' : '0', size: String(data.length), share_id: '', master_key_id: '', user_data: '', blob_updated_time: String(Date.now()),
		ocr_text: '', ocr_details: '', ocr_status: '0', ocr_error: '', ocr_driver_id: '1', is_locked: '0' }); // (the fields Joplin 3.7 writes; blob_updated_time in ms)
	const id = getProp(item, 'id')!, blob = path.join(v.folder, '.resource', id), { keyId, keyText } = v.encrypting ? v.writeKey() : { keyId: '', keyText: '' };
	await mkdirIn(path.dirname(blob));
	await writeAtomic(path.join(v.folder, 'temp', `${id}.${process.pid}.blob`), blob, async fh => {
		if (!v.encrypting) await fh.writeFile(data); else for (const part of encryptBinary(keyText, keyId, data)) await fh.write(part); // (block by block: never all of it as text)
	});
	await writeItem(v, item);
	return id;
}

async function removeItem(v: Vault, id: string) {
	await checkUnchanged(v, id, false);
	await fsp.rm(path.join(v.folder, fileOf(id)), { force: true });
	v.recordWrite(fileOf(id), null);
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

export async function createNote(v: Vault, parentId: string, title: string, body: string, o: { isTodo?: boolean; html?: boolean; created?: number; updated?: number; id?: string; completed?: boolean } = {}): Promise<Note> {
	const item = newItem(TYPE_NOTE, title, body, noteProps(parentId, { is_todo: o.isTodo ? '1' : '0', markup_language: o.html ? '2' : '1', todo_completed: o.completed ? String(Date.now()) : '0', ...(o.id ? { id: o.id } : {}) }));
	if (o.created) setProp(item, 'user_created_time', iso(o.created)); // (the user's dates, e.g. from an import)
	if (o.updated) setProp(item, 'user_updated_time', iso(o.updated));
	return written<Note>(v, item);
}
const written = async <T>(v: Vault, item: Item) => ((await writeItem(v, item)) as { v: unknown }).v as T;

export const createFolder = (v: Vault, parentId: string, title: string) => written<Folder>(v, newItem(TYPE_FOLDER, title, undefined, { parent_id: parentId, share_id: '', master_key_id: '', icon: '', user_data: '', deleted_time: '0' }));

/** Makes a tag with no notes yet (Joplin keeps such tags; its sidebar lists only tags with notes). */
export async function createTag(v: Vault, title: string) {
	if ([...v.tags.values()].some(t => t.title.toLowerCase() === title.toLowerCase())) throw new Error('There is already a tag with that name.'); // (no title: this message is also logged, and logs are on disk)
	return written<Tag>(v, newItem(TYPE_TAG, title, undefined, { parent_id: '', user_data: '' }));
}

/** Saves `body` as a conflict copy of a note (in Joplin's Conflicts), keeping the other device's version as the note. */
export async function saveConflictCopy(v: Vault, original: Note, body: string): Promise<Note> {
	const x = { is_conflict: '1', conflict_original_id: original.id, is_todo: original.isTodo ? '1' : '0', markup_language: original.isHtml ? '2' : '1' };
	return written<Note>(v, newItem(TYPE_NOTE, original.title, body, noteProps(original.parentId, x)));
}

/** Changes to a note, notebook or tag (each where it applies). icon: Joplin's icon JSON, '' for none. notConflict: an ordinary note again. */
export interface NoteChanges { title?: string; body?: string; parentId?: string; deletedTime?: number; todoCompleted?: boolean; todoDue?: number; order?: number; isTodo?: boolean; icon?: string; notConflict?: boolean }

/** Changes an item. Throws ConflictError if its file changed since it was last read here. */
export async function updateItem(v: Vault, id: string, c: NoteChanges): Promise<Entity> {
	const inner = await readCurrent(v, id);
	if (inner.body?.startsWith('JLD')) throw new Error('Locked with its own password: change it in Joplin.');
	const now = Date.now();
	if (c.title !== undefined) inner.title = escapeProp(c.title);
	if (c.body !== undefined) inner.body = c.body;
	const set: [string, string | undefined][] = [
		['parent_id', c.parentId], ['deleted_time', c.deletedTime?.toString()], ['is_todo', c.isTodo === undefined ? undefined : c.isTodo ? '1' : '0'],
		['todo_completed', c.todoCompleted === undefined ? undefined : c.todoCompleted ? String(now) : '0'], ['todo_due', c.todoDue?.toString()], // (ms, as Joplin writes it)
		['order', c.order?.toString()], ['icon', c.icon === undefined ? undefined : escapeProp(c.icon)],
		['is_conflict', c.notConflict ? '0' : undefined], ['conflict_original_id', c.notConflict ? '' : undefined], ['updated_time', iso(now)], ['user_updated_time', c.order !== undefined && Object.keys(c).length === 1 ? undefined : iso(now)], // (reordering keeps the user's date, as Joplin)
	];
	for (const [k, val] of set) if (val !== undefined) setProp(inner, k, val);
	return writeItem(v, inner);
}

/**
 * A due date as typed: "2026-12-20 14:30", "2026-12-20" (9:00), "today 18:00", "tomorrow", "+3d", "+2h", "+1w"; empty
 * for none (0). Local time. undefined if not understood.
 */
export function parseDue(text: string, now = new Date()): number | undefined {
	const t = text.trim().toLowerCase(), rel = /^\+(\d+)\s*([hdw])$/.exec(t);
	if (!t) return 0;
	if (rel) return now.getTime() + +rel[1] * { h: 3600000, d: 86400000, w: 604800000 }[rel[2] as 'h' | 'd' | 'w'];
	const m = /^(today|tomorrow|(\d{4})-(\d{1,2})-(\d{1,2}))(?:[ t]+(\d{1,2}):(\d{2}))?$/.exec(t);
	if (!m) return undefined;
	const d = m[2] ? new Date(+m[2], +m[3] - 1, +m[4]) : new Date(now.getFullYear(), now.getMonth(), now.getDate() + (m[1] === 'tomorrow' ? 1 : 0));
	const h = m[5] ? +m[5] : 9, min = m[6] ? +m[6] : 0;
	if ((m[2] && d.getMonth() !== +m[3] - 1) || h > 23 || min > 59) return undefined; // (no 31 February, no 25:00)
	d.setHours(h, min, 0, 0);
	return d.getTime();
}

export interface Revision { id: string; parentId: string; time: number; titleDiff: string; bodyDiff: string; size?: number } // (size: its file's, in the sync folder)
/** Applies a revision's patch as Joplin does: its old text format ("@@ …") or its JSON one. */
function applyPatch(text: string, patch: string, dmp = lib.dmp()): string {
	const patches: { diffs: { 0: number; 1: string }[]; start2: number }[] = patch.startsWith('@@') ? dmp.patch_fromText(patch) : patch ? JSON.parse(patch) : [];
	// Each where it says (made for this very text), the text between copied once: 300 edits to a 100 MB note took 44 s applied by the library, each
	// patch copying the whole text again. The library's fuzzy matching only if one doesn't fit there.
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
/**
 * A revision's title and text: the patches of its ancestors (parent by parent), then its own, applied to nothing (as
 * Joplin's mergeDiffs). undefined if a patch on the way is damaged.
 */
export function revisionText(revs: Revision[], index: number, known?: { id: string; title: string; body: string }): { title: string; body: string } | undefined {
	const chain = [revs[index]]; // (back to the first version, or to `known`, one already rebuilt: from there)
	for (let i = index - 1, parentId = revs[index].parentId; i >= 0 && parentId && parentId !== known?.id; i--) if (revs[i].id === parentId) { chain.unshift(revs[i]); parentId = revs[i].parentId; }
	const from = known && chain[0].parentId === known.id ? known : undefined;
	let title = from?.title ?? '', body = from?.body ?? '';
	try { for (const r of chain) { title = applyPatch(title, r.titleDiff); body = applyPatch(body, r.bodyDiff); } } catch { return undefined; }
	return { title, body };
}

/** A note's or notebook's details, as Markdown (shown read-only by "Show Info"): times, sizes, history, attachments, links. */
export async function infoText(v: Vault, id: string): Promise<string> {
	const md = (t: string) => t.replace(/[\\`*_[\]|<>#]/g, '\\$&'), when = (t?: number) => (t ? new Date(t).toLocaleString() : '—'), count = (n: number) => n.toLocaleString();
	const link = (x: { id: string; title: string }) => `[${md(x.title || 'Untitled')}](:/${x.id})`, list = (head: string, items: string[]) => [`## ${head} (${items.length})`, ...items.map(x => `- ${x}`), ''];
	const used = (body: string) => [...new Set([...body.matchAll(/:\/([0-9a-f]{32})/g)].map(m => m[1]))], disk = (i: string) => v.knownStat(fileOf(i))?.size ?? 0;
	const attachments = (ids: string[]) => ids.flatMap(r => { const a = v.resources.get(r); return a ? [`${link(a)} — ${a.mime}, ${megabytes(a.size)}`] : []; });
	const stats = async (t: string) => { // as Joplin's Statistics (its Countable library), counted in parts (a 100 MB note)
		let lines = t ? 1 : 0, words = 0, pairs = 0, spaces = 0; // (pairs: two halves of one character, e.g. an emoji)
		await inParts(t, x => {
			for (let i = x.indexOf('\n'); i >= 0; i = x.indexOf('\n', i + 1)) lines++;
			for (const re = /[\uD800-\uDBFF][\uDC00-\uDFFF]/g; re.exec(x);) pairs++;
			for (const re = /\S*[^\s'";:,.?¿\-!¡]\S*/g; re.exec(x);) words++; // (Countable drops this punctuation, then splits at spaces: a word is anything else between spaces)
			for (const re = /\s/g; re.exec(x);) spaces++;
		});
		return [['Lines', lines], ['Words', words], ['Characters', t.length - pairs], ['Characters excluding spaces', t.length - pairs - spaces]].map(([k, x]) => `| ${k} | ${count(x as number)} |`).concat(`| Read time | ${Math.round(words / 250)} min |`);
	};
	const f = v.folders.get(id), n = v.notes.get(id), where = (p = '') => md(p.substring(1, Math.max(1, p.lastIndexOf('/')))) || 'the top level';
	if (n) {
		const ids = used(n.body), revs = await v.revisionsOf(id), tags = v.tagsOfNote(id).map(t => md(t.title)).sort();
		let last: { id: string; title: string; body: string } | undefined; // (each version from the one before, see showHistory)
		const versions: string[] = [];
		for (const [i, r] of revs.entries()) { await pause(); const x = revisionText(revs, i, last); last = x && { id: r.id, ...x }; // (a link: that version beside the note as it is now)
			versions.unshift(`| ${x ? `[${when(r.time)}](../../.history/${id}/${r.id})` : when(r.time)} | ${x ? count(x.body.length) : 'damaged'} | ${megabytes(r.size ?? 0)} |`); }
		return [`# ${md(n.title || 'Untitled')}`, '', `${n.isTodo ? 'To-do' : 'Note'} in ${where(v.notePaths.get(id))}, as of ${when(Date.now())}`, '', '| | |', '|---|---|',
			`| Created | ${when(n.createdTime)} |`, `| Updated | ${when(n.updatedTime)} |`, `| Size | ${count(n.body.length)} characters; ${megabytes(disk(id))} in the sync folder |`,
			...(n.isTodo ? [`| To-do | ${n.todoCompleted ? 'done' : 'not done'}${n.todoDue ? `, due ${when(n.todoDue)}` : ''} |`] : []), `| Tags | ${tags.join(', ') || '—'} |`,
			`| URL | ${!n.sourceUrl ? '—' : /^(https?|mailto):[^\s<>]*$/i.test(n.sourceUrl) ? `[${md(n.sourceUrl)}](<${n.sourceUrl}>)` : md(n.sourceUrl)} |`,
			`| Location | ${!n.location ? '—' : `${n.location[0]}, ${n.location[1]}${n.location[2] ? `, altitude ${n.location[2]} m` : ''} ([map](https://www.openstreetmap.org/?mlat=${n.location[0]}&mlon=${n.location[1]}#map=15/${n.location[0]}/${n.location[1]}))`} |`,
			`| Kind | ${n.isHtml ? 'HTML' : 'Markdown'}${n.isConflict ? ', a conflicting version' : ''}${n.deletedTime ? `, in the Trash since ${when(n.deletedTime)}` : ''}${n.locked ? ', locked in Joplin' : ''} |`, `| ID | \`${id}\` |`, '',
			'## Statistics', '', '| | |', '|---|---|', ...await stats(n.body), '',
			...list('Attachments', attachments(ids)), ...list('Links to notes', ids.flatMap(x => { const t = v.notes.get(x); return t ? [link(t)] : []; })), ...list('Linked from', backlinks(v, id).map(link)),
			`## History (${revs.length}, ${megabytes(revs.reduce((a, r) => a + (r.size ?? 0), 0))} in the sync folder)`, '', ...(revs.length ? ['| Version | Characters | In the sync folder |', '|---|---|---|', ...versions] : ['Joplin\'s desktop and mobile apps keep earlier versions.']), ''].join('\n');
	}
	if (!f) throw new Error('Choose a note or a notebook.');
	const { folders, notes } = descendants(v, id), inside = notes.map(x => v.notes.get(x)!), live = inside.filter(x => !x.deletedTime), todos = live.filter(x => x.isTodo);
	return [`# ${md(f.title || 'Untitled notebook')}`, '', `Notebook in ${where(v.folderPaths.get(id))}, as of ${when(Date.now())}`, '', '| | |', '|---|---|',
		`| Created | ${when(f.createdTime)} |`, `| Updated | ${when(f.updatedTime)} |`, `| Notebooks inside | ${count(folders.length - 1)} (all levels) |`,
		`| Notes | ${count(live.length)} (all levels), of which ${count(todos.length)} to-do${todos.length === 1 ? '' : 's'} (${count(todos.filter(x => x.todoCompleted).length)} done); ${count(inside.length - live.length)} more in the Trash |`,
		`| Size | ${count(live.reduce((a, x) => a + x.body.length, 0))} characters; ${megabytes(live.reduce((a, x) => a + disk(x.id), 0))} in the sync folder |`, `| ID | \`${id}\` |`, '',
		...list('Attachments used by its notes', attachments([...new Set(live.flatMap(x => used(x.body)))]))].join('\n');
}

function descendants(v: Vault, folderId: string): { folders: string[]; notes: string[] } {
	if (!v.folders.has(folderId)) return { folders: [], notes: [] }; // (gone meanwhile, e.g. deleted on another device: nothing left to do)
	const kids = new Map<string, string[]>(), set = new Set([folderId]);
	for (const f of v.folders.values()) { const k = kids.get(f.parentId); if (k) k.push(f.id); else kids.set(f.parentId, [f.id]); }
	for (const id of set) for (const k of kids.get(id) ?? []) set.add(k); // (each notebook once, also in a loop of parents)
	const folders = [...set];
	return { folders, notes: [...v.notes.values()].filter(n => set.has(n.parentId)).map(n => n.id) };
}

/** Moves a note or a notebook (with everything in it) to Joplin's trash. */
export async function trash(v: Vault, id: string) {
	const now = Date.now();
	if (v.notes.has(id)) { await updateItem(v, id, { deletedTime: now }); return; }
	const { folders, notes } = descendants(v, id);
	await mapLimit(notes.filter(n => !v.notes.get(n)!.deletedTime), 8, async n => { await updateItem(v, n, { deletedTime: now }); }); // (8 at once: while one waits for the disk, another is encrypted)
	for (const f of folders.reverse()) if (!v.folders.get(f)!.deletedTime) await updateItem(v, f, { deletedTime: now });
}

/** Takes a note or notebook out of the trash (with the notebooks it is in, so it shows again, and what was deleted with it). */
export async function restore(v: Vault, id: string, newParentId?: string) {
	const chain = async (folderId: string) => {
		for (let f = v.folders.get(folderId), i = 0; f && i < 100; f = v.folders.get(f.parentId), i++) if (f.deletedTime) await updateItem(v, f.id, { deletedTime: 0 });
	};
	const move = newParentId !== undefined ? { parentId: newParentId } : {};
	const n = v.notes.get(id), f = v.folders.get(id);
	if (n) { await updateItem(v, id, { deletedTime: 0, ...move }); await chain(newParentId ?? n.parentId); return; }
	if (!f) return;
	const { folders, notes } = descendants(v, id);
	await updateItem(v, id, { deletedTime: 0, ...move });
	for (const fid of folders.slice(1)) if (v.folders.get(fid)!.deletedTime === f.deletedTime) await updateItem(v, fid, { deletedTime: 0 });
	await mapLimit(notes.filter(nid => v.notes.get(nid)!.deletedTime === f.deletedTime), 8, async nid => { await updateItem(v, nid, { deletedTime: 0 }); });
	await chain(newParentId ?? f.parentId);
}

/** Deletes a note or notebook (with everything in it) for good, as Joplin does when emptying the trash. */
export async function deletePermanently(v: Vault, ...ids: string[]) {
	const all = ids.map(id => (v.notes.has(id) ? { folders: [], notes: [id] } : descendants(v, id))), folders = all.flatMap(x => x.folders), notes = all.flatMap(x => x.notes);
	const links = new Map<string, string[]>(); // note -> its note-tag items
	for (const [key, ntId] of v.noteTagIds) { const n = key.substring(0, 32); links.set(n, [...links.get(n) ?? [], ntId]); }
	await mapLimit(notes, 8, async n => { for (const ntId of links.get(n) ?? []) await removeItem(v, ntId); await removeItem(v, n); });
	for (const f of folders) await removeItem(v, f);
}

/** Sets a note's tags by title, creating tags that don't exist yet. */
export async function setNoteTags(v: Vault, noteId: string, titles: string[]) {
	const wanted = new Map(titles.map(t => [t.trim().toLowerCase(), t.trim()] as [string, string]).filter(([k]) => k));
	const byTitle = new Map([...v.tags.values()].map(t => [t.title.toLowerCase(), t]));
	const current = new Set(v.tagsOfNote(noteId).map(t => t.id));
	for (const [key, title] of wanted) {
		const tag = byTitle.get(key) ?? await createTag(v, title);
		if (!current.delete(tag.id)) await writeItem(v, newItem(TYPE_NOTE_TAG, undefined, undefined, { note_id: noteId, tag_id: tag.id }));
	}
	for (const tagId of current) { const nt = v.noteTagIds.get(`${noteId} ${tagId}`); if (nt) await removeItem(v, nt); }
}

/**
 * Puts pinned notes of one notebook in a new place among its pins: before `before`, or last. A pin's place is when its
 * link to the tag was made (Joplin's note-tag item, so synced): the links are given times one apart, from the earliest.
 */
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

// ================================================================ New vaults

/** True if a folder is missing or holds only files that systems or cloud apps put in folders by themselves. */
export async function isEmptyFolder(folder: string): Promise<boolean> {
	try { return (await fsp.readdir(folder)).every(e => ['desktop.ini', '.ds_store', 'thumbs.db', '.localized'].includes(e.toLowerCase())); } catch (e) {
		if ((e as NodeJS.ErrnoException).code === 'ENOENT') return true;
		throw e;
	}
}

/**
 * Creates an empty encrypted vault (sync format 3) in `folder` (made if missing; must be empty), with a new master key
 * encrypted as Joplin does (KeyV1: PBKDF2-SHA512, 220,000 rounds, AES-256-GCM). Joplin connects to it as a "File
 * system" sync target and asks for this password.
 */
export async function createEmptyVault(folder: string, password: string): Promise<{ masterKeyId: string }> {
	if (!password) throw new Error('A master password is required.');
	if (!(await isEmptyFolder(folder))) throw new Error('The folder is not empty.');
	const mk = await newMasterKey(password, false), now = mk.created_time;
	const info = { version: 3, e2ee: { value: true, updatedTime: now }, activeMasterKeyId: { value: mk.id, updatedTime: now }, masterKeys: [mk], noteLockKey: null,
		syncMigrationId: '', ppk: { value: null, updatedTime: 0 }, appMinVersion: '3.0.0', revisionServiceEnabled: { value: true, updatedTime: 0 }, revisionServiceTtlDays: { value: 90, updatedTime: 0 } };
	await fsp.mkdir(path.join(folder, '.resource'), { recursive: true });
	await fsp.mkdir(path.join(folder, '.sync'), { recursive: true });
	await fsp.writeFile(path.join(folder, '.sync', 'version.txt'), '2'); // as Joplin's own folders: tells very old Joplin versions to upgrade
	await fsp.writeFile(path.join(folder, '.sync', 'readme.txt'), 'Created by Elite Syncopations (Joplin Sync). The sync format version is in /info.json.');
	await fsp.writeFile(path.join(folder, 'info.json'), JSON.stringify(info, null, '\t')); // last: until then, not a vault
	return { masterKeyId: mk.id };
}

/** A master key's text encrypted with a password as Joplin does (KeyV1: PBKDF2-SHA512, 220,000 rounds, AES-256-GCM). */
async function encryptKeyV1(password: string, keyHex: string): Promise<string> {
	const salt = crypto.randomBytes(32);
	return gcmBlob(await pbkdf2(Buffer.from(password, 'utf8'), salt, 220000, 32, 'sha512'), salt, Buffer.from(keyHex, 'hex'));
}
/** A new master key, as Joplin makes them: 256 random bytes, whose hex text encrypts the notes; KeyV1 with `password`. */
const newMasterKey = async (password: string, hasBeenUsed: boolean, now = Date.now()) => ({ checksum: '', encryption_method: 8, content: await encryptKeyV1(password, crypto.randomBytes(256).toString('hex')),
	created_time: now, updated_time: now, source_application: 'elite-syncopations', hasBeenUsed, id: newId() });

/**
 * Changes the master password as Joplin does (its updateMasterPassword): every master key the current password opens,
 * and the sharing key (ppk), encrypted again with the new one, with new dates so other devices take them. Notes are
 * unchanged (they're encrypted with the keys, not the password). Under Joplin's exclusive lock, with info.json copied
 * to `backup` first, written atomically, and checked before the lock ends. Returns how many keys changed.
 */
export async function changeMasterPassword(folder: string, clientId: string, oldPassword: string, newPassword: string, backup: string): Promise<number> {
	if (!newPassword) throw new Error('The new password is empty.');
	const infoFile = path.join(folder, 'info.json');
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
		if (pk) { // (the sharing key, if notebooks are shared through Joplin Cloud: encrypted with the password too, as Joplin does)
			let plain: string;
			try { plain = sjclDecrypt(oldPassword, pk.ciphertext); } catch { throw new Error('The sharing key can\'t be opened with the current password: nothing was changed.'); }
			info.ppk = { ...info.ppk, value: { ...info.ppk!.value, privateKey: { encryptionMethod: 4, ciphertext: lib.sjcl().json.encrypt(newPassword, plain, { v: 1, iter: 10000, ks: 256, ts: 64, mode: 'ccm', cipher: 'aes' }) } }, updatedTime: now };
		}
		await writeInfo(folder, text, info, backup);
		// Checked as written: every changed key there, opening with the new password to the same key; if not (a damaged read-back too), the old info.json is put back.
		const back = await readInfo(folder).then(r => new Map((r.info.masterKeys ?? []).map(k => [k.id, k])), () => new Map<string, MasterKeyInfo>());
		const ok = await Promise.all([...changed].map(([id, key]) => (back.has(id) ? decryptMasterKey(back.get(id)!, newPassword) : Promise.resolve('')).then(k => k === key, () => false)));
		if (!ok.every(Boolean)) { await fsp.writeFile(infoFile, text); throw new Error('The new keys could not be checked; the old info.json was put back.'); }
		return changed.size;
	});
}

/** Runs `fn` holding Joplin's exclusive lock (no Joplin app syncs meanwhile; refused if one is syncing), kept fresh. */
async function withExclusiveLock<T>(folder: string, clientId: string, fn: ()=> Promise<T>): Promise<T> {
	const v = new Vault(folder);
	if ((await otherClients(v, clientId)).length) throw new Error('A Joplin app is syncing with this folder; try again in a few minutes.');
	return holdLock(folder, 2, clientId, async () => {
		if ((await otherClients(v, clientId)).length) throw new Error('A Joplin app started syncing; try again in a few minutes.');
		return fn();
	});
}

/** Writes info.json atomically, after copying the previous text to `backup` (outside the sync folder). */
async function writeInfo(folder: string, previous: string, info: unknown, backup: string) {
	await fsp.mkdir(path.dirname(backup), { recursive: true });
	await fsp.writeFile(backup, previous, { mode: 0o600 });
	await writeAtomic(path.join(folder, 'temp', `info.${process.pid}.json`), path.join(folder, 'info.json'), fh => fh.writeFile(JSON.stringify(info, null, '\t')));
}

/**
 * Turns on encryption for a plain sync folder, as Joplin does: a new master key for `password` in info.json, encryption
 * on, then every item (all kinds but master keys) and attachment written again encrypted, keeping their dates. Under
 * Joplin's exclusive lock. If interrupted, running it again finishes (already encrypted ones are skipped; an attachment
 * whose data was encrypted but not yet its item is noticed). Returns how many items were encrypted.
 */
export async function enableEncryption(folder: string, clientId: string, password: string, backup: string, progress?: (done: number, total: number)=> void): Promise<number> {
	return withExclusiveLock(folder, clientId, async () => {
		const { text, info } = await readInfo(folder), now = Date.now();
		if (info.e2ee?.value !== true) {
			const mk = await newMasterKey(password, true, now);
			await writeInfo(folder, text, { ...info, e2ee: { value: true, updatedTime: now }, activeMasterKeyId: { value: mk.id, updatedTime: now }, masterKeys: [...(info.masterKeys ?? []), mk] }, backup);
		}
		const v = new Vault(folder);
		await v.unlock(password); // (the new key, or, when finishing, the one made then)
		await v.followInfo();
		const files = (await fsp.readdir(folder)).filter(f => /^[0-9a-f]{32}\.md$/.test(f));
		let done = 0, encrypted = 0;
		await mapLimit(files, 8, async file => { // (several at once: while one waits for the disk, another is encrypted)
			const item = parseItem(await fsp.readFile(path.join(folder, file), 'utf8')), p = Object.fromEntries(item.props);
			progress?.(++done, files.length);
			if (p.encryption_applied === '1' || Number(p.type_) === 9) return; // (encrypted already; a master key of an old format)
			if (Number(p.type_) === TYPE_RESOURCE && p.encryption_blob_encrypted !== '1') {
				const blob = path.join(folder, '.resource', file.substring(0, 32)), head = await fsp.open(blob, 'r').then(async fh => { try { const b = Buffer.alloc(5); await fh.read(b, 0, 5, 0); return b.toString('latin1'); } finally { await fh.close(); } }, () => '');
				if (head && head !== 'JED01') { // (its data first: if stopped between the two, "JED01" tells it's done)
					const { keyId, keyText } = v.writeKey(), src = await fsp.open(blob, 'r'), size = (await src.stat()).size, piece = Buffer.alloc(65535);
					try { // read and encrypted 64 KB at a time (the same blocks as encryptBinary), never the whole attachment in memory
						await writeAtomic(path.join(folder, 'temp', `${file.substring(0, 32)}.${process.pid}.blob`), blob, async fh => {
							for (let at = 0, first = true; first || at < size; at += 65535, first = false) {
								const { bytesRead } = await src.read(piece, 0, 65535, at), [header, block] = [...encryptChunks(keyText, keyId, 9, 1, () => piece.subarray(0, bytesRead))];
								await fh.write(first ? header + block : block);
							}
						});
					} finally { await src.close(); }
				}
				if (head) setProp(item, 'encryption_blob_encrypted', '1');
			}
			await writeItem(v, item);
			encrypted++;
		});
		v.lock();
		return encrypted;
	});
}

// ================================================================ Unused attachments
// Deleting from the sync folder deletes from every device at its next sync, so this errs on the side of keeping:
// - An attachment is in use if its ID appears anywhere in any other item, read in full and decrypted: every note (Trash
//   and conflicts too), revision (note history), notebook, tag and setting, and the given texts not yet written.
// - If any item can't be read, nothing is deleted: that item might use any attachment.
// - Only attachments older than `minAgeMs` by every date they have (a new note on another device may use one).
// - The caller does nothing while another Joplin app syncs, and checks everything again under a sync lock.
// - Each attachment's files (still encrypted) are copied to a backup, checked, then deleted; they can be put back.

export interface Attachment { id: string; title: string; mime: string; size: number; newest: number; mdTime: number; mdSize: number }

export async function scanAttachments(v: Vault, extraTexts: string[], minAgeMs: number, now = Date.now()): Promise<{ unused: Attachment[]; problems: string[]; items: number }> {
	const files = (await fsp.readdir(v.folder)).filter(f => /^[0-9a-f]{32}\.md$/.test(f));
	const used = new Set<string>(), resources: Attachment[] = [], problems: string[] = [];
	const mention = (text: string) => inParts(text, x => { for (const id of x.match(ID) || []) used.add(id); });
	for (const t of extraTexts) await mention(t);
	const read = async (file: string) => {
		try {
			const full = path.join(v.folder, file), st = await fsp.stat(full), c = v.knownStat(file), e = c?.mtimeMs === st.mtimeMs && c.size === st.size ? c.e : undefined;
			if (e && (e.t === 1 ? !e.v.locked : e.t === 2 || e.t === 5 || e.t === 6)) { if (e.t === 1) await mention(e.v.body); if (e.t === 2) await mention(e.v.icon); return; } // (unchanged since read: what's in memory, not decrypted again)
			if (st.size > MAX_ITEM) throw new Error('too large to read; it might use any attachment');
			const { outer, text = '' } = await v.itemFile(file);
			if (Number(/^type_: *(\d+)$/m.exec(text)?.[1]) !== TYPE_RESOURCE) { // (and the file's own properties when encrypted, but not its encrypted text: IDs there are chance)
				await mention(text); if (getProp(outer, 'encryption_applied') === '1') await mention(outer.props.filter(x => x[0] !== 'encryption_cipher_text').join('\n')); return; }
			const prop = (k: string) => (new RegExp(`^${k}: *(.*)$`, 'm').exec(text)?.[1] ?? '').trim();
			const id = prop('id') || file.substring(0, 32);
			if (id !== file.substring(0, 32)) { problems.push(`${file}: attachment with an unexpected ID`); return; }
			const blob = await statOf(path.join(v.folder, '.resource', id));
			const times = [Date.parse(prop('created_time')), Date.parse(prop('updated_time')), Number(prop('created_time')), Number(prop('updated_time')), st.mtimeMs, blob?.mtimeMs ?? 0].filter(t => Number.isFinite(t) && t > 0);
			resources.push({ id, title: text.substring(0, text.indexOf('\n')).trim() || id, mime: prop('mime'), size: blob?.size ?? 0, newest: Math.max(...times), mdTime: st.mtimeMs, mdSize: st.size });
		} catch (e) { problems.push(`${file}: ${e instanceof LockedError ? 'a note locked with its own password' : (e as Error).message}`); }
	};
	const large = (f: string) => (v.knownStat(f)?.size ?? 0) > 8 << 20; // (e.g. a long note's revisions: one at a time)
	await mapLimit(files.filter(f => !large(f)), 16, read);
	for (const f of files.filter(large)) await read(f);
	// A date that can't be read counts as new: kept.
	const unused = resources.filter(r => !used.has(r.id) && Number.isFinite(r.newest) && now - r.newest > minAgeMs).sort((a, b) => b.size - a.size);
	return { unused, problems, items: files.length };
}

/** Copies an attachment's files to `backupDir`, checks the copies, then deletes the item file and then the data. */
export async function deleteAttachment(v: Vault, a: Attachment, backupDir: string) {
	const md = path.join(v.folder, `${a.id}.md`), blob = path.join(v.folder, '.resource', a.id);
	const st = await fsp.stat(md), blobSt = await statOf(blob);
	if (st.mtimeMs !== a.mdTime || st.size !== a.mdSize) throw new Error('changed since it was checked; kept');
	await fsp.mkdir(backupDir, { recursive: true });
	await fsp.copyFile(md, path.join(backupDir, `${a.id}.md`));
	if (blobSt) await fsp.copyFile(blob, path.join(backupDir, a.id));
	if ((await fsp.stat(path.join(backupDir, `${a.id}.md`))).size !== st.size || (blobSt && (await fsp.stat(path.join(backupDir, a.id))).size !== blobSt.size)) throw new Error('the backup copy could not be checked; kept');
	await fsp.rm(md); // first the item, so a device never sees an item whose data is gone
	if (blobSt) await fsp.rm(blob);
}

/** Puts back attachments from a backup folder (data first, then the item, with a new date); skips ones there again. */
export async function restoreAttachments(v: Vault, backupDir: string): Promise<{ restored: number; skipped: number }> {
	let restored = 0, skipped = 0;
	for (const f of (await fsp.readdir(backupDir)).filter(x => /^[0-9a-f]{32}\.md$/.test(x))) {
		if (await statOf(path.join(v.folder, f))) { skipped++; continue; }
		const id = f.substring(0, 32);
		if (await statOf(path.join(backupDir, id))) await fsp.copyFile(path.join(backupDir, id), path.join(v.folder, '.resource', id));
		await fsp.copyFile(path.join(backupDir, f), path.join(v.folder, f));
		await fsp.utimes(path.join(v.folder, f), new Date(), new Date());
		restored++;
	}
	return { restored, skipped };
}

// ================================================================ Export as Markdown files
// Notebooks become folders, notes <title>.md (HTML notes .html), attachments go into _resources/, and ":/id" links
// become relative links.

export interface ExportOptions { trash: boolean; conflicts: boolean; frontMatter: boolean; attachments: boolean }
export interface ExportResult { notes: number; notebooks: number; attachments: number; skipped: string[] }
const RESOURCES = '_resources';

/** A file or folder name that works on Windows, macOS and Linux. */
export function portableName(name: string, fallback: string): string {
	let n = [...name.replace(/[<>:"/\\|?*\u0000-\u001f]/g, '_').replace(/[. ]+$/, '').trim()].slice(0, 100).join('');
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

/** Writes the notes under `from` ('/' for all; or one note) into `dest` (new or empty). Notes locked with their own password are skipped. */
export async function exportMarkdown(v: Vault, from: string, dest: string, o: ExportOptions, progress?: (done: number, total: number)=> void, cancelled?: ()=> boolean): Promise<ExportResult> {
	const found = v.lookup(from), start: DirEntry | undefined = found?.kind === 'note' ? { kind: 'dir', name: '', children: new Map([[found.name, found]]) } : found; // (one note: as in a folder of its own)
	if (!start) throw new Error('Nothing to export there.');
	await fsp.mkdir(dest, { recursive: true });
	if ((await fsp.readdir(dest)).length) throw new Error(`${dest} is not empty.`);
	const result: ExportResult = { notes: 0, notebooks: 0, attachments: 0, skipped: [] };
	const notePath = new Map<string, string>(), folders: string[] = [], notes: { n: Note; file: string }[] = [];
	const walk = (d: DirEntry, rel: string, depth: number) => {
		const pick = uniqueNames(rel ? [] : [RESOURCES]);
		for (const e of d.children.values()) {
			if (e.kind === 'dir') {
				if (depth === 0 && from === '/' && (e.name === TAGS_DIR || (e.name === TRASH_DIR && !o.trash) || (e.name === CONFLICTS_DIR && !o.conflicts))) continue;
				const sub = (rel ? `${rel}/` : '') + pick(portableName(e.name === TRASH_DIR ? 'Trash' : e.name === CONFLICTS_DIR ? 'Conflicts' : e.name, 'Untitled notebook'), '');
				folders.push(sub);
				if (e.folderId) result.notebooks++;
				if (depth < 60) walk(e, sub, depth + 1);
			} else {
				const n = v.notes.get(e.noteId);
				if (!n) continue;
				if (n.locked) { result.skipped.push(`note ${n.id.substring(0, 8)} (locked with its own password in Joplin)`); continue; } // (by ID: this goes to the log)
				const file = (rel ? `${rel}/` : '') + pick(portableName(n.title, 'Untitled'), n.isHtml ? '.html' : '.md');
				notePath.set(n.id, file);
				notes.push({ n, file });
			}
		}
	};
	walk(start, '', 0);
	const resourceFile = new Map<string, string>(), pickResource = uniqueNames();
	if (o.attachments) for (const { n } of notes) for (const [id] of n.body.matchAll(ID)) {
		const r = v.resources.get(id);
		if (!r || resourceFile.has(id)) continue;
		const ext = (r.fileExtension || path.extname(r.title).substring(1)).replace(/[^\w]/g, '').substring(0, 10);
		resourceFile.set(id, `${RESOURCES}/${pickResource(portableName(r.title.replace(/\.[^.]*$/, ''), id), ext ? `.${ext}` : '')}`);
	}
	// Relative links, each part URL-encoded (spaces and brackets too).
	const link = (from: string, to: string) => path.posix.relative(path.posix.dirname(from), to).split('/').map(p => (p === '..' ? p : encodeURIComponent(p).replace(/\(/g, '%28').replace(/\)/g, '%29'))).join('/');
	const frontMatter = (n: Note) => {
		const tags = v.tagsOfNote(n.id).map(t => t.title).sort();
		return ['---', `title: ${JSON.stringify(n.title)}`, n.createdTime && `created: ${iso(n.createdTime)}`, n.updatedTime && `updated: ${iso(n.updatedTime)}`,
			tags.length && `tags: [${tags.map(t => JSON.stringify(t)).join(', ')}]`, n.isTodo && `completed: ${n.todoCompleted}`, '---', ''].filter(l => l !== 0 && l !== false).join('\n');
	};
	const total = notes.length + resourceFile.size;
	let done = 0;
	const step = () => { if (progress && (++done % 25 === 0 || done === total)) progress(done, total); };
	for (const f of [...folders, ...(resourceFile.size ? [RESOURCES] : [])]) await fsp.mkdir(path.join(dest, ...f.split('/')), { recursive: true });
	await mapLimit(notes, 8, async ({ n, file }) => {
		if (cancelled?.()) return;
		const body = n.body.replace(/:\/([0-9a-f]{32})/g, (whole, id: string) => { const t = notePath.get(id) ?? resourceFile.get(id); return t ? link(file, t) : whole; });
		const full = path.join(dest, ...file.split('/'));
		await fsp.writeFile(full, (o.frontMatter && !n.isHtml ? frontMatter(n) : '') + body, 'utf8');
		if (n.updatedTime) await fsp.utimes(full, new Date(), new Date(n.updatedTime)).catch(() => undefined);
		result.notes++;
		step();
	});
	await mapLimit([...resourceFile], 4, async ([id, file]) => {
		if (cancelled?.()) return;
		try { await fsp.writeFile(path.join(dest, ...file.split('/')), await v.resourceData(id)); result.attachments++; } catch (e) { result.skipped.push(`attachment ${id}: ${(e as Error).message}`); }
		step();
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

export interface ImportResult { notes: number; notebooks: number; attachments: number; skipped: string[] }
/**
 * Imports Markdown files as notes: into notebook `parentId`, or, given a folder (`root`), into a new notebook named
 * after it, its folders becoming notebooks. Links to the imported files become note links; links to other existing
 * files become attachments. Front matter gives the title, tags, dates and to-do state.
 */
export async function importMarkdown(v: Vault, files: string[], parentId: string, root?: string, progress?: (done: number, total: number)=> void): Promise<ImportResult> {
	const result: ImportResult = { notes: 0, notebooks: 0, attachments: 0, skipped: [] }, folders = new Map<string, string>(), notes = new Map<string, string>();
	const meta: { file: string; id: string; title: string; fm: ReturnType<typeof frontMatter> }[] = [];
	const notebook = async (dir: string): Promise<string> => { // (a folder's notebook, made with those above it)
		if (!root) return parentId;
		const rel = path.relative(root, dir);
		if (!folders.has(rel)) { folders.set(rel, (await createFolder(v, rel ? await notebook(path.dirname(dir)) : parentId, path.basename(dir))).id); result.notebooks++; }
		return folders.get(rel)!;
	};
	for (const file of files) {
		const data = await fsp.readFile(file);
		if (data.length > 150 * 1048576 || data.includes(0) || !isUtf8(data)) { result.skipped.push(`${file}: not a text file, or over 150 MB`); continue; } // (150 MB: about 400 MB encrypted, within an item's 500)
		const fm = frontMatter(data.toString('utf8').replace(/^\uFEFF/, '')), id = newId(); // (every note's ID known first: links to them are written with the note, once)
		notes.set(path.resolve(file), id);
		meta.push({ file, id, title: fm.title || path.basename(file).replace(/\.(md|markdown|txt)$/i, ''), fm });
	}
	const attached = new Map<string, string>();
	for (const m of meta) { // links: to imported notes, else to existing files (attached once each)
		const links = [...m.fm.body.matchAll(/(\]\(\s*)(<[^>\n]{1,2048}>|[^)\s]+)|(\bsrc=["'])([^"'\n]{1,2048})/g)]; // (each search starts at "](" or src=: linear, whatever the text)
		let body = m.fm.body;
		for (const l of links.reverse()) {
			const target = l[2] ?? l[4], bare = target.replace(/^<|>$/g, ''), [rel, anchor = ''] = bare.split('#');
			if (/^[a-z][a-z0-9+.-]*:/i.test(bare) || !rel) continue; // (web links, ":/id", "#heading")
			let full: string;
			try { full = path.resolve(path.dirname(m.file), decodeURIComponent(rel.split('?')[0])); } catch { continue; }
			let id = notes.get(full) ?? attached.get(full);
			const st = id ? undefined : await statOf(full);
			if (st?.isFile()) {
				if (st.size > MAX_ATTACHMENT) { result.skipped.push(`a link in ${path.basename(m.file)} to a file over 200 MB (${rel}): left as it was`); continue; }
				// Only files inside what is imported (the folder; for single files, their own folder), also behind symbolic
				// links: a downloaded note linking to "../../.ssh/id_rsa" mustn't copy it into the notes, which sync.
				const base = await fsp.realpath(root ?? path.dirname(m.file)), real = path.relative(base, await fsp.realpath(full));
				if (real.startsWith('..') || path.isAbsolute(real)) { result.skipped.push(`a link in ${path.basename(m.file)} to a file outside the import (${rel}): left as it was`); continue; }
				id = await createAttachment(v, path.basename(full), await fsp.readFile(full)); attached.set(full, id); result.attachments++;
			}
			if (id) { const at = l.index! + (l[1] ?? l[3]).length; body = body.substring(0, at) + `:/${id}${anchor ? `#${anchor}` : ''}` + body.substring(at + target.length); }
		}
		const fm = m.fm;
		await createNote(v, await notebook(path.dirname(m.file)), m.title, body, { id: m.id, isTodo: fm.completed !== undefined, completed: fm.completed, created: fm.created, updated: fm.updated, html: /\.html?$/i.test(m.file) });
		result.notes++;
		progress?.(result.notes, meta.length);
	}
	// New tags made first, all of them, then known with one rebuild (not one per note bringing a new tag: 1,000 took 40 s).
	const tagged = meta.filter(x => x.fm.tags.length), known = new Set([...v.tags.values()].map(t => t.title.toLowerCase())), size = known.size;
	for (const t of tagged.flatMap(m => m.fm.tags).map(x => x.trim())) if (t && !known.has(t.toLowerCase())) { known.add(t.toLowerCase()); await createTag(v, t); }
	if (known.size > size) v.rebuild();
	for (const m of tagged) await setNoteTags(v, m.id, m.fm.tags);
	return result;
}

// ================================================================ Search (titles and text, in memory)

export interface SearchOptions { caseSensitive: boolean; wholeWord: boolean; regex: boolean; includeTrash: boolean }
/** start/end are columns in the line; text is the part of the line from column textOffset. */
export interface LineMatch { line: number; start: number; end: number; text: string; textOffset: number }
export interface NoteResult { note: Note; titleMatch: boolean; matches: LineMatch[] }
export interface SearchLimits { maxMatches?: number; include?: (note: Note)=> boolean; cancelled?: ()=> boolean }

const escapeRegex = (s: string) => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');

export function buildRegex(query: string, o: SearchOptions): RegExp {
	let source = o.regex ? query : escapeRegex(query);
	// A leading greedy ".*" or ".+" is tried only where a line starts, where the first match always starts anyway (the rest
	// can't match a line break): the same matches, without trying it again at each character (seconds on a long line).
	if (o.regex && !o.wholeWord && /^\.[*+](?![?*+{])/.test(source) && !/\\[^wdS\W]|\[\^/.test(source.substring(2))) source = `(?<!.)${source}`;
	return new RegExp(o.wholeWord ? `(?<![\\p{L}\\p{N}_])(?:${source})(?![\\p{L}\\p{N}_])` : source, `gu${o.caseSensitive ? '' : 'i'}`);
}

/** One regex per word, all of which must match (for Go to Note). */
export const wordRegexes = (query: string) => query.split(/\s+/).filter(Boolean).map(w => new RegExp(escapeRegex(w), 'iu'));

/**
 * Finds the matches in each text: per text, whether its title matches and [index, length] pairs. Self-contained, as it
 * also runs in a worker thread (see searchNotes).
 */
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

/**
 * Searches titles and text. A risky regular expression runs in a worker thread, stopped after 3 s or when cancelled:
 * one that backtracks without end (e.g. "(a+)+$") can't freeze VS Code's extension host.
 */
export async function searchNotes(v: Vault, query: string, o: SearchOptions, limits: SearchLimits = {}): Promise<{ notes: NoteResult[]; total: number; truncated: boolean; error?: string }> {
	const max = limits.maxMatches ?? 10000;
	const out: { notes: NoteResult[]; total: number; truncated: boolean; error?: string } = { notes: [], total: 0, truncated: false };
	if (!query && limits.include) { // filters only (e.g. "tag:work"): every note they let through
		const all = [...v.notes.values()].filter(n => !n.locked && (o.includeTrash || !n.deletedTime) && limits.include!(n)).sort(v.compareNotes);
		out.notes = all.slice(0, max).map(note => ({ note, titleMatch: true, matches: [] }));
		return Object.assign(out, { total: out.notes.length, truncated: all.length > max });
	}
	if (!query) return out;
	let re: RegExp;
	try { re = buildRegex(query, o); } catch (e) { out.error = (e as Error).message; return out; }
	const notes = [...v.notes.values()].filter(n => !n.locked && (o.includeTrash || !n.deletedTime) && (!limits.include || limits.include(n))).sort(v.compareNotes);
	const args = [re.source, re.flags, notes.map(n => n.title), notes.map(n => n.body), max] as const;
	// A regular expression that could take long (a repeat or a back-reference: even ".*x" can take seconds on one long
	// line) goes to a worker, which stops at 2.5 s with what it found. Others (and plain text) run here, without its ~60 ms.
	const risky = o.regex && /[*+{]|\\[1-9]|\\k</.test(query);
	const found = !risky ? scanTexts(...args) : await new Promise<ReturnType<typeof scanTexts> | undefined>(resolve => {
		let w: Worker;
		try { w = new Worker(`require('worker_threads').parentPort.postMessage((${scanTexts.toString()})(...require('worker_threads').workerData))`, { eval: true, workerData: [...args, Date.now() + 2500] }); }
		catch (e) { out.error = `This regular expression needs a worker thread: ${(e as Error).message}`; return resolve(undefined); }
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

/**
 * Joplin's search filters (joplinapp.org/help/apps/search): tag:, notebook: (with its sub-notebooks), title:, body:, type:,
 * iscompleted:, created:/updated:/due: (on or after; "-" for before), resource: (attachment type), id:, any:1 (or); "-" negates;
 * "*" is a wildcard. Returns the rest of the text, and a test for notes if there were filters.
 */
export function parseFilters(query: string, v: Vault): { text: string; test?: (n: Note)=> boolean } {
	const rest: string[] = [], tests: ((n: Note)=> boolean)[] = [], notebooks: ((n: Note)=> boolean)[] = [];
	let any = false;
	for (const m of query.matchAll(/(-?)([a-z]+):("[^"]*"|\S+)|("[^"]*"|\S+)/gi)) {
		const name = m[2]?.toLowerCase(), value = (m[3] ?? '').replace(/^"|"$/g, '');
		if (!name || !FILTERS.has(name) || !value) { rest.push(m[0]); continue; }
		const glob = new RegExp(`^${escapeRegex(value).replace(/\\\*/g, '.*')}$`, 'iu'), words = new RegExp(escapeRegex(value), 'iu'), at = filterDate(value);
		const t: ((n: Note)=> boolean) | undefined = name === 'any' ? (any = value === '1', undefined)
			: name === 'tag' ? n => v.tagsOfNote(n.id).some(x => glob.test(x.title))
			: name === 'notebook' ? n => { for (let f = v.folders.get(n.parentId), i = 0; f && i < 50; f = v.folders.get(f.parentId), i++) if (glob.test(f.title)) return true; return false; }
			: name === 'title' ? n => words.test(n.title) : name === 'body' ? n => words.test(n.body)
			: name === 'type' ? n => n.isTodo === (value.toLowerCase() === 'todo') : name === 'iscompleted' ? n => n.isTodo && n.todoCompleted === (value === '1')
			: name === 'id' ? n => n.id === value.toLowerCase()
			: name === 'resource' ? n => [...n.body.matchAll(/:\/([0-9a-f]{32})/g)].some(x => glob.test(v.resources.get(x[1])?.mime ?? ''))
			: at === undefined ? () => false // (a date not understood: nothing)
			: n => { const time = name === 'created' ? n.createdTime : name === 'updated' ? n.updatedTime : n.todoDue; return (name !== 'due' || (n.isTodo && time > 0)) && (m[1] ? time < at : time >= at); };
		if (!t) continue;
		const keep = m[1] && name !== 'created' && name !== 'updated' && name !== 'due' ? (n: Note) => !t(n) : t; // ("-" on a date: before it, above)
		(name === 'notebook' && !m[1] ? notebooks : tests).push(keep);
	}
	if (!tests.length && !notebooks.length) return { text: query.trim() };
	return { text: rest.join(' '), test: n => (!notebooks.length || notebooks.some(t => t(n))) && (!tests.length || (any ? tests.some(t => t(n)) : tests.every(t => t(n)))) };
}

/** A test for VS Code's search globs ("*.md" in any folder, "/x" from the top); a folder matches what it holds. */
export function globMatcher(glob: string): (p: string)=> boolean {
	const g = glob.trim().replace(/\\/g, '/'), m = lib.picomatch()(g.startsWith('/') ? g.substring(1) : g.includes('/') ? g : `**/${g}`, { nocase: true, dot: true });
	return p => p.split('/').some((_, i, a) => m(a.slice(0, i + 1).join('/')));
}

// ================================================================ Passkey unlock
// VS Code can't call WebAuthn, so a one-time page on http://localhost (a secure origin for browsers) asks the browser for
// a passkey; its PRF secret, made by the authenticator for our salt and never stored, encrypts the vault's keys.

/** credentialId: the passkey used; attachment: 'platform' (built into this device: its fingerprint, face or PIN) or 'cross-platform' (security key, phone), if the browser says. */
export interface CeremonyResult { credentialId: string; prf: Buffer; attachment?: string }

export interface CeremonyOptions {
	mode: 'register' | 'unlock';
	salt: Buffer; // 32 bytes, stored with the sealed password
	credentialIds?: string[]; // base64url. Unlock: the passkeys that may answer; register: those to refuse (already added)
	open: (url: string)=> Promise<unknown> | unknown; // opens the URL in the user's browser
	timeoutMs?: number; // how long VS Code waits for an answer (default 2 minutes)
	promptTimeoutMs?: number; // how long the browser's passkey prompt stays up (default 1 minute)
	cancel?: Promise<void>; // resolves to stop waiting
	label?: string; // the sync folder's name: passkeys are saved as "Elite Syncopations: <label>", and the page names it
}

/** The name a passkey is saved under in the authenticator (device, security key, phone, password manager). */
export function accountName(label?: string): string {
	const l = (label || '').replace(/[\u0000-\u001f\u007f]+/g, ' ').trim();
	return l ? `Elite Syncopations: ${[...l].slice(0, 44).join('')}` : 'Elite Syncopations';
}

export class PasskeyError extends Error {
	public constructor(message: string, public code: 'cancelled' | 'timeout' | 'unsupported' | 'failed' | 'password') { super(message); }
}

const b64u = (b: Buffer) => b.toString('base64url');

function page(nonce: string, config: object): string {
	return `<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><title>Elite Syncopations (Joplin Sync): passkey</title>
<meta name="viewport" content="width=device-width,initial-scale=1">
<style>
body{font:16px/1.5 system-ui,sans-serif;max-width:34em;margin:12vh auto;padding:0 1em;color:#222;background:#fafafa}
@media (prefers-color-scheme:dark){body{color:#ddd;background:#1e1e1e}}
h1{font-size:2em;margin:0}.sub{opacity:.7;margin:.1em 0 2em}h2{font-size:1.25em;margin:0}.key{font-weight:normal;opacity:.6;font-size:.8em}#msg{margin-top:1em}.ok{color:#2a7}.err{color:#d33}
button{font:inherit;padding:.4em 1.2em;margin-top:1em}.help{margin-top:3em;font-size:.9em;opacity:.8}.help li{margin:.3em 0}
</style></head><body>
<h1>Elite Syncopations (Joplin Sync)</h1>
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
const cfg = ${JSON.stringify(config).replace(/</g, '\\u003c')};
// Every binary value is passed as a fresh, plain ArrayBuffer: some browsers reject typed arrays in the PRF extension.
const enc = s => Uint8Array.from(atob(s.replace(/-/g,'+').replace(/_/g,'/')), c => c.charCodeAt(0)).buffer;
const dec = b => btoa(String.fromCharCode(...new Uint8Array(b))).replace(/\\+/g,'-').replace(/\\//g,'_').replace(/=+$/,'');
const rand = n => crypto.getRandomValues(new Uint8Array(n)).buffer;
const isConversionError = e => e && e.name === 'TypeError';
const msg = (t, cls) => { const m = document.getElementById('msg'); m.textContent = t; m.className = cls || ''; };
const [folder, key] = cfg.label.split(' · '), title = document.getElementById('title');
title.textContent = (cfg.mode === 'register' ? 'Add a passkey for the notes in ' : 'Unlock the notes in ') + '“' + folder + '”';
if (key) title.append(Object.assign(document.createElement('span'), { className: 'key', textContent: ' · key ' + key }));
document.getElementById('orpw').hidden = cfg.mode !== 'unlock';

// Browsers take binary values as an ArrayBuffer or a typed array, but some (Firefox, notably when a password
// manager extension handles passkeys) refuse the request now and then. Each request is tried in both forms, then
// through the browser's own passkey functions taken from a blank frame of this page, which an extension's wrapper
// around navigator.credentials (where the refusal comes from) doesn't reach.
const FORMS = [x => x, x => new Uint8Array(x)];
const CONVERSION_HELP = 'The browser couldn’t take the request. Refresh this page; if that doesn’t help, see below.';
let ownFunctions;
function browserOwn() {
	if (ownFunctions === undefined) {
		ownFunctions = null;
		try {
			const frame = document.createElement('iframe');
			frame.hidden = true;
			document.body.appendChild(frame); // kept: its functions need it
			const proto = frame.contentWindow.CredentialsContainer.prototype;
			const get = proto.get, create = proto.create;
			ownFunctions = { get: o => get.call(navigator.credentials, o), create: o => create.call(navigator.credentials, o) };
		} catch (e) { /* not available: the page's own functions only */ }
	}
	return ownFunctions;
}
async function eitherForm(method, options) {
	let last;
	for (const api of [navigator.credentials, browserOwn()]) {
		if (!api) continue;
		for (const form of FORMS) {
			try { return await api[method](options(x => form(x.slice(0)))); } catch (e) { if (!isConversionError(e)) throw e; last = e; }
		}
	}
	throw Object.assign(new Error(CONVERSION_HELP), { cause: last });
}

async function assertion(ids) {
	const a = await eitherForm('get', bin => ({ publicKey: {
		challenge: bin(rand(32)), rpId: 'localhost', userVerification: 'required', timeout: cfg.promptTimeout,
		allowCredentials: ids.map(id => ({ type: 'public-key', id: bin(id) })),
		extensions: { prf: { eval: { first: bin(enc(cfg.salt)) } } },
	} }));
	const r = a.getClientExtensionResults().prf;
	if (!r || !r.results || !r.results.first) throw Object.assign(new Error('This passkey did not return a key (it does not support the PRF extension).'), { code: 'unsupported' });
	return { id: a.rawId.slice(0), prf: r.results.first, attachment: a.authenticatorAttachment };
}

let busy = false, finished = false, autoRetries = 0;
// Browsers refuse a passkey request at once from a tab that isn't in front of a focused window.
const inFront = () => document.hasFocus() && document.visibilityState === 'visible';
function whenInFront(fn) {
	if (inFront()) { fn(); return; }
	const timer = setInterval(() => { if (inFront()) { clearInterval(timer); fn(); } }, 200);
}
const button = (label) => { const b = document.getElementById('go'); b.textContent = label; b.hidden = !label; };
async function alive() {
	try { return (await fetch(location.pathname.replace(/\\/$/, '') + '/alive', { cache: 'no-store' })).ok; } catch { return false; }
}
async function run() {
	if (busy || finished) return;
	busy = true; button('');
	var asked = 0;
	try {
		if (!(await alive())) {
			finished = true;
			msg('This page has expired. Close it and start again from VS Code.', 'err');
			return;
		}
		msg('Waiting for your passkey…');
		asked = Date.now();
		if (!window.PublicKeyCredential) throw Object.assign(new Error('This browser does not support passkeys.'), { code: 'unsupported' });
		let id, prf, attachment;
		if (cfg.mode === 'register') {
			const options = (bin, withKey) => ({ publicKey: {
				rp: { id: 'localhost', name: 'Elite Syncopations (Joplin Sync)' },
				user: { id: bin(rand(16)), name: cfg.account, displayName: cfg.account },
				challenge: bin(rand(32)),
				pubKeyCredParams: [{ type: 'public-key', alg: -7 }, { type: 'public-key', alg: -257 }],
				authenticatorSelection: { userVerification: 'required', residentKey: 'preferred' },
				excludeCredentials: cfg.credentialIds.map(id => ({ type: 'public-key', id: bin(enc(id)) })),
				timeout: cfg.promptTimeout,
				extensions: { prf: withKey ? { eval: { first: bin(enc(cfg.salt)) } } : {} },
			} });
			let c;
			try {
				c = await eitherForm('create', bin => options(bin, true));
			} catch (e) {
				if (!e || !e.cause) throw e;
				// This browser can't take the key input while creating the passkey: create it, then ask for the key.
				c = await eitherForm('create', bin => options(bin, false));
			}
			const r = c.getClientExtensionResults().prf;
			if (!r || r.enabled === false) throw Object.assign(new Error('This passkey can’t derive keys (no PRF support). Try this device’s own passkeys, a recent security key, or your phone.'), { code: 'unsupported' });
			id = c.rawId.slice(0);
			attachment = c.authenticatorAttachment;
			if (r.results && r.results.first) {
				prf = r.results.first;
			} else {
				msg('Passkey created. Confirm once more to finish setting it up…');
				prf = (await assertion([id])).prf;
			}
		} else {
			const a = await assertion(cfg.credentialIds.map(enc));
			id = a.id; prf = a.prf; attachment = a.attachment;
		}
		if (finished) return; // "Use password" was chosen meanwhile
		await send({ credentialId: dec(id), prf: dec(prf), attachment: attachment || '' });
		finished = true; pw.hidden = true;
		msg(cfg.mode === 'register' ? 'Passkey added. You can close this tab.' : 'Unlocked. You can close this tab.', 'ok');
		setTimeout(() => window.close(), 1500);
	} catch (e) {
		if (finished) return; // "Use password" was chosen meanwhile: the prompt's own ending doesn't matter
		const cancelled = e && (e.name === 'NotAllowedError' || e.name === 'AbortError');
		// Refused faster than anyone could answer: the browser wasn't ready (tab not in front yet). Ask again, a few times.
		if (e && e.name === 'NotAllowedError' && asked && Date.now() - asked < 1500 && autoRetries < 3) {
			autoRetries++;
			msg('Getting ready…');
			busy = false;
			setTimeout(() => whenInFront(run), 300);
			return;
		}
		if (e && e.name === 'InvalidStateError') { msg('This authenticator already has a passkey for these notes. Try again with another one.', 'err'); button('Try again'); return; }
		// Refused in both forms: on a freshly opened tab the browser (or a password manager in it) may not be ready yet,
		// and reloading the page has been seen to fix it. Reload by ourselves, twice at most.
		const reloads = Number(new URLSearchParams(location.search).get('reload') || 0);
		if (e && e.cause && reloads < 2) { finished = true; msg('Getting ready…'); setTimeout(() => location.replace(location.pathname + '?reload=' + (reloads + 1)), 300); return; }
		if (e && e.code === 'unsupported') { finished = true; msg(e.message, 'err'); await send({ error: String(e.message), code: 'unsupported' }).catch(() => {}); return; }
		msg(cancelled ? 'Cancelled or timed out. Click Try again, or refresh this page.' : String(e && e.message || e) + ' Refresh this page to try again.', 'err');
		button('Try again');
	} finally {
		busy = false;
	}
}
async function send(body) {
	const r = await fetch(location.pathname.replace(/\\/$/, '') + '/result', { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(body) });
	if (!r.ok) throw new Error('VS Code did not accept the answer (' + r.status + ').');
}
document.getElementById('go').onclick = run;
// Unlocking: the master password can always be used instead (VS Code then asks for it).
const pw = document.getElementById('pw');
pw.hidden = cfg.mode !== 'unlock';
pw.onclick = async () => {
	if (finished) return;
	finished = true; pw.hidden = true; button('');
	try { await send({ error: 'use password', code: 'password' }); msg('Enter the master password in VS Code. You can close this tab.', 'ok'); setTimeout(() => window.close(), 1500); }
	catch (e) { msg(String(e && e.message || e), 'err'); }
};
// Start as soon as this tab is in front (or on a click).
if (!inFront()) {
	msg('Click the button to continue.');
	button(cfg.mode === 'register' ? 'Add the passkey' : 'Unlock');
}
whenInFront(run);
</script></body></html>`;
}

function listen(server: http.Server, port: number, host: string): Promise<number> {
	return new Promise((resolve, reject) => {
		const onError = (e: Error) => { server.off('listening', onListening); reject(e); };
		const onListening = () => { server.off('error', onError); resolve((server.address() as { port: number }).port); };
		server.once('error', onError);
		server.once('listening', onListening);
		server.listen(port, host);
	});
}

/** Runs one registration or unlock in the browser. Resolves with the authenticator's secret. */
export async function runCeremony(o: CeremonyOptions): Promise<CeremonyResult> {
	const token = crypto.randomBytes(24).toString('base64url');
	const nonce = crypto.randomBytes(16).toString('base64');
	const base = `/elite-syncopations/${o.mode}/${token}`; // e.g. http://localhost:51234/elite-syncopations/unlock/…
	let port = 0;
	let settle: { resolve: (r: CeremonyResult)=> void; reject: (e: Error)=> void } | undefined;
	let settled = false;
	const done = new Promise<CeremonyResult>((resolve, reject) => {
		settle = { resolve: r => { settled = true; resolve(r); }, reject: e => { settled = true; reject(e); } };
	});
	done.catch(() => undefined); // a late cancel or timeout must not surface as an unhandled rejection

	const handler: http.RequestListener = (req, res) => {
		const security = {
			'Cache-Control': 'no-store', 'Referrer-Policy': 'no-referrer', 'X-Content-Type-Options': 'nosniff',
			'Content-Security-Policy': `default-src 'none'; script-src 'nonce-${nonce}'; style-src 'unsafe-inline'; connect-src 'self'`,
		};
		const url = (req.url || '').split('?')[0];
		if (req.method === 'GET' && (url === base || url === `${base}/`)) {
			if (req.headers.host !== `localhost:${port}`) { res.writeHead(400, security); res.end('Open this page through localhost.'); return; }
			res.writeHead(200, { ...security, 'Content-Type': 'text/html; charset=utf-8' });
			res.end(page(nonce, { mode: o.mode, salt: b64u(o.salt), credentialIds: o.credentialIds || [], promptTimeout: o.promptTimeoutMs ?? 60000, account: accountName(o.label), label: (o.label || 'notes').replace(/[\u0000-\u001f\u007f]+/g, ' ') }));
			return;
		}
		if (req.method === 'GET' && url === `${base}/alive`) {
			res.writeHead(settled ? 410 : 200, security); res.end(); return;
		}
		if (req.method === 'POST' && url === `${base}/result`) {
			if (req.headers.origin !== `http://localhost:${port}` || settled) { res.writeHead(settled ? 410 : 403, security); res.end(); return; }
			let body = '';
			req.on('data', (c: Buffer) => { body += c; if (body.length > 10000) req.destroy(); });
			req.on('end', () => {
				try {
					const r = JSON.parse(body);
					res.writeHead(200, security); res.end('ok');
					if (r.error) { settle!.reject(new PasskeyError(r.code === 'password' ? 'Password chosen instead.' : String(r.error), r.code === 'unsupported' || r.code === 'password' ? r.code : 'failed')); return; }
					const prf = Buffer.from(String(r.prf), 'base64url');
					if (prf.length < 32 || !r.credentialId) throw new Error('bad answer');
					settle!.resolve({ credentialId: String(r.credentialId), prf, attachment: r.attachment ? String(r.attachment) : undefined });
				} catch {
					res.writeHead(400, security); res.end();
				}
			});
			return;
		}
		res.writeHead(404, security); res.end();
	};

	// Loopback only. The browser may reach "localhost" over IPv4 or IPv6, so the page must own the
	// port on both: if another program already holds it on either, take another port, so that
	// program can never receive the browser's request.
	const v4 = http.createServer(handler);
	const v6 = http.createServer(handler);
	const ignore = () => undefined; // errors after listening (a dropped connection) are not fatal
	let v6ok = false;
	for (let attempt = 0; ; attempt++) {
		port = await listen(v4, 0, '127.0.0.1');
		try {
			await listen(v6, port, '::1');
			v6ok = true;
			v6.on('error', ignore);
			break;
		} catch (e) {
			const code = (e as NodeJS.ErrnoException).code;
			if (code === 'EADDRNOTAVAIL' || code === 'EAFNOSUPPORT') break; // no IPv6 on this computer: IPv4 only
			await new Promise<void>(r => v4.close(() => r()));
			if (attempt >= 20) throw new PasskeyError('Could not get a free local port for the passkey page.', 'failed');
		}
	}

	v4.on('error', ignore);
	const timer = setTimeout(() => settle!.reject(new PasskeyError(`no answer from the browser within ${Math.round((o.timeoutMs ?? 120000) / 1000)} seconds`, 'timeout')), o.timeoutMs ?? 120000);
	o.cancel?.then(() => settle!.reject(new PasskeyError('Cancelled.', 'cancelled')));
	try {
		await o.open(`http://localhost:${port}${base}/`);
		return await done;
	} finally {
		clearTimeout(timer);
		v4.close(); if (v6ok) v6.close();
		v4.closeAllConnections?.(); v6.closeAllConnections?.();
	}
}

function kek(prf: Buffer): Buffer {
	return Buffer.from(crypto.hkdfSync('sha256', prf, Buffer.alloc(0), 'elite-syncopations passkey unlock v1', 32));
}

export interface Sealed { iv: string; ct: string }

/** Encrypts the vault's keys with a key derived from the passkey's secret (AES-256-GCM). */
export function seal(secret: string, prf: Buffer): Sealed {
	const iv = crypto.randomBytes(12);
	return { iv: iv.toString('base64'), ct: gcmSeal(kek(prf), iv, Buffer.from(secret, 'utf8')).toString('base64') };
}
export const unseal = (s: Sealed, prf: Buffer) => gcmOpen(kek(prf), Buffer.from(s.iv, 'base64'), Buffer.from(s.ct, 'base64')).toString('utf8');

// ================================================================ Part 2: VS Code
const SCHEME = 'joplin';
const LOCKED_NAME = '🔒 Locked (open to unlock)', LOCKED_PATH = `/${LOCKED_NAME}`; // what a locked sync folder shows: opening it unlocks
const LOCKED_TEXT = 'Locked. Unlock with the passkey or password prompt; this tab then closes.\n';
const WRITE_DELAY = 3000;

/** One sync folder ("vault"), with its own address joplin://<id>/…: each is unlocked, locked, cached and refreshed on its own. */
interface VState {
	id: string; folder: string; name: string; vault: Vault | null;
	lastNotebook?: string; // the notebook of the note last open in an editor
	status?: { saved?: number; incoming?: { at: number; notes: number }; others?: string[]; error?: { at: number; text: string } };
	reportedErrors?: string; changedFiles?: Set<string>; fullReadAt?: number; watcher?: vscode.FileSystemWatcher; refreshTimer?: NodeJS.Timeout; cacheTimer?: NodeJS.Timeout; unlocking?: Promise<void>;
}
type Arg = vscode.Uri; // what a command is run on: the file or folder right-clicked in the Explorer

const states = new Map<string, VState>();
const pendingWrites = new Map<string, { s: VState; noteId: string; timer: NodeJS.Timeout }>(); // drafts to write (see flushNote)
const fileChanges = new vscode.EventEmitter<vscode.FileChangeEvent[]>();
const notesChanged = new vscode.EventEmitter<vscode.Uri[] | undefined | void>(); // the Explorer's marks: of some notes, or all
let context: vscode.ExtensionContext, output: vscode.OutputChannel, joplinFs: JoplinFs;
let statusItem: vscode.StatusBarItem | undefined, tagStatus: vscode.StatusBarItem | undefined, panel: Panel | undefined;
let lastActivity = Date.now();
/** The unlock as the notes window opens, until it's done (see JoplinFs.waited). */
let startupUnlock: Promise<void> | undefined;

const cfg = () => vscode.workspace.getConfiguration('eliteSyncopations');
const touch = () => { lastActivity = Date.now(); };
const stateOf = (uri: vscode.Uri) => states.get(uri.authority);
const unlockedStates = () => [...states.values()].filter(s => s.vault?.unlocked);
const uriIn = (s: VState, p: string) => vscode.Uri.from({ scheme: SCHEME, authority: s.id, path: p });
/** Attachments open read-only at joplin://<id>/.attachments/<attachment id>/<name> (not listed in the Explorer). */
const attachmentUri = (s: VState, res: Resource) => uriIn(s, `/.attachments/${res.id}/${safeName(res.title, res.id)}`);
/** A page of "Show Info" (kept in memory while shown, like an earlier version's text); its links to history entries are empty files, opened as that version beside the note. */
const HISTORY_LINK = /^\/\.history\/([0-9a-f]{32})\/([0-9a-f]{32})$/;
const infoPage = (uri: vscode.Uri) => (uri.path.startsWith('/.info/') ? versionTexts.get(uri.toString()) : HISTORY_LINK.test(uri.path) ? '' : undefined);
function attachmentAt(uri: vscode.Uri): { v: Vault; res: Resource } | undefined {
	const id = /^\/\.attachments\/([0-9a-f]{32})\//.exec(uri.path)?.[1], v = id ? stateOf(uri)?.vault : undefined, res = id && v?.unlocked ? v.resources.get(id) : undefined;
	return res && !v!.lookup(uri.path) ? { v: v!, res } : undefined; // (a notebook named ".attachments" wins)
}
const rootUri = (s: VState) => uriIn(s, '/');
const noteUri = (s: VState, noteId: string) => { const p = s.vault?.notePaths.get(noteId); return p ? uriIn(s, p) : undefined; };
const lockedError = (s: VState) => vscode.FileSystemError.Unavailable(`"${s.name}" is locked. Run "Elite Syncopations (Joplin Sync): Unlock".`);
const hash = (folder: string) => crypto.createHash('sha256').update(path.resolve(folder).toLowerCase()).digest('hex').substring(0, 24);
const confirm = async (message: string, action: string, detail?: string) => (await vscode.window.showWarningMessage(message, { modal: true, detail }, action)) === action;
const isIn = (dir: string) => (p: string) => p === `/${dir}` || p.startsWith(`/${dir}/`);
const inTrash = isIn(TRASH_DIR), inConflicts = isIn(CONFLICTS_DIR), inTags = isIn(TAGS_DIR);
const outside = (p: string) => inTrash(p) || inConflicts(p) || inTags(p); // not in a notebook
const parentPath = (p: string) => { const i = p.lastIndexOf('/'); return i <= 0 ? '/' : p.substring(0, i); };
const baseName = (p: string) => p.substring(p.lastIndexOf('/') + 1);
const noteTitleOf = (name: string) => name.replace(/\.(md|html)$/i, '');
const isNoteName = (name: string) => /\.(md|html)$/i.test(name), isHtmlName = (name: string) => /\.html$/i.test(name);
const child = (dir: vscode.Uri, name: string) => dir.with({ path: `${dir.path === '/' ? '' : dir.path}/${name}` });
const megabytes = (n: number) => (n < 1048576 ? `${Math.ceil(n / 1024)} KB` : `${(n / 1048576).toFixed(1)} MB`);
const time = (t: number) => new Date(t).toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' });

// ---------------------------------------------------------------- Sync folders in the workspace

// The workspace's own folder list says which sync folders it shows (nothing in VS Code's settings). The path is
// encoded in lowercase base32, which survives any normalisation of the address.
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
	for (const [id, s] of states) if (!wanted.has(id)) { forget(id); lockState(s, true); states.delete(id); }
	for (const [id, f] of wanted) { const s = states.get(id); if (s) s.name = f.name; else states.set(id, { id, folder: decodeFolder(id)!, name: f.name, vault: null }); }
	updateContext();
	notesChanged.fire();
}

const contextValues = new Map<string, string>();
function updateContext() {
	const set = (k: string, v: unknown) => { // (only when changed: each is a message to VS Code's window)
		const json = JSON.stringify(v);
		if (contextValues.get(k) !== json) { contextValues.set(k, json); vscode.commands.executeCommand('setContext', `eliteSyncopations.${k}`, v); }
	};
	set('unlocked', unlockedStates().length > 0);
	set('conflictsNoteGone', unlockedStates().flatMap(s => [...s.vault!.notes.values()].filter(n => n.isConflict && !n.deletedTime && !s.vault!.notes.has(n.conflictOriginalId)).map(n => s.vault!.notePaths.get(n.id))));
	panel?.update();
}

/** One sync folder: the given one (a joplin: address or an id), or the only candidate, or one the user picks. */
async function pickState(arg: unknown, title: string, candidates = unlockedStates(), all?: string): Promise<VState[] | undefined> {
	const s = typeof arg === 'string' ? states.get(arg) : arg instanceof vscode.Uri ? (arg.scheme === SCHEME ? stateOf(arg) : undefined) : (arg as { s?: VState } | undefined)?.s;
	if (s) return [s];
	if (candidates.length <= 1) return candidates.length ? candidates : undefined;
	type Item = vscode.QuickPickItem & { states: VState[] };
	const items: Item[] = candidates.map(s => ({ label: `$(${s.vault?.unlocked ? 'unlock' : 'lock'}) ${s.name}`, description: s.folder, states: [s] }));
	if (all) items.unshift({ label: all, states: candidates });
	return (await vscode.window.showQuickPick(items, { title }))?.states;
}

const pickOne = async (arg: unknown, title: string, candidates = [...states.values()]) => (await pickState(arg, title, candidates))?.[0];

const SORT_SETTINGS: Record<keyof SortOptions, string> = { notesField: 'notes.sortBy', notesReverse: 'notes.reverseSortOrder', uncompletedTodosOnTop: 'notes.uncompletedTodosOnTop',
	showCompletedTodos: 'notes.showCompletedTodos', notebooksField: 'notebooks.sortBy', notebooksReverse: 'notebooks.reverseSortOrder', tagsField: 'tags.sortBy', tagsReverse: 'tags.reverseSortOrder' };
const sortOptions = () => Object.fromEntries(Object.entries(SORT_SETTINGS).map(([k, key]) => [k, cfg().get(key, DEFAULT_SORT[k as keyof SortOptions])])) as unknown as SortOptions;

/** Runs a change to a sync folder and tells VS Code which files and folders appeared, disappeared or changed. */
async function changeVault(s: VState, change: ()=> Promise<void> | void) {
	const signatures = () => (s.vault?.unlocked ? s.vault.signatures() : new Map([[LOCKED_PATH, 0]]));
	const before = signatures(), paths = s.vault?.unlocked ? new Map(s.vault.notePaths) : undefined;
	await change();
	const after = signatures(), events: vscode.FileChangeEvent[] = [];
	// A note now at another place (renamed or moved, also on another device): its old address leads to it, and its editors follow (saving there mustn't make a copy)
	if (paths && s.vault?.unlocked) for (const [id, p] of paths) { const q = s.vault.notePaths.get(id); if (q && q !== p) redirect(uriIn(s, p), uriIn(s, q)); }
	for (const [p, sig] of before) if (after.get(p) !== sig) events.push({ type: after.has(p) ? vscode.FileChangeType.Changed : vscode.FileChangeType.Deleted, uri: uriIn(s, p) });
	for (const p of after.keys()) if (!before.has(p)) events.push({ type: vscode.FileChangeType.Created, uri: uriIn(s, p) });
	if (events.length) fileChanges.fire([...events, { type: vscode.FileChangeType.Changed, uri: rootUri(s) }]);
	updateContext();
	notesChanged.fire();
	panel?.refreshSoon(!s.vault?.unlocked); // at once when locking, so no results of locked notes stay
}

// ---------------------------------------------------------------- Sync status and log

/**
 * Writes to the log (Output → Elite Syncopations (Joplin Sync)); an error also becomes the sync folder's last error.
 * VS Code keeps output in log files on disk, so notes appear by ID only (ref), never by title.
 */
function log(s: VState | undefined, text: string, error = false) {
	output.appendLine(`[${new Date().toLocaleString()}] ${s ? `${s.name}: ` : ''}${text}`);
	if (s && error) { (s.status ??= {}).error = { at: Date.now(), text }; updateStatus(); }
}
const ref = (id: string) => `note ${id.substring(0, 8)}`;
/** A result, logged with what was skipped; returns the message to show. */
const logResult = (s: VState, msg: string, skipped: string[]) => { if (skipped.length) msg += ` ${skipped.length} skipped (see the log).`; log(s, skipped.length ? `${msg}\n  skipped: ${skipped.join('\n  skipped: ')}` : msg); return msg; };
/** Work started by an event, which nobody awaits: a failure goes to the log (not lost as an unhandled rejection). */
const background = (p: Promise<unknown> | Thenable<unknown> | void) => { Promise.resolve(p).catch(e => log(undefined, `background task failed: ${(e as Error)?.message ?? e}`)); };
function noteSaved(s: VState) {
	const st = (s.status ??= {});
	st.saved = Date.now();
	if (!pendingCount(s)) st.error = undefined; // saved since: the problem is over
	updateStatus();
}
const pendingCount = (s?: VState) => [...pendingWrites.values()].filter(p => !s || p.s === s).length;

function statusLine(s: VState): string {
	const st = s.status ?? {};
	return s.unlocking ? 'unlocking…' : !s.vault?.unlocked ? 'locked' : st.error ? `error at ${time(st.error.at)}`
		: pendingCount(s) ? `saving ${pendingCount(s)} note(s)…` : st.saved ? `saved ${time(st.saved)}` : 'up to date';
}

/** Text shown as itself in Markdown (names and paths come from sync folders and lock files; backslashes stay). */
const md = (t: string) => t.replace(/[\\`*_[\]<>()#!|~]/g, '\\$&');
/** A sync folder's status in Markdown: its state, changes from other devices, Joplin apps syncing now, the last error. */
function details(s: VState): string {
	const st = s.status ?? {};
	return [`**${md(s.name)}**: ${statusLine(s)}`, st.incoming && `- From other devices: ${time(st.incoming.at)} (${st.incoming.notes} notes)`,
		...(st.others ?? []).map(o => `- Now: ${md(o)}`), st.error && `- ${md(st.error.text)}`].filter(Boolean).join('\n');
}

/** The status bar: whether changes reached the sync folders; its tooltip says more for each. */
function updateStatus() {
	if (!statusItem) return;
	const all = [...states.values()];
	if (!all.length) { statusItem.hide(); return; }
	const error = all.some(s => s.status?.error);
	statusItem.text = error ? '$(warning) Notes: error' : all.some(s => s.unlocking) ? '$(sync~spin) Notes: unlocking' : pendingCount() ? '$(sync~spin) Notes: saving'
		: !unlockedStates().length ? '$(lock) Notes: locked' : '$(check) Notes: saved';
	statusItem.backgroundColor = error ? new vscode.ThemeColor('statusBarItem.warningBackground') : undefined;
	statusItem.tooltip = new vscode.MarkdownString(`${all.map(details).join('\n\n')}\n\nClick for the log.`, true);
	statusItem.show();
	panel?.update();
}

/** Other Joplin apps syncing a sync folder now (from Joplin's lock files). */
async function checkOthers(s: VState) {
	if (!s.vault?.unlocked) return;
	const others = await otherClients(s.vault, clientId());
	if (JSON.stringify(others) !== JSON.stringify(s.status?.others ?? [])) { (s.status ??= {}).others = others; updateStatus(); }
}

/**
 * This window's name in Joplin's lock files: an ID kept for this VS Code profile, plus this window's process (so two
 * windows on the same notes count as two writers, and neither removes the other's lock). Hex only, as Joplin's.
 */
function clientId(): string {
	let id = context.globalState.get<string>('eliteSyncopations.clientId');
	if (!id) context.globalState.update('eliteSyncopations.clientId', id = crypto.randomBytes(16).toString('hex'));
	return id + process.pid.toString(16).padStart(8, '0');
}

// ---------------------------------------------------------------- Writing

/**
 * Editing needs auto-save after at most 1 s (unless eliteSyncopations.manualSave): VS Code backs up every unsaved editor's
 * text to its Backups folder, unencrypted, once typing pauses; saved into memory first, a note has nothing to back up.
 */
function ensureWritable(uri: vscode.Uri, s: VState) {
	if (!s.vault?.unlocked) throw lockedError(s);
	if (manualSave()) return;
	const c = vscode.workspace.getConfiguration(undefined, { uri, languageId: 'markdown' });
	const mode = c.get<string>('files.autoSave'), delay = c.get<number>('files.autoSaveDelay') ?? 1000;
	const problem = mode !== 'afterDelay' ? `"files.autoSave" is "${mode}"` : delay > 1000 ? `"files.autoSaveDelay" is ${delay} ms` : undefined;
	if (!problem) return;
	const why = `Editing needs auto-save within 1000 ms (${problem}); otherwise VS Code backs up unsaved notes unencrypted.`;
	if (!unsafeWarned) {
		unsafeWarned = true;
		vscode.window.showWarningMessage(why, 'Turn on auto-save here').then(async a => {
			unsafeWarned = false;
			if (a) { await ensureWorkspaceSettings(); vscode.window.showInformationMessage('Auto-save is on. You can edit now.'); }
		});
	}
	throw vscode.FileSystemError.NoPermissions(why);
}
let unsafeWarned = false;
/** A note's size in bytes, remembered per note and text: VS Code asks often, and a long note takes a while to measure (~20 ms for 30 MB). */
const byteSizes = new WeakMap<Note, { text: string; size: number }>();
const byteSize = (n: Note, text: string) => { let c = byteSizes.get(n); if (c?.text !== text) byteSizes.set(n, c = { text, size: Buffer.byteLength(text) }); return c.size; };
const writableAt = (uri: vscode.Uri) => { const s = stateOf(uri); if (!s) throw vscode.FileSystemError.FileNotFound(uri); ensureWritable(uri, s); return s; };

/** Runs write operations on a sync folder under a Joplin sync lock, then updates VS Code's views. */
async function write(s: VState, ops: (v: Vault)=> Promise<unknown>) {
	const v = s.vault!;
	await flushPending(s);
	try {
		await changeVault(s, async () => { try { await withSyncLock(v, clientId(), () => ops(v)); } finally { v.rebuild(); } });
	} catch (e) {
		if (!(e instanceof ConflictError)) { log(s, `could not write: ${(e as Error).message}`, true); throw e; }
		await refresh(s, false);
		log(s, 'nothing done: changed on another device meanwhile');
		vscode.window.showWarningMessage(`"${s.name}" changed on another device meanwhile; nothing was done. Try again.`);
		throw vscode.FileSystemError.Unavailable('Changed on another device meanwhile; try again.');
	}
	log(s, 'saved changes to the sync folder');
	noteSaved(s);
	scheduleCacheSave(s);
}

/** Refreshes the Explorer's marks of one note: at its place and in its tags' folders. */
function markChanged(s: VState, noteId: string) {
	const uris = [noteUri(s, noteId)], tags = s.vault?.lookup(`/${TAGS_DIR}`);
	if (tags?.kind === 'dir') for (const d of tags.children.values()) if (d.kind === 'dir') for (const e of d.children.values()) if (e.kind === 'note' && e.noteId === noteId) uris.push(uriIn(s, `/${TAGS_DIR}/${d.name}/${e.name}`));
	notesChanged.fire(uris.every(Boolean) ? uris as vscode.Uri[] : undefined);
}

/** Writes a note's draft a few seconds after the last change (so a cloud drive's app isn't asked to upload on every keystroke). */
function scheduleWrite(s: VState, noteId: string) {
	const key = `${s.id}:${noteId}`, old = pendingWrites.get(key);
	if (old) clearTimeout(old.timer);
	pendingWrites.set(key, { s, noteId, timer: setTimeout(() => flushNote(s, noteId).catch(() => undefined), WRITE_DELAY) });
	if (!old) { updateStatus(); markChanged(s, noteId); } // its mark: not yet written
}

/**
 * Writes a note's draft (see Vault.drafts); text typed meanwhile stays a draft, written next. If the note changed
 * elsewhere meanwhile, the latest text becomes a Joplin conflict copy. With `rethrow` (manual saving), a failure is thrown.
 */
async function flushNote(s: VState, noteId: string, rethrow = false) {
	const key = `${s.id}:${noteId}`, p = pendingWrites.get(key);
	if (!p) return;
	clearTimeout(p.timer);
	pendingWrites.delete(key);
	markChanged(s, noteId);
	const v = s.vault, n = v?.notes.get(noteId), draft = v?.drafts.get(noteId);
	if (!v?.unlocked || !n || !draft) return;
	const save = () => withSyncLock(v, clientId(), () => updateItem(v, noteId, { body: draft.body }));
	try {
		await save().catch(async c => { // the file changed: if it's still the same version (only its date changed, e.g. a cloud drive's app fetching it again), saved after all
			if (!(c instanceof ConflictError)) throw c;
			await v.load(undefined, new Set([fileOf(noteId)]));
			if (v.written.get(noteId)?.updatedTime !== n.updatedTime) throw c; // (edited elsewhere: a conflicting version, below)
			await save();
		});
		if (v.drafts.get(noteId) === draft) v.drafts.delete(noteId);
		if (v.unlocked) await changeVault(s, () => { v.rebuild(); });
		failing.delete(key);
		log(s, `saved ${ref(n.id)} to the sync folder`);
		noteSaved(s); // (no cache save: the next unlock just reads the few notes written since, which costs less than saving it each time)
	} catch (first) {
		let e = first;
		if (e instanceof ConflictError) try {
			const latest = v.drafts.get(noteId)?.body ?? draft.body; // all of the text, also what was typed meanwhile
			await withSyncLock(v, clientId(), () => saveConflictCopy(v, n, latest));
			clearTimeout(pendingWrites.get(key)?.timer);
			pendingWrites.delete(key);
			v.drafts.delete(noteId);
			await refresh(s, false); // shows the other device's version
			log(s, `${ref(n.id)} also changed elsewhere: yours kept as a conflicting version`);
			noteSaved(s);
			vscode.window.showWarningMessage(`"${n.title}" also changed on another device. Its version is now the note; yours is in ${CONFLICTS_DIR}.`);
			return;
		} catch (copyFailed) { e = copyFailed; } // (tried again, like any failed write)
		log(s, `could not save ${ref(n.id)}: ${(e as Error).message}`, true);
		scheduleWrite(s, noteId); // tried again in a few seconds
		scheduleCacheSave(s); // (the encrypted cache keeps unsaved edits too, in case VS Code closes first)
		if (rethrow) throw vscode.FileSystemError.Unavailable(`Could not save "${n.title}": ${(e as Error).message}`);
		if (!failing.has(key)) vscode.window.showErrorMessage(`Could not save "${n.title}": ${(e as Error).message.replace(/([^.?!])$/, '$1.')} Retrying soon.`);
		failing.add(key); // (said once until it works; every try is in the log)
	}
}

const failing = new Set<string>(); // notes whose last write failed

async function flushPending(s?: VState) {
	for (const p of [...pendingWrites.values()]) if (!s || p.s === s) await flushNote(p.s, p.noteId);
}

// ---------------------------------------------------------------- The file system: notes as files, notebooks as folders

const tagAt = (v: Vault, dirPath: string) => { const e = inTags(dirPath) ? v.lookup(dirPath) : undefined; return e?.kind === 'dir' ? e.tagId : undefined; };
/** The notebook a folder stands for: '' for the top level, a folder id, or undefined if notes can't go there. */
const notebookAt = (v: Vault, dirPath: string) => { if (dirPath === '/' || dirPath === '') return ''; const e = v.lookup(dirPath); return e?.kind === 'dir' ? e.folderId : undefined; };

/** Where a new note goes when none was given: the active note's notebook, else the last one used, else the first. */
function currentNotebook(s: VState): string | undefined {
	const v = s.vault!, active = vscode.window.activeTextEditor?.document.uri;
	const usable = (p?: string) => { const id = p && !outside(p) ? notebookAt(v, p) : undefined; return id && !v.folders.get(id)?.deletedTime ? id : undefined; };
	const root = v.lookup('/') as DirEntry;
	return (active?.authority === s.id ? usable(parentPath(active.path)) : undefined) ?? usable(s.lastNotebook)
		?? [...root.children.values()].map(c => (c.kind === 'dir' ? usable(`/${c.name}`) : undefined)).find(Boolean);
}

// A note made at another path than the one asked for (".md" added, another notebook, a title taken): the editor opened
// on the asked-for path is replaced by one on the note; meanwhile that path shows the note too. Notes opened from Tags
// also open at their own place, so a note never has two editors.
const redirects = new Map<string, { to: vscode.Uri; until: number }>();
const aliasOf = (uri: vscode.Uri) => { const r = redirects.get(uri.toString()); return r && r.until > Date.now() ? r.to : undefined; };
function redirectOf(uri: vscode.Uri): vscode.Uri | undefined {
	const alias = aliasOf(uri);
	if (alias) return alias;
	const s = inTags(uri.path) ? stateOf(uri) : undefined, e = s?.vault?.unlocked ? s.vault.lookup(uri.path) : undefined;
	return e?.kind === 'note' ? noteUri(s!, e.noteId) : undefined;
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
function closeTabs(match: (uri: vscode.Uri)=> boolean, previews = false) {
	const tabs = vscode.window.tabGroups.all.flatMap(g => g.tabs).filter(t => (t.input instanceof vscode.TabInputText && match(t.input.uri))
		|| (t.input instanceof vscode.TabInputTextDiff && (match(t.input.original) || match(t.input.modified)))
		|| (previews && t.input instanceof vscode.TabInputWebview && /markdown\.preview/i.test(t.input.viewType)));
	if (tabs.length) return vscode.window.tabGroups.close(tabs, true).then(undefined, () => undefined);
}

export class JoplinFs implements vscode.FileSystemProvider {
	public onDidChangeFile = fileChanges.event;
	/**
	 * The date last reported for each open note. While a note has unsaved changes it keeps that date: the date also
	 * encodes the note's place in its notebook, which moves when other notes change, and VS Code would then refuse to save it.
	 */
	private reported = new Map<string, number>();

	private entry(uri: vscode.Uri): { s: VState; e: DirEntry | NoteEntry } {
		const s = stateOf(uri);
		if (!s) throw vscode.FileSystemError.FileNotFound(uri);
		if (!s.vault?.unlocked) {
			if (uri.path === LOCKED_PATH) return { s, e: { kind: 'note', name: LOCKED_NAME, noteId: '' } };
			if (uri.path === '/' || uri.path === '') return { s, e: { kind: 'dir', name: '', children: new Map([[LOCKED_NAME, { kind: 'note', name: LOCKED_NAME, noteId: '' }]]) } };
			throw lockedError(s);
		}
		const e = s.vault.lookup(uri.path) ?? s.vault.lookup(aliasOf(uri)?.path ?? '\0');
		if (!e) throw vscode.FileSystemError.FileNotFound(uri);
		return { s, e };
	}

	/**
	 * A note asked for while its sync folder is still being unlocked (tabs restored as VS Code starts, before the unlock
	 * as it opens, or during any unlock under way): answered once that's done, not with an error. Otherwise undefined: it
	 * never starts an unlock itself (after locking, VS Code may still ask about a note: it gets "locked").
	 */
	private waited<T>(uri: vscode.Uri, again: ()=> T | Thenable<T>): Thenable<T> | undefined {
		const s = stateOf(uri), wait = s && !s.vault?.unlocked && ![LOCKED_PATH, '/', ''].includes(uri.path) ? s.unlocking ?? startupUnlock : undefined;
		return wait?.then(again, again);
	}

	public stat(uri: vscode.Uri): vscode.FileStat | Thenable<vscode.FileStat> {
		const later = this.waited(uri, () => this.stat(uri));
		if (later) return later;
		const a = attachmentAt(uri), page = infoPage(uri);
		if (page !== undefined) return { type: vscode.FileType.File, ctime: 0, mtime: 0, size: Buffer.byteLength(page), permissions: vscode.FilePermission.Readonly };
		if (a) return { type: vscode.FileType.File, ctime: 0, mtime: 0, size: a.res.size, permissions: vscode.FilePermission.Readonly };
		const { s, e } = this.entry(uri), v = s.vault;
		if (!v?.unlocked) { this.reported.clear(); return e.kind === 'dir' ? { type: vscode.FileType.Directory, ctime: 0, mtime: 0, size: 0 } : { type: vscode.FileType.File, ctime: 0, mtime: 0, size: LOCKED_TEXT.length, permissions: vscode.FilePermission.Readonly }; }
		let mtime = v.mtimeOf(e);
		if (e.kind === 'dir') return { type: vscode.FileType.Directory, ctime: 0, mtime, size: 0, permissions: inTrash(uri.path) ? vscode.FilePermission.Readonly : undefined };
		const key = uri.toString(), doc = vscode.workspace.textDocuments.find(d => d.uri.toString() === key), last = this.reported.get(key);
		if (doc?.isDirty && last !== undefined) mtime = last; else if (doc) this.reported.set(key, mtime); else this.reported.delete(key);
		const n = v.notes.get(e.noteId)!;
		return { type: vscode.FileType.File, ctime: n.createdTime, mtime, size: byteSize(n, v.noteText(n)), permissions: inTrash(uri.path) || n.locked ? vscode.FilePermission.Readonly : undefined };
	}

	public readDirectory(uri: vscode.Uri): [string, vscode.FileType][] | Thenable<[string, vscode.FileType][]> {
		const later = this.waited(uri, () => this.readDirectory(uri));
		if (later) return later;
		const { e } = this.entry(uri);
		if (e.kind !== 'dir') throw vscode.FileSystemError.FileNotADirectory(uri);
		return [...e.children.values()].filter(c => !c.hidden).map(c => [c.name, c.kind === 'dir' ? vscode.FileType.Directory : vscode.FileType.File]);
	}

	public readFile(uri: vscode.Uri): Uint8Array | Thenable<Uint8Array> {
		const later = this.waited(uri, () => this.readFile(uri));
		if (later) return later;
		const a = attachmentAt(uri), page = infoPage(uri);
		if (page !== undefined) return Buffer.from(page, 'utf8');
		if (a) return a.v.resourceData(a.res.id); // decrypted in memory, for VS Code's own viewers
		touch();
		const { s, e } = this.entry(uri);
		if (e.kind !== 'note') throw vscode.FileSystemError.FileIsADirectory(uri);
		if (!s.vault?.unlocked) { unlock(s).catch(() => undefined); return Buffer.from(LOCKED_TEXT); }
		return Buffer.from(s.vault.noteText(s.vault.notes.get(e.noteId)!), 'utf8');
	}

	public watch(): vscode.Disposable { return new vscode.Disposable(() => undefined); }

	public async writeFile(uri: vscode.Uri, content: Uint8Array, opts: { create: boolean; overwrite: boolean }) {
		touch();
		const s = writableAt(uri), v = s.vault!, text = Buffer.from(content.buffer, content.byteOffset, content.byteLength).toString('utf8'); // (decoded where it is: no copy of a long note's bytes)
		const e = v.lookup(uri.path) ?? v.lookup(aliasOf(uri)?.path ?? '\0');
		if (e) {
			if (e.kind === 'dir') throw vscode.FileSystemError.FileIsADirectory(uri);
			if (!opts.overwrite) throw vscode.FileSystemError.FileExists(uri);
			if (inTrash(uri.path)) throw vscode.FileSystemError.NoPermissions('Notes in the Trash can\'t be edited; restore it first.');
			const n = v.notes.get(e.noteId)!;
			if (n.locked) throw vscode.FileSystemError.NoPermissions('Locked with its own password: edit it in Joplin.');
			if (text !== n.body) { v.setDraft(n.id, text); panel?.refreshSoon(); scheduleWrite(s, n.id); } // no other file changed
			if (manualSave()) await flushNote(s, n.id, true); // Ctrl+S writes the encrypted note now
			return;
		}
		if (!opts.create) throw vscode.FileSystemError.FileNotFound(uri);
		if (content.includes(0) || !isUtf8(content)) throw vscode.FileSystemError.NoPermissions('Not a note: drop or paste files into a note, or use "Attach File…", to attach them.'); // (binary: e.g. another extension copying an image here)
		// A new note: ".md" added if missing; made outside a notebook, it goes into the current notebook (or a new "Main");
		// made in a tag's folder, it gets that tag.
		const name = isNoteName(baseName(uri.path)) ? baseName(uri.path) : `${baseName(uri.path)}.md`, dir = parentPath(uri.path);
		const inNotebook = outside(dir) ? undefined : notebookAt(v, dir), tagId = tagAt(v, dir), tag = tagId && v.tags.get(tagId)?.title;
		let id = '';
		await write(s, async w => {
			const folderId = inNotebook || currentNotebook(s) || (await createFolder(w, '', 'Main')).id;
			id = (await createNote(w, folderId, noteTitleOf(name), text, { html: /\.html$/i.test(name) })).id;
			if (tag) await setNoteTags(w, id, [tag]);
		});
		const real = noteUri(s, id);
		if (real && real.path !== uri.path) redirect(uri, real);
	}

	public async createDirectory(uri: vscode.Uri) {
		const s = writableAt(uri), v = s.vault!, dir = parentPath(uri.path), parentId = notebookAt(v, dir);
		if (v.lookup(uri.path)) throw vscode.FileSystemError.FileExists(uri);
		if (inTags(dir)) { // a new folder in Tags is a new tag
			if (dir !== `/${TAGS_DIR}`) throw vscode.FileSystemError.NoPermissions('Tags can’t be inside other tags.');
			await write(s, w => createTag(w, baseName(uri.path)));
			return;
		}
		if (parentId === undefined || outside(dir)) throw vscode.FileSystemError.NoPermissions('Notebooks go at the top level or inside another notebook.');
		await write(s, w => createFolder(w, parentId, baseName(uri.path)));
	}

	/** Deleting moves to Joplin's trash; in the Trash, deletes for good; in Tags, removes the tag (from a note, or altogether). */
	/** VS Code's own Delete comes here without its confirmation (see workspaceSettings): what can't be undone is confirmed here. */
	public async delete(uri: vscode.Uri) {
		const s = writableAt(uri), v = s.vault!, e = v.lookup(uri.path);
		if (!e) throw vscode.FileSystemError.FileNotFound(uri);
		const [ask, yes] = uri.path === `/${TRASH_DIR}` ? [`Delete the ${(e as DirEntry).children.size} item(s) in the Trash from every device, for good?`, 'Empty Trash']
			: inTrash(uri.path) ? [`Delete "${e.name}"${e.kind === 'dir' ? ' and its contents' : ''} from every device, for good?`, 'Delete for Good']
				: e.kind === 'dir' && e.tagId ? [`Delete the tag "${e.name}"? It's removed from every note.`, 'Delete Tag'] : []; // (anything else goes to the Trash, from where it can be restored)
		if (ask && !(await confirm(ask, yes!))) throw vscode.FileSystemError.Unavailable('Not deleted.');
		if (inTags(uri.path)) {
			const tagId = tagAt(v, parentPath(uri.path));
			if (e.kind === 'dir' && e.tagId) return write(s, w => deleteTag(w, e.tagId!));
			if (e.kind === 'note' && tagId) return write(s, w => setNoteTags(w, e.noteId, v.tagsOfNote(e.noteId).filter(t => t.id !== tagId).map(t => t.title)));
		}
		const id = e.kind === 'note' ? e.noteId : e.folderId;
		if (!id && uri.path === `/${TRASH_DIR}`) return emptyTrash(s);
		if (!id) throw vscode.FileSystemError.NoPermissions('This folder can\'t be deleted.');
		await write(s, w => (inTrash(uri.path) ? deletePermanently(w, id) : trash(w, id)));
	}

	/** Renames and moves; into or out of the Trash deletes or restores; out of Conflicts makes an ordinary note; see renameInTags. */
	public async rename(from: vscode.Uri, to: vscode.Uri, opts: { overwrite: boolean }) {
		const s = stateOf(from);
		if (!s || stateOf(to) !== s) throw vscode.FileSystemError.NoPermissions('Notes can only move within their sync folder.');
		ensureWritable(from, s);
		await flushPending(s);
		const v = s.vault!, src = v.lookup(from.path), fromDir = parentPath(from.path), toDir = parentPath(to.path), newName = baseName(to.path);
		if (!src) throw vscode.FileSystemError.FileNotFound(from);
		if (v.lookup(to.path) && from.path !== to.path) throw opts.overwrite ? vscode.FileSystemError.NoPermissions('Choose a name that isn\'t taken.') : vscode.FileSystemError.FileExists(to);
		if (src.kind === 'note' && !isNoteName(newName)) throw vscode.FileSystemError.NoPermissions('Note names end in .md or .html.');
		if (inTags(from.path) || inTags(toDir)) return renameInTags(s, src, from, to);
		const id = src.kind === 'note' ? src.noteId : src.folderId;
		if (!id) throw vscode.FileSystemError.NoPermissions('This folder can\'t be renamed or moved.');
		if (inConflicts(toDir) && !inConflicts(fromDir)) throw vscode.FileSystemError.NoPermissions(`Notes can't be moved into ${CONFLICTS_DIR}.`);
		if (inTrash(toDir) && !inTrash(fromDir)) {
			if (toDir !== `/${TRASH_DIR}`) throw vscode.FileSystemError.NoPermissions('Move it onto the Trash itself.');
			return write(s, w => trash(w, id));
		}
		const newParent = notebookAt(v, toDir);
		if (newParent === undefined || (src.kind === 'note' && newParent === '')) throw vscode.FileSystemError.NoPermissions(src.kind === 'note' ? 'Notes go inside a notebook.' : 'Notebooks go at the top level or inside another notebook.');
		if (src.kind === 'dir' && `${to.path}/`.startsWith(`${from.path}/`)) throw vscode.FileSystemError.NoPermissions('A notebook can\'t be moved into itself.');
		const oldParent = src.kind === 'note' ? v.notes.get(id)!.parentId : v.folders.get(id)!.parentId;
		const changes: NoteChanges = {
			...(newParent !== oldParent || inTrash(fromDir) ? { parentId: newParent } : {}),
			...(baseName(from.path) !== newName ? { title: src.kind === 'note' ? noteTitleOf(newName) : newName } : {}),
			...(src.kind === 'note' && inConflicts(fromDir) ? { notConflict: true } : {}),
		};
		await write(s, async w => {
			if (inTrash(fromDir)) await restore(w, id, newParent);
			if (changes.title !== undefined || changes.notConflict || (changes.parentId !== undefined && !inTrash(fromDir))) await updateItem(w, id, changes);
		});
	}
}

/**
 * In Tags: renaming a tag's folder renames the tag; a note dropped on a tag's folder gets that tag (moved from another
 * tag's folder, it loses that one); dragged out into a notebook, it moves there; renamed in place, the note is renamed.
 */
async function renameInTags(s: VState, src: DirEntry | NoteEntry, from: vscode.Uri, to: vscode.Uri) {
	const v = s.vault!, fromDir = parentPath(from.path), toDir = parentPath(to.path), newName = baseName(to.path);
	if (src.kind === 'dir') {
		const tagId = src.tagId;
		if (!tagId || fromDir !== toDir) throw vscode.FileSystemError.NoPermissions(tagId ? 'A tag\'s folder can only be renamed.' : 'Notebooks can\'t go into Tags.');
		if ([...v.tags.values()].some(t => t.id !== tagId && t.title.toLowerCase() === newName.toLowerCase())) throw vscode.FileSystemError.NoPermissions(`There is already a tag "${newName}".`);
		return write(s, w => updateItem(w, tagId, { title: newName }));
	}
	const noteId = src.noteId, toTag = tagAt(v, toDir);
	if (fromDir === toDir) return write(s, w => updateItem(w, noteId, { title: noteTitleOf(newName) }));
	if (inTags(toDir)) {
		if (!toTag) throw vscode.FileSystemError.NoPermissions('Drop the note on a tag\'s folder.');
		if (inTrash(fromDir)) throw vscode.FileSystemError.NoPermissions('Restore the note first.');
		const fromTag = tagAt(v, fromDir), title = v.tags.get(toTag)!.title; // (read now: the write may wait for others, after which the tag could be gone)
		return write(s, w => setNoteTags(w, noteId, [...v.tagsOfNote(noteId).filter(t => t.id !== fromTag).map(t => t.title), title]));
	}
	const folderId = outside(toDir) ? undefined : notebookAt(v, toDir);
	if (!folderId) throw vscode.FileSystemError.NoPermissions('From Tags, move a note into a notebook or onto another tag.');
	await write(s, w => updateItem(w, noteId, { parentId: folderId }));
}

async function emptyTrash(s: VState) {
	const trash = s.vault?.lookup(`/${TRASH_DIR}`);
	if (trash?.kind === 'dir') await write(s, w => deletePermanently(w, ...[...trash.children.values()].map(c => (c.kind === 'note' ? c.noteId : c.folderId)!).filter(Boolean))); // (all at once: several written at a time)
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
	if (c === undefined) attachmentCounts.set(n, c = new Set([...n.body.matchAll(/:\/([0-9a-f]{32})/g)].map(m => m[1]).filter(id => v.resources.has(id))).size);
	return c;
}

/**
 * Badges (right of the name) and tooltips on the Explorer's items: a note not yet written (●), a to-do's box, 🔒 for
 * notes locked in Joplin, a conflicting version's kind, a note's tags and dates, a tag's number of notes, a notebook's emoji.
 */
export class JoplinDecorations implements vscode.FileDecorationProvider {
	public onDidChangeFileDecorations = notesChanged.event as vscode.Event<vscode.Uri[] | undefined>;
	public provideFileDecoration(uri: vscode.Uri): vscode.FileDecoration | undefined {
		const s = uri.scheme === SCHEME ? stateOf(uri) : undefined, v = s?.vault?.unlocked ? s.vault : undefined, e = v?.lookup(uri.path);
		if (!v || !e) return undefined;
		if (e.kind === 'dir' && e.tagId) { const n = v.notesOfTag(e.tagId).length; return { badge: n > 99 ? '99' : String(n), tooltip: `${n} note${n === 1 ? '' : 's'} with this tag` }; }
		if (e.kind === 'dir') {
			const icon = folderIcon(v, e.folderId);
			return icon?.emoji && icon.type !== 2 && icon.type !== 3 && [...(graphemes ??= new Intl.Segmenter(undefined, { granularity: 'grapheme' })).segment(icon.emoji)].length === 1 ? { badge: icon.emoji, tooltip: `Notebook icon ${icon.emoji}` } : undefined;
		}
		const n = v.notes.get(e.noteId);
		if (!n) return undefined;
		const pending = pendingWrites.has(`${s!.id}:${n.id}`), tags = v.tagsOfNote(n.id).map(t => t.title).sort(), o = n.isConflict ? original(v, n) : undefined;
		const conflict = !n.isConflict ? undefined : !o ? { badge: '✕', text: v.notes.has(n.conflictOriginalId) ? 'note in the Trash' : 'note deleted for good' }
			: o.body === n.body ? { badge: '=', text: 'same as the current version' }
				: { badge: '≠', text: 'differs from the current version' };
		const tooltip = [pending && 'Not yet saved', conflict && `Conflicting version: ${conflict.text}`, n.isTodo && (n.todoCompleted ? 'To-do: done' : 'To-do'),
			n.isTodo && n.todoDue && `${!n.todoCompleted && n.todoDue < Date.now() ? 'Overdue since' : 'Due'} ${new Date(n.todoDue).toLocaleString()}`, n.locked && 'Locked in Joplin', v.pinned.has(n.id) && 'Pinned', attachmentCount(v, n) && `${CLIP} ${attachmentCount(v, n)} attachment${attachmentCount(v, n) === 1 ? '' : 's'}`,
			tags.length && `Tags: ${tags.join(', ')}`, `Created ${new Date(n.createdTime).toLocaleString()}`, `Updated ${new Date(n.updatedTime).toLocaleString()}`].filter(Boolean).join(' · ');
		const badge = pending ? '●' : conflict?.badge ?? (n.locked ? '🔒' : n.isTodo ? (n.todoCompleted ? '✓' : '☐') : v.pinned.has(n.id) ? PIN : attachmentCount(v, n) ? CLIP : undefined);
		const overdue = n.isTodo && !n.todoCompleted && n.todoDue && n.todoDue < Date.now();
		return { badge, tooltip, color: pending ? new vscode.ThemeColor('gitDecoration.modifiedResourceForeground') : overdue ? new vscode.ThemeColor('list.errorForeground') : undefined };
	}
}

/** Status bar: the tags of the note in the active editor; click to edit them. */
function updateTagStatus() {
	const uri = vscode.window.activeTextEditor?.document.uri, s = uri?.scheme === SCHEME ? stateOf(uri) : undefined;
	const e = s?.vault?.unlocked ? s.vault.lookup(uri!.path) : undefined;
	if (!tagStatus || e?.kind !== 'note') { if (tagStatus) { tagStatus.text = ''; tagStatus.hide(); } return; } // (no tag names kept once locked)
	const tags = s!.vault!.tagsOfNote(e.noteId).map(t => t.title).sort();
	Object.assign(tagStatus, { text: `$(tag) ${tags.length ? tags.join(', ') : 'No tags'}`, tooltip: 'Tags of this note: click to edit', command: 'eliteSyncopations.editTags' }).show();
}

// ---------------------------------------------------------------- The Elite Syncopations (Joplin Sync) section: sync folders, search, commands

type PanelNode = { kind: 'vault'; s: VState } | { kind: 'search' } | { kind: 'action'; label: string; icon: string; command: string; args?: unknown[] }
	| { kind: 'group'; id: string; label: string; icon: string; items: PanelNode[]; open: boolean; description?: string; tooltip?: string }
	| { kind: 'note'; s: VState; r: NoteResult } | { kind: 'match'; s: VState; r: NoteResult; m: LineMatch };
const act = (label: string, icon: string, command: string, args?: unknown[]): PanelNode => ({ kind: 'action', label, icon, command: command.includes('.') ? command : `eliteSyncopations.${command}`, args });
const group = (id: string, label: string, icon: string, items: PanelNode[], more: Partial<{ open: boolean; description: string; tooltip: string }> = {}): PanelNode => ({ kind: 'group', id, label, icon, items, open: true, ...more });
let nativeSearchOn = false;

export class Panel implements vscode.TreeDataProvider<PanelNode> {
	private changes = new vscode.EventEmitter<void>();
	public onDidChangeTreeData = this.changes.event;
	public query = '';
	public options: SearchOptions = { caseSensitive: false, wholeWord: false, regex: false, includeTrash: false };
	private results: { s: VState; r: NoteResult }[] = [];
	private summary = '';
	private timer?: NodeJS.Timeout;

	public run(query: string, options: SearchOptions) { this.query = query; this.options = options; this.search(); }
	private pending?: NodeJS.Timeout;
	public update() { this.pending ??= setTimeout(() => { this.pending = undefined; this.changes.fire(); }, 30); } // several changes at once: drawn once

	/** Searches again after changes, at most once a second; at once if asked (when locking). */
	public refreshSoon(now = false) {
		if (!this.query) return;
		clearTimeout(this.timer);
		if (now) this.search(); else this.timer = setTimeout(() => this.search(), 1000);
	}

	private runs = 0;
	private async search() {
		const open = unlockedStates(), run = ++this.runs, results: typeof this.results = [];
		this.results = this.results.filter(x => x.s.vault?.unlocked); // a locked folder's results go at once, not after the search
		this.changes.fire();
		let total = 0, truncated = false, error: string | undefined;
		if (this.query) for (const s of open) {
			const f = this.options.regex ? { text: this.query } : parseFilters(this.query, s.vault!); // (a regular expression is taken as it is)
			const r = await searchNotes(s.vault!, f.text, this.options, { include: f.test });
			if (run !== this.runs) return; // a newer search started meanwhile
			if (!s.vault?.unlocked) continue; // locked meanwhile: none of its notes shown
			error ??= r.error; total += r.total; truncated ||= r.truncated;
			for (const nr of r.notes) results.push({ s, r: nr });
		}
		this.results = results;
		const o = this.options, locked = states.size - open.length;
		const flags = [o.caseSensitive && 'case', o.wholeWord && 'word', o.regex && 'regex', o.includeTrash && 'trash'].filter(Boolean).join(', ');
		this.summary = error ?? `${total} in ${this.results.length} notes${flags ? ` (${flags})` : ''}${truncated ? ', partial' : ''}${locked ? `, ${locked} locked` : ''}`;
		this.changes.fire();
	}

	public getChildren(el?: PanelNode): PanelNode[] {
		if (!el) { // Search and Settings first, then most used; rarely used under Tools
			const t = target(), n = t?.e.kind === 'note' && !inTrash(t.uri.path) ? t.v.notes.get(t.id) : undefined; // the note in the active editor
			const tags = n && t!.v.tagsOfNote(n.id).map(x => x.title).sort().join(', '), links = n ? backlinks(t!.v, n.id) : [];
			return [{ kind: 'search' }, act('Settings', 'gear', 'workbench.action.openSettings', ['@ext:AvivYaish.elite-syncopations']), group('folders', 'Sync Folders', 'repo', [...[...states.values()].map(s => ({ kind: 'vault', s }) as PanelNode),
				act('Add Sync Folder…', 'add', 'addSyncFolder'), act('New Empty Vault…', 'database', 'createVault'), act('Passkeys and Unlocking…', 'key', 'managePasskeys'), act('Log', 'output', 'showLog')]),
			...(n ? [group('current', 'Current Note', 'note', [act(n.isTodo ? (n.todoCompleted ? 'Mark as Not Done' : 'Mark as Done') : 'Make a To-do', 'check', 'toggleTodo'),
				...(n.isTodo ? [act(n.todoDue ? `Due ${new Date(n.todoDue).toLocaleString()}…` : 'Set Due Date…', 'calendar', 'setDueDate')] : []),
				act(t!.v.pinned.has(n.id) ? 'Unpin' : 'Pin to Top', 'pinned', 'togglePin'), act('Edit Tags…', 'tag', 'editTags'), act('Attach File…', 'file-add', 'attachFile'), act('History…', 'history', 'showHistory'), act('Info', 'info', 'showInfo', [t!.uri]), act('Copy Link', 'link', 'copyLink'), act('Export…', 'export', 'exportMarkdown', [t!.uri]),
				...(sortOptions().notesField === 'custom' || t!.v.pinned.has(n.id) ? [act('Move Up', 'arrow-up', 'moveUp'), act('Move Down', 'arrow-down', 'moveDown')] : []),
				...(links.length ? [group('links', `Linked from ${links.length} note${links.length === 1 ? '' : 's'}`, 'references', links.map(x => act(x.title || 'Untitled', 'note', 'vscode.open', [noteUri(t!.s, x.id)])), { open: false })] : []),
				act('Move to Notebook…', 'arrow-right', 'moveItem'), act('Rename…', 'edit', 'renameItem'), act('Move to Trash', 'trash', 'trashItem')],
			{ description: n.title, tooltip: tags ? `Tags: ${tags}` : 'No tags' })] : []),
			group('new', 'New', 'add', [act('Note…', 'new-file', 'newNote'), act('To-do…', 'checklist', 'newTodo'), act('Notebook…', 'new-folder', 'newNotebook')]),
			group('tools', 'Tools', 'tools', [act('Import Markdown…', 'cloud-download', 'importMarkdown'), act('Export as Markdown…', 'export', 'exportMarkdown'), act('Delete Unused Attachments…', 'clear-all', 'cleanAttachments'),
				act('Restore Deleted Attachments…', 'history', 'restoreAttachments'), ...(nativeSearchOn ? [] : [act('Let VS Code Search Notes…', 'search-fuzzy', 'enableNativeSearch')])], { open: false, description: 'import, export, attachments' })];
		}
		if (el.kind === 'group') return el.items;
		if (el.kind === 'search') return this.results.map(f => ({ kind: 'note', ...f }));
		return el.kind === 'note' ? el.r.matches.map(m => ({ kind: 'match', s: el.s, r: el.r, m })) : [];
	}

	public getTreeItem(el: PanelNode): vscode.TreeItem {
		const None = vscode.TreeItemCollapsibleState.None, Expanded = vscode.TreeItemCollapsibleState.Expanded, icon = (i: string) => new vscode.ThemeIcon(i);
		if (el.kind === 'vault') {
			const open = !!el.s.vault?.unlocked;
			return Object.assign(new vscode.TreeItem(el.s.name, None), { description: statusLine(el.s), iconPath: icon(open ? 'unlock' : 'lock'), contextValue: open ? 'vault.open' : 'vault.locked',
				tooltip: new vscode.MarkdownString(`${details(el.s)}\n\n${md(el.s.folder)}`), command: { title: '', command: open ? 'eliteSyncopations.showLog' : 'eliteSyncopations.unlockFolder', arguments: [el.s.id] } });
		}
		if (el.kind === 'search') {
			return Object.assign(new vscode.TreeItem(this.query ? `“${this.query}”` : 'Search…', this.results.length ? Expanded : None),
				{ id: `search:${this.query}`, description: this.query ? this.summary : 'titles and text', iconPath: icon('search'), contextValue: this.query ? 'search.done' : 'search', command: { title: '', command: 'eliteSyncopations.searchAll' } });
		}
		if (el.kind === 'group') {
			return Object.assign(new vscode.TreeItem(el.label, el.open ? Expanded : vscode.TreeItemCollapsibleState.Collapsed), { id: el.id, description: el.description, iconPath: icon(el.icon), tooltip: el.tooltip });
		}
		if (el.kind === 'action') return Object.assign(new vscode.TreeItem(el.label, None), { iconPath: icon(el.icon), command: { title: '', command: el.command, arguments: el.args } });
		const { s, r } = el, uri = noteUri(s, r.note.id);
		if (el.kind === 'note') {
			const p = s.vault?.notePaths.get(r.note.id) || '';
			return Object.assign(new vscode.TreeItem(r.note.title || 'Untitled', r.matches.length ? Expanded : None), { description: `${r.matches.length || ''}  ${p.substring(1, p.lastIndexOf('/'))}`.trim(),
				resourceUri: uri, id: `s:${s.id}:${r.note.id}`, command: uri && { command: 'vscode.open', title: '', arguments: [uri] } });
		}
		const { m } = el, text = m.text.trim(), lead = m.text.length - m.text.trimStart().length, prefix = m.textOffset > 0 || lead > 0 ? '…' : '';
		const hs = m.start - m.textOffset - lead + prefix.length;
		return Object.assign(new vscode.TreeItem({ label: prefix + text, highlights: [[Math.max(prefix.length, hs), Math.min(prefix.length + text.length, hs + m.end - m.start)]] }), {
			description: `line ${m.line + 1}`, id: `s:${s.id}:${r.note.id}:${m.line}:${m.start}`,
			command: uri && { command: 'vscode.open', title: '', arguments: [uri, { selection: new vscode.Range(m.line, m.start, m.line, m.end), preview: true }] } });
	}
}

async function ensureSomeUnlocked() {
	if (!unlockedStates().length) await unlockCommand();
	return unlockedStates().length > 0;
}

/** Search: a search box with VS Code's toggles; results in the extension's section. */
async function searchAll() {
	touch();
	if (!cfg().get<boolean>('showSection', true)) return quickSearch(); // its results would go to the hidden section
	if (!(await ensureSomeUnlocked())) return;
	const tree = panel!, o = { ...tree.options }, input = vscode.window.createInputBox(), ed = vscode.window.activeTextEditor;
	const toggles: [keyof SearchOptions, string, string][] = [['caseSensitive', 'case-sensitive', 'Match Case'], ['wholeWord', 'whole-word', 'Match Whole Word'], ['regex', 'regex', 'Use Regular Expression'], ['includeTrash', 'trash', 'Include the Trash']];
	const show = () => {
		input.buttons = toggles.map(([key, icon, name]) => ({ iconPath: new vscode.ThemeIcon(icon), tooltip: `${name}: ${o[key] ? 'on' : 'off'}`, key }));
		input.prompt = toggles.filter(([k]) => o[k]).map(([, , n]) => n).join(' · ') || undefined;
	};
	Object.assign(input, { title: 'Search in all Joplin notes', placeholder: 'Text, or Joplin filters: tag:work notebook:books type:todo due:day+0 -tag:done …',
		value: ed?.document.uri.scheme === SCHEME && !ed.selection.isEmpty ? ed.document.getText(ed.selection).split('\n')[0] : tree.query });
	show();
	input.onDidTriggerButton(b => { const k = (b as unknown as { key: keyof SearchOptions }).key; o[k] = !o[k]; show(); });
	input.onDidAccept(() => { input.hide(); tree.run(input.value, o); vscode.commands.executeCommand('eliteSyncopations.panel.focus'); });
	input.show();
}

/** Go to Note: type words (all must match a note's title or text), pick a note. */
async function quickSearch() {
	touch();
	if (!(await ensureSomeUnlocked())) return;
	type Item = vscode.QuickPickItem & { s: VState; noteId: string; line: number };
	const qp = vscode.window.createQuickPick<Item>();
	Object.assign(qp, { placeholder: 'Words in the title or text, or filters such as tag:work notebook:books', matchOnDescription: true, matchOnDetail: true });
	const all = unlockedStates().flatMap(s => [...s.vault!.notes.values()].filter(x => !x.deletedTime).sort(s.vault!.compareNotes).map(n => ({ s, n }))); // sorted once, not per keystroke
	const run = (query: string) => {
		const filters = new Map(unlockedStates().map(s => [s, parseFilters(query, s.vault!)])), res = wordRegexes(filters.values().next().value?.text ?? query), items: Item[] = [];
		for (const { s, n } of all) {
			if (filters.get(s)?.test && !filters.get(s)!.test!(n)) continue;
			if (items.length >= 300) continue;
			const at = res.map(r => n.body.search(r)); // (each word looked for once in the text, also for where it is)
			if (!res.every((r, k) => at[k] >= 0 || r.test(n.title))) continue;
			const first = Math.min(...at.filter(i => i >= 0));
			let line = 0; // (counted in place: not the text before it split into lines, a million of them in a long note, at each keystroke)
			for (let i = Number.isFinite(first) ? n.body.indexOf('\n') : -1; i >= 0 && i < first; i = n.body.indexOf('\n', i + 1)) line++;
			const found = Number.isFinite(first), ls = found ? n.body.lastIndexOf('\n', first - 1) + 1 : 0, le = found ? n.body.indexOf('\n', first) : 0;
			const p = s.vault!.notePaths.get(n.id) || '';
			items.push({ label: n.title || 'Untitled', description: `${states.size > 1 ? `${s.name}: ` : ''}${p.substring(1, p.lastIndexOf('/'))}`, alwaysShow: true, s, noteId: n.id,
				detail: found ? n.body.substring(ls, le === -1 ? undefined : le).trim().substring(0, 160) : '', line });
		}
		qp.items = items;
	};
	qp.onDidChangeValue(run);
	qp.onDidAccept(() => {
		const sel = qp.selectedItems[0], uri = sel && noteUri(sel.s, sel.noteId);
		qp.hide();
		if (uri) vscode.window.showTextDocument(uri, { selection: new vscode.Range(sel.line, 0, sel.line, 0), preview: false });
	});
	run('');
	qp.show();
}

// VS Code's Search view and Quick Open, through its "proposed" search APIs (allowed only for extensions named in its
// runtime arguments, argv.json). VS Code calls them once per workspace folder, i.e. per sync folder.
/* eslint-disable @typescript-eslint/no-explicit-any */
export const nativeSearch = {
	async provideTextSearchResults(query: any, options: any, progress: vscode.Progress<any>, token: vscode.CancellationToken) {
		const s = options.folder && stateOf(options.folder), v = s?.vault;
		if (!v?.unlocked) return { limitHit: false, message: { text: `${s ? `"${s.name}"` : 'This vault'} is locked.`, type: 2 } };
		touch();
		const [includes, excludes] = [options.includes, options.excludes].map((g: string[] = []) => g.map(globMatcher)), max = options.maxResults || 20000;
		const r = await searchNotes(v, query.pattern, { caseSensitive: !!query.isCaseSensitive, wholeWord: !!query.isWordMatch, regex: !!query.isRegExp, includeTrash: true }, {
			maxMatches: max + 1, cancelled: () => token.isCancellationRequested,
			include: n => {
				const p = (v.notePaths.get(n.id) || '').replace(/^\//, '');
				return !!p && !v.lookup(`/${p}`)?.hidden && (!includes.length || includes.some(m => m(p))) && !excludes.some(m => m(p));
			},
		});
		let count = 0;
		for (const nr of r.notes) {
			const uri = noteUri(s, nr.note.id);
			if (uri) for (const m of nr.matches) if (count++ < max) progress.report({ uri, ranges: new vscode.Range(m.line, m.start, m.line, m.end), preview: { text: m.text, matches: new vscode.Range(0, m.start - m.textOffset, 0, Math.min(m.text.length, m.end - m.textOffset)) } });
		}
		return { limitHit: r.truncated || count > max, message: r.error ? { text: r.error, type: 2 } : r.truncated && !r.notes.length ? { text: 'The search took too long and was stopped.', type: 2 } : undefined };
	},
	provideFileSearchResults(query: any, options: any, token: vscode.CancellationToken) {
		const s = options.folder && stateOf(options.folder), v = s?.vault;
		if (!v?.unlocked) return [];
		const pattern = String(query.pattern || '').toLowerCase().replace(/\s+/g, ''), out: vscode.Uri[] = [];
		for (const [id, p] of v.notePaths) {
			if (token.isCancellationRequested || out.length >= (options.maxResults || 2000)) break;
			let i = 0; // loose match (letters in order); VS Code ranks the results itself
			for (const ch of pattern) { i = p.toLowerCase().indexOf(ch, i); if (i < 0) break; i++; }
			if (i >= 0 && !v.lookup(p)?.hidden) out.push(noteUri(s, id)!);
		}
		return out;
	},
};

function registerNativeSearch(): boolean {
	const ws = vscode.workspace as any;
	try { context.subscriptions.push(ws.registerTextSearchProvider(SCHEME, nativeSearch)); } catch (e) { output.appendLine(`no Search view for notes: ${(e as Error).message}`); return false; }
	try { context.subscriptions.push(ws.registerFileSearchProvider(SCHEME, nativeSearch)); } catch (e) { output.appendLine(`no Quick Open for notes: ${(e as Error).message}`); }
	return true;
}
/* eslint-enable @typescript-eslint/no-explicit-any */

/** Opens VS Code's argv.json and, with the user's consent, adds this extension to "enable-proposed-api". */
async function setUpNativeSearch() {
	const id = context.extension.id, quit = (a?: string) => { if (a) vscode.commands.executeCommand('workbench.action.quit'); };
	await vscode.commands.executeCommand('workbench.action.configureRuntimeArguments');
	const doc = vscode.window.activeTextEditor?.document;
	if (!doc || !/argv\.json$/i.test(doc.fileName)) {
		await vscode.env.clipboard.writeText(`"enable-proposed-api": ["${id}"],`);
		vscode.window.showWarningMessage('Run "Preferences: Configure Runtime Arguments", paste the copied line inside the braces, and restart VS Code.');
		return;
	}
	const text = doc.getText(), arr = /"enable-proposed-api"\s*:\s*\[([^\]]*)\]/.exec(text);
	if (arr?.[1].includes(`"${id}"`)) return vscode.window.showInformationMessage('Already set up. Quit VS Code (every window) and start it again.', 'Quit VS Code').then(quit);
	if (!(await vscode.window.showInformationMessage(`Add "${id}" to "enable-proposed-api" so VS Code's Search and Quick Open find notes?`, { modal: true }, 'Add it'))) return;
	const edit = new vscode.WorkspaceEdit(), brace = text.indexOf('{');
	if (arr) edit.insert(doc.uri, doc.positionAt(arr.index + arr[0].indexOf('[') + 1), `"${id}"${arr[1].trim() ? ', ' : ''}`);
	else if (brace >= 0) edit.insert(doc.uri, doc.positionAt(brace + 1), `\n\t// Lets Elite Syncopations (Joplin Sync) feed VS Code's Search view and Quick Open\n\t"enable-proposed-api": ["${id}"],`);
	else return vscode.window.showErrorMessage('argv.json isn\'t a JSON object; add the line by hand.');
	await vscode.workspace.applyEdit(edit);
	await doc.save();
	vscode.window.showInformationMessage('Done. Quit VS Code (every window) and start it again.', 'Quit VS Code').then(quit);
}

// ---------------------------------------------------------------- The notes workspace

const manualSave = () => cfg().get<boolean>('manualSave', false);
const SPELL_CHECKER = 'streetsidesoftware.code-spell-checker';

/**
 * The notes workspace's settings: Joplin's line endings (\n, also for notes made on Windows), no VS Code delete confirmation (it says "permanently"; see JoplinFs.delete), Joplin's order in the Explorer, no Git, auto-save (or, with manual saving, no auto-save
 * and no hot exit, so unsaved notes aren't kept on disk at closing), the Trash out of searches, and notes checked by Code
 * Spell Checker if installed. `undefined` removes a setting from the workspace.
 */
function workspaceSettings(): Record<string, unknown> {
	const manual = manualSave(), schemes = vscode.workspace.getConfiguration().get<string[]>('cSpell.allowedSchemas') ?? [];
	return {
		'files.eol': '\n', 'explorer.confirmDelete': false, 'explorer.sortOrder': 'modified', 'explorer.sortOrderReverse': false, 'git.enabled': false, 'git.autoRepositoryDetection': false, 'markdown.editor.drop.enabled': 'never', 'markdown.editor.filePaste.enabled': 'never', 'markdown.validate.enabled': false,
		'search.exclude': { [`${TRASH_DIR}/**`]: true }, 'files.autoSave': manual ? 'off' : 'afterDelay', 'files.autoSaveDelay': manual ? undefined : Math.min(1000, Math.max(100, cfg().get<number>('autoSaveDelay', 500))), 'files.autoSaveWorkspaceFilesOnly': manual ? undefined : true,
		...(manual ? { 'files.hotExit': 'off' } : {}),
		...(vscode.extensions.getExtension(SPELL_CHECKER) && !schemes.includes(SCHEME) ? { 'cSpell.allowedSchemas': [...schemes, SCHEME] } : {}),
	};
}

/** Puts those settings into the workspace file (saved, or untitled); never into a .vscode folder. Objects are merged with the user's. */
async function ensureWorkspaceSettings() {
	if (!vscode.workspace.workspaceFile) return;
	const c = vscode.workspace.getConfiguration(), isObject = (x: unknown) => !!x && typeof x === 'object' && !Array.isArray(x);
	for (const [key, ours] of Object.entries(workspaceSettings())) {
		const current = c.inspect(key)?.workspaceValue, value = isObject(ours) ? { ...(isObject(current) ? current as object : {}), ...ours as object } : ours;
		if (JSON.stringify(current) !== JSON.stringify(value)) await c.update(key, value, vscode.ConfigurationTarget.Workspace).then(undefined, () => undefined);
	}
}

/** Manual saving turned on (once the user accepts VS Code's unencrypted backups) or off. */
async function manualSaveChanged() {
	if (manualSave() && !(await confirm('Save notes yourself with Ctrl+S?', 'Save Manually',
		'Until you save, VS Code keeps an unencrypted backup of unsaved notes on this computer (for every unsaved file; it can\'t be turned off).'))) {
		return cfg().update('manualSave', false, vscode.ConfigurationTarget.Global);
	}
	if (!manualSave() && vscode.workspace.getConfiguration().inspect('files.hotExit')?.workspaceValue === 'off') await vscode.workspace.getConfiguration().update('files.hotExit', undefined, vscode.ConfigurationTarget.Workspace);
	await ensureWorkspaceSettings();
}

const workspaceJson = (folders: { folder: string; name: string }[]) => JSON.stringify({ folders: folders.map(f => ({ uri: folderUri(f.folder).toString(), name: f.name })),
	settings: Object.fromEntries(Object.entries(workspaceSettings()).filter(([, v]) => v !== undefined)) }, null, '\t');

async function askForSyncFolder(): Promise<string | undefined> {
	const picked = await vscode.window.showOpenDialog({ defaultUri: vscode.Uri.file(os.homedir()), canSelectFolders: true, canSelectFiles: false, openLabel: 'Use this Joplin sync folder', title: 'Choose a Joplin sync folder (the folder that holds Joplin\'s info.json)' });
	if (!picked?.length) return undefined;
	if (isJoplinSyncFolder(picked[0].fsPath)) return picked[0].fsPath;
	vscode.window.showErrorMessage('Not a Joplin sync folder (it needs info.json and .resource).');
}

/** Adds a sync folder to this workspace, as one of its folders; from an empty window, opens the notes workspace with it (see openNotesWindow). */
async function addSyncFolder(folderArg?: string): Promise<VState | undefined> {
	const folder = folderArg || await askForSyncFolder();
	if (!folder) return undefined;
	const uri = folderUri(folder);
	if (!states.has(uri.authority)) {
		const name = (await vscode.window.showInputBox({ title: 'Name this sync folder', prompt: folder, value: defaultName(folder), ignoreFocusOut: true }))?.trim();
		if (name === undefined) return undefined;
		if (!vscode.workspace.workspaceFolders?.length && !vscode.workspace.workspaceFile) return void await openNotesWindow({ folder, name: name || defaultName(folder) });
		vscode.workspace.updateWorkspaceFolders(vscode.workspace.workspaceFolders?.length ?? 0, 0, { uri, name: name || defaultName(folder) });
		syncStates();
	}
	return states.get(uri.authority);
}

const workspaceIndex = (s: VState) => (vscode.workspace.workspaceFolders || []).findIndex(f => f.uri.scheme === SCHEME && f.uri.authority === s.id);

async function removeSyncFolder(arg?: string) {
	const s = await pickOne(arg, 'Remove which sync folder?');
	if (!s || !(await confirm(`Remove "${s.name}" from this workspace? Its files and passkeys stay.`, 'Remove'))) return;
	if (!(await lockState(s))) return; // unwritten changes: kept unlocked (and said so)
	await removeCache(s.folder);
	if (workspaceIndex(s) >= 0) vscode.workspace.updateWorkspaceFolders(workspaceIndex(s), 1);
	syncStates();
}

async function renameSyncFolder(arg?: string) {
	const s = await pickOne(arg, 'Rename which sync folder?');
	const name = s && (await vscode.window.showInputBox({ title: 'Rename sync folder', prompt: s.folder, value: s.name, ignoreFocusOut: true }))?.trim();
	if (s && name && workspaceIndex(s) >= 0) vscode.workspace.updateWorkspaceFolders(workspaceIndex(s), 1, { uri: vscode.workspace.workspaceFolders![workspaceIndex(s)].uri, name });
}

/** Opens a notes workspace (kept in the extension's storage, never in a sync folder): the chosen sync folder plus those of the last one. */
async function openWorkspace() {
	const folder = await askForSyncFolder();
	if (folder) await openNotesWindow({ folder, name: defaultName(folder) });
}

/**
 * Opens the notes workspace with `add` in it, always in a new window: turning an open window into a notes workspace
 * leaves VS Code's built-in extensions marked "Restart Required" (they don't all run in one whose folders are all
 * virtual). This window then closes if it's empty, or showed only a raw sync folder (`rawFolder`).
 */
async function openNotesWindow(add: { folder: string; name: string }, rawFolder = false) {
	const file = vscode.Uri.joinPath(context.globalStorageUri, 'Notes.code-workspace');
	await vscode.workspace.fs.createDirectory(context.globalStorageUri);
	let folders: { folder: string; name: string }[] = [];
	try {
		for (const f of JSON.parse(Buffer.from(await vscode.workspace.fs.readFile(file)).toString('utf8')).folders || []) {
			const p = typeof f.uri === 'string' ? decodeFolder(vscode.Uri.parse(f.uri).authority) : undefined;
			if (p) folders.push({ folder: p, name: f.name || defaultName(p) });
		}
	} catch { /* none yet */ }
	if (!folders.some(f => encodeFolder(f.folder) === encodeFolder(add.folder))) folders = [...folders, add];
	await vscode.workspace.fs.writeFile(file, Buffer.from(workspaceJson(folders), 'utf8'));
	await vscode.commands.executeCommand('vscode.openFolder', file, { forceNewWindow: true });
	if (!vscode.workspace.workspaceFile && (rawFolder || (!vscode.workspace.workspaceFolders?.length && !vscode.window.tabGroups.all.some(g => g.tabs.length)))) await vscode.commands.executeCommand('workbench.action.closeWindow');
}

/** Saves a notes workspace file where the user chooses, never inside a sync folder. */
async function saveWorkspaceAs() {
	let folders = [...states.values()].map(s => ({ folder: s.folder, name: s.name }));
	if (!folders.length) { const folder = await askForSyncFolder(); if (!folder) return; folders = [{ folder, name: defaultName(folder) }]; }
	const target = await vscode.window.showSaveDialog({ title: 'Save a notes workspace', saveLabel: 'Create workspace', filters: { 'VS Code workspace': ['code-workspace'] }, defaultUri: vscode.Uri.file(path.join(os.homedir(), 'Notes.code-workspace')) });
	if (!target) return;
	if (inSyncFolder(target.fsPath)) return vscode.window.showErrorMessage('Not inside a sync folder (it would sync to your devices).');
	await vscode.workspace.fs.writeFile(target, Buffer.from(workspaceJson(folders), 'utf8'));
	if (await vscode.window.showInformationMessage(`Saved ${path.basename(target.fsPath)} (no notes in it, only links).`, 'Open it now')) {
		await vscode.commands.executeCommand('vscode.openFolder', target, { forceNewWindow: true }); // (see openNotesWindow)
	}
}

/** True if `p` is a Joplin sync folder or inside one (anything written there would be synced). */
function inSyncFolder(p: string): boolean {
	for (let d = path.resolve(p), up = ''; d !== up; up = d, d = path.dirname(d)) {
		if (isJoplinSyncFolder(d) || [...states.values()].some(s => path.resolve(s.folder).toLowerCase() === d.toLowerCase())) return true;
	}
	return false;
}

/** Creates a new, empty, encrypted Joplin vault in a folder the user chooses. */
async function createVault() {
	const picked = await vscode.window.showOpenDialog({ defaultUri: vscode.Uri.file(os.homedir()), canSelectFolders: true, canSelectFiles: false, openLabel: 'Create the vault here', title: 'Choose an empty folder for the new vault, or one to create it in' });
	if (!picked?.length) return;
	let folder = picked[0].fsPath;
	if (!(await isEmptyFolder(folder))) {
		if (isJoplinSyncFolder(folder)) return vscode.window.showErrorMessage('That folder is already a vault: use Add Sync Folder.');
		const name = await vscode.window.showInputBox({ title: 'That folder is not empty', prompt: `Create the vault in a new folder inside ${path.basename(folder)}, named:`, value: 'Joplin vault', ignoreFocusOut: true });
		if (!name) return;
		folder = path.join(folder, name);
		if (!(await isEmptyFolder(folder))) return vscode.window.showErrorMessage(`${folder} already exists and is not empty.`);
	}
	const password = await askNewPassword('New vault', 'Encrypts everything in the vault. Joplin asks for it on each device. It can\'t be recovered if forgotten.');
	if (!password) return;
	try { await vscode.window.withProgress({ location: vscode.ProgressLocation.Notification, title: 'Creating the vault' }, () => createEmptyVault(folder, password)); } catch (e) {
		return vscode.window.showErrorMessage(`Could not create the vault: ${(e as Error).message}`);
	}
	const a = await vscode.window.showInformationMessage(`Created a vault in ${folder}. In Joplin, sync to it as a "File system" target.`, { modal: true }, 'Add it to VS Code', 'Copy the folder path');
	if (a === 'Copy the folder path') await vscode.env.clipboard.writeText(folder);
	if (a === 'Add it to VS Code') await addSyncFolder(folder);
}

// ---------------------------------------------------------------- Passkeys
// A passkey's secret (WebAuthn PRF, see Passkey unlock above) seals the vault's decrypted master keys. A vault's passkeys share
// one salt, so a single browser prompt can offer all of them. Kept in VS Code's SecretStorage.

interface PasskeyEntry extends Sealed { credentialId: string; name: string; created: number; lastUsed?: number }
interface PasskeyStore { v: 2; folder: string; salt: string; passkeys: PasskeyEntry[] }
const storeKey = (folder: string) => `eliteSyncopations.passkeys.${hash(folder)}`;

async function getPasskeys(folder: string): Promise<PasskeyStore | undefined> {
	try { return JSON.parse((await context.secrets.get(storeKey(folder))) || 'null') ?? undefined; } catch { return undefined; }
}
async function savePasskeys(store: PasskeyStore) {
	if (store.passkeys.length) await context.secrets.store(storeKey(store.folder), JSON.stringify(store)); else await context.secrets.delete(storeKey(store.folder));
}

/** Opens a page in the default browser, or with the command in eliteSyncopations.passkey.browserCommand (machine setting; ${url} for the address). */
async function openInBrowser(url: string) {
	const command = (cfg().get<string>('passkey.browserCommand') || '').trim();
	if (command && await new Promise<boolean>(resolve => {
		const p = childProcess.spawn(command.includes('${url}') ? command.split('${url}').join(url) : `${command} ${url}`, { shell: true, detached: true, stdio: 'ignore' });
		p.once('error', () => resolve(false));
		p.once('spawn', () => { p.unref(); resolve(true); });
	})) return;
	if (command) output.appendLine(`browser command "${command}" failed; using the default browser.`);
	await vscode.env.openExternal(vscode.Uri.parse(url, true));
}

/** The name passkeys are saved under: the folder's name and the start of its key's ID (so same-named vaults differ). */
function passkeyLabel(s: VState): string {
	let keyId = '';
	try { keyId = String(JSON.parse(fs.readFileSync(path.join(s.folder, 'info.json'), 'utf8'))?.activeMasterKeyId?.value ?? ''); } catch { /* the name alone */ }
	const name = [...s.name].slice(0, 35).join('');
	return /^[0-9a-f]{6}/.test(keyId) ? `${name} · ${keyId.substring(0, 6)}` : name;
}

let ceremonyRunning = false;
/** Runs the browser part, with a cancellable notification while waiting; one at a time. */
async function ceremony(mode: 'register' | 'unlock', s: VState, store: PasskeyStore) {
	if (ceremonyRunning) throw new PasskeyError('A passkey page is already open; finish or cancel it first.', 'cancelled');
	ceremonyRunning = true;
	try {
		return await vscode.window.withProgress({ location: vscode.ProgressLocation.Notification, cancellable: true,
			title: mode === 'register' ? 'Add a passkey in your browser' : 'Unlock with your passkey in the browser',
		}, (_p, token) => runCeremony({ mode, salt: Buffer.from(store.salt, 'base64'), credentialIds: store.passkeys.map(p => p.credentialId), label: passkeyLabel(s), open: openInBrowser,
			cancel: new Promise<void>(resolve => token.onCancellationRequested(() => resolve())) }));
	} finally { ceremonyRunning = false; }
}

function passkeyFailure(e: unknown): string {
	const p = e instanceof PasskeyError ? e : undefined;
	return p?.code === 'timeout' ? `Passkey unlock timed out (${p.message}).` : p?.code === 'cancelled' ? 'Passkey unlock was cancelled.' : `Passkey unlock failed: ${(e as Error).message}`;
}

const sealedKeys = (v: Vault) => JSON.stringify({ v: 2, keys: v.exportKeys() });

/** Adds a passkey for an unlocked sync folder: its master keys are sealed with the new passkey's secret. */
async function addPasskey(arg?: string) {
	const s = await pickOne(arg, 'Add a passkey for which sync folder?'), v = s && await unlocked(s);
	if (!s || !v) return;
	if (v.plain) return vscode.window.showInformationMessage(`"${s.name}" isn't encrypted, so it opens without a passkey.`);
	const store: PasskeyStore = (await getPasskeys(v.folder)) ?? { v: 2, folder: v.folder, salt: crypto.randomBytes(32).toString('base64'), passkeys: [] };
	try {
		const r = await ceremony('register', s, store);
		const kind = r.attachment === 'platform' ? `This device (${os.hostname()})` : r.attachment === 'cross-platform' ? 'Security key or phone' : 'Passkey';
		let suggestion = kind;
		for (let i = 2; store.passkeys.some(p => p.name === suggestion); i++) suggestion = `${kind} ${i}`;
		const name = (await vscode.window.showInputBox({ title: `Name this passkey (for "${s.name}")`, prompt: 'E.g. "Laptop", "YubiKey", "Phone"', value: suggestion, ignoreFocusOut: true }))?.trim() || suggestion;
		if (!v.unlocked) throw new PasskeyError('the notes were locked meanwhile; unlock and try again', 'failed');
		store.passkeys.push({ credentialId: r.credentialId, name, created: Date.now(), ...seal(sealedKeys(v), r.prf) });
		await savePasskeys(store);
		vscode.window.showInformationMessage(`Passkey "${name}" added for "${s.name}".`, 'Add another').then(a => { if (a) addPasskey(s.id); });
	} catch (e) {
		const why = /already open/.test((e as Error).message) ? (e as Error).message : passkeyFailure(e).replace('Passkey unlock', 'Adding the passkey');
		vscode.window.showWarningMessage(`${why} No passkey was added.`, 'Try again').then(a => { if (a) addPasskey(s.id); });
	}
}

// Optional: the decrypted master keys kept in the operating system's secure store (VS Code's SecretStorage: Windows
// Credential Manager, macOS Keychain, Linux Secret Service), so this computer unlocks without asking.
const osKey = (folder: string) => `eliteSyncopations.osKeys.${hash(folder)}`;
async function getOsKeys(folder: string): Promise<Record<string, string> | undefined> {
	try { const j = JSON.parse((await context.secrets.get(osKey(folder))) || 'null'); return j?.folder === folder ? j.keys : undefined; } catch { return undefined; }
}
const setOsKeys = (folder: string, v?: Vault) => (v ? context.secrets.store(osKey(folder), JSON.stringify({ folder, keys: v.exportKeys() })) : context.secrets.delete(osKey(folder)));

/** Turns "unlock without asking on this computer" on (after a normal unlock and a warning) or off. */
async function toggleOsUnlock(arg?: string) {
	const s = await pickOne(arg, 'Which sync folder?');
	if (!s) return;
	if (await getOsKeys(s.folder)) {
		if (!(await confirm(`Ask again to unlock "${s.name}" on this computer?`, 'Ask Again', 'Its keys are removed from this computer\'s secure store.'))) return;
		await setOsKeys(s.folder);
		return vscode.window.showInformationMessage(`"${s.name}" asks for a passkey or password again.`);
	}
	const v = await unlocked(s);
	if (!v) return;
	if (v.plain) return vscode.window.showInformationMessage(`"${s.name}" isn't encrypted, so it opens without asking already.`);
	if (!(await confirm(`Unlock "${s.name}" on this computer without asking?`, 'Unlock Without Asking', `Its encryption keys are kept in this computer's secure store (${process.platform === 'win32' ? 'Windows Credential Manager' : process.platform === 'darwin' ? 'macOS Keychain' : 'your keyring: GNOME Keyring, KWallet or another Secret Service. Without one, VS Code keeps secrets only weakly protected'}). Anyone who can use your account here can then read these notes, as with Joplin's own "save password". Other devices still ask.`))) return;
	await setOsKeys(s.folder, v);
	log(s, 'unlocks without asking on this computer (keys in the secure store)');
	vscode.window.showInformationMessage(`"${s.name}" now unlocks without asking on this computer. Turn it off in Passkeys and Unlocking…`);
}

/** The sync folder's notes, unlocked first if needed (asking); undefined if they stay locked. */
const unlocked = async (s: VState) => { if (!s.vault?.unlocked) await unlock(s); return s.vault?.unlocked ? s.vault : undefined; };
const askPassword = (title: string, prompt?: string, check?: (x: string)=> string | undefined) => vscode.window.showInputBox({ title, prompt, password: true, ignoreFocusOut: true, validateInput: check });
/** A new master password, typed twice (at least 8 characters, not `current`); undefined if cancelled or mistyped (said so). */
async function askNewPassword(who: string, prompt: string, current?: string): Promise<string | undefined> {
	const p = await askPassword(`${who}: new master password`, prompt, x => (x.length < 8 ? 'At least 8 characters (a long passphrase is best).' : x === current ? 'That is the current one.' : undefined));
	if (p && (await askPassword(`${who}: repeat the new master password`)) === p) return p;
	if (p) vscode.window.showErrorMessage('The passwords don\'t match; nothing was changed.');
}
/** Where info.json is copied before it is changed (outside the sync folder). */
const infoBackup = (folder: string) => path.join(context.globalStorageUri.fsPath, 'info-backups', hash(folder), `info-${new Date().toISOString().replace(/[:.]/g, '-')}.json`);

/** "Change Master Password…": asks for the current one and the new one, then changes it (see changeMasterPassword). */
async function changePassword(arg?: string) {
	const s = await pickOne(arg, 'Change the master password of which sync folder?'), v = s && await unlocked(s);
	if (!s || !v) return;
	if (v.plain) return vscode.window.showInformationMessage(`"${s.name}" isn't encrypted, so it has no master password.`);
	ensureWritable(rootUri(s), s);
	const current = await askPassword(`"${s.name}": current master password`);
	const next = current && await askNewPassword(`"${s.name}"`, 'Every Joplin app syncing with this folder then asks for it once.', current);
	if (!next) return;
	if (!(await confirm(`Change the master password of "${s.name}"?`, 'Change', 'Notes stay as they are; only the keys are encrypted again. Each Joplin app asks for the new password at its next sync. Passkeys and "unlock without asking" keep working.'))) return;
	try {
		await flushPending(s);
		const backup = infoBackup(s.folder);
		const n = await vscode.window.withProgress({ location: vscode.ProgressLocation.Notification, title: `"${s.name}": changing the master password` }, () => changeMasterPassword(s.folder, clientId(), current!, next, backup));
		await fsp.rm(path.dirname(backup), { recursive: true, force: true }); // written and checked: its backups (the keys under the old password) go
		log(s, `master password changed (${n} key(s)); backups of info.json with the old password removed`);
		vscode.window.showInformationMessage(`"${s.name}": master password changed. Each Joplin app asks for it at its next sync.`);
	} catch (e) { vscode.window.showErrorMessage(`"${s.name}": ${(e as Error).message}`); }
}

/** "Turn On Encryption…": a plain sync folder encrypted with a new master password (see enableEncryption); also finishes an interrupted one. */
async function turnOnEncryption(arg?: string) {
	const s = await pickOne(arg, 'Encrypt which sync folder?');
	if (!s) return;
	let info: { e2ee?: { value?: boolean } };
	try { info = JSON.parse(await fsp.readFile(path.join(s.folder, 'info.json'), 'utf8')); } catch (e) { return vscode.window.showErrorMessage(`"${s.name}": ${(e as Error).message}`); }
	const finishing = info.e2ee?.value === true;
	if (finishing && !(await confirm(`"${s.name}" is already encrypted. Encrypt any items still left unencrypted?`, 'Encrypt the rest', 'For a folder whose encryption was turned on here but stopped before it finished.'))) return;
	const password = finishing ? await askPassword(`"${s.name}": master password`) : await askNewPassword(`"${s.name}"`, 'Encrypts every note and attachment. Joplin asks for it on each device. It can\'t be recovered if forgotten.');
	if (!password) return;
	if (!finishing && !(await confirm(`Encrypt every note and attachment in "${s.name}"?`, 'Encrypt', 'Every Joplin app syncing with this folder then needs this password (each asks at its next sync). Keep VS Code open until it finishes; if it stops, run this again to finish.'))) return;
	if (!(await lockState(s))) return; // (unsaved notes are written first; if they can't be, nothing happens)
	try {
		const backup = infoBackup(s.folder);
		const n = await vscode.window.withProgress({ location: vscode.ProgressLocation.Notification, title: `"${s.name}": encrypting` }, progress =>
			enableEncryption(s.folder, clientId(), password, backup, (done, total) => { if (done % 50 === 0 || done === total) progress.report({ message: `${done} / ${total} items`, increment: 5000 / total }); }));
		log(s, `encryption turned on: ${n} item(s) encrypted; the previous info.json is kept in ${backup}`);
		vscode.window.showInformationMessage(`"${s.name}" is encrypted (${n} items). Unlock it with the new password.`);
		await unlock(s, true);
	} catch (e) { vscode.window.showErrorMessage(`"${s.name}": encryption stopped: ${(e as Error).message}${finishing ? '' : ' Run "Turn On Encryption" again to finish.'}`); }
}

/** Lists a sync folder's passkeys: rename or remove one, add another, or remove all. */
async function managePasskeys(arg?: string) {
	const s = await pickOne(arg, 'Passkeys of which sync folder?');
	if (!s) return;
	const store = await getPasskeys(s.folder), n = store?.passkeys.length ?? 0, date = (t?: number) => (t ? new Date(t).toLocaleDateString() : 'never');
	const note = ' (Delete it on its device too.)';
	type Item = vscode.QuickPickItem & { entry?: PasskeyEntry; action?: 'add' | 'all' | 'os' | 'password' | 'encrypt' };
	const auto = !!(await getOsKeys(s.folder));
	const pick = await vscode.window.showQuickPick<Item>([
		...(store?.passkeys ?? []).map(p => ({ label: `$(key) ${p.name}`, description: `added ${date(p.created)}, last used ${date(p.lastUsed)}`, entry: p })),
		{ label: '$(add) Add a passkey…', action: 'add' }, ...(n ? [{ label: '$(trash) Remove all passkeys', action: 'all' as const }] : []),
		s.vault?.plain ? { label: '$(lock) Turn on encryption…', action: 'encrypt' } : { label: '$(lock) Change master password…', action: 'password' },
		{ label: auto ? '$(circle-slash) Ask again on this computer…' : '$(device-desktop) Unlock without asking on this computer…', description: auto ? 'now: unlocks without asking' : 'keys in the system\'s secure store', action: 'os' },
	], { title: `Passkeys and unlocking for "${s.name}"`, placeHolder: n ? 'Choose a passkey to rename or remove' : 'No passkeys yet' });
	if (pick?.action === 'add') return addPasskey(s.id);
	if (pick?.action === 'os') return toggleOsUnlock(s.id);
	if (pick?.action === 'password') return changePassword(s.id);
	if (pick?.action === 'encrypt') return turnOnEncryption(s.id);
	if (!pick || !store) return;
	if (pick.action === 'all') {
		if (!(await confirm(`Remove all ${n} passkeys of "${s.name}"?`, 'Remove all'))) return;
		store.passkeys = [];
	} else {
		const entry = pick.entry!, action = await vscode.window.showQuickPick(['Rename', 'Remove'], { title: entry.name });
		if (action === 'Rename') { const name = (await vscode.window.showInputBox({ title: 'Rename passkey', value: entry.name, ignoreFocusOut: true }))?.trim(); if (!name) return; entry.name = name; }
		else if (action === 'Remove' && await confirm(`Remove the passkey "${entry.name}"?`, 'Remove')) store.passkeys = store.passkeys.filter(p => p !== entry);
		else return;
	}
	await savePasskeys(store);
	if (pick.action === 'all' || !store.passkeys.includes(pick.entry!)) vscode.window.showInformationMessage(`${pick.action === 'all' ? `All passkeys of "${s.name}" were` : `Passkey "${pick.entry!.name}"`} removed.${note}`);
}

// ---------------------------------------------------------------- Unlock, lock, refresh, encrypted cache

const cacheFile = (folder: string) => path.join(context.globalStorageUri.fsPath, 'cache', `${hash(folder)}.bin`);
/** A sync folder's cache, with its long notes' files. */
const removeCache = async (folder: string) => { const f = cacheFile(folder); for (const x of await fsp.readdir(path.dirname(f)).catch(() => [] as string[])) if (x === path.basename(f) || x.startsWith(`${path.basename(f)}.`)) await fsp.rm(path.join(path.dirname(f), x), { force: true }); };

/** Saves a sync folder's encrypted cache 30 s after its notes first changed (see Vault.saveCache); changes meanwhile join that save. */
function scheduleCacheSave(s: VState) {
	const v = s.vault;
	if (!cfg().get<boolean>('cache', true) || !v?.unlocked || s.cacheTimer) return; // at most every 30 s: saving takes ~0.1 s per 6,000 items
	s.cacheTimer = setTimeout(() => {
		s.cacheTimer = undefined;
		if (!v.unlocked) return;
		const t0 = Date.now();
		v.saveCache(cacheFile(v.folder)).then(() => log(s, `saved the encrypted cache in ${Date.now() - t0} ms`), e => log(s, `could not save the cache: ${(e as Error).message}`));
	}, 30000);
}

/** Saves unwritten edits into the encrypted cache (before locking or closing); true if it did. */
async function keepUnsaved(v: Vault): Promise<boolean> {
	if (!v.unsaved || !cfg().get<boolean>('cache', true)) return false;
	return v.saveCache(cacheFile(v.folder)).then(() => true, () => false);
}

async function deleteCaches(quiet = false) {
	for (const s of states.values()) await removeCache(s.folder);
	if (!quiet) vscode.window.showInformationMessage('Caches deleted.');
}

function reportErrors(s: VState) {
	const errors = s.vault?.errors ?? [], key = errors.join('\n');
	if (key === s.reportedErrors || !(s.reportedErrors = key)) return; // only when they change, not after every refresh
	log(s, `${errors.length} item(s) could not be read:\n  ${errors.join('\n  ')}`);
	const newKey = errors.some(e => /Master key \S+ is not unlocked/.test(e)), again = 'Unlock with Password'; // (a key made on another device: the password opens it)
	vscode.window.showWarningMessage(`${s.name}: ${errors.length} Joplin item(s) could not be read.${newKey ? ' Some use a new key from another device: unlock again with the password to read them.' : ''}`, ...(newKey ? [again] : []), 'Show details')
		.then(async a => { if (a === again) { if (await lockState(s)) await unlock(s, true); } else if (a) output.show(); });
}

/** Reads the sync folder again (only files changed since), and reports what came from other devices. */
async function refresh(s: VState, showProgress: boolean, only?: Set<string>) {
	const v = s.vault;
	if (!v?.unlocked) return;
	await flushPending(s);
	const t0 = Date.now();
	if (!only) s.fullReadAt = t0;
	let changed = new Set<string>();
	await changeVault(s, async () => {
		const run = async (progress?: vscode.Progress<{ message?: string }>) => { changed = await v.load((done, total) => progress?.report({ message: `${done} / ${total} items` }), only); };
		await (showProgress ? vscode.window.withProgress({ location: vscode.ProgressLocation.Notification, title: `Decrypting "${s.name}"` }, run) : run());
	});
	log(s, `read the sync folder in ${Date.now() - t0} ms: ${v.lastReadCount} file(s) read, ${changed.size} note(s) changed`);
	if (changed.size) (s.status ??= {}).incoming = { at: Date.now(), notes: changed.size };
	checkOthers(s).catch(() => undefined);
	updateStatus();
	if (v.lastReadCount) scheduleCacheSave(s);
	reportErrors(s);
	for (const o of [...v.orphans]) { // edits to notes deleted elsewhere: kept as conflict copies, as Joplin does
		try { await withSyncLock(v, clientId(), () => saveConflictCopy(v, o.note, o.body)); } catch (e) { log(s, `could not keep your edits to ${ref(o.note.id)} yet: ${(e as Error).message}`, true); continue; }
		v.orphans.splice(v.orphans.indexOf(o), 1);
		vscode.window.showWarningMessage(`"${o.note.title}" changed or was deleted on another device before your edits were saved; they're in ${CONFLICTS_DIR}.`);
		await changeVault(s, () => { v.rebuild(); });
	}
}

/**
 * Setting eliteSyncopations.unlockGraceMinutes: after a passkey or password unlock, the decrypted master keys stay in memory
 * (never on disk) for that many minutes, so unlocking again within them asks for nothing. The Lock commands forget them.
 */
const remembered = new Map<string, { keys: Record<string, string>; until: number; timer: NodeJS.Timeout }>();
function remember(s: VState, v: Vault) {
	forget(s.id);
	const minutes = Math.min(1440, Math.max(0, cfg().get<number>('unlockGraceMinutes') ?? 0));
	if (minutes) remembered.set(s.id, { keys: v.exportKeys(), until: Date.now() + minutes * 60000, timer: setTimeout(() => forget(s.id), minutes * 60000) });
}
function forget(id?: string) {
	for (const [k, r] of remembered) if (!id || k === id) { clearTimeout(r.timer); remembered.delete(k); }
}

/** Unlocks one sync folder; calls made while its unlock is under way join it. */
function unlock(s: VState, withPassword = false): Promise<void> {
	touch();
	if (s.vault?.unlocked && !(withPassword && s.vault.plain)) return Promise.resolve(); // (a plain folder may have become encrypted)
	if (!s.unlocking) {
		s.unlocking = doUnlock(s, withPassword).finally(() => {
			s.unlocking = undefined;
			updateStatus(); checkOthers(s).catch(() => undefined); notesChanged.fire();
			if (s.vault?.unlocked) closeTabs(uri => uri.scheme === SCHEME && uri.authority === s.id && uri.path === LOCKED_PATH);
		});
		updateStatus();
	}
	return s.unlocking;
}

/** The Unlock command: the one locked sync folder, or a choice when several are locked. */
async function unlockCommand(withPassword = false) {
	if (!states.size) { const s = await addSyncFolder(); if (s) await unlock(s); return; }
	const locked = [...states.values()].filter(s => !s.vault?.unlocked || (withPassword && s.vault.plain)); // (a plain folder may have become encrypted)
	for (const s of (await pickState(undefined, 'Unlock which sync folder?', locked, '$(unlock) All locked sync folders')) ?? []) await unlock(s, withPassword);
}

async function doUnlock(s: VState, withPassword: boolean) {
	if (!isJoplinSyncFolder(s.folder)) {
		vscode.window.showErrorMessage(`"${s.name}": ${s.folder} is missing or not a Joplin sync folder.`, 'Remove it from VS Code').then(a => { if (a) removeSyncFolder(s.id); });
		return;
	}
	const v = new Vault(s.folder), store = await getPasskeys(s.folder), kept = remembered.get(s.id);
	v.setSort(sortOptions());
	let viaPasskey = false, used: { entry: PasskeyEntry; prf: Buffer; reseal: boolean } | undefined;
	const plain = await v.unlockPlain().catch(() => false); // not encrypted: nothing to ask
	const osKeys = plain ? undefined : await getOsKeys(s.folder), viaOs = !!osKeys && !withPassword && await v.unlockWithKeys(osKeys);
	const viaGrace = !plain && !viaOs && !withPassword && !!kept && kept.until > Date.now() && (cfg().get<number>('unlockGraceMinutes') ?? 0) > 0 && await v.unlockWithKeys(kept.keys);
	if (viaOs) log(s, 'unlocked with the keys kept in this computer\'s secure store');
	else if (viaGrace) log(s, 'unlocked without asking (within eliteSyncopations.unlockGraceMinutes)');
	else if (!plain && store?.passkeys.length && !withPassword) {
		try {
			const r = await ceremony('unlock', s, store); // one prompt: the browser offers every passkey of this sync folder
			const entry = store.passkeys.find(p => p.credentialId === r.credentialId);
			if (!entry) throw new PasskeyError('the browser answered with an unknown passkey', 'failed');
			used = { entry, prf: r.prf, reseal: false };
			const saved = JSON.parse(unseal(entry, r.prf)) as { keys?: Record<string, string> };
			if (!saved.keys) throw new PasskeyError(`the passkey "${entry.name}" holds no keys; add it again`, 'failed');
			if (await v.unlockWithKeys(saved.keys)) viaPasskey = true;
			else { used.reseal = true; vscode.window.showInformationMessage(`"${s.name}" has a new key: enter the password once to update passkey "${entry.name}".`); }
		} catch (e) {
			if (!(e instanceof PasskeyError && e.code === 'password')) { // "Use password instead" on the page: on to the password
				log(s, passkeyFailure(e));
				vscode.window.showWarningMessage(`${passkeyFailure(e)} "${s.name}" is still locked.`, 'Try again', 'Use password').then(a => { if (a) unlock(s, a === 'Use password'); });
				return;
			}
		}
	}
	const password = v.unlocked ? undefined : await vscode.window.showInputBox({ title: `Unlock "${s.name}"`, prompt: `Joplin master password (Joplin: Tools → Options → Encryption)`, password: true, ignoreFocusOut: true });
	if (!v.unlocked && !password) return;
	try {
		await vscode.window.withProgress({ location: vscode.ProgressLocation.Notification, title: `Unlocking "${s.name}"` }, async progress => {
			const t0 = Date.now();
			if (password) { progress.report({ message: 'Checking password…' }); await v.unlock(password); }
			const t1 = Date.now(), fromCache = cfg().get<boolean>('cache', true) && await v.loadCache(cacheFile(s.folder));
			await v.load((done, total) => progress.report({ message: `${fromCache ? 'Checking' : 'Decrypting'} ${done} / ${total} items` }));
			log(s, `unlocked${viaPasskey ? ' with passkey' : ''}: keys ${t1 - t0} ms; ${v.notes.size} notes ready in ${Date.now() - t1} ms (${fromCache ? 'from the encrypted cache, ' : ''}${v.lastReadCount} file(s) read)`);
		});
	} catch (error) {
		v.lock();
		vscode.window.showErrorMessage(`Could not unlock "${s.name}": ${(error as Error).message}`, 'Try again').then(a => { if (a) unlock(s, withPassword); });
		return;
	}
	if (used && store) {
		used.entry.lastUsed = Date.now();
		if (used.reseal) { Object.assign(used.entry, seal(sealedKeys(v), used.prf)); log(s, `passkey "${used.entry.name}" updated with the current keys.`); }
		await savePasskeys(store);
	}
	if (osKeys && !viaOs) await setOsKeys(s.folder, v); // a new key (or unlocked with the password): kept up to date
	if (!states.has(s.id)) { v.lock(); return; } // removed meanwhile
	if (!viaGrace) remember(s, v); // the period counts from the last real unlock
	for (const [id, d] of s.vault?.drafts ?? []) v.drafts.set(id, d); // unsaved edits carry over
	let back: string[] = [];
	await changeVault(s, () => { s.vault = v; v.rebuild(); back = v.restoreUnsaved(); });
	if (back.length || v.orphans.length) {
		for (const id of back) scheduleWrite(s, id);
		log(s, `restored ${back.length + v.orphans.length} unsaved note(s) from when VS Code last closed`);
		if (v.orphans.length) refresh(s, false).catch(() => undefined); // (saves them as conflict copies)
	}
	if (v.lastReadCount) scheduleCacheSave(s);
	v.cleanTemp().catch(() => undefined);
	vscode.commands.executeCommand('workbench.files.action.refreshFilesExplorer').then(undefined, () => undefined);
	reportErrors(s);
	// Changes synced in from other devices: read again a few seconds after the sync folder's files change.
	s.watcher?.dispose();
	s.watcher = vscode.workspace.createFileSystemWatcher(new vscode.RelativePattern(vscode.Uri.file(s.folder), '*.md'));
	const later = (u: vscode.Uri) => { // not for files this extension just wrote (as recorded): they need no reading
		const known = v.knownStat(path.basename(u.fsPath));
		fsp.stat(u.fsPath).then(st => !!known && known.mtimeMs === st.mtimeMs && known.size === st.size, () => !known).then(ours => {
			if (ours) return;
			(s.changedFiles ??= new Set()).add(path.basename(u.fsPath));
			clearTimeout(s.refreshTimer);
			s.refreshTimer = setTimeout(() => { const only = s.changedFiles; s.changedFiles = undefined; refresh(s, false, only).catch(e => log(s, `could not read the sync folder: ${(e as Error).message}`, true)); }, 3000);
		});
	};
	s.watcher.onDidChange(later); s.watcher.onDidCreate(later); s.watcher.onDidDelete(later);
	if (!plain && !viaPasskey && !viaGrace && !viaOs && !store?.passkeys.length && !context.globalState.get('eliteSyncopations.passkeyOfferDismissed')) {
		vscode.window.showInformationMessage(`Unlock "${s.name}" with a passkey next time?`, 'Set up', 'Not now', 'Don\'t ask again')
			.then(a => { if (a === 'Set up') addPasskey(s.id); else if (a === 'Don\'t ask again') context.globalState.update('eliteSyncopations.passkeyOfferDismissed', true); });
	}
}

/**
 * Locks a sync folder: clears its notes and keys from memory and closes its tabs and the Markdown previews. Unsaved
 * notes are saved and written first; if that fails, it stays unlocked rather than lose them (unless `force`: closing).
 */
async function lockState(s: VState, force = false): Promise<boolean> {
	if (!s.vault) return true;
	for (const d of vscode.workspace.textDocuments) if (d.isDirty && d.uri.scheme === SCHEME && d.uri.authority === s.id) await d.save().then(undefined, () => false);
	await flushPending(s).catch(() => undefined);
	if (!force && s.vault?.unsaved) {
		log(s, `not locked: ${s.vault.unsaved} note(s) not yet written`, true);
		if (!lockRefusedWarned.has(s.id)) {
			lockRefusedWarned.add(s.id);
			vscode.window.showWarningMessage(`"${s.name}" stays unlocked until ${s.vault.unsaved} note(s) are saved (see the log).`, 'Show log')
				.then(a => { lockRefusedWarned.delete(s.id); if (a) output.show(true); });
		}
		return false;
	}
	const old = s.vault;
	if (!old) return true;
	s.lastNotebook = undefined; // (a notebook's title)
	await keepUnsaved(old);
	const attachments = [...old.resources.values()].map(r => ({ type: vscode.FileChangeType.Deleted, uri: attachmentUri(s, r) }));
	await changeVault(s, () => { s.vault = null; });
	if (attachments.length) fileChanges.fire(attachments); // (not in the tree: so VS Code forgets the attachments opened, as it does the notes, from its recent files)
	old.lock();
	s.watcher?.dispose(); s.watcher = undefined;
	clearTimeout(s.refreshTimer); clearTimeout(s.cacheTimer); s.cacheTimer = undefined;
	log(s, 'locked');
	updateStatus();
	await closeTabs(u => (u.scheme === SCHEME || u.scheme === VERSION_SCHEME) && u.authority === s.id, true);
	for (const m of [versionTexts, redirects]) for (const k of [...m.keys()]) if (k.includes(`://${s.id}/`)) m.delete(k); // earlier versions' text, and addresses (titles) too
	return true;
}
const lockRefusedWarned = new Set<string>();

let locking = false;
async function lockAll(reason?: string) {
	if (locking) return; // (the inactivity timer can ask again while a lock is under way)
	locking = true;
	try {
		let locked = 0;
		for (const s of unlockedStates()) if (await lockState(s)) locked++;
		if (reason && locked) vscode.window.showInformationMessage(reason);
	} finally { locking = false; }
}

// ---------------------------------------------------------------- Unused attachments (safety rules: see "Unused attachments" above)

const backupRoot = (s: VState) => path.join(context.globalStorageUri.fsPath, 'deleted-attachments', hash(s.folder));
let cleaning = false;

async function cleanAttachments(arg?: Arg | string) {
	if (cleaning) return vscode.window.showInformationMessage('A clean-up is already under way.');
	const s = await pickOne(arg, 'Clean which sync folder?', unlockedStates());
	if (!s?.vault?.unlocked) return;
	cleaning = true;
	try { await cleanUp(s, s.vault); } catch (e) {
		log(s, `clean-up stopped: ${(e as Error).message}`, true);
		vscode.window.showErrorMessage(`Clean-up stopped; nothing more deleted: ${(e as Error).message}`);
	} finally { cleaning = false; }
}

async function cleanUp(s: VState, v: Vault) {
	ensureWritable(rootUri(s), s);
	const days = Math.max(1, cfg().get<number>('attachments.minAgeDays') ?? 7), minAge = days * 86400000;
	const others = await otherClients(v, clientId());
	if (others.length) {
		const why = `nothing deleted: another Joplin app is syncing (${others.join(', ')}). Try again later.`;
		log(s, `unused attachments: ${why}`);
		return vscode.window.showWarningMessage(`Unused attachments: ${why}`);
	}
	// Text not yet in the sync folder counts too: editors not saved yet, and drafts not yet written.
	const notWritten = () => [...vscode.workspace.textDocuments.filter(d => d.uri.scheme === SCHEME && d.isDirty).map(d => d.getText()), ...[...v.drafts.values()].map(d => d.body)];
	const first = await vscode.window.withProgress({ location: vscode.ProgressLocation.Notification, title: `"${s.name}": finding unused attachments…` }, async () => {
		await refresh(s, false);
		return v.errors.length ? { problems: v.errors, unused: [], items: 0 } : scanAttachments(v, notWritten(), minAge);
	});
	if (first.problems.length) {
		log(s, `cannot read:\n  ${first.problems.join('\n  ')}`);
		return vscode.window.showWarningMessage(`Nothing deleted: ${first.problems.length} item(s) can't be read and might use any attachment.`, 'Show log').then(a => { if (a) output.show(true); });
	}
	if (!first.unused.length) return vscode.window.showInformationMessage(`"${s.name}": no unused attachments (${first.items} items checked).`);
	const picked = await vscode.window.showQuickPick(first.unused.map(a => ({ label: a.title, description: `${a.mime || 'unknown type'} · ${megabytes(a.size)}`, detail: `last changed ${new Date(a.newest).toLocaleDateString()}`, picked: true, a })),
		{ canPickMany: true, ignoreFocusOut: true, matchOnDescription: true, title: `${first.unused.length} unused attachment(s). Untick any to keep.` });
	if (!picked?.length || !(await confirm(`Delete ${picked.length} unused attachment(s), ${megabytes(picked.reduce((n, i) => n + i.a.size, 0))}, from "${s.name}"?`, 'Delete',
		'Every device removes them at its next sync. "Restore Deleted Attachments" puts them back.'))) return;
	const backupDir = path.join(backupRoot(s), new Date().toISOString().replace(/[:.]/g, '-'));
	let deleted = 0, kept = 0, freed = 0;
	await flushPending(s);
	await vscode.window.withProgress({ location: vscode.ProgressLocation.Notification, title: `"${s.name}": deleting unused attachments…` }, () => withSyncLock(v, clientId(), async () => {
		// Everything again, now that no Joplin app can start writing unseen: only what is still unused and unchanged goes.
		if (!v.unlocked || s.vault !== v) throw new Error('the notes were locked meanwhile');
		const others = await otherClients(v, clientId());
		if (others.length) throw new Error(`another Joplin app started using the sync folder (${others.join(', ')})`);
		await changeVault(s, async () => { await v.load(); }); // (not refresh: writing pending notes needs this lock)
		const again = v.errors.length ? undefined : await scanAttachments(v, notWritten(), minAge);
		if (!again || again.problems.length) throw new Error('some items can no longer be read');
		const still = new Map(again.unused.map(a => [a.id, a]));
		for (const { a } of picked) {
			const now = still.get(a.id);
			if (!now || now.mdTime !== a.mdTime || now.mdSize !== a.mdSize || (await otherClients(v, clientId())).length) { kept++; log(s, `kept attachment ${a.id}: used, changed or a Joplin app started syncing meanwhile`); continue; }
			try { await deleteAttachment(v, now, backupDir); deleted++; freed += now.size; log(s, `deleted unused attachment ${now.id}`); } catch (e) { kept++; log(s, `kept attachment ${a.id}: ${(e as Error).message}`); }
		}
	}));
	await refresh(s, false);
	const msg = `Deleted ${deleted} unused attachment(s) (${megabytes(freed)})${kept ? `; kept ${kept} (see the log)` : ''}.`;
	log(s, msg);
	vscode.window.showInformationMessage(msg, 'Show log').then(a => { if (a) output.show(true); });
}

async function restoreDeletedAttachments(arg?: Arg | string) {
	const s = await pickOne(arg, 'Restore in which sync folder?', unlockedStates()), v = s?.vault;
	if (!s || !v?.unlocked) return;
	ensureWritable(rootUri(s), s);
	const root = backupRoot(s), batches = (await fsp.readdir(root).catch(() => [] as string[])).sort().reverse();
	if (!batches.length) return vscode.window.showInformationMessage(`"${s.name}": no deleted attachments to restore.`);
	const pick = await vscode.window.showQuickPick(await Promise.all(batches.map(async b => {
		const when = new Date(b.replace(/T(\d\d)-(\d\d)-(\d\d)-(\d+)Z$/, 'T$1:$2:$3.$4Z'));
		return { label: isNaN(when.getTime()) ? b : when.toLocaleString(), description: `${(await fsp.readdir(path.join(root, b))).filter(f => f.endsWith('.md')).length} attachment(s)`, b };
	})), { title: `Restore attachments deleted from "${s.name}"` });
	if (!pick) return;
	const r = await withSyncLock(v, clientId(), () => restoreAttachments(v, path.join(root, pick.b)));
	await refresh(s, false);
	const msg = `Restored ${r.restored} attachment(s)${r.skipped ? `; ${r.skipped} already there` : ''}.`;
	log(s, msg);
	vscode.window.showInformationMessage(msg);
}

// ---------------------------------------------------------------- Export as Markdown files

async function exportNotes(arg?: Arg | string) {
	const s = await pickOne(arg, 'Export which sync folder?'), v = s && await unlocked(s);
	if (!s || !v) return;
	const e = arg instanceof vscode.Uri ? v.lookup(arg.path) : undefined; // a right-clicked notebook or note: just that
	const from = (e?.kind === 'dir' && e.folderId) || e?.kind === 'note' ? (arg as vscode.Uri).path : '/';
	const what = from === '/' ? `all notes of "${s.name}"` : e!.kind === 'note' ? `the note "${v.notes.get(e!.noteId)?.title || e!.name}"` : `the notebook "${e!.name}"`;
	const choices: (vscode.QuickPickItem & { key: keyof ExportOptions })[] = [
		{ key: 'attachments', label: 'Attachments', description: 'in _resources, with working links', picked: true },
		{ key: 'frontMatter', label: 'Front matter', description: 'title, dates, tags, to-do state (YAML)' },
		...(from === '/' ? [{ key: 'trash' as const, label: 'The Trash', description: 'as a folder "Trash"' }, { key: 'conflicts' as const, label: 'Conflicting versions', description: 'as a folder "Conflicts"' }] : []),
	];
	const picked = await vscode.window.showQuickPick(choices, { canPickMany: true, ignoreFocusOut: true, title: `Export ${what}: include` });
	if (!picked) return;
	const o: ExportOptions = { attachments: false, frontMatter: false, trash: false, conflicts: false };
	for (const p of picked) o[p.key] = true;
	const where = await vscode.window.showOpenDialog({ defaultUri: vscode.Uri.file(os.homedir()), canSelectFolders: true, canSelectFiles: false, openLabel: 'Export here', title: `Export ${what}: a new folder goes in…` });
	if (!where?.length) return;
	if (inSyncFolder(where[0].fsPath)) return vscode.window.showErrorMessage('Not inside a sync folder: the unencrypted notes would sync.');
	const base = portableName(`Notes export - ${from === '/' ? s.name : e!.kind === 'note' ? noteTitleOf(e!.name) : e!.name} - ${new Date().toISOString().substring(0, 10)}`, 'Notes export');
	let dest = path.join(where[0].fsPath, base);
	for (let i = 2; fs.existsSync(dest); i++) dest = path.join(where[0].fsPath, `${base} (${i})`);
	if (!(await confirm(`Export ${what}, unencrypted, to ${dest}?`, 'Export', 'Any program that can read that folder can read them.'))) return;
	try {
		const r = await vscode.window.withProgress({ location: vscode.ProgressLocation.Notification, title: `Exporting ${what}`, cancellable: true },
			(progress, token) => exportMarkdown(v, from, dest, o, (done, total) => progress.report({ message: `${done} / ${total}` }), () => token.isCancellationRequested || !v.unlocked));
		vscode.window.showInformationMessage(logResult(s, `Exported ${r.notes} note(s)${r.notebooks ? ` in ${r.notebooks} notebook(s)` : ''}${o.attachments ? ` and ${r.attachments} attachment(s)` : ''} to ${dest}.`, r.skipped), 'Open Folder').then(a => { if (a) vscode.commands.executeCommand('revealFileInOS', vscode.Uri.file(dest)); });
	} catch (err) {
		log(s, `export stopped: ${(err as Error).message}`, true);
		vscode.window.showErrorMessage(`Export stopped: ${(err as Error).message}`);
	}
}

// ---------------------------------------------------------------- Import Markdown files

/** "Import Markdown…": a folder (with its sub-folders, as notebooks) or some files, into a notebook the user picks. */
async function importMarkdownCommand(arg?: Arg | string) {
	const s = await pickOne(arg, 'Import into which sync folder?', unlockedStates()), v = s?.vault;
	if (!s || !v?.unlocked) return;
	ensureWritable(rootUri(s), s);
	const kind = await vscode.window.showQuickPick([{ label: '$(folder) A folder of Markdown files', folder: true, description: 'its folders become notebooks' }, { label: '$(markdown) Markdown files', folder: false }], { title: 'Import Markdown' });
	if (!kind) return;
	const picked = await vscode.window.showOpenDialog({ canSelectFolders: kind.folder, canSelectFiles: !kind.folder, canSelectMany: !kind.folder, defaultUri: vscode.Uri.file(os.homedir()),
		openLabel: 'Import', title: kind.folder ? 'Import a folder of Markdown files' : 'Import Markdown files', filters: kind.folder ? undefined : { Markdown: ['md', 'markdown', 'txt'] } });
	if (!picked?.length) return;
	if (picked.some(u => inSyncFolder(u.fsPath))) return vscode.window.showErrorMessage('That is (in) a Joplin sync folder: open it with Add Sync Folder instead.');
	const files: string[] = [];
	const walk = async (dir: string, depth: number) => { // (hidden files and folders, such as .git, left out)
		for (const e of (await fsp.readdir(dir, { withFileTypes: true })).sort((a, b) => a.name.localeCompare(b.name))) {
			if (e.name.startsWith('.') || files.length >= 10000) continue;
			if (e.isDirectory() && depth < 20) await walk(path.join(dir, e.name), depth + 1); else if (e.isFile() && /\.(md|markdown)$/i.test(e.name)) files.push(path.join(dir, e.name));
		}
	};
	if (kind.folder) await walk(picked[0].fsPath, 0); else files.push(...picked.map(u => u.fsPath));
	if (!files.length) return vscode.window.showInformationMessage('No Markdown files (.md) there.');
	const current = (arg instanceof vscode.Uri ? notebookAt(v, arg.path) : undefined) || currentNotebook(s), books = [...v.folderPaths].filter(([id]) => !v.folders.get(id)?.deletedTime).sort((a, b) => (b[0] === current ? 1 : 0) - (a[0] === current ? 1 : 0) || a[1].localeCompare(b[1]));
	const where = await vscode.window.showQuickPick([...(kind.folder ? [{ label: '$(root-folder) At the top level', id: '' }] : []), ...books.map(([id, p]) => ({ label: `$(folder) ${p.substring(1)}`, id })),
		...(kind.folder ? [] : [{ label: '$(new-folder) A new notebook "Imported"', id: 'new' }])], { title: `Import ${files.length} file(s) into…` });
	if (!where) return;
	try {
		const r = await vscode.window.withProgress({ location: vscode.ProgressLocation.Notification, title: `Importing ${files.length} file(s)` }, progress =>
			new Promise<ImportResult>((resolve, reject) => write(s, async w => {
				const parent = where.id === 'new' ? (await createFolder(w, '', 'Imported')).id : where.id;
				resolve(await importMarkdown(w, files, parent, kind.folder ? picked[0].fsPath : undefined, (done, total) => progress.report({ message: `${done} / ${total}` })));
			}).catch(reject)));
		vscode.window.showInformationMessage(logResult(s, `Imported ${r.notes} note(s)${r.notebooks ? ` in ${r.notebooks} notebook(s)` : ''}${r.attachments ? ` with ${r.attachments} attachment(s)` : ''}.`, r.skipped));
	} catch (e) { vscode.window.showErrorMessage(`Import stopped: ${(e as Error).message}`); }
}

// ---------------------------------------------------------------- Attachments in the preview, links between notes

/**
 * Rewrites Joplin's ":/id" links in the Markdown preview to the files they mean, relative to the note: images load from
 * their attachment's file (decrypted in memory as the preview asks, nothing kept), links open their note or attachment.
 */
// eslint-disable-next-line @typescript-eslint/no-explicit-any
export function markdownItPlugin(md: any) {
	// eslint-disable-next-line @typescript-eslint/no-explicit-any
	const resolve = (src: string, env: any, image: boolean): string | undefined => {
		const id = /^:\/([0-9a-f]{32})/.exec(src || '')?.[1], doc = env?.currentDocument;
		if (!id) return undefined;
		const s = doc?.scheme === SCHEME ? stateOf(vscode.Uri.from(doc)) : undefined; // (only in notes: another Markdown file can't show your attachments)
		if (!s?.vault?.unlocked) return undefined;
		const res = s.vault.resources.get(id);
		if (image && !res) return '';
		const to = (res ? attachmentUri(s, res) : noteUri(s, id))?.path; // relative to this note: what the preview's link opener resolves (a "joplin:" URL it ignores)
		return to ? (path.posix.relative(path.posix.dirname(doc.path), to) || path.posix.basename(to)).split('/').map(encodeURIComponent).join('/') : '#';
	};
	for (const [rule, attr, image] of [['image', 'src', true], ['link_open', 'href', false]] as const) {
		const base = md.renderer.rules[rule];
		// eslint-disable-next-line @typescript-eslint/no-explicit-any
		md.renderer.rules[rule] = (tokens: any[], idx: number, options: any, env: any, self: any) => {
			const r = resolve(tokens[idx].attrGet(attr), env, image);
			if (r !== undefined) for (const a of image ? [attr] : [attr, 'data-href']) tokens[idx].attrSet(a, r); // (the preview opens a link's data-href, set before this runs)
			return base ? base(tokens, idx, options, env, self) : self.renderToken(tokens, idx, options);
		};
	}
	return md;
}

/** Ctrl+click on ":/id" in the editor opens that note, or that attachment (see openAttachment). */
const noteLinks: vscode.DocumentLinkProvider = {
	provideDocumentLinks(doc) {
		const s = stateOf(doc.uri), v = s?.vault;
		if (!v?.unlocked) return [];
		return [...doc.getText().matchAll(/:\/([0-9a-f]{32})/g)].flatMap(m => {
			const res = v.resources.get(m[1]), start = doc.positionAt(m.index!);
			const target = res ? vscode.Uri.parse(`command:eliteSyncopations.openAttachment?${encodeURIComponent(JSON.stringify([s!.id, m[1]]))}`) : noteUri(s!, m[1]);
			return target ? [Object.assign(new vscode.DocumentLink(new vscode.Range(start, start.translate(0, m[0].length)), target), { tooltip: `Open "${(res ?? v.notes.get(m[1]))?.title}"` })] : [];
		});
	},
};

/**
 * Links as you type: "[[" offers notes by title and becomes [Title](:/id); "(:/" offers notes and attachments and
 * inserts the ID. Most recently changed first.
 */
const linkCompletions: vscode.CompletionItemProvider = {
	provideCompletionItems(doc, pos) {
		const s = stateOf(doc.uri), v = s?.vault, before = doc.lineAt(pos).text.substring(Math.max(0, pos.character - 200), pos.character); // (the end of the line only: a long line can't slow typing)
		const wiki = /\[\[([^\]]*)$/.exec(before), id = wiki ? undefined : /\(:\/([^)\s]*)$/.exec(before);
		if (!v?.unlocked || (!wiki && !id)) return undefined;
		const after = doc.lineAt(pos).text.substring(pos.character), close = wiki ? /^\]{0,2}/.exec(after)![0].length : 0; // (the "]]" VS Code typed for "[[")
		const m = (wiki ?? id)!, range = new vscode.Range(pos.translate(0, -m[0].length + (wiki ? 0 : 3)), pos.translate(0, close)), self = v.lookup(doc.uri.path);
		const notes = [...v.notes.values()].filter(n => !n.deletedTime && !n.isConflict && !(self?.kind === 'note' && self.noteId === n.id)).sort((a, b) => b.updatedTime - a.updatedTime);
		const item = (title: string, ident: string, kind: vscode.CompletionItemKind, rank: number, detail: string) => Object.assign(new vscode.CompletionItem(title || 'Untitled', kind), {
			range, detail, sortText: String(rank).padStart(6, '0'), filterText: wiki ? `[[${title}` : `${title} ${ident}`,
			insertText: wiki ? `[${title.replace(/[[\]]/g, '')}](:/${ident})` : ident });
		return [...notes.map((n, i) => { const p = v.notePaths.get(n.id) || ''; return item(n.title, n.id, vscode.CompletionItemKind.File, i, p.substring(1, p.lastIndexOf('/'))); }),
			...(id ? [...v.resources.values()].map((r, i) => item(r.title, r.id, vscode.CompletionItemKind.Reference, notes.length + i, `${CLIP} ${r.mime}`)) : [])];
	},
};

/** Images and text open in VS Code (decrypted in memory only); other files as a decrypted copy saved where the user chooses. */
async function openAttachment(sid: string, id: string) {
	const s = states.get(sid), res = s?.vault?.unlocked ? s.vault.resources.get(id) : undefined;
	if (!s || !res) return;
	if (/^(image\/|text\/)|json$/.test(res.mime)) return vscode.commands.executeCommand('vscode.open', attachmentUri(s, res));
	const target = await vscode.window.showSaveDialog({ title: `Save "${res.title}" to open it`, saveLabel: 'Save and open', defaultUri: vscode.Uri.file(path.join(os.homedir(), portableName(res.title, 'attachment'))) });
	if (!target) return;
	if (inSyncFolder(target.fsPath)) return vscode.window.showErrorMessage('Not inside a sync folder: the copy would sync.');
	if (!s.vault!.plain && !(await confirm(`Save a decrypted copy of "${res.title}"?`, 'Save', 'Any program that can read that folder can read it; delete it when done.'))) return;
	await vscode.workspace.fs.writeFile(target, await s.vault!.resourceData(id));
	// A file that runs or installs something (it may have come from any device that syncs) is shown, not opened.
	// (A copy saved here lacks Windows' "downloaded" mark: Windows wouldn't warn before running it, nor Office open macros in Protected View.)
	if (/\.(exe|com|scr|pif|cpl|msc|msi|msp|appx|msix|appinstaller|application|appref-ms|gadget|bat|cmd|ps1|psm1|psd1|ps1xml|vbs|vbe|js|jse|mjs|cjs|ws[fhc]?|sct|hta|chm|lnk|url|website|scf|reg|inf|settingcontent-ms|library-ms|diagcab|xll|xlam|xlsm|xltm|docm|dotm|pptm|potm|ppam|sldm|xbap|jar|jnlp|iso|img|vhdx?|sh|bash|zsh|command|terminal|tool|scpt|applescript|workflow|action|app|mpkg|prefpane|kext|desktop|appimage|flatpakref|snap|run|deb|rpm|dmg|pkg|apk|py|pyw|pl|rb)$/i.test(target.fsPath)) {
		await vscode.commands.executeCommand('revealFileInOS', target);
		return vscode.window.showWarningMessage(`Saved "${path.basename(target.fsPath)}" but didn't open it: it can run programs. Open it yourself only if you trust it.`);
	}
	await vscode.env.openExternal(target);
}

/** A file's data, if not over the attachment limit (checked before reading it). */
const readLimited = async (u: vscode.Uri) => { if ((await vscode.workspace.fs.stat(u)).size > MAX_ATTACHMENT) throw new Error('over 200 MB'); return vscode.workspace.fs.readFile(u); };

/** Adds files as attachments of the note's sync folder, one at a time (only one file's data in memory), and returns the Markdown links to them, one per line. */
async function attach(s: VState, files: { name: string; data: ()=> Thenable<Uint8Array> }[]): Promise<string> {
	const links: string[] = [];
	for (const f of files) {
		const name = path.basename(f.name.replace(/\\/g, '/')) || 'attachment';
		let data: Buffer, id = '';
		try {
			const u8 = await f.data();
			data = Buffer.from(u8.buffer, u8.byteOffset, u8.byteLength); // (the same memory, not a copy)
			if (data.length > MAX_ATTACHMENT) throw new Error('over 200 MB');
		} catch (e) { vscode.window.showErrorMessage(`"${name}" not attached: ${(e as Error).message}.`); continue; }
		await write(s, async v => { id = await createAttachment(v, name, data); });
		links.push(`${/^image\//.test(s.vault?.resources.get(id)?.mime ?? '') ? '!' : ''}[${name.replace(/[[\]]/g, '')}](:/${id})`);
	}
	return links.join('\n');
}

/** What was dropped or pasted: files (and, dragged from the Explorer, notes, which become links). */
async function dropped(doc: vscode.TextDocument, dt: vscode.DataTransfer): Promise<string | undefined> {
	const s = stateOf(doc.uri);
	if (!s?.vault?.unlocked || inTrash(doc.uri.path)) return undefined;
	const files: { name: string; data: ()=> Thenable<Uint8Array> }[] = [], links: string[] = [];
	dt.forEach(item => { const f = item.asFile(); if (f) files.push({ name: f.name, data: () => f.data() }); });
	if (!files.length) for (const line of ((await dt.get('text/uri-list')?.asString()) ?? '').split(/\r?\n/).filter(l => l && !l.startsWith('#'))) {
		const u = vscode.Uri.parse(line), e = u.scheme === SCHEME && stateOf(u) === s ? s.vault.lookup(u.path) : undefined;
		if (e?.kind === 'note') links.push(`[${s.vault.notes.get(e.noteId)?.title.replace(/[[\]]/g, '') || 'note'}](:/${e.noteId})`);
		else if (u.scheme === 'file') files.push({ name: path.basename(u.fsPath), data: () => readLimited(u) });
	}
	const text = [...links, await attach(s, files)].filter(Boolean).join('\n');
	return text || undefined;
}

/** Pasting files or images into a note attaches them (VS Code 1.97 and later; its paste API isn't in older ones). */
function registerPaste(): vscode.Disposable[] {
	const api = vscode as any, Kind = api.DocumentDropOrPasteEditKind; // eslint-disable-line @typescript-eslint/no-explicit-any
	if (!Kind || !api.languages.registerDocumentPasteEditProvider) return [];
	const kind = Kind.Empty.append('joplin', 'attachment');
	return [api.languages.registerDocumentPasteEditProvider({ scheme: SCHEME }, {
		provideDocumentPasteEdits: async (doc: vscode.TextDocument, _r: unknown, dt: vscode.DataTransfer) => {
			let any = false;
			dt.forEach(item => { any ||= !!item.asFile(); });
			const t = any ? await dropped(doc, dt) : undefined; // (ordinary text: VS Code pastes it)
			return t === undefined ? undefined : [new api.DocumentPasteEdit(t, 'Attach to the note', kind)];
		},
	}, { providedPasteEditKinds: [kind], pasteMimeTypes: ['files', 'image/*'] })];
}

/** "Attach File…": files from the disk, linked at the cursor. */
async function attachFile() {
	const ed = vscode.window.activeTextEditor, s = ed?.document.uri.scheme === SCHEME ? stateOf(ed.document.uri) : undefined;
	if (!ed || !s?.vault?.unlocked || inTrash(ed.document.uri.path)) return vscode.window.showInformationMessage('Open a note to attach files to.');
	const picked = await vscode.window.showOpenDialog({ canSelectMany: true, title: 'Attach files to the note', openLabel: 'Attach' });
	const text = picked?.length ? await attach(s, picked.map(u => ({ name: path.basename(u.fsPath), data: () => readLimited(u) }))) : '';
	if (text) await ed.edit(b => b.insert(ed.selection.active, text));
}

// ---------------------------------------------------------------- Commands on notes, notebooks, tags and conflicts

interface Target { uri: vscode.Uri; s: VState; v: Vault; e: DirEntry | NoteEntry; id: string }
/** The note or notebook a command is for (right-clicked, else the note in the active editor); a note reached through Tags is acted on at its own place. */
function target(node?: Arg): Target | undefined {
	const editor = vscode.window.activeTextEditor?.document.uri, uri = node?.scheme === SCHEME ? node : editor?.scheme === SCHEME ? editor : undefined;
	const s = uri && stateOf(uri), v = s?.vault, e = v?.unlocked ? v.lookup(uri!.path) : undefined, id = e && (e.kind === 'note' ? e.noteId : e.folderId);
	return e && id ? { uri: (e.kind === 'note' && noteUri(s!, id)) || uri!, s: s!, v: v!, e, id } : undefined;
}

/**
 * What a command from the Explorer's menu acts on: every selected item (VS Code passes the clicked one, then the whole
 * selection), or the one. Items inside a selected notebook are left out: they go with it.
 */
function targets(node?: Arg, all?: unknown): Target[] {
	const ts = (Array.isArray(all) && all.length > 1 ? all as Arg[] : [node]).map(target).filter((t): t is Target => !!t);
	return ts.filter(t => !ts.some(o => o !== t && o.s === t.s && o.e.kind === 'dir' && t.uri.path.startsWith(`${o.uri.path}/`)));
}
const many = (ts: Target[]) => (ts.length > 1 ? `${ts.length} items` : `"${ts[0].e.name}"`);

const noteOf = (node?: Arg) => { const t = target(node); return { t, n: t?.e.kind === 'note' ? t.v.notes.get(t.id) : undefined }; };

/** Runs a command, reporting an error once (conflicts are reported where they're found). */
async function run(what: string, fn: ()=> Promise<unknown>) {
	try { await fn(); } catch (e) {
		if (!/Changed on another device/.test((e as Error).message)) vscode.window.showErrorMessage(`${what}: ${(e as Error).message.replace(/^\w+ \(FileSystemError\): /, '').replace(/^[A-Za-z]+: /, '')}`);
	}
}
const edit = (what: string, s: VState, ops: (v: Vault)=> Promise<unknown>) => run(what, async () => { ensureWritable(rootUri(s), s); await write(s, ops); });

async function pickNotebook(title: string, only?: VState, allowTop = false): Promise<vscode.Uri | undefined> {
	const items = (only ? [only] : unlockedStates()).flatMap(s => [
		...(allowTop ? [{ label: `$(root-folder) ${s.name}`, description: 'top level', uri: rootUri(s) }] : []),
		...[...s.vault!.folderPaths].filter(([fid, p]) => !inTrash(p) && !s.vault!.folders.get(fid)?.deletedTime)
			.map(([, p]) => ({ label: `$(folder) ${p.substring(1).split('/').join(' / ')}`, description: states.size > 1 ? s.name : undefined, uri: uriIn(s, p) })),
	]);
	return (await vscode.window.showQuickPick(items, { title, matchOnDescription: true }))?.uri;
}

/** The notebook of a right-clicked item: itself, or the one a note is in. */
function dirOf(node?: Arg): vscode.Uri | undefined {
	if (node?.scheme !== SCHEME) return undefined;
	return stateOf(node)?.vault?.lookup(node.path)?.kind === 'dir' ? node : node.with({ path: parentPath(node.path) });
}

async function newNote(node?: Arg, todo = false) {
	if (!(await ensureSomeUnlocked())) return;
	let dir = dirOf(node);
	if (!dir || !notebookAt(stateOf(dir)!.vault!, dir.path) || inTrash(dir.path)) dir = await pickNotebook(`New ${todo ? 'to-do' : 'note'} in which notebook?`, dir && stateOf(dir));
	const s = dir && stateOf(dir), what = todo ? 'New to-do' : 'New note';
	const title = s && (await vscode.window.showInputBox({ title: what, prompt: 'Title', value: what, ignoreFocusOut: true }))?.trim();
	if (!s || !title) return;
	let id = '';
	await edit(what, s, async w => { id = (await createNote(w, notebookAt(w, dir!.path)!, title, '', { isTodo: todo })).id; });
	const uri = id && noteUri(s, id);
	if (uri) await vscode.window.showTextDocument(uri, { preview: false });
}

async function newNotebook(node?: Arg) {
	if (!(await ensureSomeUnlocked())) return;
	let dir = dirOf(node);
	if (!dir || inTrash(dir.path) || inConflicts(dir.path)) dir = await pickNotebook('New notebook inside…', dir && stateOf(dir), true);
	const name = dir && (await vscode.window.showInputBox({ title: 'New notebook', prompt: 'Name', ignoreFocusOut: true }))?.trim();
	if (name) await run('New notebook', () => joplinFs.createDirectory(child(dir!, name.replace(/\//g, '∕'))));
}

async function renameItem(node?: Arg) {
	const t = target(node);
	if (!t) return;
	const current = t.e.kind === 'note' ? t.v.notes.get(t.id)!.title : t.v.folders.get(t.id)?.title ?? t.e.name;
	const title = (await vscode.window.showInputBox({ title: t.e.kind === 'note' ? 'Rename note' : 'Rename notebook', value: current, ignoreFocusOut: true }))?.trim();
	if (title && title !== current) await run('Rename', () => renameUri(t.uri, child(t.uri.with({ path: parentPath(t.uri.path) }), safeName(title, 'Untitled') + (t.e.kind === 'note' ? (isHtmlName(t.e.name) ? '.html' : '.md') : ''))));
}
/** Renames or moves through VS Code, which moves the open tabs (unsaved ones too) along, also those of notes in a notebook. */
async function renameUri(from: vscode.Uri, to: vscode.Uri) {
	const e = new vscode.WorkspaceEdit();
	e.renameFile(from, to);
	if (!(await vscode.workspace.applyEdit(e))) throw new Error('Not done: the name may be taken.');
}

async function moveItem(node?: Arg, all?: unknown) {
	const ts = targets(node, all), t = ts[0], dest = t && await pickNotebook(`Move ${many(ts)} to…`, t.s, ts.some(x => x.e.kind === 'dir'));
	if (dest) for (const x of ts.filter(x => x.s === t.s)) await run('Move', () => renameUri(x.uri, child(dest, x.e.name))); // (one by one: one taken name stops only that one)
}

async function deleteForever(node?: Arg, all?: unknown) {
	const ts = targets(node, all), t = ts[0];
	if (t && await confirm(`Delete ${many(ts)}${ts.some(x => x.e.kind === 'dir') ? ' and their contents' : ''} from every device, for good?`, 'Delete for good')) await edit('Delete', t.s, w => deletePermanently(w, ...ts.filter(x => x.s === t.s).map(x => x.id)));
}

async function emptyTrashCommand(node?: Arg) {
	const s = await pickOne(node, 'Empty the trash of which sync folder?', unlockedStates()), trash = s?.vault?.unlocked ? s.vault.lookup(`/${TRASH_DIR}`) : undefined;
	const count = trash?.kind === 'dir' ? trash.children.size : 0;
	if (s && !count) vscode.window.showInformationMessage('The Trash is empty.');
	else if (s && await confirm(`Delete the ${count} item(s) in the Trash from every device, for good?`, 'Empty Trash')) await run('Empty Trash', async () => { ensureWritable(rootUri(s), s); await emptyTrash(s); });
}

/** A quick pick that resolves with the accepted items (undefined if dismissed). */
function quickPick<T extends vscode.QuickPickItem>(qp: vscode.QuickPick<T>): Promise<readonly T[] | undefined> {
	return new Promise(resolve => {
		qp.onDidAccept(() => { resolve(qp.selectedItems); qp.hide(); });
		qp.onDidHide(() => { resolve(undefined); qp.dispose(); });
		qp.show();
	});
}

/** A note's tags: tick existing ones, or type to add a new one. */
async function editTags(node?: Arg) {
	const t = target(node);
	if (t?.e.kind !== 'note') return vscode.window.showInformationMessage('Choose a note to tag.');
	type Item = vscode.QuickPickItem & { title: string };
	const qp = vscode.window.createQuickPick<Item>(), current = new Set(t.v.tagsOfNote(t.id).map(x => x.id));
	const tags = [...t.v.tags.values()].sort((a, b) => a.title.localeCompare(b.title)), base: Item[] = tags.map(x => ({ label: x.title, title: x.title }));
	Object.assign(qp, { canSelectMany: true, title: `Tags of "${t.v.notes.get(t.id)!.title}"`, placeholder: 'Tick the tags; type to add a new one', items: base });
	qp.selectedItems = base.filter((_, i) => current.has(tags[i].id));
	qp.onDidChangeValue(val => {
		const text = val.trim(), selected = qp.selectedItems, added = selected.filter(x => !base.includes(x));
		const isNew = text && ![...base, ...added].some(b => b.title.toLowerCase() === text.toLowerCase());
		qp.items = [...(isNew ? [{ label: `$(add) New tag "${text}"`, title: text, alwaysShow: true }] : []), ...added, ...base];
		qp.selectedItems = qp.items.filter(i => selected.includes(i));
	});
	const picked = await quickPick(qp);
	if (picked) await edit('Tags', t.s, w => setNoteTags(w, t.id, picked.map(i => i.title)));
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

/** "Copy Link": the note as a Joplin link, [Title](:/id), to paste into another note. */
async function copyLink(node?: Arg) {
	const { n } = noteOf(node);
	if (!n) return vscode.window.showInformationMessage('Choose a note.');
	await vscode.env.clipboard.writeText(`[${n.title.replace(/[[\]]/g, '')}](:/${n.id})`);
	vscode.window.setStatusBarMessage(`Copied a link to "${n.title}"`, 3000);
}

/** Moves a note up or down among its notebook's notes, in Joplin's custom order (offering to switch to it). */
async function moveInOrder(by: number, node?: Arg) {
	const { t, n } = noteOf(node);
	if (!t || !n || n.deletedTime) return vscode.window.showInformationMessage('Choose a note in a notebook.');
	if (t.v.pinned.has(n.id)) { // among the pins, in their own order (whatever the notes' order)
		const pins = t.v.pinsIn(n.parentId), i = pins.indexOf(n.id);
		if (!pins[i + by]) return vscode.window.setStatusBarMessage(`"${n.title}" is already the ${by < 0 ? 'first' : 'last'} pinned note.`, 4000); // (as Move Up / Down: no dragging in the Explorer)
		return edit('Order', t.s, w => placePins(w, [n.id], pins[by < 0 ? i - 1 : i + 2]));
	}
	if (sortOptions().notesField !== 'custom') {
		if (!(await vscode.window.showInformationMessage('Notes are in a fixed order. Use Joplin\'s custom order, to arrange them yourself?', 'Use Custom Order'))) return;
		await cfg().update('notes.sortBy', 'custom', vscode.ConfigurationTarget.Global);
	}
	// Among the notes it is listed with: with "uncompleted to-dos on top", those to-dos and the other notes are apart (pinned ones too).
	const v = t.v, apart = (x: Note) => sortOptions().uncompletedTodosOnTop && x.isTodo && !x.todoCompleted;
	const siblings = [...v.notes.values()].filter(x => x.parentId === n.parentId && !x.deletedTime && !x.isConflict && !v.pinned.has(x.id) && apart(x) === apart(n)).sort((a, b) => (b.order - a.order) || (b.createdTime - a.createdTime)); // (Joplin's custom order)
	const i = siblings.findIndex(x => x.id === n.id), other = siblings[i + by];
	if (!other) return vscode.window.setStatusBarMessage(`"${n.title}" is already ${by < 0 ? 'first' : 'last'}${apart(n) ? ' among the uncompleted to-dos (they stay on top)' : ''}.`, 4000);
	// Swapped, as Joplin does (higher comes first); with equal values, just past the neighbour.
	await edit('Order', t.s, async w => {
		if (n.order !== other.order) { await updateItem(w, n.id, { order: other.order }); await updateItem(w, other.id, { order: n.order }); }
		else await updateItem(w, n.id, { order: other.order - by });
	});
}

/** Pins notes to the top of their notebooks, whatever the order, or unpins them (if all are pinned): Joplin's tag "pinned", so on every device, and in Joplin by that tag too. */
async function togglePin(node?: Arg, all?: unknown) {
	const ts = targets(node, all).filter(x => x.e.kind === 'note'), t = ts[0], pin = ts.some(x => !t.v.pinned.has(x.id));
	if (!t) return vscode.window.showInformationMessage('Choose a note.');
	await edit(pin ? 'Pin' : 'Unpin', t.s, async w => { // (the tag found or made once: what is written here is in the vault's lists only after)
		const tag = pin ? w.pinTags()[0] ?? await createTag(w, PIN_TAG) : undefined;
		for (const x of ts.filter(x => x.s === t.s)) {
			if (tag) { if (!w.pinned.has(x.id)) await writeItem(w, newItem(TYPE_NOTE_TAG, undefined, undefined, { note_id: x.id, tag_id: tag.id })); }
			else for (const g of w.pinTags()) { const nt = w.noteTagIds.get(`${x.id} ${g.id}`); if (nt) await removeItem(w, nt); }
		}
	});
}

async function toggleTodo(node?: Arg) {
	const { t, n } = noteOf(node);
	if (t && n) await edit('To-do', t.s, w => updateItem(w, n.id, n.isTodo ? { todoCompleted: !n.todoCompleted } : { isTodo: true }));
}

const dueText = (ms: number) => { const d = new Date(ms), p = (x: number) => String(x).padStart(2, '0'); return `${d.getFullYear()}-${p(d.getMonth() + 1)}-${p(d.getDate())} ${p(d.getHours())}:${p(d.getMinutes())}`; };

/** A to-do's due date, as in Joplin (a note gets one by becoming a to-do). VS Code reminds when it comes, while unlocked. */
async function setDueDate(node?: Arg) {
	const { t, n } = noteOf(node);
	if (!t || !n) return vscode.window.showInformationMessage('Choose a note.');
	const text = await vscode.window.showInputBox({ title: `Due date of "${n.title}"`, value: n.todoDue ? dueText(n.todoDue) : '', ignoreFocusOut: true,
		prompt: 'E.g. 2026-12-20 14:30, tomorrow 9:00, +3d, +2h. Empty: no due date.',
		validateInput: v => { const ms = parseDue(v); return ms === undefined ? 'Not understood: try 2026-12-20 14:30, today 18:00, tomorrow, +3d' : { message: ms ? `Due ${new Date(ms).toLocaleString()}` : 'No due date', severity: vscode.InputBoxValidationSeverity.Info }; } });
	const ms = text === undefined ? undefined : parseDue(text);
	if (ms !== undefined) await edit('Due date', t.s, w => updateItem(w, n.id, { todoDue: ms, ...(n.isTodo ? {} : { isTodo: true }) }));
}

let alarmsFrom = Date.now();
/** Every 20 s: to-dos that fell due since (not done, not in the Trash) are announced once. */
function announceDue() {
	const now = Date.now();
	for (const s of unlockedStates()) for (const n of s.vault!.notes.values()) {
		if (!n.isTodo || n.todoCompleted || n.deletedTime || n.todoDue <= alarmsFrom || n.todoDue > now) continue;
		vscode.window.showInformationMessage(`To-do due: "${n.title}"`, 'Open', 'Mark as Done').then(a => {
			const uri = noteUri(s, n.id);
			if (a === 'Open' && uri) vscode.window.showTextDocument(uri, { preview: false }); else if (a && uri) toggleTodo(uri);
		});
	}
	alarmsFrom = now;
}

// Earlier versions open read-only at joplin-version://<sync folder>/<note>/<revision>/<title>, decrypted in memory only.
const VERSION_SCHEME = 'joplin-version', versionTexts = new Map<string, string>();
const versionsProvider: vscode.TextDocumentContentProvider = { provideTextDocumentContent: uri => versionTexts.get(uri.toString()) ?? 'Locked.' };

/** "Note History…": the note's earlier versions (newest first) to compare with the current one, or to bring back (undoably). */
async function showHistory(node?: Arg) {
	const { t, n } = noteOf(node);
	if (!t || !n) return vscode.window.showInformationMessage('Choose a note.');
	const revs = await vscode.window.withProgress({ location: vscode.ProgressLocation.Notification, title: `Reading the history of "${n.title}"` }, () => t.v.revisionsOf(n.id));
	if (!revs.length) return vscode.window.showInformationMessage(`No earlier versions of "${n.title}" in the sync folder. Joplin's desktop and mobile apps keep them (Joplin: Note History).`);
	type Item = vscode.QuickPickItem & { i: number };
	const restore = { iconPath: new vscode.ThemeIcon('discard'), tooltip: 'Bring back this version (Ctrl+Z in the note undoes it)' };
	let last: { id: string; title: string; body: string } | undefined; // (each version from the one before: every patch applied once, not again for each later version)
	const items: Item[] = []; // (newest first; damaged ones left out; a pause after each: ~0.2 s for a 100 MB note's)
	for (const [i, r] of revs.entries()) { await pause(); const x = revisionText(revs, i, last); last = x && { id: r.id, ...x };
		if (x) items.unshift({ i, label: new Date(r.time).toLocaleString(), description: x.title !== n.title ? x.title : '', detail: `${x.body.length} characters: ${x.body.substring(0, 400).replace(/\s+/g, ' ').substring(0, 80)}`, buttons: [restore] }); }
	if (!items.length) return vscode.window.showWarningMessage(`The earlier versions of "${n.title}" in the sync folder are damaged and can't be shown.`);
	const qp = vscode.window.createQuickPick<Item>();
	Object.assign(qp, { title: `History of "${n.title}"`, placeholder: 'Choose a version to compare with the current one', items, matchOnDetail: true });
	const open = async (item: Item, bringBack: boolean) => {
		qp.hide();
		const x = revisionText(revs, item.i)!, current = noteUri(t.s, n.id);
		if (!current || !t.v.unlocked) return;
		if (bringBack) {
			const doc = await vscode.workspace.openTextDocument(current), ed = new vscode.WorkspaceEdit();
			ed.replace(current, new vscode.Range(doc.positionAt(0), doc.positionAt(doc.getText().length)), x.body);
			if (await vscode.workspace.applyEdit(ed)) { await vscode.window.showTextDocument(doc); vscode.window.showInformationMessage(`Brought back the version of ${item.label}. Ctrl+Z in the note undoes it.`); }
			return;
		}
		await compareVersion(t.s, n, revs, item.i, x);
	};
	qp.onDidAccept(() => { if (qp.selectedItems[0]) background(open(qp.selectedItems[0], false)); });
	qp.onDidTriggerItemButton(e => background(open(e.item, true)));
	qp.onDidHide(() => qp.dispose());
	qp.show();
}

/** "Show Info": a note's or notebook's details, in the Markdown preview (a page kept in memory while shown; links open their notes and attachments). */
async function showInfo(node?: Arg) {
	const t = target(node);
	if (!t) return vscode.window.showInformationMessage('Choose a note or a notebook.');
	const text = await vscode.window.withProgress({ location: vscode.ProgressLocation.Window, title: `Reading "${t.e.name}"` }, () => infoText(t.v, t.id));
	const uri = vscode.Uri.from({ scheme: SCHEME, authority: t.s.id, path: `/.info/${t.id}/${safeName(noteTitleOf(t.e.name), 'Untitled')} (info).md` });
	versionTexts.set(uri.toString(), text);
	await vscode.commands.executeCommand('markdown.showPreview', uri);
}

/** An earlier version beside the note as it is now (its text kept in memory while shown). */
async function compareVersion(s: VState, n: Note, revs: Revision[], i: number, x = revisionText(revs, i)) {
	const current = noteUri(s, n.id);
	if (!x || !current) return;
	const uri = vscode.Uri.from({ scheme: VERSION_SCHEME, authority: s.id, path: `/${n.id}/${revs[i].id}/${safeName(x.title, 'Untitled')}.md` });
	versionTexts.set(uri.toString(), x.body);
	await vscode.commands.executeCommand('vscode.diff', uri, current, `${n.title}: ${new Date(revs[i].time).toLocaleString()} ↔ now`);
}
/** From a history entry clicked in "Show Info": a note's earlier version (by its ID), beside the note as it is now. */
async function openVersion(noteId: string, revisionId: string) {
	const s = unlockedStates().find(x => x.vault!.notes.has(noteId)), n = s?.vault!.notes.get(noteId);
	const revs = n ? await s!.vault!.revisionsOf(noteId) : [], i = revs.findIndex(r => r.id === revisionId);
	if (i >= 0) await compareVersion(s!, n!, revs, i); else vscode.window.showInformationMessage('That version is no longer in the sync folder.');
}

/** On a note in a tag's folder in Tags: removes that tag from the note. */
async function removeTagFromNote(node?: Arg) {
	const s = node && stateOf(node), v = s?.vault?.unlocked ? s.vault : undefined, e = v?.lookup(node!.path), tagId = v && e?.kind === 'note' ? tagAt(v, parentPath(node!.path)) : undefined;
	if (s && v && tagId && e?.kind === 'note') await edit('Remove tag', s, w => setNoteTags(w, e.noteId, v.tagsOfNote(e.noteId).filter(x => x.id !== tagId).map(x => x.title)));
}

/** A notebook's icon, as Joplin sets it: an emoji (picked, typed or pasted), or none. */
async function setNotebookIcon(node?: Arg) {
	const t = target(node);
	if (t?.e.kind !== 'dir') return vscode.window.showInformationMessage('Choose a notebook.');
	type Item = vscode.QuickPickItem & { value: string };
	const qp = vscode.window.createQuickPick<Item>();
	const base: Item[] = [{ label: '$(close) No icon', value: '' }, ...'📁 📂 📒 📓 📔 📕 📗 📘 📙 📚 📝 🗂️ 💼 🏠 🏢 💡 ⭐ ❤️ ✅ 📌 🔒 🔬 💻 🎓 🎨 🎵 ✈️ 🛒 💰 🍳 🏃 🌱 🐛 🚀 🧪 📅'.split(' ').map(c => ({ label: c, value: c }))];
	Object.assign(qp, { title: `Icon of "${t.e.name}"`, placeholder: 'Pick an emoji, or type or paste any emoji', items: base });
	qp.onDidChangeValue(val => {
		const text = val.trim();
		qp.items = text.length <= 16 && /^[\p{Extended_Pictographic}\p{Regional_Indicator}]/u.test(text) ? [{ label: text, description: 'use this', value: text, alwaysShow: true }, ...base] : base;
	});
	const picked = (await quickPick(qp))?.[0];
	if (picked) await edit('Notebook icon', t.s, w => updateItem(w, t.id, { icon: picked.value ? JSON.stringify({ emoji: picked.value, name: '', type: 1, dataUrl: '' }) : '' }));
}

// Conflicts: a conflicting version (in Conflicts) is a copy of a note, made when the note changed on two devices
// before they synced; the note itself holds the current version.

/** The conflicting version a command is for (right-clicked, or in the active editor, also the right side of a diff), with its note. */
function conflictOf(arg?: Arg): { t: Target; copy: Note; current?: Note } | undefined {
	const t = target(arg), copy = t?.e.kind === 'note' ? t.v.notes.get(t.id) : undefined;
	if (t && copy?.isConflict) return { t, copy, current: original(t.v, copy) };
	vscode.window.showInformationMessage(`Choose a note in ${CONFLICTS_DIR}.`);
}

/** VS Code's diff view: the current version (the note) on the left, the conflicting version on the right. */
async function compareConflict(arg?: Arg) {
	const c = conflictOf(arg);
	if (!c) return;
	const other = c.current ?? c.t.v.notes.get(c.copy.conflictOriginalId); // or the note in the Trash
	if (!other) return vscode.window.showInformationMessage(`"${c.copy.title}": note deleted for good; nothing to compare.`);
	const left = noteUri(c.t.s, other.id), right = noteUri(c.t.s, c.copy.id);
	if (left && right) await vscode.commands.executeCommand('vscode.diff', left, right, `${other.title}: ${c.current ? 'current' : 'deleted'} version ↔ conflicting version`);
}

/** Puts the conflicting version's text into the note, and the conflicting version in the Trash; without a note, it becomes the note. */
async function keepConflict(arg?: Arg) {
	const c = conflictOf(arg);
	if (!c) return;
	const { t, copy, current } = c, before = noteUri(t.s, copy.id);
	if (!current) {
		await edit('Use this version', t.s, w => updateItem(w, copy.id, { notConflict: true }));
		return vscode.window.showInformationMessage(`"${copy.title}" is an ordinary note again.`);
	}
	if (!(await confirm(`Replace "${current.title}" with this version?`, 'Use This Version'))) return;
	await edit('Use this version', t.s, async w => {
		await updateItem(w, current.id, { body: copy.body, ...(copy.title !== current.title ? { title: copy.title } : {}) });
		await trash(w, copy.id);
	});
	await afterConflict(t.s, before, current);
}

/** Keeps the current version: the conflicting version goes to the Trash. */
async function discardConflict(arg?: Arg) {
	const c = conflictOf(arg);
	if (!c) return;
	const before = noteUri(c.t.s, c.copy.id);
	await edit('Discard this version', c.t.s, w => trash(w, c.copy.id));
	await afterConflict(c.t.s, before, c.current);
}

async function afterConflict(s: VState, before?: vscode.Uri, current?: Note) {
	if (before) await closeTabs(u => u.toString() === before.toString());
	const uri = current && noteUri(s, current.id);
	if (uri) await vscode.window.showTextDocument(uri, { preview: false });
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

/**
 * The previous or next note visible in the Explorer: it moves the Explorer's focus row by row (collapsed notebooks stay
 * collapsed) and opens the first note it reaches; folders are skipped. At the end it starts again from the other end.
 */
let stepping = false;
async function stepNote(by: number) {
	const uri = vscode.window.activeTextEditor?.document.uri, s = uri?.scheme === SCHEME ? stateOf(uri) : undefined;
	if (!s?.vault?.unlocked || stepping) return;
	stepping = true;
	const cmd = (c: string, ...a: unknown[]) => vscode.commands.executeCommand(c, ...a), now = () => vscode.window.activeTextEditor?.document.uri.toString();
	try {
		await cmd('revealInExplorer', uri); // focuses the note's row
		const dirs = (d: DirEntry): number => [...d.children.values()].reduce((n, e) => n + (e.kind === 'dir' ? 1 + dirs(e) : 0), 0);
		const rows = unlockedStates().reduce((n, x) => n + 1 + dirs(x.vault!.lookup('/') as DirEntry), 1); // more than the folder rows between two notes
		for (let i = 0; i < 2 * rows; i++) {
			await cmd(i === rows ? (by > 0 ? 'list.focusFirst' : 'list.focusLast') : by > 0 ? 'list.focusDown' : 'list.focusUp'); // then, past the end, round
			await cmd('filesExplorer.openFilePreserveFocus'); // (opens files only)
			if (now() !== uri!.toString()) break;
		}
	} finally {
		stepping = false;
		await cmd('workbench.action.focusActiveEditorGroup');
	}
}

/** Folds or unfolds every notebook, or every tag, in the Explorer (alternately: first folds). */
const folded = new Map<string, boolean>();
async function foldAll(tags: boolean) {
	const fold = !folded.get(String(tags)), cmd = (...a: unknown[]) => vscode.commands.executeCommand(...a as [string]);
	folded.set(String(tags), fold);
	if (fold) await cmd('workbench.files.action.focusFilesExplorer'); // list.collapse acts on the focused list
	for (const s of unlockedStates()) {
		const dirs: [string, DirEntry][] = [];
		const walk = (d: DirEntry, p: string) => { for (const e of d.children.values()) if (e.kind === 'dir' && (tags ? e.tagId : e.folderId)) { dirs.push([`${p}/${e.name}`, e]); walk(e, `${p}/${e.name}`); } };
		walk(s.vault!.lookup(tags ? `/${TAGS_DIR}` : '/') as DirEntry, tags ? `/${TAGS_DIR}` : '');
		// Folding goes from the innermost folder out; unfolding shows a folder's first item, which opens the folders above it.
		for (const [p, d] of fold ? dirs.reverse() : dirs) {
			const first = [...d.children.values()].find(e => !e.hidden);
			if (fold) { await cmd('revealInExplorer', uriIn(s, p)); await cmd('list.collapse'); } else if (first) await cmd('revealInExplorer', uriIn(s, `${p}/${first.name}`));
		}
	}
}

// ---------------------------------------------------------------- For tests

export const __test = { setVault: (v: Vault, id: string) => { states.clear(); states.set(id, { id, folder: v.folder, name: id, vault: v }); },
	setContext: (c: vscode.ExtensionContext) => { context = c; output = { appendLine: () => undefined } as unknown as vscode.OutputChannel; }, flush: () => flushPending(),
	lock: (id: string) => lockState(states.get(id)!), refresh: (id: string) => refresh(states.get(id)!, false), workspaceSettings, nav: { stepHeading, stepNote, foldAll }, dropped, links: linkCompletions,
	order: moveInOrder, pin: togglePin, backlinks, page, goTo: quickSearch, newMasterKey, vault: (id: string) => states.get(id)?.vault,  unlocking: (id: string, p: Promise<void>) => { states.get(id)!.unlocking = p; }, os: { toggle: toggleOsUnlock, unlock: (id: string) => unlock(states.get(id)!), unlocked: (id: string) => !!states.get(id)?.vault?.unlocked } };

// ---------------------------------------------------------------- Activation

export function activate(ctx: vscode.ExtensionContext) {
	context = ctx;
	output = vscode.window.createOutputChannel('Elite Syncopations (Joplin Sync)');
	const command = (name: string, fn: (...args: any[])=> unknown) => vscode.commands.registerCommand(`eliteSyncopations.${name}`, fn); // eslint-disable-line @typescript-eslint/no-explicit-any
	ctx.subscriptions.push(output, fileChanges, notesChanged,
		vscode.workspace.registerFileSystemProvider(SCHEME, joplinFs = new JoplinFs(), { isCaseSensitive: true }),
		vscode.window.registerFileDecorationProvider(new JoplinDecorations()),
		command('openWorkspace', openWorkspace), command('saveWorkspaceAs', saveWorkspaceAs), command('createVault', createVault),
		command('addSyncFolder', async () => { const s = await addSyncFolder(); if (s) await unlock(s); }));

	// A raw sync folder added to a workspace: offer to show it decrypted instead (anything written into it, such as a
	// .vscode folder, would be synced to the other devices).
	const offerDecrypted = async (added: readonly vscode.WorkspaceFolder[]) => {
		for (const f of added.filter(x => x.uri.scheme === 'file' && isJoplinSyncFolder(x.uri.fsPath))) {
			if (!(await confirm(`"${f.name}" is a Joplin sync folder; anything VS Code writes there syncs. Show its notes instead?`, 'Show decrypted notes'))) continue;
			const all = vscode.workspace.workspaceFolders || [], index = all.findIndex(w => w.uri.toString() === f.uri.toString());
			if (all.length === 1) await openNotesWindow({ folder: f.uri.fsPath, name: f.name }, true); // (would make this window all-virtual)
			else if (index >= 0) vscode.workspace.updateWorkspaceFolders(index, 1, { uri: folderUri(f.uri.fsPath), name: f.name });
		}
	};
	let notesActive = false;
	const activateIfNotes = () => { if (!notesActive && (vscode.workspace.workspaceFolders || []).some(f => f.uri.scheme === SCHEME)) { notesActive = true; activateNotes(command); } };
	ctx.subscriptions.push(vscode.workspace.onDidChangeWorkspaceFolders(e => { background(offerDecrypted(e.added)); syncStates(); activateIfNotes(); }));
	background(offerDecrypted(vscode.workspace.workspaceFolders || []));
	syncStates();
	activateIfNotes(); // otherwise (e.g. started by the Markdown preview, which loads every preview plugin) only the commands above exist
	return { extendMarkdownIt: markdownItPlugin };
}

/** Everything a workspace showing Joplin sync folders needs. */
// eslint-disable-next-line @typescript-eslint/no-explicit-any
function activateNotes(command: (name: string, fn: (...args: any[])=> unknown)=> vscode.Disposable) {
	vscode.commands.executeCommand('setContext', 'eliteSyncopations.active', true);
	ensureWorkspaceSettings();
	nativeSearchOn = registerNativeSearch();
	vscode.commands.executeCommand('setContext', 'eliteSyncopations.nativeSearch', nativeSearchOn);
	panel = new Panel();
	const view = vscode.window.createTreeView('eliteSyncopations.panel', { treeDataProvider: panel, showCollapseAll: true });
	const id = (arg: unknown) => (typeof arg === 'string' ? arg : arg instanceof vscode.Uri && arg.scheme === SCHEME ? arg.authority : (arg as { s?: VState })?.s?.id);
	const onState = (fn: (s: VState)=> unknown) => (arg: unknown) => { const s = states.get(id(arg) || ''); if (s) fn(s); };
	context.subscriptions.push(view, tagStatus = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left, 49),
		statusItem = Object.assign(vscode.window.createStatusBarItem('eliteSyncopations.syncStatus', vscode.StatusBarAlignment.Left, 50), { name: 'Elite Syncopations (Joplin Sync) status', command: 'eliteSyncopations.showLog' }),
		vscode.languages.registerDocumentLinkProvider({ scheme: SCHEME }, noteLinks), vscode.workspace.registerTextDocumentContentProvider(VERSION_SCHEME, versionsProvider),
		vscode.workspace.onDidCloseTextDocument(d => { if (d.uri.scheme === VERSION_SCHEME || infoPage(d.uri) !== undefined) versionTexts.delete(d.uri.toString()); }), // (an earlier version's text: kept only while shown)
		vscode.languages.registerCompletionItemProvider({ scheme: SCHEME }, linkCompletions, '[', '/'),
		vscode.languages.registerDocumentDropEditProvider({ scheme: SCHEME }, { provideDocumentDropEdits: async (doc, _p, dt) => { const t = await dropped(doc, dt); return t === undefined ? undefined : new vscode.DocumentDropEdit(t); } }),
		...registerPaste(),
		command('unlock', () => unlockCommand()), command('unlockWithPassword', (a?: unknown) => { const s = states.get(id(a) || ''); return s ? unlock(s, true) : unlockCommand(true); }),
		command('unlockFolder', onState(s => unlock(s))), command('lockFolder', onState(s => { forget(s.id); lockState(s); })),
		command('lock', () => { forget(); lockAll('Notes locked and cleared from memory.'); }),
		command('refresh', async () => { touch(); for (const s of unlockedStates()) await refresh(s, true); }),
		command('search', quickSearch), command('searchAll', searchAll), command('clearSearch', () => panel!.run('', panel!.options)),
		command('enableNativeSearch', setUpNativeSearch), command('showLog', () => output.show(true)), command('deleteCache', () => deleteCaches()),
		command('setUpPasskey', a => addPasskey(id(a))), command('managePasskeys', a => managePasskeys(id(a))), command('toggleOsUnlock', a => toggleOsUnlock(id(a))), command('changePassword', a => changePassword(id(a))), command('turnOnEncryption', a => turnOnEncryption(id(a))), command('attachFile', attachFile), command('openAttachment', openAttachment),
		command('removeSyncFolder', a => removeSyncFolder(id(a))), command('renameSyncFolder', a => renameSyncFolder(id(a))),
		command('newNote', (n?: Arg) => newNote(n)), command('newTodo', (n?: Arg) => newNote(n, true)), command('newNotebook', newNotebook),
		command('renameItem', renameItem), command('moveItem', moveItem), command('deleteForever', deleteForever), command('emptyTrash', emptyTrashCommand),
		command('trashItem', async (a?: Arg, all?: unknown) => { for (const t of targets(a, all)) await run('Move to Trash', () => joplinFs.delete(t.uri)); }),
		command('restoreItem', async (a?: Arg, all?: unknown) => { const ts = targets(a, all); if (ts[0]) await edit('Restore', ts[0].s, async w => { for (const t of ts.filter(x => x.s === ts[0].s)) await restore(w, t.id); }); }),
		command('editTags', editTags), command('toggleTodo', toggleTodo), command('togglePin', togglePin), command('setDueDate', setDueDate), command('showHistory', showHistory), command('showInfo', showInfo), command('copyLink', copyLink), command('importMarkdown', importMarkdownCommand), command('moveUp', (a?: Arg) => moveInOrder(-1, a)), command('moveDown', (a?: Arg) => moveInOrder(1, a)), command('removeTagFromNote', removeTagFromNote), command('setNotebookIcon', setNotebookIcon),
		command('cleanAttachments', cleanAttachments), command('restoreAttachments', restoreDeletedAttachments), command('exportMarkdown', exportNotes),
		command('previousHeading', () => stepHeading(-1)), command('nextHeading', () => stepHeading(1)), command('previousNote', () => stepNote(-1)), command('nextNote', () => stepNote(1)),
		command('foldNotebooks', () => foldAll(false)), command('foldTags', () => foldAll(true)),
		command('compareConflict', compareConflict), command('keepConflict', keepConflict), command('discardConflict', discardConflict),
		notesChanged.event(updateTagStatus),
		vscode.workspace.onDidChangeConfiguration(e => {
			if (e.affectsConfiguration('eliteSyncopations.cache') && !cfg().get<boolean>('cache', true)) background(deleteCaches(true));
			if (e.affectsConfiguration('eliteSyncopations.manualSave')) background(manualSaveChanged());
			if (e.affectsConfiguration('eliteSyncopations.autoSaveDelay')) background(ensureWorkspaceSettings());
			if (e.affectsConfiguration('eliteSyncopations.unlockGraceMinutes') && !cfg().get<number>('unlockGraceMinutes')) forget();
			if (e.affectsConfiguration('eliteSyncopations')) for (const s of unlockedStates()) background(changeVault(s, () => s.vault!.setSort(sortOptions())));
		}),
		vscode.extensions.onDidChange(() => background(ensureWorkspaceSettings())), // e.g. Code Spell Checker installed
		vscode.window.onDidChangeActiveTextEditor(e => {
			touch(); updateTagStatus(); panel?.update();
			const s = e?.document.uri.scheme === SCHEME ? stateOf(e.document.uri) : undefined;
			if (s) s.lastNotebook = parentPath(e!.document.uri.path);
		}),
		vscode.window.tabGroups.onDidChangeTabs(t => {
			if (t.opened.length) background(replaceRedirectedTabs());
			for (const tab of t.opened) { // (a history entry clicked in "Show Info": that version beside the note, instead)
				const m = tab.input instanceof vscode.TabInputText && tab.input.uri.scheme === SCHEME ? HISTORY_LINK.exec(tab.input.uri.path) : null;
				if (m) { background(vscode.window.tabGroups.close(tab)); background(openVersion(m[1], m[2])); }
			}
		}),
		vscode.window.onDidChangeTextEditorSelection(touch), vscode.window.onDidChangeWindowState(st => { if (st.focused) touch(); }),
		view.onDidChangeSelection(touch), view.onDidExpandElement(touch));

	// Automatic lock after inactivity; other Joplin apps syncing now.
	const timer = setInterval(() => {
		const minutes = cfg().get<number>('autoLockMinutes') ?? 15;
		if (unlockedStates().length && minutes > 0 && Date.now() - lastActivity > minutes * 60000) lockAll(`Notes locked after ${minutes} idle minutes.`);
		announceDue();
		for (const s of unlockedStates()) {
			checkOthers(s).catch(() => undefined);
			if (Date.now() - (s.fullReadAt ??= Date.now()) > 600000) refresh(s, false).catch(() => undefined); // every 10 min all files, in case the watcher missed one
		}
	}, 20000);
	context.subscriptions.push({ dispose: () => clearInterval(timer) });
	updateStatus();
	startupUnlock = new Promise(r => setTimeout(r, 500)).then(async () => { for (const s of [...states.values()]) if (!s.vault?.unlocked) await unlock(s).catch(() => undefined); }) // unlock as the notes workspace opens
		.finally(() => { startupUnlock = undefined; });
}

export async function deactivate() {
	forget();
	await flushPending().catch(() => undefined);
	for (const s of states.values()) {
		if (s.vault?.unsaved) output?.appendLine(`${s.name}: ${s.vault.unsaved} note(s) not written before closing${await keepUnsaved(s.vault) ? '; kept in the encrypted cache for the next unlock' : ''}.`);
		s.vault?.lock(); s.vault = null;
	}
}
