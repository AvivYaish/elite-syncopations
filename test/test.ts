// npm test: builds an encrypted vault in a temporary folder and checks reading, writing, conflicts, search, export,
// attachments, passkey sealing and the VS Code side (through test/stub/vscode.ts). Interop with Joplin itself was
// checked by hand with Joplin's command-line app (see the README).
import * as vscode from 'vscode';
import * as fs from 'fs';
import * as os from 'os';
import * as path from 'path';
import * as crypto from 'crypto';
import * as v8 from 'v8';
import * as http from 'http';
import * as W from '../src/extension';
import DiffMatchPatch from 'diff-match-patch';
import * as stub from 'vscode';

const sjcl = require('sjcl'), MarkdownIt = require('markdown-it');
const S = vscode as any;
let failed = 0;
const check = (name: string, ok: unknown) => { if (!ok) failed++; console.log(`${ok ? 'ok  ' : 'FAIL'} ${name}`); };
const throwsAsync = async (fn: () => Promise<unknown>, type: Function) => { try { await fn(); return false; } catch (e) { return e instanceof type; } };

/** A sync folder read anew, as another device would. */
const read = async (dir: string, pw = 'pw') => { const w = new W.Vault(dir); await w.unlock(pw); await w.load(); return w; };

(async () => {
	const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'elite-syncopations-')), dir = path.join(tmp, 'vault');
	const ctx = { globalState: { get: () => 'testclient', update: async () => undefined }, globalStorageUri: { fsPath: path.join(tmp, 'store') }, extension: { packageJSON: JSON.parse(fs.readFileSync(path.join(process.cwd(), 'package.json'), 'utf8')) } };
	W.__test.setContext(ctx as any);

	// ---- Encryption
	const key = crypto.randomBytes(32).toString('hex'), keys = new Map([['k'.repeat(32), key]]);
	check('StringV1 round trip (several chunks)', await W.decryptString(W.encryptString(key, 'k'.repeat(32), 'é'.repeat(70000)), keys) === 'é'.repeat(70000));
	check('SJCL master key (old Joplin)', await W.decryptMasterKey({ id: 'x', encryption_method: 1, content: sjcl.encrypt('pw', 'legacy key') }, 'pw') === 'legacy key');

	// ---- A new vault, filled
	await W.createEmptyVault(dir, 'pw');
	check('new vault is a sync folder', W.isJoplinSyncFolder(dir));
	const v = new W.Vault(dir);
	check('wrong password refused', await throwsAsync(() => v.unlock('nope'), Error));
	await v.unlock('pw'); await v.load();
	const ids: Record<string, string> = {};
	await W.withSyncLock(v, 'c', async () => {
		const projects = await W.createFolder(v, '', 'Projects'), personal = await W.createFolder(v, '', 'Personal');
		await W.createFolder(v, projects.id, 'Sub');
		const png = Buffer.from('89504e470d0a1a0a', 'hex'), res = W.newItem(W.TYPE_RESOURCE, 'pic.png', undefined, { mime: 'image/png', file_extension: 'png', encryption_blob_encrypted: '1', size: '8' });
		ids.res = Object.fromEntries(res.props).id;
		const { keyId, keyText } = v.writeKey();
		fs.writeFileSync(path.join(dir, '.resource', ids.res), W.encryptString(keyText, keyId, png.toString('base64')));
		await W.writeItem(v, res);
		const old = W.newItem(W.TYPE_RESOURCE, 'old.bin', undefined, { mime: 'application/octet-stream', created_time: '2000-01-01T00:00:00.000Z', updated_time: '2000-01-01T00:00:00.000Z' });
		ids.old = Object.fromEntries(old.props).id;
		fs.writeFileSync(path.join(dir, '.resource', ids.old), 'x');
		await W.writeItem(v, old);
		ids.plan = (await W.createNote(v, projects.id, 'Plan', `# One\ntext\n## Two\n![p](:/${ids.res})\n# Three\n`)).id;
		ids.diary = (await W.createNote(v, personal.id, 'Diary', `Dear diary, see [plan](:/${ids.plan}).`)).id;
		ids.todo = (await W.createNote(v, personal.id, 'Task', 'do it', { isTodo: true })).id;
		v.rebuild();
		await W.setNoteTags(v, ids.diary, ['important', 'home']);
	});
	v.rebuild();
	const paths = [...v.notePaths.values()];
	check('notes at their notebooks', paths.includes('/Projects/Plan.md') && paths.includes('/Personal/Diary.md'));
	check('tags as folders', !!v.lookup('/# Tags/important/Diary.md') && v.tagsOfNote(ids.diary).length === 2);

	// ---- Read back by a second reader; cache
	const v2 = await read(dir);
	check('a second reader sees the same notes', v2.notes.get(ids.plan)?.body === v.notes.get(ids.plan)?.body);
	check('attachment decrypts', (await v2.resourceData(ids.res)).toString('hex') === '89504e470d0a1a0a');
	const cache = path.join(tmp, 'cache.bin');
	await v2.saveCache(cache);
	const v3 = new W.Vault(dir); await v3.unlock('pw');
	check('encrypted cache loads', await v3.loadCache(cache));
	await v3.load();
	check('cached unlock reads nothing', v3.lastReadCount === 0 && v3.notes.size === v.notes.size);
	v3.setDraft(ids.diary, 'unwritten diary'); v3.setDraft(ids.todo, 'unwritten task'); await v3.saveCache(cache); // closed before writing
	await W.withSyncLock(v2, 'other', () => W.updateItem(v2, ids.todo, { body: 'task changed elsewhere' }));
	const v4 = new W.Vault(dir); await v4.unlock('pw'); await v4.loadCache(cache); await v4.load();
	check('unsaved edits come back from the cache (a changed note\'s as a conflict copy)', v4.restoreUnsaved().join() === ids.diary && v4.notes.get(ids.diary)?.body === 'unwritten diary'
		&& v4.orphans.length === 1 && v4.orphans[0].body === 'unwritten task');

	// Two windows (two lock names): each sees the other writing; neither removes the other's lock
	const otherLock = path.join(dir, 'locks', '1_1_bbbb.json');
	fs.writeFileSync(otherLock, '{}'); // (the other window, writing)
	let seen: string[] = [];
	await W.withSyncLock(v, 'aaaa', async () => { seen = await W.otherClients(dir, 'bbbb'); });
	check('two windows: each sees the other, and each lock is its own', seen.length === 1 && fs.existsSync(otherLock) && fs.readdirSync(path.join(dir, 'locks')).join() === '1_1_bbbb.json');
	fs.rmSync(otherLock);
	// ---- Conflicts and locks
	await W.withSyncLock(v2, 'other', () => W.updateItem(v2, ids.plan, { body: 'changed elsewhere' }));
	check('a stale write is refused', await throwsAsync(() => W.withSyncLock(v, 'c', () => W.updateItem(v, ids.plan, { body: 'mine' })), W.ConflictError));
	await v.load();
	await W.withSyncLock(v, 'c', () => W.saveConflictCopy(v, v.notes.get(ids.plan)!, 'mine'));
	v.rebuild();
	check('conflicting version in Conflicts', !!v.lookup('/⚠ Conflicts/Plan.md'));
	fs.writeFileSync(path.join(dir, 'locks', '2_1_x.json'), '{}');
	check('an exclusive lock blocks writing', await throwsAsync(() => W.withSyncLock(v, 'c', async () => undefined), W.LockedVaultError));
	fs.rmSync(path.join(dir, 'locks', '2_1_x.json'));
	await W.withSyncLock(v, 'c', () => W.updateItem(v, ids.plan, { body: `# One\ntext\n## Two\n![p](:/${ids.res})\n# Three\n` }));
	await W.withSyncLock(v, 'c', () => W.trash(v, ids.todo));
	v.rebuild();
	check('trash', !!v.lookup('/🗑 Trash/Task.md'));

	// ---- Reading only the files a watcher reported (and new ones)
	await W.withSyncLock(v2, 'other', async () => { await v2.load(); await W.updateItem(v2, ids.diary, { body: 'changed by another device' }); });
	await v.load(undefined, new Set());
	const unseen = v.notes.get(ids.diary)!.body !== 'changed by another device';
	await v.load(undefined, new Set([`${ids.diary}.md`]));
	check('partial read: only the reported files', unseen && v.notes.get(ids.diary)!.body === 'changed by another device');
	await W.withSyncLock(v, 'c', () => W.updateItem(v, ids.diary, { body: 'Dear diary, see [plan](:/' + ids.plan + ').' })); v.rebuild();

	// ---- Search
	const o = { caseSensitive: false, wholeWord: false, regex: false, includeTrash: false };
	check('search finds text', (await W.searchNotes(v, 'diary', o)).notes.length === 1);
	check('whole word', (await W.searchNotes(v, 'dear', { ...o, wholeWord: true })).total === 1 && (await W.searchNotes(v, 'dea', { ...o, wholeWord: true })).total === 0);
	check('bad regex reported', !!(await W.searchNotes(v, '(', { ...o, regex: true })).error);
	const same = async (q: string) => JSON.stringify(await W.searchNotes(v, q, o)) === JSON.stringify(await W.searchNotes(v, q.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'), { ...o, regex: true }));
	check('regex search (in a worker) finds the same as text search', await same('diary') && await same('e') && (await W.searchNotes(v, 'De.r', { ...o, regex: true })).total === 1);
	const hits = (q: string, text: string) => [...text.matchAll(W.buildRegex(q, { ...o, regex: true }))].map(m => `${m.index}:${m[0]}`).join();
	const plain = (q: string, text: string) => [...text.matchAll(new RegExp(q, 'gui'))].map(m => `${m.index}:${m[0]}`).join(), sample = 'ab foo x\nfoo\r\n\nxa foo afoo\u2028b';
	const longLine = `${'iVBORw0KGgo'.repeat(4500)}\nthe foo`, t1 = Date.now(), fast = hits('.*foo', longLine), took = Date.now() - t1;
	check('a leading ".*" is tried only at line starts: the same matches, fast on a long line', ['.*foo', '.+o', '.*\\w+', '.*fo+|b', '.*a\\.?'].every(q => hits(q, sample) === plain(q, sample))
		&& W.buildRegex('.*foo', { ...o, regex: true }).source.startsWith('(?<!.)') && !W.buildRegex('.*[^a]x', { ...o, regex: true }).source.startsWith('(?<!.)')
		&& fast === plain('.*foo', longLine) && took < 200);
	v.notes.get(ids.diary)!.body += '\n' + 'a'.repeat(40) + 'b'; const t0 = Date.now();
	const slow = await W.searchNotes(v, '(a+)+$', { ...o, regex: true });
	check('a runaway regex is stopped after 3 s, not frozen', slow.truncated && !slow.notes.length && Date.now() - t0 < 4000);
	v.rebuild();
	const g = (glob: string, p: string) => W.globMatcher(glob)(p);
	check('globs', g('Projects/**', 'Projects/Plan.md') && g('*.md', 'A/B/x.md') && g('{a,b}/**', 'b/x') && g('Notes, ideas/**', 'Notes, ideas/x') && !g('Notes, ideas/**', 'ideas/x'));

	// ---- Unused attachments
	const scan = await W.scanAttachments(v, [], 86400000, Date.now() + 2 * 86400000);
	check('only the old, unused attachment', scan.unused.map(a => a.id).join() === ids.old && !scan.problems.length);
	check('unsaved text counts as use', !(await W.scanAttachments(v, [`:/${ids.old}`], 86400000, Date.now() + 2 * 86400000)).unused.length);
	check('unsaved text counts as use, also in a long text read in parts (an ID where it is cut)', !(await W.scanAttachments(v, [`${'x'.repeat((1 << 22) - 10)}:/${ids.old} ${'y '.repeat(3e6)}`], 86400000, Date.now() + 2 * 86400000)).unused.length);
	const backup = path.join(tmp, 'backup');
	await W.withSyncLock(v, 'c', () => W.deleteAttachment(v, scan.unused[0], backup));
	check('deleted', !fs.existsSync(path.join(dir, `${ids.old}.md`)));
	check('restored', (await W.restoreAttachments(v, backup)).restored === 1 && fs.existsSync(path.join(dir, '.resource', ids.old)));
	{ // A note changed on another device since it was read, now using that attachment: read again, so the attachment is kept
		const other = await read(dir); const before = other.notes.get(ids.diary)!.body;
		await W.withSyncLock(other, 'o', () => W.updateItem(other, ids.diary, { body: `${before}\n![x](:/${ids.old})` }));
		const again = await W.scanAttachments(v, [], 86400000, Date.now() + 2 * 86400000);
		check('unused attachments: a note changed elsewhere since it was read is read again (what it now uses is kept)', !again.unused.some(a => a.id === ids.old) && !again.problems.length);
		await W.withSyncLock(other, 'o', () => W.updateItem(other, ids.diary, { body: before })); await v.load();
	}

	// ---- Export
	await v.load();
	const out = path.join(tmp, 'export');
	const r = await W.exportMarkdown(v, '/', out, { attachments: true, frontMatter: true, trash: false, conflicts: false });
	const diary = fs.readFileSync(path.join(out, 'Personal', 'Diary.md'), 'utf8');
	check('export: notes and attachments', r.notes === 2 && r.attachments === 1 && fs.existsSync(path.join(out, '_resources', 'pic.png')));
	check('export: links and front matter', diary.includes('](../Projects/Plan.md)') && diary.startsWith('---\ntitle: "Diary"') && diary.includes('tags: ["home", "important"]'));
	const one = path.join(tmp, 'export-one'), r1 = await W.exportMarkdown(v, '/Personal/Diary.md', one, { attachments: true, frontMatter: true, trash: false, conflicts: false });
	const alone = fs.readFileSync(path.join(one, 'Diary.md'), 'utf8'), usesPic = diary.includes('_resources/pic.png');
	check('export of one note: just it (front matter, its attachment), a link to a note not exported left as a Joplin link', r1.notes === 1 && r1.notebooks === 0 && fs.readdirSync(one).filter(f => f !== '_resources').join() === 'Diary.md'
		&& alone.startsWith('---\ntitle: "Diary"') && /\]\(:\/[0-9a-f]{32}\)/.test(alone) && r1.attachments === (usesPic ? 1 : 0) && fs.existsSync(path.join(one, '_resources', 'pic.png')) === usesPic);

	// ---- Passkeys
	const prf = crypto.randomBytes(32);
	check('seal / unseal', W.unseal(W.seal('secret', prf), prf) === 'secret');
	check('unseal with another passkey fails', (() => { try { W.unseal(W.seal('secret', prf), crypto.randomBytes(32)); return false; } catch { return true; } })());
	for (const mode of ['unlock', 'register']) { // the page's script, written inside a template string, must parse
		const html = W.__test.page('n', { mode, salt: 'AA', credentialIds: [], promptTimeout: 1, account: W.accountName('Work </script><script>alert(1)</script> "notes"') });
		check(`passkey page (${mode}) parses, label escaped`, (() => { try { new Function(html.split(/<script[^>]*>/)[1].split('</script>')[0]); return !html.includes('<script>alert'); } catch { return false; } })());
	}

	// ---- A sync folder without encryption (Joplin's own format: e2ee off, no keys)
	const plainDir = path.join(tmp, 'plain');
	fs.mkdirSync(path.join(plainDir, '.resource'), { recursive: true });
	fs.writeFileSync(path.join(plainDir, 'info.json'), JSON.stringify({ version: 3, e2ee: { value: false, updatedTime: 0 }, activeMasterKeyId: { value: '', updatedTime: 0 }, masterKeys: [] }));
	const p = new W.Vault(plainDir);
	check('plain folder: opens without a password', await p.unlockPlain() && p.plain && !p.encrypting && !(await new W.Vault(dir).unlockPlain()));
	await W.withSyncLock(p, 'c', async () => { const f = await W.createFolder(p, '', 'Book'); await W.createNote(p, f.id, 'Hello', 'plain text'); });
	await p.load();
	const plainFiles = fs.readdirSync(plainDir).filter(f => f.endsWith('.md')).map(f => fs.readFileSync(path.join(plainDir, f), 'utf8'));
	check('plain folder: written as plain text', plainFiles.some(t => t.startsWith('Hello\n\nplain text')) && plainFiles.every(t => /encryption_applied: 0/.test(t)) && !!p.lookup('/Book/Hello.md'));
	// Damaged data: notebooks in a loop of parents (or their own parent) are shown at the top, with their notes
	const oddDir = path.join(tmp, 'odd'), fid = (c: string) => c.repeat(32);
	fs.mkdirSync(path.join(oddDir, '.resource'), { recursive: true }); fs.copyFileSync(path.join(plainDir, 'info.json'), path.join(oddDir, 'info.json'));
	for (const [i, title, parent, type] of [['a', 'Loop A', 'b', 2], ['b', 'Loop B', 'a', 2], ['c', 'Self', 'c', 2], ['e', 'Inside', 'c', 1]] as const) fs.writeFileSync(path.join(oddDir, `${fid(i)}.md`), `${title}\n\nid: ${fid(i)}\nparent_id: ${fid(parent)}\ntype_: ${type}`);
	const odd = new W.Vault(oddDir); await odd.unlockPlain(); await odd.load();
	check('notebooks in a loop are shown, with their notes', [...odd.folderPaths.values()].sort().join('|') === '/Loop A|/Loop A/Loop B|/Self' && odd.notePaths.get(fid('e')) === '/Self/Inside.md');
	// Turning encryption on (stopped after 2 items, then finished), with an attachment
	const encDir = path.join(tmp, 'plain-to-encrypt');
	fs.cpSync(plainDir, encDir, { recursive: true });
	const pe = new W.Vault(encDir); await pe.unlockPlain(); await pe.load();
	const attData = Buffer.from('plain attachment ✓'), attId = await W.withSyncLock(pe, 'c', () => W.createAttachment(pe, 'a.txt', attData));
	await throwsAsync(() => W.enableEncryption(encDir, 'c', 'enc-pass-1', path.join(tmp, 'b1.json'), d => { if (d === 3) throw new Error('stopped'); }), Error);
	await W.enableEncryption(encDir, 'c', 'enc-pass-1', path.join(tmp, 'b2.json'));
	const pe2 = await read(encDir, 'enc-pass-1');
	check('turning encryption on: every item and attachment encrypted, finished after a stop, all readable', fs.readdirSync(encDir).filter(f => f.endsWith('.md')).every(f => /encryption_applied: 1/.test(fs.readFileSync(path.join(encDir, f), 'utf8')))
		&& fs.readFileSync(path.join(encDir, '.resource', attId), 'latin1').startsWith('JED01') && (await pe2.resourceData(attId)).equals(attData)
		&& pe2.notes.size === 1 && [...pe2.notes.values()][0].body === 'plain text' && !pe2.errors.length && !(await new W.Vault(encDir).unlockPlain()));
	const info = JSON.parse(fs.readFileSync(path.join(plainDir, 'info.json'), 'utf8'));
	fs.writeFileSync(path.join(plainDir, 'info.json'), JSON.stringify({ ...info, e2ee: { value: true, updatedTime: 1 } }));
	check('plain folder: no plain writes once encryption is turned on', await throwsAsync(() => W.withSyncLock(p, 'c', () => W.createNote(p, p.folders.keys().next().value!, 'x', 'y')), W.LockedVaultError));

	// ---- VS Code side
	check('folder address round trip', W.decodeFolder(W.encodeFolder(dir)) === path.resolve(dir));
	W.__test.setVault(v, 't');
	const fsp = new W.JoplinFs(), u = (p: string) => ({ scheme: 'joplin', authority: 't', path: p }) as any;
	check('Explorer listing', fsp.readDirectory(u('/')).map(e => e[0]).join('|') === 'Personal|Projects|⚠ Conflicts|# Tags|🗑 Trash');
	{ // Go to Note: each word found in the title or the text; the line shown is the one with the first word found
		const g = await W.withSyncLock(v, 'c', () => W.createNote(v, [...v.folders.values()].find(f => !f.deletedTime)!.id, 'Goto test', 'alpha\nbeta\ngamma target here\n')); v.rebuild();
		void W.__test.quickSearch(); await new Promise(r => setTimeout(r, 0)); const qp = (stub as any).__answers.quickPick, pick = (q: string) => { qp.changed(q); return qp.items.find((i: any) => i.label === 'Goto test'); };
		const inText = pick('target'), inTitle = pick('goto'), both = pick('goto gamma'), none = pick('goto zebra');
		check('Go to Note: the line of the first word found; a title match too; every word must match', inText?.line === 2 && inText.detail === 'gamma target here' && inTitle?.line === 0 && inTitle.detail === '' && both?.line === 2 && !none);
		await W.withSyncLock(v, 'c', () => W.deletePermanently(v, g.id)); v.rebuild();
	}
	await fsp.writeFile(u('/Personal/Diary.md'), Buffer.from('edited'), { create: false, overwrite: true });
	check('an edit shows at once, as a draft', Buffer.from(fsp.readFile(u('/Personal/Diary.md'))).toString() === 'edited' && v.drafts.size === 1);
	await W.__test.flush();
	check('the draft is written', v.drafts.size === 0 && (await read(dir)).notes.get(ids.diary)!.body === 'edited');
	{ // Several devices: the note's file changed only in date (a cloud drive's app fetching it again): saved, no conflict copy; edited on another device: kept as a conflict copy
		const file = path.join(dir, `${ids.diary}.md`), copies = () => [...v.notes.values()].filter(n => n.isConflict && !n.deletedTime), c0 = copies().length;
		const onDisk = async () => (await read(dir)).notes.get(ids.diary)!.body;
		const later = new Date(Date.now() + 60000); fs.utimesSync(file, later, later);
		await fsp.writeFile(u('/Personal/Diary.md'), Buffer.from('edited again'), { create: false, overwrite: true }); await W.__test.flush();
		const dateOnly = copies().length === c0 && await onDisk() === 'edited again';
		const other = await read(dir); await W.withSyncLock(other, 'o', () => W.updateItem(other, ids.diary, { body: 'from another device' }));
		await fsp.writeFile(u('/Personal/Diary.md'), Buffer.from('mine, from this device'), { create: false, overwrite: true }); await W.__test.flush();
		const made = copies().filter(n => n.body === 'mine, from this device');
		check('several devices: a file changed only in date is saved as usual; one edited elsewhere keeps both (mine as a conflict copy)', dateOnly && made.length === 1 && await onDisk() === 'from another device');
		await W.withSyncLock(v, 'c', async () => { await W.deletePermanently(v, made[0].id); await W.updateItem(v, ids.diary, { body: 'edited' }); }); v.rebuild();
		// Typed here, edited on another device, and that read in (the folder's watcher) before this text is written: still both kept
		await fsp.writeFile(u('/Personal/Diary.md'), Buffer.from('typed before the sync'), { create: false, overwrite: true });
		const third = await read(dir); await W.withSyncLock(third, 'o', () => W.updateItem(third, ids.diary, { body: 'other device, read in first' }));
		await W.__test.refresh(W.__test.state('t')); await W.__test.flush();
		const both = copies().filter(n => n.body === 'typed before the sync');
		check('several devices: typed here, edited elsewhere and read in before this text is written: both kept', both.length === 1 && await onDisk() === 'other device, read in first');
		if (both[0]) await W.withSyncLock(v, 'c', () => W.deletePermanently(v, both[0].id));
		await W.withSyncLock(v, 'c', () => W.updateItem(v, ids.diary, { body: 'edited' })); v.rebuild();
	}
	{ // Renamed on another device while open here, then saved at its old place (the editor still there): the note gets the text, no copy is made
		const other = await read(dir);
		await W.withSyncLock(other, 'o', () => W.updateItem(other, ids.diary, { title: 'Diary renamed elsewhere' })); await W.__test.refresh(W.__test.state('t'));
		const count = v.notes.size; await fsp.writeFile(stub.Uri.from({ scheme: 'joplin', authority: 't', path: '/Personal/Diary.md' }) as any, Buffer.from('typed after the rename'), { create: true, overwrite: true }); await W.__test.flush();
		check('renamed on another device while open: saved at the old place, the note gets the text and no copy is made', v.notes.size === count && v.notes.get(ids.diary)?.body === 'typed after the rename' && v.notePaths.get(ids.diary) === '/Personal/Diary renamed elsewhere.md');
		const made = [...v.notes.values()].filter(n => n.title === 'Diary' && n.id !== ids.diary);
		if (made.length) await W.withSyncLock(v, 'c', () => W.deletePermanently(v, ...made.map(n => n.id)));
		await W.withSyncLock(v, 'c', () => W.updateItem(v, ids.diary, { title: 'Diary', body: 'edited' })); v.rebuild();
	}
	await fsp.writeFile(u('/Personal/Idea'), Buffer.from('new'), { create: true, overwrite: false });
	check('new file: .md added', !!v.lookup('/Personal/Idea.md'));
	await fsp.rename(u('/Personal/Idea.md'), u('/Projects/Idea.md'), { overwrite: false });
	await fsp.delete(u('/Projects/Idea.md'));
	check('move, then delete to the Trash', !!v.lookup('/🗑 Trash/Idea.md'));
	await fsp.rename(u('/⚠ Conflicts/Plan.md'), u('/Personal/Plan.md'), { overwrite: false });
	const moved = v.lookup('/Personal/Plan.md');
	check('out of Conflicts: an ordinary note', moved?.kind === 'note' && !v.notes.get(moved.noteId)!.isConflict);
	// Note history: revisions as Joplin's apps write them (patches from the one before, new and old patch formats), encrypted
	const dmp = new DiffMatchPatch(), texts = ['first', 'first\nsecond ✓', 'third 😀\nback\\nslash "q"\r\n\tend'], revIds: string[] = [];
	await W.withSyncLock(v, 'c', async () => { for (let i = 0; i < texts.length; i++) {
		const patch = dmp.patch_make(texts[i - 1] ?? '', texts[i]), item = W.newItem(W.TYPE_REVISION, undefined, undefined, { parent_id: revIds[i - 1] ?? '', item_type: '1', item_id: ids.plan,
			item_updated_time: String(1797000000000 + i), title_diff: W.escapeProp(JSON.stringify('[]')), metadata_diff: '{}', // (JSON-quoted, then escaped, as Joplin's serialize_format; the first one unquoted, as older data may be)
			body_diff: W.escapeProp(i === 0 ? JSON.stringify(patch) : JSON.stringify(i === 1 ? dmp.patch_toText(patch) : JSON.stringify(patch))) });
		revIds.push(item.props.find(p => p[0] === 'id')![1]); await W.writeItem(v, item);
	} });
	const revs = await (await read(dir)).revisionsOf(ids.plan);
	check('note history: every earlier version rebuilt', revs.length === 3 && revs.every((_, i) => W.revisionText(revs, i)!.body === texts[i]));
	{ let last: { id: string; title: string; body: string } | undefined; const step = revs.map((r, i) => { const x = W.revisionText(revs, i, last); last = x && { id: r.id, ...x }; return x?.body; });
		check('note history: each version built from the one before, the same as from the start', step.join('|') === texts.join('|')); }
	{ // Show Info: a note's details (times, size, tags, attachments, links both ways, history) and a notebook's
		const info = await W.infoText(v, ids.plan), book = await W.infoText(v, v.notes.get(ids.plan)!.parentId), res = [...v.resources.keys()].find(r => v.notes.get(ids.plan)!.body.includes(`:/${r}`));
		check('show info: a note (created, size, attachments as links, linked from, every history entry with its size)', /\| Created \| .+ \|/.test(info) && /\| Size \| [\d,]+ characters; .+ in the sync folder \|/.test(info)
			&& !!res && info.includes(`(:/${res})`) && info.includes(`## Linked from (${W.__test.backlinks(v, ids.plan).length})`) && /## History \(3, /.test(info) && (info.match(/\n\| .+ \| [\d,]+ \| [\d.]+ (KB|MB) \|/g) ?? []).length === 3
			&& revs.every(r => info.includes(`](../../.history/${ids.plan}/${r.id})`))); // (each a link: that version beside the note)
		const made = await W.withSyncLock(v, 'c', async () => { const f = [...v.folders.values()].find(x => !x.deletedTime)!.id, out = [];
			for (const url of ['https://example.com/a?b=1', 'javascript:alert(1)']) out.push(((await W.writeItem(v, W.newItem(W.TYPE_NOTE, `Located ${out.length}`, "Hello, world! It's a test.\nSecond line 😀", { parent_id: f, is_conflict: '0', source_url: url, latitude: '52.37000000', longitude: '4.89000000', altitude: '0.0000' }))) as { v: { id: string } }).v.id);
			return out; }); v.rebuild();
		const [located, odd] = [await W.infoText(v, made[0]), await W.infoText(v, made[1])];
		check('show info: URL (a link only if a web or mail address), location with a map link, statistics as Joplin counts them', located.includes('| URL | [https://example.com/a?b=1](<https://example.com/a?b=1>) |')
			&& located.includes('| Location | 52.37, 4.89 ([map](https://www.openstreetmap.org/?mlat=52.37&mlon=4.89#map=15/52.37/4.89)) |') && odd.includes('| URL | javascript:alert(1) |')
			&& ['| Lines | 2 |', '| Words | 8 |', '| Characters | 40 |', '| Characters excluding spaces | 33 |', '| Read time | 0 min |'].every(r => located.includes(r)));
		{ // pinned (Joplin's tag "pinned", any case): first in its notebook, whatever the order; unpinned: back in order
			const fid = [...v.folders.keys()][0], mk = (t: string) => W.withSyncLock(v, 'c', () => W.createNote(v, fid, t, t)), a = await mk('Pin A'), b = await mk('Pin B'); v.rebuild();
			const first = () => [...(v.lookup(v.folderPaths.get(fid)!) as W.DirEntry).children.values()].find(e => e.kind === 'note') as W.NoteEntry, was = v.sort;
			await W.withSyncLock(v, 'c', () => W.setNoteTags(v, a.id, ['Pinned'])); v.rebuild();
			const pinnedFirst = [was, { ...was, notesField: 'title', notesReverse: true }, { ...was, notesField: 'created', notesReverse: false }, { ...was, notesField: 'custom' }].every(o => { v.setSort(o as W.SortOptions); return first().noteId === a.id; });
			v.setSort(was); await W.withSyncLock(v, 'c', () => W.setNoteTags(v, a.id, [])); v.rebuild();
			check('pinned: first in its notebook in every order, back in order when unpinned', pinnedFirst && first().noteId !== a.id && !v.pinned.has(a.id));
			// in the order pinned; Move Up / Down among the pins, whatever the order
			const c = await mk('Pin C'), pin = async (x: W.Note) => { await new Promise(r => setTimeout(r, 3)); await W.withSyncLock(v, 'c', () => W.setNoteTags(v, x.id, ['pinned'])); v.rebuild(); };
			await pin(c); await pin(a); await pin(b);
			const pins = () => v.pinsIn(fid).map(id => v.notes.get(id)!.title).join(), listed = () => [...(v.lookup(v.folderPaths.get(fid)!) as W.DirEntry).children.values()].filter(e => e.kind === 'note').slice(0, 3).map(e => v.notes.get((e as W.NoteEntry).noteId)!.title).join();
			const pinOrder = pins() === 'Pin C,Pin A,Pin B' && listed() === pins();
			check('pins: in the order pinned, listed so', pinOrder);
			const step = async (x: W.Note, by: number) => { await W.__test.moveInOrder(by, u(v.notePaths.get(x.id)!)); return pins(); };
			const up = await step(a, -1), down = await step(a, 1), atTop = await step(c, -1);
			check('pins: Move Up / Down among the pins, whatever the order; already first: unchanged', up === 'Pin A,Pin C,Pin B' && down === 'Pin C,Pin A,Pin B' && atTop === down);
			for (const x of [a, b, c]) await W.withSyncLock(v, 'c', () => W.setNoteTags(v, x.id, []));
			v.rebuild(); made.push(a.id, b.id, c.id);
		}
		{ // counted in parts of ~4M characters (a 100 MB note): the same figures as in one go, emoji and words at the cuts included
			const long = `${'word 😀 '.repeat(524280)}${'x'.repeat(40)}\n${'ab, '.repeat(800000)}`, n9 = await W.withSyncLock(v, 'c', () => W.createNote(v, [...v.folders.keys()][0], 'Long', long)); v.rebuild();
			const all = (re: RegExp) => long.match(re)?.length ?? 0, words = all(/\S*[^\s'";:,.?¿\-!¡]\S*/g), pairs = all(/[\uD800-\uDBFF][\uDC00-\uDFFF]/g), text = await W.infoText(v, n9.id);
			check('show info: statistics of a 7M-character note counted in parts, as in one go', [`| Lines | 2 |`, `| Words | ${words.toLocaleString()} |`, `| Characters | ${(long.length - pairs).toLocaleString()} |`,
				`| Characters excluding spaces | ${(long.length - pairs - all(/\s/g)).toLocaleString()} |`].every(r => text.includes(r)));
			const z = new W.Vault(v.folder); await z.unlock('pw'); await z.load(); // (its file is 19 MB: decrypted from the file a block at a time)
			check('a long encrypted note read back from its file a block at a time: exact', fs.statSync(path.join(v.folder, `${n9.id}.md`)).size > 8 << 20 && z.notes.get(n9.id)?.body === long && !z.errors.length); z.lock();
			made.push(n9.id);
		}
		await W.withSyncLock(v, 'c', () => W.deletePermanently(v, ...made)); v.rebuild();
		check('show info: a notebook (what it holds, all levels; its attachments)', /^# Projects\n/.test(book) && /\| Notes \| \d+ \(all levels\)/.test(book) && !!res && book.includes(`(:/${res})`));
	}
	{ // Many edits in one revision, applied where each says; a patch made for a slightly different text still applied (the library's fuzzy matching)
		const old = Array.from({ length: 2000 }, (_, i) => `line ${i} ✓\n`).join(''); let edited = old; for (let k = 49; k >= 0; k--) { const at = 100 + k * 450; edited = `${edited.substring(0, at)}[edit ${k} 😀]${edited.substring(at)}`; }
		const rev = (bodyDiff: string) => [{ id: 'a', parentId: '', time: 1, titleDiff: '', bodyDiff: JSON.stringify(dmp.patch_make('', old)) }, { id: 'b', parentId: 'a', time: 2, titleDiff: '', bodyDiff }];
		const many = W.revisionText(rev(JSON.stringify(dmp.patch_make(old, edited))), 1)?.body, shifted = W.revisionText(rev(JSON.stringify(dmp.patch_make(`x${old}`, `x${edited.replace('[edit 0 😀]', '[edit 0 😀]')}`))), 1)?.body;
		check('note history: 50 edits in one version rebuilt exactly; a patch made for a slightly different text still applied', many === edited && shifted === edited);
	}
	{ const w = new W.Vault(dir); await w.unlock('pw'); const p = w.load(() => w.lock()).then(() => 'loaded', e => (e as Error).message); // (locked as it reports progress)
		check('locked during an unlock: the reading stops, nothing kept', await p === 'Vault is locked' && !w.notes.size && !w.unlocked); }
	{ // The tree is built again only when an item changed
		await v.load(); const root = v.root; await v.load(); const kept = v.root === root;
		const n = [...v.notes.values()].find(x => !x.deletedTime && !x.isConflict && v.tagsOfNote(x.id).length)!;
		await W.withSyncLock(v, 'c', () => W.updateItem(v, n.id, { title: `${n.title} 2` })); await v.load();
		check('nothing changed: the same tree; a new title: a new one', kept && v.root !== root && v.notePaths.get(n.id)!.includes(' 2') && !!v.lookup(v.notePaths.get(n.id)!));
		await W.withSyncLock(v, 'c', () => W.updateItem(v, n.id, { title: n.title })); v.rebuild();
	}

	const damaged = revs.map((r, i) => (i === 1 ? { ...r, bodyDiff: '[{"diffs":broken' } : r));
	check('note history: a damaged version (and those built on it) left out, not an error', W.revisionText(damaged, 0)?.body === texts[0] && !W.revisionText(damaged, 1) && !W.revisionText(damaged, 2));
	// Joplin's search filters
	const names = async (q: string) => (await W.searchNotes(v, W.parseFilters(q, v).text, o, { include: W.parseFilters(q, v).test })).notes.map(n => n.note.title).sort().join('|');
	check('search filters: tag, notebook (with wildcards), type, negation, any, resource, dates, and text',
		await names('tag:important') === 'Diary' && await names('tag:imp*') === 'Diary' && await names('-tag:*') === 'Plan|Plan' && await names('notebook:pers*') === 'Diary|Plan'
		&& await names('type:todo') === '' && await names('any:1 tag:home type:note') === 'Diary|Plan|Plan' && await names('resource:image/*') === 'Plan'
		&& await names('created:2000') === 'Diary|Plan|Plan' && await names('-created:2000') === '' && await names('notebook:projects Three') === 'Plan' && await names('foo:bar') === '');
	// Link suggestions as you type
	const pos = (ch: number) => ({ character: ch, translate: (_l: number, d: number) => ({ character: ch + d }) }), docOf = (line: string) => ({ uri: u('/Personal/Diary.md'), lineAt: () => ({ text: line }) });
	const closed = W.__test.links.provideCompletionItems(docOf('see [[Pla]]') as any, pos(9) as any, undefined as any, undefined as any) as any[];
	check('link suggestions: the "]]" VS Code adds for "[[" is replaced too', closed[0].range.sc.character === 11);
	const wiki = W.__test.links.provideCompletionItems(docOf('see [[Pla') as any, pos(9) as any, undefined as any, undefined as any) as any[];
	const byId = W.__test.links.provideCompletionItems(docOf('![x](:/') as any, pos(7) as any, undefined as any, undefined as any) as any[];
	check('link suggestions: [[ inserts a link, (:/ an ID (attachments too), not the note itself', wiki.some(i => i.insertText === `[Plan](:/${ids.plan})` && i.range.sl.character === 4)
		&& byId.some(i => i.insertText === ids.res) && !wiki.some(i => i.label === 'Diary') && W.__test.links.provideCompletionItems(docOf('plain text') as any, pos(10) as any, undefined as any, undefined as any) === undefined);
	// Linked from, and Joplin's custom order (Move Up / Down swap "order", keeping the user's dates)
	await W.withSyncLock(v, 'c', () => W.updateItem(v, ids.diary, { body: `see [plan](:/${ids.plan})` })); v.rebuild();
	check('linked from: notes whose text links here', W.__test.backlinks(v, ids.plan).map(n => n.title).join() === 'Diary');
	(stub as any).__settings['notes.sortBy'] = 'custom'; v.setSort({ ...v.sort, notesField: 'custom' });
	const inPersonal = () => [...v.notes.values()].filter(n => n.parentId === v.notes.get(ids.diary)!.parentId && !n.deletedTime && !n.isConflict).sort(v.compareNotes).map(n => n.id);
	const first = inPersonal()[0], userTime = v.notes.get(first)!.updatedTime;
	await W.__test.moveInOrder(1, u(v.notePaths.get(first)!));
	check('custom order: Move Down swaps with the next note, keeping its date', inPersonal()[1] === first && v.notes.get(first)!.updatedTime === userTime);
	await W.__test.moveInOrder(-1, u(v.notePaths.get(first)!));
	check('custom order: and Move Up brings it back', inPersonal()[0] === first);
	{ // Pin to Top on two selected notes (the last two): one "pinned" tag for both, both first; Move Up and Down stay among the pinned; again: unpinned
		const [x, y] = inPersonal().slice(-2), pinTags = () => v.pinTags().length;
		await W.__test.togglePin(u(v.notePaths.get(x)!), [u(v.notePaths.get(x)!), u(v.notePaths.get(y)!)]);
		const top = inPersonal().slice(0, 2).sort().join() === [x, y].sort().join(), oneTag = pinTags() === 1, second = inPersonal()[1];
		await W.__test.moveInOrder(1, u(v.notePaths.get(second)!));
		check('pin: both selected notes first, with one tag; Move Down keeps the last pinned among the pinned', top && oneTag && inPersonal()[1] === second);
		await W.__test.togglePin(u(v.notePaths.get(x)!), [u(v.notePaths.get(x)!), u(v.notePaths.get(y)!)]);
		check('pin: again, both unpinned', !v.pinned.has(x) && !v.pinned.has(y));
		await W.withSyncLock(v, 'c', () => W.deleteTag(v, v.pinTags()[0].id)); v.rebuild();
	}
	delete (stub as any).__settings['notes.sortBy']; v.setSort({ ...v.sort, notesField: 'updated' });
	// Import Markdown: a folder (folders become notebooks), front matter, links between the files, attached images
	const mdDir = path.join(tmp, 'md'), imgData = Buffer.from('89504e470d0a1a0a0000000d49484452', 'hex');
	fs.mkdirSync(path.join(mdDir, 'Projects'), { recursive: true }); fs.mkdirSync(path.join(mdDir, 'Notes')); fs.mkdirSync(path.join(mdDir, 'img'));
	fs.writeFileSync(path.join(mdDir, 'img', 'pic one.png'), imgData);
	fs.writeFileSync(path.join(mdDir, 'Projects', 'plan.md'), '---\ntitle: "Big plan"\ntags: [work, "home"]\ncreated: 2020-01-02T03:04:05.000Z\ncompleted: false\n---\nSee ![p](../img/pic%20one.png) and [other](../Notes/other.md#part), [web](https://x.org).\n');
	fs.writeFileSync(path.join(mdDir, 'Notes', 'other.md'), '\uFEFF---\n\nnot front matter\n<img src="../img/pic one.png">\n');
	fs.writeFileSync(path.join(tmp, 'secret.txt'), 'private'); fs.symlinkSync(path.join(tmp, 'secret.txt'), path.join(mdDir, 'img', 'link.txt'));
	fs.writeFileSync(path.join(mdDir, 'Notes', 'done.md'), '---\ncompleted: true\ntags: [fresh]\n---\nAfter [the plan](../Projects/plan.md).\n');
	fs.writeFileSync(path.join(mdDir, 'Notes', 'sneaky.md'), '[a](../../secret.txt) [b](../img/link.txt)');
	const imported = await W.withSyncLock(v, 'c', () => W.importMarkdown(v, [path.join(mdDir, 'Notes', 'done.md'), path.join(mdDir, 'Notes', 'other.md'), path.join(mdDir, 'Projects', 'plan.md'), path.join(mdDir, 'Notes', 'sneaky.md')], '', mdDir)); v.rebuild();
	check('import: files outside the folder are never attached (also through a symbolic link)', imported.skipped.length === 2 && [...v.notes.values()].find(n => n.title === 'sneaky')!.body === '[a](../../secret.txt) [b](../img/link.txt)');
	const plan2 = [...v.notes.values()].find(n => n.title === 'Big plan')!, otherNote = [...v.notes.values()].find(n => n.title === 'other')!, pic = /!\[p\]\(:\/([0-9a-f]{32})\)/.exec(plan2.body)?.[1];
	const done = [...v.notes.values()].find(n => n.title === 'done')!;
	check('import: a done to-do, a link to a note imported after it, a new tag', done.isTodo && done.todoCompleted && done.body === `After [the plan](:/${plan2.id}).\n` && v.tagsOfNote(done.id).map(t => t.title).join() === 'fresh');
	check('import: folders as notebooks, front matter, note links, one attachment for one image', imported.notes === 4 && imported.notebooks === 3 && imported.attachments === 1
		&& v.notePaths.get(plan2.id) === '/md/Projects/Big plan.md' && v.tagsOfNote(plan2.id).map(t => t.title).sort().join() === 'home,work' && plan2.isTodo && !plan2.todoCompleted
		&& plan2.createdTime === Date.parse('2020-01-02T03:04:05.000Z') && plan2.body.includes(`[other](:/${otherNote.id}#part)`) && plan2.body.includes('(https://x.org)')
		&& !!pic && otherNote.body === `---\n\nnot front matter\n<img src=":/${pic}">\n` && (await v.resourceData(pic)).equals(imgData));
	{ // Saved again and again (no rebuild between): built from what was written, not decrypted again; the same as reading it back
		const n = await W.withSyncLock(v, 'c', async () => { const f = [...v.folders.values()][0], item = W.newItem(W.TYPE_NOTE, 'Again', 'one', { parent_id: f.id, is_conflict: '0', is_todo: '1', x_unknown: 'kept' });
			return ((await W.writeItem(v, item)) as { v: { id: string } }).v; });
		const file = path.join(dir, `${n.id}.md`);
		await W.withSyncLock(v, 'c', async () => { await W.updateItem(v, n.id, { body: 'two ✓' }); await W.updateItem(v, n.id, { title: 'Again 2' }); await W.updateItem(v, n.id, { todoDue: 1234567890000 }); });
		const w = await read(dir);
		const m = w.notes.get(n.id)!, raw = Object.fromEntries(W.parseItem((await w.itemFile(path.basename(file))).text!).props);
		check('saved again from what was written: every change kept, and fields this extension doesn\'t know', m.body === 'two ✓' && m.title === 'Again 2' && m.todoDue === 1234567890000 && m.isTodo && raw.x_unknown === 'kept');
		w.lock();
	}
	{ // A long note, written block by block in Joplin's format: read back exactly, emoji across blocks too
		const long = '😀 long note ✓\n'.repeat(80000), n = await W.withSyncLock(v, 'c', () => W.createNote(v, [...v.folders.values()][0].id, 'Long', long));
		const w = await read(dir);
		check('long note (over 1 MB, emoji across blocks): read back exactly', long.length > 1048576 && w.notes.get(n.id)!.body === long);
		await W.withSyncLock(v, 'c', async () => { const it = W.newItem(W.TYPE_NOTE, 'Long kept', long, { parent_id: [...v.folders.values()][0].id, is_conflict: '0', x_unknown: 'kept' }); await W.writeItem(v, it); });
		await w.load(); const kept = [...w.notes.values()].find(x => x.title === 'Long kept')!, remembered = !!w.knownStat(kept.id)?.item;
		await W.withSyncLock(w, 'c', () => W.updateItem(w, kept.id, { body: `${long}more` }));
		const z = await read(dir); const back = z.notes.get(kept.id)!, raw = (await z.itemFile(`${kept.id}.md`)).text!;
		check('long note as read: saved without decrypting it again (all else kept, the new text exact)', remembered && back.body === `${long}more` && back.createdTime === kept.createdTime && back.createdTime > 0 && /\nx_unknown: kept\n/.test(raw)); w.lock(); z.lock();
	}
	{ // A large item of a kind not shown (a long note's revision): known by its last line, the rest never read
		const rev = `${W.newId()}.md`; fs.writeFileSync(path.join(dir, rev), `${'\u0000not readable '.repeat(80000)}\nencryption_applied: 1\ntype_: 13`);
		await v.load(); const c = (v as any).itemCache.get(rev);
		check('a large revision: skipped by its last line (its unreadable middle never read, nothing reported)', c?.e.t === 0 && c.e.k === 13 && !v.errors.some(e => e.startsWith(rev.substring(0, 32))));
		fs.rmSync(path.join(dir, rev)); await v.load();
	}
	{ // A long note through the encrypted cache: back exactly, and at once (its line is joined once, not again for every piece read)
		const long = `${'x'.repeat((1 << 20) - 1)}😀 "q" \\ \t \u0001 ${'cached ✓ line\n'.repeat(900000)}`, n = await W.withSyncLock(v, 'c', () => W.createNote(v, [...v.folders.values()][0].id, 'Cached long', long)); // (an emoji's halves either side of the first million: written apart)
		const cache = path.join(tmp, 'long.cache'); await v.saveCache(cache);
		const w = new W.Vault(dir); await w.unlock('pw'); const t0 = Date.now(), ok = await w.loadCache(cache), ms = Date.now() - t0;
		check(`long note (${(long.length / 1e6).toFixed(0)} M characters) through the cache: back exactly, in ${ms} ms, what saving needs kept too`, ok && (w as any).itemCache.get(`${n.id}.md`)?.e.v.body === long && ms < 1500
			&& w.knownStat(n.id)?.item?.props.some(([k]: [string]) => k === 'type_'));
		{ // Its text in a file of its own: not written again while the note is unchanged; replaced when it changes; if damaged, the note is read again from the sync folder
			const own = () => fs.readdirSync(tmp).filter(f => f.startsWith(`long.cache.${n.id}.`)), first = own(), at = fs.statSync(path.join(tmp, first[0])).mtimeMs;
			await new Promise(r => setTimeout(r, 20)); await v.saveCache(cache); const same = own().join() === first.join() && fs.statSync(path.join(tmp, first[0])).mtimeMs === at;
			await W.withSyncLock(v, 'c', () => W.updateItem(v, n.id, { body: `${long}!` })); v.rebuild(); await v.saveCache(cache); const replaced = own().length === 1 && own()[0] !== first[0];
			fs.writeFileSync(path.join(tmp, own()[0]), 'damaged');
			const z = new W.Vault(dir); await z.unlock('pw'); const loaded = await z.loadCache(cache), skipped = !(z as any).itemCache.has(`${n.id}.md`); await z.load();
			check('a long note in the cache: its own file, kept while unchanged, replaced when changed; damaged: read again from the sync folder', first.length === 1 && same && replaced && loaded && skipped && z.notes.get(n.id)?.body === `${long}!`); z.lock();
		}
		const stopped = path.join(tmp, 'stopped.cache'), saving = w.saveCache(stopped); w.lock(); await saving;
		check('locked while saving the cache: stopped, no cache file written', !fs.existsSync(stopped));
	}
	{ // The sync folder gone (an unplugged drive): a save fails clearly, and never makes the folder's path again (on this disk)
		const away = path.join(tmp, 'away'), back = path.join(tmp, 'away-moved'); await W.createEmptyVault(away, 'away-pw-123');
		const w = await read(away, 'away-pw-123');
		const f = await W.withSyncLock(w, 'c', () => W.createFolder(w, '', 'B'));
		fs.renameSync(away, back);
		const err = await W.withSyncLock(w, 'c', () => W.createNote(w, f.id, 'Offline', 'x')).then(() => '', e => (e as Error).message);
		const madeAgain = fs.existsSync(away);
		fs.renameSync(back, away);
		const later = await W.withSyncLock(w, 'c', () => W.createNote(w, f.id, 'Back', 'y')).then(() => 'saved', e => (e as Error).message);
		check('sync folder gone: the save fails, saying so, without making the folder again; back: saved', err.includes("isn't there") && !madeAgain && later === 'saved'); w.lock();
	}
	{ // Damaged item files (cut short, emptied, garbage): reported, never shown as gone, never written over; no content in the messages
		const ids = await W.withSyncLock(v, 'c', async () => { const out: string[] = []; for (const t of ['Cut', 'Emptied', 'Garbage']) out.push((await W.createNote(v, [...v.folders.values()][0].id, t, `${t} secret body`)).id); return out; });
		v.rebuild(); const file = (i: number) => path.join(dir, `${ids[i]}.md`), saved = ids.map((_, i) => fs.readFileSync(file(i)));
		fs.truncateSync(file(0), Math.floor(saved[0].length / 2)); fs.writeFileSync(file(1), ''); fs.writeFileSync(file(2), 'secret line one\nsecret line two\n\nsecret: x\nnot a property\n');
		await v.load();
		const kept = ids.every((id, i) => v.notes.get(id)?.body === `${['Cut', 'Emptied', 'Garbage'][i]} secret body`), reported = ids.every(id => v.errors.some(e => e.startsWith(id)));
		const refused = await W.withSyncLock(v, 'c', () => W.updateItem(v, ids[0], { body: 'over' })).then(() => false, () => fs.readFileSync(file(0)).equals(saved[0].subarray(0, Math.floor(saved[0].length / 2))));
		check('damaged items: last good version kept, each reported (no note text quoted), none written over', kept && reported && refused && !v.errors.some(e => e.includes('secret')));
		const cipher = W.encryptString('a1'.repeat(256), 'k'.repeat(32), 'secret'), keys = new Map([['k'.repeat(32), 'a1'.repeat(256)]]);
		const said = await Promise.all([cipher.slice(0, -9), cipher.replace('"ct":"', '"ct":'), cipher.replace(/"iv":"[^"]*",/, '')].map(c => W.decryptString(c, keys).then(() => 'read', e => (e as Error).message)));
		check('damaged encrypted data: one plain message, whatever broke inside', said.every(m => m.startsWith('Damaged: the encrypted data')));
		const named = await W.withSyncLock(v, 'c', () => W.createFolder(v, '', W.TAGS_DIR)); v.rebuild();
		const shown = v.folderPaths.get(named.id), damagedInfo = await new W.Vault(path.join(dir, 'none')).unlock('x').catch(e => (e as Error).message);
		check('a notebook named like a special folder (# Tags) is shown beside it, not hidden', shown !== `/${W.TAGS_DIR}` && v.lookup(shown!)?.kind === 'dir' && (v.lookup(`/${W.TAGS_DIR}`) as { tagId?: string; folderId?: string }).folderId === undefined && /^No info\.json/.test(damagedInfo));
		await W.withSyncLock(v, 'c', () => W.deletePermanently(v, named.id)); v.rebuild();
		let running = 0, most = 0, after = -1;
		const failed = await W.mapLimit([...Array(40).keys()], 8, async i => { running++; most = Math.max(most, running); await new Promise(r => setTimeout(r, i === 3 ? 1 : 15)); running--; if (i === 3) throw new Error('x'); }).then(() => '', e => (e as Error).message);
		after = running;
		check('several at once: at most 8; after a failure, the rest not started and none still running', failed === 'x' && most === 8 && after === 0);
		const book = await W.withSyncLock(v, 'c', async () => { const f = await W.createFolder(v, '', 'Bulk'); for (let i = 0; i < 30; i++) { const n = await W.createNote(v, f.id, `B${i}`, 'x'); if (i % 3 === 0) await W.setNoteTags(v, n.id, ['bulk-tag']); } return f; }); v.rebuild();
		const inBook = () => [...v.notes.values()].filter(n => n.parentId === book.id), bookIds = inBook().map(n => n.id);
		await W.withSyncLock(v, 'c', () => W.trash(v, book.id)); v.rebuild(); const trashedAll = inBook().every(n => n.deletedTime) && inBook().length === 30;
		await W.withSyncLock(v, 'c', () => W.restore(v, book.id)); v.rebuild(); const restoredAll = inBook().every(n => !n.deletedTime) && !v.folders.get(book.id)!.deletedTime;
		await W.withSyncLock(v, 'c', () => W.trash(v, book.id)); v.rebuild(); await W.withSyncLock(v, 'c', () => W.deletePermanently(v, book.id)); v.rebuild();
		const gone = bookIds.every(id => !fs.existsSync(path.join(dir, `${id}.md`))) && ![...v.noteTagIds.keys()].some(k => bookIds.includes(k.substring(0, 32))) && !v.folders.has(book.id);
		check('a notebook of 30 notes (some tagged): trashed, restored, deleted for good with its tag links', trashedAll && restoredAll && gone);
		const loose = await W.withSyncLock(v, 'c', async () => { const f = [...v.folders.values()].find(x => !x.deletedTime)!; const out = []; for (let i = 0; i < 5; i++) out.push((await W.createNote(v, f.id, `L${i}`, 'x')).id); return out; }); v.rebuild();
		await W.withSyncLock(v, 'c', async () => { for (const id of loose) await W.trash(v, id); }); v.rebuild();
		await W.withSyncLock(v, 'c', () => W.deletePermanently(v, ...loose)); v.rebuild();
		const goneId = W.newId(), quiet = await W.withSyncLock(v, 'c', async () => { await W.trash(v, goneId); await W.restore(v, goneId); await W.deletePermanently(v, goneId); return 'ok'; }).catch(e => (e as Error).message);
		check('an item gone meanwhile (deleted on another device): trash, restore, delete do nothing, no error', quiet === 'ok');
		check('several items in the Trash deleted for good in one go (as Empty Trash does)', loose.every(id => !v.notes.has(id) && !fs.existsSync(path.join(dir, `${id}.md`))));
		ids.forEach((_, i) => fs.writeFileSync(file(i), saved[i])); await v.load();
	}
	{ // Same titles, and IDs that start alike: every note still gets a place of its own
		const f = await W.withSyncLock(v, 'c', async () => { const f = await W.createFolder(v, '', 'Alike');
			for (const d of '123') await W.writeItem(v, W.newItem(W.TYPE_NOTE, 'X', `alike ${d}`, { id: 'abcdef' + d.repeat(26), parent_id: f.id, is_conflict: '0', is_todo: '0' })); return f; });
		v.rebuild();
		const paths = ['1', '2', '3'].map(d => v.notePaths.get('abcdef' + d.repeat(26))!);
		check('same titles, IDs alike: three notes, three places', new Set(paths).size === 3 && ['1', '2', '3'].every((d, i) => (v.lookup(paths[i]) as { noteId?: string }).noteId === 'abcdef' + d.repeat(26)) && (v.lookup(v.folderPaths.get(f.id)!) as { children: Map<string, unknown> }).children.size === 3);
	}
	{ // A file that would make a careless pattern rescan the text from every position (unclosed "![", "<img", "](<"): imported quickly
		const odd = ['![', '<img ', '](<'].map((u, i) => { const f = path.join(tmp, `odd${i}.md`); fs.writeFileSync(f, u.repeat(40000)); return f; });
		const t0 = Date.now(), r = await W.withSyncLock(v, 'c', () => W.importMarkdown(v, odd, [...v.folders.values()][0].id));
		check('import: text full of unclosed links is imported at once (no slow patterns)', r.notes === 3 && Date.now() - t0 < 3000);
	}
	// Crash leftovers: this extension's own old temporary files go; recent ones and Joplin's stay
	const tdir = path.join(dir, 'temp'), old = new Date(Date.now() - 2 * 3600000);
	for (const f of ['a'.repeat(32) + '.123.tmp', 'b'.repeat(32) + '.123.blob', 'c'.repeat(32) + '.123.tmp', 'joplin-upload.tmp']) fs.writeFileSync(path.join(tdir, f), 'x');
	for (const f of ['a'.repeat(32) + '.123.tmp', 'b'.repeat(32) + '.123.blob', 'joplin-upload.tmp']) fs.utimesSync(path.join(tdir, f), old, old);
	await v.cleanTemp();
	check('temp clean-up: only our own leftovers over an hour old', fs.readdirSync(tdir).sort().join() === ['c'.repeat(32) + '.123.tmp', 'joplin-upload.tmp'].sort().join());
	// An item without the encryption fields, written encrypted, keeps its text (this once lost notes)
	const bare = W.newItem(W.TYPE_NOTE, 'Bare', 'bare text', { parent_id: v.notes.get(ids.diary)!.parentId });
	bare.props = bare.props.filter(([k]) => !k.startsWith('encryption_'));
	await W.withSyncLock(v, 'c', () => W.writeItem(v, bare));
	check('an item without encryption fields keeps its text when encrypted', (await (async () => { const w = await read(dir); return [...w.notes.values()].find(n => n.title === 'Bare')?.body; })()) === 'bare text');
	// To-do due dates: typed forms, written as Joplin writes them (ms), read back
	const base = new Date(2026, 11, 14, 15, 0), at = (y: number, mo: number, d: number, h = 9, mi = 0) => new Date(y, mo - 1, d, h, mi).getTime();
	check('due dates as typed', W.parseDue('2026-12-20 14:30', base) === at(2026, 12, 20, 14, 30) && W.parseDue('2026-12-20', base) === at(2026, 12, 20) && W.parseDue('tomorrow', base) === at(2026, 12, 15)
		&& W.parseDue('today 18:00', base) === at(2026, 12, 14, 18) && W.parseDue('+3d', base) === base.getTime() + 3 * 86400000 && W.parseDue('', base) === 0
		&& W.parseDue('2026-02-31', base) === undefined && W.parseDue('today 25:00', base) === undefined && W.parseDue('soon', base) === undefined);
	await W.withSyncLock(v, 'c', () => W.updateItem(v, ids.todo, { todoDue: at(2026, 12, 20, 14, 30) })); v.rebuild();
	check('due date written as Joplin does, and read back', fs.readFileSync(path.join(dir, `${ids.todo}.md`), 'utf8').includes('encryption_applied: 1')
		&& (await read(dir)).notes.get(ids.todo)!.todoDue === at(2026, 12, 20, 14, 30)
		&& /todo_due: \d{13}\n/.test((await v.itemFile(`${ids.todo}.md`)).text!));
	// Attachments: dropped or pasted into a note (encrypted like Joplin's), opened read-only, and no binary "notes"
	const pngData = Buffer.from('89504e470d0a1a0a' + 'ab'.repeat(70000), 'hex'), dt = { forEach: (f: any) => f({ asFile: () => ({ name: 'C:\\pics\\shot.png', data: async () => pngData }) }), get: () => undefined };
	const link = await W.__test.dropped({ uri: u('/Personal/Diary.md') } as any, dt as any), newId = /:\/([0-9a-f]{32})/.exec(link || '')?.[1] ?? '';
	const blobText = fs.readFileSync(path.join(dir, '.resource', newId), 'utf8');
	check('a dropped image becomes an encrypted attachment and an image link', link === `![shot.png](:/${newId})` && blobText.startsWith('JED0100002209') && v.resources.get(newId)?.mime === 'image/png'
		&& (await (async () => { const w = await read(dir); return (await w.resourceData(newId)).equals(pngData); })()));
	const big = Buffer.from('0123456789abcdef'.repeat(5000)), view = new Uint8Array(big.buffer, big.byteOffset + 5, 70000);
	const dt3 = { forEach: (f: any) => [['a.bin', async () => view], ['gone.txt', async () => { throw new Error('unreadable'); }], ['b.txt', async () => Buffer.from('text')]].forEach(([name, data]) => f({ asFile: () => ({ name, data }) })), get: () => undefined };
	const three = (await W.__test.dropped({ uri: u('/Personal/Diary.md') } as any, dt3 as any) ?? '').split('\n'), idsOf = three.map(l => /:\/([0-9a-f]{32})/.exec(l)?.[1] ?? '');
	check('several files dropped: each attached on its own (the right bytes, from a view of a larger buffer); one unreadable skipped', three.length === 2 && three[0].startsWith('[a.bin]') && three[1].startsWith('[b.txt]')
		&& (await v.resourceData(idsOf[0])).equals(Buffer.from(view)) && (await v.resourceData(idsOf[1])).toString() === 'text');
	check('attachments open read-only, decrypted in memory', Buffer.from(await fsp.readFile(u(`/.attachments/${newId}/shot.png`))).equals(pngData) && fsp.stat(u(`/.attachments/${newId}/shot.png`)).permissions === 1);
	check('binary data is refused as a new note', await throwsAsync(() => fsp.writeFile(u('/Personal/image.png'), pngData, { create: true, overwrite: false }), Error) && !v.lookup('/Personal/image.png.md'));
	// An edit that can't be written (Joplin upgrading the folder) to a note another device then deletes: kept, then saved as a conflict copy.
	await fsp.writeFile(u('/Personal/Gone'), Buffer.from('v1'), { create: true, overwrite: false });
	const lockFile = path.join(dir, 'locks', '2_1_upgrade.json');
	fs.writeFileSync(lockFile, '{}');
	await fsp.writeFile(u('/Personal/Gone.md'), Buffer.from('my unsaved edit'), { create: false, overwrite: true });
	await W.__test.flush();
	const other = await read(dir);
	fs.rmSync(path.join(dir, `${[...other.notes.values()].find(n => n.title === 'Gone')!.id}.md`));
	await W.__test.refresh(W.__test.state('t'));
	check('edit to a deleted note: kept while it can\'t be saved, and locking refused', v.orphans.length === 1 && !(await W.__test.lockState(W.__test.state('t'))));
	fs.rmSync(lockFile);
	await W.__test.refresh(W.__test.state('t'));
	const kept = v.lookup('/⚠ Conflicts/Gone.md');
	check('edit to a deleted note: saved as a conflict copy', !v.orphans.length && kept?.kind === 'note' && v.notes.get(kept.noteId)!.body === 'my unsaved edit');
	const deco = new W.JoplinDecorations();
	check('marks: tag count, to-do', deco.provideFileDecoration(u('/# Tags/important') as any)?.badge === '1');
	const planMark = deco.provideFileDecoration(u('/Projects/Plan.md') as any);
	check('marks: a plain paperclip (not the emoji, which Windows 11 draws as Clippy) for a note with an attachment', planMark?.badge === W.CLIP && planMark.badge === '📎\uFE0E' && planMark.tooltip?.includes(`${W.CLIP} 1 attachment`) && !/attachments/.test(planMark.tooltip ?? ''));
	{ // A note asked for while its folder is still being unlocked (tabs restored as VS Code starts): answered once unlocked
		const locked = new W.Vault(dir); W.__test.setVault(locked, 't'); const fsx = new W.JoplinFs();
		const before = await Promise.resolve().then(() => fsx.stat(u('/Personal/Diary.md'))).then(() => 'answered', e => (e as Error).message);
		W.__test.state('t').unlocking = (async () => { await locked.unlock('pw'); await locked.load(); W.__test.setVault(locked, 't'); })();
		const after = await Promise.resolve(fsx.stat(u('/Personal/Diary.md'))).then(st => st.type, e => (e as Error).message);
		check('a note asked for while locked: refused; during an unlock: answered once unlocked', /is locked/.test(before) && after === 1);
		locked.lock(); W.__test.setVault(v, 't');
	}
	const md = W.markdownItPlugin(new MarkdownIt());
	const inNote = { currentDocument: { scheme: 'joplin', authority: 't', path: '/Personal/Diary.md' } }, elsewhere = { currentDocument: { scheme: 'file', authority: '', path: '/home/x/readme.md' } };
	check('preview: an image loads from its attachment file (nothing decrypted ahead or kept)', md.render(`![p](:/${ids.res})`, inNote).includes(`src="../.attachments/${ids.res}/`) && md.render(`![p](:/${ids.plan})`, inNote).includes('src=""'));
	{ const base = md.renderer.rules.link_open; md.renderer.rules.link_open = (t: any[], i: number, o: any, e: any, self: any) => { t[i].attrSet('data-href', t[i].attrGet('href')); return base(t, i, o, e, self); }; } // (as VS Code's preview, around ours)
	const toNote = md.render(`[x](:/${ids.plan})`, inNote);
	check('preview: a note link opens the note (its path from this note, in href and the data-href the preview opens)', toNote.includes(`href="../Projects/Plan.md"`) && toNote.includes(`data-href="../Projects/Plan.md"`) && !toNote.includes(":/"));
	check('preview: another Markdown file can\'t show your attachments', !md.render(`![p](:/${ids.res})`, elsewhere).includes('data:') && !md.render(`![p](:/${ids.res})`).includes('data:'));
	const found: any[] = [];
	await W.nativeSearch.provideTextSearchResults({ pattern: 'Three' }, { folder: u('/'), includes: ['Projects/**'] }, { report: (m: any) => found.push(m) }, { isCancellationRequested: false } as any);
	check("VS Code's Search", found.length === 1 && found[0].uri.path === '/Projects/Plan.md');
	let line = 0;
	S.commands.executeCommand = async (c: string) => (c === 'vscode.executeDocumentSymbolProvider' ? [{ range: { start: { line: 0 } }, children: [{ range: { start: { line: 2 } } }] }, { range: { start: { line: 4 } } }] : undefined);
	S.window.activeTextEditor = { document: { uri: u('/Projects/Plan.md') }, get selection() { return { active: { line } }; }, set selection(x: any) { line = x.start.line; }, revealRange() {} };
	const steps: number[] = [];
	for (const by of [1, 1, 1, -1]) { await W.__test.stepHeading(by); steps.push(line); }
	check('next / previous heading, round', steps.join() === '2,4,0,4');
	const pn = new W.Panel(), root = pn.getChildren() as any[], grp = (id: string) => root.find(n => n.id === id), labels = (id: string) => pn.getChildren(grp(id)).map((a: any) => a.label).join('|');
	check('section: Search and Settings first, Current Note and New', root.map(n => n.id ?? n.label).join('|') === 'search:|Settings|folders|current|new|tools'
		&& labels('current') === 'Make a To-do|Pin to Top|Edit Tags…|Attach File…|Note History…|Show Info|Copy Link|Export as Markdown…|Linked from 1 note|Move to Notebook…|Rename…|Move to Trash' && labels('new') === 'New Note…|New To-do…|New Notebook…'
		&& pn.getTreeItem(grp('current')).description === 'Plan' && (pn.getChildren(grp('folders'))[0] as any).s?.id === 't');
	check('workspace settings: auto-save for notes only', W.__test.workspaceSettings()['files.autoSaveWorkspaceFilesOnly'] === true);
	{ const set = (stub as any).__settings, d0 = W.__test.workspaceSettings()['files.autoSaveDelay']; set['autoSaveDelay'] = 5000; const d1 = W.__test.workspaceSettings()['files.autoSaveDelay']; delete set['autoSaveDelay'];
		check('auto-save delay: 500 ms, longer if set, never past 1 s (VS Code would then back unsaved notes up unencrypted)', d0 === 500 && d1 === 1000); }
	await W.__test.lockState(W.__test.state('t'));
	check('lock clears memory', !v.unlocked && v.notes.size === 0);
	// Unlock without asking on this computer: keys in the system's secure store (SecretStorage)
	const secrets = new Map<string, string>();
	W.__test.setContext({ ...ctx,
		secrets: { get: async (k: string) => secrets.get(k), store: async (k: string, x: string) => { secrets.set(k, x); }, delete: async (k: string) => { secrets.delete(k); } } });
	Object.assign(stub.__answers, { password: 'pw', asked: 0, warning: 'Unlock Without Asking' });
	await W.__test.toggleOsUnlock('t'); // unlocks (asks the password once), then keeps the keys
	await W.__test.lockState(W.__test.state('t')); await W.__test.unlock(W.__test.state('t'));
	check('secure store: unlocks again without asking', W.__test.state('t').vault && stub.__answers.asked === 1 && secrets.size === 1);
	stub.__answers.warning = 'Ask Again'; await W.__test.toggleOsUnlock('t'); await W.__test.lockState(W.__test.state('t')); await W.__test.unlock(W.__test.state('t'));
	check('secure store: turned off, it asks again', stub.__answers.asked === 2 && secrets.size === 0);
	await W.__test.lockState(W.__test.state('t'));

	{ // A note encrypted with a new key made on another device: reported, with "Unlock with Password", which reads it
		const kdir = path.join(tmp, 'newkey'); fs.cpSync(dir, kdir, { recursive: true }); fs.rmSync(path.join(kdir, 'locks'), { recursive: true, force: true });
		const k = await read(kdir);
		const mk = await W.__test.newMasterKey('pw', true), keyText = await W.decryptMasterKey(mk as any, 'pw'), info = JSON.parse(fs.readFileSync(path.join(kdir, 'info.json'), 'utf8'));
		info.masterKeys.push(mk); fs.writeFileSync(path.join(kdir, 'info.json'), JSON.stringify(info));
		const nid = W.newId(), now = new Date().toISOString(), inner = W.serializeItem(W.newItem(W.TYPE_NOTE, 'From the new key', 'secret text', { id: nid, parent_id: [...k.folders.values()][0].id, is_conflict: '0' }));
		fs.writeFileSync(path.join(kdir, `${nid}.md`), `id: ${nid}\nparent_id: ${[...k.folders.values()][0].id}\nupdated_time: ${now}\nencryption_cipher_text: ${W.encryptString(keyText, mk.id, inner)}\nencryption_applied: 1\ntype_: 1`);
		W.__test.setVault(k, 'k'); Object.assign(stub.__answers, { warning: 'Unlock with Password', password: 'pw' });
		await W.__test.refresh(W.__test.state('k')); const reported = k.errors.some(e => e.includes('is not unlocked'));
		let after: W.Vault | null | undefined; for (let i = 0; i < 100 && !(after = W.__test.state('k').vault)?.notes.has(nid); i++) await new Promise(r => setTimeout(r, 50));
		check('a new key from another device: reported, and "Unlock with Password" reads its notes', reported && after?.notes.get(nid)?.body === 'secret text');
		await W.__test.lockState(W.__test.state('k')); W.__test.setVault(v, 't'); delete stub.__answers.warning; delete stub.__answers.password;
	}
	// Changing the master password: keys encrypted again (notes untouched), backup kept, old password refused
	const infoBefore = fs.readFileSync(path.join(dir, 'info.json'), 'utf8'), backupFile = path.join(tmp, 'info-backup.json');
	check('password change: a wrong current password changes nothing', await throwsAsync(() => W.changeMasterPassword(dir, 'c', 'nope', 'pw-new-1', backupFile), Error) && fs.readFileSync(path.join(dir, 'info.json'), 'utf8') === infoBefore);
	{ // The check after writing fails (here: what is read back is damaged): the old info.json put back, the old password still opens
		const P = fs.promises as any, rename = P.rename, readFile = P.readFile; let replaced = false;
		P.rename = (a: string, b: string) => { if (b.endsWith('info.json')) replaced = true; return rename(a, b); };
		P.readFile = (f: string, ...r: unknown[]) => (replaced && String(f).endsWith('info.json') ? (replaced = false, Promise.resolve('{"version":3,"masterKeys":[{')) : readFile(f, ...r));
		const msg = await W.changeMasterPassword(dir, 'c', 'pw', 'pw-other-1', backupFile).then(() => '', e => (e as Error).message); Object.assign(P, { rename, readFile });
		check('password change: a damaged read-back puts the old info.json back', /old info.json was put back/.test(msg) && fs.readFileSync(path.join(dir, 'info.json'), 'utf8') === infoBefore);
	}
	await W.changeMasterPassword(dir, 'c', 'pw', 'pw-new-1', backupFile);
	const withNew = await read(dir, 'pw-new-1');
	check('password change: the new one opens every note, the old one no longer does, a backup is kept', withNew.notes.size > 0 && !withNew.errors.length
		&& await throwsAsync(async () => { const o = new W.Vault(dir); await o.unlock('pw'); }, Error) && fs.readFileSync(backupFile, 'utf8') === infoBefore && !fs.readdirSync(path.join(dir, 'locks')).length);
	{ // Nothing decrypted stays in memory once locked (here: a note just written; a heap snapshot collects garbage first)
		const ts = Date.now();
		await (async () => { await W.withSyncLock(withNew, 'c', () => W.createNote(withNew, [...withNew.folders.values()][0].id, 'Heap', ['QX', 'ZY', ts].join('-'))); })();
		withNew.lock(); await new Promise(r => setTimeout(r, 10));
		const heap: string[] = []; for await (const c of v8.getHeapSnapshot()) heap.push(String(c));
		check('locked: a note just written is no longer in memory', !heap.join('').includes(['QX', 'ZY', ts].join('-')));
	}
	// ---- What went wrong before
	const w = await read(dir, 'pw-new-1'), uriOf = (title: string) => stub.Uri.from({ scheme: 'joplin', authority: 'w', path: w.notePaths.get([...w.notes.values()].find(n => n.title === title)!.id)! }) as any;
	W.__test.setVault(w, 'w'); const s = W.__test.state('w');
	{ // Emptying the Trash: a live note, added to a trashed notebook on another device, is shown outside it, and stays
		const [book, live] = await W.withSyncLock(w, 'c', async () => { const f = await W.createFolder(w, '', 'Half trashed'); await W.createNote(w, f.id, 'Trashed', 'x'); w.rebuild(); await W.trash(w, f.id); return [f.id, (await W.createNote(w, f.id, 'Alive', 'x')).id]; }); w.rebuild();
		await W.withSyncLock(w, 'c', () => W.deletePermanently(w, book)); w.rebuild();
		check('a trashed notebook deleted for good: a live note in it stays', w.notes.has(live) && !w.folders.has(book) && ![...w.notes.values()].some(n => n.title === 'Trashed') && w.notePaths.get(live) === '/Alive.md');
	}
	{ // A change that fails halfway: VS Code is told what did change
		const folder = [...w.folders.values()].find(f => !f.deletedTime)!, events: any[] = []; W.__test.fileChanges.event(e => events.push(...e));
		const said = await new W.JoplinFs().createDirectory(stub.Uri.from({ scheme: 'joplin', authority: 'w', path: '/Made' }) as any).then(() => '', e => e.message);
		const P = fs.promises as any, rename = P.rename; let left = 1; P.rename = (a: string, b: string) => (left-- > 0 ? rename(a, b) : Promise.reject(Object.assign(new Error('disk full'), { code: 'ENOSPC' })));
		const ids = await Promise.all([1, 2].map(i => W.withSyncLock(w, 'c', async () => { left = 1; return (await W.createNote(w, folder.id, `Part ${i}`, 'x')).id; }))); w.rebuild(); events.length = 0; left = 1;
		const failed = await W.__test.trashItem(uriOf('Part 1'), [uriOf('Part 1'), uriOf('Part 2')]).then(() => '', e => e.message); P.rename = rename;
		check('a change that fails halfway: reported, and the Explorer shows what did change', said === '' && failed === 'disk full' && !!w.notes.get(ids[0])!.deletedTime && !w.notes.get(ids[1])!.deletedTime && events.some(e => e.uri.path.endsWith('/Part 1.md')));
	}
	{ // "Use This Version" that can't be written: the conflicting version stays, nothing said to be done
		const n = [...w.notes.values()].find(x => x.title === 'Alive')!; await W.withSyncLock(w, 'c', () => W.saveConflictCopy(w, n, 'theirs')); w.rebuild();
		const copy = [...w.notes.values()].find(x => x.isConflict && x.title === 'Alive')!, lock = path.join(dir, 'locks', '2_1_x.json'), node = stub.Uri.from({ scheme: 'joplin', authority: 'w', path: w.notePaths.get(copy.id)! }) as any;
		stub.__answers.warning = 'Use This Version'; fs.writeFileSync(lock, '{}');
		const refused = await W.__test.keepConflict(node).then(() => false, () => true); fs.rmSync(lock);
		const kept = w.notes.get(copy.id)!.isConflict && !w.notes.get(copy.id)!.deletedTime; await W.__test.keepConflict(node); delete stub.__answers.warning;
		check('a conflicting version is put away only once its text is saved', refused && kept && w.notes.get(n.id)!.body === 'theirs' && !!w.notes.get(copy.id)!.deletedTime);
	}
	{ // The passkey page's server: only its own page may answer; a bad answer is refused and changes nothing
		let url = ''; const answer = W.runCeremony({ mode: 'unlock', salt: Buffer.alloc(32), open: u => { url = u; }, label: 'x' }); while (!url) await new Promise(r => setTimeout(r, 5));
		const port = Number(new URL(url).port), get = (p: string, o: any = {}) => new Promise<{ status: number; body: string }>((resolve, reject) => { const q = http.request({ host: '127.0.0.1', port, path: new URL(url).pathname.replace(/\/$/, '') + p, method: o.body ? 'POST' : 'GET', headers: { host: `localhost:${port}`, ...o.headers } }, res => { let body = ''; res.on('data', c => { body += c; }); res.on('end', () => resolve({ status: res.statusCode!, body })); }); q.on('error', reject); q.end(o.body); });
		const origin = { origin: `http://localhost:${port}` }, good = JSON.stringify({ credentialId: 'id', prf: Buffer.alloc(32, 7).toString('base64url') });
		const status = [await get('/'), await get('/', { headers: { host: 'evil.example' } }), await get('/other'), await get('/alive'), await get('/result', { body: good }), await get('/result', { body: '{"prf":"AA"}', headers: origin }), await get('/result', { body: good, headers: origin })].map(r => r.status).join();
		const r = await answer; check('passkey page: served and answered only on localhost by its own page; a bad answer is refused', status === '200,400,404,200,403,400,200' && r.credentialId === 'id' && r.prf.equals(Buffer.alloc(32, 7)));
	}
	{ // Items of two sync folders selected together: a command acts on both
		const w2dir = path.join(tmp, 'second'); await W.createEmptyVault(w2dir, 'pw'); const w2 = await read(w2dir); W.__test.setVault(w2, 'w2', true);
		const id2 = await W.withSyncLock(w2, 'c', async () => (await W.createNote(w2, (await W.createFolder(w2, '', 'B')).id, 'Other', 'x')).id), id1 = [...w.notes.values()].find(n => n.title === 'Alive' && !n.deletedTime)!.id; w2.rebuild();
		const both = () => [stub.Uri.from({ scheme: 'joplin', authority: 'w', path: w.notePaths.get(id1)! }), stub.Uri.from({ scheme: 'joplin', authority: 'w2', path: w2.notePaths.get(id2)! })] as any[], state = () => [w.notes.get(id1), w2.notes.get(id2)];
		await W.__test.togglePin(both()[0], both()); const pinned = w.pinned.has(id1) && w2.pinned.has(id2);
		await W.__test.trashItem(both()[0], both()); const trashed = state().every(n => n!.deletedTime);
		await W.__test.restoreItem(both()[0], both()); const restored = state().every(n => !n!.deletedTime);
		await W.__test.trashItem(both()[0], both()); stub.__answers.warning = 'Delete for Good'; await W.__test.trashItem(both()[0], both()); delete stub.__answers.warning;
		check('items of two sync folders: pinned, trashed, restored and deleted for good together', pinned && trashed && restored && state().every(n => !n)); await W.__test.lockState(W.__test.state('w2'));
	}
	{ // Locking closes every tab showing notes, whatever its kind; other files' stay
		const u1 = uriOf([...w.notes.values()].find(n => !n.deletedTime)!.title), tab = (input: unknown) => ({ input }), file = tab(new stub.TabInputText(stub.Uri.file('/x.txt'))); let closed: any[] = [];
		const tabs = [file, tab(new stub.TabInputText(u1)), tab(new (stub as any).TabInputTextDiff(stub.Uri.file('/y'), u1)), tab(new (stub as any).TabInputCustom(u1, 'vscode.markdown.preview.editor')), tab(new (stub as any).TabInputWebview('mainThreadWebview-markdown.preview')), tab(undefined)];
		Object.assign(stub.window.tabGroups as any, { all: [{ tabs }], close: async (t: any[]) => { closed = t; } }); await W.__test.lockState(s); (stub.window.tabGroups as any).all = [];
		check('locking closes every kind of tab with notes in it (previews and images as custom editors too), and no other', closed.length === 4 && !closed.includes(file) && !w.unlocked);
	}
	{ // Found in a review of the code: each of these failed before
		const fdir = path.join(tmp, 'review'); await W.createEmptyVault(fdir, 'pw'); const f = await read(fdir); W.__test.setVault(f, 'f', true);
		const fu = (p: string) => stub.Uri.from({ scheme: 'joplin', authority: 'f', path: p }) as any, ffs = new W.JoplinFs(), n: Record<string, string> = {}, { keyId, keyText } = f.writeKey();
		const encodable = (p: string) => { try { return !!encodeURIComponent(p); } catch { return false; } }, wait = () => new Promise(r => setTimeout(r, 5));
		await W.withSyncLock(f, 'c', async () => {
			n.book = (await W.createFolder(f, '', 'B')).id; n.tag = (await W.createTag(f, 'T')).id; await W.createFolder(f, '', 'C');
			for (const k of ['a', 'b']) { await wait(); n[k] = (await W.createNote(f, n.book, 'Same', k)).id; await W.writeItem(f, W.newItem(6, undefined, undefined, { note_id: n[k], tag_id: n.tag })); }
			n.cut = (await W.createNote(f, n.book, `${'x'.repeat(149)}😀`, 'cut')).id; n.half = (await W.createNote(f, n.book, 'half a \uD83D character', `[a](:/${n.a}) [cut](:/${n.cut})`)).id;
			n.gone = (await W.createNote(f, n.book, 'Gone', 'theirs')).id; n.other = (await W.createNote(f, n.book, 'Other', 'o')).id;
			n.long = (await W.createNote(f, n.book, 'Long', `${'x'.repeat(65535 - 6)}\n![p](:/${'9'.repeat(32)})`)).id; // (its text's first block ends at the line break)
		}); f.rebuild();
		const exported = await W.exportMarkdown(f, '/', path.join(tmp, 'review-out'), { trash: false, conflicts: false, frontMatter: false, attachments: false }).then(r => r.notes, () => -1);
		check('a title cut in the middle of a character, or holding half of one: an address VS Code can write, and exported with its links', [...f.notePaths.values()].every(encodable) && exported === f.notes.size);
		const inTag = () => [...(f.lookup('/# Tags/T') as W.DirEntry).children.values()].map(e => `${(e as W.NoteEntry).noteId} ${e.name}`).sort().join(), first = n.a < n.b ? n.a : n.b, namesBefore = inTag();
		await wait(); await W.withSyncLock(f, 'c', () => W.updateItem(f, first, { body: 'edited' })); f.rebuild();
		check('same-named notes under a tag keep their names when one is edited (as in their notebook)', inTag() === namesBefore && namesBefore.includes(`${first} Same.md`));
		{ // a note is moved: VS Code hears of its old and new place; locked: of the placeholder
			const events: any[] = []; W.__test.fileChanges.event(e => events.push(...e)); const has = (type: number, p: string) => events.some(e => e.type === type && e.uri.authority === 'f' && e.uri.path === p);
			await ffs.rename(fu('/B/Other.md'), fu('/C/Other.md'), { overwrite: false });
			check('a moved note: deleted at its old place, created at its new one, nothing said of a note that stayed as it was', has(3, '/B/Other.md') && has(2, '/C/Other.md') && has(1, '/') && !has(1, '/C') && !events.some(e => e.uri.path === '/B/Long.md'));
		}
		fs.rmSync(path.join(fdir, `${n.gone}.md`)); // deleted on another device, then edited here before that is noticed
		await ffs.writeFile(fu('/B/Gone.md'), Buffer.from('mine'), { create: false, overwrite: true }); await W.__test.flush();
		check('an edit to a note deleted elsewhere, saved before that was noticed: kept once', [...f.notes.values()].filter(x => x.isConflict && x.body === 'mine').length === 1 && !f.unsaved);
		const unknown = W.newId(), outer = (id: string, text: string) => `id: ${id}\nparent_id: \nupdated_time: 2026-01-01T00:00:00.000Z\nencryption_cipher_text: ${text}\nencryption_applied: 1\ntype_: 1`;
		fs.writeFileSync(path.join(fdir, `${unknown}.md`), outer(unknown, W.encryptString(keyText, 'f'.repeat(32), 'x')));
		await f.load(); for (let i = 0; i < 3; i++) await f.load(undefined, new Set([`${n.a}.md`]));
		check('an item that can\'t be read is reported once, however often the folder is read again', f.errors.length === 1 && f.errors[0].startsWith(unknown));
		fs.rmSync(path.join(fdir, `${unknown}.md`));
		const file = path.join(fdir, `${n.long}.md`), whole = fs.readFileSync(file, 'utf8'), at = whole.indexOf('JED01'), first1 = at + 11 + parseInt(whole.substr(at + 5, 6), 16), cut = first1 + 6 + parseInt(whole.substr(first1, 6), 16);
		fs.writeFileSync(file, whole.substring(0, cut) + whole.substring(whole.indexOf('\n', at))); // its later blocks lost, each of the rest still valid
		const imposter = W.newId(); fs.writeFileSync(path.join(fdir, `${imposter}.md`), outer(imposter, W.encryptString(keyText, keyId, W.serializeItem(W.newItem(1, 'Imposter', 'x', { id: n.other, parent_id: n.book })))));
		await f.load(); const scan = await W.scanAttachments(f, [], 0);
		check('a note whose encrypted text lost its end is reported (not dropped unseen), so unused attachments are left alone', f.errors.some(e => e.startsWith(n.long)) && scan.problems.some(p => p.startsWith(n.long)) && !(await read(fdir)).notes.has(n.long));
		check('an item that claims another item\'s ID is reported, and never shown in its place', f.notes.get(n.other)?.title === 'Other' && f.errors.some(e => e.startsWith(imposter)) && f.errors.length === 2);
		const whens: string[] = ctx.extension.packageJSON.contributes.menus['explorer/context'].map((m: { when: string }) => m.when);
		const alternatives = (w: string) => { let x = w.replace(/=~ \/(\\.|[^/\\])+\//g, ''); while (/\([^()]*\)/.test(x)) x = x.replace(/\([^()]*\)/g, ''); return x.split('||'); };
		check('Explorer menu: every command is for notes only, whichever part of its condition holds', whens.every(w => alternatives(w).every(part => part.includes('resourceScheme == joplin'))));
		{ // with nothing chosen, a command says what it needs (each did nothing, or its own thing)
			const said: string[] = [], show = stub.window.showInformationMessage; stub.window.showInformationMessage = async (m: string) => { said.push(m); return undefined; };
			for (const command of [W.__test.trashItem, W.__test.restoreItem, W.__test.togglePin, W.__test.keepConflict]) await command(undefined as any);
			stub.window.showInformationMessage = show; check('a command with no note or notebook to act on says so, each the same way', said.length === 4 && said.slice(0, 3).every(m => m === 'Choose a note or a notebook.') && said[3].startsWith('Choose a note in'));
		}
		{ // long runs of punctuation (a ruled line, a title of dots): counted and named at once
			const ruled = (await W.withSyncLock(f, 'c', () => W.createNote(f, n.book, 'Ruled', `one two\n${'-'.repeat(60000)}\nthree, four - five`))).id; f.rebuild();
			const t0 = performance.now(), page = await W.infoText(f, ruled), name = W.portableName(`${'.'.repeat(60000)}x`, 'f'), took = performance.now() - t0;
			check(`a note with a line of 60,000 dashes, a title of 60,000 dots: Show Info and export names at once (${took.toFixed(0)} ms)`, took < 500 && /\| Words \| 5 \|/.test(page) && name === 'f');
			check('an exported name cut to 100 characters never ends in a dot or a space (Windows would drop it)', W.portableName(`${'a'.repeat(99)}. b`, 'f') === 'a'.repeat(99) && W.portableName('plain. ', 'f') === 'plain');
		}
		{ // a time no date can hold (a damaged item): the note is listed, dated as unknown, and exported like any other
			const odd = W.newItem(1, 'Odd time', 'x', { parent_id: n.book, is_todo: '0' }); for (const p of odd.props) if (p[0].endsWith('_time')) p[1] = '9'.repeat(20);
			await W.withSyncLock(f, 'c', () => W.writeItem(f, odd)); f.rebuild(); const got = [...f.notes.values()].find(x => x.title === 'Odd time');
			const out = await W.exportMarkdown(f, '/B/Odd time.md', path.join(tmp, 'review-odd'), { trash: false, conflicts: false, frontMatter: true, attachments: false }).then(r => r.notes, () => -1);
			check('a note with a time no date can hold: listed, and exported with its front matter', got?.updatedTime === 0 && out === 1 && Number.isFinite(f.mtimeOf(f.lookup('/B/Odd time.md')!)));
		}
		{ // the log: no titles through an error's text, an import's report or the search for a logged note
			const out = path.join(tmp, 'Export of My secret plan'), err = `ENOENT: no such file or directory, open '${path.join(out, "It's a secret.md")}'`, inside = `EBUSY: resource busy, rename '${path.join(fdir, 'temp', 'x.tmp')}' -> '${path.join(fdir, `${n.a}.md`)}'`;
			const logged = W.__test.untitled(`background task failed: Unable to read file 'joplin://${W.encodeFolder(fdir)}/B/My secret plan.md' (it is gone)\n  skipped: attachment ${n.a}: ${err}\n  ${inside}`);
			check('the log: an error loses a note\'s address and a path outside the sync folder, and keeps the sync folder\'s own files', !/secret/.test(logged) && logged.includes(`joplin://${W.encodeFolder(fdir)}/…`) && logged.includes('ENOENT: no such file or directory, open \'…\'') && logged.includes(inside));
			const from = path.join(tmp, 'review-in'); fs.mkdirSync(path.join(from, 'sub'), { recursive: true }); fs.writeFileSync(path.join(tmp, 'outside.txt'), 'x');
			fs.writeFileSync(path.join(from, 'Private title.md'), '---\ntags: [imported]\n---\n[next](<sub/Second one.md>) [out](../outside.txt)'); fs.writeFileSync(path.join(from, 'sub', 'Second one.md'), '[back](../Private%20title.md)'); fs.writeFileSync(path.join(from, 'binary.md'), Buffer.from([0, 1, 2]));
			let r!: Awaited<ReturnType<typeof W.importMarkdown>>; await W.withSyncLock(f, 'c', async () => { r = await W.importMarkdown(f, ['Private title.md', 'binary.md', path.join('sub', 'Second one.md')].map(x => path.join(from, x)), n.book, from); }); f.rebuild();
			const [first, second] = ['Private title', 'Second one'].map(t => [...f.notes.values()].find(x => x.title === t)!), found = W.parseFilters(`id:${first.id.substring(0, 8)}`, f).test!;
			check('import: files read one at a time, links both ways, tags; what it skipped names the note by ID, which search finds', r.notes === 2 && r.notebooks === 2 && first.body.includes(`(:/${second.id})`) && second.body === `[back](:/${first.id})` && f.tagTitles(first.id).join() === 'imported'
				&& r.skipped.length === 2 && r.skipped.some(x => x.startsWith(`a link in note ${first.id.substring(0, 8)} `)) && !r.skipped.some(x => x.includes('Private title')) && found(first) && !found(second));
			fs.writeFileSync(path.join(from, 'many.md'), '[l](target.md) and words\n'.repeat(20000)); fs.writeFileSync(path.join(from, 'target.md'), 'here');
			const t0 = performance.now(); await W.withSyncLock(f, 'c', () => W.importMarkdown(f, ['many.md', 'target.md'].map(x => path.join(from, x)), n.book)); f.rebuild(); const took = performance.now() - t0;
			const many = [...f.notes.values()].find(x => x.title === 'many')!, target = [...f.notes.values()].find(x => x.title === 'target')!;
			check(`import: a note with 20,000 links, each rewritten, at once (${took.toFixed(0)} ms)`, took < 3000 && many.body === `[l](:/${target.id}) and words\n`.repeat(20000));
			const keys: { command: string; when: string }[] = ctx.extension.packageJSON.contributes.keybindings, onNote = /(Heading|Note|toggleTodo|editTags|moveItem)$/;
			check('shortcuts that act on a note are taken only while a note is open, none while typing in the terminal', keys.filter(k => onNote.test(k.command)).length === 7 && keys.every(k => !onNote.test(k.command) || k.when.includes('resourceScheme == joplin'))
				&& keys.every(k => /search/.test(k.command) || /terminalFocus|editorTextFocus/.test(k.when)));
		}
		const told: any[] = []; W.__test.fileChanges.event(e => told.push(...e)); await W.__test.lockState(W.__test.state('f'), true);
		check('locking: VS Code hears that every note is gone and the placeholder is there', told.some(e => e.type === 2 && e.uri.path.startsWith('/🔒')) && told.some(e => e.type === 3 && e.uri.path === '/B/Same.md') && told.some(e => e.type === 3 && e.uri.path === '/# Tags/T'));
	}
	fs.rmSync(tmp, { recursive: true, force: true });
	console.log(failed ? `${failed} FAILED` : 'all passed');
	process.exit(failed ? 1 : 0);
})().catch(e => { console.error(e); process.exit(1); });
