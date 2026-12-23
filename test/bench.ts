// npm run bench: times everyday work on a test folder made here (6,000 notes in 150 notebooks, 40 tags), never on your notes.
// Prints milliseconds (medians of repeated runs), to compare one version of the extension with another.
import * as fs from 'fs';
import * as os from 'os';
import * as path from 'path';
import { monitorEventLoopDelay } from 'perf_hooks';
import * as W from '../src/extension';
const S = require('vscode');
let seed = 42; const rnd = (n: number) => { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed % n; };
const words = 'the of and to in is was for on that with as by at from café ✓ 😀 project plan meeting notes idea budget travel recipe'.split(' ');
const prose = (n: number) => Array.from({ length: n }, () => words[rnd(words.length)]).join(' ');
const out: Record<string, number> = {};
const med = (a: number[]) => a.sort((x, y) => x - y)[a.length >> 1];
async function time(label: string, f: () => unknown, reps = 1) {
	const ts: number[] = []; let freeze = 0;
	for (let i = 0; i < reps; i++) { const h = monitorEventLoopDelay({ resolution: 1 }); h.enable(); const t = performance.now(); await f(); ts.push(performance.now() - t); await new Promise(r => setTimeout(r, 5)); h.disable(); freeze = Math.max(freeze, h.max / 1e6); }
	out[label] = +med(ts).toFixed(2); if (reps === 1) out[`${label} (freeze)`] = +freeze.toFixed(1);
}
(async () => {
	const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'elite-bench-')), dir = path.join(tmp, 'v'), pw = 'bench-pw';
	W.__test.setContext({ globalState: { get: () => 'bench', update: async () => undefined }, globalStorageUri: { fsPath: path.join(tmp, 'store') }, extension: { packageJSON: JSON.parse(fs.readFileSync('package.json', 'utf8')) } } as never);
	await W.createEmptyVault(dir, pw);
	let v = new W.Vault(dir); await v.unlock(pw); await v.load();
	const N = 6000, folders: string[] = [], tags: string[] = [], notes: string[] = [];
	await W.withSyncLock(v, 'b', async () => {
		for (let i = 0; i < 150; i++) folders.push((await W.createFolder(v, i < 15 ? '' : folders[rnd(folders.length)], `Notebook ${i}`)).id);
		for (let i = 0; i < 40; i++) tags.push((await W.createTag(v, i ? `tag ${i}` : 'pinned')).id);
		for (let i = 0; i < N; i++) notes.push((await W.createNote(v, folders[rnd(folders.length)], `${prose(3)} ${i % 50 === 0 ? 'dup' : i}`, `${prose(300)}${notes.length ? `\n[x](:/${notes[rnd(notes.length)]})` : ''}\n`, { isTodo: i % 7 === 0, completed: i % 14 === 0 })).id);
		for (let i = 0; i < 4000; i++) await W.writeItem(v, W.newItem(6, undefined, undefined, { note_id: notes[rnd(N)], tag_id: tags[1 + rnd(39)] }));
		for (let i = 0; i < 30; i++) await W.writeItem(v, W.newItem(6, undefined, undefined, { note_id: notes[rnd(N)], tag_id: tags[0] }));
	});
	await time('1,000 notes written', () => W.withSyncLock(v, 'b', async () => { for (let i = 0; i < 1000; i++) await W.createNote(v, folders[rnd(folders.length)], `extra ${i}`, prose(300)); }));
	v.lock();
	const open = async () => { const w = new W.Vault(dir); await w.unlock(pw); return w; };
	const cache = path.join(tmp, 'c', 'cache.bin');
	for (let i = 0; i < 3; i++) { v = await open(); await time(`cold load ${i}`, () => v.load()); if (i < 2) v.lock(); }
	out['unlock without the cache (median of 3)'] = med([0, 1, 2].map(i => out[`cold load ${i}`])); for (let i = 0; i < 3; i++) { delete out[`cold load ${i}`]; delete out[`cold load ${i} (freeze)`]; }
	await time('cache saved', () => v.saveCache(cache), 3);
	const w = await open();
	await time('unlock from the cache', async () => { await w.loadCache(cache); await w.load(); });
	w.lock();
	await time('tree rebuilt', () => v.rebuild(), 15);
	for (const f of ['updated', 'title', 'custom'] as const) await time(`order changed: notes by ${f}`, () => v.setSort({ ...W.DEFAULT_SORT, notesField: f }), 9);
	await time('order changed: notebooks by latest note', () => v.setSort({ ...W.DEFAULT_SORT, notebooksField: 'lastNoteUpdated', tagsField: 'noteCount' }), 9);
	v.setSort(W.DEFAULT_SORT);
	const plain = { caseSensitive: false, wholeWord: false, regex: false, includeTrash: false };
	await time('search: plain word', () => W.searchNotes(v, 'budget', plain), 7);
	await time('search: rare text', () => W.searchNotes(v, 'zzzz-not-there', plain), 7);
	await time('search: whole word', () => W.searchNotes(v, 'plan', { ...plain, wholeWord: true }), 7);
	await time('search: regex (worker)', () => W.searchNotes(v, 'bud+get', { ...plain, regex: true }), 5);
	await time('search: tag filter', () => { const f = W.parseFilters('tag:"tag 3" plan', v); return W.searchNotes(v, f.text, plain, { include: f.test }); }, 7);
	await time('search: notebook filter', () => { const f = W.parseFilters('notebook:"Notebook 1*" plan', v); return W.searchNotes(v, f.text, plain, { include: f.test }); }, 7);
	W.__test.setVault(v, 'bench');
	const s = W.__test.state('bench'), fsp = new W.JoplinFs(), deco = new W.JoplinDecorations(), uri = (p: string) => S.Uri.from({ scheme: 'joplin', authority: 'bench', path: p });
	const all: string[] = []; const walk = (d: W.DirEntry, p: string) => { for (const e of d.children.values()) { all.push(`${p}/${e.name}`); if (e.kind === 'dir') walk(e, `${p}/${e.name}`); } }; walk(v.root, '');
	out['tree entries'] = all.length;
	await time('Explorer: stat every entry', () => { for (const p of all) fsp.stat(uri(p)); }, 7);
	await time('Explorer: decorate every entry', () => { for (const p of all) deco.provideFileDecoration(uri(p)); }, 7);
	await time('Explorer: list every folder', () => { for (const p of all) if (v.lookup(p)?.kind === 'dir') fsp.readDirectory(uri(p)); }, 7);
	await time('backlinks of a note', () => { v.setDraft(notes[1], `y${Math.random()}`); W.__test.backlinks(v, notes[5]); }, 15);
	await time('info page of a notebook', () => W.infoText(v, folders[0]), 5);
	await time('unused-attachment scan', () => W.scanAttachments(v, [], 0), 3);
	await time('one save: write + rebuild + events (×30)', async () => { for (let i = 0; i < 30; i++) { await fsp.writeFile(uri(v.notePaths.get(notes[10])!), Buffer.from(`edit ${i} ${prose(300)}`), { create: false, overwrite: true }); await W.__test.flush(); } });
	await time('trash + restore 20 notes (one write each)', async () => { for (let i = 20; i < 40; i++) { await W.__test.trashItem(uri(v.notePaths.get(notes[i])!)); } for (let i = 20; i < 40; i++) await W.__test.restoreItem(uri(v.notePaths.get(notes[i])!)); });
	out['heap after (MB)'] = +(process.memoryUsage().heapUsed / 1e6).toFixed(0);
	console.log(JSON.stringify(out, null, 1));
	fs.rmSync(tmp, { recursive: true, force: true }); process.exit(0);
})().catch(e => { console.error(e); process.exit(1); });
