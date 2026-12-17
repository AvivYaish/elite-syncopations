// npm run stress: heavier checks than npm test, on test folders made here (never your notes): a 100-million-character
// note (unlock, cache, saving, history, info, search), damaged input, unlock/lock cycles, bulk Trash operations, and two
// devices saving at once. Prints each measurement; fails when a limit is passed. Needs about 8 GB of memory, ~3 minutes.
import * as fs from 'fs';
import * as os from 'os';
import * as path from 'path';
import * as crypto from 'crypto';
import { monitorEventLoopDelay } from 'perf_hooks';
import * as W from '../src/extension';
import DiffMatchPatch from 'diff-match-patch';

let failed = 0;
const check = (name: string, ok: unknown) => { if (!ok) failed++; console.log(`${ok ? 'ok  ' : 'FAIL'} ${name}`); };
const gc = () => (global as { gc?: () => void }).gc?.();
/** Runs `f`, measuring its time, the longest time VS Code's extensions would have been kept waiting, and the peak extra memory. */
async function measure<T>(label: string, f: () => Promise<T>): Promise<{ r: T; ms: number; freeze: number; mb: number }> {
	gc(); const base = process.memoryUsage().rss, h = monitorEventLoopDelay({ resolution: 2 }); let peak = 0;
	const tick = setInterval(() => { peak = Math.max(peak, process.memoryUsage().rss - base); }, 5); h.enable();
	const t = performance.now(), r = await f(), ms = performance.now() - t;
	await new Promise(res => setTimeout(res, 20)); h.disable(); clearInterval(tick);
	const out = { r, ms, freeze: h.max / 1e6, mb: peak / 1e6 };
	console.log(`     ${label}: ${(ms / 1000).toFixed(2)} s, longest freeze ${out.freeze.toFixed(0)} ms, peak +${out.mb.toFixed(0)} MB`);
	return out;
}
/** Prose-like text (it compresses as real notes do), with accents and emoji. */
function prose(chars: number) {
	const words = 'the of and to in is was for on that with as by at from his her which this an be or are not but café ✓ 😀'.split(' '), parts: string[] = [];
	for (let len = 0; len < chars;) {
		const line = `${Array.from({ length: 12 }, () => (Math.random() < 0.5 ? words[Math.floor(Math.random() * words.length)] : crypto.randomBytes(3 + Math.floor(Math.random() * 4)).toString('base64').replace(/[^a-z]/gi, 'e'))).join(' ')}\n`;
		parts.push(line); len += line.length;
	}
	return parts.join('').substring(0, chars);
}
const plainSearch = { caseSensitive: false, wholeWord: false, regex: false, includeTrash: false };

(async () => {
	const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'elite-stress-')), pw = 'stress-pw-1';
	W.__test.setContext({ globalState: { get: () => 'stress', update: async () => undefined }, globalStorageUri: { fsPath: path.join(tmp, 'store') } } as never);
	const open = async (dir: string) => { const v = new W.Vault(dir); await v.unlock(pw); return v; };

	console.log('Large note (100 million characters)');
	const big = path.join(tmp, 'large'), cache = path.join(tmp, 'cache', 'large.cache');
	await W.createEmptyVault(big, pw);
	let v = await open(big); await v.load();
	const book = await W.withSyncLock(v, 's', () => W.createFolder(v, '', 'Large')), text = prose(100_000_000);
	const note = (await measure('written', () => W.withSyncLock(v, 's', () => W.createNote(v, book.id, 'Hundred MB', text)))).r; v.lock();
	v = await open(big); const cold = await measure('unlock without cache', () => v.load());
	check('large note: unlocked without cache, its text exact, VS Code kept waiting under 0.5 s, under 700 MB more', v.notes.get(note.id)?.body === text && cold.freeze < 500 && cold.mb < 700);
	await measure('cache saved (the note in a file of its own)', () => v.saveCache(cache));
	const again = await measure('cache saved again (that file kept)', () => v.saveCache(cache));
	check('large note: saving the cache again doesn\'t write the note again (under 0.5 s)', again.ms < 500 && fs.readdirSync(path.dirname(cache)).length === 2);
	v.lock(); v = await open(big);
	const fromCache = await measure('unlock from the cache', async () => { const ok = await v.loadCache(cache); await v.load(); return ok; });
	check('large note: unlocked from the cache, nothing read from the sync folder, its text exact', fromCache.r && v.lastReadCount === 0 && v.notes.get(note.id)?.body === text);
	const save = await measure('first save of an edit', () => W.withSyncLock(v, 's', () => W.updateItem(v, note.id, { body: `${text}one more line\n` })));
	check('large note: first save without decrypting the file again (under 1 GB more, waiting under 0.5 s)', save.mb < 1000 && save.freeze < 500); v.rebuild();
	// History: the whole text, then a small edit, then 300 edits (Joplin's patches, made here in windows around each edit)
	const dmp = new DiffMatchPatch(), revIds: string[] = [];
	let cur = text; const versions = [cur];
	const windowed = (before: string, edits: [number, string][]) => { let delta = 0, after = before; const out: ReturnType<DiffMatchPatch['patch_make']> = [];
		for (const [pos, add] of edits) { const a = before.substring(pos - 64, pos + 64), b = `${a.substring(0, 64)}${add}${a.substring(64)}`;
			for (const p of dmp.patch_make(a, b)) { p.start1 += pos - 64; p.start2 += pos - 64 + delta; out.push(p); }
			after = after.substring(0, pos + delta) + add + after.substring(pos + delta); delta += add.length; }
		return { out, after }; };
	const patches: unknown[] = [[{ diffs: [[1, cur]], start1: 0, start2: 0, length1: 0, length2: cur.length }]];
	for (const edits of [[[5e7, '[middle]']], Array.from({ length: 300 }, (_, k) => [1000 + k * 300000, `[edit ${k}]`])] as [number, string][][]) { const r = windowed(cur, edits); patches.push(r.out); versions.push(cur = r.after); }
	await W.withSyncLock(v, 's', async () => { for (const [i, p] of patches.entries()) {
		const item = W.newItem(W.TYPE_REVISION, undefined, undefined, { parent_id: revIds[i - 1] ?? '', item_type: '1', item_id: note.id, item_updated_time: String(Date.now() - 1e6 + i),
			title_diff: W.escapeProp(JSON.stringify('[]')), metadata_diff: '{}', body_diff: W.escapeProp(JSON.stringify(JSON.stringify(p))) });
		revIds.push(item.props.find(x => x[0] === 'id')![1]); await W.writeItem(v, item);
	} });
	const hist = await measure('history listed and every version rebuilt', async () => {
		const revs = await v.revisionsOf(note.id); let last: { id: string; title: string; body: string } | undefined; const lengths: number[] = [];
		for (const [i, r] of revs.entries()) { await new Promise(res => setImmediate(res)); const x = W.revisionText(revs, i, last); last = x && { id: r.id, ...x }; lengths.push(x?.body.length ?? -1); }
		return lengths; });
	check('large note: 3 history entries, each rebuilt exactly (300 edits in one) in under 20 s', hist.r.join() === versions.map(x => x.length).join() && hist.ms < 20000);
	check('large note: reading its history keeps VS Code waiting under 0.8 s at a time', hist.freeze < 800);
	const info = await measure('Show Info page', () => W.infoText(v, note.id));
	check('large note: Show Info in under 20 s, with its statistics and history, VS Code waiting under 0.8 s at a time, under 1.2 GB more', /\| Words \| [\d,]+ \|/.test(info.r) && /## History \(3,/.test(info.r) && info.ms < 20000 && info.freeze < 800 && info.mb < 1200);
	const rx = await measure('regex search (in a worker)', () => W.searchNotes(v, 'caf[eé]+ ✓', { ...plainSearch, regex: true }));
	check('large note: a regex search runs beside VS Code (waiting under 0.2 s)', rx.r.total > 0 && rx.freeze < 200);
	const scan = await measure('unused-attachment check', () => W.scanAttachments(v, [], 0));
	check('large note: the unused-attachment check reads everything, nothing reported, VS Code waiting under 0.8 s at a time', !scan.r.problems.length && scan.freeze < 800); v.lock();

	console.log('Damaged large files (read a block at a time)');
	{ const dir = path.join(tmp, 'damaged'); await W.createEmptyVault(dir, pw); let d = await open(dir); await d.load();
		const f = await W.withSyncLock(d, 's', () => W.createFolder(d, '', 'D')), body = prose(4_000_000), n = await W.withSyncLock(d, 's', () => W.createNote(d, f.id, 'Large', body)); d.lock();
		const file = path.join(dir, `${n.id}.md`), good = fs.readFileSync(file, 'latin1'), at = good.indexOf('encryption_cipher_text: ') + 24, end = good.indexOf('\n', at);
		const cases: [string, string][] = [['cut short in the encrypted text', good.substring(0, at + 5e6)], ['cut short after it', good.substring(0, end + 1)],
			['a block length too large', `${good.substring(0, at + 11 + 34)}ffffff${good.substring(at + 11 + 34 + 6)}`], ['garbage after it', `${good.substring(0, end)}xyz${good.substring(end)}`],
			['windows line ends', good.replace(/\n/g, '\r\n')]];
		for (const [name, text] of cases) {
			fs.writeFileSync(file, text, 'latin1'); d = await open(dir); await d.load(); const got = d.notes.get(n.id)?.body;
			check(`damaged large file, ${name}: ${name.startsWith('windows') ? 'read exactly' : 'reported, not shown wrong'}`, name.startsWith('windows') ? got === body && !d.errors.length : got === undefined && d.errors.some(e => e.includes(n.id))); d.lock();
		}
	}
	console.log('Damaged input (6,000 cases)');
	const keys = new Map([['a'.repeat(32), 'b1'.repeat(256)]]), plain = W.serializeItem(W.newItem(W.TYPE_NOTE, 'Fuzz ✓', 'body 😀\n'.repeat(50), { parent_id: 'c'.repeat(32) }));
	const enc = W.encryptString('b1'.repeat(256), 'a'.repeat(32), plain), rnd = (n: number) => Math.floor(Math.random() * n);
	const mutate = (s: string) => { const a = [...s]; for (let i = rnd(8) + 1; i > 0; i--) { const p = rnd(a.length), k = rnd(4); if (k === 0) a[p] = String.fromCharCode(rnd(256)); else if (k === 1) a.splice(p, rnd(20)); else if (k === 2) a.splice(p, 0, '\n:{}"0f'.charAt(rnd(7))); else a.length = p; } return a.join(''); };
	let odd = 0, slowest = 0;
	for (let i = 0; i < 6000; i++) {
		const kind = i % 3, input = kind === 0 ? mutate(plain) : kind === 1 ? mutate(enc) : crypto.randomBytes(rnd(400)).toString(rnd(2) ? 'latin1' : 'base64'), t = performance.now();
		try { if (kind === 1) await W.decryptString(input, keys); else W.parseItem(input); } catch (e) {
			if (!(e instanceof Error) || e.constructor !== Error || (kind === 1 && !/^(Damaged|Data is not|Unsupported|Master key)/.test(e.message))) { odd++; if (odd < 4) console.log(`     unexpected: ${String(e).substring(0, 100)}`); }
		}
		slowest = Math.max(slowest, performance.now() - t);
	}
	check(`damaged input: always a plain, reportable error (slowest ${slowest.toFixed(1)} ms)`, !odd && slowest < 100);

	console.log('Many notes (3,000 in a notebook)');
	const many = path.join(tmp, 'many'); await W.createEmptyVault(many, pw);
	v = await open(many); await v.load();
	const shelf = await W.withSyncLock(v, 's', () => W.createFolder(v, '', 'Shelf'));
	await measure('3,000 notes written', () => W.withSyncLock(v, 's', async () => { for (let i = 0; i < 3000; i++) await W.createNote(v, shelf.id, `Note ${i}`, `text ${i} ${'words '.repeat(200)}`); })); v.rebuild();
	const ids = [...v.notes.keys()];
	await measure('moved to the Trash', () => W.withSyncLock(v, 's', () => W.trash(v, shelf.id))); v.rebuild();
	const trashed = ids.every(id => v.notes.get(id)?.deletedTime);
	await measure('restored', () => W.withSyncLock(v, 's', () => W.restore(v, shelf.id))); v.rebuild();
	check('many notes: all moved to the Trash, all restored', trashed && ids.every(id => !v.notes.get(id)?.deletedTime));
	await W.withSyncLock(v, 's', () => W.trash(v, shelf.id)); v.rebuild(); await v.saveCache(path.join(tmp, 'cache', 'many.cache')); v.lock();
	gc(); const heap = () => { for (let i = 0; i < 4; i++) gc(); return process.memoryUsage().heapUsed / 1e6; };
	const cycle = async () => { const w = await open(many); await w.loadCache(path.join(tmp, 'cache', 'many.cache')); await w.load(); await W.searchNotes(w, 'words', plainSearch); w.lock(); };
	await cycle(); const h0 = heap(); for (let i = 0; i < 20; i++) await cycle();
	check(`many notes: 20 unlock, search and lock cycles leave nothing behind (${(heap() - h0).toFixed(1)} MB)`, heap() - h0 < 5);
	v = await open(many); await v.load();
	await measure('Trash emptied (3,000 notes, for good)', () => W.withSyncLock(v, 's', () => W.deletePermanently(v, shelf.id))); v.rebuild();
	check('many notes: deleted for good, every file gone', ids.every(id => !fs.existsSync(path.join(many, `${id}.md`))));

	console.log('Two devices saving the same note at once (30 times)');
	const n = await W.withSyncLock(v, 's', async () => W.createNote(v, (await W.createFolder(v, '', 'Shared')).id, 'Shared', 'start')); v.lock();
	let lost = 0;
	for (let i = 0; i < 30; i++) {
		const a = await open(many), b = await open(many); await a.load(); await b.load();
		const r = await Promise.all([a, b].map((x, k) => W.withSyncLock(x, `device${k}`, () => W.updateItem(x, n.id, { body: `device ${k}, round ${i}` })).then(() => 'saved', e => (e instanceof W.ConflictError ? 'conflict' : 'error'))));
		if (r.sort().join() !== 'conflict,saved') lost++;
		a.lock(); b.lock();
	}
	check('two devices: one save goes through, the other is refused as a conflict (never both written)', !lost);

	fs.rmSync(tmp, { recursive: true, force: true });
	console.log(failed ? `${failed} FAILED` : 'all passed');
	process.exit(failed ? 1 : 0);
})().catch(e => { console.error(e); process.exit(1); });
