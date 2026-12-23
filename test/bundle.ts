// The built extension (dist/extension.js), started as VS Code does with a notes workspace: every command declared in
// package.json exists, and a note is made, saved, found again and locked away.
import * as fs from 'fs';
import * as os from 'os';
import * as path from 'path';
import Module from 'module';
import * as stub from 'vscode';
import { createEmptyVault, folderUri, Vault } from '../src/extension';

const wait = async (what: string, done: () => unknown) => { for (let i = 0; i < 400; i++) { if (done()) return; await new Promise(r => setTimeout(r, 25)); } throw new Error(`Timed out: ${what}`); };

(async () => {
	const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'elite-syncopations-bundle-')), dir = path.join(tmp, 'notes'), pkg = JSON.parse(fs.readFileSync('package.json', 'utf8'));
	await createEmptyVault(dir, 'password');
	const commands = new Map<string, (...a: unknown[]) => Promise<unknown>>(), bars: any[] = [], none = () => ({ dispose() {} }), secrets = new Map<string, string>(), rows: any[] = [];
	// What the test stub lacks: every other member is a function that does nothing.
	const loose = (o: any): any => new Proxy(o, { get: (t, k) => (k in t ? t[k] : none) });
	const vscode = { ...stub, languages: loose({}), StatusBarAlignment: { Left: 1 }, ConfigurationTarget: { Global: 1, Workspace: 2 }, EventEmitter: stub.EventEmitter,
		commands: { executeCommand: async (c: string, ...a: unknown[]) => commands.get(c)?.(...a), registerCommand: (c: string, f: any) => { commands.set(c, f); return none(); } },
		workspace: loose({ ...stub.workspace, textDocuments: [], workspaceFolders: [{ uri: folderUri(dir), name: 'notes', index: 0 }] }),
		window: loose({ ...stub.window, tabGroups: loose({ all: [] }), createOutputChannel: () => ({ appendLine: (l: string) => { if (/failed/.test(l)) throw new Error(l); }, show() {}, dispose() {} }), createStatusBarItem: () => { const b = { text: '', show() {}, hide() {} }; bars.push(b); return b; },
			createTreeView: (_id: string, o: any) => { rows.push(o.treeDataProvider); return loose({}); } }),
		extensions: stub.extensions };
	const load = (Module as any)._load;
	(Module as any)._load = (id: string, ...a: unknown[]) => (id === 'vscode' ? vscode : load(id, ...a));
	stub.__answers.password = 'password';
	const extension = require(path.resolve('dist/extension.js'));
	extension.activate({ subscriptions: [], extension: { id: 'x', packageJSON: pkg }, globalStorageUri: { fsPath: path.join(tmp, 'store') }, globalState: { get: () => 'c', update: none },
		secrets: { get: async (k: string) => secrets.get(k), store: async (k: string, v: string) => { secrets.set(k, v); }, delete: async (k: string) => { secrets.delete(k); } } });

	const declared: string[] = pkg.contributes.commands.map((c: any) => c.command).filter((c: string) => !c.endsWith('.noteGone')), used = JSON.stringify([pkg.contributes.menus, pkg.contributes.keybindings]).match(/"command":"[^"]*/g)!.map(x => x.slice(11));
	const missing = [...declared.filter(c => !commands.has(c)), ...[...commands.keys()].filter(c => !declared.includes(c)), ...used.filter(c => !declared.includes(c) && !c.endsWith('.noteGone'))];
	if (missing.length) throw new Error(`Commands declared, registered and used differ: ${missing.join()}`);
	await wait('unlock', () => bars.some(b => b.text.includes('Notes: saved')));
	const labels = (r?: any): string[] => rows[0].getChildren(r).flatMap((x: any) => [x.label.label ?? x.label, ...labels(x)]);
	if (!['Sync Folders', 'notes', 'New Note…', 'Import Markdown…'].every(l => labels().includes(l))) throw new Error(`The section's rows: ${labels().join()}`);
	stub.__answers.password = 'Book'; await commands.get('eliteSyncopations.newNotebook')!(folderUri(dir));
	stub.__answers.password = 'First note'; await commands.get('eliteSyncopations.newNote')!(stub.Uri.from({ scheme: 'joplin', authority: folderUri(dir).authority, path: '/Book' }));
	await commands.get('eliteSyncopations.lock')!();
	const v = new Vault(dir); await v.unlock('password'); await v.load();
	if (v.notePaths.values().next().value !== '/Book/First note.md') throw new Error('The note wasn\'t saved.');
	if (!bars.some(b => b.text.includes('locked'))) throw new Error('Not locked.');
	await extension.deactivate();
	fs.rmSync(tmp, { recursive: true, force: true });
	console.log(`ok   the built extension: starts, ${commands.size} commands as declared, unlocks, makes a note, locks`);
	process.exit(0);
})().catch(e => { console.error(e); process.exit(1); });
