export class EventEmitter<T> { listeners: ((e: T) => void)[] = []; event = (l: (e: T) => void) => { this.listeners.push(l); return { dispose() {} }; }; fire(e: T) { this.listeners.forEach(l => l(e)); } dispose() {} }
export const Uri = { file: (p: string) => ({ scheme: 'file', fsPath: p, path: p, toString: () => `file://${p}` }), from: (c: { scheme: string; authority?: string; path: string }): any => ({ authority: '', ...c, with: (x: object) => Uri.from({ ...c, ...x }), toString: () => `${c.scheme}:${c.authority ? `//${c.authority}` : ''}${encodeURI(c.path)}` }) };
export enum FileType { File = 1, Directory = 2 }
export enum FilePermission { Readonly = 1 }
export class FileSystemError extends Error { static Unavailable(m: string) { return new FileSystemError('Unavailable: ' + m); } static FileNotFound(u: any) { return new FileSystemError('NotFound ' + u.path); } static NoPermissions(m: string) { return new FileSystemError('NoPermissions: ' + m); } static FileNotADirectory() { return new FileSystemError('NotADir'); } static FileIsADirectory() { return new FileSystemError('IsADir'); } static FileExists(u: any) { return new FileSystemError('Exists ' + (u?.path ?? '')); } }
export enum TreeItemCollapsibleState { None = 0, Collapsed = 1, Expanded = 2 }
export class TreeItem { [k: string]: any; constructor(public label: string, public collapsibleState?: number) {} }
export class ThemeIcon { static Folder = 'folder'; constructor(public id: string) {} }
export class Disposable { constructor(public f: () => void) {} }
export enum FileChangeType { Changed = 1, Created = 2, Deleted = 3 }
export class Range { constructor(public sl: number, public sc: number, public el: number, public ec: number) {} }
export class Selection { public start: any; constructor(l: number, c: number) { this.start = { line: l, character: c }; } }
export const TextEditorRevealType = { AtTop: 3 };

export const __commands: any[][] = [];
export const commands = { executeCommand: async (...a: any[]) => { __commands.push(a); return undefined; } };

const settings: Record<string, unknown> = { 'files.autoSave': 'afterDelay', 'files.autoSaveDelay': 500, cache: false };
const defaults: Record<string, { default: unknown }> = JSON.parse(require('fs').readFileSync('package.json', 'utf8')).contributes.configuration.properties;
export const workspace = { getConfiguration: (s?: string) => ({ get: (k: string, d?: unknown) => (k in settings ? settings[k] : d ?? defaults[`${s}.${k}`]?.default), inspect: () => ({}), update: async () => undefined }), textDocuments: [] as any[] };
export const __settings = settings;
const log = (kind: string) => async (m: string) => { console.log(`  [${kind}] ${m}`); return undefined; };
// Tests can set answers: __answers.warning (button to press), __answers.pick (items to keep picked: (items) => items).
export const __answers: { warning?: string; pick?: (items: any[]) => any; password?: string; asked?: number; quickPick?: any } = {};
export const window = {
	showWarningMessage: async (m: string, ...rest: any[]) => { console.log(`  [warning] ${m}${rest[0]?.detail ? ` (${rest[0].detail})` : ''}`); return rest.includes(__answers.warning) ? __answers.warning : undefined; },
	showInformationMessage: log('info'), setStatusBarMessage: (m: string) => { log('status')(m); return { dispose() {} }; }, showErrorMessage: log('error'), activeTextEditor: undefined, tabGroups: { all: [] },
	showQuickPick: async (items: any[], o: any) => { console.log(`  [pick] ${o?.title}: ${items.map(i => i.label).join(', ')}`); return __answers.pick ? __answers.pick(items) : undefined; },
	withProgress: async (_o: any, fn: (p: any, t: any) => Promise<any>) => fn({ report() {} }, { onCancellationRequested: () => ({ dispose() {} }) }),
	showTextDocument: async (uri: any) => { console.log(`  [opened] ${uri.path}`); },
	createQuickPick: () => { const on = (k: string) => (f: any) => { qp[k] = f; return { dispose() {} }; }, qp: any = { items: [], selectedItems: [], onDidChangeValue: on('changed'), onDidAccept: on('accepted'), onDidHide: on('hidden'), onDidTriggerItemButton: on('button'), show() {}, hide() {}, dispose() {} }; __answers.quickPick = qp; return qp; },
	showInputBox: async (o: any) => { __answers.asked = (__answers.asked ?? 0) + 1; console.log(`  [asked] ${o?.title}`); return __answers.password; },
};
export enum ProgressLocation { Notification = 15 }
export const env = {};
export class TabInputText { constructor(public uri: unknown) {} }
export class DataTransferItem { constructor(public value: unknown) {} }
export class ThemeColor { constructor(public id: string) {} }

export const __extensions: string[] = [];
export const extensions = { getExtension: (id: string) => (__extensions.includes(id) ? { id } : undefined), onDidChange: () => ({ dispose() {} }) };

export class RelativePattern { constructor(public base: unknown, public pattern: string) {} }
(workspace as any).createFileSystemWatcher = () => ({ onDidChange() {}, onDidCreate() {}, onDidDelete() {}, dispose() {} });
export class CompletionItem { [k: string]: any; constructor(public label: string, public kind?: number) {} }
export enum CompletionItemKind { File = 16, Reference = 17 }
export class MarkdownString { constructor(public value: string, public supportThemeIcons?: boolean) {} }
export class TabInputTextDiff { constructor(public original: unknown, public modified: unknown) {} }
export class TabInputCustom { constructor(public uri: unknown, public viewType: string) {} }
export class TabInputWebview { constructor(public viewType: string) {} }
