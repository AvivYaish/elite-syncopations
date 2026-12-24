// Builds both VSIX files from the one source:
//   <name>-<version>.vsix              for GitHub: declares VS Code's proposed search APIs ("Let VS Code Search Notes…")
//   <name>-<version>-marketplace.vsix  for the Marketplace, which refuses extensions that declare proposed APIs
// The Marketplace build is the same code with "enabledApiProposals" (and the native search screenshot) taken out;
// the extension hides "Let VS Code Search Notes…" when the declaration is missing.
const fs = require('fs'), { execFileSync } = require('child_process');
const vsce = out => execFileSync(process.platform === 'win32' ? 'npx.cmd' : 'npx', ['vsce', 'package', '--no-dependencies', '-o', out], { stdio: 'inherit', shell: process.platform === 'win32' });
const pkgText = fs.readFileSync('package.json', 'utf8'), readme = fs.readFileSync('README.md', 'utf8'), pkg = JSON.parse(pkgText), base = `${pkg.name}-${pkg.version}`;

vsce(`${base}.vsix`);
try {
	const stripped = pkgText.replace(/^\s*"enabledApiProposals":.*\n/m, '');
	if (JSON.parse(stripped).enabledApiProposals) throw new Error('Could not take "enabledApiProposals" out of package.json');
	fs.writeFileSync('package.json', stripped);
	fs.writeFileSync('README.md', readme.replace(/^!\[[^\]]*\]\(pics\/native-search\.png\)\n+/m, ''));
	vsce(`${base}-marketplace.vsix`);
} finally {
	fs.writeFileSync('package.json', pkgText);
	fs.writeFileSync('README.md', readme);
}
