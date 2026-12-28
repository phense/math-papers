// SPDX-License-Identifier: CC-BY-4.0
// Local TeX smoke test for the Markdown manuscript. Requires mathjax-full 3.2.2.
// This tests the extracted formulas, not the site's Markdown parser or CSS.
const fs = require('node:fs');
const path = require('node:path');
const {mathjax} = require('mathjax-full/js/mathjax.js');
const {TeX} = require('mathjax-full/js/input/tex.js');
const {CHTML} = require('mathjax-full/js/output/chtml.js');
const {liteAdaptor} = require('mathjax-full/js/adaptors/liteAdaptor.js');
const {RegisterHTMLHandler} = require('mathjax-full/js/handlers/html.js');
require('mathjax-full/js/input/tex/ams/AmsConfiguration.js');
require('mathjax-full/js/input/tex/newcommand/NewcommandConfiguration.js');

const adapter = liteAdaptor();
RegisterHTMLHandler(adapter);
const input = new TeX({
  packages: ['base', 'ams', 'newcommand'],
  tags: 'ams',
  formatError: (_, error) => { throw error; }
});
const html = mathjax.document('', {InputJax: input, OutputJax: new CHTML({fontURL: ''})});
const file = process.argv[2] || path.join(__dirname, '../paper/abel-nicolas-errors.md');
const code = fs.readFileSync(file, 'utf8').replace(/\$\x60([^\x60$]+)\x60\$/g, (_, s) => '$' + s + '$');

let inline = 0, display = 0, failed = 0, last = 0;
for (const match of code.matchAll(/^\$\$\n([\s\S]*?)\n\$\$$|\$([^$\n]+)\$/gm)) {
  if (code.substring(last, match.index).includes('$')) {
    throw new Error('Unmatched delimiter near offset ' + last);
  }
  last = match.index + match[0].length;
  const block = match[1] !== undefined;
  if (block) display++;
  else inline++;
  try {
    const result = adapter.outerHTML(html.convert(match[1] || match[2], {display: block}));
    if (result.includes('mjx-merror') || result.includes('data-mjx-error')) {
      throw new Error('MathJax rendering error');
    }
  } catch (error) {
    failed++;
    const line = code.substring(0, match.index).split('\n').length;
    console.error('Line ' + line, match[0], error.message);
  }
}
if (code.substring(last).includes('$')) throw new Error('Unmatched final delimiter');
if (!inline || !display) throw new Error('Expected both inline and display math');
console.log('MathJax ' + mathjax.version, {display, inline, failed});
process.exitCode = failed > 0 ? 1 : 0;
