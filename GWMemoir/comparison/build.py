"""Build the comparison of the Gromov–Witten memoir with the formal statements.

Usage: python3 GWMemoir/comparison/build.py [outdir]

The Lean statements are cut out of the sources by excerpts.py; binders.json, written by binders.py, tells which
variables each of them uses.

Reads the rows in GWMemoir/comparison/ch*.json and values.json, checks that every declaration named there
exists in the Lean sources, and writes gw-beside-lean.html and Comparison.md (default: into this folder).
The format of the rows and the page are those of Exposition/build_comparison.py, which does the work; the
paths of the declarations are relative to GWMemoir/.

If the environment variable KATEX names a copy of katex.min.js (version 0.16) and node is installed, the
formulas are written into the page as MathML, and the page needs no script from the web. Otherwise it loads MathJax.
"""
import collections, html, json, os, pathlib, re, subprocess, sys, unicodedata

HERE = pathlib.Path(__file__).resolve().parent
PROJ = HERE.parents[1]
sys.path.insert(0, str(PROJ / 'Exposition'))
import build_comparison as B
import excerpts

T = B.T
T.LIB, T.ROOT = 'GWMemoir', PROJ / 'GWMemoir'
SOURCE = 'https://github.com/skydancerosel/polyfold_faithful/blob/main/'
PAPER = SOURCE + 'GWMemoir/paper/gw-polyfolds-lean.pdf'

B.PROJECT = 'GWMemoir'
B.TITLE = 'The Polyfolds of Gromov–Witten Theory beside Lean'
B.H1 = 'The Polyfolds of Gromov–Witten Theory <em>beside</em> Lean'
B.EYEBROW = 'Hofer–Wysocki–Zehnder · Memoirs AMS 248, no. 1179 (2017) · the statements compared'
B.DEK = ('The main statements of the memoir beside the statements the machine checked. The left column is Hofer, Wysocki '
         'and Zehnder, in our words, with their numbers and pages. The right column is what is proved in Lean, with every '
         'hypothesis written out. Below them stands the Lean itself.')
B.FOOT = ('Left column: H. Hofer, K. Wysocki, E. Zehnder, <em>Applications of Polyfold Theory I: The Polyfolds of '
          'Gromov–Witten Theory</em>, Memoirs AMS 248, no. 1179 (2017), paraphrased, with its numbers and pages. Right column: '
          'statements proved in Lean 4 with Mathlib in GWMemoir/, depending only on propext, Classical.choice and Quot.sound. '
          'Every declaration named here was looked up in the source by a program. The Lean code and this comparison were written '
          'by Claude models under the direction of Yongzhong Xu, and are now waiting to be read by the symplectic geometry community. '
          f'<a href="{PAPER}">The paper</a> · <a href="https://github.com/skydancerosel/polyfold_faithful">the code</a>.')
B.CHAPTERS = [
    ('V1', 'Chapter 1', 'Stable maps, the space Z, and the main results, Theorems 1.6–1.12'),
    ('V2', 'Chapter 2', 'Noded Riemann surfaces, gluing, Deligne–Mumford theory, sc-smoothness'),
    ('V3', 'Chapter 3', 'Good data, good uniformizing families, the polyfold structure and the bundle'),
    ('V4', 'Chapter 4', 'The Cauchy–Riemann section: regularizing, Fredholm, compactness'),
    ('V5', 'Chapter 5', 'The appendix: estimates, linear theory, orientation'),
    ('V6', 'Values of the invariant', 'Not in the memoir: the numbers computed as a test of the definitions'),
    ('G', 'Not formalized', 'Statements of the memoir with no formal counterpart, and what is used in their place'),
]


def load():
    items, gaps = [], []
    for f in [*sorted(HERE.glob('ch*.json')), HERE / 'values.json']:
        d = json.loads(f.read_text())
        items += d.get('items', [])
        gaps += d.get('notFormalized', [])
    items.sort(key=B.id_key)
    for k, g in enumerate(gaps, 1):
        items.append({'id': f'G.{k}', 'title': g['title'], 'verdict': 'gap', 'chips': [], 'diff': [],
                      'book': {'label': g['label'], 'page': g.get('page'), 'statement': g['book']},
                      'lean': {'statement': g['instead'], 'decls': []}})
    return items


RENDER = """
const katex = require(process.env.KATEX), out = [];
for (const [tex, display] of JSON.parse(require('fs').readFileSync(0, 'utf8')))
  out.push(katex.renderToString(tex, {displayMode: display, output: 'mathml', throwOnError: true, strict: 'error'}));
console.log(JSON.stringify(out));
"""


# Browsers ignore most values of `mathvariant`, so these letters are written with their own characters.
VARIANTS = {'double-struck': 'DOUBLE-STRUCK', 'script': 'SCRIPT', 'fraktur': 'FRAKTUR', 'bold': 'BOLD',
            'bold-italic': 'BOLD ITALIC', 'sans-serif': 'SANS-SERIF'}
LETTERS = {('double-struck', c): d for c, d in zip('CHNPQRZ', 'ℂℍℕℙℚℝℤ')} | \
          {('script', c): d for c, d in zip('BEFHILMRego', 'ℬℰℱℋℐℒℳℛℯℊℴ')} | \
          {('fraktur', c): d for c, d in zip('CHIRZ', 'ℭℌℑℜℨ')}


def letters(m):
    """One element of KaTeX's MathML with a letter style, with the characters of that style."""
    tag, style, text = m.groups()
    def one(c):
        if (style, c) in LETTERS:
            return LETTERS[style, c]
        kind = 'DIGIT' if c.isdigit() else 'CAPITAL' if c.isupper() else 'SMALL'
        try:
            return unicodedata.lookup(f'MATHEMATICAL {VARIANTS[style]} {kind} {unicodedata.name(c).split()[-1]}')
        except KeyError:
            return c
    return f'<{tag} mathvariant="normal">{"".join(map(one, text))}</{tag}>'


def typeset(page):
    """Replace the formulas outside of code, scripts and styles by MathML."""
    page = re.sub(r'<script>\s*window\.MathJax.*?</script>\s*<script src="[^"]*mathjax[^"]*"></script>', '', page, flags=re.S)
    parts = re.split(r'(<pre>.*?</pre>|<script.*?</script>|<style.*?</style>|data-s="[^"]*")', page, flags=re.S)
    rx = re.compile(r'\$\$(.+?)\$\$|\$([^$]+?)\$', re.S)
    found = [(html.unescape(m[1] or m[2]).replace(r'\overline{\mathcal M}', r'\bar{\mathcal M}'), bool(m[1])) for t in parts[::2] for m in rx.finditer(t)]
    done = subprocess.run(['node', '-e', RENDER], input=json.dumps(found), capture_output=True, text=True, check=True)
    rx_style = re.compile(r'<(m[a-z]+) mathvariant="(' + '|'.join(VARIANTS) + r')">([^<]*)</\1>')
    out = iter(rx_style.sub(letters, t) for t in json.loads(done.stdout))
    parts[::2] = [rx.sub(lambda m: next(out), t) for t in parts[::2]]
    print(len(found), 'formulas')
    # on a narrow screen a long formula scrolls inside its paragraph
    return ''.join(parts).replace('</style>', 'math{font-family:"STIX Two Math","Cambria Math","Latin Modern Math",math}.col p,.diff ul{overflow-x:auto;overflow-y:hidden}\n</style>', 1)


WORDS = re.compile(r"""(?P<c>/-.*?-/|--[^\n]*)|(?<![\w.])(?P<k>theorem|lemma|def|abbrev|structure|class|inductive|instance|"""
                   r"""noncomputable|private|protected|variable|where|extends|fun|let|have|if|then|else|match|with|by|open|in)(?![\w'])"""
                   r"""|(?<![\w.])(?P<s>Prop|Type|Sort)(?![\w'])""", re.S)


def coloured(code):
    """Lean code as HTML, with comments, keywords and sorts marked."""
    out, at = [], 0
    for m in WORDS.finditer(code):
        out += [html.escape(code[at:m.start()], quote=False),
                f'<span class="l{m.lastgroup}">{html.escape(m[0], quote=False)}</span>']
        at = m.end()
    return ''.join(out) + html.escape(code[at:], quote=False)


FOLD = 24  # longer excerpts are folded


def lean_panel(d, binders):
    path = B.lean_file(d['path'])
    context, text, _ = excerpts.excerpt(PROJ / path, d['line'], binders.get(d['full']))
    lines = (context + '\n' + text).strip().count('\n') + 1
    body = (f'<span class="ctx">{coloured(context)}</span>\n\n' if context else '') + coloured(text)
    fold = lines > FOLD
    return (f'<div class="lx{" fold" if fold else ""}"><p class="lcap"><b>{html.escape(d["full"].removeprefix(B.PROJECT + "."))}</b>'
            f'<a href="{SOURCE}{path}#L{d["line"]}">{html.escape(path)}, line {d["line"]}</a></p>'
            f'<pre>{body}</pre>'
            + (f'<button class="more" type="button">Show all {lines} lines</button>' if fold else '') + '</div>')


def with_lean(render_item, binders):
    """The row of the book's page, with the Lean statements in full below the two columns."""
    def render(it):
        row = render_item({**it, '_decls': []})
        if not it['_decls']:
            return row
        n = len(it['_decls'])
        panel = (f'<details class="leansrc" open><summary>The Lean statement{"s" if n > 1 else ""}'
                 f'{f" ({n})" if n > 1 else ""}</summary>' + ''.join(lean_panel(d, binders) for d in it['_decls']) + '</details>')
        return row.removesuffix('</article>') + panel + '</article>'
    return render


STYLE = """.leansrc{margin:12px 0 0;min-width:0}
.leansrc>summary{cursor:pointer;font-size:12.5px;font-weight:600;color:var(--lean-label);padding:4px 0}
.lx{margin:8px 0 0;border:1px solid var(--lean-rule);border-radius:4px;background:var(--lean-bg);min-width:0}
.lcap{display:flex;flex-wrap:wrap;gap:2px 14px;justify-content:space-between;margin:0;padding:7px 13px;
  border-bottom:1px solid var(--lean-rule);font-family:"IBM Plex Mono",ui-monospace,Menlo,monospace;font-size:11.5px;color:var(--muted)}
.lcap b{color:var(--ink);font-weight:600;overflow-wrap:anywhere} .lcap a{overflow-wrap:anywhere}
.lx pre{margin:0;padding:11px 13px;overflow-x:auto;font-family:"IBM Plex Mono",ui-monospace,Menlo,monospace;
  font-size:12.5px;line-height:1.55;color:var(--code-ink);tab-size:2}
.lx.fold pre{max-height:22em;overflow-y:hidden;-webkit-mask-image:linear-gradient(#000 75%,transparent);mask-image:linear-gradient(#000 75%,transparent)}
.lx .ctx{color:var(--muted)} .lx .lk{color:var(--accent);font-weight:600} .lx .ctx .lk{font-weight:400}
.lx .ls{color:var(--v-stronger)} .lx .lc{color:var(--muted);font-style:italic}
button.more,button.alllean{font:inherit;font-size:12px;cursor:pointer;color:var(--accent);background:none;border:0;padding:6px 13px 9px}
button.alllean{border:1px solid var(--rule);border-radius:4px;padding:4px 10px}
"""
SCRIPT = """<script>
document.addEventListener('click',function(e){
  var m=e.target.closest('button.more');
  if(m){ m.parentNode.classList.remove('fold'); m.remove(); return; }
  var a=e.target.closest('button.alllean'); if(!a) return;
  var hide=a.getAttribute('aria-pressed')!=='true';
  a.setAttribute('aria-pressed',hide?'true':'false'); a.textContent=hide?'Show the Lean':'Hide the Lean';
  document.querySelectorAll('details.leansrc').forEach(function(d){ d.open=!hide; });
});
</script>"""


def main(outdir):
    names = {'same': 'as in the memoir', 'extra': 'not in the memoir'}
    B.CHAPTER_ORDER = [p for p, _, _ in B.CHAPTERS]
    items = load()
    used = {it.get('verdict') for it in items}
    B.VERDICTS = [(k, names.get(k, n), t.replace('book', 'memoir')) for k, n, t in B.VERDICTS if k in used]
    B.VNAME = {k: n for k, n, _ in B.VERDICTS}
    bad = B.validate(items) + B.resolve_decls(items)
    for b in bad:
        print('  PROBLEM', b)
    print(len(items), 'rows', dict(collections.Counter(it['verdict'] for it in items)))
    binders = HERE / 'binders.json'
    B.render_item = with_lean(B.render_item, json.loads(binders.read_text()) if binders.exists() else {})
    page = B.render(items)
    page = page.replace('</style>', STYLE + '</style>', 1) + SCRIPT
    page = page.replace('<span class="shown" id="shown"',
                        '<button class="alllean" type="button" aria-pressed="false">Hide the Lean</button><span class="shown" id="shown"', 1)
    page = re.sub(r'The grey buttons are the declarations: click one to see\s+its exact statement in the source, with its file and line\.',
                  'Underneath stand the Lean statements, cut out of the source: definitions in full, theorems up to '
                  'their proof, with the variables they use in grey. The link opens the file at that line.', page)
    page = page.replace('<title>Polyfold Theory beside Lean</title>', f'<title>{B.TITLE}</title>')
    page = page.replace('states the result as the book states it,\nwith the page', 'states the result of the memoir in our words,\nwith the page')
    page = page.replace('no counterpart in the book', 'no counterpart in the memoir')
    page = page.replace('placeholder="Search statements, e.g. compact, quadrant, regularizing"',
                        'placeholder="Search, e.g. compact, orientation, gluing"')
    page = page.replace('document.querySelector(location.hash)', 'document.getElementById(location.hash.slice(1))')
    if not os.environ.get('KATEX'):
        print('KATEX is not set: the formulas are left to MathJax, from the web')
    else:
        page = typeset(page)
    (outdir / 'gw-beside-lean.html').write_text(
        '<!doctype html><html lang="en"><head><meta charset="utf-8">'
        '<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">'
        '</head><body>' + page + '</body></html>')
    text = B.markdown_source(items).replace('as the book states it', 'of the memoir, in our words').replace(
        'no counterpart in the book', 'no counterpart in the memoir')
    (outdir / 'Comparison.md').write_text(text)
    print('page', (outdir / 'gw-beside-lean.html').stat().st_size, 'bytes')
    return len(bad)


if __name__ == '__main__':
    sys.exit(1 if main(pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else HERE) else 0)
