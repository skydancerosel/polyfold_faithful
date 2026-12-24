"""Build the comparison of the Gromov–Witten memoir with the formal statements.

Usage: python3 GWMemoir/comparison/build.py [outdir]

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
         'hypothesis written out. Click a declaration to see the Lean it names.')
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
    page = B.render(items)
    page = page.replace('<title>Polyfold Theory beside Lean</title>', f'<title>{B.TITLE}</title>')
    page = page.replace('states the result as the book states it,\nwith the page', 'states the result of the memoir in our words,\nwith the page')
    page = page.replace('no counterpart in the book', 'no counterpart in the memoir')
    page = page.replace('placeholder="Search statements, e.g. compact, quadrant, regularizing"',
                        'placeholder="Search, e.g. compact, orientation, gluing"')
    page = re.sub(r'<p class="where">(GWMemoir/[^,<]+\.lean), line (\d+)',
                  lambda m: f'<p class="where"><a href="{SOURCE}{m[1]}#L{m[2]}">{m[1]}, line {m[2]}</a>', page)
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
