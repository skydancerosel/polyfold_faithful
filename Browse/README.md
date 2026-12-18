# Statement browser

A static website in which every declaration of the library has its own link, shown beside the
book's statement, a plain reading where one exists, and its audit status. It is built for the audit
method of the project: read the **roots** (the main statements), check the **leaves** (the
definitions they rest on, down to Mathlib), and keep an eye on the **crucial nodes** (what many
things depend on).

```
Browse/
  build.py          the one command: extract, then post-process into site/data/
  config.json       which library, which metadata (see "Another library")
  extract/          the Lean exporter (Extract.lean)
  human/            the human layer: one editable JSON file per module, and _items.json
  site/             the static site (index.html, app.js, lean.js, style.css) and site/data/ (generated)
  build/            raw extraction and the last build report (generated, not committed)
  DESIGN.md         the data format and the choices made
  QUESTIONS.md      what is still to be decided
```

## Regenerate

From the repository root, with the library built (`lake build`):

```bash
python3 Browse/build.py
```

This runs the Lean exporter (about 5 minutes and 7 GB of memory for `Polyfold`), then the
post-processor (under a minute), and prints a report (also in `Browse/build/report.json`):
declarations, references in the metadata that did not resolve, declarations with non-standard
axioms, and the size of the data. `--skip-extract` re-runs only the post-processor, which is enough
after editing the human layer or the comparison.

To look at the site locally:

```bash
python3 -m http.server 8765 --directory Browse/site
```

and open <http://localhost:8765/>. (Opening `index.html` as a file does not work: the page loads its
data with `fetch`.)

## Links

- `#m=<module>&d=<declaration>`: a declaration, e.g. `#m=Polyfold.Chapter1.ScBanach&d=Polyfold.ScScale`.
  The module may be left out.
- `#m=<module>`: a module.
- `#v=book`, `#v=roots`, `#v=crucial`, `#v=leaves&r=<k>`, `#v=item&i=V3.12`: the views.

Every card has a "copy link" button; the back and forward buttons follow the hash.

## The human layer

`human/<Module>.json` holds one entry per declaration, keyed by its full Lean name:

```json
"Polyfold.IsScOperator": {
  "reading": null,
  "book": ["V1.2"],
  "faithfulness": null,
  "status": "unread",
  "notes": ""
}
```

- `reading`: the plain-language statement of this declaration; Markdown with `$…$` for LaTeX.
- `book`: the numbered statements (comparison items) it belongs to.
- `faithfulness`: `literal`, `adapted` or `not a translation`, or `null`. Left `null`, it follows
  the verdict of the item it belongs to (below); a value set here wins.
- `status`: `unread`, `AI-drafted`, or `checked by YX (YYYY-MM-DD)`.
- `notes`: free text.

`human/_items.json` holds the same status, faithfulness and notes for each numbered statement
(V-items) and each place not translated literally (G-items). The item's reading, book passage,
verdict and list of differences are **not** copied here: the site reads them from
`Exposition/Comparison.json` at build time, so there is one source for them.

**Faithfulness from the verdict.** Unless an entry sets `faithfulness` by hand, the build takes it
from the comparison's verdict, using the map `faithfulnessFromVerdict` in `config.json`:

| verdict | faithfulness |
|---|---|
| same | literal |
| restated, explicit, stronger, narrower | adapted |
| extra, nothing, and every G-item (gap, closed) | not a translation |

The site marks such a value "(by verdict)", so it is never mistaken for one set by hand. The
human files keep `null` there; the map is applied at build time.

The build creates missing entries and never changes an existing one. Seeding gave every comparison
item the status `AI-drafted` (its readings were drafted with a model and nothing has been signed
off yet), and every declaration the status `unread`.

**Add or edit a reading.** Open the module's file in `human/`, put the text in `reading`, set
`status` to `AI-drafted` if a model wrote it and leave it `unread` otherwise. Then
`python3 Browse/build.py --skip-extract`.

**Mark a statement as checked.** Set its `status` to `checked by YX (2026-12-18)`: in the module
file for a declaration, in `_items.json` for a numbered statement. The site shows that status in
green; no other value is shown as checked, and a reading written by a model stays `AI-drafted` until
it is checked by hand.

The Lean pane always shows the exact source text. Paraphrase appears only in the reading boxes.

## Another library

Copy `config.json` and change:

- `id`, `title`, `repo`;
- `imports` (the modules the exporter imports) and `libs` (the module prefixes that count as the
  library);
- `comparison` (a comparison JSON with `items[].book.{label,page,statement}`,
  `items[].lean.{statement,decls}`, `items[].verdict`; `decls` entries are `Path/To/Module · Name`),
  or leave it out;
- `roots` (a JSON with `tiers[].mains` as `[label, full Lean name]` pairs), or leave it out.

Then `python3 Browse/build.py --config path/to/config.json`. `root` in the config is the repository
root, relative to the config file.
