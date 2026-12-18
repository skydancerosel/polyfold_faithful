# Design

## Pipeline

1. **Extract** (`extract/Extract.lean`, run by `build.py` with `import <library>` prepended, through
   `lake env lean`). For every constant whose module lies under the configured prefixes it writes
   one JSON line: name, kind, module, source range, docstring, pretty-printed type, statement
   dependencies, proof or body dependencies, the instances among the statement dependencies, and
   the axioms. Generated constants (`foo.proof_1`, `foo.match_1`, `foo.eq_1`, `_private…` parts,
   auxiliary recursors, `noConfusion`) are folded into the declaration they belong to. A name like
   `eq_9_11` counts as generated only when its prefix is a definition or theorem, so a user lemma
   under a structure stays.
   - *Statement dependencies*: the constants of the type; for structures and inductive types, also
     the constants of the constructor types (the fields).
   - *Proof dependencies*: the constants of the value that are not in the type. For theorems, only
     library constants are kept (Mathlib lemmas used in proofs are not part of the audit). For
     definitions the whole body is kept, Mathlib included, because the body is what the
     definition means; Mathlib instances are left out.
   - *Axioms*: computed once for the whole dependency graph (memoized, iterative), as
     `#print axioms` would report them.
2. **Post-process** (`build.py`). Reads the extraction, the sources at `HEAD`, the comparison, the
   main statements and the human layer, and writes `site/data/`. Constants without a source range
   (`mk.inj`, `sizeOf_spec`, `eq_def`, …) are left out and counted in the report.

## Data (`site/data/`)

| file | loaded | contents |
|---|---|---|
| `index.json` | at start | `meta` (library, commit, Lean and Mathlib versions, date, counts), `modules`, `decls` (one row per declaration: `[name, kind, module, in-degree, flags, user name?]`; flags: 1 numbered statement, 2 root, 4 non-standard axiom, 8 has a reading), `items` (one row per V/G item in book order: `[id, chapter, label, title, verdict, status, faithfulness, declarations]`), `roots`, `tiers` |
| `mod/<Module>.json` | when the module is opened | the file's text at the commit (`src`), a name table `nt`, and per declaration: range `r` = `[start, end, name line, name start column, name end column]`, `pf`/`pe` (line and UTF-16 column where the proof starts, for theorems and instances), `doc`, `ty`, `sd`/`pd`/`ub`/`up` (indices into `nt`: statement dependencies, body or proof dependencies, used by statements, used by proofs only), `nsi` (Mathlib instances left out), `ax` (absent when exactly the three standard axioms), `deg`, `items`, `h` (the human entry) |
| `item/chNN.json` | when a card or view needs it | the comparison items of a chapter: book passage, reading, verdict, differences, declarations, faithfulness with its source (`hand` or `verdict`), and the item's human entry |
| `cone/<k>.json` | on the leaves page of root `k` | the library declarations the root's statement depends on, by module, and the Mathlib names at the boundary |
| `search.json` | on first focus of the search box | the words of each item's label, title, reading and book passage, and of each declaration reading |

The statement text shown on a card is cut from the module source (from the start of the
declaration to `pe`), so the Lean shown is always the exact text of the file at the commit, never a
copy that could drift. When a file differs from `HEAD` the module is marked `modified` and its
working-tree text is used.

**Cone of a root.** Start from the statement dependencies of the root; from every library
declaration reached, follow its statement dependencies and, for anything other than a theorem, its
body. Proofs are never followed. Names outside the library at which the walk stops form the Mathlib
boundary (instances left out).

**In-degree.** The number of library declarations whose statement or proof (or body) uses the
declaration.

## Site

Plain HTML, CSS and JavaScript, no build step and no framework. Three panes, after the layout of
the OpenSSL specification browser: the module tree, the module's source with the declaration
highlighted (its proof shaded), and the card. Names in the code that resolve to a library
declaration are underlined and open it. Readings, book passages and docstrings are rendered as
light Markdown with KaTeX (pinned 0.16.11 from jsDelivr; the only outside request). Fonts are
system fonts, with the project pages' faces first in the stacks when installed. There are no
trackers and no other outside services.

Search runs in the browser over the index: substring match on names (each word of the query must
occur), ranked by where the match is and by in-degree, then a subsequence match when there are few
hits; book numbers (`3.1.22`, `V2.14`, `G.12`) match item ids and labels; words match the readings.

## Choices

- **JSON rather than YAML** for the human layer: no extra dependency, and the build can check it.
- **Readings of comparison items stay in the comparison.** Copying them into the sidecars would
  give two places to edit.
- **The source is shipped with the data** (34 MB for `Polyfold`), so a published site is a snapshot
  that cannot drift from its line numbers. See `QUESTIONS.md` on publishing size.
