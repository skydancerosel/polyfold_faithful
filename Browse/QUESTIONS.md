# Questions

Things I did not want to decide by guessing.

1. **Faithfulness from the comparison's verdicts.** The brief has three values (*literal*,
   *adapted*, *not a translation*); the comparison has seven verdicts for the 1,508 numbered
   statements (same 534, restated 427, stronger 158, explicit 152, extra 136, narrower 81,
   nothing 20) and three for the 275 G-items (gap, closed, nothing). The site shows the verdict as
   it is, and every `faithfulness` field is `null` ("not classified"). A natural map would be
   *same* → literal; *restated*, *explicit*, *stronger*, *narrower* → adapted; *extra*, *nothing*
   and the G-items → not a translation. Is that the map you want, or should faithfulness be set
   by hand only?

2. **Roots.** The Roots view uses the reviewer checklist's main statements
   (`Exposition/checklist/mains.json`, 352 names in six tiers), because that list already exists.
   Is that what should count as a root, or should roots be, say, every numbered *Theorem*, or a
   shorter hand-picked list?

3. **Status of the comparison readings.** Every V- and G-item starts as *AI-drafted*: as far as
   I know the readings in `Comparison.json` were drafted with a model, and there is no sign-off file
   yet (`Exposition/SIGNOFF.md` does not exist). If you have read and checked some, tell me which
   and I will record them as checked, with the date.

4. **Scope.** Only `Polyfold` (the book) is extracted. `GWMemoir` and `RoundTrip` are separate
   libraries in the same repository; should they be in this site, in their own sites, or left out?

5. **References in the comparison.** Two references name no declaration of this build:
   `Test · isSc1_iff_contDiffOn_of_finiteDimensional` (V1.13, V1.35). The module `Polyfold.Test` is
   not imported by `Polyfold.lean`, so it is not built. Three others name a namespace one level
   off (`…CoveringBasicConstruction.absBasic_theorem_19_7_29_content` for
   `GroupoidalCategory.absBasic_theorem_19_7_29_content`, V19.89; likewise
   `absFt_theorem_19_8_6_five`, V19.97 and G.273); the build finds them by their last name, which is
   unique in the module. Should the comparison's references be updated?

6. **Publishing size.** For `Polyfold` the data is 93 MB on disk (34 MB of it the Lean source; about 25 MB as served with gzip). On
   GitHub Pages that is fine to serve, but committing it on `main` at every rebuild would grow the
   repository by that much each time. Two ways out: publish from a separate branch that is
   replaced at each build (no history), or let the site read the `.lean` files that Pages already
   serves from the repository (then the data shrinks to about 60 MB, and the site must be rebuilt
   whenever the sources change). Which do you prefer? Nothing is published yet.

7. **Constructors.** Structure constructors (`Foo.mk`) are kept as declarations but hidden in the
   module tree. Should they be left out altogether?
