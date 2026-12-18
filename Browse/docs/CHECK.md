# Check of the polyfold build (commit 3fbb0d1)

**Extractor.** `python3 Browse/build.py`: 287 s for the Lean exporter (about 7 GB of memory),
66 s for the post-processor, 5 min 52 s in all. 42,452 constants exported; 1,974 generated ones
(`mk.inj`, `sizeOf_spec`, `eq_def`, …) left out; 40,478 declarations in 1,558 modules (28,593
theorems, 6,666 definitions, 2,841 fields, 923 abbreviations, 505 constructors, 499 structures,
378 instances, 70 notations, 3 inductive types). No declaration depends on an axiom other than
`propext`, `Classical.choice` and `Quot.sound`. Raw extraction 96 MB; site data 93 MB (index
3.6 MB, loaded up front).

**What broke and was changed.**
- Lean's own test for generated names treats `eq_<digits>` as an equation lemma, which dropped the
  user theorem `EpGroupoid.eq_9_11`; the exporter now treats such a name as generated only under a
  definition or theorem.
- `Prop`-valued instances were classified as theorems and notations as definitions; fixed.
- The first data was 197 MB; interning names per module, leaving out Mathlib instances, and cutting
  statements from the source instead of copying them brought it to 93 MB.

**In the browser** (screenshots in this folder):
1. deep link to a root, `#d=Polyfold.theorem_1_3_1` (01, 02);
2. its leaves, `#v=leaves&r=1`, and from there to the leaf `IsSc1` (03, 04);
3. search by book number `3.1.22` and by words `implicit function` (05, 06);
4. the book-order view, Chapter 1 (07);
5. a phone-width window, 375 × 812 (08);
6. the dark theme (09).

**Ten random entries by hand.** Ten declarations drawn at random (fixed seed) were opened in the
browser; the Lean text of each card was compared with `git show 3fbb0d1:<file>` at the card's
line range. All ten agree exactly: for the seven theorems the text is the file from the
declaration's first line up to its `:=`; for the three definitions it is the whole declaration.

| declaration | file:lines | shown |
|---|---|---|
| `StrongBundleChart.prod_K` | Chapter15/ProductBundle.lean:196 | statement |
| `Examples.OrbifoldSquare.smul_eq_self_iff` | Examples/OrbifoldSquareBundle.lean:49–50 | statement |
| `BundledMPolyfold.formsInfty_gMul` | Chapter4/ScFormsWedgeAssociativity.lean:560–561 | statement |
| `GCT.PolyfoldConstruction.tangentValue_model_mk` | Chapter17/BranchedTangent.lean:417–431 | statement |
| `EPLocalization.EPLoc.tangentHom_eq_tangentFunctor_map` | Chapter16/TangentLemma.lean:147–149 | statement |
| `SobolevCube.norm_Dop_le` | Chapter5/SobolevCubeSpaces.lean:192–193 | statement |
| `subPullbackData_retract_subset_base` | Chapter5/Theorem5315_Ends.lean:269–271 | statement |
| `…TransitionData.mulNbhdHomeomorph` | Chapter19/NaturalTopology.lean:624–641 | whole definition |
| `orthant` | Chapter2/PartialConeQuadrant.lean:108–109 | whole definition |
| `GroupoidalCategory.reflAbsSquare` | Chapter19/CoveringPullbackExamples.lean:237–240 | whole definition |

Across all 40,478 declarations, the recorded name position falls on the declaration's own name
except for constructors (they point at their structure), anonymous instances, notations and
macros (generated names), and fields inherited from a parent structure (they point at the
parent's name).
