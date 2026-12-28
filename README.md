# Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, in Lean 4

A formalization in Lean 4 and Mathlib of Hofer, Wysocki and Zehnder,
[*Polyfold and Fredholm Theory*](https://doi.org/10.1007/978-3-030-78007-4)
(Springer, Ergebnisse der Mathematik 72, 2021): Part I (Chapters 1–6), Part II (Chapters 7–11),
Part III (Chapters 12–16) and Part IV (Chapters 17–19). The Springer edition
is the authority; the reports cite its numbers and pages first, with the numbers of the 2014
preprint (Part I) and the 2017 arXiv version (Parts II–IV) in parentheses. It follows the same method as our formalizations of Milnor
([`math_faithful`](https://github.com/skydancerosel/math_faithful)).

The Lean code and the reports were written by Claude models under the direction of the project
lead. Lean checks every proof. The definitions have carried the theory's first large application:
Theorem 1.12 of the Gromov–Witten memoir is proved on top of this library, with no definition
changed for it. Whether the statements say what the authors meant is for human readers to confirm;
they are waiting to be read by the symplectic geometry community.

## Status

All four parts of the book, Chapters 1–19, are formalized, and the main theorems are proved. Lean
checks every proof: there is no `sorry`, and every declaration depends only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), checked in `Polyfold/Test.lean`.

**A worked example** ([`Exposition/WorkedExample-Mathematics.pdf`](Exposition/WorkedExample-Mathematics.pdf);
with references to the Lean proofs, [`Exposition/WorkedExample.pdf`](Exposition/WorkedExample.pdf)) carries Theorem 16.6.6 through on one
small polyfold: the orbifold ℂ/ℤ₅ with the section z ↦ z² of weight 2. No single-valued equivariant
perturbation makes it transversal, so multisections are needed. Every hypothesis of Theorem 16.6.6
holds together, and the invariant is 2/5; the same holds with an infinite-dimensional sc-Hilbert
factor.

**The Gromov–Witten memoir** ([`GWMemoir/`](GWMemoir/README.md); paper:
[`gw-polyfolds-lean.pdf`](GWMemoir/paper/gw-polyfolds-lean.pdf)). Theorem 1.12 of the authors' memoir *The Polyfolds of
Gromov–Witten Theory* is proved on top of the book for every closed symplectic manifold of positive dimension, with no
input assumed. The invariant of ℙ¹ for the class of the identity with three marked points, computed from the general
theorem, is 1. [The statements of the memoir beside the formal ones](https://skydancerosel.github.io/polyfold_faithful/GWMemoir/comparison/gw-beside-lean.html).

**Symplectic field theory** ([`SFT/`](SFT.lean)). The Hamiltonian of
[Eliashberg, Givental and Hofer](https://arxiv.org/abs/math/0010059) is constructed on top of the book, along the lines of
[Fish and Hofer's *Lectures on Polyfolds and Symplectic Field Theory*](https://arxiv.org/abs/1808.07147), for every closed manifold of
dimension at least 3 with a stable Hamiltonian structure whose periodic orbits are non-degenerate.

* **H ∘ H = 0**, with signs, for a perturbation, which exists:
  [`exists_hamiltonian_mul_self_eq_zero`](SFT/Invariance/HamiltonianTheorem.lean).
* **The homology does not depend on the perturbation**, up to an isomorphism of rings. On the algebra of the 2000 paper this is proved for
  contact forms and for dλ(v, Jv) ≥ 0 on ker λ
  ([`exists_paperHomologyEquiv_contact`, `exists_paperHomologyEquiv_perturbation`](SFT/Invariance/PaperInvarianceTheorem.lean)); without
  this condition, on a completion ([`exists_hbarHomologyEquiv_perturbation`](SFT/Invariance/HbarInvarianceTheorem.lean)).
* **An example.** For a mapping torus of the 2-torus the Hamiltonian and its differential are not zero, and neither is the homology:
  [`hamiltonian_ne_zero`](SFT/Examples/HamiltonianNonzero.lean),
  [`exists_hamiltonian_homology`](SFT/Examples/MappingTorusDifferential.lean).
* **Marked points.** For finitely many closed forms, H(t) ∘ H(t) = 0
  ([`exists_markedHamiltonian_mul_self_eq_zero`](SFT/Marked/EndTheorem.lean)), and the homology does not depend, up to isomorphism, on the
  perturbation, nor on the choice of the forms in their cohomology classes
  ([`hbarHomologyEquiv_closedForms`, `paperHomologyEquiv_closedForms`, `paperHomologyEquiv_closedForms_contact`](SFT/MarkedInvariance/ClosedFormTheorem.lean)).

What is not stated: the forms λ and ω, the complex structure J, the weights, the representative of ∂̄_J and the orientation data are the same for
the two perturbations, so this is not yet an invariant of the contact structure; there are no cobordisms; the theorems give an isomorphism but do not
name one; the variable T records the area of a curve, not its class in H₂(Q). The perturbations are those of the inductive construction.
These statements, too, are waiting to be read by the symplectic geometry community. `lake build SFT` checks the proofs.

**The classical case** of the worked example (same documents, last section): for a finite group G acting linearly on an
oriented vector space, a proper equivariant map φ and a regular value c, the invariant of
Theorem 16.6.6 is the classical count (1/|G|) · Σ_{x ∈ φ⁻¹(c)} sign Dφ(x), and the effective count is
the same sum over |G/K|, K the subgroup acting trivially. For z ↦ zᵏ on ℂ/ℤₚ it is k/p, and for
z ↦ z̄ᵏ it is −k/p; the same holds with an infinite-dimensional factor.

**The statements, checked from the book alone** ([`RoundTrip/`](RoundTrip/README.md)). For every formalized statement
of Chapters 1–11 and the main statements of Parts III and IV, a model shown only the book's statement
wrote it in Lean, and a separate prover compared it with the project's statement in Lean, with a check that
the comparison does not use the theorems being compared. Where the two differ, the difference is a reading
the comparison records (for example tame germ data, Definition 3.6.3), the blind writer's reading, or a
formal statement more general than the book's. Theorem 17.1.28 and Proposition 17.3.6 hold for one
uniformizer per lift; for every pair they do not hold as we read Definition 17.1.8 (Findings, Chapter 17,
item 16).

| | Chapters | State |
|---|---|---|
| Part I, *Basic Theory in M-Polyfolds* | 1–6 | Formalized; the main theorems proved, Theorems 5.3.15 and 6.7.1 included |
| Part II, *Ep-Groupoids* | 7–11 | Formalized, including branched integration and Stokes' theorem (Theorems 9.5.15–9.5.18) with the text's hypotheses, and on every ep-groupoid without partitions of unity, as Remark 9.5.19 expects |
| Part III, *Fredholm Theory in Ep-Groupoids* | 12–16 | Formalized; the main theorems proved, Theorems 14.1.9, 15.3.9, 16.4.6 and 16.5.7 as printed; Theorem 15.4.3 and Corollary 15.4.4 with the standing assumptions of §15.3 and no partitions of unity; Theorem 16.6.6 over all admissible perturbations, with no bump functions and no partitions of unity, the hypotheses in the model of the orientation being tame germ data and the index |
| Part IV, *Fredholm Theory in Groupoidal Categories* | 17–19 | Formalized; the main theorems proved, Theorems 17.1.18, 18.6.1, 19.5.1 and 19.6.13 included; Theorems 17.6.7 and 17.6.10 as printed |

Every numbered item of the book is compared with its formal version, with a verdict and every
difference listed. Where the formal version needs more than a translation of the text (a step left
to the reader, an example the text does not give, a convention left implicit, or a long argument
written out in full), the comparison records it (G.1–G.275) and says how it is formalized. Where a
formal statement is narrower than the book's, the comparison names the added hypothesis and shows
that it can be satisfied.

The trusted base, the declarations whose statements a reader has to check, is
`Exposition/checklist/TrustedBase.lean`. Nothing is assumed without proof.

## How to build and check it

Toolchain: Lean and Mathlib `v4.33.1`.

```bash
lake exe cache get                                         # Mathlib, once
lake build Polyfold                                        # the whole library
lake env lean -DmaxSynthPendingDepth=3 Polyfold/Test.lean  # #print axioms for every theorem
```

The last command must print, for every theorem, only `propext`, `Classical.choice` and `Quot.sound`
(or a subset): no `sorryAx`, no project axioms. The reports are checked against the Lean sources by
the scripts in `Exposition/`, run from the project folder:

```bash
python3 Exposition/check_names.py Exposition/Verification.md Exposition/Comparison.md   # every cited name exists
python3 Exposition/check_trace.py Exposition/ProofByProof.md                           # every trace tag resolves
python3 Exposition/build_comparison.py      # Comparison.json, Comparison.md, polyfold-beside-lean.html, lean-statements/
python3 Exposition/build_verification.py    # Verification.md, Verification.pdf
```

Where `lake` cannot run `git`, put a working `git` first on `PATH` before any `lake` call or
`Exposition/` script.

## Reading guide

| Document | What it is |
|---|---|
| `Exposition/ReviewerChecklist.md` | **Start here.** The statements and definitions a person has to check (Lean checks the rest), in tiers. |
| `Exposition/Path-16.6.6.md` | Checking one theorem: what a reader checks to trust Theorem 16.6.6, the statement first and then the definitions it uses, leaves first. |
| `Exposition/ConstructionCheatsheet.md` | The authors' guide to the constructions (Appendix A, "Construction Cheatsheet", pp. 959–972) in four layers: basic construction, strong bundle, finite-to-one covering, covering square. For each layer: the data, the checks, what you get, and the Lean statement (`theorem_A_1_2`, `theorem_A_1_4`, `theorem_A_2_1`, `theorem_A_3_1`, `summary_A_4_3` in `Polyfold/Chapter19/ConstructionCheatsheet*.lean`). |
| `Exposition/polyfold-beside-lean.html`, `Exposition/Comparison.md` | The comparison: every statement of the book beside its formal version, with the Lean statements in full, with the verdict (same, hypotheses explicit, stronger, narrower, restated, …) and every difference. |
| `Exposition/Verification.pdf` | The verified edition: the same items as a document, each ending in the sentence to confirm. |
| `Exposition/ProofByProof.pdf` | Every formal proof retold as mathematics, each step tagged with the Lean declaration that checks it. |
| `Exposition/Findings.md` | Points the text leaves implicit, hypotheses we made explicit, the readings chosen (branching points) and the examples behind them, with what was done about each. |
| `Exposition/WorkedExample-Mathematics.pdf`; `Exposition/WorkedExample.pdf` with the Lean references, summary in `Exposition/WorkedExample.md` | A worked example: the orbifold ℂ/ℤ₅ with the section z ↦ z², where multisections are needed and the invariant of Theorem 16.6.6 is 2/5, also with an infinite-dimensional sc-Hilbert factor; and the classical case, a finite group acting linearly on an oriented vector space, where the invariant is the signed count of solutions divided by the order of the group. |
| `RoundTrip/README.md`, `RoundTrip/REPORT.md`, `RoundTrip/REPORT-III-IV.md` | The round-trip audit of the statements: the method, how to run it, and the results item by item. |
| `GWMemoir/README.md` | The Gromov–Witten memoir (HWZ, Memoirs AMS 2017), a separate library on top of the book: its abstract statements in its own form, the concrete objects, and the readings; Theorem 1.12 for every closed symplectic manifold of positive dimension, with every input proved, and the invariant computed for constant spheres and for spheres of degree 1 in ℙ¹, with three marked points; the charts, bundles and orientation compared with the memoir's. Start with the paper, `GWMemoir/paper/gw-polyfolds-lean.pdf`, or the summary, `GWMemoir/SUMMARY.pdf`. |
| `SFT/Invariance/PaperInvarianceTheorem.lean`, `SFT/MarkedInvariance/ClosedFormTheorem.lean` | Symplectic field theory, a separate library on top of the book: the statements on the homology, with what they do not say in the text at the head of each file and in the docstrings. |
| `Exposition/Chapter1.md` … `Chapter11.md` | An expanded exposition of Parts I–II with complete proofs, for a first-year graduate student. |
| `Exposition/BookConcordance.md` | The 2014, 2017 and 2021 numberings side by side. |

The HTML pages open straight from the folder; they need no server.

**Where the files are.** A file's chapter folder is its position in the dependency order: a file in
`Polyfold/ChapterN/` imports only files of chapters ≤ N (Part I is Chapters 1–6, Part II 7–11,
Part III 12–16). A result whose proof needs machinery of a later chapter therefore lives in that
later folder: Chapter 3's theorems on the index along paths and its local constancy are in
`Polyfold/Chapter5/` (they use the bump functions of Chapter 5), and the results of §7.4 on tangent
maps of ep-groupoids are in `Polyfold/Chapter8/ZhouTangent.lean`. Each comparison row names the file
of every declaration it cites, so the book number leads to the file.

## Checking a statement

Open [the comparison](https://skydancerosel.github.io/polyfold_faithful/Exposition/polyfold-beside-lean.html)
in a browser: it shows each statement of the book beside its Lean statement in full, with the differences.
No Lean and no GitHub account are needed. Questions are welcome; send them to the maintainer of this project.

## Further mathematical questions

No theorem here depends on any of these; each is stated precisely in the Findings.

* Do the germ reading and the whole-chart reading of Definition 3.1.11 (p. 96) agree for sections
  sc-smooth on `X`?
* Does a weak bump function (Definition 5.5.2, p. 229) give one non-zero at a given point of a general
  M-polyfold?
* Is the index locally constant along the zero set for germ data that are not tame?
* The text's own Question 4.2.4 (p. 187).

Remark 9.5.19 (p. 451) expects that sc-smooth partitions of unity are "very likely not needed" for
Stokes' theorem on ep-groupoids. It holds without them on every ep-groupoid, along the route the remark
sketches (`EP.stokesWithoutPartitions_all`), and Theorems 16.4.6, 17.6.7 and 17.6.10 hold as printed with it.

Corollary 5.2.5 (p. 213) holds for one family `P^i : Y^i → X^i` indexed by `i`, with `P^{i+1} = (P^i)^1`
(`BundledStrongBundle.corollary_5_2_5_family`).

On the text's question on p. 340, whether property (5) of Definition 7.1.3 follows from (1)–(4): as
we read the definition, the Čech groupoid of a Prüfer-type surface with uncountably many charts
satisfies (1)–(4) but not (5)
(`exists_epGroupoid_not_hasParacompactOrbitSpace`).

**Not formalized, by decision:** the infinite-dimensional examples of the applications (splicings);
preprint Theorem 5.27 (in neither the 2017 nor the 2021 text); the pull-back of forms on `∂X` along a
general sc-smooth map, which the 2021 text does not use beyond Theorem 6.7.1.

## License

The Lean code is under the [Apache License 2.0](LICENSE), the license of Mathlib; the prose is under
[CC BY 4.0](LICENSE-CC-BY-4.0). *Polyfold and Fredholm Theory* remains the copyright of its authors and
publisher; the source texts are not distributed.

## For maintainers

`HANDOFF.md` has the conventions, the layout and the checks that must pass after every change. Lean
names use the 2021 numbers (`theorem_3_6_8` is Theorem 3.6.8); suffixes mark other forms:
`_preprint`, `_2017` (an earlier version's statement), `_hyp` (with auxiliary hypotheses). One file:
`lake env lean -DmaxSynthPendingDepth=3 Polyfold/Chapter1/ScBanach.lean`.
