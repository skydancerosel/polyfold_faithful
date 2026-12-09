import Polyfold.Chapter19.ConstructionCheatsheetBasic
import Polyfold.Chapter19.ConstructionCheatsheetCovering
import Polyfold.Chapter19.PolyfoldStructureExamples
import Polyfold.Chapter19.CoveringPolyfoldExamples
import Polyfold.Chapter19.CoveringSquareTopologyExamples

/-!
Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Appendix A "Construction
Cheatsheet" (pp. 959–972), the authors' guide to how the constructions of Chapter 19 fit
together.  Numbers and pages are the 2021 text's.

# Construction cheatsheet: the four layers of Chapter 19

Each layer starts from combinatorial data on groupoidal categories (no topology), asks for a short
list of checks, and returns topological and sc-smooth structure.  Each layer uses the previous
one: the base `B` of layers 3 and 4, and the base `S` of layer 2, are layer 1.  The statements
are `theorem_A_1_2_one` … `summary_A_4_3_three` in `ConstructionCheatsheetBasic` (layers 1, 2)
and `ConstructionCheatsheetCovering` (layers 3, 4); this file gives, for every layer, a
construction satisfying all its hypotheses.  All names below are in `Polyfold.GroupoidalCategory`.

## Layer 1: a basic construction (§A.1; §§19.1–19.5)

* **Data.**  A groupoidal category `S` (Definition 19.1.1, p. 863; `GroupoidalCategory`), a
  uniformizer construction `F : S⁻ → SET` of uniformizers `Ψ : G ⋉ O → S` (Definitions 19.1.2,
  19.1.3, pp. 864–865; `C.UniformizerConstruction`), and a transition construction `𝓕` for `F`
  (Definition 19.1.6, p. 867).  The pair is a basic construction (Definition 19.1.7, p. 868;
  `B : C.BasicConstruction`).
* **To check.**  Every class of `|S|` contains an `α` with `F(α) ≠ ∅`
  (`hB : B.U.HasClassUniformizers`; it makes the natural topology `T = B.natTop hB` of Definition
  19.2.1 a topology), and `T` is metrizable (`hm`).  The criterion: properness (Definition 19.4.1
  (v2), `B.PropernessV2 hB`) and paracompactness, or properness and second countability
  (Theorem 19.4.6, Proposition 19.4.7; `theorem_A_1_2_properness`).
* **Result.**  The GCT `(S, T)` (`B.toGCTOfMetrizable hB hm`, Definition 17.1.1), each `Ψ ∈ F(α)`
  a local uniformizer (`toLocalUniformizer`), the M-polyfolds `M(Ψ, Ψ')` (`B.transPolyfold`,
  Theorem 19.5.1), the polyfold structure `(F, M)` (`toPolyfoldConstruction hm`, Definition
  17.1.8, Theorem 19.5.3) and the polyfold `((S, T), (F, M))` (`B.toCategoryPolyfold hB hm`).
  With tame, centred domains and `F(α) ≠ ∅` everywhere, the tame boundary is again a polyfold
  (Theorem 17.4.26).
* **Lean.**  `BasicConstruction.theorem_A_1_2_one`, `theorem_A_1_2_two`, `theorem_A_1_2_three`,
  `theorem_A_1_4`, `theorem_A_1_2_properness`, `theorem_A_1_2_tameBoundary`.

## Layer 2: a strong bundle over it (§A.2; §19.6)

* **Data.**  A functor `μ : S → Ban` (§19.6, p. 891; `μ : C.BanFunctor`), giving `E_μ` (`μ.cat`) and
  `P : E_μ → S` (`μ.proj`); a strong bundle uniformizer construction `F̄` of uniformizers
  `Ψ̄ : G ⋉ K → E_μ` over strong bundles `p : K → O` (Definitions 19.6.1, 19.6.3, pp. 891–892;
  `StrongBundleUniformizerConstruction μ`), inducing `F`; with a strong bundle transition
  construction, a basic strong bundle construction (Definition 19.6.6, p. 896;
  `B : C.BasicStrongBundleConstruction μ`, base `B.base`).
* **To check.**  Layer 1 for `B.base` (`hB`, and `T = B.topS hB` metrizable), and coherency
  (Definition 19.6.15, p. 902; `IsCoherent`): every `C = H'⁻¹ ∘ H` is a strong bundle
  isomorphism.  For `B` it holds automatically (`isCoherent_of_bundleTransitionData`).
* **Result.**  The metrizable topology `T̄ = B.topE hB` on `|E_μ|` with `|P|` continuous and
  onto (Theorem 19.6.8, Proposition 19.6.9), and the strong bundles
  `p : M(Ψ̄, Ψ̄') → M(Ψ, Ψ')` (`bundleBar`) with their structure maps (Theorem 19.6.13).
* **Lean.**  `BasicStrongBundleConstruction.theorem_A_2_1`.

## Layer 3: a finite-to-one covering of it (§A.3; §19.7)

* **Data.**  A functor `P : A → B` of groupoidal categories which is a finite-to-one covering
  (Definition 19.7.1, p. 906; `IsFiniteToOneCovering P`), a proper covering uniformizer
  construction `F̂` of pairs `(Ψ, Ψ̂)` (Definitions 19.7.3, 19.7.7, pp. 906, 908;
  `CoveringUniformizerConstruction P`), and a transition construction `𝓕` for the induced `F`
  of `B`: a basic construction for `P` (Definition 19.7.11, p. 910;
  `Bh : CoveringBasicConstruction P`, with `Bh.toBasic` its layer 1 for `B`).
* **To check.**  Layer 1 for `Bh.toBasic` (`hU : Bh.HasClassUniformizers`, `T_{|B|}`
  metrizable), and the continuity of the top target maps `t̂` (`hC : Bh.IsCompatible`), the
  reading of the opening of §19.7.
* **Result.**  The GCTs `A`, `B` (`Bh.gctA`, `Bh.gctB`, Theorem 19.7.25), `P` a proper covering
  functor (`GroupoidFunctor.IsProperCoveringGCT`, Definition 17.8.1), the M-polyfolds
  `M(Ψ̂, Ψ̂')` (`Bh.hatPolyfold`, Proposition 19.7.26) and the proper polyfold covering structure
  `(F̂, M)` (`Bh.toProperPolyfoldCoveringStructure`, `Bh.toProperPolyfoldCoveringFunctor`,
  Definition 17.8.13, Theorem 19.7.28).
* **Lean.**  `CoveringBasicConstruction.theorem_A_3_1_one`, `theorem_A_3_1_two`,
  `theorem_A_3_1_three`.

## Layer 4: a covering of strong bundles (§A.4; §19.8)

* **Data.**  A bundle covering square `𝔈`: `P : A → B` finite-to-one, `μ_A`, `μ_B` and
  `Θ : μ_A → μ_B ∘ P` (Definition 19.8.7, p. 941; `S : BundleCoveringSquare A B`); a uniformizer
  construction `F̃` of squares `(Γ̂, Γ, Ψ̂, Ψ)` (Definitions 19.8.10, 19.8.13, pp. 943, 948;
  `SquareUniformizerConstruction S`) and a compatible transition construction (Definition
  19.8.14): a basic construction (Definition 19.8.15, p. 949; `Bs : SquareBasicConstruction S`).
* **To check.**  The fields of `Bs.T`: class uniformizers, `T_{|B|}` metrizable, coherency of
  `(F̄, 𝓕)` for `P_B` (layers 1 and 2); and `hC`, the continuity of the top target maps (layer 3).
* **Result.**  Metrizable `|A|`, `|B|`, `|E_A|`, `|E_B|` (`natTopA`, `natTop`, `natTopEB`,
  `natTopEA`); for members `Γ̂, Γ̂'` the proper strong bundle covering square (Definition
  19.8.19) `p̂ : M(Γ̂, Γ̂') → M(Γ, Γ')` over `p : M(Ψ̂, Ψ̂') → M(Ψ, Ψ')` (`bundleSq`, `bundleG`,
  `pbarSq`, `pBmap`), with local isomorphisms `s`, `t`, an isomorphism `ι` and strong bundle maps
  `u`, `m` (Theorem 19.8.22).
* **Lean.**  `SquareBasicConstruction.summary_A_4_3_one`, `summary_A_4_3_two`,
  `summary_A_4_3_three`.

## Witnesses (this file)

* Layer 1: `reflectionBasic_theorem_A_1_4` (`ℤ/2 ⋉ ℝ`, reflection) and
  `z3Basic_theorem_A_1_2_tameBoundary` (`ℤ/3 ⋉ ℝ`, trivial action: tame, centred, `F(α) ≠ ∅`;
  its boundary is empty; the Chapter 17 witness with corners and a non-trivial group is
  `swap_theorem_17_4_26_tame`).
* Layer 2: `reflBanBasic_theorem_A_2_1` (the reflection bundle, `-1` acting by `-Id` on fibres).
* Layer 3: `absBasic_theorem_A_3_1` (the absolute-value covering, two sheets over `0`).
* Layer 4: `absSqBasic_summary_A_4_3` (the reflection bundle pulled back along it).

## Readings

* "Relation to the book" in each docstring: *as in the book*, *hypotheses explicit* (a hypothesis
  the appendix leaves to the standing conventions is written out) or *restated* (the statement is
  the closest one available under the existing definitions).  Theorems A.1.2, A.1.4, A.3.1 and
  A.4.3 have hypotheses explicit; Theorem A.2.1 is restated.
-/

set_option maxSynthPendingDepth 3

open Set Function Topology TopologicalSpace

noncomputable section

namespace Polyfold

namespace GroupoidalCategory

open EpGroupoid.Examples BasicConstruction

/-! ### Layer 1 -/

/-- **Theorem A.1.4 for `reflectionBasic`** (`ℤ/2 ⋉ ℝ`, `ℤ/2` acting by reflection): the
hypotheses hold (`reflectionBasic_hB`, `reflectionBasic_metrizableSpace`), the polyfold
`((S, T), (F, M))` has uniformizers covering `|S|`, and the group of every uniformizer acts
non-trivially. -/
theorem reflectionBasic_theorem_A_1_4 :
    (reflectionBasic.toCategoryPolyfold reflectionBasic_hB
        reflectionBasic_metrizableSpace).S.HasCoveringUniformizers ∧
      ∀ x, ∀ Ψ ∈ reflectionBasic.U.F x, ∃ (g : Ψ.G) (q : Ψ.O), g • q ≠ q :=
  ⟨(reflectionBasic.theorem_A_1_4 reflectionBasic_hB reflectionBasic_metrizableSpace).2.2.2.1,
    reflectionBasic_witness.2.1⟩

/-- **The tame boundary pointer for `z3Basic`** (`ℤ/3 ⋉ ℝ`, trivial action): the hypotheses of
`theorem_A_1_2_tameBoundary` hold (tame domain, `F(α) ≠ ∅` for every `α`, centred uniformizers,
`T` metrizable), so the tame boundary carries the tame polyfold structure of Theorem 17.4.26. -/
theorem z3Basic_theorem_A_1_2_tameBoundary :
    ∃ (hT : (toPolyfoldConstruction z3Basic_metrizableSpace).IsTame)
      (hS' : (toPolyfoldConstruction z3Basic_metrizableSpace).HasUniformizers)
      (hc' : (toPolyfoldConstruction z3Basic_metrizableSpace).HatContinuous)
      (hcent : (toPolyfoldConstruction z3Basic_metrizableSpace).IsCentred),
      ((toPolyfoldConstruction z3Basic_metrizableSpace).bdryConstruction hT hS' hc'
        hcent).IsTame :=
  let ⟨hT, hS', hc', hcent, _, h, _⟩ := z3Basic.theorem_A_1_2_tameBoundary z3Basic_hB
    z3Basic_metrizableSpace (fun Ψ => by rw [translationUnif_eq _ Ψ]; exact rnPolyfold_isTame)
    z3Basic_isCentred.1 z3Basic_isCentred.2.1
  ⟨hT, hS', hc', hcent, h⟩

/-! ### Layer 2 -/

/-- **Theorem A.2.1 for `reflBanBasic`** (the reflection bundle `ℝ × ℝ → ℝ`, `-1` acting by
`(x, v) ↦ (-x, -v)`): the hypotheses hold (`reflBanBasic_hB`, `reflBanBasic_metrizable`),
`(F̄, 𝓕)` is coherent, `T̄` on `|E_μ|` is metrizable, and the lift of `-1` over `0` is
non-trivial on the fibre. -/
theorem reflBanBasic_theorem_A_2_1 :
    StrongBundleUniformizerConstruction.IsCoherent reflBanBasic.rep.toTD ∧
      @MetrizableSpace _ (reflBanBasic.topE reflBanBasic_hB) ∧
      (reflBan.lift ((-1 : ℤˣ), 0) ⟨(0, 1), rfl⟩ : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ≠ (0, 1) :=
  let h := reflBanBasic.theorem_A_2_1 reflBanBasic_hB reflBanBasic_metrizable.1
  ⟨h.1, h.2.1, reflBan_lift_ne⟩

/-! ### Layer 3 -/

/-- **Theorem A.3.1 for `absBasic`** (`P : ℤ/2 ⋉ (ℤˣ × ℝ) → ℤ/2 ⋉ ℝ`, `(i, x) ↦ x`): the
hypotheses hold (`absCovP_isFiniteToOneCovering`, `absBasic_isCompatible`,
`absBasic_hasClassUniformizers`, `absBasic_metrizableSpace`), `P` is a proper covering functor
of the GCTs of Theorem A.3.1 (2), and the uniformizer at `0` has two sheets and a group acting
non-trivially. -/
theorem absBasic_theorem_A_3_1 :
    @GroupoidFunctor.IsProperCoveringGCT
      (absBasic.gctA absCovP_isFiniteToOneCovering absBasic_isCompatible
        absBasic_hasClassUniformizers absBasic_metrizableSpace)
      (absBasic.gctB absBasic_hasClassUniformizers absBasic_metrizableSpace) absCovP ∧
    absUnifZero.Ψh.model.fiber.ncard = 2 ∧
    ∃ (g : absUnifZero.Ψh.Ψ.G) (o : absUnifZero.Ψh.Ψ.O), g • o ≠ o :=
  ⟨(absBasic.theorem_A_3_1_two absCovP_isFiniteToOneCovering absBasic_isCompatible
      absBasic_hasClassUniformizers absBasic_metrizableSpace).2.2.2.2.2,
    absBasic_covering_polyfold_nondegenerate.2.2.2.2.2.2⟩

/-! ### Layer 4 -/

/-- **A.4.3 for `absSqBasic`** (the reflection bundle pulled back along the absolute-value
covering): the hypotheses hold (`absSqBasic_hypotheses`, with `absSqBasic_isCompatible`),
`|E_A|` is metrizable, the square `p̂` over `p` at the member `absSquareU 0` is a proper strong
bundle covering square, and that member has a non-injective `Ξ` and a group acting
non-trivially on `W`. -/
theorem absSqBasic_summary_A_4_3 :
    @MetrizableSpace _ (absSqBasic.Ft.natTopEA absSqBasic.T.𝓕 absSqBasic.T.isCoherent
      absSqBasic_isCompatible absSqBasic.T.hasClassUniformizers) ∧
    IsProperStrongBundleCoveringSquare (absSqBasic.Ft.bundleSq absSqBasic.T.𝓕 absSqUnif₀ absSqUnif₀)
      (absSqBasic.Ft.toPullback.bundleG absSqBasic.T.𝓕 absSqUnif₀.toPU absSqUnif₀.toPU)
      (absSqBasic.Ft.toPullback.pBmap absSqBasic.T.𝓕 absSqUnif₀.toPU absSqUnif₀.toPU)
      (absSqBasic.Ft.pbarSq absSqBasic.T.𝓕 absSqUnif₀ absSqUnif₀) ∧
    ¬ Injective (absSquareU 0).K.Ξ ∧
    ∃ (g : (absSquareU 0).Ψh.Ψ.G) (w : (absSquareU 0).K.W), g • w ≠ w :=
  ⟨(absSqBasic.summary_A_4_3_one absSqBasic_isCompatible).2.2.2,
    (absSqBasic.summary_A_4_3_two absSqBasic_isCompatible absSqUnif₀ absSqUnif₀).1,
    absSquareU_nondegenerate⟩

end GroupoidalCategory

end Polyfold
