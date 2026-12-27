import SFT.Lift.CanonicalPart
import SFT.Lift.IndexPart
import SFT.Perturbation.TameFredholm

/-!
# Stokes' theorem for a consistent perturbation, from an orientation over an open part

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 15, 16, 18; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 9.1.2, 9.3.6, 12.5.4, Theorems 15.4.1, 15.4.3; Eliashberg–Givental–Hofer (arXiv math/0010059), 1.7.

`(F, W → X)` is a representative of `∂̄_J̃` over the space of buildings, `Λ` a consistent perturbation over `𝒰`, `Θ = Λ ∘ F`, and `V = indexClassPart R 𝒰 a i` the part of the class `a` over `𝒰` where the index of `∂̄_J̃` is `i`.

* **`ConsistentPerturbation.isTameBranched_index`**: for `i = d`, `1_V Θ` is a compact tame branched ep⁺-subgroupoid of dimension `d`. It is a consequence of (P1), (P4) and (P5), without orientations.
* **`ConsistentPerturbation.tameOrientedOver_of_orientation`**: an orientation `o` of `∂̄_J̃` over an open saturated part `V'` of `V` (`IsOrientationOver`) gives the canonical orientation of `Θ` over `V'` (Theorem 15.4.1).
* **`ConsistentPerturbation.stokes_of_orientation`**: for `i = 1`, that is `ind D = 2`, the sum over the boundary points of `1_V Θ` with the canonical orientation is zero.

So the conditions of `stokes_part` hold, and the only datum which is left is `o`: *a family `o_y` of orientations of `∂̄_J̃` at the smooth points of `V`, carried along by the transport along the sc-smooth paths in `V` and by the morphisms in `V`*.
For an admissible class it is to be the orientation with values in the decorations, `o_y = o(α, d)`, which there does not depend on `d`. It is not constructed here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open EpGroupoid StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {a : BClass H}

theorem isWFunctor_pullΛ : IsWFunctor R.S.A (pullΛ R Λ) := fun q => isWFunctorOn_pullΛ R Λ univ q trivial trivial

/-- The bundle in the model of a representative of `∂̄_J̃` is over a tame ep-groupoid. -/
theorem isTame_rep (R : CRRep δ) : R.S.A.X.PObj.IsTame := ((crBundle (buildingsData δ) holdsForSmall_true fibreTransitions).isTame_iff).1 (isTame_crBundle _ _ _) R.S R.hS

/-- The section in a representative of `∂̄_J̃` is an sc-Fredholm section functor with tame germ data. -/
theorem isTameFredholm_rep (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) : R.S.A.E.IsScFredholmSectionFunctor R.F ∧ R.S.A.B.IsScFredholmSectionTame R.F :=
  isTameFredholm_dbarJ hn δ R hR

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ)
include h

theorem hasRepNear_classPart {x : R.S.A.Obj} (hx : x ∈ classPart R 𝒰 a) : HasRepNear (pullΛ R Λ) x := (scPlusGermClass R.S.A).hasRepNear (h.isOver_classPart.2 x hx)

theorem generalPos_classPart {x : R.S.A.Obj} (hx : x ∈ classPart R 𝒰 a) (hpos : 0 < pullΛ R Λ (R.F x)) : IsInGeneralPositionAt R.F (pullΛ R Λ) x := h.generalPos x hx.1 hpos

/-- At the points of the support in the part of index `d` the index of `∂̄_J̃` is `d`. -/
theorem isIndexAt_of_mem (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) {i : ℤ} {x : R.S.A.Obj} (hx : x ∈ indexClassPart R 𝒰 a i) (hpos : 0 < pullΛ R Λ (R.F x)) : R.S.A.B.IsIndexAt R.F x i := by
  obtain ⟨K⟩ := exists_kernelBranching hF hft (isGoodPositionAt_of_hasRepNear hF hft (h.hasRepNear_classPart hx.1) hpos (h.generalPos_classPart hx.1 hpos))
  obtain ⟨j, hj⟩ := (LocalBranchingStructure.mem_supp_iff K.toLocalBranchingStructure K.mem_U).1 (show (0 : ℚ) < pullΛ R Λ (R.F x) by exact_mod_cast hpos)
  exact isIndexAt_of_mem_indexPart hx.2 (K.smooth j x hj)

/-- **The solutions of index `d` in a class are a compact tame branched ep⁺-subgroupoid of dimension `d`** (Definitions 9.1.2 and 9.3.6), extended by zero to the space of buildings. No orientation is used. -/
theorem isTameBranched_index (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (a : BClass H) (d : ℕ) :
    R.S.A.X.IsBranchedEpSubgroupoid ((indexClassPart R 𝒰 a d).indicator (modelTheta R Λ)) ∧ R.S.A.X.IsTameBranched ((indexClassPart R 𝒰 a d).indicator (modelTheta R Λ)) ∧
      R.S.A.X.IsNDimensional ((indexClassPart R 𝒰 a d).indicator (modelTheta R Λ)) d ∧ R.S.A.X.IsCompactBranched ((indexClassPart R 𝒰 a d).indicator (modelTheta R Λ)) := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  exact isTameBranched_indicator hF hft (hasScPlusSectionsThrough_rep R) isWFunctor_pullΛ (h.isOpen_indexClassPart d) (isSaturated_indexClassPart hF d) (fun x hx => h.hasRepNear_classPart hx.1)
    (fun x hx hpos => h.generalPos_classPart hx.1 hpos) (fun x hx hpos => h.isIndexAt_of_mem hF hft hx hpos) (h.isCompact_support_index hR hF hft d)

/-- **From an orientation of `∂̄_J̃` over an open part to the orientation of the solutions** (Theorem 15.4.1 over the part): the canonical lift satisfies the two conditions of `stokes_part`. -/
theorem tameOrientedOver_of_orientation {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
    {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy} {d : ℕ} {V : Set R.S.A.Obj} (hV : V ⊆ indexClassPart R 𝒰 a d) (ho : IsOrientationOver (isTame_rep R) hF hft hsec V o) :
    R.S.A.X.TameOrientedOver d V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o) :=
  theorem_15_4_1_over ho isWFunctor_pullΛ (fun _ hx => h.hasRepNear_classPart (hV hx).1) (fun _ hx hpos => h.generalPos_classPart (hV hx).1 hpos) fun _ hx hpos => h.isIndexAt_of_mem hF hft (hV hx) hpos

/-- **Stokes' theorem for the solutions of index one in a class** (`ind D = 2`, before the division by the translations): if `o` is an orientation of `∂̄_J̃` over the part `V` of index one of the class `a`, then `1_V Θ`, with the canonical orientation, is a compact oriented tame branched
ep⁺-subgroupoid of dimension one, and the sum over its boundary points is zero. -/
theorem stokes_of_orientation (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
    {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy} (ho : IsOrientationOver (isTame_rep R) hF hft hsec (indexClassPart R 𝒰 a 1) o) :
    let V := indexClassPart R 𝒰 a 1
    let T := extT V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o)
    ∃ (h1 : R.S.A.X.IsBranchedEpSubgroupoid (V.indicator (modelTheta R Λ))) (h2 : R.S.A.X.IsCompactBranched (V.indicator (modelTheta R Λ))) (h3 : R.S.A.X.IsOrientation (V.indicator (modelTheta R Λ)) T)
      (h4 : ∀ x ∈ EpGroupoid.supp (V.indicator (modelTheta R Λ)), ∃ C : R.S.A.X.OrientedTameStructure (0 + 1) (V.indicator (modelTheta R Λ)) x, C.Represents T),
      R.S.A.baseEP.boundaryBranchedMeasureDim1 h1 h2 h3 h4 (R.S.A.baseEP.constFormInfty 1) univ = 0 := by
  have h1 := h.tameOrientedOver_of_orientation (d := 0 + 1) (V := indexClassPart R 𝒰 a 1) subset_rfl ho
  exact h.stokes_part hR (h.isOpen_indexClassPart 1) (indexClassPart_subset 1) (isSaturated_indexClassPart hF 1) (h.isOpen_classPart_diff hft 1) _ h1.natural h1.tame

end ConsistentPerturbation

end SFT
