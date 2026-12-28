import SFT.Marked.OrientedProduct
import SFT.Marked.StokesFaces

/-!
# The oriented sheets at a point are the oriented kernels of the branches

HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 9.3.8, 9.3.10, 15.4.2, Theorem 15.4.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1, 18.4.

Let `C` be an oriented tame branching structure which describes the canonical orientation of the solution set of `(f, Λ)`: at each `y` the sum `∑ σᵢ · T_y(Mᵢ, oᵢ)` over the sheets through `y` is `∑_L σ_L · (ker L, o_L)`. The weights are positive, so no terms cancel, and the following holds at **every** point `y` of the sheets, without an exceptional null set. The sheets need not be those of a
local branching structure of `Λ ∘ f` which is described by kernels.

* `OrientedTameStructure.sum_sheets_eq`, **`exists_branch_of_sheet`**: every `T_y(Mᵢ, oᵢ)` is `(ker L, o_L)` for a branch `L`, and the weights agree;
* `OrientedTameStructure.sum_boundarySheets_eq`, **`exists_branch_of_boundarySheet`**: the same for the boundary sheets `∂₁Mᵢ` with the boundary orientation and `ker L ∩ T^R_yX`, where `L` has reduced codimension one;
* **`ConsistentPerturbation.exists_branch_sheet`**, **`exists_branch_boundarySheet`**, `sum_sheet_weights`, `sum_boundarySheet_weights`: these for the solutions of a consistent perturbation, for all indices.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped NNRat Topology
open Set Function Module Polyfold Polyfold.MPolyfold Polyfold.EpGroupoid Polyfold.SBLocalization

noncomputable section

universe u

namespace Polyfold

namespace SBLocalization

open StrongBundle Linearization15

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {Λ : A.W → ℚ≥0}

/-- The reduced part of `ker L`, as a set of tangent vectors, is the reduced part of the space of `(ker L, o_L)`. -/
theorem boundaryCarrier_kerCarrier (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) :
    A.X.PObj.boundaryCarrier (Subtype.val '' (LinearMap.ker L : Set (A.X.PObj.tangentFiber x))) = Subtype.val '' ((LinearMap.ker L ⊓ A.X.PObj.redFiber x : Submodule ℝ (A.X.PObj.tangentFiber x)) : Set (A.X.PObj.tangentFiber x)) := by
  ext β
  constructor
  · rintro ⟨⟨α, h2, rfl⟩, h3⟩
    refine ⟨α, ⟨h2, mem_redFiber.2 ?_⟩, rfl⟩
    unfold IsReducedTangent at h3
    rwa [show A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α.1) = A.X.PObj.levelVal 1 x from congrArg _ α.2] at h3
  · rintro ⟨α, ⟨h2, h3⟩, rfl⟩
    refine ⟨⟨α, h2, rfl⟩, ?_⟩
    unfold IsReducedTangent
    rw [show A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α.1) = A.X.PObj.levelVal 1 x from congrArg _ α.2]
    exact mem_redFiber.1 h3

section Sheets

variable (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hF.2 y hy) {x₀ : A.Obj} (K : KernelBranching A f Λ x₀) (hyK : A.X.PObj.levelVal 1 x ∈ K.U) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet)

section Interior

variable {n : ℕ} {Θ : A.Obj → ℚ} {x₁ : A.Obj} (C : A.X.OrientedTameStructure n Θ x₁) (hC : canonicalOrientation Λ hF.2 hsec o (A.X.PObj.levelVal 1 x) = C.toOriented.orientedSum (A.X.PObj.levelVal 1 x))

open Classical in
include K hyK hC in
/-- **The oriented tangent spaces of the sheets through `y`, with their weights, are the oriented kernels of the branches with theirs**: the sums of any function agree. -/
theorem OrientedTameStructure.sum_sheets_eq (F : A.X.PObj.OrTangent → ℚ) :
    (∑ i, if A.X.PObj.levelVal 1 x ∈ C.M i then C.σ i * F ((C.orient i).tangent (A.X.PObj.levelVal 1 x)) else 0) = (linearization f Λ x).sum fun L q => (q : ℚ) * F (linOr hF.2 hys (o _ hys) L) := by
  rw [← canonicalOrientation_sum_eq hF hsec o K hyK hys F, hC, C.orientedSum_eq_sum_ite, ← Finsupp.sum_finsetSum_index (fun g => zero_mul (F g)) fun g a b => add_mul a b (F g)]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [Finsupp.sum_single_index (zero_mul _)]
  · rw [Finsupp.sum_zero_index]

include K hyK hC in
/-- **Every oriented sheet through `y` is tangent to an oriented branch.** -/
theorem OrientedTameStructure.exists_branch_of_sheet {i : C.ι} (hy : A.X.PObj.levelVal 1 x ∈ C.M i) : ∃ L ∈ (linearization f Λ x).support, linOr hF.2 hys (o _ hys) L = (C.orient i).tangent (A.X.PObj.levelVal 1 x) := by
  classical
  by_contra hc
  push Not at hc
  have h1 := OrientedTameStructure.sum_sheets_eq hF hsec o K hyK hys C hC fun g => if g = (C.orient i).tangent (A.X.PObj.levelVal 1 x) then 1 else 0
  have h2 : ((linearization f Λ x).sum fun L q => (q : ℚ) * if linOr hF.2 hys (o _ hys) L = (C.orient i).tangent (A.X.PObj.levelVal 1 x) then (1 : ℚ) else 0) = 0 :=
    Finset.sum_eq_zero fun L hL => (congrArg (fun t : ℚ => (((linearization f Λ x) L : ℚ≥0) : ℚ) * t) (if_neg (hc L hL))).trans (mul_zero _)
  refine (Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩).ne' (h1.trans h2)
  · have := (C.σ_pos j).le
    split_ifs <;> simp [this]
  · rw [if_pos hy, if_pos rfl, mul_one]
    exact C.σ_pos i

end Interior

section Boundary

variable {m : ℕ} {Θ : A.Obj → ℚ} {x₁ : A.Obj} (C : A.X.OrientedTameStructure (m + 1) Θ x₁) (hC : canonicalOrientation Λ hF.2 hsec o (A.X.PObj.levelVal 1 x) = C.toOriented.orientedSum (A.X.PObj.levelVal 1 x))
  (hcod : ∀ L ∈ (linearization f Λ x).support, A.X.PObj.HasReducedCodim (A.X.PObj.levelVal 1 x) 1 (linOr hF.2 hys (o _ hys) L))

include K hyK hC hcod in
/-- If all branches at `y` have reduced codimension one, then `y` lies in the boundary of each sheet through `y`. -/
theorem OrientedTameStructure.mem_boundarySheet_iff {i : C.ι} : A.X.PObj.levelVal 1 x ∈ C.boundarySheet i ↔ A.X.PObj.levelVal 1 x ∈ C.M i := by
  refine ⟨fun h => C.boundarySheet_subset i h, fun h => ?_⟩
  obtain ⟨L, hL, h1⟩ := OrientedTameStructure.exists_branch_of_sheet hF hsec o K hyK hys C hC h
  exact ((C.orient i).hasReducedCodim_iff_mem_boundaryStratum h).1 (h1 ▸ hcod L hL)

open Classical in
include K hyK hC hcod in
/-- **The oriented tangent spaces of the boundary sheets through `y`, with their weights, are the oriented boundaries of the kernels of the branches with theirs.** -/
theorem OrientedTameStructure.sum_boundarySheets_eq (F : A.X.PObj.OrTangent → ℚ) :
    (∑ i, if A.X.PObj.levelVal 1 x ∈ C.boundarySheet i then C.σ i * F ((C.boundaryOrient i).tangent (A.X.PObj.levelVal 1 x)) else 0) = (linearization f Λ x).sum fun L q => (q : ℚ) * F (A.X.PObj.boundaryOp (linOr hF.2 hys (o _ hys) L)) := by
  rw [← OrientedTameStructure.sum_sheets_eq hF hsec o K hyK hys C hC fun g => F (A.X.PObj.boundaryOp g)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : A.X.PObj.levelVal 1 x ∈ C.boundarySheet i
  · rw [if_pos h, if_pos (C.boundarySheet_subset i h), C.boundaryOrient_tangent i h]
  · rw [if_neg h, if_neg fun h1 => h ((OrientedTameStructure.mem_boundarySheet_iff hF hsec o K hyK hys C hC hcod).2 h1)]

include K hyK hC in
/-- **Every oriented boundary sheet through `y` is tangent to the oriented boundary of a branch.** -/
theorem OrientedTameStructure.exists_branch_of_boundarySheet {i : C.ι} (hy : A.X.PObj.levelVal 1 x ∈ C.boundarySheet i) : ∃ L ∈ (linearization f Λ x).support, linOr hF.2 hys (o _ hys) L = (C.orient i).tangent (A.X.PObj.levelVal 1 x) ∧
    A.X.PObj.boundaryOp (linOr hF.2 hys (o _ hys) L) = (C.boundaryOrient i).tangent (A.X.PObj.levelVal 1 x) := by
  obtain ⟨L, hL, h1⟩ := OrientedTameStructure.exists_branch_of_sheet hF hsec o K hyK hys C hC (C.boundarySheet_subset i hy)
  exact ⟨L, hL, h1, by rw [h1, C.boundaryOrient_tangent i hy]⟩

end Boundary

end Sheets

end SBLocalization

end Polyfold

/-! ## 2. The solutions of a consistent perturbation -/

namespace SFT

open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15
open StrongPolyfoldBundle SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {a : BClass H}

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ) {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} (hft : R.S.A.B.IsScFredholmSectionTame R.F) {hsec : R.S.A.B.HasScPlusSectionsThrough}
  {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy} {V : Set R.S.A.Obj} (hV : V ⊆ classPart R 𝒰 a) {x : R.S.A.X.PObj.Level 1} (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet)

include h hft hV in
/-- At a point `y` of `U(x₁)` which lies in the solution set over `V`, the branching structure describes the canonical orientation, and there are branches in general position. -/
theorem branch_data {k : ℕ} {x₁ : R.S.A.Obj} {C : R.S.A.X.OrientedTameStructure k (V.indicator (modelTheta R Λ)) x₁} (hC : C.Represents (extT V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o))) {i : C.ι} (hy : R.S.A.X.PObj.levelVal 1 x ∈ C.M i) :
    canonicalOrientation (pullΛ R Λ) hF.2 hsec o (R.S.A.X.PObj.levelVal 1 x) = C.toOriented.orientedSum (R.S.A.X.PObj.levelVal 1 x) ∧ Nonempty (KernelBranching R.S.A R.F (pullΛ R Λ) (R.S.A.X.PObj.levelVal 1 x)) ∧ IsReducedOntoAtPt R.F (pullΛ R Λ) x := by
  have hyU := C.subset_U i hy
  have hyS : R.S.A.X.PObj.levelVal 1 x ∈ V ∩ EpGroupoid.supp (modelTheta R Λ) := by
    rw [← supp_indicator]
    exact (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure hyU).2 ⟨i, hy⟩
  have h0 : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by
    have h1 : (0 : ℚ) < modelTheta R Λ (R.S.A.X.PObj.levelVal 1 x) := hyS.2
    exact_mod_cast h1
  refine ⟨?_, h.nonempty_kernelBranching hF hft (hV hyS.1) h0, ?_⟩
  · rw [← hC _ hyU ((C.isSmoothSubmanifold i).subset_smoothSet hy), extT, indicator_of_mem hyS]
  · obtain ⟨h1, h2⟩ := h.generalPos_classPart (hV hyS.1) h0
    rwa [show R.S.A.X.PObj.levelMk 1 (R.S.A.X.PObj.levelVal 1 x) h1 = x from R.S.A.X.PObj.levelVal_injective 1 (R.S.A.X.PObj.levelVal_levelMk 1 _ h1)] at h2

/-- The space of `(ker L, o_L)` in general position. -/
theorem linOr_carrier_of_isReducedOnto {y₀ : R.S.A.Obj} (K : KernelBranching R.S.A R.F (pullΛ R Λ) y₀) (hyK : R.S.A.X.PObj.levelVal 1 x ∈ K.U) (hgp : IsReducedOntoAtPt R.F (pullΛ R Λ) x) (hsec : R.S.A.B.HasScPlusSectionsThrough) (o' : Orx R.F hF.2 _ hys)
    {L : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization R.F (pullΛ R Λ) x).support) : (linOr hF.2 hys o' L).carrier = kerCarrier L ∧ (R.S.A.X.PObj.HasReducedCodim (R.S.A.X.PObj.levelVal 1 x) 1 (linOr hF.2 hys o' L) ↔ R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = 1) := by
  obtain ⟨p, S, hS, hr⟩ := exists_reads_of_mem_support hF hsec K hyK hys hL
  obtain ⟨c⟩ := R.S.A.X.PObj.nonempty_presentedChart (R.S.A.X.PObj.levelVal 1 x)
  have h1 := hgp L hL
  exact ⟨linOr_carrier hF.2 hys o' hS hr fun w => let ⟨b, hb⟩ := h1 c.φ c.isChart c.mem_source c.n c.W c.T c.hT w; ⟨b.1, hb⟩, hasReducedCodim_linOr_iff (isTame_rep R) hF.2 hys o' hS hr h1 1⟩

section Interior

variable {k : ℕ} {x₁ : R.S.A.Obj} (C : R.S.A.X.OrientedTameStructure k (V.indicator (modelTheta R Λ)) x₁) (hC : C.Represents (extT V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o)))

include h hft hV hC in
/-- **The sheets of the solution set of dimension `k ≥ 0`**: at every point `y` of a sheet `(Mᵢ, oᵢ)` there is a branch `L` with `T_y(Mᵢ, oᵢ) = (ker L, o_L)`. -/
theorem exists_branch_sheet {i : C.ι} (hy : R.S.A.X.PObj.levelVal 1 x ∈ C.M i) :
    ∃ L ∈ (linearization R.F (pullΛ R Λ) x).support, linOr hF.2 hys (o _ hys) L = (C.orient i).tangent (R.S.A.X.PObj.levelVal 1 x) ∧ R.S.A.X.PObj.submanifoldTangent (C.M i) (R.S.A.X.PObj.levelVal 1 x) = Subtype.val '' (LinearMap.ker L : Set (R.S.A.X.PObj.tangentFiber x)) := by
  obtain ⟨h1, ⟨K⟩, h3⟩ := h.branch_data (hF := hF) hft hV hC hy
  obtain ⟨L, hL, h4⟩ := OrientedTameStructure.exists_branch_of_sheet hF hsec o K K.mem_U hys C h1 hy
  exact ⟨L, hL, h4, (congrArg (fun g => g.carrier) h4).symm.trans (linOr_carrier_of_isReducedOnto (hF := hF) hys K K.mem_U h3 hsec _ hL).1⟩

open Classical in
include h hft hV hC in
/-- **The weights**: for every oriented space `g` the sum of the `σᵢ` over the sheets through `y` with `T_y(Mᵢ, oᵢ) = g` is the sum of the weights of the branches `L` with `(ker L, o_L) = g`. -/
theorem sum_sheet_weights {j : C.ι} (hy : R.S.A.X.PObj.levelVal 1 x ∈ C.M j) (g : R.S.A.X.PObj.OrTangent) :
    (∑ i, if R.S.A.X.PObj.levelVal 1 x ∈ C.M i ∧ (C.orient i).tangent (R.S.A.X.PObj.levelVal 1 x) = g then (C.σ i : ℝ) else 0) = (linearization R.F (pullΛ R Λ) x).sum fun L q => if linOr hF.2 hys (o _ hys) L = g then (q : ℝ) else 0 := by
  obtain ⟨h1, ⟨K⟩, -⟩ := h.branch_data (hF := hF) hft hV hC hy
  have h2 := congrArg (fun q : ℚ => (q : ℝ)) (OrientedTameStructure.sum_sheets_eq hF hsec o K K.mem_U hys C h1 fun g' => if g' = g then 1 else 0)
  simp only [Finsupp.sum, mul_ite, mul_one, mul_zero, ← ite_and, Rat.cast_sum] at h2 ⊢
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h2.trans (Finset.sum_congr rfl fun L _ => ?_)) <;> split_ifs <;> simp

end Interior

section Boundary

variable {m : ℕ} {x₁ : R.S.A.Obj} (C : R.S.A.X.OrientedTameStructure (m + 1) (V.indicator (modelTheta R Λ)) x₁) (hC : C.Represents (extT V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o)))

include h hft hV hC in
/-- **The boundary sheets of the solution set, of dimension `m ≥ 0`**: at every point `y` of a boundary sheet `∂₁Mᵢ` there is a branch `L` such that `T_y(∂₁Mᵢ)`, with the boundary orientation of Definition 9.3.8, is the oriented boundary of `(ker L, o_L)`. In particular `T_y(∂₁Mᵢ) = ker L ∩ T^R_yX`. -/
theorem exists_branch_boundarySheet {i : C.ι} (hy : R.S.A.X.PObj.levelVal 1 x ∈ C.boundarySheet i) :
    ∃ L ∈ (linearization R.F (pullΛ R Λ) x).support, linOr hF.2 hys (o _ hys) L = (C.orient i).tangent (R.S.A.X.PObj.levelVal 1 x) ∧ R.S.A.X.PObj.boundaryOp (linOr hF.2 hys (o _ hys) L) = (C.boundaryOrient i).tangent (R.S.A.X.PObj.levelVal 1 x) ∧
      R.S.A.X.PObj.submanifoldTangent (C.boundarySheet i) (R.S.A.X.PObj.levelVal 1 x) = Subtype.val '' ((LinearMap.ker L ⊓ R.S.A.X.PObj.redFiber x : Submodule ℝ (R.S.A.X.PObj.tangentFiber x)) : Set (R.S.A.X.PObj.tangentFiber x)) := by
  obtain ⟨h1, ⟨K⟩, h3⟩ := h.branch_data (hF := hF) hft hV hC (C.boundarySheet_subset i hy)
  obtain ⟨L, hL, h4, h5⟩ := OrientedTameStructure.exists_branch_of_boundarySheet hF hsec o K K.mem_U hys C h1 hy
  refine ⟨L, hL, h4, h5, (congrArg (fun g => g.carrier) h5).symm.trans ?_⟩
  refine Eq.trans ?_ ((congrArg R.S.A.X.PObj.boundaryCarrier (linOr_carrier_of_isReducedOnto (hF := hF) hys K K.mem_U h3 hsec (o _ hys) hL).1).trans (boundaryCarrier_kerCarrier L))
  exact boundaryOp_carrier _

open Classical in
include h hft hV hC in
/-- **The weights at the boundary**: at a point `y` of a boundary sheet, for every oriented space `g`, the sum of the `σᵢ` over the boundary sheets through `y` with the oriented tangent space `g` is the sum of the weights of the branches `L` for which the oriented boundary of `(ker L, o_L)` is `g`. -/
theorem sum_boundarySheet_weights {j : C.ι} (hy : R.S.A.X.PObj.levelVal 1 x ∈ C.boundarySheet j) (g : R.S.A.X.PObj.OrTangent) :
    (∑ i, if R.S.A.X.PObj.levelVal 1 x ∈ C.boundarySheet i ∧ (C.boundaryOrient i).tangent (R.S.A.X.PObj.levelVal 1 x) = g then (C.σ i : ℝ) else 0) = (linearization R.F (pullΛ R Λ) x).sum fun L q => if R.S.A.X.PObj.boundaryOp (linOr hF.2 hys (o _ hys) L) = g then (q : ℝ) else 0 := by
  obtain ⟨h1, ⟨K⟩, h3⟩ := h.branch_data (hF := hF) hft hV hC (C.boundarySheet_subset j hy)
  have hd : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = 1 := EP.IsTransversal.degIndex_eq_one R.S.A.baseEP (isTransversal h (hF := hF) (hft := hft) (hsec := hsec) (o := o) hV) hC hy
  have h2 := congrArg (fun q : ℚ => (q : ℝ)) (OrientedTameStructure.sum_boundarySheets_eq hF hsec o K K.mem_U hys C h1 (fun L hL => (linOr_carrier_of_isReducedOnto (hF := hF) hys K K.mem_U h3 hsec _ hL).2.2 hd) fun g' => if g' = g then 1 else 0)
  simp only [Finsupp.sum, mul_ite, mul_one, mul_zero, ← ite_and, Rat.cast_sum] at h2 ⊢
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h2.trans (Finset.sum_congr rfl fun L _ => ?_)) <;> split_ifs <;> simp

end Boundary

end ConsistentPerturbation

end SFT
