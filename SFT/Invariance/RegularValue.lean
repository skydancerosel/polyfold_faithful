import SFT.Invariance.MarkedRegular
import SFT.Invariance.MarkedConstant
import SFT.Invariance.SheetRegular
import SFT.Invariance.SheetOperator
import SFT.Lift.SignedBoundary

/-!
# Regular values of the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15.

Let `Λ` be a perturbation for the buildings with a marked sphere (`MarkedPerturbation`). The value of the marked sphere is a smooth map from the solution space to `Q`. The solutions with `ind D = 2 n` form a space of dimension `2 n - 1 = dim Q`, and those with `ind D = 2 n + 1` form a space of dimension `dim Q + 1`, whose boundary has the dimension of `Q`.

* `ValueInjOn R S`: the derivative of the value of the marked sphere is injective on the set `S` of tangent vectors;
* **`IsRegularValue`**: the derivative of the value is injective, hence an isomorphism onto `T_{q₀}Q`, on the kernel of every operator of the linearization at the rigid blocks over `q₀`, and on the tangent spaces `T^R_x ∩ ker L` of the boundary at the boundary points over `q₀`;
* `MarkedPerturbation.valueInjOn_of_injOn`, `MarkedPerturbation.injOn_of_valueInjOn`: the condition in a chart of `Q`;
* **`IsRegularValue.isGenericValue`**: the rigid blocks over a regular value are isolated;
* `MarkedPerturbation.exists_null_of_regular`, **`MarkedPerturbation.dense_regular`**: the values which are not regular form a null set, and the regular values are dense.

That the rigid blocks over `q₀` are isolated is weaker, and it is not enough for signs: for the fold `x ↦ x²` the point `0` over the value `0` is isolated, but over the values near `0` the points with their signs have the sum `0`, so no sign `±1` at the point `0` is compatible with them. So the condition for the theorem on the invariance is `IsRegularValue`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation Polyfold.MPolyfold

noncomputable section

namespace SFT

open Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. The condition -/

section Def

variable (R : CRRep δ)

/-- **The derivative of `Φ(value of the marked sphere)`** on the tangent vectors of the objects, for a smooth map `Φ : Q → V`. -/
def dMark {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Φ : Q → V} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ) : R.S.A.X.PObj.TangentSpace → V :=
  imageVec Homeomorph.ulift.{1} (isScSmoothMap_markVal (R := R) hΦ)

/-- **The derivative of the value of the marked sphere is injective on `S`**: two vectors of `S` with the same derivative of `φ(value)` for all smooth functions `φ : Q → ℝ` are equal. -/
def ValueInjOn (S : Set R.S.A.X.PObj.TangentSpace) : Prop :=
  ∀ α ∈ S, ∀ β ∈ S, (∀ (φ : Q → ℝ) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ), dMark R hφ α = dMark R hφ β) → α = β

/-- **A regular value `q₀` of the marked sphere.** At an object over a rigid block over `q₀` the derivative of the value is injective on the kernel of every operator of the linearization `T(∂̄_J̃, Λ)`. At an object over a boundary point of the solution space of dimension `dim Q + 1` over `q₀` it is injective on the part of the kernel in the reduced tangent space, the tangent space of the boundary. -/
structure IsRegularValue (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (q₀ : Q) : Prop where
  rigid : ∀ β : Building H 3 (δ.δ 0).δ, IsRigidBlock R 𝒰 Λ q₀ β → ∃ x : R.S.A.X.PObj.Level 1, R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ β ∧ ∀ L ∈ branchOps R Λ x, ValueInjOn R (kerCarrier L)
  face : ∀ β : Building H 3 (δ.δ 0).δ, IsBlockFace R 𝒰 Λ q₀ β → ∃ x : R.S.A.X.PObj.Level 1, R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ β ∧ ∀ L ∈ branchOps R Λ x, ValueInjOn R (R.S.A.X.PObj.boundaryCarrier (kerCarrier L))

end Def

/-! ## 2. On a sheet -/

variable {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0}

namespace MarkedPerturbation

variable (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

include h hR in
/-- An object of `𝒰` in the support is an object over a solution with a value of the marked sphere. -/
theorem exists_solution_value (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {z : R.S.A.Obj} (hz : R.g z ∈ 𝒰) (hpos : 0 < pullΛ R Λ (R.F z)) :
    ∃ (γ : Building H 3 (δ.δ 0).δ) (q : Q), R.g z = buildingClass δ γ ∧ IsSolutionFor 𝒰 Λ γ ∧ γ.HasMarkValue q := by
  obtain ⟨T⟩ := ChartTriv.nonempty R z
  have h1 : R.g z = buildingClass δ (T.bld z) := (buildingClass_bld T T.mem).symm
  have h2 : IsSolutionFor 𝒰 Λ (T.bld z) := ⟨h1 ▸ hz, by rw [← pullΛ_section hR hF.1.1.1 Λ h1]; exact hpos⟩
  obtain ⟨q, hq⟩ := h.exists_hasMarkValue h2
  exact ⟨_, q, h1, h2, hq⟩

include h hR in
/-- **Near a solution over `q₀` the values are near `q₀`.** -/
theorem eventually_value (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {y : R.S.A.Obj} {β : Building H 3 (δ.δ 0).δ} (hy : R.g y = buildingClass δ β) (hβ : IsSolutionFor 𝒰 Λ β) {q₀ : Q} (hq : β.HasMarkValue q₀) {p : Q → Prop} (hp : ∀ᶠ q in 𝓝 q₀, p q) :
    ∀ᶠ z in 𝓝 y, R.g z ∈ 𝒰 → 0 < pullΛ R Λ (R.F z) → ∃ q, p q ∧ ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (Φ : Q → V), (markVal R Φ z).down = Φ q := by
  have hmv : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (Φ : Q → V) {γ : Building H 3 (δ.δ 0).δ} {q : Q} {z : R.S.A.Obj}, R.g z = buildingClass δ γ → IsSolutionFor 𝒰 Λ γ → γ.HasMarkValue q → (markVal R Φ z).down = Φ q := fun Φ γ q z h1 h2 h3 => by
    change markMeanC Φ (R.g z) = _
    rw [h1, markMeanC_buildingClass]
    exact h3.markMean_eq (h.isMarked h2).marks Φ
  obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1 hp
  obtain ⟨χ, hχ0, -, hχ1, hχ⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed 𝓘(ℝ, E) (n := (⊤ : ℕ∞)) hOo.isClosed_compl (isClosed_singleton (x := q₀)) (disjoint_singleton_right.2 fun h1 => h1 hqO)
  have h1 : (markVal R χ y).down = 1 := (hmv χ hy hβ hq).trans ((hχ q₀).1 rfl)
  have h2 : Continuous fun z => (markVal R χ z).down := continuous_uliftDown.comp (continuousOn_univ.1 ((isScSmoothMap_markVal (R := R) hχ0).continuousOn.mono (subset_univ _)))
  filter_upwards [h2.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < (markVal R χ y).down from h1 ▸ one_pos))] with z hz h3 h4
  obtain ⟨γ, q, h5, h6, h7⟩ := h.exists_solution_value hR hF h3 h4
  refine ⟨q, hO q ?_, fun Φ => hmv Φ h5 h6 h7⟩
  by_contra h8
  rw [hmv χ h5 h6 h7, (hχ1 q).1 h8] at hz
  exact lt_irrefl _ hz

include h hn hR in
/-- A local branching structure over `𝒰` at a solution, with sheets of the dimension `ind D - 1`. -/
theorem exists_sheets {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {k : ℕ} (hi : HasInd R α (k + 1)) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) :
    ∃ K : KernelBranching R.S.A R.F (pullΛ R Λ) x, K.U ⊆ R.over 𝒰 ∧ ∀ a, K.dim a = k := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  have hxU : R.g x ∈ 𝒰 := hx ▸ hα.1
  have hpos : 0 < pullΛ R Λ (R.F x) := by rw [pullΛ_section hR hF.1.1.1 Λ hx]; exact hα.2
  have hidx := h.isIndexAt_of_hasInd hR hF hα hi hx
  rw [add_sub_cancel_right] at hidx
  exact exists_kernelBranching_over hF hft (hasScPlusSectionsThrough_rep R) (R.isOpen_over h.isOpen) hxU ((scPlusGermClass R.S.A).hasRepNear (h.multi.2 _ hxU)) hpos (h.generalPos x hxU hpos) hidx

theorem pos_of_mem_sheet {x y : R.S.A.Obj} (K : KernelBranching R.S.A R.F (pullΛ R Λ) x) {a : K.ι} (hy : y ∈ K.M a) : 0 < pullΛ R Λ (R.F y) := by
  have h1 : (0 : ℚ) < (pullΛ R Λ (R.F y) : ℚ) := (LocalBranchingStructure.mem_supp_iff K.toLocalBranchingStructure (K.subset_U a hy)).2 ⟨a, hy⟩
  exact_mod_cast h1

section Sheet

variable {x₀ : R.S.A.Obj} (K : KernelBranching R.S.A R.F (pullΛ R Λ) x₀) (hKU : K.U ⊆ R.over 𝒰) {a : K.ι} {y : R.S.A.Obj} (hya : y ∈ K.M a) {β : Building H 3 (δ.δ 0).δ} (hy : R.g y = buildingClass δ β) (hβ : IsSolutionFor 𝒰 Λ β) {q₀ : Q} (hq : β.HasMarkValue q₀)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']

include h hR hKU hya hy hβ hq in
/-- **The chain rule for the value of the marked sphere on a sheet**: if `Ψ = g ∘ Φ` near `q₀`, then `d(Ψ(value)) = Dg ∘ d(Φ(value))` on the tangent space of the sheet. -/
theorem dMark_eq_of_eventually_comp (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {Φ : Q → V} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ) {Ψ : Q → V'} (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V') ∞ Ψ) {g : V → V'} {g' : V →L[ℝ] V'} (hg : HasFDerivAt g g' (Φ q₀))
    (hgq : ∀ᶠ q in 𝓝 q₀, Ψ q = g (Φ q)) {α : R.S.A.X.PObj.TangentSpace} (hα : α ∈ R.S.A.X.PObj.submanifoldTangent (K.M a) y) : dMark R hΨ α = g' (dMark R hΦ α) := by
  let _ := R.S.A.X.PObj.paracompactSpace_subtype (K.M a)
  have hd := K.isSubmanifoldOfDim a
  have h1 := h.eventually_value hR hF hy hβ hq hgq
  have h2 : (markVal R Φ y).down = Φ q₀ := by
    change markMeanC Φ (R.g y) = _
    rw [hy, markMeanC_buildingClass]
    exact hq.markMean_eq (h.isMarked hβ).marks Φ
  refine imageVec_eq_of_eventually_comp (isScSmoothMap_markVal (R := R) hΦ) (hd.hasCornerStructureOfDim_of_hasTameInducedStructure (K.hasTameInducedStructure a)) hd (isScSmoothMap_markVal (R := R) hΨ) hya (h2.symm ▸ hg) ?_ hα
  filter_upwards [h1] with z hz hza
  obtain ⟨q, h3, h4⟩ := hz (hKU (K.subset_U a hza)) (pos_of_mem_sheet K hza)
  rw [h4, h4, h3]

include h hR hKU hya hy hβ hq in
/-- From a map `Φ` to the condition `ValueInjOn`. -/
theorem valueInjOn_of_injOn (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {Φ : Q → V} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ) {S : Set R.S.A.X.PObj.TangentSpace} (hS : S ⊆ R.S.A.X.PObj.submanifoldTangent (K.M a) y) (hi : InjOn (dMark R hΦ) S) : ValueInjOn R S := by
  intro α hα β' hβ' hall
  refine hi hα hβ' ?_
  by_contra hne
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
  have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun q => ℓ (Φ q) := ℓ.contDiff.contMDiff.comp hΦ
  have h2 := hall _ h1
  rw [h.dMark_eq_of_eventually_comp hR K hKU hya hy hβ hq hF hΦ h1 ℓ.hasFDerivAt (Eventually.of_forall fun _ => rfl) (hS hα), h.dMark_eq_of_eventually_comp hR K hKU hya hy hβ hq hF hΦ h1 ℓ.hasFDerivAt (Eventually.of_forall fun _ => rfl) (hS hβ')] at h2
  exact hℓ h2

include h hR hKU hya hy hβ hq in
/-- **From `ValueInjOn` to a map `Φ` which is the chart near `q₀`.** -/
theorem injOn_of_valueInjOn (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) {q₁ : Q} (hq₁ : q₀ ∈ (chartAt E q₁).source) (hΦq : ∀ᶠ q in 𝓝 q₀, Φ q = extChartAt 𝓘(ℝ, E) q₁ q)
    {S : Set R.S.A.X.PObj.TangentSpace} (hS : S ⊆ R.S.A.X.PObj.submanifoldTangent (K.M a) y) (hi : ValueInjOn R S) : InjOn (dMark R hΦ) S := by
  intro α hα β' hβ' heq
  refine hi α hα β' hβ' fun φ hφ => ?_
  have hsrc : q₀ ∈ (extChartAt 𝓘(ℝ, E) q₁).source := by rwa [extChartAt_source]
  have h1 : ContDiffAt ℝ ∞ (φ ∘ (extChartAt 𝓘(ℝ, E) q₁).symm) (Φ q₀) := by
    rw [hΦq.self_of_nhds]
    have h2 := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) q₁).contMDiffAt (extChartAt_target_mem_nhds' (I := 𝓘(ℝ, E)) ((extChartAt 𝓘(ℝ, E) q₁).map_source hsrc))
    exact (hφ.contMDiffAt.comp _ h2).contDiffAt
  have h2 := (h1.differentiableAt (by simp)).hasFDerivAt
  have h3 : ∀ᶠ q in 𝓝 q₀, φ q = (φ ∘ (extChartAt 𝓘(ℝ, E) q₁).symm) (Φ q) := by
    filter_upwards [hΦq, extChartAt_source_mem_nhds' (I := 𝓘(ℝ, E)) hsrc] with q h4 h5
    rw [h4, comp_apply, (extChartAt 𝓘(ℝ, E) q₁).left_inv h5]
  rw [h.dMark_eq_of_eventually_comp hR K hKU hya hy hβ hq hF hΦ hφ h2 h3 (hS hα), h.dMark_eq_of_eventually_comp hR K hKU hya hy hβ hq hF hΦ hφ h2 h3 (hS hβ'), heq]

end Sheet

/-! ## 3. Regular values are generic -/

include h hn hR in
/-- **The rigid blocks over a regular value are isolated.** -/
theorem _root_.SFT.IsRegularValue.isGenericValue {q₀ : Q} (hq₀ : IsRegularValue R 𝒰 Λ q₀) : IsGenericValue R 𝒰 Λ q₀ := by
  intro β hβ
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  obtain ⟨x, hx, hreg⟩ := hq₀.rigid β hβ
  set y := R.S.A.X.PObj.levelVal 1 x with hydef
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (2 * n : ℤ) = k + 1 := ⟨2 * n - 1, by omega⟩
  obtain ⟨K, hKU, hKd⟩ := h.exists_sheets hn hR hβ.1 (hk ▸ hβ.2.1) hx
  have hys := h.mem_smoothSet hR hF hβ.1 hx
  obtain ⟨Φ, hΦ, hΦq⟩ := exists_contMDiff_eq_extChartAt (E := E) q₀
  have hiso : ∀ a, ∀ᶠ z in 𝓝 y, z ∈ K.M a → markVal R Φ z = markVal R Φ y → z = y := fun a => by
    let _ := R.S.A.X.PObj.paracompactSpace_subtype (K.M a)
    have hd := K.isSubmanifoldOfDim a
    obtain ⟨L, hL, hLt⟩ := exists_mem_support_of_sheet hF K hys (K.mem_M a)
    refine eventually_eq_of_injOn (isScSmoothMap_markVal (R := R) hΦ) (hd.hasCornerStructureOfDim_of_hasTameInducedStructure (K.hasTameInducedStructure a)) hd (K.mem_M a) ?_
    exact h.injOn_of_valueInjOn hR K hKU (K.mem_M a) hx hβ.1 hβ.2.2 hF hΦ (mem_chart_source E q₀) hΦq Subset.rfl (hLt ▸ hreg L hL)
  obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 ((eventually_all.2 hiso).and (K.isOpen_U.mem_nhds K.mem_U))
  refine Filter.mem_of_superset ((isOpen_image_g R hWo).mem_nhds ⟨y, hyW, hx⟩) ?_
  rintro _ ⟨z, hz, rfl⟩ γ hγ hr
  obtain ⟨h5, h6⟩ := hW z hz
  obtain ⟨a, ha⟩ : ∃ a, z ∈ K.M a := by
    refine (LocalBranchingStructure.mem_supp_iff K.toLocalBranchingStructure h6).1 (?_ : (0 : ℚ) < (pullΛ R Λ (R.F z) : ℚ))
    rw [pullΛ_section hR hF.1.1.1 Λ hγ.symm]
    exact_mod_cast hr.1.2
  have hv : ∀ {γ : Building H 3 (δ.δ 0).δ} {z : R.S.A.Obj}, IsRigidBlock R 𝒰 Λ q₀ γ → R.g z = buildingClass δ γ → markVal R Φ z = ULift.up (Φ q₀) := fun hr hz => h.markVal_eq hr.1 hr.2.2 Φ hz
  have h7 := h5 a ha ((hv hr hγ.symm).trans (hv hβ hx).symm)
  rw [hγ, h7, ← hx]

/-! ## 4. The values which are not regular form a null set -/

include h hn hR in
/-- **Regular values near a solution.** -/
theorem exists_null_regular_near [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) :
    ∃ O ∈ @nhds (BldSpace δ) _ (buildingClass δ α), ∃ Z : Set E, μ Z = 0 ∧ ∀ γ : Building H 3 (δ.δ 0).δ, buildingClass δ γ ∈ O → ∀ q : Q, Φ q ∉ Z →
      (IsRigidBlock R 𝒰 Λ q γ → ∃ x : R.S.A.X.PObj.Level 1, R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ γ ∧ ∀ L ∈ branchOps R Λ x, ValueInjOn R (kerCarrier L)) ∧
      (IsBlockFace R 𝒰 Λ q γ → ∃ x : R.S.A.X.PObj.Level 1, R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ γ ∧ ∀ L ∈ branchOps R Λ x, ValueInjOn R (R.S.A.X.PObj.boundaryCarrier (kerCarrier L))) := by
  classical
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  obtain ⟨i, hi, -⟩ := h.existsUnique_ind hR hF hα
  have hV₁ := h.eventually_hasInd hR hF hft hα hi
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  have hdim : finrank ℝ E = 2 * n - 1 := H.dim
  -- the objects near `x`
  have hobj : ∀ (K : KernelBranching R.S.A R.F (pullΛ R Λ) x) (O : K.ι → Set R.S.A.Obj), (∀ a, IsOpen (O a)) → (∀ a, x ∈ O a) → R.g '' (K.U ∩ ⋂ a, O a) ∈ @nhds (BldSpace δ) _ (buildingClass δ α) := fun K O hO hxO =>
    (isOpen_image_g R (K.isOpen_U.inter (isOpen_iInter_of_finite hO))).mem_nhds ⟨x, ⟨K.mem_U, mem_iInter.2 hxO⟩, hx⟩
  have hlev : ∀ {γ : Building H 3 (δ.δ 0).δ} {y : R.S.A.Obj}, IsSolutionFor 𝒰 Λ γ → R.g y = buildingClass δ γ → ∃ z : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 z = y ∧ y ∈ R.S.A.X.PObj.smoothSet ∧ IsInGeneralPositionAt R.F (pullΛ R Λ) y := fun {γ y} hγ hy => by
    have hgp := h.generalPos y (hy ▸ hγ.1) (by rw [pullΛ_section hR hF.1.1.1 Λ hy]; exact hγ.2)
    exact ⟨R.S.A.X.PObj.levelMk 1 y hgp.1, R.S.A.X.PObj.levelVal_levelMk 1 y hgp.1, h.mem_smoothSet hR hF hγ hy, hgp⟩
  have hval : ∀ {γ : Building H 3 (δ.δ 0).δ} {y : R.S.A.Obj} {q : Q}, IsSolutionFor 𝒰 Λ γ → γ.HasMarkValue q → R.g y = buildingClass δ γ → (markVal R Φ y).down = Φ q := fun hγ hq hy => congrArg ULift.down (h.markVal_eq hγ hq Φ hy)
  by_cases h1 : i = 2 * n
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, i = k + 1 := ⟨2 * n - 1, by omega⟩
    obtain ⟨K, hKU, hKd⟩ := h.exists_sheets hn hR hα (hk ▸ hi) hx
    have key : ∀ a : K.ι, ∃ O : Set R.S.A.Obj, IsOpen O ∧ x ∈ O ∧ ∃ Z : Set E, μ Z = 0 ∧ ∀ y ∈ K.M a, y ∈ O → (markVal R Φ y).down ∉ Z → InjOn (dMark R hΦ) (R.S.A.X.PObj.submanifoldTangent (K.M a) y) := fun a => by
      let _ := R.S.A.X.PObj.paracompactSpace_subtype (K.M a)
      have hd : R.S.A.X.PObj.IsSubmanifoldOfDim (K.M a) k := hKd a ▸ K.isSubmanifoldOfDim a
      obtain ⟨O, h2, h3, Z, h4, h5⟩ := exists_null_injOn (isScSmoothMap_markVal (R := R) hΦ) μ (hd.hasCornerStructureOfDim_of_hasTameInducedStructure (K.hasTameInducedStructure a)) hd (by omega) (K.mem_M a)
      exact ⟨O, h2, h3, Z, h4, fun y h6 h7 h8 => (h5 y h6 h7 h8).2⟩
    choose O hO hxO Z hZ0 hZ using key
    refine ⟨_, inter_mem hV₁ (hobj K O hO hxO), ⋃ a, Z a, measure_iUnion_null hZ0, ?_⟩
    rintro γ ⟨h2, y, ⟨hyU, hyO⟩, hy⟩ q hqZ
    refine ⟨fun hr => ?_, fun hf => ?_⟩
    · obtain ⟨z, rfl, hys, -⟩ := hlev hr.1 hy
      refine ⟨z, hy, fun L hL => ?_⟩
      obtain ⟨a, ha, hLt⟩ := exists_sheet_of_mem_support hF K hyU hys hL
      refine h.valueInjOn_of_injOn hR K hKU ha hy hr.1 hr.2.2 hF hΦ hLt.superset (hLt ▸ hZ a _ ha (mem_iInter.1 hyO a) ?_)
      rw [hval hr.1 hr.2.2 hy]
      exact fun h3 => hqZ (mem_iUnion.2 ⟨a, h3⟩)
    · have := (h.existsUnique_ind hR hF hf.1).unique (h2 γ rfl hf.1) hf.2.1
      omega
  by_cases h1' : i = 2 * n + 1
  · obtain ⟨m, hk⟩ : ∃ m : ℕ, i = ((m + 1 : ℕ) : ℤ) + 1 := ⟨2 * n - 1, by omega⟩
    obtain ⟨K, hKU, hKd⟩ := h.exists_sheets hn hR hα (hk ▸ hi) hx
    have key : ∀ a : K.ι, ∃ O : Set R.S.A.Obj, IsOpen O ∧ x ∈ O ∧ ∃ Z : Set E, μ Z = 0 ∧ ∀ y ∈ R.S.A.X.PObj.boundaryStratum (K.M a), y ∈ O → (markVal R Φ y).down ∉ Z → InjOn (dMark R hΦ) (R.S.A.X.PObj.boundaryCarrier (R.S.A.X.PObj.submanifoldTangent (K.M a) y)) := fun a => by
      let _ := R.S.A.X.PObj.paracompactSpace_subtype (K.M a)
      have hd : R.S.A.X.PObj.IsSubmanifoldOfDim (K.M a) (m + 1) := hKd a ▸ K.isSubmanifoldOfDim a
      exact exists_null_injOn_boundary (isScSmoothMap_markVal (R := R) hΦ) μ (hd.hasCornerStructureOfDim_of_hasTameInducedStructure (K.hasTameInducedStructure a)) hd (K.hasTameInducedStructure a) (by omega) (K.mem_M a)
    choose O hO hxO Z hZ0 hZ using key
    refine ⟨_, inter_mem hV₁ (hobj K O hO hxO), ⋃ a, Z a, measure_iUnion_null hZ0, ?_⟩
    rintro γ ⟨h2, y, ⟨hyU, hyO⟩, hy⟩ q hqZ
    refine ⟨fun hr => ?_, fun hf => ?_⟩
    · have := (h.existsUnique_ind hR hF hr.1).unique (h2 γ rfl hr.1) hr.2.1
      omega
    · obtain ⟨z, rfl, hys, hgp⟩ := hlev hf.1 hy
      refine ⟨z, hy, fun L hL => ?_⟩
      obtain ⟨a, ha, hLt⟩ := exists_sheet_of_mem_support hF K hyU hys hL
      have hb := (mem_boundaryStratum_iff_degIndex (isTame_rep R) hF K hys hgp ha).2 ((degIndex_eq_top hy).trans hf.2.2.1)
      refine h.valueInjOn_of_injOn hR K hKU ha hy hf.1 hf.2.2.2 hF hΦ ((sep_subset _ _).trans hLt.superset) (hLt ▸ hZ a _ hb (mem_iInter.1 hyO a) ?_)
      rw [hval hf.1 hf.2.2.2 hy]
      exact fun h3 => hqZ (mem_iUnion.2 ⟨a, h3⟩)
  · refine ⟨_, hV₁, ∅, measure_empty, fun γ h2 q _ => ⟨fun hr => ?_, fun hf => ?_⟩⟩
    · exact (h1 ((h.existsUnique_ind hR hF hr.1).unique (h2 γ rfl hr.1) hr.2.1)).elim
    · exact (h1' ((h.existsUnique_ind hR hF hf.1).unique (h2 γ rfl hf.1) hf.2.1)).elim

include h hn hR in
/-- **One null set for all solutions**: if `Φ(q₀)` lies outside of it, `q₀` is a regular value and there are no solutions of low index over `q₀`. -/
theorem exists_null_of_regular [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (hc : ModuliCompact δ) (hN : H.IsNondegenerate) {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) :
    ∃ Z : Set E, μ Z = 0 ∧ ∀ q₀ : Q, Φ q₀ ∉ Z → IsRegularValue R 𝒰 Λ q₀ ∧ NoLowIndex R 𝒰 Λ q₀ := by
  classical
  obtain ⟨Z₀, hZ₀, h0⟩ := h.exists_null_of_generic hn hR μ hc hN hΦ
  let 𝒮 : Set (BldSpace δ) := {z | ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z ∧ IsSolutionFor 𝒰 Λ α}
  have key : ∀ z : 𝒮, _ := fun z => h.exists_null_regular_near hn hR μ hΦ z.2.choose_spec.2
  choose O hO Z hZ0 hZ using key
  obtain ⟨t, ht, hts, hcov⟩ := (h.isLindelof_solutions hc hN).elim_nhds_subcover (fun z => if hz : z ∈ 𝒮 then O ⟨z, hz⟩ else univ) fun z hz => by
    rw [dif_pos hz]
    have h1 := hO ⟨z, hz⟩
    rwa [hz.choose_spec.1] at h1
  refine ⟨Z₀ ∪ ⋃ z ∈ t, if hz : z ∈ 𝒮 then Z ⟨z, hz⟩ else ∅, measure_union_null hZ₀ ((measure_biUnion_null_iff ht).2 fun z hz => ?_), fun q₀ hq₀ => ?_⟩
  · rw [dif_pos (hts z hz)]; exact hZ0 _
  have main : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → ∃ z : 𝒮, buildingClass δ γ ∈ O z ∧ Φ q₀ ∉ Z z := fun γ hγ => by
    obtain ⟨z, hz, h1⟩ := mem_iUnion₂.1 (hcov ⟨γ, rfl, hγ⟩)
    rw [dif_pos (hts z hz)] at h1
    exact ⟨_, h1, fun h2 => hq₀ (Or.inr (mem_iUnion₂.2 ⟨z, hz, by rw [dif_pos (hts z hz)]; exact h2⟩))⟩
  refine ⟨⟨fun β hβ => ?_, fun β hβ => ?_⟩, (h0 q₀ fun h1 => hq₀ (Or.inl h1)).2⟩
  · obtain ⟨z, h1, h2⟩ := main β hβ.1
    exact (hZ z β h1 q₀ h2).1 hβ
  · obtain ⟨z, h1, h2⟩ := main β hβ.1
    exact (hZ z β h1 q₀ h2).2 hβ

include h hn hR in
/-- **Almost every value of the marked sphere is regular**: near each point `q₁ ∈ Q`, in the chart, the values which are not regular, or which have solutions of low index, form a null set. -/
theorem null_not_regular [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (q₁ : Q) :
    ∃ O ∈ 𝓝 q₁, μ (extChartAt 𝓘(ℝ, E) q₁ '' {q₀ ∈ O | ¬ (IsRegularValue R 𝒰 Λ q₀ ∧ NoLowIndex R 𝒰 Λ q₀)}) = 0 := by
  obtain ⟨Φ, hΦ, h1⟩ := exists_contMDiff_eq_extChartAt (E := E) q₁
  obtain ⟨Z, hZ, h2⟩ := h.exists_null_of_regular hn hR μ hc hN hΦ
  refine ⟨_, h1, measure_mono_null ?_ hZ⟩
  rintro _ ⟨q, ⟨h3, h4⟩, rfl⟩
  by_contra h5
  exact h4 (h2 q (by rw [show Φ q = _ from h3]; exact h5))

include h hn hR in
/-- **The regular values without solutions of low index are dense.** In particular they exist. -/
theorem dense_regular (hc : ModuliCompact δ) (hN : H.IsNondegenerate) : Dense {q₀ : Q | IsRegularValue R 𝒰 Λ q₀ ∧ NoLowIndex R 𝒰 Λ q₀} := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  refine dense_iff_inter_open.2 fun O hO ⟨q₁, hq₁⟩ => ?_
  obtain ⟨O', hO', h1⟩ := h.null_not_regular hn hR (Measure.addHaar : Measure E) hc hN q₁
  by_contra h2
  have h3 : extChartAt 𝓘(ℝ, E) q₁ '' (O ∩ O') ∈ 𝓝 (extChartAt 𝓘(ℝ, E) q₁ q₁) := extChartAt_image_nhds_mem_nhds_of_boundaryless (I := 𝓘(ℝ, E)) (x := q₁) (inter_mem (hO.mem_nhds hq₁) hO')
  have h5 : O ∩ O' ⊆ {q₀ ∈ O' | ¬ (IsRegularValue R 𝒰 Λ q₀ ∧ NoLowIndex R 𝒰 Λ q₀)} := fun q hq => ⟨hq.2, fun h4 => h2 ⟨q, hq.1, h4⟩⟩
  exact (Measure.measure_pos_of_mem_nhds (Measure.addHaar : Measure E) h3).ne' (measure_mono_null (image_mono h5) h1)

end MarkedPerturbation

end SFT
