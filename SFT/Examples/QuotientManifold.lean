import SFT.StableHamiltonianExamples
import Mathlib.Geometry.Manifold.Instances.Quotient

/-!
# Quotients of a vector space by a free and proper group of diffeomorphisms

Let a discrete group `Γ` act on a finite-dimensional space `E` by smooth maps, freely and properly discontinuously. The quotient `E/Γ` is a manifold: its charts are local inverses of the projection, and the transition maps are locally given by elements of `Γ`.

* `IsSmoothAction Γ E`: every element of `Γ` acts by a smooth map.
* `OrbitSpaceMfd.isManifold`: `E/Γ` is a smooth manifold; `compactSpace_quotient`: it is compact if a compact set meets every orbit.
* `lift q`: the point over `q` in the chart at `q`.
* **`formChart_descend`**: an invariant form `Θ` on `E` gives a form on `E/Γ`, whose expression in every chart is `Θ`; so it is smooth (`isSmoothForm_descend`), and `d` is computed on `E` (`dForm_descend`).
* **`endChart_descend`**: the same for invariant fields of endomorphisms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace SFT

open MulAction

/-- **A smooth action**: every element acts by a smooth map. -/
class IsSmoothAction (Γ E : Type*) [Group Γ] [NormedAddCommGroup E] [NormedSpace ℝ E] [MulAction Γ E] : Prop where
  contDiff_smul : ∀ g : Γ, ContDiff ℝ ∞ (fun x : E => g • x)

variable {Γ : Type*} [Group Γ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MulAction Γ E]
  [ProperlyDiscontinuousSMul Γ E] [ContinuousConstSMul Γ E] [IsCancelSMul Γ E]

namespace QuotientMfd

variable (Γ E) in
/-- The quotient `E/Γ`. -/
abbrev Quot : Type _ := orbitRel.Quotient Γ E

variable (Γ) in
/-- The projection. -/
def proj (x : E) : Quot Γ E := Quotient.mk _ x

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperlyDiscontinuousSMul Γ E] [ContinuousConstSMul Γ E] [IsCancelSMul Γ E] in
theorem proj_eq_iff {x y : E} : proj Γ x = proj Γ y ↔ ∃ g : Γ, g • y = x := Quotient.eq.trans orbitRel_apply

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperlyDiscontinuousSMul Γ E] [ContinuousConstSMul Γ E] [IsCancelSMul Γ E] in
theorem proj_smul (g : Γ) (x : E) : proj Γ (g • x) = proj Γ x := proj_eq_iff.2 ⟨g, rfl⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperlyDiscontinuousSMul Γ E] [ContinuousConstSMul Γ E] [IsCancelSMul Γ E] in
theorem surjective_proj : Surjective (proj Γ (E := E)) := Quotient.mk_surjective

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperlyDiscontinuousSMul Γ E] [ContinuousConstSMul Γ E] [IsCancelSMul Γ E] in
theorem continuous_proj : Continuous (proj Γ (E := E)) := continuous_quotient_mk'

/-! ## 1. The charts -/

theorem chart_symm (q : Quot Γ E) (y : E) : (chartAt E q).symm y = proj Γ y := by
  change (((isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (E := E) (G := Γ)).isCoveringMap.isLocalHomeomorph.localInverseAt _).trans (chartAt E _)).symm y = _
  simp [chartAt_self_eq, proj]

theorem proj_chart {q p : Quot Γ E} (h : p ∈ (chartAt E q).source) : proj Γ (chartAt E q p) = p := by
  rw [← chart_symm q, (chartAt E q).left_inv h]

/-- **The transition maps are locally elements of `Γ`.** -/
theorem exists_transition {q q' : Quot Γ E} {y : E} (hy : y ∈ (chartAt E q).target) (hy' : proj Γ y ∈ (chartAt E q').source) :
    ∃ g : Γ, chartAt E q' (proj Γ y) = g • y ∧ ∀ᶠ z in 𝓝 y, chartAt E q' ((chartAt E q).symm z) = g • z := by
  obtain ⟨g, hg⟩ := proj_eq_iff.1 (proj_chart hy')
  refine ⟨g, hg.symm, ?_⟩
  have h1 : g • y ∈ (chartAt E q').target := hg ▸ (chartAt E q').map_source hy'
  filter_upwards [(continuous_const_smul g).continuousAt.preimage_mem_nhds ((chartAt E q').open_target.mem_nhds h1)] with z hz
  rw [chart_symm, ← proj_smul g z, ← chart_symm q', (chartAt E q').right_inv hz]

variable [IsSmoothAction Γ E]

/-- **`E/Γ` is a smooth manifold.** -/
instance isManifold : IsManifold 𝓘(ℝ, E) ∞ (Quot Γ E) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, E) ∞ (Quot Γ E) ?_
  rintro e e' ⟨q, rfl⟩ ⟨q', rfl⟩
  intro y hy
  have h1 : y ∈ (chartAt E q).target := hy.1.1
  have h2 : proj Γ y ∈ (chartAt E q').source := by
    have := hy.1.2; rw [← chart_symm q]; exact this
  obtain ⟨g, -, hg⟩ := exists_transition h1 h2
  exact ((IsSmoothAction.contDiff_smul g).contDiffAt.congr_of_eventuallyEq hg).contDiffWithinAt

/-- **The coordinate changes of the tangent bundle** are the derivatives of the elements of `Γ`. -/
theorem exists_tangentCoordChange {q q' : Quot Γ E} {y : E} (hy : y ∈ (chartAt E q).target) (hy' : proj Γ y ∈ (chartAt E q').source) :
    ∃ g : Γ, chartAt E q' (proj Γ y) = g • y ∧ tangentCoordChange 𝓘(ℝ, E) q q' (proj Γ y) = fderiv ℝ (fun x : E => g • x) y := by
  obtain ⟨g, h1, h2⟩ := exists_transition hy hy'
  refine ⟨g, h1, ?_⟩
  have h3 : extChartAt 𝓘(ℝ, E) q (proj Γ y) = y := by
    change chartAt E q (proj Γ y) = y
    rw [← chart_symm q, (chartAt E q).right_inv hy]
  rw [tangentCoordChange_def, h3]
  change fderivWithin ℝ _ (range id) y = _
  rw [range_id, fderivWithin_univ]
  exact Filter.EventuallyEq.fderiv_eq h2

/-- The point over `q` in the chart at `q`. -/
def lift (q : Quot Γ E) : E := chartAt E q q

omit [IsSmoothAction Γ E] in
theorem proj_lift (q : Quot Γ E) : proj Γ (lift q) = q := proj_chart (mem_chart_source E q)

/-- The expression of the frames of the chart at `q`, at the point `proj y`. -/
theorem exists_frameAt {q : Quot Γ E} {y : E} (hy : y ∈ (chartAt E q).target) :
    ∃ g : Γ, lift (proj Γ y) = g • y ∧ frameAt q (proj Γ y) = fderiv ℝ (fun x : E => g • x) y :=
  exists_tangentCoordChange hy (mem_chart_source E _)

omit [IsSmoothAction Γ E] in
theorem proj_mem_source {q : Quot Γ E} {y : E} (hy : y ∈ (chartAt E q).target) : proj Γ y ∈ (chartAt E q).source := by
  rw [← chart_symm q]; exact (chartAt E q).map_target hy

/-! ## 2. Forms -/

variable (Γ) in
/-- **An invariant form**: `g^*Θ = Θ` for all `g ∈ Γ`. -/
def IsInvariantForm {k : ℕ} (Θ : E → E [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ∀ (g : Γ) (y : E), (Θ (g • y)).compContinuousLinearMap (fderiv ℝ (fun x : E => g • x) y) = Θ y

variable (Γ) in
/-- The form on `E/Γ` which belongs to an invariant form. -/
def descend {k : ℕ} (Θ : E → E [⋀^Fin k]→L[ℝ] ℝ) : Form E (Quot Γ E) k := fun q => Θ (lift q)

/-- **In every chart the form on `E/Γ` is the form on `E`.** -/
theorem formChart_descend {k : ℕ} {Θ : E → E [⋀^Fin k]→L[ℝ] ℝ} (hΘ : IsInvariantForm Γ Θ) (q : Quot Γ E) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    formChart (descend Γ Θ) q y = Θ y := by
  have hy' : y ∈ (chartAt E q).target := by simpa using hy
  obtain ⟨g, h1, h2⟩ := exists_frameAt hy'
  have h3 : (extChartAt 𝓘(ℝ, E) q).symm y = proj Γ y := chart_symm q y
  rw [formChart, h3, descend, h1]
  exact (congrArg (fun L => (Θ (g • y)).compContinuousLinearMap L) h2).trans (hΘ g y)

theorem isSmoothForm_descend {k : ℕ} {Θ : E → E [⋀^Fin k]→L[ℝ] ℝ} (hΘ : IsInvariantForm Γ Θ) (hs : ContDiff ℝ ∞ Θ) : IsSmoothForm (descend Γ Θ) := fun q =>
  hs.contDiffOn.congr fun _ hy => formChart_descend hΘ q hy

/-- **The exterior derivative** is computed on `E`. -/
theorem dForm_descend {k : ℕ} {Θ : E → E [⋀^Fin k]→L[ℝ] ℝ} (hΘ : IsInvariantForm Γ Θ) : dForm (descend Γ Θ) = descend Γ (_root_.extDeriv Θ) := by
  funext q
  rw [dForm_eq_chart]
  have h : formChart (descend Γ Θ) q =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) q q)] Θ := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds (mem_extChartAt_target q)] with y hy
    exact formChart_descend hΘ q hy
  rw [h.extDeriv_eq]; rfl

/-! ## 3. Fields of endomorphisms -/

variable (Γ) in
/-- **An invariant field of endomorphisms**: it commutes with the derivatives of the elements of `Γ`. -/
def IsInvariantEnd (F : E → E →L[ℝ] E) : Prop :=
  ∀ (g : Γ) (y v : E), F (g • y) (fderiv ℝ (fun x : E => g • x) y v) = fderiv ℝ (fun x : E => g • x) y (F y v)

/-- **In every chart the field on `E/Γ` is the field on `E`.** -/
theorem endChart_descend {F : E → E →L[ℝ] E} (hF : IsInvariantEnd Γ F) (q : Quot Γ E) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    endChart (fun q : Quot Γ E => F (lift q)) q y = F y := by
  have hy' : y ∈ (chartAt E q).target := by simpa using hy
  obtain ⟨g, h1, h2⟩ := exists_frameAt hy'
  have h3 : (extChartAt 𝓘(ℝ, E) q).symm y = proj Γ y := chart_symm q y
  have hs := proj_mem_source hy'
  ext1 v
  change coframeAt q ((extChartAt 𝓘(ℝ, E) q).symm y) (F (lift ((extChartAt 𝓘(ℝ, E) q).symm y)) (frameAt q ((extChartAt 𝓘(ℝ, E) q).symm y) v)) = _
  rw [h3, h1, h2, hF g y v, ← h2, coframeAt_frameAt hs]

theorem contDiffOn_endChart_descend {F : E → E →L[ℝ] E} (hF : IsInvariantEnd Γ F) (hs : ContDiff ℝ ∞ F) (q : Quot Γ E) :
    ContDiffOn ℝ ∞ (endChart (fun q : Quot Γ E => F (lift q)) q) (extChartAt 𝓘(ℝ, E) q).target :=
  hs.contDiffOn.congr fun _ hy => endChart_descend hF q hy

/-! ## 4. Compactness -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperlyDiscontinuousSMul Γ E] [ContinuousConstSMul Γ E] [IsCancelSMul Γ E] [IsSmoothAction Γ E] in
/-- `E/Γ` is compact if a compact set meets every orbit. -/
theorem compactSpace_quotient {K : Set E} (hK : IsCompact K) (h : ∀ x : E, ∃ g : Γ, g • x ∈ K) : CompactSpace (Quot Γ E) := by
  refine ⟨(hK.image continuous_proj).of_isClosed_subset isClosed_univ fun q _ => ?_⟩
  obtain ⟨x, rfl⟩ := surjective_proj q
  obtain ⟨g, hg⟩ := h x
  exact ⟨g • x, hg, proj_smul g x⟩

end QuotientMfd

end SFT
