import GWMemoir.General.IndexFrames
import GWMemoir.General.LinearCROperator
import GWMemoir.General.DiskStructure

/-!
# The complex linear part of an operator of Cauchy–Riemann type

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11).  An
operator `D` of Cauchy–Riemann type along `(u, J)` is real linear.  Its complex linear part
`½ (D - J D J)` has the same leading term, and differs from it by terms of order zero.

* `form_eq_of_formRead`: an anti-linear form at a point is determined by its reading in one chart.
* `CROperator.toFun_congr`: the operator is local.
* **`CROperator.complexLinearPart`**: the operator `½ (D - J D J)`, again of Cauchy–Riemann type.
* **`CROperator.complexLinearPart_J`**: it commutes with `J` at the points where the section is
  differentiable.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {JJ : ComplexAlong (E := E) u}

/-- An anti-linear form at a point is determined by its reading in one chart. -/
lemma form_eq_of_formRead {ξ ξ' : Form E X} {κ : OpenPartialHomeomorph X.S ℂ}
    (hκ : P1soHolChart X κ) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S} (hy : y ∈ κ.source)
    (huy : u y ∈ ψ.source) (h : JJ.IsAnti ξ y) (h' : JJ.IsAnti ξ' y)
    (he : formRead u κ ψ ξ y = formRead u κ ψ ξ' y) : ξ y = ξ' y := by
  have h0 := κ.left_inv hy
  have h1 : ξ y (Dsymm κ (κ y) 1) = ξ' y (Dsymm κ (κ y) 1) := rd_injective hψ huy he
  ext1 v
  have h2 := hκ.Dsymm_D (κ.map_source hy) v
  rw [h0] at h2
  have e1 := ComplexAlong.IsAnti.apply (JJ := JJ) (ξ := ξ) hκ (κ.map_source hy) (by rwa [h0])
    (X.areaMD κ y v) 1
  have e2 := ComplexAlong.IsAnti.apply (JJ := JJ) (ξ := ξ') hκ (κ.map_source hy) (by rwa [h0])
    (X.areaMD κ y v) 1
  rw [h0, mul_one] at e1 e2
  rw [← h2, e1, e2, h1]

namespace CROperator

variable (D : CROperator JJ)

/-- A chart at `y` over a chart of `Q`. -/
lemma exists_read (hu : Continuous u) (y : X.S) : ∃ κ : OpenPartialHomeomorph X.S ℂ,
    P1soHolChart X κ ∧ y ∈ κ.source ∧ ∀ z ∈ κ.source, u z ∈ (chartAt E (u y)).source := by
  have hO : IsOpen (u ⁻¹' (chartAt E (u y)).source) := (chartAt E (u y)).open_source.preimage hu
  refine ⟨(ctr y).restrOpen _ hO, SmallDiskStructure.P1soHolChart_restrOpen (ctr_hol y) hO, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨mem_ctr y, mem_chart_source E (u y)⟩
  · intro z hz
    rw [OpenPartialHomeomorph.restrOpen_source] at hz
    exact hz.2

/-- `η` is differentiable at `y`, read in some charts. -/
def DiffSec (u : X.S → Q) (η : Section E X) (y : X.S) : Prop :=
  ∀ κ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X κ → y ∈ κ.source →
    ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, u y ∈ ψ.source →
      DifferentiableAt ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y)

/-- **The operator is local.** -/
theorem toFun_congr (hu : Continuous u) {η η' : Section E X} {y : X.S} (hyn : y ∉ nodalPts X)
    (hη : DiffSec u η y) (h : η =ᶠ[𝓝 y] η') : D.toFun η y = D.toFun η' y := by
  obtain ⟨κ, hκ, hy, hs⟩ := exists_read (E := E) hu y
  obtain ⟨B, -, hD⟩ := D.formula κ hκ _ (chartAt_mem (u y)) hs
  have h1 : (fun z => secRead u (chartAt E (u y)) η (κ.symm z)) =ᶠ[𝓝 (κ y)]
      fun z => secRead u (chartAt E (u y)) η' (κ.symm z) := by
    filter_upwards [(tendsto_symm hy).eventually h] with z hz
    rw [secRead, secRead, hz]
  have hd := hη κ hκ hy _ (chartAt_mem (u y)) (hs y hy)
  refine form_eq_of_formRead hκ (chartAt_mem (u y)) hy (hs y hy) (D.anti _ y hyn)
    (D.anti _ y hyn) ?_
  rw [hD η y hy hyn hd, hD η' y hy hyn (hd.congr_of_eventuallyEq h1.symm), h1.fderiv_eq,
    secRead, secRead, h.self_of_nhds]

/-- The section `J η`. -/
def mulJ (JJ : ComplexAlong (E := E) u) (η : Section E X) : Section E X := fun y => JJ.J y (η y)

lemma secRead_mulJ {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    {y : X.S} (hy : u y ∈ ψ.source) (η : Section E X) :
    secRead u ψ (mulJ JJ η) y = JJ.mat ψ y (secRead u ψ η y) := (JJ.mat_rd hψ hy (η y)).symm

/-- `𝒥` read in the chart `κ` of `S`. -/
lemma hasFDerivAt_mat (hu : Continuous u) {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ)
    {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S}
    (hy : y ∈ κ.source) (huy : u y ∈ ψ.source) :
    DifferentiableAt ℝ (fun z => JJ.mat ψ (κ.symm z)) (κ y) :=
  (JJ.smoothNear_mat hu hψ huy).differentiableAt hκ hy

/-- The derivative of `J η`. -/
lemma hasFDerivAt_mulJ (hu : Continuous u) {κ : OpenPartialHomeomorph X.S ℂ}
    (hκ : P1soHolChart X κ) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S} (hy : y ∈ κ.source)
    (huy : u y ∈ ψ.source) {η : Section E X}
    (hd : DifferentiableAt ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y)) :
    DifferentiableAt ℝ (fun z => secRead u ψ (mulJ JJ η) (κ.symm z)) (κ y) ∧
      ∀ v, fderiv ℝ (fun z => secRead u ψ (mulJ JJ η) (κ.symm z)) (κ y) v =
        JJ.mat ψ y (fderiv ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y) v) +
          fderiv ℝ (fun z => JJ.mat ψ (κ.symm z)) (κ y) v (secRead u ψ η y) := by
  have h1 : (fun z => secRead u ψ (mulJ JJ η) (κ.symm z)) =ᶠ[𝓝 (κ y)]
      fun z => JJ.mat ψ (κ.symm z) (secRead u ψ η (κ.symm z)) := by
    filter_upwards [(tendsto_symm hy).eventually
      (hu.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds huy))] with z hz
    exact secRead_mulJ hψ hz η
  have h2 := (hasFDerivAt_mat (JJ := JJ) hu hκ hψ hy huy).hasFDerivAt.clm_apply hd.hasFDerivAt
  refine ⟨h2.differentiableAt.congr_of_eventuallyEq h1, fun v => ?_⟩
  rw [h1.fderiv_eq, h2.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    κ.left_inv hy]

lemma DiffSec.mulJ (hu : Continuous u) {η : Section E X} {y : X.S} (h : DiffSec u η y) :
    DiffSec u (mulJ JJ η) y := fun κ hκ hy ψ hψ huy =>
  (hasFDerivAt_mulJ hu hκ hψ hy huy (h κ hκ hy ψ hψ huy)).1

/-- The square of `𝒥` is `-1`; the derivative of this relation. -/
lemma mat_fderiv (hu : Continuous u) {κ : OpenPartialHomeomorph X.S ℂ}
    (hκ : P1soHolChart X κ) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S} (hy : y ∈ κ.source)
    (huy : u y ∈ ψ.source) (v : ℂ) (e : E) :
    fderiv ℝ (fun z => JJ.mat ψ (κ.symm z)) (κ y) v (JJ.mat ψ y e) =
      -(JJ.mat ψ y (fderiv ℝ (fun z => JJ.mat ψ (κ.symm z)) (κ y) v e)) := by
  have h2 := (hasFDerivAt_mat (JJ := JJ) hu hκ hψ hy huy).hasFDerivAt
  have h3 := h2.clm_apply (h2.clm_apply (hasFDerivAt_const e (κ y)))
  have h4 : (fun z => JJ.mat ψ (κ.symm z) (JJ.mat ψ (κ.symm z) e)) =ᶠ[𝓝 (κ y)] fun _ => -e := by
    filter_upwards [(tendsto_symm hy).eventually
      (hu.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds huy))] with z hz
    exact JJ.mat_sq hψ hz e
  have h5 := congrArg (fun L : ℂ →L[ℝ] E => L v) (h3.fderiv.symm.trans h4.fderiv_eq)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    κ.left_inv hy, fderiv_fun_const, zero_apply, Pi.zero_apply, map_zero, zero_add] at h5
  exact eq_neg_of_add_eq_zero_right h5

/-- **The complex linear part** `½ (D - J D J)`. -/
def complexLinearPart (hu : Continuous u) : CROperator JJ where
  toFun η y := (1 / 2 : ℝ) • (D.toFun η y - (JJ.J y).comp (D.toFun (mulJ JJ η) y))
  anti η y hy v := by
    have h1 := D.anti η y hy v
    have h2 := D.anti (mulJ JJ η) y hy v
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, h1, h2, map_neg, _root_.map_smul,
      map_sub, JJ.sq]
    module
  node η y hy := by rw [D.node _ y hy, D.node _ y hy]; simp
  formula κ hκ ψ hψ hs := by
    obtain ⟨B, hB, hD⟩ := D.formula κ hκ ψ hψ hs
    let K : X.S → E →L[ℝ] E := JJ.mat ψ
    let dK : ℂ → X.S → E →L[ℝ] E := fun v y => fderiv ℝ (fun z => JJ.mat ψ (κ.symm z)) (κ y) v
    have hK : ∀ y ∈ κ.source, SmoothNear K y := fun y hy => JJ.smoothNear_mat hu hψ (hs y hy)
    have hdK : ∀ v, ∀ y ∈ κ.source, SmoothNear (dK v) y := fun v y hy => by
      have h1 := (smoothNear_iff_read hκ hy).1 (hK y hy)
      refine (smoothNear_iff_read hκ hy).2 ?_
      filter_upwards [h1, eventually_eventually_nhds.2
        (κ.open_target.mem_nhds (κ.map_source hy))] with w h2 h3
      have h4 : ContDiffAt ℝ ∞ (fun x => fderiv ℝ (fun z => K (κ.symm z)) x v) w :=
        (h2.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [h3] with x hx
      change fderiv ℝ (fun z => JJ.mat ψ (κ.symm z)) (κ (κ.symm x)) v = _
      rw [κ.right_inv hx]
    refine ⟨fun y => (1 / 2 : ℝ) • (B y - (K y).comp ((B y).comp (K y)) +
      (1 / 2 : ℝ) • (dK Complex.I y - (K y).comp (dK 1 y))), fun y hy => ?_, fun η y hy hyn hd => ?_⟩
    · filter_upwards [hB y hy, hK y hy, hdK 1 y hy, hdK Complex.I y hy] with z h1 h2 h3 h4
      have hs : ∀ {F : X.S → E →L[ℝ] E}, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ F z →
          ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ (fun y => (1 / 2 : ℝ) • F y) z := fun h =>
        ContMDiffAt.comp z (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (E →L[ℝ] E)).contMDiff.contMDiffAt) h
      exact hs ((h1.sub (h2.clm_comp (h1.clm_comp h2))).add (hs (h4.sub (h2.clm_comp h3))))
    · have huy := hs y hy
      obtain ⟨hd', hf⟩ := hasFDerivAt_mulJ (JJ := JJ) hu hκ hψ hy huy hd
      have h1 := hD η y hy hyn hd
      have h2 := hD (mulJ JJ η) y hy hyn hd'
      have h3 : formRead u κ ψ (fun y => (1 / 2 : ℝ) • (D.toFun η y -
          (JJ.J y).comp (D.toFun (mulJ JJ η) y))) y = (1 / 2 : ℝ) • (formRead u κ ψ (D.toFun η) y -
            JJ.mat ψ y (formRead u κ ψ (D.toFun (mulJ JJ η)) y)) := by
        change rd ψ (u y) ((1 / 2 : ℝ) • (D.toFun η y (Dsymm κ (κ y) 1) -
          JJ.J y (D.toFun (mulJ JJ η) y (Dsymm κ (κ y) 1)))) = _
        rw [_root_.map_smul, map_sub, ← JJ.mat_rd hψ huy]
        rfl
      rw [h3, h1, h2, hf, hf, secRead_mulJ hψ huy]
      have hsq := JJ.mat_sq hψ huy
      simp only [K, dK, _root_.map_add, _root_.map_smul, smul_apply, sub_apply, add_apply,
        ContinuousLinearMap.comp_apply, hsq, map_neg, map_sub]
      module

lemma complexLinearPart_toFun (hu : Continuous u) (η : Section E X) (y : X.S) :
    (D.complexLinearPart hu).toFun η y =
      (1 / 2 : ℝ) • (D.toFun η y - (JJ.J y).comp (D.toFun (mulJ JJ η) y)) := rfl

/-- `D(-η) = -Dη` at the points where `η` is differentiable. -/
lemma toFun_neg (hu : Continuous u) {η : Section E X} {y : X.S} (hyn : y ∉ nodalPts X)
    (hη : DiffSec u η y) : D.toFun (fun z => -η z) y = -D.toFun η y := by
  obtain ⟨κ, hκ, hy, hs⟩ := exists_read (E := E) hu y
  obtain ⟨B, -, hD⟩ := D.formula κ hκ _ (chartAt_mem (u y)) hs
  have hd := hη κ hκ hy _ (chartAt_mem (u y)) (hs y hy)
  have e : ∀ z, secRead u (chartAt E (u y)) (fun z => -η z) z =
      -secRead u (chartAt E (u y)) η z := fun z => map_neg _ _
  have h1 : (fun z => secRead u (chartAt E (u y)) (fun z => -η z) (κ.symm z)) =
      fun z => -secRead u (chartAt E (u y)) η (κ.symm z) := funext fun z => e _
  have ha : JJ.IsAnti (-D.toFun η) y := fun v => by
    rw [Pi.neg_apply, neg_apply, neg_apply, D.anti η y hyn v, map_neg]
  refine form_eq_of_formRead (ξ' := -D.toFun η) hκ (chartAt_mem (u y)) hy (hs y hy)
    (D.anti _ y hyn) ha ?_
  have h2 : formRead u κ (chartAt E (u y)) (-D.toFun η) y =
      -formRead u κ (chartAt E (u y)) (D.toFun η) y := by
    simp only [formRead, Pi.neg_apply, neg_apply, map_neg]
  rw [h2, hD η y hy hyn hd, hD _ y hy hyn (by rw [h1]; exact hd.neg), h1, e, fderiv_fun_neg]
  simp only [neg_apply, map_neg]
  module

/-- **The complex linear part commutes with `J`.** -/
theorem complexLinearPart_J (hu : Continuous u) {η : Section E X} {y : X.S} (hyn : y ∉ nodalPts X)
    (hη : DiffSec u η y) (v : E2) : (D.complexLinearPart hu).toFun (mulJ JJ η) y v =
      JJ.J y ((D.complexLinearPart hu).toFun η y v) := by
  have h1 : mulJ JJ (mulJ JJ η) = fun z => -η z := funext fun z => JJ.sq z _
  rw [complexLinearPart_toFun, complexLinearPart_toFun, h1, D.toFun_neg hu hyn hη]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, neg_apply, map_neg, _root_.map_smul,
    map_sub, JJ.sq]
  module

end CROperator

end GWMemoir.General
