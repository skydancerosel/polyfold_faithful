import GWMemoir.General.IndexSmoothForms
import GWMemoir.General.IndexIntegral

/-!
# Sections and forms of the holomorphic bundle of an operator

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11).
`O : OperatorSystem W D` is the holomorphic bundle over the closed surface given by an operator `D`
of Cauchy–Riemann type along `(u, J)`.

* `OperatorSystem.toSection`: the section `z ↦ φ z (s z)` along `u`; `isSmoothSection_toSection`.
* `OperatorSystem.toFormAt`: the form along `u` with the coefficients `θ`, zero at the nodal points;
  `isSmoothForm_toFormAt`, `exists_toFormAt`: the smooth forms along `u` are the smooth forms of the
  frame system.
* **`OperatorSystem.toFun_toSection`**: `D` corresponds to `∂̄`.
* **`OperatorSystem.mem_sec_of_smooth`**: a section `η` of class `(3, δ)`, `0 ≤ δ < 2π`, for which `D η`
  is smooth on the closed surface, is itself smooth, at the nodal points as well.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart
open CROperator (DiffSec mulJ secRead_mulJ)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {JJ : ComplexAlong (E := E) u}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]

/-- The coordinate vector of the centred chart at `z`. -/
def ctrVec (z : X.S) : E2 := Dsymm (ctr z) (ctr z z) 1

lemma holFactor_ctr {y z : X.S} (hz : z ∈ (ctr y).source) :
    holFactor (ctr y) (ctr z) z = coDeriv (ctr y) z := by
  have h1 := (ctr_hol z).D_Dsymm ((ctr z).map_source (mem_ctr z)) 1
  rw [(ctr z).left_inv (mem_ctr z)] at h1
  rw [holFactor, areaMD_eq (ctr_hol y) hz, h1, mul_one]

namespace OperatorSystem

variable {D : CROperator JJ} (O : OperatorSystem W D)

lemma notMem_T (z : X.S) : z ∉ O.𝔤.T := by rw [O.T_eq]; exact Finset.notMem_empty z

lemma φ_smul (z : X.S) (c : ℂ) (w : W) : O.φ z (c • w) = c.re • O.φ z w + c.im • JJ.J z (O.φ z w) := by
  have h1 : c • w = c.re • w + c.im • Complex.I • w := by
    conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
    rfl
  rw [h1, map_add, map_smul, map_smul, O.φ_I]

lemma symm_cmat (z : X.S) (c : ℂ) (e : E) :
    (O.φ z).symm (cmat c (JJ.J z) e) = (starRingEnd ℂ) c • (O.φ z).symm e := by
  apply (O.φ z).injective
  rw [(O.φ z).apply_symm_apply, O.φ_smul, (O.φ z).apply_symm_apply, cmat_apply, Complex.conj_re,
    Complex.conj_im, neg_smul, sub_eq_add_neg]

/-- Values and readings of sections. -/
lemma sec_iff (hu : Continuous u) (y : X.S) : ∀ᶠ z in 𝓝 y, ∀ v e,
    rd (chartAt E (u y)) (u z) e = O.P y z v ↔ (O.φ z).symm e = O.𝔤.g y z v := by
  filter_upwards [O.read y, eventually_source hu (mem_chart_source E (u y))] with z h1 h2 v e
  rw [← h1, (rd_injective (chartAt_mem (u y)) h2).eq_iff, ContinuousLinearEquiv.symm_apply_eq]

/-- Values and readings of forms. -/
lemma frm_iff (hu : Continuous u) (y : X.S) : ∀ᶠ z in 𝓝 y, ∀ ξ : Form E X, JJ.IsAnti ξ z → ∀ v,
    formRead u (ctr y) (chartAt E (u y)) ξ z = O.P y z v ↔
      (O.φ z).symm (ξ z (ctrVec z)) = cf y z • O.𝔤.g y z v := by
  filter_upwards [O.sec_iff hu y, eventually_mem_ctr y] with z h1 h2 ξ hξ v
  have h0 := (ctr y).left_inv h2
  have h3 := ComplexAlong.IsAnti.apply (JJ := JJ) (ξ := ξ) (ctr_hol y) ((ctr y).map_source h2)
    (by rwa [h0]) (holFactor (ctr y) (ctr z) z) 1
  rw [h0, mul_one, ← dsymm_change (ctr_hol y) h2, holFactor_ctr h2] at h3
  change ξ z (ctrVec z) = _ at h3
  rw [formRead, h1, h3, O.symm_cmat]
  change _ ↔ cf y z • _ = _
  rw [(smul_right_injective W (cf_ne_zero h2)).eq_iff]

/-! ## 1. Sections -/

/-- The section along `u` with the coefficients `s`. -/
def toSection (s : X.S → W) : Section E X := fun z => O.φ z (s z)

lemma read_toSection {s f : X.S → W} {y : X.S} (h : ∀ᶠ z in 𝓝 y, z ∉ O.𝔤.T → s z = O.𝔤.g y z (f z)) :
    ∀ᶠ z in 𝓝 y, secRead u (chartAt E (u y)) (O.toSection s) z = O.P y z (f z) := by
  filter_upwards [h, O.read y] with z h1 h2
  rw [secRead, toSection, h1 (O.notMem_T z), h2]

lemma smoothNear_read {s : X.S → W} (hs : s ∈ O.𝔤.sec) (y : X.S) :
    SmoothNear (secRead u (chartAt E (u y)) (O.toSection s)) y := by
  obtain ⟨f, hf, h1⟩ := hs.2 y
  exact ((O.smooth y).clm_applyR hf).congr_near ((O.read_toSection h1).mono fun _ h => h.symm)

theorem isSmoothSection_toSection {s : X.S → W} (hs : s ∈ O.𝔤.sec) :
    IsSmoothSection u (O.toSection s) := fun y =>
  ⟨chartAt E (u y), chartAt_mem _, mem_chart_source E _, (O.smoothNear_read hs y).self_of_nhds⟩

/-- **`D` corresponds to `∂̄`.** -/
theorem toFun_toSection (hu : Continuous u) {s : X.S → W} {z : X.S} (hs : O.𝔤.SecAt s z)
    (hz : z ∉ nodalPts X) :
    (O.φ z).symm (D.toFun (O.toSection s) z (ctrVec z)) = O.𝔤.dfun s z := by
  obtain ⟨f, hf, h1⟩ := hs
  have h2 := (O.eqn z).self_of_nhds hz f (O.toSection s)
    (hf.differentiableAt (ctr_hol z) (mem_ctr z)) (O.read_toSection h1)
  rw [((O.frm_iff hu z).self_of_nhds _ (D.anti _ z hz) _).1 h2,
    (FrameSystem.dfun_eq hf h1).self_of_nhds (O.notMem_T z)]

/-! ## 2. Forms -/

open Classical in
/-- The form along `u` with the coefficients `θ`, zero at the nodal points. -/
def toFormAt (θ : X.S → W) : Form E X := fun z =>
  if z ∈ nodalPts X then 0 else recon (ctr z) z 1 (JJ.J z) (O.φ z (θ z))

lemma toFormAt_node (θ : X.S → W) {z : X.S} (hz : z ∈ nodalPts X) : O.toFormAt θ z = 0 := if_pos hz

lemma toFormAt_anti (θ : X.S → W) {z : X.S} (hz : z ∉ nodalPts X) : JJ.IsAnti (O.toFormAt θ) z := by
  intro v
  simp only [toFormAt, if_neg hz]
  exact recon_anti (ctr_hol z) (mem_ctr z) _ _ v

lemma toFormAt_ctrVec (θ : X.S → W) {z : X.S} (hz : z ∉ nodalPts X) :
    O.toFormAt θ z (ctrVec z) = O.φ z (θ z) := by
  simp only [toFormAt, if_neg hz]
  exact recon_self (ctr_hol z) (mem_ctr z) one_ne_zero _ _

/-- An anti-linear form is given by its coefficients. -/
lemma toFormAt_coef {ξ : Form E X} (ha : ∀ y ∉ nodalPts X, JJ.IsAnti ξ y)
    (hn : ∀ y ∈ nodalPts X, ξ y = 0) {θ : X.S → W}
    (hθ : ∀ z ∉ nodalPts X, θ z = (O.φ z).symm (ξ z (ctrVec z))) : O.toFormAt θ = ξ := by
  funext z
  by_cases hz : z ∈ nodalPts X
  · rw [O.toFormAt_node θ hz, hn z hz]
  · simp only [toFormAt, if_neg hz]
    rw [hθ z hz, (O.φ z).apply_symm_apply]
    exact recon_eq (ctr_hol z) (mem_ctr z) one_ne_zero (ha z hz)

/-- The points at which the forms are not used. -/
def nodal (X : NodalSurface m) : Finset X.S := (finite_nodalPts X).toFinset

@[simp] lemma mem_nodal {z : X.S} : z ∈ nodal X ↔ z ∈ nodalPts X := Set.Finite.mem_toFinset _

/-- The frame system with the nodal points as exceptional points. -/
def punctured : FrameSystem X W :=
  O.𝔤.enlarge (T' := nodal X) (by rw [O.T_eq]; exact Finset.empty_subset _)

lemma isSmoothForm_toFormAt (hu : Continuous u) {θ : X.S → W} (hθ : θ ∈ O.punctured.frm) :
    IsSmoothForm JJ (O.toFormAt θ) := by
  refine ⟨fun y hy => O.toFormAt_anti θ hy, fun y hy => O.toFormAt_node θ hy, fun y => ?_⟩
  obtain ⟨s, hs, h1⟩ := hθ.2 y
  refine ⟨_, (O.smooth y).clm_applyR hs, ?_⟩
  filter_upwards [h1, O.frm_iff hu y] with z h2 h3 hz
  rw [h3 _ (O.toFormAt_anti θ hz), O.toFormAt_ctrVec θ hz, (O.φ z).symm_apply_apply]
  exact h2 fun h => hz (mem_nodal.1 h)

theorem exists_toFormAt (hu : Continuous u) {ξ : Form E X} (h : IsSmoothForm JJ ξ) :
    ∃ θ ∈ O.punctured.frm, O.toFormAt θ = ξ := by
  classical
  refine ⟨fun z => if z ∈ nodalPts X then 0 else (O.φ z).symm (ξ z (ctrVec z)),
    ⟨fun z hz => if_pos (mem_nodal.1 hz), fun y => ?_⟩,
    O.toFormAt_coef h.anti h.node fun z hz => if_neg hz⟩
  obtain ⟨r, hr, h1⟩ := h.read y
  obtain ⟨e, he⟩ := (O.inv y).self_of_nhds
  obtain ⟨h2, h3⟩ := (O.smooth y).clm_inverse he
  refine ⟨_, h2.clm_applyR hr, ?_⟩
  filter_upwards [h1, h3, O.frm_iff hu y] with z h4 ⟨e', he'⟩ h5 hz
  have hz' : z ∉ nodalPts X := fun h => hz (mem_nodal.2 h)
  rw [if_neg hz']
  refine (h5 ξ (h.anti z hz') _).1 ?_
  rw [h4 hz', he', ContinuousLinearMap.inverse_equiv]
  exact (e'.apply_symm_apply _).symm

lemma toFormAt_injective {θ θ' : X.S → W} (hθ : θ ∈ O.punctured.frm) (hθ' : θ' ∈ O.punctured.frm)
    (h : O.toFormAt θ = O.toFormAt θ') : θ = θ' := by
  funext z
  by_cases hz : z ∈ nodalPts X
  · rw [hθ.1 z (mem_nodal.2 hz), hθ'.1 z (mem_nodal.2 hz)]
  · apply (O.φ z).injective
    rw [← O.toFormAt_ctrVec θ hz, ← O.toFormAt_ctrVec θ' hz, h]

/-! ## 3. Regularity on the closed surface -/

/-- Sections of class `(3, δ)` are differentiable off the nodal points. -/
lemma diffSec_of_secClass (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ' : δ < 2 * π) {η : Section E X} (h : SecClass 3 δ u η) {y : X.S} (hy : y ∉ nodalPts X) :
    DiffSec u η y := by
  obtain ⟨a, ha, -⟩ := exists_patch (E := E) hu.continuous y univ_mem
  exact CROperator.DiffSec.of_read hu a.hol ha a.mem (a.image y ha)
    (CROperator.diffAt_secRead hu hδ hδ' h ha hy)

/-- **Regularity on the closed surface.** -/
theorem mem_sec_of_smooth (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ' : δ < 2 * π) {η : Section E X} (h : SecClass 3 δ u η) (hD : IsSmoothForm JJ (D.toFun η)) :
    (fun z => (O.φ z).symm (η z)) ∈ O.𝔤.sec := by
  refine ⟨fun z hz => absurd hz (O.notMem_T z), fun y => ?_⟩
  obtain ⟨e, he⟩ := (O.inv y).self_of_nhds
  obtain ⟨h2, h3⟩ := (O.smooth y).clm_inverse he
  set ψ := chartAt E (u y)
  let f : X.S → W := fun z => ContinuousLinearMap.inverse (O.P y z) (secRead u ψ η z)
  have hf : ∀ᶠ z in 𝓝 y, secRead u ψ η z = O.P y z (f z) := by
    filter_upwards [h3] with z ⟨e', he'⟩
    simp only [f]
    rw [he', ContinuousLinearMap.inverse_equiv]
    exact (e'.apply_symm_apply _).symm
  -- it is enough to see that `f` is smooth
  suffices hs : SmoothNear f y by
    refine ⟨f, hs, ?_⟩
    filter_upwards [hf, O.sec_iff hu.continuous y] with z h4 h5 _
    exact (h5 _ _).1 h4
  obtain ⟨r, hr, h1⟩ := hD.read y
  let s : X.S → W := fun z => ContinuousLinearMap.inverse (O.P y z) (r z)
  have hs : SmoothNear s y := h2.clm_applyR hr
  obtain ⟨k, hk, hk'⟩ := exists_dbarS_near (ctr_hol y) (mem_ctr y) hs
  have hcont : ContinuousAt f y := by
    have h4 : ContinuousAt (secRead u ψ η) y :=
      IsContSection.continuousAt_rd hu.continuous (h.isContSection le_rfl hu.continuous)
        (chartAt_mem (u y)) (mem_chart_source E (u y))
    exact h2.continuousAt_near.clm_apply h4
  have hhol : HolAtW (fun z => f z - k z) y := by
    refine holAtW_of_dbar_zero (ctr_hol y) (mem_ctr y) (hcont.sub hk.continuousAt_near) ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h1, hf.eventually_nhds, h2.eventually_near, O.eqn y, h3, hk',
      hk.eventually_near, eventually_mem_ctr y, eventually_not_nodal y,
      eventually_source hu.continuous (mem_chart_source E (u y))]
      with z e1 e2 e3 e4 ⟨e', he'⟩ e5 e6 e7 e8 e9 hzy
    have hz := e8 hzy
    have hd := diffSec_of_secClass hu hδ hδ' h hz (ctr y) (ctr_hol y) e7 ψ (chartAt_mem (u y)) e9
    have hfd : DifferentiableAt ℝ (fun w => f ((ctr y).symm w)) (ctr y z) :=
      (e3.differentiableAt (ctr_hol y) e7).clm_apply hd
    have hkd := e6.differentiableAt (ctr_hol y) e7
    refine ⟨hfd.sub hkd, ?_⟩
    have h5 := e4 hz f η hfd e2
    have h6 : surfaceDbar (ctr y) f z = s z := by
      simp only [s]
      rw [← e1 hz, h5, he', ContinuousLinearMap.inverse_equiv]
      exact (e'.symm_apply_apply _).symm
    rw [surfaceDbar, dbarW_sub hfd hkd]
    change surfaceDbar (ctr y) f z - surfaceDbar (ctr y) k z = 0
    rw [h6, e5, sub_self]
  exact (hhol.smoothNear.add hk).congr_near (Eventually.of_forall fun z => sub_add_cancel _ _)

end OperatorSystem

end GWMemoir.General
