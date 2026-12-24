import GWMemoir.General.IndexConnection
import GWMemoir.General.IndexNoPole
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The residue of `d log` on a surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11): the
number `c₁(A)` in the index formula, and its computation by the zeros and poles of a frame.

* **`chartIntegral_ctr`**: the integral of the form `f(w) dx ∧ dy`, `w = x + iy` a holomorphic
  coordinate, with compact support in the coordinate disc, is `∫_ℂ f`.
* `integral_radial`: `∫_ℂ 2 b'(|w|²) = -2π` for a function `b` which is `1` near `0` and `0` far away.
* **`exists_residue_cut`**: a cut-off function `χ` near `y` such that the form `d(χ Im (dw/w))`, which is
  smooth, has the integral `-2π`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module Polyfold MeasureTheory

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. The integral in a holomorphic coordinate -/

/-- The isometry `ℂ ≅ ℝ²`. -/
def planeIso : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

lemma planeIso_zero (w : ℂ) : planeIso w 0 = w.re := by
  simp [planeIso, Complex.orthonormalBasisOneI_repr_apply]

lemma planeIso_one (w : ℂ) : planeIso w 1 = w.im := by
  simp [planeIso, Complex.orthonormalBasisOneI_repr_apply]

/-- The standard area form of the plane. -/
def stdArea : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  wedge (EuclideanSpace.proj (0 : Fin 2)) (EuclideanSpace.proj (1 : Fin 2))

lemma stdArea_apply (v w : E2) : stdArea v w = v 0 * w 1 - w 0 * v 1 := wedge_apply _ _ _ _

lemma stdArea_basis : stdArea (areaE 0) (areaE 1) = 1 := by
  rw [stdArea_apply]; simp [areaE]

lemma det_eq_stdArea (A : E2 →L[ℝ] E2) : A.det = stdArea (A (areaE 0)) (A (areaE 1)) := by
  have h := area_bilin_comp stdArea (fun a => by rw [stdArea_apply]; ring) A
  rw [h, stdArea_basis, mul_one]

/-- **The integral of `f(w) dx ∧ dy` in the holomorphic coordinate `w = ctr y`.** -/
theorem chartIntegral_ctr {y : X.S} {f : ℂ → ℝ} {K : Set ℂ}
    (hK : ∀ w ∈ K, w ∈ (ctr y).target ∧ (ctr y).symm w ∈ (extChartAt 𝓘(ℝ, E2) y).source)
    (h0 : ∀ w ∉ K, f w = 0) {θ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ}
    (hθ : ∀ z ∈ (ctr y).source, θ z = f (ctr y z) • areaCtr y z)
    (hθ0 : ∀ z ∉ (ctr y).source, θ z = 0) : X.chartIntegral y θ = ∫ w, f w := by
  set e := extChartAt 𝓘(ℝ, E2) y with he
  set κ := ctr y with hκ
  have hhol : P1soHolChart X κ := ctr_hol y
  set s := e.target ∩ e.symm ⁻¹' κ.source with hs
  have hso : IsOpen s := (continuousOn_extChartAt_symm y).isOpen_inter_preimage
    (isOpen_extChartAt_target y) κ.open_source
  let Φ : E2 → E2 := fun p => planeIso (κ (X.areaPt y p))
  let Φ' : E2 → E2 →L[ℝ] E2 := fun p => (planeIso.toContinuousLinearEquiv : ℂ →L[ℝ] E2).comp
    ((X.areaMD κ (X.areaPt y p)).comp (X.areaT y p))
  have hderiv : ∀ p ∈ s, HasFDerivWithinAt Φ (Φ' p) s p := fun p hp => by
    have h1 := NodalSurface.hasFDerivAt_comp_areaPt (X := X) hp.1
      ((hhol.smooth _ hp.2).mdifferentiableAt (by simp))
    exact ((planeIso.toContinuousLinearEquiv : ℂ →L[ℝ] E2).hasFDerivAt.comp p h1).hasFDerivWithinAt
  have hinj : InjOn Φ s := fun p hp q hq h => by
    have h1 : κ (X.areaPt y p) = κ (X.areaPt y q) := planeIso.injective h
    exact e.symm.injOn hp.1 hq.1 (κ.injOn hp.2 hq.2 h1)
  have hz : ∀ p ∈ e.target \ s, X.areaDens y θ p = 0 := fun p hp => by
    have : X.areaPt y p ∉ κ.source := fun h => hp.2 ⟨hp.1, h⟩
    simp [NodalSurface.areaDens, hθ0 _ this]
  have hz' : ∀ x ∉ Φ '' s, f (planeIso.symm x) = 0 := fun x hx => by
    refine h0 _ fun hk => hx ?_
    obtain ⟨h1, h2⟩ := hK _ hk
    refine ⟨e (κ.symm (planeIso.symm x)), ⟨e.map_source h2, ?_⟩, ?_⟩
    · change e.symm (e (κ.symm (planeIso.symm x))) ∈ κ.source
      exact (e.left_inv h2).symm ▸ κ.map_target h1
    · change planeIso (κ (e.symm (e _))) = x
      rw [e.left_inv h2, κ.right_inv h1]; exact planeIso.apply_symm_apply x
  have h1 : ∫ w, f w = ∫ x : E2, f (planeIso.symm x) :=
    (planeIso.symm.measurePreserving.integral_comp
      planeIso.symm.toHomeomorph.measurableEmbedding f).symm
  rw [h1, NodalSurface.chartIntegral_eq_areaDens,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz',
    integral_image_eq_integral_abs_det_fderiv_smul volume hso.measurableSet hderiv hinj,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_extChartAt_target y).measurableSet
      inter_subset_left hz]
  refine setIntegral_congr_fun hso.measurableSet fun p hp => ?_
  set x := X.areaPt y p with hx
  -- the determinant
  set α := X.areaMD κ x (X.areaT y p (areaE 0)) with hα
  set β := X.areaMD κ x (X.areaT y p (areaE 1)) with hβ
  have hdet : (Φ' p).det = α.re * β.im - β.re * α.im := by
    rw [det_eq_stdArea, stdArea_apply]
    change planeIso α 0 * planeIso β 1 - planeIso β 0 * planeIso α 1 = _
    rw [planeIso_zero, planeIso_zero, planeIso_one, planeIso_one]
  -- the sign
  have hxx := mem_extChartAt_source (I := 𝓘(ℝ, E2)) x
  have hxs : x ∈ e.source := NodalSurface.areaPt_mem hp.1
  have hTJ : X.areaT y p (X.areaJ y p (areaE 0)) = X.j.J x (X.areaT y p (areaE 0)) := by
    simp only [NodalSurface.areaJ, NodalSurface.areaT, ContinuousLinearMap.comp_apply]
    rw [tangentCoordChange_comp ⟨⟨hxx, hxs⟩, hxx⟩, tangentCoordChange_self hxx]
  have hI : Complex.I * α = X.areaMD κ x (X.areaT y p (X.areaJ y p (areaE 0))) := by
    rw [hTJ, hhol.holo x hp.2]
  set a := X.areaJ y p (areaE 0) with ha
  have hI' : Complex.I * α = (a 0 : ℂ) * α + (a 1 : ℂ) * β := by
    rw [hI, area_decomp a]
    simp only [_root_.map_add, _root_.map_smul, Complex.real_smul]
    simp [areaE, ← hα, ← hβ]
  have hr := congrArg Complex.re hI'
  have hi := congrArg Complex.im hI'
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.I_mul_re, Complex.I_mul_im] at hr hi
  have hα0 : α ≠ 0 := fun h => by
    have h3 : X.areaT y p (areaE 0) = 0 := by
      by_contra h4
      have h6 := hhol.Dsymm_D (κ.map_source hp.2) (X.areaT y p (areaE 0))
      rw [κ.left_inv hp.2] at h6
      change (_ : ℂ →L[ℝ] E2) α = _ at h6
      rw [h, _root_.map_zero] at h6
      exact h4 h6.symm
    have h4 := tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := y) (x := x) (y := y) (z := x)
      (v := areaE 0) ⟨⟨hxs, hxx⟩, hxs⟩
    rw [tangentCoordChange_self hxs] at h4
    change tangentCoordChange 𝓘(ℝ, E2) y x x (areaE 0) = 0 at h3
    rw [h3, _root_.map_zero] at h4
    have h5 := congrArg (fun v : E2 => v 0) h4
    simp [areaE] at h5
  have hpos : 0 < a 1 * (α.re * β.im - β.re * α.im) := by
    have h2 : a 1 * (α.re * β.im - β.re * α.im) = Complex.normSq α := by
      rw [Complex.normSq_apply]
      linear_combination α.im * hr - α.re * hi
    rw [h2]; exact Complex.normSq_pos.2 hα0
  have hsgn : (SignType.sign (a 1) : ℝ) * (α.re * β.im - β.re * α.im) =
      |α.re * β.im - β.re * α.im| := by
    rcases lt_trichotomy (a 1) 0 with h | h | h
    · have h3 : α.re * β.im - β.re * α.im < 0 := by
        by_contra h4; exact absurd hpos (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h.le (not_lt.1 h4)))
      rw [sign_neg h, abs_of_neg h3]; simp
    · rw [h, zero_mul] at hpos; exact absurd hpos (lt_irrefl _)
    · have h3 : 0 < α.re * β.im - β.re * α.im := by
        by_contra h4; exact absurd hpos (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos h.le (not_lt.1 h4)))
      rw [sign_pos h, abs_of_pos h3]; simp
  change (SignType.sign (a 1) : ℝ) * θ x (X.areaT y p (areaE 0)) (X.areaT y p (areaE 1)) =
    |(Φ' p).det| • f (planeIso.symm (planeIso (κ x)))
  rw [hθ x hp.2, _root_.smul_apply, _root_.smul_apply, areaCtr_apply, ← hκ, ← hα, ← hβ,
    planeIso.symm_apply_apply, hdet, ← hsgn, smul_eq_mul, smul_eq_mul]
  ring

/-! ## 2. A radial integral -/

/-- `∫_ℂ 2 b'(|w|²) = -2π`. -/
theorem integral_radial {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (h0 : b 0 = 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h1 : ∀ t, ρ ^ 2 ≤ t → b t = 0) (h2 : ∀ t, ρ ^ 2 ≤ t → deriv b t = 0) :
    ∫ w : ℂ, 2 * deriv b (Complex.normSq w) = -(2 * π) := by
  have e : (fun w : ℂ => 2 * deriv b (Complex.normSq w)) =
      fun w : ℂ => (fun r : ℝ => 2 * deriv b (r ^ 2)) ‖w‖ := by
    funext w; rw [Complex.normSq_eq_norm_sq]
  have hd : ∀ r, HasDerivAt (fun r : ℝ => b (r ^ 2)) (r * (2 * deriv b (r ^ 2))) r := fun r => by
    have h3 := ((hb.differentiable (by simp)) (r ^ 2)).hasDerivAt.comp r (hasDerivAt_pow 2 r)
    refine h3.congr_deriv ?_
    norm_num; ring
  have hc : Continuous fun r : ℝ => r * (2 * deriv b (r ^ 2)) :=
    continuous_id.mul (continuous_const.mul ((hb.continuous_deriv (by simp)).comp (continuous_pow 2)))
  have h3 : ∫ r in Ioi (0 : ℝ), r * (2 * deriv b (r ^ 2)) = -1 := by
    have h4 : ∫ r in Ioi (0 : ℝ), r * (2 * deriv b (r ^ 2)) =
        ∫ r in Ioc (0 : ℝ) ρ, r * (2 * deriv b (r ^ 2)) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun r hr => hr.1) fun r hr => ?_
      have h5 : ρ < r := by by_contra h6; exact hr.2 ⟨hr.1, not_lt.1 h6⟩
      rw [h2 _ (pow_le_pow_left₀ hρ h5.le 2), mul_zero, mul_zero]
    rw [h4, ← intervalIntegral.integral_of_le hρ,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable _ _),
      h1 _ le_rfl]
    norm_num [h0]
  rw [e]
  refine (integral_fun_norm_addHaar (volume : Measure ℂ) fun r => 2 * deriv b (r ^ 2)).trans ?_
  rw [Complex.finrank_real_complex]
  have h4 : volume.real (Metric.ball (0 : ℂ) 1) = π := by
    rw [Measure.real, Complex.volume_ball]; simp
  have h5 : ∫ r in Ioi (0 : ℝ), r ^ (2 - 1) • (2 * deriv b (r ^ 2)) = -1 := by
    simpa using h3
  rw [h4, h5]
  simp

/-! ## 3. The cut-off function -/

/-- A function `g(|w|²)` of the coordinate `w = ctr y`, extended by zero. -/
lemma exists_radial_ext (y : X.S) {r : ℝ} (hr : 0 < r)
    (hK : ∀ w ∈ Metric.closedBall (0 : ℂ) r, w ∈ (ctr y).target) :
    ∃ N : Set X.S, IsClosed N ∧ (∀ z ∈ N, z ∈ (ctr y).source ∧ ctr y z ∈ Metric.closedBall 0 r) ∧
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → (∀ t, r ^ 2 ≤ t → g t = 0) → ∃ G : X.S → ℝ,
        (∀ z, SmoothNear G z) ∧ (∀ z ∈ (ctr y).source, G z = g (Complex.normSq (ctr y z))) ∧
          ∀ z ∉ N, G z = 0 := by
  classical
  let K : Set ℂ := Metric.closedBall 0 r
  let N : Set X.S := (ctr y).symm '' K
  have hN : IsClosed N := ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
    ((ctr y).continuousOn_symm.mono hK)).isClosed
  have hNs : ∀ z ∈ N, z ∈ (ctr y).source ∧ ctr y z ∈ K := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(ctr y).map_target (hK w hw), by rwa [(ctr y).right_inv (hK w hw)]⟩
  have hNc : ∀ z ∈ (ctr y).source, z ∉ N → r ^ 2 < Complex.normSq (ctr y z) := by
    intro z hz hzN
    by_contra h
    refine hzN ⟨ctr y z, ?_, (ctr y).left_inv hz⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Complex.normSq_eq_norm_sq] at h
    exact le_of_sq_le_sq (not_lt.1 h) hr.le
  refine ⟨N, hN, hNs, fun g hg hg0 => ?_⟩
  have h7 : ∀ z ∈ (ctr y).source, (if z ∈ N then g (Complex.normSq (ctr y z)) else 0) =
      g (Complex.normSq (ctr y z)) := by
    intro z hz
    by_cases h : z ∈ N
    · rw [if_pos h]
    · rw [if_neg h, hg0 _ (hNc z hz h).le]
  refine ⟨fun z => if z ∈ N then g (Complex.normSq (ctr y z)) else 0, ?_, h7, fun z hz => if_neg hz⟩
  · intro z
    by_cases hz : z ∈ (ctr y).source
    · have h8 : ContDiff ℝ ∞ fun w : ℂ => g (Complex.normSq w) := by
        refine hg.comp ?_
        exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
          (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
      refine ((smoothNear_chart (ctr_hol y) hz).comp_contDiff h8).congr_near ?_
      filter_upwards [(ctr y).open_source.mem_nhds hz] with x hx using (h7 x hx).symm
    · have hzN : z ∉ N := fun h => hz (hNs z h).1
      refine (SmoothNear.const (0 : ℝ)).congr_near ?_
      filter_upwards [hN.isOpen_compl.mem_nhds hzN] with x hx using (if_neg hx).symm

lemma areaMD_radial {y z : X.S} (hz : z ∈ (ctr y).source) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (v : E2) :
    X.areaMD (fun z => b (Complex.normSq (ctr y z))) z v = 2 * deriv b (Complex.normSq (ctr y z)) *
      ((ctr y z).re * (X.areaMD (ctr y) z v).re + (ctr y z).im * (X.areaMD (ctr y) z v).im) := by
  have h8 : ContDiff ℝ ∞ fun w : ℂ => b (Complex.normSq w) := hb.comp
    ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))
  have hs := (smoothNear_chart (ctr_hol y) hz).comp_contDiff h8
  set w := ctr y z
  have h0 : HasFDerivAt (fun w : ℂ => Complex.normSq w)
      ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM) w := by
    have h1 := (Complex.reCLM.hasFDerivAt (x := w)).mul (Complex.reCLM.hasFDerivAt (x := w))
    have h2 := (Complex.imCLM.hasFDerivAt (x := w)).mul (Complex.imCLM.hasFDerivAt (x := w))
    refine (h1.add h2).congr_fderiv ?_
    ext v
    change w.re * v.re + w.re * v.re + (w.im * v.im + w.im * v.im) =
      2 * w.re * v.re + 2 * w.im * v.im
    ring
  have h1 := ((hb.differentiable (by simp)) (Complex.normSq w)).hasDerivAt.hasFDerivAt.comp w h0
  have h6 : (fun w => b (Complex.normSq (ctr y ((ctr y).symm w)))) =ᶠ[𝓝 w]
      fun w => b (Complex.normSq w) := by
    filter_upwards [(ctr y).open_target.mem_nhds ((ctr y).map_source hz)] with w hw
    rw [(ctr y).right_inv hw]
  have h9 : fderiv ℝ (fun w => b (Complex.normSq w)) w = _ := h1.fderiv
  rw [areaMD_comp_chart (ctr_hol y) hz (hs.differentiableAt (ctr_hol y) hz), h6.fderiv_eq, h9]
  change (2 * w.re * (X.areaMD (ctr y) z v).re + 2 * w.im * (X.areaMD (ctr y) z v).im) *
    deriv b (Complex.normSq w) = _
  ring

lemma twoSmoothAt_areaCtr_of_mem {y z : X.S} (hz : z ∈ (ctr y).source) :
    TwoSmoothAt (areaCtr y) z := by
  have h := smoothNear_chart (ctr_hol y) hz
  have h1 := (primAt_differential (contMDiffAt_part h Complex.reCLM).self_of_nhds).smooth
  have h2 := (primAt_differential (contMDiffAt_part h Complex.imCLM).self_of_nhds).smooth
  refine (twoSmoothAt_wedge h1 h2).congr ?_
  filter_upwards [h.eventually_near] with z hz
  rw [areaCtr, differential_part hz, differential_part hz]

/-- **A cut-off function `χ` near `y` for which `d(χ Im (dw/w))` has the integral `-2π`**,
`w = ctr y`. -/
theorem exists_residue_cut (y : X.S) {P : X.S → Prop} (hP : ∀ᶠ z in 𝓝 y, P z) :
    ∃ (χ : X.S → ℝ) (Θ : closedTwoForms E2 X.S), (∀ᶠ z in 𝓝 y, χ z = 1) ∧
      (∀ z, ¬ P z → (∀ᶠ x in 𝓝 z, χ x = 0) ∧ Θ.1 z = 0) ∧ Θ.1 y = 0 ∧
      (∀ z, z ≠ y → PrimAt (fun x => χ x • imForm (fun x => (ctr y x)⁻¹) (ctr y) x) Θ.1 z) ∧
      integral₂ Θ = -(2 * π) := by
  have hP' : ∀ᶠ w in 𝓝 (0 : ℂ), (P ((ctr y).symm w) ∧
      (ctr y).symm w ∈ (extChartAt 𝓘(ℝ, E2) y).source) ∧ w ∈ (ctr y).target := by
    have h1 := tendsto_symm (mem_ctr y)
    rw [ctr_self] at h1
    exact (h1.eventually (hP.and (extChartAt_source_mem_nhds y))).and
      ((ctr y).open_target.mem_nhds (zero_mem_ctr y))
  obtain ⟨R, hR, hR'⟩ := Metric.eventually_nhds_iff_ball.1 hP'
  set r := R / 2 with hr
  have hr0 : 0 < r := by positivity
  have hKb : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball (by rw [hr]; linarith)
  obtain ⟨b, hb, h1, h2, -⟩ := exists_decreasing_step (ρ := r ^ 2 / 2) (by positivity)
  have h2' : ∀ t, r ^ 2 ≤ t → b t = 0 := fun t ht => h2 t (by linarith)
  have hd0 : ∀ t, r ^ 2 ≤ t → deriv b t = 0 := by
    have h7 : ∀ t, r ^ 2 < t → deriv b t = 0 := fun t ht => by
      have : b =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [lt_mem_nhds ht] with s hs using h2' s hs.le
      rw [this.deriv_eq, deriv_const]
    intro t ht
    have h8 : Tendsto (deriv b) (𝓝[>] t) (𝓝 (deriv b t)) :=
      ((hb.continuous_deriv (by simp)).tendsto t).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h8 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs using (h7 s (lt_of_le_of_lt ht hs)).symm
  have hd1 : deriv b 0 = 0 := by
    have : b =ᶠ[𝓝 0] fun _ => 1 := by
      filter_upwards [gt_mem_nhds (show (0 : ℝ) < r ^ 2 / 2 by positivity)] with s hs using h1 s hs.le
    rw [this.deriv_eq, deriv_const]
  obtain ⟨N, hN, hNs, key⟩ := exists_radial_ext y hr0 fun w hw => (hR' w (hKb hw)).2
  obtain ⟨χ, k1, k2, k3⟩ := key b hb h2'
  obtain ⟨χ', l1, l2, l3⟩ := key (deriv b) hb.deriv' hd0
  have hsm : ∀ z, TwoSmoothAt (fun z => (2 * χ' z) • areaCtr y z) z := fun z => by
    by_cases hz : z ∈ (ctr y).source
    · exact (twoSmoothAt_areaCtr_of_mem hz).smul_fun
        (contMDiffAt_const.mul (l1 z).self_of_nhds)
    · have hzN : z ∉ N := fun h => hz (hNs z h).1
      refine (primAt_zero (X := X) z |> fun _ => (closedTwoForms.twoSmoothAt 0 z)).congr ?_
      filter_upwards [hN.isOpen_compl.mem_nhds hzN] with x hx
      rw [l3 x hx, mul_zero, zero_smul]; rfl
  let Θ : closedTwoForms E2 X.S := twoForm (fun z => (2 * χ' z) • areaCtr y z)
    (fun x v w => by
      rw [_root_.smul_apply, _root_.smul_apply, _root_.smul_apply, _root_.smul_apply,
        areaCtr_antisymm, smul_neg]) hsm
  have hΘ : ∀ z, Θ.1 z = (2 * χ' z) • areaCtr y z := fun z => rfl
  have hNP : ∀ z, ¬ P z → z ∉ N := fun z hz h => hz <| by
    have := (hR' _ (hKb (hNs z h).2)).1.1
    rwa [(ctr y).left_inv (hNs z h).1] at this
  have hoff : ∀ z ∉ N, (∀ᶠ x in 𝓝 z, χ x = 0) ∧ Θ.1 z = 0 := fun z hz =>
    ⟨(hN.isOpen_compl.mem_nhds hz : _) |> fun h => by filter_upwards [h] with x hx using k3 x hx,
      by rw [hΘ, l3 z hz, mul_zero, zero_smul]⟩
  refine ⟨χ, Θ, ?_, fun z hz => hoff z (hNP z hz), ?_, fun z hz => ?_, ?_⟩
  · have h7 : Tendsto (fun z => Complex.normSq (ctr y z)) (𝓝 y) (𝓝 0) := by
      have := (Complex.continuous_normSq.continuousAt.comp
        ((ctr y).continuousAt (mem_ctr y))).tendsto
      simp only [comp_apply, ctr_self, map_zero] at this
      exact this
    filter_upwards [eventually_mem_ctr y,
      h7.eventually (gt_mem_nhds (show (0 : ℝ) < r ^ 2 / 2 by positivity))] with z h9 h10
    exact (k2 z h9).trans (h1 _ h10.le)
  · rw [hΘ, l2 y (mem_ctr y), ctr_self, map_zero, hd1, mul_zero, zero_smul]
  · by_cases hs : z ∈ (ctr y).source
    · have hw : ctr y z ≠ 0 := ctr_ne_zero hs hz
      have h3 := (primAt_imForm (ctr_hol y) hs (H := fun w => w⁻¹) (analyticAt_inv hw)).smul_fun
        (k1 z).self_of_nhds
      refine h3.congr (EventuallyEq.refl _ _) ?_
      ext v u
      have h4 : differential χ z = X.areaMD (fun z => b (Complex.normSq (ctr y z))) z := by
        refine areaMD_congr ?_
        filter_upwards [(ctr y).open_source.mem_nhds hs] with x hx using k2 x hx
      rw [hΘ, smul_zero, add_zero, wedge_apply, h4, areaMD_radial hs hb, areaMD_radial hs hb,
        imForm_apply, imForm_apply, _root_.smul_apply, _root_.smul_apply, areaCtr_apply, l2 z hs,
        smul_eq_mul]
      have hn : Complex.normSq (ctr y z) ≠ 0 := fun h => hw (Complex.normSq_eq_zero.1 h)
      simp only [Complex.mul_im, Complex.inv_re, Complex.inv_im]
      field_simp
      rw [Complex.normSq_apply]
      ring
    · have hzN : z ∉ N := fun h => hs (hNs z h).1
      refine (primAt_zero z).congr ?_ (hoff z hzN).2
      filter_upwards [(hoff z hzN).1] with x hx
      rw [hx, zero_smul]
  · have h3 : ∀ z ∉ N, Θ.1 z = 0 := fun z hz => (hoff z hz).2
    have hNe : N ⊆ (extChartAt 𝓘(ℝ, E2) y).source := fun z h => by
      have := (hR' _ (hKb (hNs z h).2)).1.2
      rwa [(ctr y).left_inv (hNs z h).1] at this
    change X.surfaceIntegral Θ.1 = _
    rw [surfaceIntegral_eq_chartIntegral (fun x a => by
      have := closedTwoForms.antisymm Θ x a a; linarith) (surfIntegrable_closed Θ) hN hNe h3,
      ← integral_radial hb (h1 0 (by positivity)) hr0.le h2' hd0]
    refine chartIntegral_ctr (K := Metric.closedBall 0 r)
      (fun w hw => ⟨(hR' w (hKb hw)).2, (hR' w (hKb hw)).1.2⟩) (fun w hw => ?_)
      (fun z hz => by rw [hΘ, l2 z hz]) fun z hz => h3 z fun h => hz (hNs z h).1
    have h5 : r ^ 2 ≤ Complex.normSq w := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ hr0.le hw.le 2
    rw [hd0 _ h5, mul_zero]

end GWMemoir.General
