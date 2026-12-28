import SFT.Building.EnergyBound
import SFT.Building.EndStokes
import SFT.Compactness.BuildingGradient
import SFT.Examples.PantsOperator

/-!
# Integrals over the sphere in the coordinate of the plane

For the area of curves with the domain `ℂ ∖ {0, 1}`, as in Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §3.1.

* `ofContDiff`: a smooth `1`-form on a vector space as a primitive of its exterior derivative.
* **`chartIntegral_hol`**: the integral of `f(w) dx ∧ dy` in any holomorphic coordinate `w`.
* **`surfaceIntegral_planeForm`**: for a continuous function `s` on `ℂ` with compact support, `∫_S s dx ∧ dy = ∫_ℂ s`.
* `polBd_mul`, `polBd_unit`: the bounds at the punctures for products and for `w/|w|`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Pants

open EndSystem EndSystem.EndBundle

/-! ## 1. Primitives -/

/-- A smooth `1`-form as a primitive of its derivative. -/
def ofContDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (lam : E → E →L[ℝ] ℝ) (h : ContDiff ℝ ∞ lam) : AreaPrim E where
  om p := fderiv ℝ lam p - (fderiv ℝ lam p).flip
  lam := lam
  lam' := fderiv ℝ lam
  hasDeriv p := (h.differentiable (by simp) p).hasFDerivAt
  cont_lam' := h.continuous_fderiv (by simp)
  cont_om := (h.continuous_fderiv (by simp)).sub ((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.comp (h.continuous_fderiv (by simp)))
  d_lam _ _ _ := rfl

/-- `Im(\bar u v)`. -/
def jj : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM) ∘L (ContinuousLinearMap.mul ℝ ℂ) ∘L Complex.conjCLE.toContinuousLinearMap

lemma jj_apply (u v : ℂ) : jj u v = u.re * v.im - u.im * v.re := by
  change ((starRingEnd ℂ) u * v).im = _
  simp; ring

/-- The form `½(x dy - y dx)`. -/
def stdP : AreaPrim ℂ := ofContDiff (fun p => (1 / 2 : ℝ) • jj p) (((1 / 2 : ℝ) • jj).contDiff)

lemma stdP_om (p u v : ℂ) : stdP.om p u v = u.re * v.im - v.re * u.im := by
  have h : fderiv ℝ (fun p : ℂ => (1 / 2 : ℝ) • jj p) p = (1 / 2 : ℝ) • jj := (jj.hasFDerivAt.const_smul (1 / 2 : ℝ)).fderiv
  change (fderiv ℝ (fun p : ℂ => (1 / 2 : ℝ) • jj p) p) u v - (fderiv ℝ (fun p : ℂ => (1 / 2 : ℝ) • jj p) p) v u = _
  rw [h]
  simp only [_root_.smul_apply, jj_apply, smul_eq_mul]; ring

lemma hpull_stdP {m : ℕ} {X : NodalSurface m} {κ : X.S → ℂ} {z : X.S} (a b : E2) :
    X.areaHPull stdP κ z a b = (X.areaMD κ z a).re * (X.areaMD κ z b).im - (X.areaMD κ z b).re * (X.areaMD κ z a).im := stdP_om _ _ _

/-! ## 2. The integral in a holomorphic coordinate -/

/-- **The integral of `f(w) dx ∧ dy` in the holomorphic coordinate `w = κ`.** -/
theorem chartIntegral_hol {m : ℕ} {X : NodalSurface m} {κ : OpenPartialHomeomorph X.S ℂ} (hhol : P1soHolChart X κ) {y : X.S} {f : ℂ → ℝ} {K : Set ℂ}
    (hK : ∀ w ∈ K, w ∈ κ.target ∧ κ.symm w ∈ (extChartAt 𝓘(ℝ, E2) y).source)
    (h0 : ∀ w ∉ K, f w = 0) {θ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ}
    (hθ : ∀ z ∈ κ.source, θ z = f (κ z) • X.areaHPull stdP κ z)
    (hθ0 : ∀ z ∉ κ.source, θ z = 0) : X.chartIntegral y θ = ∫ w, f w := by
  set e := extChartAt 𝓘(ℝ, E2) y with he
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
  rw [hθ x hp.2, _root_.smul_apply, _root_.smul_apply, hpull_stdP, ← hα, ← hβ,
    planeIso.symm_apply_apply, hdet, ← hsgn, smul_eq_mul, smul_eq_mul]
  ring

/-! ## 3. Bounds at the punctures -/

theorem polBd_mul {f g : ℂ → ℂ} (hf : PolBd f) (hg : PolBd g) (h1 : ∀ᶠ w in 𝓝[≠] 0, ‖f w‖ ≤ 1) (h2 : ∀ᶠ w in 𝓝[≠] 0, ‖g w‖ ≤ 1) : PolBd fun w => f w * g w := by
  obtain ⟨γ, C, a1, a2, a3⟩ := hf
  obtain ⟨γ', C', b1, b2, b3⟩ := hg
  refine ⟨min γ γ', C + C', lt_min a1 b1, add_nonneg a2 b2, ?_⟩
  have h3 : ∀ᶠ w : ℂ in 𝓝[≠] 0, ‖w‖ < 1 := nhdsWithin_le_nhds (Filter.mem_of_superset (ball_mem_nhds (0 : ℂ) one_pos) fun w hw => by simpa using hw)
  filter_upwards [a3, b3, h1, h2, h3, self_mem_nhdsWithin] with w p q hf1 hg1 hw hw0
  have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have e : ∀ v, fderiv ℝ (fun w => f w * g w) w v = f w * fderiv ℝ g w v + fderiv ℝ f w v * g w := fun v => by
    have h4 : HasFDerivAt (fun w => f w * g w) _ w := (p.1.differentiableAt one_ne_zero).hasFDerivAt.mul (q.1.differentiableAt one_ne_zero).hasFDerivAt
    rw [h4.fderiv]
    simp [mul_comm]
  have e2 : ∀ v A B : _, ‖fderiv ℝ f w v‖ ≤ A → ‖fderiv ℝ g w v‖ ≤ B → ‖fderiv ℝ (fun w => f w * g w) w v‖ ≤ (A + B : ℝ) := fun v A B hA hB => by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have k1 : ‖f w‖ * ‖fderiv ℝ g w v‖ ≤ B := (mul_le_of_le_one_left (norm_nonneg _) hf1).trans hB
    have k2 : ‖fderiv ℝ f w v‖ * ‖g w‖ ≤ A := (mul_le_of_le_one_right (norm_nonneg _) hg1).trans hA
    linarith
  refine ⟨p.1.mul q.1, (e2 w _ _ p.2.1 q.2.1).trans ?_, e2 _ _ _ p.2.2 q.2.2⟩
  have m1 : ‖w‖ ^ γ ≤ ‖w‖ ^ min γ γ' := Real.rpow_le_rpow_of_exponent_ge hwp hw.le (min_le_left _ _)
  have m2 : ‖w‖ ^ γ' ≤ ‖w‖ ^ min γ γ' := Real.rpow_le_rpow_of_exponent_ge hwp hw.le (min_le_right _ _)
  nlinarith [mul_le_mul_of_nonneg_left m1 a2, mul_le_mul_of_nonneg_left m2 b2]

/-- `z/|z|`. -/
def unitC (z : ℂ) : ℂ := z * ((‖z‖⁻¹ : ℝ) : ℂ)

lemma norm_unitC {z : ℂ} (h : z ≠ 0) : ‖unitC z‖ = 1 := by
  rw [unitC, norm_mul, Complex.norm_real, norm_inv, norm_norm, mul_inv_cancel₀ (norm_ne_zero_iff.2 h)]

lemma norm_unitC_le (z : ℂ) : ‖unitC z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [unitC, h]
  · exact (norm_unitC h).le

lemma contDiffAt_unitC {z : ℂ} (h : z ≠ 0) : ContDiffAt ℝ ∞ unitC z :=
  contDiffAt_id.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z ((contDiffAt_norm ℝ h).inv (norm_ne_zero_iff.2 h)))

/-- `d(z/|z|) = i (z/|z|) Im(dz/z)`. -/
lemma fderiv_unitC {z : ℂ} (h : z ≠ 0) (v : ℂ) : fderiv ℝ unitC z v = Complex.I * unitC z * ((z⁻¹ * v).im : ℝ) := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h
  have h1 : HasFDerivAt (fun z : ℂ => ‖z‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
    have h2 := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (pow_ne_zero 2 hn))
    simp only [Real.sqrt_sq (norm_nonneg _)] at h2
    refine h2.congr_fderiv ?_
    ext v
    all_goals
      simp only [_root_.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      field_simp
  have h3 : HasFDerivAt unitC _ z := (hasFDerivAt_id z).mul (Complex.ofRealCLM.hasFDerivAt.comp z ((hasDerivAt_inv hn).comp_hasFDerivAt z h1))
  rw [h3.fderiv]
  have e1 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  have e2 : ((innerSL ℝ z v : ℝ) : ℂ) = (‖z‖ : ℂ) ^ 2 * ((z⁻¹ * v).re : ℝ) := by
    have e3 : (innerSL ℝ z v : ℝ) = ‖z‖ ^ 2 * (z⁻¹ * v).re := by
      rw [innerSL_apply_apply, Complex.inner, ← Complex.normSq_eq_norm_sq, ← Complex.re_ofReal_mul, ← Complex.mul_conj]
      congr 1
      field_simp
    rw [e3]; push_cast; ring
  have e4 : v = z * (((z⁻¹ * v).re : ℝ) + ((z⁻¹ * v).im : ℝ) * Complex.I) := by
    rw [Complex.re_add_im]; field_simp
  have e5 : ∀ T : ℂ →L[ℝ] ℝ, (Complex.ofRealCLM ∘L ((-(‖z‖ ^ 2)⁻¹) • T)) v = -((‖z‖ : ℂ) ^ 2)⁻¹ * (T v : ℝ) := fun T => by
    change (((-(‖z‖ ^ 2)⁻¹) * T v : ℝ) : ℂ) = _
    push_cast; ring
  simp only [id, _root_.add_apply, _root_.smul_apply, e5, smul_eq_mul, ContinuousLinearMap.id_apply, unitC]
  push_cast
  rw [e2]
  generalize ((z⁻¹ * v).re : ℝ) = a at *
  generalize ((z⁻¹ * v).im : ℝ) = b at *
  rw [e4]
  field_simp
  ring

lemma polBd_unit : PolBd unitC := by
  refine ⟨1, 1, one_pos, zero_le_one, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  refine ⟨(contDiffAt_unitC hw).of_le (by simp), ?_, ?_⟩
  · rw [fderiv_unitC hw, inv_mul_cancel₀ hw]; simp
  · rw [fderiv_unitC hw, mul_left_comm, inv_mul_cancel₀ hw]
    simp [norm_unitC hw]

/-! ## 4. Forms in the coordinate of the plane -/

section Plane

variable {m : ℕ} {X : NodalSurface m} {κ : OpenPartialHomeomorph X.S ℂ}

variable (κ) in
/-- The function `s(z)` on the surface, with the value `0` off the domain of the coordinate `z = κ`. -/
def ext0 (s : ℂ → ℝ) (y : X.S) : ℝ := open Classical in if y ∈ κ.source then s (κ y) else 0

variable (κ) in
/-- **The form `s(z) dx ∧ dy`** in the coordinate `z = κ`. -/
def planeForm (s : ℂ → ℝ) (y : X.S) : E2 →L[ℝ] E2 →L[ℝ] ℝ := ext0 κ s y • X.areaHPull stdP κ y

lemma planeForm_self (s : ℂ → ℝ) (y : X.S) (a : E2) : planeForm κ s y a a = 0 := by
  rw [planeForm, _root_.smul_apply, _root_.smul_apply, hpull_stdP, sub_self, smul_zero]

variable {s : ℂ → ℝ} (ht : κ.target = univ)

include ht in
lemma eventually_ext0 (hs : HasCompactSupport s) {p : X.S} (hp : p ∉ κ.source) : ∀ᶠ y in 𝓝 p, ext0 κ s y = 0 := by
  have h1 : IsCompact (κ.symm '' tsupport s) := hs.isCompact.image_of_continuousOn (κ.continuousOn_symm.mono (by rw [ht]; exact subset_univ _))
  filter_upwards [h1.isClosed.isOpen_compl.mem_nhds (by rintro ⟨z, -, h⟩; exact hp (h ▸ κ.map_target (by rw [ht]; trivial)))] with y hy
  rw [ext0]
  split_ifs with h
  · by_contra h2
    exact hy ⟨κ y, subset_tsupport _ h2, κ.left_inv h⟩
  · rfl

include ht in
lemma continuous_ext0 (hc : Continuous s) (hs : HasCompactSupport s) : Continuous (ext0 κ s) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases h : y ∈ κ.source
  · have h1 : ContinuousAt (fun z => s (κ z)) y := (hc.continuousAt (x := κ y)).comp (κ.continuousAt h)
    refine h1.congr ?_
    filter_upwards [κ.open_source.mem_nhds h] with z hz
    rw [ext0, if_pos hz]
  · exact continuousAt_const.congr ((eventually_ext0 ht hs h).mono fun y hy => hy.symm)

include ht in
theorem surfIntegrable_planeForm (hκ : P1soHolChart X κ) (hc : Continuous s) (hs : HasCompactSupport s) : SurfIntegrable X (planeForm κ s) := by
  refine surfIntegrable_of_density_le (planeForm_self s) fun y => ?_
  by_cases h : y ∈ κ.source
  · obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
    have hC0 : 0 < |C| + 1 := by positivity
    have h1 : DensBd X (X.areaHPull stdP κ) y := densBd_hpull_of_contMDiffAt ((hκ.smooth y h).of_le (by simp))
    have h2 := h1.smul_fun (χ := fun y => (|C| + 1)⁻¹ * ext0 κ s y) (Eventually.of_forall fun z => (continuous_const.mul (continuous_ext0 ht hc hs)).continuousAt) fun z => by
      rw [abs_mul, abs_inv, abs_of_pos hC0, inv_mul_le_iff₀ hC0, mul_one, ext0]
      split_ifs
      · exact (hC _).trans ((le_abs_self C).trans (by linarith))
      · rw [abs_zero]; exact hC0.le
    obtain ⟨γ, D, k1, k2, k3⟩ := h2
    have e : planeForm κ s = fun z => (|C| + 1) • (((|C| + 1)⁻¹ * ext0 κ s z) • X.areaHPull stdP κ z) := funext fun z => by
      rw [smul_smul, mul_inv_cancel_left₀ hC0.ne']; rfl
    have e' : ∀ w, X.areaDens y (planeForm κ s) w = (|C| + 1) * X.areaDens y (fun z => ((|C| + 1)⁻¹ * ext0 κ s z) • X.areaHPull stdP κ z) w := fun w => by
      rw [e]; simp only [NodalSurface.areaDens, _root_.smul_apply, smul_eq_mul]; ring
    refine ⟨γ, (|C| + 1) * D, k1, by positivity, k3.mono fun w hw => ?_⟩
    rw [show X.areaDens y (planeForm κ s) = _ from funext e']
    refine ⟨continuousAt_const.mul hw.1, ?_⟩
    rw [abs_mul, abs_of_pos hC0, mul_assoc]
    exact mul_le_mul_of_nonneg_left hw.2 hC0.le
  · exact densBd_zero.congr (nhdsWithin_le_nhds ((eventually_ext0 ht hs h).mono fun y hy => by rw [planeForm, hy, zero_smul]))

include ht in
/-- **`∫_S s dx ∧ dy = ∫_ℂ s`.** -/
theorem surfaceIntegral_planeForm (hκ : P1soHolChart X κ) (hc : Continuous s) (hs : HasCompactSupport s) : X.surfaceIntegral (planeForm κ s) = ∫ z, s z := by
  obtain ⟨ρ, t, hsupp, h1, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  have hpt : Continuous κ.symm := by rw [← continuousOn_univ, ← ht]; exact κ.continuousOn_symm
  have h2 : ∀ i ∈ t, X.chartIntegral i (fun y => ρ i y • planeForm κ s y) = ∫ z, ρ i (κ.symm z) * s z := fun i _ => by
    refine chartIntegral_hol hκ (f := fun z => ρ i (κ.symm z) * s z) (K := {z | ρ i (κ.symm z) ≠ 0}) (fun w hw => ⟨by rw [ht]; trivial, hsupp i (subset_tsupport _ hw)⟩) (fun w hw => ?_) (fun y hy => ?_) fun y hy => ?_
    · rw [notMem_ofPred_iff, not_not] at hw; rw [hw, zero_mul]
    · rw [planeForm, ext0, if_pos hy, smul_smul, κ.left_inv hy]
    · rw [planeForm, ext0, if_neg hy, zero_smul, smul_zero]
  rw [hsum, Finset.sum_congr rfl h2, ← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [← Finset.sum_mul, h1, one_mul]
  · intro i _
    exact (((ρ i).contMDiff.continuous.comp hpt).mul hc).integrable_of_hasCompactSupport hs.mul_left

end Plane

end SFT.Pants
