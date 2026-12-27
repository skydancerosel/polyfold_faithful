import SFT.Building.FiltrationStokes
import GWMemoir.P1NAreaCol

/-!
# The form `x dy - y dx` and the angle at a puncture

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3.1. A step to the formula `∫_C u*dλ = ∑ T(positive punctures) - ∑ T(negative punctures)`.

* `angPrim`: `x dy - y dx` on `ℂ`, with derivative `2 dx ∧ dy`; `AreaPrim.pull`, `AreaPrim.add`, `AreaPrim.sum`: operations for primitives.
* `angMap R w = ρ(|w|) w/|w|`, with `ρ = 1` for `|w| ≤ R` and `ρ = 0` for `|w| ≥ 2R`; `integral_angMap`: `∫_ℂ angMap*(2 dx ∧ dy) = -2π`.
* `surfaceIntegral_eq_chart`: the integral of `h*dλ`, `h = F ∘ φ` supported in a holomorphic chart `φ`, as an integral over `ℂ`.
* **`surfaceIntegral_angle`**: `∫_S h*(2 dx ∧ dy) = -2π` for `h = angMap R ∘ φ` and small `R`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

/-! ## 1. Operations for primitives -/

section Prim

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The pull-back of a primitive by a linear map. -/
def primPull (L : W →L[ℝ] V) (A : AreaPrim V) : AreaPrim W where
  lam w := (A.lam (L w)).comp L
  lam' w := ((ContinuousLinearMap.compL ℝ W V ℝ).flip L).comp ((A.lam' (L w)).comp L)
  om w := (A.om (L w)).bilinearComp L L
  hasDeriv w := ((ContinuousLinearMap.compL ℝ W V ℝ).flip L).hasFDerivAt.comp w ((A.hasDeriv (L w)).comp w L.hasFDerivAt)
  cont_lam' := by
    have h := A.cont_lam'
    fun_prop
  cont_om := by
    have h : (fun w => (A.om (L w)).bilinearComp L L) = fun w => ((ContinuousLinearMap.compL ℝ W V ℝ).flip L).comp ((A.om (L w)).comp L) := by
      funext w; ext a b; rfl
    rw [h]
    have h := A.cont_om
    fun_prop
  d_lam w a b := A.d_lam (L w) (L a) (L b)

/-- The combination `A - ∑ c_i B_i`. -/
def primSub {ι : Type} (s : Finset ι) (A : AreaPrim V) (c : ι → ℝ) (B : ι → AreaPrim V) : AreaPrim V where
  lam v := A.lam v - ∑ i ∈ s, c i • (B i).lam v
  lam' v := A.lam' v - ∑ i ∈ s, c i • (B i).lam' v
  om v := A.om v - ∑ i ∈ s, c i • (B i).om v
  hasDeriv v := (A.hasDeriv v).sub (HasFDerivAt.fun_sum fun i _ => ((B i).hasDeriv v).const_smul (c i))
  cont_lam' := A.cont_lam'.sub (continuous_finsetSum _ fun i _ => (B i).cont_lam'.const_smul (c i))
  cont_om := A.cont_om.sub (continuous_finsetSum _ fun i _ => (B i).cont_om.const_smul (c i))
  d_lam v a b := by
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, ← A.d_lam v a b, ← (B _).d_lam v a b, mul_sub, Finset.sum_sub_distrib]
    ring

/-- `x dy - y dx` on `ℂ`. -/
def angPrim : AreaPrim ℂ :=
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := Complex.reCLM.smulRight Complex.imCLM - Complex.imCLM.smulRight Complex.reCLM
  { lam := L
    lam' := fun _ => L
    om := fun _ => L - L.flip
    hasDeriv := fun _ => L.hasFDerivAt
    cont_lam' := continuous_const
    cont_om := continuous_const
    d_lam := fun _ _ _ => rfl }

theorem angPrim_lam (z v : ℂ) : angPrim.lam z v = z.re * v.im - z.im * v.re := by simp [angPrim]

theorem angPrim_om (z a b : ℂ) : angPrim.om z a b = 2 * (a.re * b.im - a.im * b.re) := by simp [angPrim]; ring

end Prim

/-! ## 2. The angle map -/

/-- The cut-off function of the radius. -/
def angCut (R r : ℝ) : ℝ := Real.smoothTransition (2 - r / R)

theorem contDiff_angCut (R : ℝ) : ContDiff ℝ ∞ (angCut R) := Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const R))

theorem angCut_one {R r : ℝ} (hR : 0 < R) (h : r ≤ R) : angCut R r = 1 := Real.smoothTransition.one_of_one_le (by have := (div_le_one hR).2 h; linarith)

theorem angCut_zero {R r : ℝ} (hR : 0 < R) (h : 2 * R ≤ r) : angCut R r = 0 := Real.smoothTransition.zero_of_nonpos (by have := (le_div_iff₀ hR).2 h; linarith)

/-- `ρ(|w|) w/|w|`. -/
def angMap (R : ℝ) (w : ℂ) : ℂ := (angCut R ‖w‖ / ‖w‖) • w

theorem angMap_eq {R : ℝ} (hR : 0 < R) {w : ℂ} (h : ‖w‖ ≤ R) : angMap R w = ‖w‖⁻¹ • w := by rw [angMap, angCut_one hR h, one_div]

theorem angMap_eq_zero {R : ℝ} (hR : 0 < R) {w : ℂ} (h : 2 * R ≤ ‖w‖) : angMap R w = 0 := by rw [angMap, angCut_zero hR h, zero_div, zero_smul]

theorem contDiffAt_angMap (R : ℝ) {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (angMap R) w :=
  ((((contDiff_angCut R).contDiffAt.comp w (contDiffAt_norm ℝ hw))).div (contDiffAt_norm ℝ hw) (norm_ne_zero_iff.2 hw)).smul contDiffAt_id

theorem fderiv_angMap_radial (R : ℝ) {w : ℂ} (hw : w ≠ 0) : fderiv ℝ (angMap R) w w = deriv (angCut R) ‖w‖ • w := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : HasDerivAt (fun t : ℝ => (1 + t) • w) w 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const w
  have h2 : HasFDerivAt (angMap R) (fderiv ℝ (angMap R) w) ((fun t : ℝ => (1 + t) • w) 0) := by
    simp only [add_zero, one_smul]
    exact ((contDiffAt_angMap R hw).differentiableAt (by simp)).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have h4 : HasDerivAt (fun t : ℝ => angCut R ((1 + t) * ‖w‖)) (deriv (angCut R) ‖w‖ * ‖w‖) 0 := by
    have h5 : HasDerivAt (angCut R) (deriv (angCut R) ‖w‖) ((fun t : ℝ => (1 + t) * ‖w‖) 0) := by
      simp only [add_zero, one_mul]
      exact ((contDiff_angCut R).differentiable (by simp) _).hasDerivAt
    have h6 : HasDerivAt (fun t : ℝ => (1 + t) * ‖w‖) ‖w‖ 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const ‖w‖
    exact HasDerivAt.comp (h₂ := angCut R) (h := fun t : ℝ => (1 + t) * ‖w‖) 0 h5 h6
  have h7 := h4.smul_const (‖w‖⁻¹ • w)
  have h8 : (angMap R ∘ fun t : ℝ => (1 + t) • w) =ᶠ[𝓝 0] fun t => angCut R ((1 + t) * ‖w‖) • (‖w‖⁻¹ • w) := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have ht' : 0 < 1 + t := by have : -1 < t := ht; linarith
    have e : ‖(1 + t) • w‖ = (1 + t) * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ht'.le]
    simp only [comp_apply, angMap, e, smul_smul]
    congr 1
    field_simp
  rw [h3.unique (h7.congr_of_eventuallyEq h8), smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]

theorem fderiv_angMap_angle (R : ℝ) {w : ℂ} (hw : w ≠ 0) : fderiv ℝ (angMap R) w (Complex.I * w) = (angCut R ‖w‖ / ‖w‖) • (Complex.I * w) := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I) * w) (Complex.I * w) 0 := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp.mul_const w
    simpa using h
  have h2 : HasFDerivAt (angMap R) (fderiv ℝ (angMap R) w) ((fun t : ℝ => Complex.exp (t * Complex.I) * w) 0) := by
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    exact ((contDiffAt_angMap R hw).differentiableAt (by simp)).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have h4 : (angMap R ∘ fun t : ℝ => Complex.exp (t * Complex.I) * w) = fun t : ℝ => (angCut R ‖w‖ / ‖w‖) • (Complex.exp (t * Complex.I) * w) := by
    funext t
    simp only [comp_apply, angMap, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [h4] at h3
  exact h3.unique (HasDerivAt.fun_const_smul (angCut R ‖w‖ / ‖w‖) h1)

/-- The density of `angMap*(2 dx ∧ dy)` is `2 ρ ρ'/r`. -/
theorem angMap_density (R : ℝ) {w : ℂ} (hw : w ≠ 0) : angPrim.om (angMap R w) (fderiv ℝ (angMap R) w 1) (fderiv ℝ (angMap R) w Complex.I) =
    2 * angCut R ‖w‖ * deriv (angCut R) ‖w‖ / ‖w‖ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 := alt_plane (B := angPrim.om (angMap R w)) (fun a => angPrim.om_self _ _) (fderiv ℝ (angMap R) w) w (Complex.I * w)
  have e2 : w.re * (Complex.I * w).im - w.im * (Complex.I * w).re = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp
  rw [e2, fderiv_angMap_radial R hw, fderiv_angMap_angle R hw, map_smul, map_smul, smul_apply, angPrim_om, e2] at h1
  simp only [smul_eq_mul] at h1
  have h2 : ‖w‖ ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ h2
  rw [← h1]
  field_simp

/-- **The integral of the angle map.** -/
theorem integral_angMap {R : ℝ} (hR : 0 < R) : ∫ w, angPrim.om (angMap R w) (fderiv ℝ (angMap R) w 1) (fderiv ℝ (angMap R) w Complex.I) = -(2 * Real.pi) := by
  have hc := contDiff_angCut R
  have hcd : Continuous (deriv (angCut R)) := hc.continuous_deriv (by simp)
  have hd0 : ∀ r, 2 * R < r → deriv (angCut R) r = 0 := fun r hr => by
    have h : angCut R =ᶠ[𝓝 r] fun _ => 0 := by filter_upwards [Ioi_mem_nhds hr] with r' hr' using angCut_zero hR (le_of_lt hr')
    rw [h.deriv_eq, deriv_const]
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have h1 : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, p.1 • angPrim.om (angMap R (Complex.polarCoord.symm p)) (fderiv ℝ (angMap R) (Complex.polarCoord.symm p) 1)
      (fderiv ℝ (angMap R) (Complex.polarCoord.symm p) Complex.I) = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, (2 * angCut R p.1 * deriv (angCut R) p.1) * (fun _ : ℝ => (1 : ℝ)) p.2 := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have hp0 : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by rw [Complex.norm_polarCoord_symm, abs_of_pos hp0]
    have hw : Complex.polarCoord.symm p ≠ 0 := norm_pos_iff.1 (hn ▸ hp0)
    simp only
    rw [angMap_density R hw, hn, smul_eq_mul, mul_one]
    field_simp
  rw [h1, Measure.volume_eq_prod, setIntegral_prod_mul (fun r => 2 * angCut R r * deriv (angCut R) r) (fun _ : ℝ => (1 : ℝ))]
  have h2 : ∫ r in Ioi (0 : ℝ), 2 * angCut R r * deriv (angCut R) r = 0 - angCut R 0 ^ 2 := by
    refine integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun r => angCut R r ^ 2) (fun r _ => ?_) ?_ ?_
    · have h := ((hc.differentiable (by simp) r).hasDerivAt).pow 2
      refine h.congr_deriv ?_
      simp
    · have h : Continuous fun r => 2 * angCut R r * deriv (angCut R) r := (continuous_const.mul hc.continuous).mul hcd
      refine (h.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (2 * R)) fun r hr => ?_)).integrableOn
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le, lt_abs] at hr
      have h3 : deriv (angCut R) r = 0 := hr.elim (hd0 r) fun h => by
        have h4 : angCut R =ᶠ[𝓝 r] fun _ => 1 := by filter_upwards [Iio_mem_nhds (show r < R by linarith)] with r' hr' using angCut_one hR (le_of_lt hr')
        rw [h4.deriv_eq, deriv_const]
      rw [h3, mul_zero]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * R)] with r hr
      rw [angCut_zero hR hr]; simp
  rw [h2, angCut_one hR hR.le]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter, Real.volume_real_Ioo, smul_eq_mul, mul_one]
  rw [max_eq_left (by linarith [Real.pi_pos])]
  ring

/-! ## 3. Integrals in a holomorphic chart -/

section Chart

variable {m : ℕ} {X : NodalSurface m} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The isometry of `ℝ²` and `ℂ`. -/
private def pIso : E2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

private theorem pIso_symm (w : ℂ) : pIso.symm w = w.re • areaE 0 + w.im • areaE 1 := by
  ext i
  fin_cases i <;> simp [pIso, areaE, Complex.orthonormalBasisOneI]

private theorem pIso_areaE : pIso (areaE 0) = 1 ∧ pIso (areaE 1) = Complex.I := by
  constructor
  · rw [← pIso.symm_apply_eq.1 (show pIso.symm 1 = areaE 0 by rw [pIso_symm]; simp)]
  · rw [← pIso.symm_apply_eq.1 (show pIso.symm Complex.I = areaE 1 by rw [pIso_symm]; simp)]

private theorem det_pIso (T : E2 →L[ℝ] ℂ) : ((pIso.symm.toContinuousLinearEquiv : ℂ →L[ℝ] E2).comp T).det = (T (areaE 0)).re * (T (areaE 1)).im - (T (areaE 0)).im * (T (areaE 1)).re := by
  set G : ℂ →L[ℝ] ℂ := T.comp (pIso.symm.toContinuousLinearEquiv : ℂ →L[ℝ] E2) with hG
  have h1 : ((pIso.symm.toContinuousLinearEquiv : ℂ →L[ℝ] E2).comp T).det = G.det := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_conj (G : ℂ →ₗ[ℝ] ℂ) pIso.symm.toLinearEquiv]
    congr 1
    ext v i
    simp [hG]
  have h2 : G 1 = T (areaE 0) := congrArg T (pIso.symm_apply_eq.2 pIso_areaE.1.symm)
  have h3 : G Complex.I = T (areaE 1) := congrArg T (pIso.symm_apply_eq.2 pIso_areaE.2.symm)
  rw [h1, ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, ContinuousLinearMap.coe_coe]
  simp [h2, h3]
  ring

/-- The orientation of the chart at `x` and of a holomorphic coordinate. -/
theorem areaSgn_mul_det {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) {x : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x).target) (hs : X.areaPt x y ∈ φ.source) :
    let T := fderiv ℝ (φ ∘ X.areaPt x) y
    X.areaSgn x y * ((T (areaE 0)).re * (T (areaE 1)).im - (T (areaE 0)).im * (T (areaE 1)).re) = |(T (areaE 0)).re * (T (areaE 1)).im - (T (areaE 0)).im * (T (areaE 1)).re| := by
  intro T
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (X.areaPt x y) := (hφ.smooth _ hs).mdifferentiableAt (by simp)
  have hT : ∀ v, T (X.areaJ x y v) = Complex.I * T v := fun v => by
    rw [← NodalSurface.fderiv_comp_areaPt hy hd, ← NodalSurface.fderiv_comp_areaPt hy hd, p1na_areaT_areaJ X hy]
    exact hφ.holo _ hs _
  have h1 : X.areaJ x y (areaE 0) = X.areaJ x y (areaE 0) 0 • areaE 0 + X.areaJ x y (areaE 0) 1 • areaE 1 := by
    ext i; fin_cases i <;> simp [areaE]
  set a := X.areaJ x y (areaE 0) 0
  set b := X.areaJ x y (areaE 0) 1 with hb
  have h2 := hT (areaE 0)
  rw [h1, map_add, map_smul, map_smul] at h2
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, smul_eq_mul] at h3 h4
  set z := T (areaE 0)
  set w := T (areaE 1)
  have h5 : b * (z.re * w.im - z.im * w.re) = z.re ^ 2 + z.im ^ 2 := by linear_combination z.re * h4 - z.im * h3
  have hb0 : b ≠ 0 := NodalSurface.areaJ_ne hy
  rw [NodalSurface.areaSgn, ← hb]
  rcases lt_or_gt_of_ne hb0 with h | h
  · rw [sign_neg h, abs_of_nonpos (by nlinarith [sq_nonneg z.re, sq_nonneg z.im])]
    simp
  · rw [sign_pos h, abs_of_nonneg (by nlinarith [sq_nonneg z.re, sq_nonneg z.im])]
    simp

variable {A : AreaPrim V}

/-- **The integral of a field supported in a holomorphic chart.** `h = F ∘ φ` near the points of `φ.source ∖ {p}`, and `h*dλ` vanishes off a closed set `K` in the domains of `φ` and of the chart at `p`. -/
theorem surfaceIntegral_eq_chart {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) {p : X.S} (hp : p ∈ φ.source) (h0 : φ p = 0) {h : X.S → V} {F : ℂ → V}
    (hF : ∀ z ∈ φ.source, h z = F (φ z)) (hFd : ∀ w ∈ φ.target, w ≠ 0 → DifferentiableAt ℝ F w) (hi : SurfIntegrable X (X.areaHPull A h)) {K : Set X.S} (hK : IsClosed K) (hK1 : K ⊆ φ.source)
    (hK2 : K ⊆ (extChartAt 𝓘(ℝ, E2) p).source) (hK0 : ∀ z ∉ K, X.areaHPull A h z = 0) :
    X.surfaceIntegral (X.areaHPull A h) = ∫ w in φ '' (φ.source ∩ (extChartAt 𝓘(ℝ, E2) p).source) \ {0}, A.om (F w) (fderiv ℝ F w 1) (fderiv ℝ F w Complex.I) := by
  set ψ := extChartAt 𝓘(ℝ, E2) p with hψ
  set τ : E2 → ℂ := φ ∘ X.areaPt p with hτ
  set N : Set E2 := (ψ.target ∩ ψ.symm ⁻¹' φ.source) \ {ψ p} with hN
  have hNo : IsOpen N := ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) p).isOpen_inter_preimage (isOpen_extChartAt_target p) φ.open_source).sdiff isClosed_singleton
  have hself : ∀ x a, X.areaHPull A h x a a = 0 := fun x a => A.om_self _ _
  rw [surfaceIntegral_eq_chartIntegral hself hi hK hK2 hK0, NodalSurface.chartIntegral_eq_areaDens]
  have hNt : N ⊆ ψ.target := fun y hy => hy.1.1
  -- the point `p` and the points off `K` do not contribute
  have e1 : ∫ y in ψ.target, X.areaDens p (X.areaHPull A h) y = ∫ y in N, X.areaDens p (X.areaHPull A h) y := by
    have h1 : ψ.target =ᵐ[volume] (ψ.target \ {ψ p} : Set E2) := (sdiff_null_ae_eq_self (measure_singleton _)).symm
    rw [setIntegral_congr_set h1]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ((isOpen_extChartAt_target p).measurableSet.diff (measurableSet_singleton _)) (fun y hy => ⟨hNt hy, hy.2⟩) fun y hy => ?_
    have h2 : X.areaPt p y ∉ K := fun h3 => hy.2 ⟨⟨hy.1.1, hK1 h3⟩, hy.1.2⟩
    simp [NodalSurface.areaDens, hK0 _ h2]
  -- the coordinate change
  let L : ℂ →L[ℝ] E2 := (pIso.symm.toContinuousLinearEquiv : ℂ →L[ℝ] E2)
  have hτd : ∀ y ∈ N, HasFDerivAt τ (fderiv ℝ τ y) y := fun y hy =>
    ((NodalSurface.contDiffAt_comp_areaPt hy.1.1 ((hφ.smooth _ hy.1.2).of_le (by simp))).differentiableAt one_ne_zero).hasFDerivAt
  have hinj : InjOn (fun y => pIso.symm (τ y)) N := fun y hy y' hy' he => ψ.symm.injOn hy.1.1 hy'.1.1 (φ.injOn hy.1.2 hy'.1.2 (pIso.symm.injective he))
  let G : ℂ → ℝ := fun w => A.om (F w) (fderiv ℝ F w 1) (fderiv ℝ F w Complex.I)
  have hτ0 : ∀ y ∈ N, τ y ≠ 0 := fun y hy he => by
    have h1 : ψ.symm y = p := φ.injOn hy.1.2 hp (he.trans h0.symm)
    exact hy.2 (by rw [mem_singleton_iff, ← h1]; exact (ψ.right_inv hy.1.1).symm)
  have e2 : ∀ y ∈ N, X.areaDens p (X.areaHPull A h) y = |(L.comp (fderiv ℝ τ y)).det| • G (pIso (pIso.symm (τ y))) := fun y hy => by
    have hz : X.areaPt p y ∈ φ.source := hy.1.2
    have hFw := hFd (τ y) (φ.map_source hz) (hτ0 y hy)
    have h1 : h =ᶠ[𝓝 (X.areaPt p y)] fun z => F (φ z) := by filter_upwards [φ.open_source.mem_nhds hz] with z hz using hF z hz
    have hhd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) h (X.areaPt p y) :=
      (MDifferentiableAt.comp (g := F) (f := φ) (X.areaPt p y) (hFw.mdifferentiableAt) ((hφ.smooth _ hz).mdifferentiableAt (by simp))).congr_of_eventuallyEq h1
    have h2 : h ∘ X.areaPt p =ᶠ[𝓝 y] F ∘ τ := by
      filter_upwards [(NodalSurface.continuousAt_areaPt hy.1.1).eventually h1] with y' hy' using hy'
    have h3 : fderiv ℝ (h ∘ X.areaPt p) y = (fderiv ℝ F (τ y)).comp (fderiv ℝ τ y) := by
      rw [h2.fderiv_eq]; exact (hFw.hasFDerivAt.comp y (hτd y hy)).fderiv
    rw [areaDens_hpull hy.1.1 hhd, h3, det_pIso, ← areaSgn_mul_det hφ hy.1.1 hz, smul_eq_mul, mul_assoc, LinearIsometryEquiv.apply_symm_apply]
    congr 1
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, alt_plane (fun a => A.om_self _ _), show h (X.areaPt p y) = F (τ y) from hF _ hz]
  have e4 := integral_image_eq_integral_abs_det_fderiv_smul volume hNo.measurableSet (f := fun y => pIso.symm (τ y)) (f' := fun y => L.comp (fderiv ℝ τ y))
    (fun y hy => (L.hasFDerivAt.comp y (hτd y hy)).hasFDerivWithinAt) hinj fun y => G (pIso y)
  rw [e1, setIntegral_congr_fun hNo.measurableSet e2, ← e4]
  have e3 : (fun y => pIso.symm (τ y)) '' N = pIso ⁻¹' (φ '' (φ.source ∩ ψ.source) \ {0}) := by
    ext v
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_preimage, LinearIsometryEquiv.apply_symm_apply]
      exact ⟨⟨_, ⟨hy.1.2, ψ.map_target hy.1.1⟩, rfl⟩, hτ0 y hy⟩
    · rintro ⟨⟨x, ⟨hx1, hx2⟩, hx⟩, hv⟩
      have e : X.areaPt p (ψ x) = x := ψ.left_inv hx2
      refine ⟨ψ x, ⟨⟨ψ.map_source hx2, by rw [mem_preimage, ψ.left_inv hx2]; exact hx1⟩, fun he => hv ?_⟩, ?_⟩
      · rw [mem_singleton_iff, ← hx, ← h0]
        exact congrArg φ (ψ.injOn hx2 (mem_extChartAt_source p) he)
      · rw [LinearIsometryEquiv.symm_apply_eq, ← hx, hτ, comp_apply, e]
  rw [e3]
  exact pIso.measurePreserving.setIntegral_preimage_emb pIso.toHomeomorph.measurableEmbedding G _

/-! ## 4. The angle at a point of a surface -/

open Classical in
/-- `angMap R ∘ φ`, extended by `0`. -/
def angAt (φ : OpenPartialHomeomorph X.S ℂ) (R : ℝ) (z : X.S) : ℂ := if z ∈ φ.source then angMap R (φ z) else 0

theorem angAt_of_mem {φ : OpenPartialHomeomorph X.S ℂ} {R : ℝ} {z : X.S} (hz : z ∈ φ.source) : angAt φ R z = angMap R (φ z) := if_pos hz

/-- The angle map vanishes off a disc. -/
theorem angAt_eq_zero {φ : OpenPartialHomeomorph X.S ℂ} {R : ℝ} (hR : 0 < R) {z : X.S} (hz : z ∉ φ.symm '' closedBall 0 (2 * R)) : angAt φ R z = 0 := by
  by_cases h : z ∈ φ.source
  · rw [angAt_of_mem h]
    exact angMap_eq_zero hR (le_of_lt (not_le.1 fun h' => hz ⟨φ z, mem_closedBall_zero_iff.2 h', φ.left_inv h⟩))
  · exact if_neg h

theorem isClosed_chartDisc {φ : OpenPartialHomeomorph X.S ℂ} {R : ℝ} (ht : closedBall (0 : ℂ) (2 * R) ⊆ φ.target) : IsClosed (φ.symm '' closedBall (0 : ℂ) (2 * R)) :=
  ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono ht)).isClosed

/-- The angle map is smooth off the point. -/
theorem contMDiffAt_angAt {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) {R : ℝ} (hR : 0 < R) (ht : closedBall (0 : ℂ) (2 * R) ⊆ φ.target) {p : X.S} (hp : p ∈ φ.source) (h0 : φ p = 0)
    {z : X.S} (hz : z ≠ p) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) 1 (angAt φ R) z := by
  by_cases h : z ∈ φ.source
  · have h1 : φ z ≠ 0 := fun h1 => hz (φ.injOn h hp (h1.trans h0.symm))
    refine (ContMDiffAt.comp z ((contDiffAt_angMap R h1).contMDiffAt.of_le (by simp)) ((hφ.smooth z h).of_le (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds h] with z' hz' using angAt_of_mem hz'
  · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have h1 : z ∉ φ.symm '' closedBall (0 : ℂ) (2 * R) := fun ⟨w, hw, he⟩ => h (he ▸ φ.map_target (ht hw))
    filter_upwards [(isClosed_chartDisc ht).isOpen_compl.mem_nhds h1] with z' hz' using angAt_eq_zero hR hz'

/-- `dx ∧ dy` vanishes on the image of a curve on the unit circle. -/
theorem angMap_om_eq_zero {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : w ≠ 0) (h : ‖w‖ < R) (a b : ℂ) : angPrim.om (angMap R w) (fderiv ℝ (angMap R) w a) (fderiv ℝ (angMap R) w b) = 0 := by
  have h1 : angCut R =ᶠ[𝓝 ‖w‖] fun _ => 1 := by filter_upwards [Iio_mem_nhds h] with r' hr' using angCut_one hR (le_of_lt hr')
  rw [alt_plane (fun a => angPrim.om_self _ _), angMap_density R hw, h1.deriv_eq, deriv_const, mul_zero, zero_div, mul_zero]

/-- **The integral of the angle map** on a surface: `-2π`, for all small `R`. -/
theorem surfaceIntegral_angle {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) {p : X.S} (hp : p ∈ φ.source) (h0 : φ p = 0) {R : ℝ} (hR : 0 < R) (ht : closedBall (0 : ℂ) (2 * R) ⊆ φ.target)
    (hs : φ.symm '' closedBall (0 : ℂ) (2 * R) ⊆ (extChartAt 𝓘(ℝ, E2) p).source) :
    SurfIntegrable X (X.areaHPull angPrim (angAt φ R)) ∧ X.surfaceIntegral (X.areaHPull angPrim (angAt φ R)) = -(2 * Real.pi) := by
  have hself : ∀ x a, X.areaHPull angPrim (angAt φ R) x a a = 0 := fun x a => angPrim.om_self (angAt φ R x) _
  have hK := isClosed_chartDisc (X := X) ht
  have hK0 : ∀ z ∉ φ.symm '' closedBall (0 : ℂ) (2 * R), X.areaHPull angPrim (angAt φ R) z = 0 := fun z hz => by
    have h1 : angAt φ R =ᶠ[𝓝 z] fun _ => 0 := by filter_upwards [hK.isOpen_compl.mem_nhds hz] with z' hz' using angAt_eq_zero hR hz'
    rw [NodalSurface.areaHPull_congr angPrim h1]
    ext a b
    have h2 : X.areaMD (fun _ => (0 : ℂ)) z = 0 := mfderiv_const
    simp [NodalSurface.areaHPull, h2]
  -- near `p` the form vanishes
  have hnear : ∀ᶠ z in 𝓝[≠] p, X.areaHPull angPrim (angAt φ R) z = 0 := by
    have h1 : ∀ᶠ z in 𝓝 p, z ∈ φ.source ∧ ‖φ z‖ < R := (φ.open_source.eventually_mem hp).and ((φ.continuousAt hp).norm.eventually_lt_const (show ‖φ p‖ < R by rw [h0, norm_zero]; exact hR))
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hzp
    have h2 : φ z ≠ 0 := fun h2 => hzp (φ.injOn hz.1 hp (h2.trans h0.symm))
    have h3 : angAt φ R =ᶠ[𝓝 z] angMap R ∘ φ := by filter_upwards [φ.open_source.mem_nhds hz.1] with z' hz' using angAt_of_mem hz'
    rw [NodalSurface.areaHPull_congr angPrim h3]
    have h4 : X.areaMD (angMap R ∘ φ) z = (fderiv ℝ (angMap R) (φ z)).comp (X.areaMD φ z) := by
      have h5 := HasMFDerivAt.comp z ((contDiffAt_angMap R h2).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt ((hφ.smooth z hz.1).mdifferentiableAt (by simp)).hasMFDerivAt
      exact h5.mfderiv
    ext a b
    simp only [NodalSurface.areaHPull, ContinuousLinearMap.bilinearComp_apply]
    rw [h4]
    exact angMap_om_eq_zero hR h2 hz.2 _ _
  have hi : SurfIntegrable X (X.areaHPull angPrim (angAt φ R)) := surfIntegrable_of_density_le hself fun x => by
    by_cases hx : x = p
    · subst hx
      have h1 : Tendsto (X.areaPt x) (𝓝[≠] (extChartAt 𝓘(ℝ, E2) x x)) (𝓝[≠] x) := by
        have hm := mem_extChartAt_target (I := 𝓘(ℝ, E2)) x
        have h2 := (NodalSurface.continuousAt_areaPt (X := X) hm).tendsto
        rw [show X.areaPt x (extChartAt 𝓘(ℝ, E2) x x) = x from extChartAt_to_inv x] at h2
        refine tendsto_nhdsWithin_iff.2 ⟨h2.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x)] with y hy hyt he
        refine hy ?_
        rw [mem_singleton_iff, ← (extChartAt 𝓘(ℝ, E2) x).right_inv hyt]
        exact congrArg _ he
      have h3 : ∀ᶠ y in 𝓝[≠] (extChartAt 𝓘(ℝ, E2) x x), X.areaDens x (X.areaHPull angPrim (angAt φ R)) y = 0 := by
        filter_upwards [h1.eventually hnear] with y hy
        simp [NodalSurface.areaDens, hy]
      have h4 : ∀ᶠ y in 𝓝[≠] (extChartAt 𝓘(ℝ, E2) x x), ∀ᶠ y' in 𝓝 y, X.areaDens x (X.areaHPull angPrim (angAt φ R)) y' = 0 := by
        filter_upwards [eventually_eventually_nhdsWithin.2 h3, self_mem_nhdsWithin] with y hy hy0
        rwa [isOpen_compl_singleton.nhdsWithin_eq hy0] at hy
      refine ⟨1, 0, one_pos, le_rfl, h4.mono fun y hy => ⟨continuousAt_const.congr (hy.mono fun _ h => h.symm), by rw [hy.self_of_nhds]; simp⟩⟩
    · exact densBd_hpull_of_contMDiffAt (contMDiffAt_angAt hφ hR ht hp h0 hx)
  refine ⟨hi, ?_⟩
  rw [surfaceIntegral_eq_chart hφ hp h0 (F := angMap R) (fun z hz => angAt_of_mem hz) (fun w _ hw => (contDiffAt_angMap R hw).differentiableAt (by simp)) hi hK
    (by rintro _ ⟨w, hw, rfl⟩; exact φ.map_target (ht hw)) hs hK0, ← integral_angMap hR]
  have h1 : closedBall (0 : ℂ) (2 * R) ⊆ φ '' (φ.source ∩ (extChartAt 𝓘(ℝ, E2) p).source) := fun w hw => ⟨φ.symm w, ⟨φ.map_target (ht hw), hs ⟨w, hw, rfl⟩⟩, φ.right_inv (ht hw)⟩
  rw [setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton _))]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
  have h2 : 2 * R < ‖w‖ := not_le.1 fun h => hw (h1 (mem_closedBall_zero_iff.2 h))
  have h3 : angMap R =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h2] with w' hw' using angMap_eq_zero hR (le_of_lt hw')
  rw [h3.fderiv_eq]
  simp

end Chart

end SFT
