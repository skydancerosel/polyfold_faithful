import GWMemoir.Gluing
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The gluing parameter one length further

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the exponential
gluing profile `φ(r) = e^{1/r} - e` and the gluing parameters `R = φ(|a|)`, `ϑ`, p. 43).

At the self-node the readings of the uniformizer are the atlas readings one unit deeper on each
side (`GWMemoir.GwIsoFullLen`), so the gluing of `Ψ` at the parameter `a` has length
`φ(|a|) + 2` in the atlas.  This file gives the parameter `ρ(a)` with the same twist and with
`φ(|ρ(a)|) = φ(|a|) + 2`:
`ρ(a) = a / (1 + |a| log(1 + 2 e^{-1/|a|}))`, `ρ(0) = 0`, so that
`e^{1/|ρ(a)|} = e^{1/|a|} + 2`.  The point is that `ρ` is `C^∞` on `ℂ`, also at `a = 0`, where
`t ↦ e^{-1/√t}` is flat.

* `gwIsoLen_N`: `t ↦ e^{-1/√t}` (`0` for `t ≤ 0`); `gwIsoLen_contDiff_polyN`: `p(t^{-1/2}) N(t)`
  is `C^∞` for every polynomial `p`, as for `expNegInvGlue` in Mathlib.
* `gwIsoLen_M`: `√t N(t)`, `C^∞`; `gwIsoLen_ell`: `w ↦ log(1 + 2w)/w`, `C^∞` on `[0, ∞)`
  (analytic at `0` through `dslope`).
* `gwIsoLen_K`: `√t log(1 + 2 N(t)) = M(t) ℓ(N(t))`, `C^∞` and `≥ 0`.
* **`gwIsoLen_rho`**, **`gwIsoLen_rho_contDiff`**: `ρ(a) = (1 + K(|a|²))⁻¹ a`, `C^∞`.
* **`gwIsoLen_glLength`**, **`gwIsoLen_glTwist`**: for `a ≠ 0`,
  `φ(|ρ(a)|) = φ(|a|) + 2` and `ρ(a)` has the twist of `a`; `|ρ(a)| ≤ |a|`.
-/

open Polynomial Real Filter Set Function Topology
open scoped ContDiff

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The flat function `e^{-1/√t}` -/

section Flat

/-- `t ↦ e^{-1/√t}` for `t > 0`, and `0` for `t ≤ 0`. -/
def gwIsoLen_N (t : ℝ) : ℝ := if t ≤ 0 then 0 else exp (-(√t)⁻¹)

lemma gwIsoLen_N_nonpos {t : ℝ} (ht : t ≤ 0) : gwIsoLen_N t = 0 := by
  simp [gwIsoLen_N, ht]

lemma gwIsoLen_N_pos {t : ℝ} (ht : 0 < t) : gwIsoLen_N t = exp (-(√t)⁻¹) := by
  simp [gwIsoLen_N, not_le.2 ht]

lemma gwIsoLen_N_nonneg (t : ℝ) : 0 ≤ gwIsoLen_N t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [gwIsoLen_N_nonpos ht]
  · rw [gwIsoLen_N_pos ht]; exact (exp_pos _).le

lemma gwIsoLen_N_lt_one (t : ℝ) : gwIsoLen_N t < 1 := by
  rcases le_or_gt t 0 with ht | ht
  · rw [gwIsoLen_N_nonpos ht]; norm_num
  · rw [gwIsoLen_N_pos ht, Real.exp_lt_one_iff, neg_lt_zero]
    exact inv_pos.2 (Real.sqrt_pos.2 ht)

lemma gwIsoLen_tendsto_s : Tendsto (fun t : ℝ => (√t)⁻¹) (𝓝[>] 0) atTop := by
  have h : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := Real.continuous_sqrt.tendsto 0
      rw [Real.sqrt_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using Real.sqrt_pos.2 ht
  exact tendsto_inv_nhdsGT_zero.comp h

/-- `p(t^{-1/2}) e^{-1/√t} → 0` as `t → 0`. -/
theorem gwIsoLen_tendsto_poly (p : ℝ[X]) :
    Tendsto (fun t ↦ p.eval (√t)⁻¹ * gwIsoLen_N t) (𝓝 0) (𝓝 0) := by
  simp only [gwIsoLen_N, mul_ite, mul_zero]
  refine tendsto_const_nhds.if ?_
  simp only [not_le]
  have : Tendsto (fun t ↦ p.eval (√t)⁻¹ / exp (√t)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    p.tendsto_div_exp_atTop.comp gwIsoLen_tendsto_s
  refine this.congr' <| mem_of_superset self_mem_nhdsWithin fun x _ ↦ ?_
  simp [exp_neg, div_eq_mul_inv]

lemma gwIsoLen_hasDerivAt_s {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (√t)⁻¹) (-(1 / 2) * ((√t)⁻¹) ^ 3) t := by
  have hs : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have := (Real.hasDerivAt_sqrt ht.ne').inv hs
  refine this.congr_deriv ?_
  ring

/-- The derivative of `p(t^{-1/2}) N(t)` is `q(t^{-1/2}) N(t)`, `q = ½ X³ (p - p')`. -/
def gwIsoLen_dpoly (p : ℝ[X]) : ℝ[X] := C (1 / 2) * X ^ 3 * (p - derivative p)

theorem gwIsoLen_hasDerivAt_polyN (p : ℝ[X]) (t : ℝ) :
    HasDerivAt (fun t ↦ p.eval (√t)⁻¹ * gwIsoLen_N t)
      ((gwIsoLen_dpoly p).eval (√t)⁻¹ * gwIsoLen_N t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [gwIsoLen_N_nonpos ht.le, mul_zero]
    refine (hasDerivAt_const _ 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with y hy
    rw [gwIsoLen_N_nonpos hy.le, mul_zero]
  · rw [gwIsoLen_N_nonpos le_rfl, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine ((gwIsoLen_tendsto_poly (p * X ^ 2)).mono_left inf_le_left).congr fun x ↦ ?_
    rw [slope_def_field, gwIsoLen_N_nonpos le_rfl, mul_zero, sub_zero, sub_zero]
    rcases le_or_gt x 0 with hx | hx
    · rw [gwIsoLen_N_nonpos hx]; simp
    · have e : ((√x)⁻¹) ^ 2 = x⁻¹ := by rw [inv_pow, Real.sq_sqrt hx.le]
      rw [eval_mul, eval_pow, eval_X, e]
      field_simp
  · have hs := gwIsoLen_hasDerivAt_s ht
    have ho : HasDerivAt (fun y : ℝ => p.eval y * exp (-y))
        ((derivative p).eval (√t)⁻¹ * exp (-(√t)⁻¹) +
          p.eval (√t)⁻¹ * (exp (-(√t)⁻¹) * -1)) (√t)⁻¹ :=
      (p.hasDerivAt _).mul (hasDerivAt_neg _).exp
    have hc := ho.comp t hs
    refine (hc.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds ht] with y hy
      simp only [Function.comp, gwIsoLen_N_pos hy]
    · rw [gwIsoLen_N_pos ht, gwIsoLen_dpoly]
      simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub]
      ring

theorem gwIsoLen_differentiable_polyN (p : ℝ[X]) :
    Differentiable ℝ (fun t ↦ p.eval (√t)⁻¹ * gwIsoLen_N t) := fun t ↦
  (gwIsoLen_hasDerivAt_polyN p t).differentiableAt

/-- **`p(t^{-1/2}) e^{-1/√t}` is `C^∞`** on `ℝ`, for every polynomial `p`. -/
theorem gwIsoLen_contDiff_polyN {n : ℕ∞} (p : ℝ[X]) :
    ContDiff ℝ n (fun t ↦ p.eval (√t)⁻¹ * gwIsoLen_N t) := by
  apply contDiff_all_iff_nat.2 (fun m => ?_) n
  induction m generalizing p with
  | zero => exact contDiff_zero.2 (gwIsoLen_differentiable_polyN p).continuous
  | succ m ihm =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨gwIsoLen_differentiable_polyN _, by simp, ?_⟩
    convert! ihm (gwIsoLen_dpoly p) using 2
    exact (gwIsoLen_hasDerivAt_polyN p _).deriv

/-- **`t ↦ e^{-1/√t}` is `C^∞`.** -/
theorem gwIsoLen_N_contDiff {n : ℕ∞} : ContDiff ℝ n gwIsoLen_N := by
  simpa using gwIsoLen_contDiff_polyN (n := n) 1

/-- The derivative of `√t e^{-1/√t}` is `q(t^{-1/2}) N(t)`, `q = ½ (X + X²)`. -/
def gwIsoLen_dM : ℝ[X] := C (1 / 2) * (X + X ^ 2)

/-- `√t e^{-1/√t}`. -/
def gwIsoLen_M (t : ℝ) : ℝ := √t * gwIsoLen_N t

theorem gwIsoLen_hasDerivAt_M (t : ℝ) :
    HasDerivAt gwIsoLen_M (gwIsoLen_dM.eval (√t)⁻¹ * gwIsoLen_N t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [gwIsoLen_N_nonpos ht.le, mul_zero]
    refine (hasDerivAt_const _ 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with y hy
    rw [gwIsoLen_M, gwIsoLen_N_nonpos hy.le, mul_zero]
  · rw [gwIsoLen_N_nonpos le_rfl, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine ((gwIsoLen_tendsto_poly X).mono_left inf_le_left).congr fun x ↦ ?_
    rw [slope_def_field, gwIsoLen_M, gwIsoLen_M, gwIsoLen_N_nonpos le_rfl, mul_zero, sub_zero,
      sub_zero]
    rcases le_or_gt x 0 with hx | hx
    · rw [gwIsoLen_N_nonpos hx]; simp
    · rw [eval_X, mul_div_right_comm, Real.sqrt_div_self', one_div]
  · have hs : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
    have h : HasDerivAt (fun y => √y * ((1 : ℝ[X]).eval (√y)⁻¹ * gwIsoLen_N y)) _ t :=
      (Real.hasDerivAt_sqrt ht.ne').mul (gwIsoLen_hasDerivAt_polyN 1 t)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · simp [gwIsoLen_M]
    simp only [gwIsoLen_dpoly, gwIsoLen_dM, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one,
      derivative_one, eval_zero, eval_add]
    field_simp
    ring

/-- **`t ↦ √t e^{-1/√t}` is `C^∞`.** -/
theorem gwIsoLen_M_contDiff : ContDiff ℝ ∞ gwIsoLen_M := by
  refine contDiff_infty_iff_deriv.2 ⟨fun t => (gwIsoLen_hasDerivAt_M t).differentiableAt, ?_⟩
  have e : deriv gwIsoLen_M =
      fun t => gwIsoLen_dM.eval (√t)⁻¹ * gwIsoLen_N t := by
    funext t; exact (gwIsoLen_hasDerivAt_M t).deriv
  rw [e]
  exact gwIsoLen_contDiff_polyN _

lemma gwIsoLen_M_nonneg (t : ℝ) : 0 ≤ gwIsoLen_M t :=
  mul_nonneg (Real.sqrt_nonneg t) (gwIsoLen_N_nonneg t)

end Flat

/-! ## 2. `w ↦ log(1 + 2w)/w` -/

section Ell

/-- `w ↦ log(1 + 2w)/w`, with the value `2` at `w = 0`. -/
def gwIsoLen_ell : ℝ → ℝ := dslope (fun w : ℝ => Real.log (1 + 2 * w)) 0

lemma gwIsoLen_ell_of_ne {w : ℝ} (hw : w ≠ 0) :
    gwIsoLen_ell w = Real.log (1 + 2 * w) / w := by
  rw [gwIsoLen_ell, dslope_of_ne _ hw, slope_def_field]
  simp

lemma gwIsoLen_ell_contDiffAt {w : ℝ} (hw : 0 ≤ w) : ContDiffAt ℝ ∞ gwIsoLen_ell w := by
  rcases hw.eq_or_lt with rfl | hw
  · set f : ℝ → ℝ := fun w => 1 + 2 * w with hf
    have h1 : AnalyticAt ℝ Real.log (f 0) := analyticAt_log (by simp [hf])
    have h2 : AnalyticAt ℝ f 0 := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    have h3 : AnalyticAt ℝ (Real.log ∘ f) 0 := h1.comp h2
    obtain ⟨p, hp⟩ := h3
    change ContDiffAt ℝ ∞ (dslope (Real.log ∘ f) 0) 0
    exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
  · have hev : (fun w : ℝ => Real.log (1 + 2 * w) / w) =ᶠ[𝓝 w] gwIsoLen_ell := by
      filter_upwards [lt_mem_nhds hw] with y hy
      rw [gwIsoLen_ell_of_ne hy.ne']
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev.symm
    have hl : ContDiffAt ℝ ∞ (fun w : ℝ => Real.log (1 + 2 * w)) w :=
      (Real.contDiffAt_log.2 (by positivity)).comp w
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
    exact hl.div contDiffAt_id hw.ne'

end Ell

/-! ## 3. The parameter `ρ(a)` -/

section Rho

/-- `K(t) = √t log(1 + 2 e^{-1/√t})` (`0` for `t ≤ 0`), as `M(t) ℓ(N(t))`. -/
def gwIsoLen_K (t : ℝ) : ℝ := gwIsoLen_M t * gwIsoLen_ell (gwIsoLen_N t)

theorem gwIsoLen_K_contDiff : ContDiff ℝ ∞ gwIsoLen_K :=
  contDiff_iff_contDiffAt.2 fun t => gwIsoLen_M_contDiff.contDiffAt.mul
    ((gwIsoLen_ell_contDiffAt (gwIsoLen_N_nonneg t)).comp t gwIsoLen_N_contDiff.contDiffAt)

lemma gwIsoLen_K_pos_eq {t : ℝ} (ht : 0 < t) :
    gwIsoLen_K t = √t * Real.log (1 + 2 * exp (-(√t)⁻¹)) := by
  have hN : gwIsoLen_N t ≠ 0 := by rw [gwIsoLen_N_pos ht]; exact (exp_pos _).ne'
  rw [gwIsoLen_K, gwIsoLen_M, gwIsoLen_ell_of_ne hN]
  field_simp
  rw [gwIsoLen_N_pos ht, one_div, mul_comm]

lemma gwIsoLen_K_nonneg (t : ℝ) : 0 ≤ gwIsoLen_K t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [gwIsoLen_K, gwIsoLen_M, gwIsoLen_N_nonpos ht, mul_zero, zero_mul]
  · rw [gwIsoLen_K_pos_eq ht]
    refine mul_nonneg (Real.sqrt_nonneg t) (Real.log_nonneg ?_)
    have := (exp_pos (-(√t)⁻¹)).le
    linarith

/-- The scale `(1 + K(t))⁻¹ ∈ (0, 1]`. -/
def gwIsoLen_m (t : ℝ) : ℝ := (1 + gwIsoLen_K t)⁻¹

lemma gwIsoLen_m_pos (t : ℝ) : 0 < gwIsoLen_m t :=
  inv_pos.2 (by linarith [gwIsoLen_K_nonneg t])

lemma gwIsoLen_m_le_one (t : ℝ) : gwIsoLen_m t ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [gwIsoLen_K_nonneg t])

theorem gwIsoLen_m_contDiff : ContDiff ℝ ∞ gwIsoLen_m :=
  (contDiff_const.add gwIsoLen_K_contDiff).inv fun t => by linarith [gwIsoLen_K_nonneg t]

/-- **The parameter one length further**: `ρ(a) = a / (1 + |a| log(1 + 2 e^{-1/|a|}))`. -/
def gwIsoLen_rho (a : ℂ) : ℂ := gwIsoLen_m (‖a‖ ^ 2) • a

/-- **`ρ` is `C^∞` on `ℂ`.** -/
theorem gwIsoLen_rho_contDiff : ContDiff ℝ ∞ gwIsoLen_rho :=
  (gwIsoLen_m_contDiff.comp (contDiff_norm_sq ℝ)).smul contDiff_id

@[simp] lemma gwIsoLen_rho_zero : gwIsoLen_rho 0 = 0 := by simp [gwIsoLen_rho]

lemma gwIsoLen_norm_rho (a : ℂ) : ‖gwIsoLen_rho a‖ = gwIsoLen_m (‖a‖ ^ 2) * ‖a‖ := by
  rw [gwIsoLen_rho, norm_smul, Real.norm_of_nonneg (gwIsoLen_m_pos _).le]

lemma gwIsoLen_norm_rho_le (a : ℂ) : ‖gwIsoLen_rho a‖ ≤ ‖a‖ := by
  rw [gwIsoLen_norm_rho]
  exact mul_le_of_le_one_left (norm_nonneg _) (gwIsoLen_m_le_one _)

lemma gwIsoLen_rho_ne {a : ℂ} (ha : a ≠ 0) : gwIsoLen_rho a ≠ 0 :=
  smul_ne_zero (gwIsoLen_m_pos _).ne' ha

lemma gwIsoLen_rho_eq_zero_iff {a : ℂ} : gwIsoLen_rho a = 0 ↔ a = 0 :=
  ⟨fun h => by_contra fun ha => gwIsoLen_rho_ne ha h, fun h => by rw [h, gwIsoLen_rho_zero]⟩

/-- `1/|ρ(a)| = 1/|a| + log(1 + 2 e^{-1/|a|})`. -/
lemma gwIsoLen_inv_norm_rho {a : ℂ} (ha : a ≠ 0) :
    ‖gwIsoLen_rho a‖⁻¹ = ‖a‖⁻¹ + Real.log (1 + 2 * exp (-‖a‖⁻¹)) := by
  have hr : 0 < ‖a‖ := norm_pos_iff.2 ha
  have ht : 0 < ‖a‖ ^ 2 := by positivity
  rw [gwIsoLen_norm_rho, gwIsoLen_m, gwIsoLen_K_pos_eq ht, Real.sqrt_sq hr.le]
  field_simp

/-- **`φ(|ρ(a)|) = φ(|a|) + 2`** for `a ≠ 0`. -/
theorem gwIsoLen_glLength {a : ℂ} (ha : a ≠ 0) :
    glLength (gwIsoLen_rho a) = glLength a + 2 := by
  have hpos : 0 < 1 + 2 * exp (-‖a‖⁻¹) := by positivity
  simp only [glLength, expProfile]
  rw [gwIsoLen_inv_norm_rho ha, exp_add, exp_log hpos, mul_add, mul_one, mul_left_comm,
    ← exp_add, add_neg_cancel, exp_zero]
  ring

/-- **`ρ(a)` has the twist of `a`.** -/
theorem gwIsoLen_glTwist (a : ℂ) : glTwist (gwIsoLen_rho a) = glTwist a := by
  simp only [glTwist, gwIsoLen_rho, Complex.real_smul, Complex.arg_real_mul a (gwIsoLen_m_pos _)]

/-- `0 < |ρ(a)| < 1/2` for `0 < |a| < 1/2`. -/
lemma gwIsoLen_rho_small {a : ℂ} (h : a ≠ 0 ∧ ‖a‖ < 1 / 2) :
    gwIsoLen_rho a ≠ 0 ∧ ‖gwIsoLen_rho a‖ < 1 / 2 :=
  ⟨gwIsoLen_rho_ne h.1, (gwIsoLen_norm_rho_le a).trans_lt h.2⟩

end Rho

end GWMemoir
