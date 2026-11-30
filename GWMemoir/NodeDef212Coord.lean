import GWMemoir.NodeSaSphere

/-!
# The cross-ratio coordinate of the nodal family `a ↦ α_a`

For the family `a ↦ α_a` at the node of `twoSpheres` (Memoir pp. 13, 20, 63;
`nodeSa_family`), the glued surface `S_a`, `0 < |a| < 1/2`, is the Riemann sphere with the marked
points `e₀, -e₂, e₂, χ⁻¹(κ(c(a)))` (`nodeSa_Psi_marked`), where

* `c(a) = e^{-2π(R + 2)} a/|a|`, `R = φ(|a|) = e^{1/|a|} - e`, is the gluing constant
  (`nodeSa_c_eq`), and
* `κ(c) = -2ic/(1 - c²)` is the cross-ratio of the four points `1, i, c, -ic` (`nodeSa_kappa`).

This file shows that the coordinate `q(a) = κ(c(a))`, extended by `q(0) = 0`, is an open embedding
of the disc `B_{1/2}` into `ℂ \ {1}`.  The two steps are:

* `a ↦ c(a)` (extended by `0` at `a = 0`) is a homeomorphism of `B_{1/2}` onto the disc `B_{r₀}`,
  `r₀ = e^{-2π(e² - e + 2)}`, with the explicit inverse
  `w ↦ τ(|w|) w/|w|`, `τ(ρ) = 1/log(e - 2 - log ρ/(2π))` (`nodeDef212_ccH`);
* `κ` is holomorphic and injective on `B_{r₀}`, hence an open embedding there by the open mapping
  theorem (`nodeDef212_kapB_isOpenEmbedding`).

The coordinate is used in `NodeDef212` for the first two conditions of Definition 2.12.
-/

open scoped Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The radial profile and its inverse -/

/-- The radial profile `ρ(r) = e^{-2π(e^{1/r} - e + 2)}`: `|c(a)| = ρ(|a|)`. -/
def nodeDef212_rho (r : ℝ) : ℝ := Real.exp (-2 * Real.pi * (Real.exp r⁻¹ - Real.exp 1 + 2))

/-- Its inverse `τ(ρ) = 1/log(e - 2 - log ρ/(2π))`. -/
def nodeDef212_tau (ρ : ℝ) : ℝ :=
  (Real.log (Real.exp 1 - 2 - Real.log ρ / (2 * Real.pi)))⁻¹

/-- The radius `r₀ = ρ(1/2) = e^{-2π(e² - e + 2)}` of the disc `c(B_{1/2})`. -/
def nodeDef212_r0 : ℝ := nodeDef212_rho (1 / 2)

lemma nodeDef212_rho_pos (r : ℝ) : 0 < nodeDef212_rho r := Real.exp_pos _

lemma nodeDef212_r0_pos : 0 < nodeDef212_r0 := nodeDef212_rho_pos _

lemma nodeDef212_log_rho (r : ℝ) :
    Real.log (nodeDef212_rho r) = -2 * Real.pi * (Real.exp r⁻¹ - Real.exp 1 + 2) :=
  Real.log_exp _

lemma nodeDef212_log_r0 :
    Real.log nodeDef212_r0 = -2 * Real.pi * (Real.exp 2 - Real.exp 1 + 2) := by
  rw [nodeDef212_r0, nodeDef212_log_rho]; norm_num

lemma nodeDef212_tau_rho (r : ℝ) : nodeDef212_tau (nodeDef212_rho r) = r := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h : Real.log (nodeDef212_rho r) / (2 * Real.pi) = -(Real.exp r⁻¹ - Real.exp 1 + 2) := by
    rw [nodeDef212_log_rho, div_eq_iff hpi]; ring
  rw [nodeDef212_tau, h, show Real.exp 1 - 2 - -(Real.exp r⁻¹ - Real.exp 1 + 2) =
    Real.exp r⁻¹ by ring, Real.log_exp, inv_inv]

lemma nodeDef212_rho_lt {r : ℝ} (hr : 0 < r) (h : r < 1 / 2) :
    nodeDef212_rho r < nodeDef212_r0 := by
  rw [nodeDef212_r0, nodeDef212_rho, nodeDef212_rho, Real.exp_lt_exp]
  have h1 : (1 / 2 : ℝ)⁻¹ < r⁻¹ := inv_strictAnti₀ hr h
  have h2 := Real.exp_lt_exp.2 h1
  nlinarith [Real.pi_pos]

/-- The argument `A(ρ) = e - 2 - log ρ/(2π)` of the logarithm in `τ` exceeds `e²` on
`0 < ρ < r₀`. -/
lemma nodeDef212_arg_gt {ρ : ℝ} (hρ : 0 < ρ) (h : ρ < nodeDef212_r0) :
    Real.exp 2 < Real.exp 1 - 2 - Real.log ρ / (2 * Real.pi) := by
  have hl := Real.log_lt_log hρ h
  rw [nodeDef212_log_r0] at hl
  have hpi : 0 < 2 * Real.pi := by positivity
  have : Real.log ρ / (2 * Real.pi) < -(Real.exp 2 - Real.exp 1 + 2) := by
    rw [div_lt_iff₀ hpi]; linarith
  linarith

lemma nodeDef212_log_arg_gt {ρ : ℝ} (hρ : 0 < ρ) (h : ρ < nodeDef212_r0) :
    2 < Real.log (Real.exp 1 - 2 - Real.log ρ / (2 * Real.pi)) := by
  have h1 := nodeDef212_arg_gt hρ h
  calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
    _ < _ := Real.log_lt_log (Real.exp_pos 2) h1

lemma nodeDef212_tau_pos {ρ : ℝ} (hρ : 0 < ρ) (h : ρ < nodeDef212_r0) : 0 < nodeDef212_tau ρ :=
  inv_pos.2 (by linarith [nodeDef212_log_arg_gt hρ h])

lemma nodeDef212_tau_lt {ρ : ℝ} (hρ : 0 < ρ) (h : ρ < nodeDef212_r0) :
    nodeDef212_tau ρ < 1 / 2 := by
  have h2 := nodeDef212_log_arg_gt hρ h
  rw [nodeDef212_tau, one_div]
  exact inv_strictAnti₀ (by norm_num) h2

lemma nodeDef212_rho_tau {ρ : ℝ} (hρ : 0 < ρ) (h : ρ < nodeDef212_r0) :
    nodeDef212_rho (nodeDef212_tau ρ) = ρ := by
  have hA := nodeDef212_arg_gt hρ h
  have hA0 : 0 < Real.exp 1 - 2 - Real.log ρ / (2 * Real.pi) := lt_trans (Real.exp_pos 2) hA
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [nodeDef212_rho, nodeDef212_tau, inv_inv, Real.exp_log hA0]
  rw [show -2 * Real.pi * (Real.exp 1 - 2 - Real.log ρ / (2 * Real.pi) - Real.exp 1 + 2) =
    Real.log ρ by field_simp; ring]
  exact Real.exp_log hρ

lemma nodeDef212_r0_lt : nodeDef212_r0 < 1 / 4 := by
  rw [nodeDef212_r0, nodeDef212_rho]
  have he : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.2 (by norm_num)
  have hy : 4 < 2 * Real.pi * (Real.exp ((1 / 2 : ℝ)⁻¹) - Real.exp 1 + 2) := by
    norm_num; nlinarith [Real.pi_gt_three]
  have h1 := Real.add_one_le_exp (2 * Real.pi * (Real.exp ((1 / 2 : ℝ)⁻¹) - Real.exp 1 + 2))
  rw [show -2 * Real.pi * (Real.exp ((1 / 2 : ℝ)⁻¹) - Real.exp 1 + 2) =
    -(2 * Real.pi * (Real.exp ((1 / 2 : ℝ)⁻¹) - Real.exp 1 + 2)) by ring, Real.exp_neg,
    inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-! ## 2. The gluing constant extended by `0`, and its inverse -/

/-- **The gluing constant extended to the node**: `c(a)` for `a ≠ 0` and `0` at `a = 0` (the
node `zw = 0`). -/
def nodeDef212_cc (a : ℂ) : ℂ := if a = 0 then 0 else nodeSa_c a

/-- The inverse `w ↦ τ(|w|) w/|w|` (and `0 ↦ 0`). -/
def nodeDef212_ccInv (w : ℂ) : ℂ :=
  if w = 0 then 0 else (nodeDef212_tau ‖w‖ : ℂ) * (w / (‖w‖ : ℂ))

lemma nodeDef212_cc_zero : nodeDef212_cc 0 = 0 := if_pos rfl

lemma nodeDef212_cc_of_ne {a : ℂ} (ha : a ≠ 0) : nodeDef212_cc a = nodeSa_c a := if_neg ha

lemma nodeDef212_cc_eq {a : ℂ} (ha : a ≠ 0) :
    nodeDef212_cc a = (nodeDef212_rho ‖a‖ : ℂ) * (a / (‖a‖ : ℂ)) := by
  rw [nodeDef212_cc_of_ne ha, nodeSa_c_eq ha]
  rfl

lemma nodeDef212_norm_unit {a : ℂ} (ha : a ≠ 0) : ‖a / (‖a‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    div_self (norm_ne_zero_iff.2 ha)]

lemma nodeDef212_norm_smul_unit {t : ℝ} (ht : 0 < t) {a : ℂ} (ha : a ≠ 0) :
    ‖(t : ℂ) * (a / (‖a‖ : ℂ))‖ = t := by
  rw [norm_mul, nodeDef212_norm_unit ha, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht]

lemma nodeDef212_smul_unit_ne {t : ℝ} (ht : 0 < t) {a : ℂ} (ha : a ≠ 0) :
    (t : ℂ) * (a / (‖a‖ : ℂ)) ≠ 0 := by
  intro h
  have := nodeDef212_norm_smul_unit ht ha
  rw [h, norm_zero] at this
  exact ht.ne this

lemma nodeDef212_unit_smul_unit {t : ℝ} (ht : 0 < t) {a : ℂ} (ha : a ≠ 0) :
    (t : ℂ) * (a / (‖a‖ : ℂ)) / ((‖(t : ℂ) * (a / (‖a‖ : ℂ))‖ : ℝ) : ℂ) = a / (‖a‖ : ℂ) := by
  rw [nodeDef212_norm_smul_unit ht ha]
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp

lemma nodeDef212_norm_cc {a : ℂ} (ha : a ≠ 0) : ‖nodeDef212_cc a‖ = nodeDef212_rho ‖a‖ := by
  rw [nodeDef212_cc_eq ha, nodeDef212_norm_smul_unit (nodeDef212_rho_pos _) ha]

lemma nodeDef212_cc_ne_zero {a : ℂ} (ha : a ≠ 0) : nodeDef212_cc a ≠ 0 := by
  rw [nodeDef212_cc_eq ha]; exact nodeDef212_smul_unit_ne (nodeDef212_rho_pos _) ha

lemma nodeDef212_cc_eq_zero_iff {a : ℂ} : nodeDef212_cc a = 0 ↔ a = 0 :=
  ⟨fun h => by_contra fun ha => nodeDef212_cc_ne_zero ha h, fun h => h ▸ nodeDef212_cc_zero⟩

lemma nodeDef212_norm_cc_lt {a : ℂ} (ha : ‖a‖ < 1 / 2) : ‖nodeDef212_cc a‖ < nodeDef212_r0 := by
  by_cases h0 : a = 0
  · rw [h0, nodeDef212_cc_zero, norm_zero]; exact nodeDef212_r0_pos
  · rw [nodeDef212_norm_cc h0]
    exact nodeDef212_rho_lt (norm_pos_iff.2 h0) ha

lemma nodeDef212_ccInv_cc {a : ℂ} : nodeDef212_ccInv (nodeDef212_cc a) = a := by
  by_cases h0 : a = 0
  · rw [h0, nodeDef212_cc_zero, nodeDef212_ccInv, if_pos rfl]
  · have hρ := nodeDef212_rho_pos ‖a‖
    rw [nodeDef212_ccInv, if_neg (nodeDef212_cc_ne_zero h0), nodeDef212_cc_eq h0,
      nodeDef212_unit_smul_unit hρ h0, nodeDef212_norm_smul_unit hρ h0, nodeDef212_tau_rho]
    have : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 h0).ne'
    field_simp

lemma nodeDef212_cc_ccInv {w : ℂ} (hw : ‖w‖ < nodeDef212_r0) :
    nodeDef212_cc (nodeDef212_ccInv w) = w := by
  by_cases h0 : w = 0
  · rw [h0, nodeDef212_ccInv, if_pos rfl, nodeDef212_cc_zero]
  · have hρ := norm_pos_iff.2 h0
    have ht := nodeDef212_tau_pos hρ hw
    have hne := nodeDef212_smul_unit_ne ht h0
    rw [nodeDef212_ccInv, if_neg h0, nodeDef212_cc_eq hne,
      nodeDef212_unit_smul_unit ht h0, nodeDef212_norm_smul_unit ht h0,
      nodeDef212_rho_tau hρ hw]
    have : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    field_simp

lemma nodeDef212_norm_ccInv_lt {w : ℂ} (hw : ‖w‖ < nodeDef212_r0) :
    ‖nodeDef212_ccInv w‖ < 1 / 2 := by
  by_cases h0 : w = 0
  · rw [h0, nodeDef212_ccInv, if_pos rfl, norm_zero]; norm_num
  · have hρ := norm_pos_iff.2 h0
    rw [nodeDef212_ccInv, if_neg h0, nodeDef212_norm_smul_unit (nodeDef212_tau_pos hρ hw) h0]
    exact nodeDef212_tau_lt hρ hw

/-! ## 3. Continuity -/

lemma nodeDef212_tendsto_rho : Tendsto nodeDef212_rho (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => Real.exp r⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_exp_atTop.comp tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun r : ℝ => Real.exp r⁻¹ - Real.exp 1 + 2) (𝓝[>] 0) atTop := by
    have := tendsto_atTop_add_const_right _ (2 - Real.exp 1) h1
    refine this.congr fun r => ?_
    ring
  have h3 := h2.const_mul_atTop_of_neg (r := -2 * Real.pi) (by linarith [Real.pi_pos])
  exact Real.tendsto_exp_atBot.comp h3

lemma nodeDef212_tendsto_tau : Tendsto nodeDef212_tau (𝓝[>] 0) (𝓝 0) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 : Tendsto (fun ρ : ℝ => Real.log ρ / (2 * Real.pi)) (𝓝[>] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.atBot_div_const hpi
  have h2 : Tendsto (fun ρ : ℝ => Real.exp 1 - 2 - Real.log ρ / (2 * Real.pi)) (𝓝[>] 0)
      atTop := by
    have := tendsto_atTop_add_const_right _ (Real.exp 1 - 2) (tendsto_neg_atBot_atTop.comp h1)
    refine this.congr fun r => ?_
    simp only [comp_apply]; ring
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp h2)

lemma nodeDef212_continuousAt_rho {r : ℝ} (hr : r ≠ 0) : ContinuousAt nodeDef212_rho r := by
  unfold nodeDef212_rho
  have : ContinuousAt (fun r : ℝ => r⁻¹) r := continuousAt_inv₀ hr
  fun_prop

lemma nodeDef212_continuousAt_tau {ρ : ℝ} (hρ : 0 < ρ) (h : ρ < nodeDef212_r0) :
    ContinuousAt nodeDef212_tau ρ := by
  have hA := lt_trans (Real.exp_pos 2) (nodeDef212_arg_gt hρ h)
  have hl : Real.log (Real.exp 1 - 2 - Real.log ρ / (2 * Real.pi)) ≠ 0 := by
    linarith [nodeDef212_log_arg_gt hρ h]
  have h1 : ContinuousAt (fun x => Real.exp 1 - 2 - Real.log x / (2 * Real.pi)) ρ :=
    continuousAt_const.sub ((Real.continuousAt_log hρ.ne').div_const _)
  have h2 : ContinuousAt (fun x => Real.log (Real.exp 1 - 2 - Real.log x / (2 * Real.pi))) ρ :=
    ContinuousAt.comp (f := fun x => Real.exp 1 - 2 - Real.log x / (2 * Real.pi))
      (Real.continuousAt_log hA.ne') h1
  exact h2.inv₀ hl

/-- **`a ↦ c(a)` (with `c(0) = 0`) is continuous on `ℂ`**; at `a = 0`,
`|c(a)| = e^{-2π(e^{1/|a|} - e + 2)} → 0`. -/
theorem nodeDef212_continuous_cc : Continuous nodeDef212_cc := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  by_cases h0 : a = 0
  · subst h0
    refine continuousWithinAt_compl_self.1 ?_
    rw [ContinuousWithinAt, nodeDef212_cc_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine (nodeDef212_tendsto_rho.comp tendsto_norm_nhdsNE_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact (nodeDef212_norm_cc hb).symm
  · have he : nodeDef212_cc =ᶠ[𝓝 a] fun b => (nodeDef212_rho ‖b‖ : ℂ) * (b / (‖b‖ : ℂ)) := by
      filter_upwards [isOpen_ne.mem_nhds h0] with b hb
      exact nodeDef212_cc_eq hb
    refine ContinuousAt.congr ?_ he.symm
    have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 h0).ne'
    have h1 : ContinuousAt (fun b : ℂ => nodeDef212_rho ‖b‖) a :=
      (nodeDef212_continuousAt_rho (norm_ne_zero_iff.2 h0)).comp continuous_norm.continuousAt
    have h2 : ContinuousAt (fun b : ℂ => (‖b‖ : ℂ)) a :=
      (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    exact (Complex.continuous_ofReal.continuousAt.comp h1).mul
      (continuousAt_id.div h2 hn)

/-- **The inverse `w ↦ τ(|w|) w/|w|` is continuous on `B_{r₀}`**; at `w = 0`,
`τ(ρ) = 1/log(e - 2 - log ρ/(2π)) → 0`. -/
theorem nodeDef212_continuousAt_ccInv {w : ℂ} (hw : ‖w‖ < nodeDef212_r0) :
    ContinuousAt nodeDef212_ccInv w := by
  by_cases h0 : w = 0
  · subst h0
    refine continuousWithinAt_compl_self.1 ?_
    rw [ContinuousWithinAt, nodeDef212_ccInv, if_pos rfl, tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun b : ℂ => |nodeDef212_tau ‖b‖|) (𝓝[≠] 0) (𝓝 0) := by
      have := (nodeDef212_tendsto_tau.comp (tendsto_norm_nhdsNE_zero (E := ℂ))).abs
      rwa [abs_zero] at this
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [nodeDef212_ccInv, if_neg (show b ≠ 0 from hb), norm_mul, nodeDef212_norm_unit hb, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  · have hρ := norm_pos_iff.2 h0
    have he : nodeDef212_ccInv =ᶠ[𝓝 w]
        fun b => (nodeDef212_tau ‖b‖ : ℂ) * (b / (‖b‖ : ℂ)) := by
      filter_upwards [isOpen_ne.mem_nhds h0] with b hb
      rw [nodeDef212_ccInv, if_neg hb]
    refine ContinuousAt.congr ?_ he.symm
    have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have h1 : ContinuousAt (fun b : ℂ => nodeDef212_tau ‖b‖) w :=
      (nodeDef212_continuousAt_tau hρ hw).comp continuous_norm.continuousAt
    have h2 : ContinuousAt (fun b : ℂ => (‖b‖ : ℂ)) w :=
      (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    exact (Complex.continuous_ofReal.continuousAt.comp h1).mul
      (continuousAt_id.div h2 hn)

/-- **`a ↦ c(a)` is a homeomorphism of `B_{1/2}` onto `B_{r₀}`**, `r₀ = e^{-2π(e² - e + 2)}`, with
inverse `w ↦ τ(|w|) w/|w|`. -/
def nodeDef212_ccH : OpenPartialHomeomorph ℂ ℂ where
  toFun := nodeDef212_cc
  invFun := nodeDef212_ccInv
  source := ball 0 (1 / 2)
  target := ball 0 nodeDef212_r0
  map_source' _ ha := mem_ball_zero_iff.2 (nodeDef212_norm_cc_lt (mem_ball_zero_iff.1 ha))
  map_target' _ hw := mem_ball_zero_iff.2 (nodeDef212_norm_ccInv_lt (mem_ball_zero_iff.1 hw))
  left_inv' _ _ := nodeDef212_ccInv_cc
  right_inv' _ hw := nodeDef212_cc_ccInv (mem_ball_zero_iff.1 hw)
  open_source := isOpen_ball
  open_target := isOpen_ball
  continuousOn_toFun := nodeDef212_continuous_cc.continuousOn
  continuousOn_invFun _ hw :=
    (nodeDef212_continuousAt_ccInv (mem_ball_zero_iff.1 hw)).continuousWithinAt

lemma nodeDef212_ccH_apply (a : ℂ) : nodeDef212_ccH a = nodeDef212_cc a := rfl

/-- **`c(B_{1/2}) = B_{r₀}`.** -/
theorem nodeDef212_cc_image : nodeDef212_cc '' ball 0 (1 / 2) = ball 0 nodeDef212_r0 :=
  nodeDef212_ccH.image_source_eq_target

/-! ## 4. The cross-ratio on `B_{r₀}` -/

lemma nodeDef212_kappa_zero : nodeSa_kappa 0 = 0 := by simp [nodeSa_kappa]

/-- `κ` is holomorphic on the unit disc. -/
lemma nodeDef212_analyticOnNhd_kappa :
    AnalyticOnNhd ℂ nodeSa_kappa (ball 0 nodeDef212_r0) := by
  refine DifferentiableOn.analyticOnNhd (fun c hc => ?_) isOpen_ball
  have hc1 : ‖c‖ < 1 := by
    linarith [mem_ball_zero_iff.1 hc, nodeDef212_r0_lt]
  have hne := nodeSa_one_sub_sq_ne hc1
  have h1 : DifferentiableAt ℂ (fun c : ℂ => -2 * Complex.I * c) c := by fun_prop
  have h2 : DifferentiableAt ℂ (fun c : ℂ => 1 - c ^ 2) c := by fun_prop
  exact (h1.div h2 hne).differentiableWithinAt

/-- `κ` restricted to `B_{r₀}`. -/
def nodeDef212_kapB (c : ball (0 : ℂ) nodeDef212_r0) : ℂ := nodeSa_kappa c

lemma nodeDef212_norm_lt_one (c : ball (0 : ℂ) nodeDef212_r0) : ‖(c : ℂ)‖ < 1 := by
  linarith [mem_ball_zero_iff.1 c.2, nodeDef212_r0_lt]

/-- **`κ` is an open embedding of `B_{r₀}` into `ℂ`** (injective, `nodeSa_kappa_injOn`;
open by the open mapping theorem, `κ` being nonconstant: `κ(0) = 0 ≠ κ(r₀/2)`). -/
theorem nodeDef212_kapB_isOpenEmbedding : Topology.IsOpenEmbedding nodeDef212_kapB := by
  have hA := nodeDef212_analyticOnNhd_kappa
  have hnc : ¬ ∃ w, ∀ z ∈ ball (0 : ℂ) nodeDef212_r0, nodeSa_kappa z = w := by
    rintro ⟨w, hw⟩
    have h0 := hw 0 (mem_ball_self nodeDef212_r0_pos)
    have hr : ((nodeDef212_r0 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) nodeDef212_r0 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [nodeDef212_r0_pos])]
      linarith [nodeDef212_r0_pos]
    have h1 := hw _ hr
    rw [nodeDef212_kappa_zero] at h0
    refine nodeSa_kappa_ne_zero ?_ ?_ (h1.trans h0.symm)
    · exact_mod_cast (by linarith [nodeDef212_r0_pos] : (nodeDef212_r0 / 2 : ℝ) ≠ 0)
    · exact nodeDef212_norm_lt_one ⟨_, hr⟩
  have hopen := (hA.is_constant_or_isOpen (convex_ball (0 : ℂ) _).isPreconnected).resolve_left hnc
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact hA.continuousOn.domRestrict
  · intro c c' h
    exact Subtype.ext (nodeSa_kappa_injOn (nodeDef212_norm_lt_one c) (nodeDef212_norm_lt_one c') h)
  · intro s hs
    have hs' : IsOpen ((↑) '' s : Set ℂ) := isOpen_ball.isOpenMap_subtype_val s hs
    have he : nodeDef212_kapB '' s = nodeSa_kappa '' ((↑) '' s) := by
      rw [image_image]; rfl
    rw [he]
    exact hopen _ (by rintro _ ⟨x, -, rfl⟩; exact x.2) hs'

/-! ## 5. The coordinate `q(a) = κ(c(a))` -/

/-- The punctured line `ℂ \ {1}` of the cross-ratio coordinate. -/
abbrev nodeDef212_K : Type := {κ : ℂ // κ ≠ 1}

lemma nodeDef212_kappa_ne_one {a : ℂ} (ha : ‖a‖ < 1 / 2) :
    nodeSa_kappa (nodeDef212_cc a) ≠ 1 :=
  nodeSa_kappa_ne_one (lt_trans (nodeDef212_norm_cc_lt ha) nodeDef212_r0_lt)

/-- **The cross-ratio coordinate of `α_a`**: `q(a) = κ(c(a))` for `0 < |a| < 1/2`, `q(0) = 0`. -/
def nodeDef212_q (a : ball (0 : ℂ) (1 / 2)) : nodeDef212_K :=
  ⟨nodeSa_kappa (nodeDef212_cc a), nodeDef212_kappa_ne_one (mem_ball_zero_iff.1 a.2)⟩

lemma nodeDef212_q_apply (a : ball (0 : ℂ) (1 / 2)) :
    (nodeDef212_q a : ℂ) = nodeSa_kappa (nodeDef212_cc a) := rfl

/-- **`q : B_{1/2} → ℂ \ {1}` is an open embedding.** -/
theorem nodeDef212_q_isOpenEmbedding : Topology.IsOpenEmbedding nodeDef212_q := by
  have hval : Topology.IsOpenEmbedding ((↑) : nodeDef212_K → ℂ) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  refine Topology.IsOpenEmbedding.of_comp _ hval ?_
  have hc : Topology.IsOpenEmbedding nodeDef212_ccH.toHomeomorphSourceTarget :=
    nodeDef212_ccH.toHomeomorphSourceTarget.isOpenEmbedding
  have := nodeDef212_kapB_isOpenEmbedding.comp hc
  exact this

/-- **The image `q(B_{1/2}) = κ(B_{r₀})`.** -/
theorem nodeDef212_range_q :
    ((↑) '' range nodeDef212_q : Set ℂ) = nodeSa_kappa '' ball 0 nodeDef212_r0 := by
  rw [← nodeDef212_cc_image, image_image, ← range_comp]
  ext w
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a.1, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩

end GWMemoir
