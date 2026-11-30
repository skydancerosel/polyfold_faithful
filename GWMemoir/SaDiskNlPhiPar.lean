import GWMemoir.SaDiskNlGlue

/-!
# The gluing parameter `a'(a)` for the Möbius coordinates at the nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemma 3.14
(pp. 70–71), for the standard small disk structure `D` and the structure `D'` of
`GWMemoir.SaDiskNlDisks` with the coordinates `h_{β_x} ∘ χ`, `h_{β_y} ∘ χ` at the nodal points,
`h_β(z) = z / (1 + β z)`.

Under `Φ_a` the marked points of `S_a` are `1, i, c, -ic` (`c = c(a)`).  Under `Φ'_{a'}` those of
`S'_{a'}` are `h_x(1), h_x(i), uA, uB` with `u = c(a')`, `A = 1 + β_y`, `B = β_y - i`.  After
`M_{β_x} = h_x⁻¹` they are `1, i, P(u), Q(u)` with `P(u) = uA/(1 - β_x uA)`,
`Q(u) = uB/(1 - β_x uB)`, and the Möbius map `N_P` with `1, i, P ↦ 1, ∞, 0` sends `Q` to
`κ'(u) = -2u / ((1 - a₁u)(b₁u - i))`, `a₁ = (1 + β_x) A`, `b₁ = (1 + iβ_x) B`.  The cross ratios
agree when `κ'(u) = κ(c) = -2ic/(1 - c²)` (`nodeSa_kappa`), that is

  `p u² - s u + iκ = 0`,   `p = κ a₁ b₁`,   `s = 2 + κ(b₁ + i a₁)`,

with the root near `0`

  **`u = U(κ) = 2iκ / (s + √(s² - 4ipκ))`** (`sdnl_U`, `sdnl_U_quad`).

Then `a' = c⁻¹(u)` with the explicit inverse of `a ↦ c(a) = e^{-2π(R(a) + 2)} a/|a|`,

  `c⁻¹(w) = w / (|w| log(e - 2 - log|w| / 2π))` (`sdnl_cinv`, `sdnl_cinv_spec`).

* **`sdnl_a'`**: `a'(a) = c⁻¹(U(κ(c(a))))`.
* **`sdnl_F_PQ`**: `N_P(Q) = κ` when `u = U(κ)`, the cross-ratio condition.
* **`sdnl_exists_eps`**: for some `ε > 0`, every `0 < |a| < ε` is admissible (`sdnl_Good`), and
  `a ↦ a'(a)` is smooth on `0 < |a| < ε`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Complex

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The root `U(κ)` -/

section Root

variable (βx βy : ℂ)

/-- `A = 1 + β_y = σ₁(h_y⁻¹(e₀))`. -/
def sdnl_A : ℂ := 1 + βy

/-- `B = β_y - i = σ₁(h_y⁻¹(e₁))`. -/
def sdnl_B : ℂ := βy - I

def sdnl_a1 : ℂ := (1 + βx) * sdnl_A βy

def sdnl_b1 : ℂ := (1 + I * βx) * sdnl_B βy

def sdnl_s (κ : ℂ) : ℂ := 2 + κ * (sdnl_b1 βx βy + I * sdnl_a1 βx βy)

def sdnl_p (κ : ℂ) : ℂ := κ * (sdnl_a1 βx βy * sdnl_b1 βx βy)

def sdnl_T (κ : ℂ) : ℂ := sdnl_s βx βy κ ^ 2 - 4 * I * sdnl_p βx βy κ * κ

/-- The principal square root `√(s² - 4ipκ)`. -/
def sdnl_D (κ : ℂ) : ℂ := sdnl_T βx βy κ ^ (2⁻¹ : ℂ)

/-- **The root near `0`**, `U(κ) = 2iκ / (s + √(s² - 4ipκ))`. -/
def sdnl_U (κ : ℂ) : ℂ := 2 * I * κ / (sdnl_s βx βy κ + sdnl_D βx βy κ)

/-- **`U(κ)` solves `p u² - s u + iκ = 0`.** -/
theorem sdnl_U_quad (κ : ℂ) (h : sdnl_s βx βy κ + sdnl_D βx βy κ ≠ 0) :
    sdnl_p βx βy κ * sdnl_U βx βy κ ^ 2 - sdnl_s βx βy κ * sdnl_U βx βy κ + I * κ = 0 := by
  have hD : sdnl_D βx βy κ ^ 2 = sdnl_T βx βy κ := cpow_ofNat_inv_pow _ 2
  have e : sdnl_p βx βy κ * sdnl_U βx βy κ ^ 2 - sdnl_s βx βy κ * sdnl_U βx βy κ + I * κ =
      I * κ * (sdnl_D βx βy κ ^ 2 - sdnl_T βx βy κ) /
        (sdnl_s βx βy κ + sdnl_D βx βy κ) ^ 2 := by
    unfold sdnl_U sdnl_T
    field_simp
    ring_nf
    try simp only [I_sq]
    try ring_nf
  rw [e, hD, sub_self, mul_zero, zero_div]

lemma sdnl_U_ne_zero {κ : ℂ} (hκ : κ ≠ 0) (h : sdnl_s βx βy κ + sdnl_D βx βy κ ≠ 0) :
    sdnl_U βx βy κ ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hκ) h

/-- `P(u) = uA / (1 - β_x uA)`. -/
def sdnl_P (u : ℂ) : ℂ := u * sdnl_A βy / (1 - βx * (u * sdnl_A βy))

/-- `Q(u) = uB / (1 - β_x uB)`. -/
def sdnl_Q (u : ℂ) : ℂ := u * sdnl_B βy / (1 - βx * (u * sdnl_B βy))

/-- **The cross-ratio condition**: for `u = U(κ)`, the Möbius map `N_P` with
`1, i, P ↦ 1, ∞, 0`, `N_P(z) = ((1 - i) z - (1 - i) P) / ((1 - P) z - i(1 - P))`, sends `Q` to
`κ`. -/
theorem sdnl_F_PQ {κ u : ℂ} (hq : sdnl_p βx βy κ * u ^ 2 - sdnl_s βx βy κ * u + I * κ = 0)
    (h1 : 1 - βx * (u * sdnl_A βy) ≠ 0) (h2 : 1 - βx * (u * sdnl_B βy) ≠ 0)
    (h3 : (1 - sdnl_P βx βy u) * sdnl_Q βx βy u + -I * (1 - sdnl_P βx βy u) ≠ 0) :
    nodeSaMfd_F (1 - I) (-((1 - I) * sdnl_P βx βy u)) (1 - sdnl_P βx βy u)
      (-I * (1 - sdnl_P βx βy u)) (sdnl_Q βx βy u) = κ := by
  set A := sdnl_A βy with hA
  set B := sdnl_B βy with hB
  set d1 := 1 - βx * (u * A)
  set d2 := 1 - βx * (u * B)
  set P := sdnl_P βx βy u with hPdef
  set Q := sdnl_Q βx βy u with hQdef
  have hP : P * d1 = u * A := div_mul_cancel₀ _ h1
  have hQ : Q * d2 = u * B := div_mul_cancel₀ _ h2
  have hR : (1 - I) * (u * B) * d1 - (1 - I) * (u * A) * d2 -
      κ * ((d1 - u * A) * (u * B)) + I * κ * ((d1 - u * A) * d2) =
      sdnl_p βx βy κ * u ^ 2 - sdnl_s βx βy κ * u + I * κ := by
    simp only [d1, d2, hA, hB, sdnl_A, sdnl_B, sdnl_p, sdnl_s, sdnl_a1, sdnl_b1]
    ring_nf
    try simp only [I_sq]
    try ring_nf
  have key : ((1 - I) * Q + -((1 - I) * P) - κ * ((1 - P) * Q + -I * (1 - P))) * (d1 * d2) =
      0 := by
    rw [← hq, ← hR]
    linear_combination ((1 - I) * d1 - κ * d1 + κ * P * d1) * hQ +
      (-(1 - I) * d2 + κ * u * B - I * κ * d2) * hP
  have hd : d1 * d2 ≠ 0 := mul_ne_zero h1 h2
  have key2 := (mul_eq_zero.1 key).resolve_right hd
  rw [nodeSaMfd_F, div_eq_iff h3]
  linear_combination key2

/-- For `|β_x| ≤ 1`, `|C| ≤ 2`, `|u| < 1/8`: `1 - β_x uC ≠ 0` and `|uC/(1 - β_x uC)| < 1/2`. -/
lemma sdnl_small {β C u : ℂ} (hβ : ‖β‖ ≤ 1) (hC : ‖C‖ ≤ 2) (hu : ‖u‖ < 1 / 8) :
    1 - β * (u * C) ≠ 0 ∧ ‖u * C / (1 - β * (u * C))‖ < 1 / 2 := by
  have h1 : ‖u * C‖ < 1 / 4 := by
    rw [norm_mul]; nlinarith [norm_nonneg u, norm_nonneg C]
  have h2 : ‖β * (u * C)‖ < 1 / 4 := by
    rw [norm_mul]; nlinarith [norm_nonneg β, norm_nonneg (u * C)]
  have h3 : 3 / 4 < ‖1 - β * (u * C)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (β * (u * C))
    rw [norm_one] at this; linarith
  have hne : 1 - β * (u * C) ≠ 0 := fun h => by rw [h, norm_zero] at h3; linarith
  refine ⟨hne, ?_⟩
  rw [norm_div, div_lt_iff₀ (by linarith)]
  linarith

lemma sdnl_norm_A (hβy : ‖βy‖ ≤ 1) : ‖sdnl_A βy‖ ≤ 2 := by
  unfold sdnl_A
  calc ‖1 + βy‖ ≤ ‖(1 : ℂ)‖ + ‖βy‖ := norm_add_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith

lemma sdnl_norm_B (hβy : ‖βy‖ ≤ 1) : ‖sdnl_B βy‖ ≤ 2 := by
  unfold sdnl_B
  calc ‖βy - I‖ ≤ ‖βy‖ + ‖I‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_I]; linarith

lemma sdnl_ne_of_norm {z w : ℂ} (hz : ‖z‖ < 1 / 2) (hw : ‖w‖ = 1) : z ≠ w := by
  rintro rfl; linarith

end Root

/-! ## 2. The inverse of `a ↦ c(a)` -/

section Cinv

/-- `X(w) = e - 2 - log|w| / 2π`, so that `e^{1/|c⁻¹(w)|} = X(w)`. -/
def sdnl_X (w : ℂ) : ℝ := Real.exp 1 - 2 - Real.log ‖w‖ / (2 * Real.pi)

/-- **`c⁻¹(w) = w / (|w| log X(w))`.** -/
def sdnl_cinv (w : ℂ) : ℂ := (((Real.log (sdnl_X w))⁻¹ * ‖w‖⁻¹ : ℝ) : ℂ) * w

/-- The bound `η = e^{-20π}` on `|u|`. -/
def sdnl_η : ℝ := Real.exp (-(2 * Real.pi * 10))

lemma sdnl_η_lt : sdnl_η < 1 / 8 := by
  unfold sdnl_η
  have h1 := Real.add_one_le_exp (2 * Real.pi * 10)
  have h2 : Real.exp (-(2 * Real.pi * 10)) * Real.exp (2 * Real.pi * 10) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-(2 * Real.pi * 10))
  nlinarith [Real.pi_gt_three]

lemma sdnl_X_gt {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < sdnl_η) : Real.exp 2 < sdnl_X w := by
  have hn := norm_pos_iff.2 hw0
  have hl : Real.log ‖w‖ < -(2 * Real.pi * 10) := by
    rw [Real.log_lt_iff_lt_exp hn]; exact hw
  have hpi := Real.pi_pos
  have h1 : Real.log ‖w‖ / (2 * Real.pi) < -10 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  unfold sdnl_X
  rw [h2]
  nlinarith

/-- **`c⁻¹` inverts `c`**: for `0 < |w| < η`, `a' = c⁻¹(w)` is a nonzero gluing parameter with
`|a'| < 1/2` and `c(a') = w`. -/
theorem sdnl_cinv_spec {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < sdnl_η) :
    sdnl_cinv w ≠ 0 ∧ ‖sdnl_cinv w‖ < 1 / 2 ∧ nodeSa_c (sdnl_cinv w) = w := by
  have hX := sdnl_X_gt hw0 hw
  have hX0 : 0 < sdnl_X w := (Real.exp_pos 2).trans hX
  have hL : 2 < Real.log (sdnl_X w) := by
    rw [Real.lt_log_iff_exp_lt hX0]; exact hX
  have hn := norm_pos_iff.2 hw0
  have hr : 0 < (Real.log (sdnl_X w))⁻¹ * ‖w‖⁻¹ := by positivity
  have hnorm : ‖sdnl_cinv w‖ = (Real.log (sdnl_X w))⁻¹ := by
    rw [sdnl_cinv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_assoc,
      inv_mul_cancel₀ hn.ne', mul_one]
  have hne : sdnl_cinv w ≠ 0 := by
    rw [sdnl_cinv]; exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') hw0
  refine ⟨hne, ?_, ?_⟩
  · rw [hnorm, inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
  · rw [nodeSa_c_eq hne, hnorm, glLength, expProfile, hnorm, inv_inv,
      Real.exp_log hX0]
    have e1 : -2 * Real.pi * (sdnl_X w - Real.exp 1 + 2) = Real.log ‖w‖ := by
      unfold sdnl_X; field_simp; ring
    rw [e1, Real.exp_log hn, sdnl_cinv]
    have hL0 : (Real.log (sdnl_X w)) ≠ 0 := by linarith
    have hc : (((Real.log (sdnl_X w))⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (inv_ne_zero hL0)
    have hnc : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
    push_cast
    field_simp
    exact div_self (Complex.ofReal_ne_zero.2 hL0)

/-- `c(a) = e^{-2π(R(a) + 2)} |a|⁻¹ a`. -/
lemma sdnl_c_eq {a : ℂ} (ha : a ≠ 0) :
    nodeSa_c a = ((Real.exp (-2 * Real.pi * (Real.exp ‖a‖⁻¹ - Real.exp 1 + 2)) * ‖a‖⁻¹ : ℝ) :
      ℂ) * a := by
  rw [nodeSa_c_eq ha, glLength, expProfile]
  have hn : ((‖a‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha)
  push_cast
  field_simp

/-- `|c(a)| ≤ |a|`. -/
lemma sdnl_norm_c_le {a : ℂ} (ha : a ≠ 0) : ‖nodeSa_c a‖ ≤ ‖a‖ := by
  rw [nodeSa_norm_c, glLength, expProfile]
  have hn := norm_pos_iff.2 ha
  have h1 := Real.add_one_le_exp ‖a‖⁻¹
  have he := Real.exp_one_lt_d9
  have hpi := Real.pi_gt_three
  have h2 : -2 * Real.pi * (Real.exp ‖a‖⁻¹ - Real.exp 1 + 2) ≤ -‖a‖⁻¹ := by
    have : 0 < ‖a‖⁻¹ := inv_pos.2 hn
    nlinarith
  calc Real.exp (-2 * Real.pi * (Real.exp ‖a‖⁻¹ - Real.exp 1 + 2)) ≤ Real.exp (-‖a‖⁻¹) :=
        Real.exp_le_exp.2 h2
    _ ≤ ‖a‖ := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hn]
        linarith [Real.add_one_le_exp ‖a‖⁻¹]

lemma sdnl_contDiffAt_c {a : ℂ} (ha : a ≠ 0) : ContDiffAt ℝ ∞ nodeSa_c a := by
  have hn : ContDiffAt ℝ ∞ (fun a : ℂ => ‖a‖) a := contDiffAt_norm ℝ ha
  have hinv : ContDiffAt ℝ ∞ (fun a : ℂ => ‖a‖⁻¹) a := hn.inv (norm_ne_zero_iff.2 ha)
  have he : ContDiffAt ℝ ∞ (fun a : ℂ =>
      Real.exp (-2 * Real.pi * (Real.exp ‖a‖⁻¹ - Real.exp 1 + 2)) * ‖a‖⁻¹) a :=
    (Real.contDiff_exp.contDiffAt.comp a (contDiffAt_const.mul
      ((Real.contDiff_exp.contDiffAt.comp a hinv).sub contDiffAt_const |>.add
        contDiffAt_const))).mul hinv
  have hc : ContDiffAt ℝ ∞ (fun a : ℂ => ((Real.exp (-2 * Real.pi *
      (Real.exp ‖a‖⁻¹ - Real.exp 1 + 2)) * ‖a‖⁻¹ : ℝ) : ℂ) * a) a :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp a he).mul contDiffAt_id
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds ha] with b hb
  exact sdnl_c_eq hb

lemma sdnl_contDiffAt_cinv {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < sdnl_η) :
    ContDiffAt ℝ ∞ sdnl_cinv w := by
  have hX := sdnl_X_gt hw0 hw
  have hX0 : 0 < sdnl_X w := (Real.exp_pos 2).trans hX
  have hL : 2 < Real.log (sdnl_X w) := by
    rw [Real.lt_log_iff_exp_lt hX0]; exact hX
  have hn : ContDiffAt ℝ ∞ (fun a : ℂ => ‖a‖) w := contDiffAt_norm ℝ hw0
  have hlogn : ContDiffAt ℝ ∞ (fun a : ℂ => Real.log ‖a‖) w :=
    (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hw0)).comp w hn
  have hXd : ContDiffAt ℝ ∞ sdnl_X w :=
    (contDiffAt_const.sub contDiffAt_const).sub (hlogn.div_const _)
  have hlX : ContDiffAt ℝ ∞ (fun a => Real.log (sdnl_X a)) w :=
    (Real.contDiffAt_log.2 hX0.ne').comp w hXd
  have hr : ContDiffAt ℝ ∞ (fun a : ℂ => (Real.log (sdnl_X a))⁻¹ * ‖a‖⁻¹) w :=
    (hlX.inv (by linarith)).mul (hn.inv (norm_ne_zero_iff.2 hw0))
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp w hr).mul contDiffAt_id

end Cinv

/-! ## 3. The parameter map and the admissible parameters -/

section Param

variable (βx βy : ℂ)

/-- **The gluing parameter `a'(a) = c⁻¹(U(κ(c(a))))`.** -/
def sdnl_a' (a : ℂ) : ℂ := sdnl_cinv (sdnl_U βx βy (nodeSa_kappa (nodeSa_c a)))

/-- **The admissible parameters**: `0 < |a| < 1/2`, `s² - 4ipκ` in the right half plane,
`s + √(s² - 4ipκ) ≠ 0`, and `|U(κ)| < η`, at `κ = κ(c(a))`. -/
def sdnl_Good (a : ℂ) : Prop :=
  a ≠ 0 ∧ ‖a‖ < 1 / 2 ∧ 0 < (sdnl_T βx βy (nodeSa_kappa (nodeSa_c a))).re ∧
    sdnl_s βx βy (nodeSa_kappa (nodeSa_c a)) + sdnl_D βx βy (nodeSa_kappa (nodeSa_c a)) ≠ 0 ∧
    ‖sdnl_U βx βy (nodeSa_kappa (nodeSa_c a))‖ < sdnl_η

variable {βx βy}

/-- For admissible `a`: `u = U(κ(c(a)))` is nonzero, `|u| < η`, solves the quadratic, and
`a' = c⁻¹(u)` is a nonzero gluing parameter, `|a'| < 1/2`, with `c(a') = u`. -/
theorem sdnl_Good_spec {a : ℂ} (h : sdnl_Good βx βy a) :
    sdnl_U βx βy (nodeSa_kappa (nodeSa_c a)) ≠ 0 ∧
    sdnl_p βx βy (nodeSa_kappa (nodeSa_c a)) * sdnl_U βx βy (nodeSa_kappa (nodeSa_c a)) ^ 2 -
      sdnl_s βx βy (nodeSa_kappa (nodeSa_c a)) * sdnl_U βx βy (nodeSa_kappa (nodeSa_c a)) +
      I * nodeSa_kappa (nodeSa_c a) = 0 ∧
    sdnl_a' βx βy a ≠ 0 ∧ ‖sdnl_a' βx βy a‖ < 1 / 2 ∧
    nodeSa_c (sdnl_a' βx βy a) = sdnl_U βx βy (nodeSa_kappa (nodeSa_c a)) := by
  obtain ⟨ha0, ha, -, hsD, hU⟩ := h
  have hc := nodeSa_norm_c_lt ha0 ha
  have hκ := nodeSa_kappa_ne_zero (nodeSa_c_ne_zero a) (by linarith)
  have hu0 := sdnl_U_ne_zero βx βy hκ hsD
  exact ⟨hu0, sdnl_U_quad βx βy _ hsD, sdnl_cinv_spec hu0 hU⟩

lemma sdnl_T_zero : sdnl_T βx βy 0 = 4 := by
  unfold sdnl_T sdnl_s sdnl_p; norm_num

lemma sdnl_D_zero : sdnl_D βx βy 0 = 2 := by
  rw [sdnl_D, sdnl_T_zero, show (4 : ℂ) = 2 ^ 2 by norm_num]
  exact sq_cpow_two_inv (by norm_num)

lemma sdnl_continuous_T : Continuous (sdnl_T βx βy) := by
  unfold sdnl_T sdnl_s sdnl_p; fun_prop

lemma sdnl_differentiable_T : Differentiable ℂ (sdnl_T βx βy) := by
  unfold sdnl_T sdnl_s sdnl_p; fun_prop

lemma sdnl_differentiable_s : Differentiable ℂ (sdnl_s βx βy) := by
  unfold sdnl_s; fun_prop

lemma sdnl_mem_slit {z : ℂ} (h : 0 < z.re) : z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl h)

lemma sdnl_continuousAt_D : ContinuousAt (sdnl_D βx βy) 0 :=
  (continuousAt_cpow_const (sdnl_mem_slit (by rw [sdnl_T_zero]; norm_num))).comp
    (sdnl_continuous_T.continuousAt (x := 0))

lemma sdnl_continuousAt_sD : ContinuousAt (fun κ => sdnl_s βx βy κ + sdnl_D βx βy κ) 0 :=
  (sdnl_differentiable_s.continuous.continuousAt).add sdnl_continuousAt_D

lemma sdnl_sD_zero : sdnl_s βx βy 0 + sdnl_D βx βy 0 = 4 := by
  rw [sdnl_D_zero]; unfold sdnl_s; norm_num

lemma sdnl_continuousAt_U : ContinuousAt (sdnl_U βx βy) 0 :=
  (continuousAt_const.mul continuousAt_id).div sdnl_continuousAt_sD
    (by rw [sdnl_sD_zero]; norm_num)

lemma sdnl_U_zero : sdnl_U βx βy 0 = 0 := by simp [sdnl_U]

/-- A ball around `0` on which `U` is defined, holomorphic and of size `< η`. -/
lemma sdnl_ball_U : ∃ δ > 0, ∀ κ : ℂ, ‖κ‖ < δ → 0 < (sdnl_T βx βy κ).re ∧
    sdnl_s βx βy κ + sdnl_D βx βy κ ≠ 0 ∧ ‖sdnl_U βx βy κ‖ < sdnl_η := by
  have h1 : ∀ᶠ κ in 𝓝 (0 : ℂ), 0 < (sdnl_T βx βy κ).re := by
    have := (continuous_re.comp (sdnl_continuous_T (βx := βx) (βy := βy))).continuousAt
      (x := (0 : ℂ))
    refine this.eventually (lt_mem_nhds ?_)
    simp [sdnl_T_zero]
  have h2 : ∀ᶠ κ in 𝓝 (0 : ℂ), sdnl_s βx βy κ + sdnl_D βx βy κ ≠ 0 :=
    sdnl_continuousAt_sD.eventually_ne (by rw [sdnl_sD_zero]; norm_num)
  have h3 : ∀ᶠ κ in 𝓝 (0 : ℂ), ‖sdnl_U βx βy κ‖ < sdnl_η := by
    have hη : 0 < sdnl_η := Real.exp_pos _
    have := (continuous_norm.continuousAt.comp sdnl_continuousAt_U :
      ContinuousAt (fun κ => ‖sdnl_U βx βy κ‖) 0)
    refine this.eventually (gt_mem_nhds ?_)
    simp [sdnl_U_zero, hη]
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
  exact ⟨δ, hδ, fun κ hκ => hb (by rwa [dist_zero_right])⟩

lemma sdnl_differentiableAt_U {κ : ℂ} (h1 : 0 < (sdnl_T βx βy κ).re)
    (h2 : sdnl_s βx βy κ + sdnl_D βx βy κ ≠ 0) : DifferentiableAt ℂ (sdnl_U βx βy) κ := by
  have hD : DifferentiableAt ℂ (sdnl_D βx βy) κ :=
    (sdnl_differentiable_T κ).cpow_const (sdnl_mem_slit h1)
  exact ((differentiableAt_const _).mul differentiableAt_id).div
    ((sdnl_differentiable_s κ).add hD) h2

lemma sdnl_differentiableAt_kappa {c : ℂ} (hc : ‖c‖ < 1) :
    DifferentiableAt ℂ nodeSa_kappa c := by
  unfold nodeSa_kappa
  exact ((differentiableAt_const _).mul differentiableAt_id).div
    ((differentiableAt_const _).sub (differentiableAt_id.pow 2)) (nodeSa_one_sub_sq_ne hc)

lemma sdnl_kappa_zero : nodeSa_kappa 0 = 0 := by simp [nodeSa_kappa]

/-- **The admissible parameters contain a punctured disc, and `a ↦ a'(a)` is smooth there.** -/
theorem sdnl_exists_eps : ∃ ε > 0, ε ≤ 1 / 2 ∧
    (∀ a : ℂ, a ≠ 0 → ‖a‖ < ε → sdnl_Good βx βy a) ∧
    ContDiffOn ℝ ∞ (sdnl_a' βx βy) {a : ℂ | a ≠ 0 ∧ ‖a‖ < ε} := by
  obtain ⟨δ, hδ, hU⟩ := sdnl_ball_U (βx := βx) (βy := βy)
  have hκc : ContinuousAt nodeSa_kappa 0 :=
    (sdnl_differentiableAt_kappa (by simp)).continuousAt
  obtain ⟨δ1, hδ1, hκ⟩ := Metric.continuousAt_iff.1 hκc δ hδ
  refine ⟨min δ1 (1 / 4), lt_min hδ1 (by norm_num), by
    linarith [min_le_right δ1 (1 / 4)], ?_, ?_⟩
  · have key : ∀ a : ℂ, a ≠ 0 → ‖a‖ < min δ1 (1 / 4) → ‖nodeSa_c a‖ < 1 / 4 ∧
        ‖nodeSa_kappa (nodeSa_c a)‖ < δ := fun a ha0 ha => by
      have hc := (sdnl_norm_c_le ha0).trans_lt ha
      refine ⟨hc.trans_le (min_le_right _ _), ?_⟩
      have := hκ (x := nodeSa_c a) (by
        rw [dist_zero_right]; exact hc.trans_le (min_le_left _ _))
      rwa [sdnl_kappa_zero, dist_zero_right] at this
    intro a ha0 ha
    obtain ⟨-, hk⟩ := key a ha0 ha
    obtain ⟨h1, h2, h3⟩ := hU _ hk
    exact ⟨ha0, ha.trans_le ((min_le_right _ _).trans (by norm_num)), h1, h2, h3⟩
  · intro a ⟨ha0, ha⟩
    have hc := (sdnl_norm_c_le ha0).trans_lt ha
    have hc1 : ‖nodeSa_c a‖ < 1 := hc.trans_le ((min_le_right _ _).trans (by norm_num))
    have hk := hκ (x := nodeSa_c a) (by
      rw [dist_zero_right]; exact hc.trans_le (min_le_left _ _))
    rw [sdnl_kappa_zero, dist_zero_right] at hk
    obtain ⟨h1, h2, h3⟩ := hU _ hk
    have hκ0 := nodeSa_kappa_ne_zero (nodeSa_c_ne_zero a) hc1
    have hu0 := sdnl_U_ne_zero βx βy hκ0 h2
    have dU : ContDiffAt ℝ ∞ (sdnl_U βx βy) (nodeSa_kappa (nodeSa_c a)) := by
      have hO : IsOpen {κ : ℂ | 0 < (sdnl_T βx βy κ).re ∧
          sdnl_s βx βy κ + sdnl_D βx βy κ ≠ 0} := by
        refine Metric.isOpen_iff.2 fun κ ⟨k1, k2⟩ => ?_
        have hc1 : ContinuousAt (fun κ => (sdnl_T βx βy κ).re) κ :=
          (continuous_re.comp sdnl_continuous_T).continuousAt
        have hc2 : ContinuousAt (fun κ => sdnl_s βx βy κ + sdnl_D βx βy κ) κ :=
          (sdnl_differentiable_s κ).continuousAt.add
            ((sdnl_differentiable_T κ).cpow_const (sdnl_mem_slit k1)).continuousAt
        obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1
          ((hc1.eventually (lt_mem_nhds k1)).and (hc2.eventually_ne k2))
        exact ⟨r, hr, fun y hy => hb hy⟩
      have hdo : DifferentiableOn ℂ (sdnl_U βx βy) {κ : ℂ | 0 < (sdnl_T βx βy κ).re ∧
          sdnl_s βx βy κ + sdnl_D βx βy κ ≠ 0} := fun κ ⟨k1, k2⟩ =>
        (sdnl_differentiableAt_U k1 k2).differentiableWithinAt
      exact ((hdo.contDiffOn hO).restrict_scalars ℝ).contDiffAt (hO.mem_nhds ⟨h1, h2⟩)
    have dκ : ContDiffAt ℝ ∞ nodeSa_kappa (nodeSa_c a) := by
      have hO : IsOpen {c : ℂ | ‖c‖ < 1} := isOpen_lt continuous_norm continuous_const
      have hdo : DifferentiableOn ℂ nodeSa_kappa {c : ℂ | ‖c‖ < 1} := fun c hc =>
        (sdnl_differentiableAt_kappa hc).differentiableWithinAt
      exact ((hdo.contDiffOn hO).restrict_scalars ℝ).contDiffAt (hO.mem_nhds hc1)
    exact ((sdnl_contDiffAt_cinv hu0 h3).comp a (dU.comp a (dκ.comp a
      (sdnl_contDiffAt_c ha0)))).contDiffWithinAt

end Param

end GWMemoir
