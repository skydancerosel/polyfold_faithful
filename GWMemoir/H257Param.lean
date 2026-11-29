import GWMemoir.Embed257Witness

/-!
# Theorem 2.57 for `h > 0`: the gluing parameter of the sub-cylinder `Z_a(-h)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the sub-cylinders
`Z_a(-h)`) and §2.6, data (2) of Theorem 2.57 (p. 57).

With the exponential gluing profile `φ(r) = e^{1/r} - e`, the glued cylinder `Z_a` is
`[0, R(a)] × S¹` with `R(a) = φ(|a|)`, and `Z_a(-h) = [h, R(a) - h] × S¹`.  After the translation
`s ↦ s - h`, `Z_a(-h)` is the glued cylinder `Z_{a'}` of the parameter `a'` with the same argument
and `R(a') = R(a) - 2h`.  This file constructs `a ↦ a' = α_h(a)` and its inverse `A_h`, and proves
that both are smooth, also at `a = 0`.

**The formulas.**  Put `E(a) = e^{-1/|a|}` (`em257_E`, smooth on `ℂ`, as is `|a| E(a)`).
`R(a') = R(a) - 2h` means `e^{1/|a'|} = e^{1/|a|}(1 - 2h E(a))`, that is
`1/|a'| = 1/|a| + log(1 - 2hE(a))`, so

  `α_h(a) = a / (1 + |a| E(a) ℓ_{-2h}(E(a)))`,  `A_h(a') = a' / (1 + |a'| E(a') ℓ_{2h}(E(a')))`,

with `ℓ_c(x) = log(1 + cx)/x` (`ℓ_c(0) = c`), the real part of the slope at `0` of the
holomorphic function `z ↦ log(1 + cz)` (`h257_ℓ`).  `A_h` is smooth on `ℂ`; `α_h` is smooth on the
disc `|a| < ρ_h`, `ρ_h = 1/log(e³ + 2h)`, where `e^{1/|a|} > e³ + 2h`.

## Main results

* `h257_contDiff_A`, `h257_contDiffOn_α`: smoothness.
* `h257_len_A`, `h257_len_α`: `R(A_h(a')) = R(a') + 2h`, `R(α_h(a)) = R(a) - 2h` (`a, a' ≠ 0`).
* `h257_twist_A`, `h257_twist_α`: the twist is unchanged.
* `h257_α_A`, `h257_A_α`: they are inverse to each other.
* `h257_norm_α_lt`, `h257_norm_A_lt`, `h257_εs_le`: the discs `|a| < ε` and `|a'| < ε'`,
  `ε' = |α_h(ε)|`, correspond.
-/

open Set Filter Topology
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. `ℓ_c(x) = log(1 + cx)/x` -/

section Ell

/-- `z ↦ log(1 + cz)`. -/
def h257_L (c : ℝ) (z : ℂ) : ℂ := Complex.log (1 + (c : ℂ) * z)

/-- `ℓ_c(x) = log(1 + cx)/x`, `ℓ_c(0) = c`: the slope at `0` of `z ↦ log(1 + cz)`. -/
def h257_ℓ (c x : ℝ) : ℝ := (dslope (h257_L c) 0 (x : ℂ)).re

lemma h257_isOpen_S (c : ℝ) : IsOpen {z : ℂ | 0 < (1 + (c : ℂ) * z).re} :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (by fun_prop))

lemma h257_differentiableOn_dslope (c : ℝ) :
    DifferentiableOn ℂ (dslope (h257_L c) 0) {z : ℂ | 0 < (1 + (c : ℂ) * z).re} := by
  have hs : {z : ℂ | 0 < (1 + (c : ℂ) * z).re} ∈ 𝓝 (0 : ℂ) :=
    (h257_isOpen_S c).mem_nhds (by simp)
  refine (Complex.differentiableOn_dslope hs).2 fun z hz => ?_
  have hd : DifferentiableAt ℂ (fun z : ℂ => 1 + (c : ℂ) * z) z :=
    (differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)
  exact (hd.clog (Complex.mem_slitPlane_iff.2 (Or.inl hz))).differentiableWithinAt

lemma h257_contDiffOn_ℓ (c : ℝ) : ContDiffOn ℝ ∞ (h257_ℓ c) {x : ℝ | 0 < 1 + c * x} := by
  have h1 : ContDiffOn ℝ ∞ (dslope (h257_L c) 0) {z : ℂ | 0 < (1 + (c : ℂ) * z).re} :=
    ((h257_differentiableOn_dslope c).contDiffOn (h257_isOpen_S c)).restrict_scalars ℝ
  have h2 : ContDiffOn ℝ ∞ (fun x : ℝ => dslope (h257_L c) 0 (x : ℂ)) {x : ℝ | 0 < 1 + c * x} :=
    h1.comp Complex.ofRealCLM.contDiff.contDiffOn fun x hx => by
      simpa [Complex.ofRealCLM_apply] using hx
  exact Complex.reCLM.contDiff.comp_contDiffOn h2

/-- `x ℓ_c(x) = log(1 + cx)`. -/
lemma h257_mul_ℓ (c : ℝ) {x : ℝ} (hx : 0 < 1 + c * x) : x * h257_ℓ c x = Real.log (1 + c * x) := by
  by_cases h0 : x = 0
  · simp [h0]
  have hne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
  have hL : h257_L c x = (Real.log (1 + c * x) : ℂ) := by
    rw [h257_L, Complex.ofReal_log hx.le]; push_cast; rfl
  have hL0 : h257_L c 0 = 0 := by simp [h257_L]
  rw [h257_ℓ, dslope_of_ne _ hne, slope_def_field, hL, hL0, sub_zero, sub_zero,
    ← Complex.ofReal_div, Complex.ofReal_re]
  field_simp

end Ell

/-! ## 2. The maps `A_h` and `α_h` -/

section Maps

variable {h : ℝ}

/-- `A_h(a') = a' / (1 + |a'| E(a') ℓ_{2h}(E(a')))`: `R(A_h(a')) = R(a') + 2h`. -/
def h257_A (h : ℝ) (a : ℂ) : ℂ :=
  ((1 + (‖a‖ * em257_E a) * h257_ℓ (2 * h) (em257_E a))⁻¹ : ℝ) • a

/-- `α_h(a) = a / (1 + |a| E(a) ℓ_{-2h}(E(a)))`: `R(α_h(a)) = R(a) - 2h`. -/
def h257_α (h : ℝ) (a : ℂ) : ℂ :=
  ((1 + (‖a‖ * em257_E a) * h257_ℓ (-(2 * h)) (em257_E a))⁻¹ : ℝ) • a

/-- The radius `ρ_h = 1 / log(e³ + 2h)`. -/
def h257_ρ (h : ℝ) : ℝ := (Real.log (Real.exp 3 + 2 * h))⁻¹

/-- The parameters for which `α_h` is given by the formula: `a = 0` or `e^{1/|a|} ≥ e³ + 2h`. -/
def h257_Ok (h : ℝ) (a : ℂ) : Prop := a = 0 ∨ Real.exp 3 + 2 * h ≤ Real.exp ‖a‖⁻¹

lemma h257_log_ge (hh : 0 ≤ h) : 3 ≤ Real.log (Real.exp 3 + 2 * h) := by
  rw [Real.le_log_iff_exp_le (by positivity)]; linarith

lemma h257_ρ_pos (hh : 0 ≤ h) : 0 < h257_ρ h := by
  have := h257_log_ge hh; unfold h257_ρ; positivity

lemma h257_ρ_le (hh : 0 ≤ h) : h257_ρ h ≤ 1 / 3 := by
  have := h257_log_ge hh
  unfold h257_ρ
  rw [one_div]
  exact inv_anti₀ (by norm_num) this

/-- The closed disc `|a| ≤ ρ_h` consists of admissible parameters. -/
lemma h257_ok_of_le (hh : 0 ≤ h) {a : ℂ} (hρ : ‖a‖ ≤ h257_ρ h) : h257_Ok h a := by
  by_cases ha : a = 0
  · exact Or.inl ha
  refine Or.inr ?_
  have hpos := norm_pos_iff.2 ha
  have hl := h257_log_ge hh
  have h1 : Real.log (Real.exp 3 + 2 * h) ≤ ‖a‖⁻¹ := by
    rw [h257_ρ] at hρ
    rw [le_inv_comm₀ (by linarith) hpos]; exact hρ
  calc Real.exp 3 + 2 * h = Real.exp (Real.log (Real.exp 3 + 2 * h)) :=
        (Real.exp_log (by positivity)).symm
    _ ≤ _ := Real.exp_le_exp.2 h1

lemma h257_E_mul_exp {a : ℂ} (ha : a ≠ 0) : em257_E a * Real.exp ‖a‖⁻¹ = 1 := by
  rw [em257_E_of_ne ha, ← Real.exp_add]; simp

/-- `E(a)(1 + 2h) < 1` for admissible `a ≠ 0`. -/
lemma h257_E_small {a : ℂ} (ha : a ≠ 0) (hok : h257_Ok h a) :
    em257_E a + 2 * h * em257_E a < 1 := by
  have hX := hok.resolve_left ha
  have hE := em257_E_pos ha
  have h2 := h257_E_mul_exp ha
  have k1 : em257_E a * (Real.exp 3 + 2 * h) ≤ em257_E a * Real.exp ‖a‖⁻¹ :=
    mul_le_mul_of_nonneg_left hX hE.le
  have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have k2 : em257_E a * 4 ≤ em257_E a * Real.exp 3 := mul_le_mul_of_nonneg_left h4 hE.le
  nlinarith

lemma h257_one_sub_pos {a : ℂ} (hok : h257_Ok h a) :
    0 < 1 + -(2 * h) * em257_E a := by
  by_cases ha : a = 0
  · simp [ha, em257_E]
  have := h257_E_small ha hok
  have h3 := em257_E_pos ha
  linarith

/-- `|a| log(1 - 2hE(a)) > -1` for admissible `a ≠ 0`. -/
lemma h257_log_gt {a : ℂ} (ha : a ≠ 0) (hok : h257_Ok h a) :
    -1 < ‖a‖ * Real.log (1 + -(2 * h) * em257_E a) := by
  have hpos := norm_pos_iff.2 ha
  have hE := em257_E_pos ha
  have h3 : em257_E a < 1 + -(2 * h) * em257_E a := by
    have := h257_E_small ha hok; linarith
  have h4 : Real.log (em257_E a) < Real.log (1 + -(2 * h) * em257_E a) :=
    Real.log_lt_log hE h3
  have h5 : Real.log (em257_E a) = -‖a‖⁻¹ := by rw [em257_E_of_ne ha, Real.log_exp]
  rw [h5] at h4
  have h6 := mul_lt_mul_of_pos_left h4 hpos
  have e : ‖a‖ * -‖a‖⁻¹ = -1 := by field_simp
  linarith

/-- The factor of `A_h`: `1 + |a| log(1 + 2hE(a)) ≥ 1`. -/
lemma h257_factorA (hh : 0 ≤ h) (a : ℂ) :
    1 + (‖a‖ * em257_E a) * h257_ℓ (2 * h) (em257_E a) =
      1 + ‖a‖ * Real.log (1 + 2 * h * em257_E a) := by
  have hE := em257_E_nonneg a
  rw [mul_assoc, h257_mul_ℓ _ (by positivity)]

lemma h257_factorA_pos (hh : 0 ≤ h) (a : ℂ) :
    0 < 1 + (‖a‖ * em257_E a) * h257_ℓ (2 * h) (em257_E a) := by
  rw [h257_factorA hh]
  have hE := em257_E_nonneg a
  have : 0 ≤ Real.log (1 + 2 * h * em257_E a) := Real.log_nonneg (by nlinarith)
  positivity

/-- The factor of `α_h`: `1 + |a| log(1 - 2hE(a))`. -/
lemma h257_factorα {a : ℂ} (hok : h257_Ok h a) :
    1 + (‖a‖ * em257_E a) * h257_ℓ (-(2 * h)) (em257_E a) =
      1 + ‖a‖ * Real.log (1 + -(2 * h) * em257_E a) := by
  rw [mul_assoc, h257_mul_ℓ _ (h257_one_sub_pos hok)]

lemma h257_factorα_pos {a : ℂ} (hok : h257_Ok h a) :
    0 < 1 + (‖a‖ * em257_E a) * h257_ℓ (-(2 * h)) (em257_E a) := by
  rw [h257_factorα hok]
  by_cases ha : a = 0
  · simp [ha]
  have := h257_log_gt ha hok
  linarith

lemma h257_contDiff_A (hh : 0 ≤ h) : ContDiff ℝ ∞ (h257_A h) := by
  have hℓ : ContDiff ℝ ∞ fun a : ℂ => h257_ℓ (2 * h) (em257_E a) :=
    (h257_contDiffOn_ℓ (2 * h)).comp_contDiff em257_contDiff_E fun a => by
      have := em257_E_nonneg a
      change 0 < 1 + 2 * h * em257_E a
      positivity
  exact ((contDiff_const.add (em257_contDiff_normE.mul hℓ)).inv fun a =>
    (h257_factorA_pos hh a).ne').smul contDiff_id

lemma h257_isOpen_ball : IsOpen {a : ℂ | ‖a‖ < h257_ρ h} :=
  isOpen_lt continuous_norm continuous_const

lemma h257_contDiffOn_α (hh : 0 ≤ h) : ContDiffOn ℝ ∞ (h257_α h) {a : ℂ | ‖a‖ < h257_ρ h} := by
  have hℓ : ContDiffOn ℝ ∞ (fun a : ℂ => h257_ℓ (-(2 * h)) (em257_E a))
      {a : ℂ | ‖a‖ < h257_ρ h} :=
    (h257_contDiffOn_ℓ (-(2 * h))).comp em257_contDiff_E.contDiffOn fun a ha =>
      h257_one_sub_pos (h257_ok_of_le hh (le_of_lt ha))
  exact ((contDiffOn_const.add (em257_contDiff_normE.contDiffOn.mul hℓ)).inv fun a ha =>
    (h257_factorα_pos (h257_ok_of_le hh (le_of_lt ha))).ne').smul contDiffOn_id

@[simp] lemma h257_A_zero : h257_A h 0 = 0 := by simp [h257_A]

@[simp] lemma h257_α_zero : h257_α h 0 = 0 := by simp [h257_α]

lemma h257_A_ne (hh : 0 ≤ h) {a : ℂ} (ha : a ≠ 0) : h257_A h a ≠ 0 :=
  smul_ne_zero (inv_ne_zero (h257_factorA_pos hh a).ne') ha

lemma h257_α_ne {a : ℂ} (hok : h257_Ok h a) (ha : a ≠ 0) : h257_α h a ≠ 0 :=
  smul_ne_zero (inv_ne_zero (h257_factorα_pos hok).ne') ha

/-- A positive multiple keeps the twist. -/
lemma h257_twist_smul {t : ℝ} (ht : 0 < t) (a : ℂ) : glTwist (t • a) = glTwist a := by
  rw [glTwist, glTwist, Complex.real_smul, Complex.arg_real_mul a ht]

lemma h257_twist_A (hh : 0 ≤ h) (a : ℂ) : glTwist (h257_A h a) = glTwist a :=
  h257_twist_smul (inv_pos.2 (h257_factorA_pos hh a)) a

lemma h257_twist_α {a : ℂ} (hok : h257_Ok h a) :
    glTwist (h257_α h a) = glTwist a :=
  h257_twist_smul (inv_pos.2 (h257_factorα_pos hok)) a

/-- `e^{1/|A_h(a)|} = e^{1/|a|} + 2h`. -/
lemma h257_exp_A (hh : 0 ≤ h) {a : ℂ} (ha : a ≠ 0) :
    Real.exp ‖h257_A h a‖⁻¹ = Real.exp ‖a‖⁻¹ + 2 * h := by
  have hpos := norm_pos_iff.2 ha
  have hf := h257_factorA_pos hh a
  have hE := em257_E_nonneg a
  have hn : ‖h257_A h a‖⁻¹ = ‖a‖⁻¹ + Real.log (1 + 2 * h * em257_E a) := by
    rw [h257_A, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hf), h257_factorA hh]
    rw [h257_factorA hh] at hf
    field_simp
  rw [hn, Real.exp_add, Real.exp_log (by positivity)]
  have := h257_E_mul_exp ha
  linear_combination (2 * h) * this

/-- `e^{1/|α_h(a)|} = e^{1/|a|} - 2h`. -/
lemma h257_exp_α {a : ℂ} (hok : h257_Ok h a) (ha : a ≠ 0) :
    Real.exp ‖h257_α h a‖⁻¹ = Real.exp ‖a‖⁻¹ - 2 * h := by
  have hpos := norm_pos_iff.2 ha
  have hf := h257_factorα_pos hok
  have h1 := h257_one_sub_pos hok
  have hn : ‖h257_α h a‖⁻¹ = ‖a‖⁻¹ + Real.log (1 + -(2 * h) * em257_E a) := by
    rw [h257_α, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hf), h257_factorα hok]
    rw [h257_factorα hok] at hf
    field_simp
  rw [hn, Real.exp_add, Real.exp_log h1]
  have := h257_E_mul_exp ha
  linear_combination (-(2 * h)) * this

/-- **`R(A_h(a')) = R(a') + 2h`.** -/
lemma h257_len_A (hh : 0 ≤ h) {a : ℂ} (ha : a ≠ 0) :
    glLength (h257_A h a) = glLength a + 2 * h := by
  rw [glLength, glLength, expProfile, expProfile, h257_exp_A hh ha]; ring

/-- **`R(α_h(a)) = R(a) - 2h`.** -/
lemma h257_len_α {a : ℂ} (hok : h257_Ok h a) (ha : a ≠ 0) :
    glLength (h257_α h a) = glLength a - 2 * h := by
  rw [glLength, glLength, expProfile, expProfile, h257_exp_α hok ha]; ring

/-- A positive multiple of `y ≠ 0` with the same `e^{1/|·|}` is `y`. -/
lemma h257_eq_of_exp {y : ℂ} (hy : y ≠ 0) {t : ℝ} (ht : 0 < t)
    (he : Real.exp ‖t • y‖⁻¹ = Real.exp ‖y‖⁻¹) : t • y = y := by
  have hn : ‖t • y‖ = ‖y‖ := inv_injective (Real.exp_injective he)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hn
  have hpos := norm_pos_iff.2 hy
  have : t = 1 := mul_right_cancel₀ hpos.ne' (hn.trans (one_mul _).symm)
  rw [this, one_smul]

/-- **`α_h(A_h(a')) = a'`**, when `A_h(a')` is admissible. -/
lemma h257_α_A (hh : 0 ≤ h) {a : ℂ} (hok : h257_Ok h (h257_A h a)) :
    h257_α h (h257_A h a) = a := by
  by_cases ha : a = 0
  · simp [ha]
  have hA := h257_A_ne hh ha
  set t : ℝ := (1 + (‖h257_A h a‖ * em257_E (h257_A h a)) *
    h257_ℓ (-(2 * h)) (em257_E (h257_A h a)))⁻¹ *
    (1 + (‖a‖ * em257_E a) * h257_ℓ (2 * h) (em257_E a))⁻¹ with ht_def
  have ht : 0 < t := mul_pos (inv_pos.2 (h257_factorα_pos hok))
    (inv_pos.2 (h257_factorA_pos hh a))
  have e : h257_α h (h257_A h a) = t • a := by
    rw [ht_def, ← smul_smul]; rfl
  rw [e]
  refine h257_eq_of_exp ha ht ?_
  rw [← e, h257_exp_α hok hA, h257_exp_A hh ha]; ring

/-- **`A_h(α_h(a)) = a`** for admissible `a`. -/
lemma h257_A_α (hh : 0 ≤ h) {a : ℂ} (hok : h257_Ok h a) : h257_A h (h257_α h a) = a := by
  by_cases ha : a = 0
  · simp [ha]
  have hα := h257_α_ne hok ha
  set t : ℝ := (1 + (‖h257_α h a‖ * em257_E (h257_α h a)) *
    h257_ℓ (2 * h) (em257_E (h257_α h a)))⁻¹ *
    (1 + (‖a‖ * em257_E a) * h257_ℓ (-(2 * h)) (em257_E a))⁻¹ with ht_def
  have ht : 0 < t := mul_pos (inv_pos.2 (h257_factorA_pos hh _))
    (inv_pos.2 (h257_factorα_pos hok))
  have e : h257_A h (h257_α h a) = t • a := by
    rw [ht_def, ← smul_smul]; rfl
  rw [e]
  refine h257_eq_of_exp ha ht ?_
  rw [← e, h257_exp_A hh hα, h257_exp_α hok ha]; ring

end Maps

/-! ## 3. The discs -/

section Discs

variable {h : ℝ}

/-- `ε' = |α_h(ε)|`, the radius of the disc of `a'` corresponding to `|a| < ε`. -/
def h257_εs (h ε : ℝ) : ℝ := ‖h257_α h (ε : ℂ)‖

lemma h257_exp_inv_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.exp x⁻¹ < Real.exp y⁻¹ ↔ y < x := by
  rw [Real.exp_lt_exp, inv_lt_inv₀ hx hy]

variable (hh : 0 ≤ h) {ε : ℝ} (hε : 0 < ε) (hερ : ε ≤ h257_ρ h)
include hh hε hερ

lemma h257_ok_ε : h257_Ok h (ε : ℂ) := by
  refine h257_ok_of_le hh ?_
  rw [Complex.norm_real, Real.norm_of_nonneg hε.le]; exact hερ

/-- `e^{1/ε'} = e^{1/ε} - 2h`. -/
lemma h257_exp_εs : Real.exp (h257_εs h ε)⁻¹ = Real.exp ε⁻¹ - 2 * h := by
  have hne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  rw [h257_εs, h257_exp_α (h257_ok_ε hh hε hερ) hne, Complex.norm_real,
    Real.norm_of_nonneg hε.le]

lemma h257_εs_pos : 0 < h257_εs h ε := by
  have hne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  exact norm_pos_iff.2 (h257_α_ne (h257_ok_ε hh hε hερ) hne)

/-- `ε' ≤ 1/3`. -/
lemma h257_εs_le : h257_εs h ε ≤ 1 / 3 := by
  have h1 := h257_exp_εs hh hε hερ
  have hne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  have h2 := (h257_ok_ε hh hε hερ).resolve_left hne
  rw [Complex.norm_real, Real.norm_of_nonneg hε.le] at h2
  have hp := h257_εs_pos hh hε hερ
  have h3 : Real.exp 3 ≤ Real.exp (h257_εs h ε)⁻¹ := by linarith
  rw [Real.exp_le_exp, le_inv_comm₀ (by norm_num) hp] at h3
  linarith

/-- `|a| < ε` gives `|α_h(a)| < ε'`. -/
lemma h257_norm_α_lt {a : ℂ} (ha : ‖a‖ < ε) : ‖h257_α h a‖ < h257_εs h ε := by
  by_cases h0 : a = 0
  · simp [h0, h257_εs_pos hh hε hερ]
  have hok : h257_Ok h a := h257_ok_of_le hh (ha.le.trans hερ)
  have hpos := norm_pos_iff.2 h0
  have hα := norm_pos_iff.2 (h257_α_ne hok h0)
  rw [← h257_exp_inv_lt (h257_εs_pos hh hε hερ) hα, h257_exp_α hok h0,
    h257_exp_εs hh hε hερ]
  have := (h257_exp_inv_lt hε hpos).2 ha
  linarith

/-- `|a'| < ε'` gives `|A_h(a')| < ε`. -/
lemma h257_norm_A_lt {a : ℂ} (ha : ‖a‖ < h257_εs h ε) : ‖h257_A h a‖ < ε := by
  by_cases h0 : a = 0
  · simp [h0, hε]
  have hpos := norm_pos_iff.2 h0
  have hA := norm_pos_iff.2 (h257_A_ne hh h0)
  rw [← h257_exp_inv_lt hε hA, h257_exp_A hh h0]
  have := (h257_exp_inv_lt (h257_εs_pos hh hε hερ) hpos).2 ha
  rw [h257_exp_εs hh hε hερ] at this
  linarith

/-- For `|a'| < ε'`, `A_h(a')` is admissible, so `α_h(A_h(a')) = a'`. -/
lemma h257_ok_A {a : ℂ} (ha : ‖a‖ < h257_εs h ε) : h257_Ok h (h257_A h a) :=
  h257_ok_of_le hh ((h257_norm_A_lt hh hε hερ ha).le.trans hερ)

end Discs

end GWMemoir.Neck.Trans257
