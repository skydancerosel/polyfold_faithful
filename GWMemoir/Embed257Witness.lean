import GWMemoir.CutoffChange257

/-!
# Theorem 2.57: a translation family with `c ≠ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58).

A translation-rotation family `φ⁺(s,t) = (s + c, t + θ⁺)`, `φ⁻(s',t') = (s' - c, t' + θ⁻)` maps
the middle circle of `Z_a` to the middle circle of `Z'_b`, so that `R(b) = R(a) + 2c` for `a ≠ 0`
(`tr257_len`).  For `c ≠ 0` this needs a smooth `b(a)` with `φ(|b|) = φ(|a|) + 2c`, `φ` the
exponential gluing profile `φ(r) = e^{1/r} - e`.  This file constructs such a family.

**The construction.**  Put `E(a) = e^{-1/|a|}` (`E(0) = 0`) and, for `c₀ > 0`,
`ν(a) = 2c₀ |a| E(a)`, `b(a) = a / (1 + ν(a))`.  Then `1/|b| = 1/|a| + 2c₀ E(a)`, so
`e^{1/|b|} = e^{1/|a|} e^{2c₀E(a)}` and

  `R(b) - R(a) = e^{1/|a|}(e^{2c₀ E} - 1) = (e^{2c₀ E} - 1)/E = 2 c(a)`,
  `c(a) = k(E(a))`, `k(x) = (e^{2c₀x} - 1)/(2x)`, `k(0) = c₀`.

`b` has the same argument as `a`, so `ϑ(b) = ϑ(a)` and `θ^± = 0`.

**Smoothness.**  `E` and `|a| E` are smooth on `ℂ` although `|a|` is not: they are
`g(|a|²)` with `g(u) = P(u^{-1/2}) e^{-u^{-1/2}}` (`em257_contDiff_g`, by the method of
`expNegInvGlue.contDiff`: the derivative of `g_P` is `g_Q`, `Q = X³(P - P')/2`) and
`u^{1/2} e^{-u^{-1/2}}` (`em257_contDiff_f`, whose derivative is `g_{(X + X²)/2}`).  The function
`k` is the real part of the slope `dslope (z ↦ e^{2c₀ z}) 0`, which is entire
(`differentiableOn_dslope`).

## Main results

* `em257_shiftData c₀`: the data of Theorem 2.57 (`tr257_Data ℝ`) with these `b` and
  `φ⁺(z) = z + c(a)`, `φ⁻(z) = z - c(a)`, `ε = 1/2`, `V = ℝ`,
  `H = c₀ e^{2c₀} + 1`.
* `em257_shiftData_isTransRot`: it is a translation-rotation family.
* `em257_c_zero : em257_c c₀ 0 = c₀` (so `c ≠ 0` for `c₀ = 1`, `em257_shiftData_c_ne`), and
  `em257_len`: `R(b(a)) = R(a) + 2c(a)` for `a ≠ 0`.
* `em257_shiftData_theorem`: Theorem 2.57 for this family, with `δ_m = m + 1` and two
  different cut-offs.  (`GWMemoir.Embed257Loc.em257_shiftData_pull` proves it again through the
  one-sided pull-backs.)
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev Polynomial
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

namespace Trans257

/-! ## 1. Flat functions of `|a|` -/

section Flat

/-- `g_P(u) = P(u^{-1/2}) e^{-u^{-1/2}}` for `u > 0`, and `0` for `u ≤ 0`. -/
def em257_g (p : ℝ[X]) (u : ℝ) : ℝ := p.eval (Real.sqrt u)⁻¹ * expNegInvGlue (Real.sqrt u)

lemma em257_continuous_g (p : ℝ[X]) : Continuous (em257_g p) :=
  (expNegInvGlue.continuous_polynomial_eval_inv_mul p).comp Real.continuous_sqrt

lemma em257_g_of_nonpos (p : ℝ[X]) {u : ℝ} (hu : u ≤ 0) : em257_g p u = 0 := by
  simp [em257_g, Real.sqrt_eq_zero'.2 hu]

/-- The derivative of `g_P` is `g_Q`, `Q = X³ (P - P') / 2`. -/
lemma em257_hasDerivAt_g (p : ℝ[X]) (u : ℝ) :
    HasDerivAt (em257_g p) (em257_g (C (1 / 2 : ℝ) * X ^ 3 * (p - derivative p)) u) u := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (fun y hy => ?_)
    (em257_continuous_g p).continuousAt
    (em257_continuous_g _).continuousAt u
  rcases lt_or_gt_of_ne hy with hy | hy
  · rw [em257_g_of_nonpos _ hy.le]
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hy] with z hz
    exact em257_g_of_nonpos p hz.le
  · have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
    have h1 := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p (Real.sqrt y)).comp y
      (Real.hasDerivAt_sqrt hy.ne')
    refine (h1 : HasDerivAt (em257_g p) _ y).congr_deriv ?_
    simp only [em257_g, eval_mul, eval_C, eval_pow, eval_X, eval_sub]
    field_simp

/-- **`g_P` is smooth.** -/
theorem em257_contDiff_g (p : ℝ[X]) : ContDiff ℝ ∞ (em257_g p) := by
  refine contDiff_infty.2 fun m => ?_
  induction m generalizing p with
  | zero => exact contDiff_zero.2 (em257_continuous_g p)
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun u => (em257_hasDerivAt_g p u).differentiableAt,
      by simp, ?_⟩
    have e : deriv (em257_g p) = em257_g (C (1 / 2 : ℝ) * X ^ 3 * (p - derivative p)) :=
      funext fun u => (em257_hasDerivAt_g p u).deriv
    rw [e]
    exact ih _

/-- `f(u) = u^{1/2} e^{-u^{-1/2}}` for `u > 0`, and `0` for `u ≤ 0`. -/
def em257_f (u : ℝ) : ℝ := Real.sqrt u * expNegInvGlue (Real.sqrt u)

lemma em257_continuous_f : Continuous em257_f :=
  Real.continuous_sqrt.mul (expNegInvGlue.continuous_polynomial_eval_inv_mul 1 |>.comp
    Real.continuous_sqrt |>.congr fun u => by simp)

lemma em257_hasDerivAt_f (u : ℝ) :
    HasDerivAt em257_f (em257_g (C (1 / 2 : ℝ) * (X + X ^ 2)) u) u := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (fun y hy => ?_) em257_continuous_f.continuousAt
    (em257_continuous_g _).continuousAt u
  rcases lt_or_gt_of_ne hy with hy | hy
  · rw [em257_g_of_nonpos _ hy.le]
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hy] with z hz
    simp [em257_f, Real.sqrt_eq_zero'.2 hz.le]
  · have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
    have h0 := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (Real.sqrt y)
    simp only [eval_one, one_mul] at h0
    have h1 := ((Real.hasDerivAt_sqrt hy.ne').mul (h0.comp y (Real.hasDerivAt_sqrt hy.ne')))
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z => rfl)).congr_deriv ?_
    simp only [em257_g, eval_mul, eval_C, eval_pow, eval_X, eval_add, derivative_one,
      sub_zero, mul_one, Function.comp]
    field_simp

/-- **`f` is smooth.** -/
theorem em257_contDiff_f : ContDiff ℝ ∞ em257_f := by
  refine contDiff_infty.2 fun m => ?_
  cases m with
  | zero => exact contDiff_zero.2 em257_continuous_f
  | succ m =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun u => (em257_hasDerivAt_f u).differentiableAt,
      by simp, ?_⟩
    have e : deriv em257_f = em257_g (C (1 / 2 : ℝ) * (X + X ^ 2)) :=
      funext fun u => (em257_hasDerivAt_f u).deriv
    rw [e]
    exact (em257_contDiff_g _).of_le (by exact_mod_cast le_top)

/-- `E(a) = e^{-1/|a|}` (`E(0) = 0`). -/
def em257_E (a : ℂ) : ℝ := expNegInvGlue ‖a‖

lemma em257_E_eq (a : ℂ) : em257_E a = em257_g 1 (‖a‖ ^ 2) := by
  simp [em257_E, em257_g, Real.sqrt_sq (norm_nonneg a)]

/-- **`E` is smooth on `ℂ`.** -/
theorem em257_contDiff_E : ContDiff ℝ ∞ em257_E := by
  have : em257_E = fun a => em257_g 1 (‖a‖ ^ 2) := funext em257_E_eq
  rw [this]
  exact (em257_contDiff_g 1).comp (contDiff_norm_sq ℝ)

/-- **`a ↦ |a| E(a)` is smooth on `ℂ`.** -/
theorem em257_contDiff_normE : ContDiff ℝ ∞ fun a : ℂ => ‖a‖ * em257_E a := by
  have : (fun a : ℂ => ‖a‖ * em257_E a) = fun a => em257_f (‖a‖ ^ 2) := funext fun a => by
    simp [em257_f, em257_E, Real.sqrt_sq (norm_nonneg a)]
  rw [this]
  exact em257_contDiff_f.comp (contDiff_norm_sq ℝ)

lemma em257_E_nonneg (a : ℂ) : 0 ≤ em257_E a := expNegInvGlue.nonneg _

lemma em257_E_pos {a : ℂ} (ha : a ≠ 0) : 0 < em257_E a :=
  expNegInvGlue.pos_of_pos (norm_pos_iff.2 ha)

lemma em257_E_of_ne {a : ℂ} (ha : a ≠ 0) : em257_E a = Real.exp (-‖a‖⁻¹) := by
  simp [em257_E, expNegInvGlue, not_le.2 (norm_pos_iff.2 ha)]

lemma em257_E_le_one (a : ℂ) : em257_E a ≤ 1 := by
  by_cases ha : a = 0
  · simp [em257_E, ha]
  · rw [em257_E_of_ne ha, Real.exp_le_one_iff]
    exact neg_nonpos.2 (inv_nonneg.2 (norm_nonneg a))

end Flat

/-! ## 2. The parameter `b(a)` and the translation length `c(a)` -/

section Family

variable (c₀ : ℝ)

/-- `ν(a) = 2c₀ |a| E(a)`. -/
def em257_ν (a : ℂ) : ℝ := 2 * c₀ * (‖a‖ * em257_E a)

/-- **`b(a) = a / (1 + ν(a))`.** -/
def em257_b (a : ℂ) : ℂ := ((1 + em257_ν c₀ a)⁻¹ : ℝ) • a

/-- `F(z) = e^{2c₀ z}`. -/
def em257_F (z : ℂ) : ℂ := Complex.exp (2 * c₀ * z)

/-- **`c(a) = k(E(a))`**, `k(x) = (e^{2c₀ x} - 1)/(2x)`, `k(0) = c₀`. -/
def em257_c (a : ℂ) : ℝ := (dslope (em257_F c₀) 0 (em257_E a : ℂ)).re / 2

variable {c₀}

lemma em257_ν_nonneg (hc₀ : 0 ≤ c₀) (a : ℂ) : 0 ≤ em257_ν c₀ a :=
  mul_nonneg (by positivity) (mul_nonneg (norm_nonneg a) (em257_E_nonneg a))

lemma em257_contDiff_ν : ContDiff ℝ ∞ (em257_ν c₀) :=
  contDiff_const.mul em257_contDiff_normE

lemma em257_contDiff_b (hc₀ : 0 ≤ c₀) : ContDiff ℝ ∞ (em257_b c₀) :=
  ((contDiff_const.add em257_contDiff_ν).inv fun a => by
    linarith [em257_ν_nonneg hc₀ a]).smul contDiff_id

lemma em257_b_zero : em257_b c₀ 0 = 0 := by simp [em257_b]

lemma em257_norm_b (hc₀ : 0 ≤ c₀) (a : ℂ) : ‖em257_b c₀ a‖ = ‖a‖ / (1 + em257_ν c₀ a) := by
  have h := em257_ν_nonneg hc₀ a
  rw [em257_b, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith))]
  ring

lemma em257_norm_b_le (hc₀ : 0 ≤ c₀) (a : ℂ) : ‖em257_b c₀ a‖ ≤ ‖a‖ := by
  rw [em257_norm_b hc₀]
  exact div_le_self (norm_nonneg a) (by linarith [em257_ν_nonneg hc₀ a])

lemma em257_b_ne (hc₀ : 0 ≤ c₀) {a : ℂ} (ha : a ≠ 0) : em257_b c₀ a ≠ 0 := by
  have h := em257_ν_nonneg hc₀ a
  rw [em257_b]
  exact smul_ne_zero (inv_ne_zero (by linarith)) ha

/-- `b(a)` has the argument of `a`. -/
lemma em257_twist_b (hc₀ : 0 ≤ c₀) (a : ℂ) : glTwist (em257_b c₀ a) = glTwist a := by
  have h := em257_ν_nonneg hc₀ a
  have e : em257_b c₀ a = (((1 + em257_ν c₀ a)⁻¹ : ℝ) : ℂ) * a := by
    rw [em257_b, Complex.real_smul]
  rw [glTwist, glTwist, e, Complex.arg_real_mul a (inv_pos.2 (by linarith))]

lemma em257_differentiable_dslope : Differentiable ℂ (dslope (em257_F c₀) 0) := by
  have hF : Differentiable ℂ (em257_F c₀) := fun z =>
    ((differentiableAt_const _).mul differentiableAt_id).cexp
  have := (Complex.differentiableOn_dslope (f := em257_F c₀) (s := univ) (c := 0) Filter.univ_mem).2
    hF.differentiableOn
  exact fun z => (this z (mem_univ z)).differentiableAt Filter.univ_mem

lemma em257_contDiff_c : ContDiff ℝ ∞ (em257_c c₀) := by
  have h1 : ContDiff ℝ ∞ (dslope (em257_F c₀) 0) :=
    (em257_differentiable_dslope.contDiff (n := ∞)).restrict_scalars ℝ
  have h2 : ContDiff ℝ ∞ fun a : ℂ => (em257_E a : ℂ) :=
    Complex.ofRealCLM.contDiff.comp em257_contDiff_E
  exact (Complex.reCLM.contDiff.comp (h1.comp h2)).div_const 2

/-- `c(0) = c₀`. -/
theorem em257_c_zero : em257_c c₀ 0 = c₀ := by
  have hE : em257_E 0 = 0 := by simp [em257_E]
  have hd : HasDerivAt (em257_F c₀) (Complex.exp (2 * c₀ * 0) * (2 * c₀ * 1)) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_mul (2 * (c₀ : ℂ))).cexp
  rw [em257_c, hE, Complex.ofReal_zero, dslope_same, hd.deriv]
  simp

/-- `c(a) = (e^{2c₀E} - 1)/(2E)` for `a ≠ 0`. -/
lemma em257_c_of_ne {a : ℂ} (ha : a ≠ 0) :
    em257_c c₀ a = (Real.exp (2 * c₀ * em257_E a) - 1) / (2 * em257_E a) := by
  have hE := em257_E_pos ha
  have hne : (em257_E a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hE.ne'
  rw [em257_c, dslope_of_ne _ hne, slope_def_field]
  simp only [em257_F, mul_zero, Complex.exp_zero, sub_zero]
  have e : Complex.exp (2 * c₀ * (em257_E a : ℂ)) = ((Real.exp (2 * c₀ * em257_E a) : ℝ) : ℂ) := by
    push_cast; ring_nf
  rw [e, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
  field_simp

/-- `(e^y - 1)/y ≤ e^y` for `y > 0`. -/
lemma em257_exp_sub_one_le {y : ℝ} (hy : 0 < y) : (Real.exp y - 1) / y ≤ Real.exp y := by
  rw [div_le_iff₀ hy]
  have h := Real.add_one_le_exp (-y)
  have h2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos y]

lemma em257_c_nonneg (hc₀ : 0 ≤ c₀) (a : ℂ) : 0 ≤ em257_c c₀ a := by
  by_cases ha : a = 0
  · rw [ha, em257_c_zero]; exact hc₀
  · rw [em257_c_of_ne ha]
    have hE := em257_E_pos ha
    have : 1 ≤ Real.exp (2 * c₀ * em257_E a) := Real.one_le_exp (by positivity)
    exact div_nonneg (by linarith) (by positivity)

/-- `c(a) ≤ c₀ e^{2c₀}`. -/
lemma em257_c_le (hc₀ : 0 < c₀) (a : ℂ) : em257_c c₀ a ≤ c₀ * Real.exp (2 * c₀) := by
  by_cases ha : a = 0
  · rw [ha, em257_c_zero]
    exact le_mul_of_one_le_right hc₀.le (Real.one_le_exp (by positivity))
  · rw [em257_c_of_ne ha]
    have hE := em257_E_pos ha
    have hy : 0 < 2 * c₀ * em257_E a := by positivity
    have h1 := em257_exp_sub_one_le hy
    have h2 : Real.exp (2 * c₀ * em257_E a) ≤ Real.exp (2 * c₀) := Real.exp_le_exp.2 (by
      have := em257_E_le_one a
      nlinarith)
    have e : (Real.exp (2 * c₀ * em257_E a) - 1) / (2 * em257_E a) =
        c₀ * ((Real.exp (2 * c₀ * em257_E a) - 1) / (2 * c₀ * em257_E a)) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) hc₀.le

/-- **`R(b(a)) = R(a) + 2c(a)`** for `a ≠ 0`. -/
theorem em257_len (hc₀ : 0 ≤ c₀) {a : ℂ} (ha : a ≠ 0) :
    glLength (em257_b c₀ a) = glLength a + 2 * em257_c c₀ a := by
  have hE := em257_E_pos ha
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hν := em257_ν_nonneg hc₀ a
  have hb : ‖em257_b c₀ a‖⁻¹ = ‖a‖⁻¹ + 2 * c₀ * em257_E a := by
    rw [em257_norm_b hc₀, inv_div, em257_ν]
    field_simp
  rw [glLength, glLength, expProfile, expProfile, hb, Real.exp_add, em257_c_of_ne ha]
  have hEe : em257_E a * Real.exp ‖a‖⁻¹ = 1 := by
    rw [em257_E_of_ne ha, ← Real.exp_add]; simp
  field_simp
  simp only [one_div]
  linear_combination (Real.exp (2 * c₀ * em257_E a) - 1) * hEe

end Family

/-! ## 3. The data -/

section Data

variable {c₀ : ℝ}

/-- **A translation family with `c ≠ 0`**: `b(a) = a/(1 + ν(a))`, `φ⁺(z) = z + c(a)`,
`φ⁻(z) = z - c(a)`, `V = ℝ`, `ε = 1/2`, `H = c₀ e^{2c₀} + 1`. -/
def em257_shiftData (c₀ : ℝ) (hc₀ : 0 < c₀) : tr257_Data ℝ where
  ε := 1 / 2
  ε_pos := by norm_num
  ε_le := le_rfl
  V := univ
  isOpen_V := isOpen_univ
  b p := em257_b c₀ p.1
  b_smooth := ((em257_contDiff_b hc₀.le).comp contDiff_fst).contDiffOn
  b_zero _ _ := em257_b_zero
  b_lt p hp := lt_of_le_of_lt (em257_norm_b_le hc₀.le p.1) hp.1
  b_ne _ _ h := em257_b_ne hc₀.le h
  Fp p z := z + (em257_c c₀ p.1 : ℂ)
  Fm p z := z - (em257_c c₀ p.1 : ℂ)
  Fp_smooth := by
    have : ContDiff ℝ ∞ (fun q : (ℂ × ℝ) × ℂ => q.2 + (em257_c c₀ q.1.1 : ℂ)) :=
      contDiff_snd.add (Complex.ofRealCLM.contDiff.comp
        (em257_contDiff_c.comp (contDiff_fst.comp contDiff_fst)))
    exact this.contDiffOn
  Fm_smooth := by
    have : ContDiff ℝ ∞ (fun q : (ℂ × ℝ) × ℂ => q.2 - (em257_c c₀ q.1.1 : ℂ)) :=
      contDiff_snd.sub (Complex.ofRealCLM.contDiff.comp
        (em257_contDiff_c.comp (contDiff_fst.comp contDiff_fst)))
    exact this.contDiffOn
  Fp_holo _ _ := (differentiable_id.add_const _).differentiableOn
  Fm_holo _ _ := (differentiable_id.sub_const _).differentiableOn
  Fp_per _ _ := by ring
  Fm_per _ _ := by ring
  Fp_inj _ _ z _ w _ := by
    rintro ⟨k, hk⟩
    exact ⟨k, by linear_combination hk⟩
  Fm_inj _ _ z _ w _ := by
    rintro ⟨k, hk⟩
    exact ⟨k, by linear_combination hk⟩
  Fp_maps p _ z hz := by
    have hc := em257_c_nonneg hc₀.le p.1
    refine ⟨by simp; linarith [hz.1], ?_⟩
    rcases hz.2 with h | h
    · left; rw [h, em257_b_zero]
    · by_cases ha : p.1 = 0
      · left; rw [ha, em257_b_zero]
      · right
        rw [em257_len hc₀.le ha]
        simp; linarith
  Fm_maps p _ z hz := by
    have hc := em257_c_nonneg hc₀.le p.1
    refine ⟨by simp; linarith [hz.1], ?_⟩
    rcases hz.2 with h | h
    · left; rw [h, em257_b_zero]
    · by_cases ha : p.1 = 0
      · left; rw [ha, em257_b_zero]
      · right
        rw [em257_len hc₀.le ha]
        simp; linarith
  compat p _ ha z _ := ⟨0, by
    rw [em257_len hc₀.le ha, em257_twist_b hc₀.le]
    push_cast; ring⟩
  H := c₀ * Real.exp (2 * c₀) + 1
  H_pos := by positivity
  covP p _ w hw1 hw2 := by
    have hc := em257_c_nonneg hc₀.le p.1
    have hcH := em257_c_le hc₀ p.1
    refine ⟨w - (em257_c c₀ p.1 : ℂ), ⟨by simp; linarith, ?_⟩, 0, by push_cast; ring⟩
    rcases hw2 with h | h
    · exact Or.inl h
    · by_cases ha : p.1 = 0
      · exact Or.inl ha
      · right
        rw [em257_len hc₀.le ha] at h
        simp; linarith
  covM p _ _ w hw := by
    have hcH := em257_c_le hc₀ p.1
    refine ⟨w + (em257_c c₀ p.1 : ℂ), ⟨by simp; linarith, Or.inl ‹_›⟩, 0, by push_cast; ring⟩

/-- **The family is a translation-rotation family**, with `c(a, v) = c(a)`, `θ^± = 0`. -/
theorem em257_shiftData_isTransRot (hc₀ : 0 < c₀) :
    tr257_IsTransRot (em257_shiftData c₀ hc₀) (fun p => em257_c c₀ p.1) (fun _ => 0)
      (fun _ => 0) where
  c_smooth := (em257_contDiff_c.comp contDiff_fst).contDiffOn
  θp_smooth := contDiffOn_const
  θm_smooth := contDiffOn_const
  c_nonneg p _ := em257_c_nonneg hc₀.le p.1
  Fp_eq p _ z := by change z + _ = _; push_cast; ring
  Fm_eq p _ z := by change z - _ = _; push_cast; ring

/-- The translation length at `a = 0` is `c₀`; in particular it is not `0`. -/
theorem em257_shiftData_c_ne (hc₀ : 0 < c₀) : em257_c c₀ 0 ≠ 0 := by
  rw [em257_c_zero]; exact hc₀.ne'

/-- At `a = 0` the map `φ⁺_{(0,v)}` is the translation by `c₀`: `φ⁺(1) = 1 + c₀`. -/
theorem em257_shiftData_Fp_zero (hc₀ : 0 < c₀) (v : ℝ) :
    (em257_shiftData c₀ hc₀).Fp (0, v) 1 = 1 + c₀ := by
  change 1 + (em257_c c₀ 0 : ℂ) = _
  rw [em257_c_zero]

/-- **Theorem 2.57 for the translation family with `c ≠ 0`** (`c₀ = 1`), with `δ_m = m + 1` and
two different cut-offs `β = stdCutoff`, `β' = cc257_altCutoff`. -/
theorem em257_shiftData_theorem :
    MemoirTheorem257 (fun m : ℕ => (m : ℝ) + 1) (by positivity)
      (fun i j h => by simp only; exact_mod_cast Nat.add_lt_add_right h 1)
      isCutoff_stdCutoff cc257_isCutoff_alt (em257_shiftData 1 one_pos) :=
  memoir_theorem_2_57_transRot_two_cutoffs _ _ _ isCutoff_stdCutoff cc257_isCutoff_alt
    (by norm_num) (em257_shiftData_isTransRot one_pos)

end Data

end Trans257

end GWMemoir.Neck
