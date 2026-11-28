import GWMemoir.NeckNegTuple

/-!
# The model with growth on `ℝ × S¹`: the circle modes one at a time

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.16 (p. 110),
for the whole range `0 < δ < 2π`.

For mean-zero test functions `f, g` on `ℝ × S¹` and `|a| ≤ δ`, put `h = g - i f`. The pair
`P = ∂_s f + ∂_t g + a f`, `Q = ∂_s g - ∂_t f + a g` is `Q - i P = ∂_s h - i ∂_t h + a h`, so the
`n`-th Fourier coefficient in `t`, `ĥ_n(s)`, solves the ordinary differential equation
`ĥ_n' + (2πn + a) ĥ_n = (Q - iP)^_n`. For `n ≠ 0` the coefficient `2πn + a(s)` keeps the sign of
`n` and has modulus `≥ 2π - δ`, which gives `(2π - δ)² ∫ |ĥ_n|² ≤ ∫ |(Q - iP)^_n|²`
(`ode_gap`). Summing over `n` (Parseval on each circle) gives the gap on the cylinder:

* **`cyl_gap_modes`**: `(2π - δ)² ∫ f² + g² ≤ ∫ P² + Q²`, for `0 < δ < 2π`.
* `pair_perp_H1_modes`, `tuple_perp_modes`, **`exists_test_estimate_neg_modes`**: the estimate
  `∑_k ‖v_k‖²_{H¹} ≤ C (∑_k ‖(L v)_k‖² + ∑_k [v_k]_0²)` for test tuples, `0 < δ < 2π`.

In `NeckNegTests` the modes `≠ 0` are treated together, through the cross term
`2 ∫ a (f ∂_s f + g ∂_s g)`, which needs `δ < π`. Here that cross term is used only to bound
`∂_s`, after the `L²` bound is known.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Real
open Set Function Filter MeasureTheory Complex
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.NeckNeg

/-! ## 1. One mode: an ordinary differential equation on the line -/

section ODE

lemma integral_two_mul_deriv_eq_zero {F F' : ℝ → ℝ} {R : ℝ} (hF : ∀ s, HasDerivAt F (F' s) s)
    (hF' : Continuous F') (hFz : ∀ s, R < |s| → F s = 0) :
    ∫ s, 2 * F s * F' s = 0 := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun s => (hF s).continuousAt
  set T := max R 0 + 1 with hT
  have hRT : R < T := by have := le_max_left R 0; linarith
  have hT0 : 0 < T := by have := le_max_right R 0; linarith
  have hderiv : ∀ s, HasDerivAt (fun s => F s * F s) (2 * F s * F' s) s := fun s =>
    ((hF s).mul (hF s)).congr_deriv (by ring)
  have cD : Continuous fun s => 2 * F s * F' s := by fun_prop
  rw [← iint_eq_int hRT (fun s h => by simp [hFz s h]),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (cD.intervalIntegrable _ _)]
  rw [hFz T (by rw [abs_of_pos hT0]; exact hRT),
    hFz (-T) (by rw [abs_neg, abs_of_pos hT0]; exact hRT)]
  ring

/-- **The gap for one mode**: for `F` vanishing for `|s| > R` and `c` with `c ≥ d` everywhere or
`c ≤ -d` everywhere (`d > 0`), `d² ∫ F² ≤ ∫ (F' + c F)²`. With `G = F' + c F`,
`G² - d² F² ∓ 2 d F F' = (G ∓ d F)² ± 2 d (c ∓ d) F² ≥ 0`, and `∫ F F' = 0`. -/
theorem ode_gap {c : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (hc : Continuous c)
    (hcd : (∀ s, d ≤ c s) ∨ (∀ s, c s ≤ -d)) {F F' : ℝ → ℝ} {R : ℝ}
    (hF : ∀ s, HasDerivAt F (F' s) s) (hF' : Continuous F')
    (hFz : ∀ s, R < |s| → F s = 0) (hF'z : ∀ s, R < |s| → F' s = 0) :
    d ^ 2 * ∫ s, F s ^ 2 ≤ ∫ s, (F' s + c s * F s) ^ 2 := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun s => (hF s).continuousAt
  have h0 := integral_two_mul_deriv_eq_zero hF hF' hFz
  have iF2 : Integrable fun s => F s ^ 2 :=
    integrable_of_vanish (R := R) (by fun_prop) (fun s h => by simp [hFz s h])
  have iFF : Integrable fun s => 2 * F s * F' s :=
    integrable_of_vanish (R := R) (by fun_prop) (fun s h => by simp [hFz s h])
  have iG : Integrable fun s => (F' s + c s * F s) ^ 2 :=
    integrable_of_vanish (R := R) (by fun_prop) (fun s h => by simp [hFz s h, hF'z s h])
  rcases hcd with hcd | hcd
  · have := integral_mono ((iF2.const_mul (d ^ 2)).add (iFF.const_mul d)) iG fun s => by
      simp only [Pi.add_apply]
      have e : (F' s + c s * F s) ^ 2 - (d ^ 2 * F s ^ 2 + d * (2 * F s * F' s)) =
          (F' s + c s * F s - d * F s) ^ 2 + 2 * d * (c s - d) * F s ^ 2 - 0 := by ring
      have : 0 ≤ 2 * d * (c s - d) * F s ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith [hcd s])) (sq_nonneg _)
      nlinarith [sq_nonneg (F' s + c s * F s - d * F s)]
    simp only [Pi.add_apply] at this
    rw [integral_add (iF2.const_mul _) (iFF.const_mul _), integral_const_mul, integral_const_mul,
      h0, mul_zero, add_zero] at this
    exact this
  · have := integral_mono ((iF2.const_mul (d ^ 2)).sub (iFF.const_mul d)) iG fun s => by
      simp only [Pi.sub_apply]
      have e : (F' s + c s * F s) ^ 2 - (d ^ 2 * F s ^ 2 - d * (2 * F s * F' s)) =
          (F' s + c s * F s + d * F s) ^ 2 - 2 * d * (c s + d) * F s ^ 2 := by ring
      have : 0 ≤ -(2 * d * (c s + d) * F s ^ 2) := by
        have : 0 ≤ 2 * d * (-(c s + d)) * F s ^ 2 :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith [hcd s])) (sq_nonneg _)
        linarith
      nlinarith [sq_nonneg (F' s + c s * F s + d * F s)]
    simp only [Pi.sub_apply] at this
    rw [integral_sub (iF2.const_mul _) (iFF.const_mul _), integral_const_mul, integral_const_mul,
      h0, mul_zero, sub_zero] at this
    exact this

lemma hasDerivAt_re_comp {F : ℝ → ℂ} {F' : ℂ} {s : ℝ} (h : HasDerivAt F F' s) :
    HasDerivAt (fun s => (F s).re) F'.re s :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h

lemma hasDerivAt_im_comp {F : ℝ → ℂ} {F' : ℂ} {s : ℝ} (h : HasDerivAt F F' s) :
    HasDerivAt (fun s => (F s).im) F'.im s :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h

lemma norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- **The gap for one complex mode**: `d² ∫ |F|² ≤ ∫ |F' + c F|²`, real and imaginary parts. -/
theorem ode_gap_C {c : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (hc : Continuous c)
    (hcd : (∀ s, d ≤ c s) ∨ (∀ s, c s ≤ -d)) {F F' : ℝ → ℂ} {R : ℝ}
    (hF : ∀ s, HasDerivAt F (F' s) s) (hF' : Continuous F')
    (hFz : ∀ s, R < |s| → F s = 0) (hF'z : ∀ s, R < |s| → F' s = 0) :
    d ^ 2 * ∫ s, ‖F s‖ ^ 2 ≤ ∫ s, ‖F' s + c s * F s‖ ^ 2 := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun s => (hF s).continuousAt
  have h1 := ode_gap hd hc hcd (F := fun s => (F s).re) (F' := fun s => (F' s).re) (R := R)
    (fun s => hasDerivAt_re_comp (hF s)) (by fun_prop)
    (fun s h => by simp [hFz s h]) (fun s h => by simp [hF'z s h])
  have h2 := ode_gap hd hc hcd (F := fun s => (F s).im) (F' := fun s => (F' s).im) (R := R)
    (fun s => hasDerivAt_im_comp (hF s)) (by fun_prop)
    (fun s h => by simp [hFz s h]) (fun s h => by simp [hF'z s h])
  have iR : Integrable fun s => (F s).re ^ 2 :=
    integrable_of_vanish (R := R) (by fun_prop) (fun s h => by simp [hFz s h])
  have iI : Integrable fun s => (F s).im ^ 2 :=
    integrable_of_vanish (R := R) (by fun_prop) (fun s h => by simp [hFz s h])
  have jR : Integrable fun s => ((F' s).re + c s * (F s).re) ^ 2 :=
    integrable_of_vanish (R := R) (by fun_prop) (fun s h => by simp [hFz s h, hF'z s h])
  have jI : Integrable fun s => ((F' s).im + c s * (F s).im) ^ 2 :=
    integrable_of_vanish (R := R) (by fun_prop) (fun s h => by simp [hFz s h, hF'z s h])
  have e1 : ∫ s, ‖F s‖ ^ 2 = (∫ s, (F s).re ^ 2) + ∫ s, (F s).im ^ 2 := by
    rw [← integral_add iR iI]
    exact integral_congr_ae (ae_of_all _ fun s => norm_sq_eq_re_im _)
  have e2 : ∫ s, ‖F' s + c s * F s‖ ^ 2 =
      (∫ s, ((F' s).re + c s * (F s).re) ^ 2) + ∫ s, ((F' s).im + c s * (F s).im) ^ 2 := by
    rw [← integral_add jR jI]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [norm_sq_eq_re_im, add_re, add_im, re_ofReal_mul, im_ofReal_mul]
  rw [e1, e2, mul_add]
  exact add_le_add h1 h2

end ODE

/-! ## 2. The Fourier coefficients in `t` of a test function -/

section Coeff

/-- The `n`-th Fourier coefficient of the circle `{s} × S¹`: `∫₀¹ e^{-2πint} φ(s, t) dt`. -/
def fcS (φ : ℝ × ℝ → ℝ) (n : ℤ) (s : ℝ) : ℂ :=
  fourierCoeffOn zero_lt_one (fun t => (φ (s, t) : ℂ)) n

variable {φ ψ : ℝ × ℝ → ℝ}

lemma continuous_slice_C (hφ : IsTest φ) (s : ℝ) : Continuous fun t : ℝ => (φ (s, t) : ℂ) :=
  continuous_ofReal.comp (hφ.smooth.continuous.comp (by fun_prop : Continuous fun t : ℝ => (s, t)))

lemma norm_fourier_one (n : ℤ) (t : ℝ) : ‖fourier n (t : AddCircle ((1 : ℝ) - 0))‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

/-- `∂_s ĥ_n = (∂_s h)^_n`. -/
lemma hasDerivAt_fcS (hφ : IsTest φ) (n : ℤ) (s : ℝ) :
    HasDerivAt (fcS φ n) (fcS (Ds φ) n s) s := by
  obtain ⟨C, hC⟩ := hφ.ds.bounded
  have hd : Differentiable ℝ φ := hφ.smooth.differentiable (by simp)
  have hfour : Continuous fun t : ℝ => fourier (-n) (t : AddCircle ((1 : ℝ) - 0)) :=
    (fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s' t => fourier (-n) (t : AddCircle ((1 : ℝ) - 0)) • ((φ (s', t) : ℝ) : ℂ))
    (F' := fun s' t => fourier (-n) (t : AddCircle ((1 : ℝ) - 0)) • ((Ds φ (s', t) : ℝ) : ℂ))
    (x₀ := s) (s := univ) (a := 0) (b := 1)
    (bound := fun _ => C) Filter.univ_mem
    (Eventually.of_forall fun s' => (hfour.smul (continuous_slice_C hφ s')).aestronglyMeasurable)
    ((hfour.smul (continuous_slice_C hφ s)).intervalIntegrable _ _)
    ((hfour.smul (continuous_slice_C hφ.ds s)).aestronglyMeasurable)
    (ae_of_all _ fun t _ x _ => by
      rw [norm_smul, norm_fourier_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hC _)
    intervalIntegrable_const
    (ae_of_all _ fun t _ x _ => by
      simpa only [smul_eq_mul] using ((hasDerivAt_s hd x t).ofReal_comp).const_mul
        (fourier (-n) (t : AddCircle ((1 : ℝ) - 0))))).2
  have e : fcS φ n = fun s' => (1 / ((1 : ℝ) - 0) : ℝ) •
      ∫ t in (0 : ℝ)..1, fourier (-n) (t : AddCircle ((1 : ℝ) - 0)) • ((φ (s', t) : ℝ) : ℂ) :=
    funext fun s' => by simp only [fcS, fourierCoeffOn_eq_integral]
  rw [e]
  simp only [fcS, fourierCoeffOn_eq_integral]
  exact key.const_smul (1 / ((1 : ℝ) - 0) : ℝ)

lemma differentiable_fcS (hφ : IsTest φ) (n : ℤ) : Differentiable ℝ (fcS φ n) :=
  fun s => (hasDerivAt_fcS hφ n s).differentiableAt

lemma continuous_fcS (hφ : IsTest φ) (n : ℤ) : Continuous (fcS φ n) :=
  (differentiable_fcS hφ n).continuous

lemma fcS_add (hφ : IsTest φ) (hψ : IsTest ψ) (n : ℤ) (s : ℝ) :
    fcS (fun x => φ x + ψ x) n s = fcS φ n s + fcS ψ n s := by
  simp only [fcS, fourierCoeffOn_eq_integral, ofReal_add, smul_add]
  rw [← smul_add, ← intervalIntegral.integral_add
    (intervalIntegrable_fourier_mul (continuous_slice_C hφ s) n)
    (intervalIntegrable_fourier_mul (continuous_slice_C hψ s) n)]

lemma fcS_sub (hφ : IsTest φ) (hψ : IsTest ψ) (n : ℤ) (s : ℝ) :
    fcS (fun x => φ x - ψ x) n s = fcS φ n s - fcS ψ n s := by
  have := fc_sub (continuous_slice_C hφ s) (continuous_slice_C hψ s) n
  simp only [fcS, ofReal_sub]
  exact this

lemma fcS_mul_s (c : ℝ → ℝ) (n : ℤ) (s : ℝ) :
    fcS (fun x => c x.1 * φ x) n s = c s * fcS φ n s := by
  simp only [fcS, ofReal_mul]
  exact fourierCoeffOn.const_mul _ _ n zero_lt_one

/-- `(∂_t h)^_n = 2πin ĥ_n`. -/
lemma fcS_Dt (hφ : IsTest φ) (n : ℤ) (s : ℝ) :
    fcS (Dt φ) n s = 2 * π * I * n * fcS φ n s := by
  have hd : Differentiable ℝ φ := hφ.smooth.differentiable (by simp)
  have hp : (φ (s, 1) : ℂ) = φ (s, 0) := by
    have := hφ.periodic s 0; rw [zero_add] at this; rw [this]
  exact fc_deriv (h := fun t => (φ (s, t) : ℂ)) (fun t => (hasDerivAt_t hd s t).ofReal_comp)
    (continuous_slice_C hφ.dt s) hp n

lemma fcS_zero_mode (φ : ℝ × ℝ → ℝ) (s : ℝ) : fcS φ 0 s = (cmean φ s : ℂ) := by
  simp only [fcS, fourierCoeffOn_eq_integral, neg_zero, fourier_zero, one_smul, cmean,
    intervalIntegral.integral_ofReal]
  simp

lemma fcS_vanish {R : ℝ} (hR : ∀ s t, R < |s| → φ (s, t) = 0) (n : ℤ) {s : ℝ} (hs : R < |s|) :
    fcS φ n s = 0 := by
  simp only [fcS, fourierCoeffOn_eq_integral, hR s _ hs, ofReal_zero, smul_zero,
    intervalIntegral.integral_zero]

end Coeff

/-! ## 3. Summing the modes: the gap on the cylinder -/

section Gap

/-- An abstract Parseval interchange: if `a_n(s)` sums to `A(s)`, `b_n(s)` to `B(s)`, and
`K ∫ a_n ≤ ∫ b_n` for every `n`, then `K ∫ A ≤ ∫ B`. -/
lemma sum_modes_le {a b : ℤ → ℝ → ℝ} {A B : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (ha0 : ∀ n s, 0 ≤ a n s) (hb0 : ∀ n s, 0 ≤ b n s)
    (hA : ∀ s, HasSum (fun n => a n s) (A s)) (hB : ∀ s, HasSum (fun n => b n s) (B s))
    (hai : ∀ n, Integrable (a n)) (hbi : ∀ n, Integrable (b n)) (hAi : Integrable A)
    (hBi : Integrable B) (hab : ∀ n, K * ∫ s, a n s ≤ ∫ s, b n s) :
    K * ∫ s, A s ≤ ∫ s, B s := by
  have hA0 : ∀ s, 0 ≤ A s := fun s => (hA s).nonneg (fun n => ha0 n s)
  have hB0 : ∀ s, 0 ≤ B s := fun s => (hB s).nonneg (fun n => hb0 n s)
  have key : ∀ {c : ℤ → ℝ → ℝ} {C : ℝ → ℝ}, (∀ n s, 0 ≤ c n s) →
      (∀ s, HasSum (fun n => c n s) (C s)) → (∀ n, Integrable (c n)) → Integrable C →
      ENNReal.ofReal (∫ s, C s) = ∑' n, ENNReal.ofReal (∫ s, c n s) := by
    intro c C hc0 hC hci hCi
    have hC0 : ∀ s, 0 ≤ C s := fun s => (hC s).nonneg (fun n => hc0 n s)
    rw [ofReal_integral_eq_lintegral_ofReal hCi (ae_of_all _ hC0)]
    have : ∀ s, ENNReal.ofReal (C s) = ∑' n, ENNReal.ofReal (c n s) := fun s => by
      rw [← (hC s).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => hc0 n s) (hC s).summable]
    simp_rw [this]
    rw [lintegral_tsum (fun n => (hci n).aemeasurable.ennreal_ofReal)]
    congr 1
    funext n
    rw [ofReal_integral_eq_lintegral_ofReal (hci n) (ae_of_all _ (hc0 n))]
  have hle : ENNReal.ofReal (K * ∫ s, A s) ≤ ENNReal.ofReal (∫ s, B s) := by
    rw [ENNReal.ofReal_mul hK, key ha0 hA hai hAi, key hb0 hB hbi hBi, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hab n)
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hB0)).1 hle

/-- `ĥ_n(s)` for `h = q - i p`. -/
def pc (p q : ℝ × ℝ → ℝ) (n : ℤ) (s : ℝ) : ℂ := fcS q n s - I * fcS p n s

variable {f g p q : ℝ × ℝ → ℝ}

/-- **Parseval on the circle `{s} × S¹`**: `∑_n |ĥ_n(s)|² = ∫₀¹ p² + q²`. -/
lemma hasSum_pc (hp : IsTest p) (hq : IsTest q) (s : ℝ) :
    HasSum (fun n => ‖pc p q n s‖ ^ 2) (∫ t in Ioc (0 : ℝ) 1, (p (s, t) ^ 2 + q (s, t) ^ 2)) := by
  have hc : Continuous fun t : ℝ => (q (s, t) : ℂ) - I * (p (s, t) : ℂ) :=
    (continuous_slice_C hq s).sub (continuous_const.mul (continuous_slice_C hp s))
  have P := hasSum_sq_fourierCoeffOn zero_lt_one (memLp_Ioc_of_continuous hc)
  simp only [sub_zero, inv_one, one_smul] at P
  have e1 : ∀ n, fourierCoeffOn zero_lt_one
      (fun t : ℝ => (q (s, t) : ℂ) - I * (p (s, t) : ℂ)) n = pc p q n s := fun n => by
    rw [fc_sub (g := fun t : ℝ => I * (p (s, t) : ℂ)) (continuous_slice_C hq s)
      (continuous_const.mul (continuous_slice_C hp s)),
      fourierCoeffOn.const_mul _ I n zero_lt_one]
    rfl
  simp only [e1] at P
  convert P using 1
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [norm_sq_sub_I]; ring

lemma hasDerivAt_pc (hp : IsTest p) (hq : IsTest q) (n : ℤ) (s : ℝ) :
    HasDerivAt (pc p q n) (pc (Ds p) (Ds q) n s) s :=
  (hasDerivAt_fcS hq n s).sub ((hasDerivAt_fcS hp n s).const_mul I)

lemma continuous_pc (hp : IsTest p) (hq : IsTest q) (n : ℤ) : Continuous (pc p q n) :=
  (continuous_fcS hq n).sub (continuous_const.mul (continuous_fcS hp n))

lemma pc_vanish (hp : IsTest p) (hq : IsTest q) : ∃ R, ∀ n s, R < |s| → pc p q n s = 0 := by
  obtain ⟨R1, h1⟩ := hp.bddSupp
  obtain ⟨R2, h2⟩ := hq.bddSupp
  refine ⟨max R1 R2, fun n s hs => ?_⟩
  simp only [pc, fcS_vanish h1 n (lt_of_le_of_lt (le_max_left _ _) hs),
    fcS_vanish h2 n (lt_of_le_of_lt (le_max_right _ _) hs), mul_zero, sub_zero]

/-- **The equation of one mode**: `(Q - iP)^_n = ĥ_n' + (a + 2πn) ĥ_n`. -/
lemma pc_L (hf : IsTest f) (hg : IsTest g) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (n : ℤ) (s : ℝ) :
    pc (fun x => Ds f x + Dt g x + a x.1 * f x) (fun x => Ds g x - Dt f x + a x.1 * g x) n s =
      pc (Ds f) (Ds g) n s + ((a s + 2 * π * n : ℝ) : ℂ) * pc f g n s := by
  simp only [pc]
  rw [fcS_add (φ := fun x => Ds f x + Dt g x) (ψ := fun x => a x.1 * f x) (hf.ds.add hg.dt)
      (hf.mul_s ha), fcS_add hf.ds hg.dt,
    fcS_add (φ := fun x => Ds g x - Dt f x) (ψ := fun x => a x.1 * g x) (isTest_sub' hg.ds hf.dt)
      (hg.mul_s ha), fcS_sub hg.ds hf.dt,
    fcS_mul_s, fcS_mul_s, fcS_Dt hf, fcS_Dt hg]
  push_cast
  linear_combination (-(2 * π * n * fcS g n s)) * I_sq

lemma pc_zero (hf0 : ∀ s, cmean f s = 0) (hg0 : ∀ s, cmean g s = 0) (s : ℝ) : pc f g 0 s = 0 := by
  simp [pc, fcS_zero_mode, hf0, hg0]

/-- **The gap on the cylinder, mode by mode**: for mean-zero test functions `f, g`, `|a| ≤ δ`
and `0 < δ < 2π`,
`(2π - δ)² ∫ f² + g² ≤ ∫ (∂_s f + ∂_t g + a f)² + (∂_s g - ∂_t f + a g)²`. -/
theorem cyl_gap_modes (hf : IsTest f) (hg : IsTest g) (hf0 : ∀ s, cmean f s = 0)
    (hg0 : ∀ s, cmean g s = 0) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {δ : ℝ} (hδ : 0 < δ)
    (h2π : δ < 2 * π) (hab : ∀ s, |a s| ≤ δ) :
    (2 * π - δ) ^ 2 * ∫ x, (f x ^ 2 + g x ^ 2) ∂cyl ≤
      ∫ x, ((Ds f x + Dt g x + a x.1 * f x) ^ 2 + (Ds g x - Dt f x + a x.1 * g x) ^ 2) ∂cyl := by
  set P : ℝ × ℝ → ℝ := fun x => Ds f x + Dt g x + a x.1 * f x with hPd
  set Q : ℝ × ℝ → ℝ := fun x => Ds g x - Dt f x + a x.1 * g x with hQd
  have hP : IsTest P := (hf.ds.add hg.dt).add (hf.mul_s ha)
  have hQ : IsTest Q := (isTest_sub' hg.ds hf.dt).add (hg.mul_s ha)
  have i1 : Integrable (fun x => f x ^ 2 + g x ^ 2) cyl := (tInt_sq hf).add (tInt_sq hg)
  have i2 : Integrable (fun x => P x ^ 2 + Q x ^ 2) cyl := (tInt_sq hP).add (tInt_sq hQ)
  change (2 * π - δ) ^ 2 * ∫ x, (f x ^ 2 + g x ^ 2) ∂cyl ≤ ∫ x, (P x ^ 2 + Q x ^ 2) ∂cyl
  rw [cyl, integral_prod _ i1, integral_prod _ i2]
  obtain ⟨R1, hR1⟩ := pc_vanish hf hg
  obtain ⟨R2, hR2⟩ := pc_vanish hP hQ
  obtain ⟨R3, hR3⟩ := pc_vanish hf.ds hg.ds
  have hd : 0 < 2 * π - δ := by linarith
  refine sum_modes_le (a := fun n s => ‖pc f g n s‖ ^ 2) (b := fun n s => ‖pc P Q n s‖ ^ 2)
    (sq_nonneg _) (fun n s => by positivity) (fun n s => by positivity)
    (hasSum_pc hf hg) (hasSum_pc hP hQ)
    (fun n => integrable_of_vanish (R := R1) (by have := continuous_pc hf hg n; fun_prop)
      (fun s h => by simp [hR1 n s h]))
    (fun n => integrable_of_vanish (R := R2) (by have := continuous_pc hP hQ n; fun_prop)
      (fun s h => by simp [hR2 n s h]))
    i1.integral_prod_left i2.integral_prod_left (fun n => ?_)
  by_cases hn : n = 0
  · subst hn
    simp only [pc_zero hf0 hg0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero, mul_zero]
    exact integral_nonneg fun s => by positivity
  · have hcd : (∀ s, 2 * π - δ ≤ a s + 2 * π * n) ∨ (∀ s, a s + 2 * π * n ≤ -(2 * π - δ)) := by
      have hpi := Real.pi_pos
      rcases lt_or_gt_of_ne hn with hn | hn
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.2 hn
        right; intro s; have := (abs_le.1 (hab s)).2; nlinarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        left; intro s; have := (abs_le.1 (hab s)).1; nlinarith
    have key := ode_gap_C hd (ha.continuous.add continuous_const) hcd (F := pc f g n)
      (F' := pc (Ds f) (Ds g) n) (R := max R1 R3) (hasDerivAt_pc hf hg n)
      (continuous_pc hf.ds hg.ds n)
      (fun s h => hR1 n s (lt_of_le_of_lt (le_max_left _ _) h))
      (fun s h => hR3 n s (lt_of_le_of_lt (le_max_right _ _) h))
    refine key.trans (le_of_eq (integral_congr_ae (ae_of_all _ fun s => ?_)))
    simp only [hPd, hQd]
    rw [pc_L hf hg ha n s]
    rfl

end Gap

/-! ## 4. The `H¹` bound for mean-zero pairs and the estimate for test tuples -/

section Pair

variable {f g : ℝ × ℝ → ℝ} {a : ℝ → ℝ} {δ : ℝ}

/-- The constant of `pair_perp_H1_modes`. -/
def perpCm (δ : ℝ) : ℝ := 11 + (1 + 19 * δ ^ 2) / (2 * π - δ) ^ 2

lemma perpCm_nonneg {δ : ℝ} (hδ : 0 < δ) (h2π : δ < 2 * π) : 0 ≤ perpCm δ := by
  unfold perpCm; positivity

/-- **The `H¹` bound for mean-zero pairs**, `0 < δ < 2π`: with `P = ∂_s f + ∂_t g + a f` and
`Q = ∂_s g - ∂_t f + a g`, `∫ f² + (∂_s f)² + (∂_t f)² ≤ perpCm δ ∫ P² + Q²`. The `L²` part is
`cyl_gap_modes`; then `∫ P² + Q² = ∫ (∂_s f)² + (∂_s g)² + ∫ (∂_t g + a f)² + (∂_t f - a g)² +
2 ∫ a (f ∂_s f + g ∂_s g)` bounds `∂_s`, and `∂_t` follows. -/
theorem pair_perp_H1_modes (hf : IsTest f) (hg : IsTest g) (hf0 : ∀ s, cmean f s = 0)
    (hg0 : ∀ s, cmean g s = 0) (ha : ContDiff ℝ ∞ a) (hδ : 0 < δ) (h2π : δ < 2 * π)
    (hab : ∀ s, |a s| ≤ δ) :
    ∫ x, (f x ^ 2 + Ds f x ^ 2 + Dt f x ^ 2) ∂cyl ≤ perpCm δ *
      ∫ x, ((Ds f x + Dt g x + a x.1 * f x) ^ 2 + (Ds g x - Dt f x + a x.1 * g x) ^ 2) ∂cyl := by
  have hG := cyl_gap_modes hf hg hf0 hg0 ha hδ h2π hab
  have hpi := Real.pi_pos
  set d := 2 * π - δ with hdd
  have hd : 0 < d := by linarith
  have iA : Integrable (fun x => Ds f x ^ 2 + Ds g x ^ 2) cyl := (tInt_sq hf.ds).add (tInt_sq hg.ds)
  have iY : Integrable (fun x => f x ^ 2 + g x ^ 2) cyl := (tInt_sq hf).add (tInt_sq hg)
  have iZ : Integrable (fun x => (Dt g x + a x.1 * f x) ^ 2 + (Dt f x - a x.1 * g x) ^ 2) cyl :=
    ((tInt_sq (hg.dt.add (hf.mul_s ha))).congr (ae_of_all _ fun x => by simp)).add
      ((tInt_sq (hf.dt.add ((hg.mul_s ha).const_mul (-1)))).congr
        (ae_of_all _ fun x => by simp; ring))
  have i1 : Integrable (fun x => Ds f x * Dt g x) cyl := tInt (test_mul hf.ds hg.dt)
  have i2 : Integrable (fun x => Dt f x * Ds g x) cyl := tInt (test_mul hf.dt hg.ds)
  have iC : Integrable (fun x => 2 * (Ds f x * Dt g x) - 2 * (Dt f x * Ds g x)) cyl :=
    (i1.const_mul 2).sub (i2.const_mul 2)
  have iE : Integrable (fun x => 2 * a x.1 * (f x * Ds f x + g x * Ds g x)) cyl := by
    have := tInt (((test_mul hf hf.ds).add (test_mul hg hg.ds)).mul_s (contDiff_const.mul ha)
      (χ := fun s => 2 * a s))
    exact this.congr (ae_of_all _ fun x => by simp)
  have e : (fun x => (Ds f x + Dt g x + a x.1 * f x) ^ 2 + (Ds g x - Dt f x + a x.1 * g x) ^ 2) =
      fun x => (Ds f x ^ 2 + Ds g x ^ 2) +
        ((Dt g x + a x.1 * f x) ^ 2 + (Dt f x - a x.1 * g x) ^ 2) +
        (2 * (Ds f x * Dt g x) - 2 * (Dt f x * Ds g x)) +
        2 * a x.1 * (f x * Ds f x + g x * Ds g x) := by
    funext x; ring
  have j1 : Integrable (fun x => (Ds f x ^ 2 + Ds g x ^ 2) +
      ((Dt g x + a x.1 * f x) ^ 2 + (Dt f x - a x.1 * g x) ^ 2)) cyl := iA.add iZ
  have j2 : Integrable (fun x => (Ds f x ^ 2 + Ds g x ^ 2) +
      ((Dt g x + a x.1 * f x) ^ 2 + (Dt f x - a x.1 * g x) ^ 2) +
      (2 * (Ds f x * Dt g x) - 2 * (Dt f x * Ds g x))) cyl := j1.add iC
  set X := ∫ x, (Ds f x ^ 2 + Ds g x ^ 2) ∂cyl
  set Y := ∫ x, (f x ^ 2 + g x ^ 2) ∂cyl
  set Z := ∫ x, ((Dt g x + a x.1 * f x) ^ 2 + (Dt f x - a x.1 * g x) ^ 2) ∂cyl
  set E := ∫ x, 2 * a x.1 * (f x * Ds f x + g x * Ds g x) ∂cyl
  set W := ∫ x, ((Ds f x + Dt g x + a x.1 * f x) ^ 2 + (Ds g x - Dt f x + a x.1 * g x) ^ 2) ∂cyl
  have hW : W = X + Z + E := by
    simp only [W]
    rw [e, integral_add j2 iE, integral_add j1 iC, integral_add iA iZ,
      integral_sub (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul,
      ibp_cross hf hg, sub_self, add_zero]
  have hZ : 0 ≤ Z := integral_nonneg fun x => by positivity
  have hX : 0 ≤ X := integral_nonneg fun x => by positivity
  have hY : 0 ≤ Y := integral_nonneg fun x => by positivity
  have hμ : 0 < 2 * δ := by positivity
  have hE : -(δ / (2 * δ) * X + δ * (2 * δ) * Y) ≤ E := by
    simp only [X, Y, E]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (iA.const_mul _) (iY.const_mul _), ← integral_neg]
    refine integral_mono ((iA.const_mul _).add (iY.const_mul _)).neg iE fun x => ?_
    have h1 := amgm_cross (f := f x) (p := Ds f x) hδ hμ (hab x.1)
    have h2 := amgm_cross (f := g x) (p := Ds g x) hδ hμ (hab x.1)
    simp only
    linear_combination h1 + h2
  have hhalf : δ / (2 * δ) = 1 / 2 := by field_simp
  rw [hhalf] at hE
  have hXb : X ≤ 2 * W + 4 * δ ^ 2 * Y := by nlinarith
  have hYb : Y ≤ W / d ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  have hmono : ∫ x, (f x ^ 2 + Ds f x ^ 2 + Dt f x ^ 2) ∂cyl ≤
      4 * X + (1 + 3 * δ ^ 2) * Y + 3 * W := by
    have iL : Integrable (fun x => f x ^ 2 + Ds f x ^ 2 + Dt f x ^ 2) cyl :=
      ((tInt_sq hf).add (tInt_sq hf.ds)).add (tInt_sq hf.dt)
    have iW : Integrable (fun x => (Ds f x + Dt g x + a x.1 * f x) ^ 2 +
        (Ds g x - Dt f x + a x.1 * g x) ^ 2) cyl :=
      (tInt_sq ((hf.ds.add hg.dt).add (hf.mul_s ha))).add
        ((tInt_sq ((isTest_sub' hg.ds hf.dt).add (hg.mul_s ha))).congr
          (ae_of_all _ fun x => by simp))
    have k1 : Integrable (fun x => 4 * (Ds f x ^ 2 + Ds g x ^ 2) +
        (1 + 3 * δ ^ 2) * (f x ^ 2 + g x ^ 2)) cyl :=
      (iA.const_mul 4).add (iY.const_mul (1 + 3 * δ ^ 2))
    have k2 : Integrable (fun x => 4 * (Ds f x ^ 2 + Ds g x ^ 2) +
        (1 + 3 * δ ^ 2) * (f x ^ 2 + g x ^ 2) + 3 * ((Ds f x + Dt g x + a x.1 * f x) ^ 2 +
        (Ds g x - Dt f x + a x.1 * g x) ^ 2)) cyl := k1.add (iW.const_mul 3)
    refine (integral_mono iL k2 fun x => ?_).trans (le_of_eq ?_)
    swap
    · rw [integral_add k1 (iW.const_mul 3), integral_add (iA.const_mul 4)
        (iY.const_mul (1 + 3 * δ ^ 2)), integral_const_mul, integral_const_mul, integral_const_mul]
    simp only
    have ha2 : a x.1 ^ 2 ≤ δ ^ 2 := sq_le_sq' (abs_le.1 (hab x.1)).1 (abs_le.1 (hab x.1)).2
    have hDt : Dt f x = Ds g x + a x.1 * g x - (Ds g x - Dt f x + a x.1 * g x) := by ring
    set Q := Ds g x - Dt f x + a x.1 * g x
    rw [hDt]
    nlinarith [sq_nonneg (Ds g x - a x.1 * g x), sq_nonneg (Ds g x + Q), sq_nonneg (a x.1 * g x + Q),
      sq_nonneg (Ds f x + Dt g x + a x.1 * f x), mul_le_mul_of_nonneg_right ha2 (sq_nonneg (g x)),
      sq_nonneg (Ds g x - Q), sq_nonneg (a x.1 * g x - Q), sq_nonneg (Ds g x - a x.1 * g x)]
  have hK : 0 ≤ 1 + 19 * δ ^ 2 := by positivity
  calc _ ≤ 4 * X + (1 + 3 * δ ^ 2) * Y + 3 * W := hmono
    _ ≤ 11 * W + (1 + 19 * δ ^ 2) * Y := by nlinarith
    _ ≤ 11 * W + (1 + 19 * δ ^ 2) * (W / d ^ 2) := by
        have := mul_le_mul_of_nonneg_left hYb hK
        linarith
    _ = perpCm δ * W := by simp only [perpCm, ← hdd]; ring

end Pair

section Assembly

variable {n : ℕ} {J : Fin n → Fin n → ℝ} {a : ℝ → ℝ} {δ : ℝ}

/-- **Mean-zero tuples**, `0 < δ < 2π`:
`∑_k ‖w_k‖²_{H¹} ≤ perpCm δ (1 + ∑ J_{kl}²) ∑_k ‖(L w)_k‖²`. -/
theorem tuple_perp_modes (hJ : IsCxMat J) (ha : ContDiff ℝ ∞ a) (hδ : 0 < δ) (h2π : δ < 2 * π)
    (hab : ∀ s, |a s| ≤ δ) {w : Fin n → ℝ × ℝ → ℝ} (hw : ∀ k, IsTest (w k))
    (hw0 : ∀ k s, cmean (w k) s = 0) :
    ∑ k, ∫ x, (w k x ^ 2 + Ds (w k) x ^ 2 + Dt (w k) x ^ 2) ∂cyl ≤
      perpCm δ * (1 + ∑ k, ∑ l, J k l ^ 2) * ∑ k, ∫ x, negL J a w k x ^ 2 ∂cyl := by
  have hk : ∀ k, ∫ x, (w k x ^ 2 + Ds (w k) x ^ 2 + Dt (w k) x ^ 2) ∂cyl ≤
      perpCm δ * ∫ x, (negL J a w k x ^ 2 + jv J (negL J a w) k x ^ 2) ∂cyl := by
    intro k
    have hg0 : ∀ s, cmean (jv J w k) s = 0 := fun s => by
      rw [cmean_jv J hw]; simp [hw0]
    have h := pair_perp_H1_modes (hw k) (isTest_jv (J := J) hw k) (hw0 k) hg0 ha hδ h2π hab
    refine h.trans (le_of_eq ?_)
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [dbar_eq hw k x, jdbar_eq hJ hw k x, jv_negL]
    rfl
  have iN : ∀ k, Integrable (fun x => negL J a w k x ^ 2 + jv J (negL J a w) k x ^ 2) cyl :=
    fun k => (tInt_sq (isTest_negL ha hw k)).add (tInt_sq (isTest_jv (isTest_negL ha hw) k))
  have iD : ∀ k, Integrable (fun x => negL J a w k x ^ 2) cyl := fun k =>
    tInt_sq (isTest_negL ha hw k)
  have hsum : ∑ k, ∫ x, (negL J a w k x ^ 2 + jv J (negL J a w) k x ^ 2) ∂cyl ≤
      (1 + ∑ k, ∑ l, J k l ^ 2) * ∑ k, ∫ x, negL J a w k x ^ 2 ∂cyl := by
    rw [← integral_finsetSum _ (fun k _ => iN k), ← integral_finsetSum _ (fun k _ => iD k),
      ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun k _ => iN k)
      ((integrable_finsetSum _ fun k _ => iD k).const_mul _) fun x => ?_
    have := sum_weight_le (J := J) 1 (negL J a w) x
    simpa using this
  have hP := perpCm_nonneg hδ h2π
  calc _ ≤ ∑ k, perpCm δ * ∫ x, (negL J a w k x ^ 2 + jv J (negL J a w) k x ^ 2) ∂cyl :=
        Finset.sum_le_sum fun k _ => hk k
    _ = perpCm δ * ∑ k, ∫ x, (negL J a w k x ^ 2 + jv J (negL J a w) k x ^ 2) ∂cyl := by
        rw [Finset.mul_sum]
    _ ≤ perpCm δ * ((1 + ∑ k, ∑ l, J k l ^ 2) * ∑ k, ∫ x, negL J a w k x ^ 2 ∂cyl) :=
        mul_le_mul_of_nonneg_left hsum hP
    _ = _ := by ring

/-- **The estimate for test tuples**, `0 < δ < 2π`:
`∑_k ‖v_k‖²_{H¹} ≤ C (∑_k ‖(L v)_k‖² + ∑_k [v_k]_0²)`. The tuple splits into its circle mean
`[v](s)` (`mode0_bound`) and `v - [v]` (`tuple_perp_modes`); `L` commutes with the splitting. -/
theorem exists_test_estimate_neg_modes (hJ : IsCxMat J) (ha : ContDiff ℝ ∞ a) (hδ : 0 < δ)
    (h2π : δ < 2 * π) (hpos : ∀ s, 0 ≤ s → 0 ≤ a s) (hneg : ∀ s, s ≤ 0 → a s ≤ 0)
    (hle : ∀ s, |a s| ≤ δ) (hge : ∀ s, 1 ≤ |s| → δ ≤ |a s|) :
    ∃ C, 0 ≤ C ∧ ∀ v : Fin n → ℝ × ℝ → ℝ, (∀ k, IsTest (v k)) →
      ∑ k, ∫ x, (v k x ^ 2 + Ds (v k) x ^ 2 + Dt (v k) x ^ 2) ∂cyl ≤
        C * (∑ k, ∫ x, negL J a v k x ^ 2 ∂cyl + ∑ k, cmean (v k) 0 ^ 2) := by
  have hP := perpCm_nonneg hδ h2π
  have hJ0 : 0 ≤ 1 + ∑ k, ∑ l, J k l ^ 2 := by positivity
  refine ⟨8 * (perpCm δ * (1 + ∑ k, ∑ l, J k l ^ 2)) + 2 * m0C1 δ + 2 * m0C2 δ,
    by have := m0C1_nonneg hδ; have := m0C2_nonneg hδ; positivity, fun v hv => ?_⟩
  set w : Fin n → ℝ × ℝ → ℝ := fun l => perp (v l) with hwd
  have hw : ∀ k, IsTest (w k) := fun k => isTest_perp (hv k)
  have hw0 : ∀ k s, cmean (w k) s = 0 := fun k s => cmean_perp (hv k) s
  set Nk : Fin n → ℝ := fun k => ∫ x, negL J a v k x ^ 2 ∂cyl with hNk
  -- the mean-zero part
  have hL : ∀ k, ∫ x, negL J a w k x ^ 2 ∂cyl ≤ 4 * Nk k := by
    intro k
    have iv := tInt_sq (isTest_negL (J := J) ha hv k)
    have im := tInt_sq (isTest_cmean (isTest_negL (J := J) ha hv k))
    have hc := integral_sq_cmean_le (isTest_negL (J := J) ha hv k)
    have k2 : Integrable (fun x => 2 * negL J a v k x ^ 2 + 2 * cmean (negL J a v k) x.1 ^ 2) cyl :=
      (iv.const_mul 2).add (im.const_mul 2)
    have := integral_mono (tInt_sq (isTest_negL (J := J) ha hw k)) k2 fun x => by
        simp only
        rw [negL_perp ha hv k x]
        nlinarith [sq_nonneg (negL J a v k x + cmean (negL J a v k) x.1)]
    rw [integral_add (iv.const_mul 2) (im.const_mul 2), integral_const_mul,
      integral_const_mul] at this
    simp only [Nk]
    linarith
  have hPsum := tuple_perp_modes hJ ha hδ h2π hle hw hw0
  have hPsum' : ∑ k, ∫ x, (w k x ^ 2 + Ds (w k) x ^ 2 + Dt (w k) x ^ 2) ∂cyl ≤
      perpCm δ * (1 + ∑ k, ∑ l, J k l ^ 2) * (4 * ∑ k, Nk k) := by
    refine hPsum.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hP hJ0))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hL k
  -- the mode `0`
  have hM : ∀ k, ∫ x, (cmean (v k) x.1 ^ 2 + cmean (Ds (v k)) x.1 ^ 2) ∂cyl ≤
      m0C1 δ * cmean (v k) 0 ^ 2 + m0C2 δ * Nk k := by
    intro k
    obtain ⟨R1, hR1⟩ := cmean_eq_zero (hv k)
    obtain ⟨R2, hR2⟩ := cmean_eq_zero (hv k).ds
    have hb := mode0_bound hδ ha.continuous hpos hneg hle hge (F := cmean (v k))
      (F' := cmean (Ds (v k))) (R := max R1 R2) (hasDerivAt_cmean (hv k))
      (contDiff_cmean (hv k).ds).continuous
      (fun s h => hR1 s (lt_of_le_of_lt (le_max_left _ _) h))
      (fun s h => hR2 s (lt_of_le_of_lt (le_max_right _ _) h))
    rw [integral_cyl_fst (fun s => cmean (v k) s ^ 2 + cmean (Ds (v k)) s ^ 2)]
    refine hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (m0C2_nonneg hδ)))
    have e : ∫ s, (cmean (Ds (v k)) s + a s * cmean (v k) s) ^ 2 =
        ∫ x, cmean (negL J a v k) x.1 ^ 2 ∂cyl := by
      rw [integral_cyl_fst (fun s => cmean (negL J a v k) s ^ 2)]
      exact integral_congr_ae (ae_of_all _ fun s => by simp only [cmean_negL ha hv])
    rw [e]
    exact integral_sq_cmean_le (isTest_negL ha hv k)
  -- the splitting
  have hsplit : ∀ k, ∫ x, (v k x ^ 2 + Ds (v k) x ^ 2 + Dt (v k) x ^ 2) ∂cyl ≤
      2 * ∫ x, (w k x ^ 2 + Ds (w k) x ^ 2 + Dt (w k) x ^ 2) ∂cyl +
        2 * ∫ x, (cmean (v k) x.1 ^ 2 + cmean (Ds (v k)) x.1 ^ 2) ∂cyl := by
    intro k
    have iL : Integrable (fun x => v k x ^ 2 + Ds (v k) x ^ 2 + Dt (v k) x ^ 2) cyl :=
      ((tInt_sq (hv k)).add (tInt_sq (hv k).ds)).add (tInt_sq (hv k).dt)
    have iW : Integrable (fun x => w k x ^ 2 + Ds (w k) x ^ 2 + Dt (w k) x ^ 2) cyl :=
      ((tInt_sq (hw k)).add (tInt_sq (hw k).ds)).add (tInt_sq (hw k).dt)
    have iF : Integrable (fun x => cmean (v k) x.1 ^ 2 + cmean (Ds (v k)) x.1 ^ 2) cyl :=
      (tInt_sq (isTest_cmean (hv k))).add (tInt_sq (isTest_cmean (hv k).ds))
    have k2 : Integrable (fun x => 2 * (w k x ^ 2 + Ds (w k) x ^ 2 + Dt (w k) x ^ 2) +
        2 * (cmean (v k) x.1 ^ 2 + cmean (Ds (v k)) x.1 ^ 2)) cyl :=
      (iW.const_mul 2).add (iF.const_mul 2)
    have := integral_mono iL k2 fun x => by
      simp only [w, Ds_perp (hv k), Dt_perp (hv k), perp]
      nlinarith [sq_nonneg (v k x - 2 * cmean (v k) x.1),
        sq_nonneg (Ds (v k) x - 2 * cmean (Ds (v k)) x.1)]
    rwa [integral_add (iW.const_mul 2) (iF.const_mul 2), integral_const_mul,
      integral_const_mul] at this
  have hm1 := m0C1_nonneg hδ
  have hm2 := m0C2_nonneg hδ
  calc ∑ k, ∫ x, (v k x ^ 2 + Ds (v k) x ^ 2 + Dt (v k) x ^ 2) ∂cyl
      ≤ ∑ k, (2 * ∫ x, (w k x ^ 2 + Ds (w k) x ^ 2 + Dt (w k) x ^ 2) ∂cyl +
          2 * (m0C1 δ * cmean (v k) 0 ^ 2 + m0C2 δ * Nk k)) :=
        Finset.sum_le_sum fun k _ => (hsplit k).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hM k) zero_le_two))
    _ = 2 * ∑ k, ∫ x, (w k x ^ 2 + Ds (w k) x ^ 2 + Dt (w k) x ^ 2) ∂cyl +
          2 * m0C1 δ * ∑ k, cmean (v k) 0 ^ 2 + 2 * m0C2 δ * ∑ k, Nk k := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 2 * (perpCm δ * (1 + ∑ k, ∑ l, J k l ^ 2) * (4 * ∑ k, Nk k)) +
          2 * m0C1 δ * ∑ k, cmean (v k) 0 ^ 2 + 2 * m0C2 δ * ∑ k, Nk k := by
        linarith
    _ ≤ _ := by
        have hN0 : 0 ≤ ∑ k, Nk k := Finset.sum_nonneg fun k _ => integral_nonneg fun x => sq_nonneg _
        have hF0 : 0 ≤ ∑ k, cmean (v k) 0 ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
        simp only [Nk] at hN0 ⊢
        nlinarith [mul_nonneg (mul_nonneg hP hJ0) hF0, mul_nonneg hm1 hN0, mul_nonneg hm2 hF0]

end Assembly

end GWMemoir.NeckNeg
