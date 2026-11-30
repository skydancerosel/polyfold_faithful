import GWMemoir.Embed257Witness
import GWMemoir.Comp51Bdd

/-!
# Flat functions and the decay of a cut-off remainder

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57, and
Appendix 5.1, (5.5).

Analytic estimates for the family of `GWMemoir.Neck.Trans257.Glue257WData`.

* `f_P(y) = P(1/y) e^{-1/y}` (`0` for `y ≤ 0`) has `f_P^{(n)} = f_{T^n P}`, `T P = X²(P - P')`
  (`glw257_iteratedDeriv_fP`), and `|P(1/x)| e^{-c/x}` is bounded on `0 < x ≤ 1`
  (`glw257_flat_bound`).
* `F(x) = e^{4πe} e^{-4π/x} / x` (`F(x) = 0` for `x ≤ 0`) is smooth (`glw257_F`); with
  `E(a) = e^{-1/|a|}` and `R(a) = e^{1/|a|} - e`, `F(E(a)) E(a) = e^{-4πR(a)}`.
* `ψ(σ) = 1` for `σ ≥ -11/20`, `ψ(σ) = 0` for `σ ≤ -3/5` (`glw257_ψ`).
* **`glw257_decay`**: for smooth `α : P → ℂ` and `h : P → ℝ` with `0 ≤ h ≤ 1`, all derivatives
  of `(p, z) ↦ α(p) F(h(p)) ψ(h(p) Re z) e^{-4πz}` are bounded by `C e^{2π Re z}` on `Re z ≤ 0`,
  for `p` near any given point.  On the support `Re z ≥ -3/(5h)`, `e^{-4π Re z}` grows at most
  like `e^{12π/(5h)}`, and `F(h)` and its derivatives decay like `e^{-4π/h}`.
-/

open Set Filter Topology Polynomial
open scoped ContDiff Nat

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. Bounds for products and compositions -/

section Gen

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Leibniz bound** with uniform bounds for all orders up to `n`. -/
lemma glw257_mul_le {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {f g : X → A}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : X) (n : ℕ) {a b : ℝ}
    (ha : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ a) (hb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ b) :
    ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y => f y * g y) x‖ ≤ 2 ^ n * a * b := by
  intro i hi
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 (Nat.zero_le _))
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 (Nat.zero_le _))
  refine (norm_iteratedFDeriv_mul_le hf hg x (GWMemoir.Comp51.le_inf_nat i)).trans ?_
  calc ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j f x‖ *
        ‖iteratedFDeriv ℝ (i - j) g x‖
      ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * a * b := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_range.1 hj
        gcongr
        · exact ha j (by omega)
        · exact hb (i - j) (by omega)
    _ = 2 ^ i * a * b := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast; ring
    _ ≤ 2 ^ n * a * b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hi) ha0) hb0

/-- Composition with a linear map of norm at most `1` on the right. -/
lemma glw257_comp_clm_le {f : Y → Z} (hf : ContDiff ℝ ∞ f) (L : X →L[ℝ] Y) (hL : ‖L‖ ≤ 1)
    (x : X) (i : ℕ) : ‖iteratedFDeriv ℝ i (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x (GWMemoir.Comp51.le_inf_nat i)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

/-- **Faà di Bruno bound** with uniform bounds for all orders up to `n`. -/
lemma glw257_comp_le {g : Y → Z} {f : X → Y} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (x : X) (n : ℕ) {C D : ℝ} (hD : 1 ≤ D) (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hfD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D) :
    ∀ i ≤ n, ‖iteratedFDeriv ℝ i (g ∘ f) x‖ ≤ n ! * C * D ^ n := by
  intro i hi
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le _))
  refine (norm_iteratedFDeriv_comp_le hg hf (GWMemoir.Comp51.le_inf_nat i) x (C := C) (D := D)
    (fun j hj => hC j (hj.trans hi))
    (fun j h1 h2 => (hfD j h1 (h2.trans hi)).trans (le_self_pow₀ hD (by omega)))).trans ?_
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hC0)
    (pow_le_pow_right₀ hD hi) (by positivity) (by positivity)

/-- **Local bounds** for all derivatives up to order `n`. -/
lemma glw257_loc_bound {f : X → Y} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x₀ : X) :
    ∃ M, ∀ᶠ x in 𝓝 x₀, ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ M := by
  refine ⟨∑ i ∈ Finset.range (n + 1), (‖iteratedFDeriv ℝ i f x₀‖ + 1), ?_⟩
  have h : ∀ i ∈ Finset.range (n + 1), ∀ᶠ x in 𝓝 x₀,
      ‖iteratedFDeriv ℝ i f x‖ < ‖iteratedFDeriv ℝ i f x₀‖ + 1 := fun i _ =>
    (hf.continuous_iteratedFDeriv (GWMemoir.Comp51.le_inf_nat i)).norm.continuousAt.eventually
      (gt_mem_nhds (lt_add_one _))
  filter_upwards [(Filter.eventually_all_finset _).2 h] with x hx i hi
  have hi' : i ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
  exact (hx i hi').le.trans (Finset.single_le_sum
    (f := fun i => ‖iteratedFDeriv ℝ i f x₀‖ + 1) (fun j _ => by positivity) hi')

/-- The derivatives of a continuous linear map. -/
lemma glw257_iter_clm_le (L : X →L[ℝ] Y) (x : X) (i : ℕ) :
    ‖iteratedFDeriv ℝ i L x‖ ≤ ‖L x‖ + ‖L‖ := by
  cases i with
  | zero => rw [norm_iteratedFDeriv_zero]; exact le_add_of_nonneg_right (norm_nonneg _)
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv]
    have e : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
    rw [e]
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      rw [norm_iteratedFDeriv_zero]
      exact le_add_of_nonneg_left (norm_nonneg _)
    · rw [iteratedFDeriv_const_of_ne hj.ne']
      simp only [Pi.zero_apply, norm_zero]
      positivity

/-- The derivatives of a constant. -/
lemma glw257_iter_const_le (c : Y) (x : X) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun _ : X => c) x‖ ≤ ‖c‖ := by
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi; rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne hi.ne']
    simp

/-- A function vanishing near `x` has vanishing derivatives at `x`. -/
lemma glw257_iter_of_ev {f : X → Y} {x : X} (h : f =ᶠ[𝓝 x] fun _ => 0) (i : ℕ) :
    iteratedFDeriv ℝ i f x = 0 := by
  rw [(h.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero]
  rfl

end Gen

/-! ## 2. Flat functions -/

section Flat

/-- `f_P(y) = P(1/y) e^{-1/y}`, `0` for `y ≤ 0`. -/
def glw257_fP (P : ℝ[X]) (y : ℝ) : ℝ := P.eval y⁻¹ * expNegInvGlue y

/-- `T P = X² (P - P')`. -/
def glw257_T (P : ℝ[X]) : ℝ[X] := X ^ 2 * (P - derivative P)

lemma glw257_contDiff_fP (P : ℝ[X]) : ContDiff ℝ ∞ (glw257_fP P) :=
  expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) P

lemma glw257_fP_zero (P : ℝ[X]) : glw257_fP P 0 = 0 := by
  simp [glw257_fP, expNegInvGlue.zero]

lemma glw257_deriv_fP (P : ℝ[X]) : deriv (glw257_fP P) = glw257_fP (glw257_T P) :=
  funext fun y => (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul P y).deriv

/-- **The derivatives of `f_P`.** -/
lemma glw257_iteratedDeriv_fP (P : ℝ[X]) (n : ℕ) :
    iteratedDeriv n (glw257_fP P) = glw257_fP (glw257_T^[n] P) := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', glw257_deriv_fP, ih, Function.iterate_succ_apply]

lemma glw257_expNegInvGlue_of_pos {y : ℝ} (hy : 0 < y) : expNegInvGlue y = Real.exp (-y⁻¹) := by
  simp [expNegInvGlue, not_le.2 hy]

/-- **`|P(1/x)| e^{-c/x}` is bounded on `0 < x ≤ 1`.** -/
lemma glw257_flat_bound (P : ℝ[X]) {c : ℝ} (hc : 0 < c) :
    ∃ K, ∀ x : ℝ, 0 < x → x ≤ 1 → |P.eval x⁻¹| * Real.exp (-(c / x)) ≤ K := by
  set Q := P.comp (C c⁻¹ * X)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := c⁻¹)).exists_bound_of_continuousOn
    (expNegInvGlue.continuous_polynomial_eval_inv_mul Q).continuousOn
  refine ⟨K, fun x hx hx1 => ?_⟩
  have hxc : 0 < x / c := div_pos hx hc
  have hy : x / c ∈ Icc (0 : ℝ) c⁻¹ :=
    ⟨hxc.le, by rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.2 hc.le) hx1⟩
  have h := hK _ hy
  have e : Q.eval (x / c)⁻¹ * expNegInvGlue (x / c) = P.eval x⁻¹ * Real.exp (-(c / x)) := by
    rw [glw257_expNegInvGlue_of_pos hxc]
    simp only [Q, eval_comp, eval_mul, eval_C, eval_X, inv_div]
    congr 2
    field_simp
  rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] at h
  exact h

end Flat

/-! ## 3. The function `F` -/

section F

/-- `1/(4π)`. -/
def glw257_c4 : ℝ := (4 * Real.pi)⁻¹

/-- `e^{4πe}/(4π)`. -/
def glw257_K0 : ℝ := Real.exp (4 * Real.pi * Real.exp 1) / (4 * Real.pi)

lemma glw257_c4_pos : 0 < glw257_c4 := inv_pos.2 (by positivity)

/-- `F(x) = e^{4πe} e^{-4π/x} / x` for `x > 0`, `F(x) = 0` for `x ≤ 0`. -/
def glw257_F (x : ℝ) : ℝ := glw257_K0 * glw257_fP X (glw257_c4 * x)

lemma glw257_contDiff_F : ContDiff ℝ ∞ glw257_F :=
  contDiff_const.mul ((glw257_contDiff_fP X).comp (contDiff_const.mul contDiff_id))

lemma glw257_F_of_pos {x : ℝ} (hx : 0 < x) :
    glw257_F x = Real.exp (4 * Real.pi * Real.exp 1) * x⁻¹ * Real.exp (-(4 * Real.pi / x)) := by
  have hπ := Real.pi_pos
  have h4 : 0 < glw257_c4 * x := mul_pos glw257_c4_pos hx
  rw [glw257_F, glw257_fP, glw257_expNegInvGlue_of_pos h4, eval_X, glw257_K0, glw257_c4]
  have e : ((4 * Real.pi)⁻¹ * x)⁻¹ = 4 * Real.pi / x := by field_simp
  rw [e]
  field_simp

lemma glw257_iter_F (j : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ j glw257_F x‖ =
      |glw257_K0 * (glw257_c4 ^ j * glw257_fP (glw257_T^[j] X) (glw257_c4 * x))| := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  congr 1
  have h1 : glw257_F = fun x => glw257_K0 * (fun y => glw257_fP X (glw257_c4 * y)) x := rfl
  rw [h1, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul ((glw257_contDiff_fP X).of_le (GWMemoir.Comp51.le_inf_nat j))
      glw257_c4,
    glw257_iteratedDeriv_fP]

lemma glw257_iter_F_zero (j : ℕ) : ‖iteratedFDeriv ℝ j glw257_F 0‖ = 0 := by
  rw [glw257_iter_F, mul_zero, glw257_fP_zero]
  simp

/-- **Bounds for the derivatives of `F`**, against `x^{-k} e^{18π/(5x)}`. -/
lemma glw257_F_bound (j k : ℕ) : ∃ K, ∀ x : ℝ, 0 < x → x ≤ 1 →
    ‖iteratedFDeriv ℝ j glw257_F x‖ * (2 / x) ^ k * Real.exp (18 * Real.pi / (5 * x)) ≤ K := by
  have hπ := Real.pi_pos
  set Q := glw257_T^[j] X
  obtain ⟨K, hK⟩ := glw257_flat_bound ((Q.comp (C (4 * Real.pi) * X)) * (C 2 * X) ^ k)
    (c := 2 * Real.pi / 5) (by positivity)
  refine ⟨|glw257_K0 * glw257_c4 ^ j| * K, fun x hx hx1 => ?_⟩
  have h4 : 0 < glw257_c4 * x := mul_pos glw257_c4_pos hx
  rw [glw257_iter_F, glw257_fP, glw257_expNegInvGlue_of_pos h4]
  have e1 : (glw257_c4 * x)⁻¹ = 4 * Real.pi * x⁻¹ := by
    rw [glw257_c4]; field_simp
  have e2 : Real.exp (-(4 * Real.pi * x⁻¹)) * Real.exp (18 * Real.pi / (5 * x)) =
      Real.exp (-(2 * Real.pi / 5 / x)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hK' := hK x hx hx1
  simp only [eval_mul, eval_comp, eval_C, eval_X, eval_pow] at hK'
  rw [e1]
  calc |glw257_K0 * (glw257_c4 ^ j * (Q.eval (4 * Real.pi * x⁻¹) *
        Real.exp (-(4 * Real.pi * x⁻¹))))| * (2 / x) ^ k * Real.exp (18 * Real.pi / (5 * x))
      = |glw257_K0 * glw257_c4 ^ j| * (|Q.eval (4 * Real.pi * x⁻¹) * (2 * x⁻¹) ^ k| *
          Real.exp (-(2 * Real.pi / 5 / x))) := by
        rw [← e2, div_eq_mul_inv 2 x, abs_mul (Q.eval _),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * x⁻¹) ^ k)]
        simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
        ring
    _ ≤ |glw257_K0 * glw257_c4 ^ j| * K := by gcongr

end F

/-! ## 4. The cut-off `ψ` and the exponential -/

section Psi

/-- The cut-off `ψ(σ)`: `0` for `σ ≤ -3/5`, `1` for `σ ≥ -11/20`. -/
def glw257_ψ (σ : ℝ) : ℝ := Real.smoothTransition (20 * σ + 12)

lemma glw257_contDiff_ψ : ContDiff ℝ ∞ glw257_ψ :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)

lemma glw257_ψ_one {σ : ℝ} (h : -(11 / 20) ≤ σ) : glw257_ψ σ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma glw257_ψ_zero {σ : ℝ} (h : σ ≤ -(3 / 5)) : glw257_ψ σ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma glw257_ψ_nonneg (σ : ℝ) : 0 ≤ glw257_ψ σ := Real.smoothTransition.nonneg _

lemma glw257_ψ_le_one (σ : ℝ) : glw257_ψ σ ≤ 1 := Real.smoothTransition.le_one _

/-- **All derivatives of `ψ` up to order `n` are bounded.** -/
lemma glw257_ψ_bound (n : ℕ) :
    ∃ M, 1 ≤ M ∧ ∀ i ≤ n, ∀ σ, ‖iteratedFDeriv ℝ i glw257_ψ σ‖ ≤ M := by
  have h : ∀ i, ∃ M, ∀ σ ∈ Icc (-1 : ℝ) 0, ‖iteratedFDeriv ℝ i glw257_ψ σ‖ ≤ M := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn
      (glw257_contDiff_ψ.continuous_iteratedFDeriv (GWMemoir.Comp51.le_inf_nat i)).continuousOn
  choose M hM using h
  set S := ∑ i ∈ Finset.range (n + 1), (|M i| + 1)
  have hS : ∀ i ≤ n, |M i| + 1 ≤ S := fun i hi =>
    Finset.single_le_sum (f := fun i => |M i| + 1) (fun j _ => by positivity)
      (Finset.mem_range.2 (by omega))
  refine ⟨S, ?_, fun i hi σ => le_trans ?_ (hS i hi)⟩
  · have := hS 0 (Nat.zero_le _); linarith [abs_nonneg (M 0)]
  by_cases hσ : σ ∈ Icc (-1 : ℝ) 0
  · exact (hM i σ hσ).trans (by linarith [le_abs_self (M i)])
  · rcases not_and_or.1 hσ with h1 | h1
    · have hev : glw257_ψ =ᶠ[𝓝 σ] fun _ => 0 := by
        filter_upwards [gt_mem_nhds (not_le.1 h1)] with y hy
        exact glw257_ψ_zero (by linarith)
      rw [glw257_iter_of_ev hev, norm_zero]; positivity
    · have hev : glw257_ψ =ᶠ[𝓝 σ] fun _ => 1 := by
        filter_upwards [lt_mem_nhds (not_le.1 h1)] with y hy
        exact glw257_ψ_one (by linarith)
      rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
      exact (glw257_iter_const_le (1 : ℝ) σ i).trans
        (by rw [norm_one]; linarith [abs_nonneg (M i)])

/-- `e(z) = e^{-4πz}`. -/
def glw257_e (z : ℂ) : ℂ := Complex.exp (-(4 * Real.pi) * z)

lemma glw257_contDiff_e : ContDiff ℝ ∞ glw257_e :=
  (Complex.contDiff_exp (𝕜 := ℝ)).comp (contDiff_const.mul contDiff_id)

lemma glw257_norm_e (z : ℂ) : ‖glw257_e z‖ = Real.exp (-(4 * Real.pi) * z.re) := by
  rw [glw257_e, Complex.norm_exp]
  congr 1
  simp

lemma glw257_norm_4pi : ‖(-(4 * Real.pi) : ℂ)‖ = 4 * Real.pi := by
  rw [norm_neg, show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **The derivatives of `e^{-4πz}`.** -/
lemma glw257_iter_e (i : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ i glw257_e z‖ = (4 * Real.pi) ^ i * Real.exp (-(4 * Real.pi) * z.re) := by
  have hc : ContDiffAt ℂ i glw257_e z :=
    (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  rw [← hc.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have e : glw257_e = fun s : ℂ => Complex.exp (-(4 * Real.pi : ℂ) * s) := rfl
  rw [e, iteratedDeriv_cexp_const_mul, norm_mul, norm_pow, glw257_norm_4pi]
  have := glw257_norm_e z
  rw [glw257_e] at this
  rw [this]

lemma glw257_one_le_4pi : 1 ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]

end Psi

/-! ## 5. The decay -/

section Decay

/-- **The one-variable estimate**: on `{x s ≥ -3/5}`, `0 ≤ x ≤ 1`, `s ≤ 0`, the derivatives of
`F` at `x` beat the growth `(1 + |s|)^k e^{-6πs}`. -/
lemma glw257_key (k : ℕ) : ∃ K, 0 ≤ K ∧ ∀ x s : ℝ, 0 ≤ x → x ≤ 1 → s ≤ 0 → -(3 / 5) ≤ x * s →
    (∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j glw257_F x‖) * (1 + |s|) ^ k *
      Real.exp (-(6 * Real.pi) * s) ≤ K := by
  have h := fun j => glw257_F_bound j k
  choose K hK using h
  refine ⟨∑ j ∈ Finset.range (k + 1), |K j|, by positivity, fun x s hx0 hx1 hs hxs => ?_⟩
  rcases hx0.eq_or_lt with rfl | hx
  · simp only [glw257_iter_F_zero, Finset.sum_const_zero, zero_mul]; positivity
  · have hab : |s| = -s := abs_of_nonpos hs
    have h1 : 1 + |s| ≤ 2 / x := by
      rw [hab, le_div_iff₀ hx]; nlinarith
    have h2 : -(6 * Real.pi) * s ≤ 18 * Real.pi / (5 * x) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hxs Real.pi_pos.le]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ‖iteratedFDeriv ℝ j glw257_F x‖ * (1 + |s|) ^ k * Real.exp (-(6 * Real.pi) * s)
        ≤ ‖iteratedFDeriv ℝ j glw257_F x‖ * (2 / x) ^ k *
            Real.exp (18 * Real.pi / (5 * x)) := by
          gcongr
      _ ≤ K j := hK j x hx hx1
      _ ≤ |K j| := le_abs_self _

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The remainder `R(p, z) = α(p) F(h(p)) ψ(h(p) Re z) e^{-4πz}`. -/
def glw257_R (α : P → ℂ) (h : P → ℝ) (q : P × ℂ) : ℂ :=
  α q.1 * ((glw257_F (h q.1) * glw257_ψ (h q.1 * q.2.re) : ℝ) : ℂ) * glw257_e q.2

lemma glw257_contDiff_R {α : P → ℂ} {h : P → ℝ} (hα : ContDiff ℝ ∞ α)
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (glw257_R α h) :=
  ((hα.comp contDiff_fst).mul (Complex.ofRealCLM.contDiff.comp
    ((glw257_contDiff_F.comp (hh.comp contDiff_fst)).mul (glw257_contDiff_ψ.comp
      ((hh.comp contDiff_fst).mul (Complex.reCLM.contDiff.comp contDiff_snd)))))).mul
    (glw257_contDiff_e.comp contDiff_snd)

/-- **Decay of the cut-off remainder**: for `α`, `h` smooth with `0 ≤ h ≤ 1`, the derivatives of
`R` of order `k` are bounded by `C e^{2π Re z}` on `Re z ≤ 0`, for `p` near `p₀`. -/
theorem glw257_decay {α : P → ℂ} {h : P → ℝ} (hα : ContDiff ℝ ∞ α) (hh : ContDiff ℝ ∞ h)
    (h0 : ∀ p, 0 ≤ h p) (h1 : ∀ p, h p ≤ 1) (k : ℕ) (p₀ : P) :
    ∃ U ∈ 𝓝 p₀, ∃ C, 0 ≤ C ∧ ∀ p ∈ U, ∀ z : ℂ, z.re ≤ 0 →
      ‖iteratedFDeriv ℝ k (glw257_R α h) (p, z)‖ ≤ C * Real.exp (2 * Real.pi * z.re) := by
  obtain ⟨M₁, hM₁⟩ := glw257_loc_bound hα k p₀
  obtain ⟨M₂, hM₂⟩ := glw257_loc_bound hh k p₀
  obtain ⟨Mψ, hMψ1, hMψ⟩ := glw257_ψ_bound k
  obtain ⟨K, hK0, hK⟩ := glw257_key k
  have hM₁0 : 0 ≤ M₁ := by
    obtain ⟨p, hp⟩ := hM₁.exists
    exact (norm_nonneg _).trans (hp 0 (Nat.zero_le _))
  set D₂ := max M₂ 1 with hD₂def
  have hM₂D : M₂ ≤ D₂ := le_max_left _ _
  have hD₂ : 1 ≤ D₂ := le_max_right _ _
  set Cst := 2 ^ k * (2 ^ k * M₁ * (2 ^ k * (k ! * D₂ ^ k) * (k ! * Mψ * (2 ^ k * D₂) ^ k))) *
    (4 * Real.pi) ^ k with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  refine ⟨_, hM₁.and hM₂, Cst * K, mul_nonneg hCst0 hK0, fun p hp z hz => ?_⟩
  set fst' := ContinuousLinearMap.fst ℝ P ℂ
  set snd' := ContinuousLinearMap.snd ℝ P ℂ
  set L : P × ℂ →L[ℝ] ℝ := Complex.reCLM.comp snd'
  have hfst : ‖fst'‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ P ℂ
  have hsnd : ‖snd'‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ P ℂ
  have hL : ‖L‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by rw [Complex.reCLM_norm, one_mul]; exact hsnd)
  set q : P × ℂ := (p, z)
  have hf₁c : ContDiff ℝ ∞ (α ∘ fst') := hα.comp fst'.contDiff
  have hf₁ : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (α ∘ fst') q‖ ≤ M₁ := fun i hi =>
    (glw257_comp_clm_le hα fst' hfst q i).trans (hp.1 i hi)
  have hhc : ContDiff ℝ ∞ (h ∘ fst') := hh.comp fst'.contDiff
  have hhq : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (h ∘ fst') q‖ ≤ M₂ := fun i hi =>
    (glw257_comp_clm_le hh fst' hfst q i).trans (hp.2 i hi)
  set S := ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j glw257_F (h p)‖ with hS
  have hf₂c : ContDiff ℝ ∞ (glw257_F ∘ (h ∘ fst')) := glw257_contDiff_F.comp hhc
  have hf₂ : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (glw257_F ∘ (h ∘ fst')) q‖ ≤ k ! * S * D₂ ^ k :=
    glw257_comp_le glw257_contDiff_F hhc q k hD₂
      (fun i hi => Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j glw257_F (h p)‖)
        (fun j _ => norm_nonneg _) (Finset.mem_range.2 (by omega)))
      (fun i _ hi => (hhq i hi).trans hM₂D)
  set μ : P × ℂ → ℝ := fun y => (h ∘ fst') y * L y with hμdef
  have hμc : ContDiff ℝ ∞ μ := hhc.mul L.contDiff
  have hLq : ∀ i ≤ k, ‖iteratedFDeriv ℝ i L q‖ ≤ 1 + |z.re| := fun i _ => by
    refine (glw257_iter_clm_le L q i).trans ?_
    have e : ‖L q‖ = |z.re| := by simp [L, q, snd']
    rw [e]; linarith
  have hμ : ∀ i ≤ k, ‖iteratedFDeriv ℝ i μ q‖ ≤ 2 ^ k * M₂ * (1 + |z.re|) :=
    glw257_mul_le hhc L.contDiff q k hhq hLq
  set D₃ := 2 ^ k * D₂ * (1 + |z.re|) with hD₃def
  have hD₃ : 1 ≤ D₃ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hD₂)
    (le_add_of_nonneg_right (abs_nonneg _))
  have hμD : 2 ^ k * M₂ * (1 + |z.re|) ≤ D₃ := by
    have : 0 ≤ 1 + |z.re| := by positivity
    rw [hD₃def]
    gcongr
  have hf₃c : ContDiff ℝ ∞ (glw257_ψ ∘ μ) := glw257_contDiff_ψ.comp hμc
  have hf₄c : ContDiff ℝ ∞ (glw257_e ∘ snd') := glw257_contDiff_e.comp snd'.contDiff
  have hf₄ : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (glw257_e ∘ snd') q‖ ≤
      (4 * Real.pi) ^ k * Real.exp (-(4 * Real.pi) * z.re) := fun i hi => by
    refine (glw257_comp_clm_le glw257_contDiff_e snd' hsnd q i).trans ?_
    rw [glw257_iter_e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ glw257_one_le_4pi hi)
      (Real.exp_pos _).le
  have hf23c : ContDiff ℝ ∞ (fun y => (glw257_F ∘ (h ∘ fst')) y * (glw257_ψ ∘ μ) y) :=
    hf₂c.mul hf₃c
  have chain : ∀ b₃, (∀ i ≤ k, ‖iteratedFDeriv ℝ i (glw257_ψ ∘ μ) q‖ ≤ b₃) →
      ‖iteratedFDeriv ℝ k (glw257_R α h) q‖ ≤ 2 ^ k * (2 ^ k * M₁ *
        (2 ^ k * (k ! * S * D₂ ^ k) * b₃)) *
          ((4 * Real.pi) ^ k * Real.exp (-(4 * Real.pi) * z.re)) := by
    intro b₃ hb₃
    have h23 := glw257_mul_le hf₂c hf₃c q k hf₂ hb₃
    have h23' : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (Complex.ofRealLI ∘
        fun y => (glw257_F ∘ (h ∘ fst')) y * (glw257_ψ ∘ μ) y) q‖ ≤
          2 ^ k * (k ! * S * D₂ ^ k) * b₃ := fun i hi => by
      rw [LinearIsometry.norm_iteratedFDeriv_comp_left _ hf23c.contDiffAt
        (GWMemoir.Comp51.le_inf_nat i)]
      exact h23 i hi
    have hc23 : ContDiff ℝ ∞ (Complex.ofRealLI ∘
        fun y => (glw257_F ∘ (h ∘ fst')) y * (glw257_ψ ∘ μ) y) :=
      Complex.ofRealLI.contDiff.comp hf23c
    have h123 := glw257_mul_le hf₁c hc23 q k hf₁ h23'
    have hall := glw257_mul_le (hf₁c.mul hc23) hf₄c q k h123 hf₄ k le_rfl
    have e : glw257_R α h = fun y => ((α ∘ fst') y * (Complex.ofRealLI ∘
        fun y => (glw257_F ∘ (h ∘ fst')) y * (glw257_ψ ∘ μ) y) y) * (glw257_e ∘ snd') y := by
      funext y; rfl
    rw [e]
    exact hall
  by_cases hgood : -(3 / 5) ≤ h p * z.re
  · have hf₃ := glw257_comp_le glw257_contDiff_ψ hμc q k hD₃ (fun i hi => hMψ i hi _)
      (fun i _ hi => (hμ i hi).trans hμD)
    refine (chain _ hf₃).trans ?_
    have hkey := hK (h p) z.re (h0 p) (h1 p) hz hgood
    rw [← hS] at hkey
    have eD : D₃ ^ k = (2 ^ k * D₂) ^ k * (1 + |z.re|) ^ k := by rw [hD₃def, mul_pow]
    have ee : Real.exp (-(4 * Real.pi) * z.re) =
        Real.exp (-(6 * Real.pi) * z.re) * Real.exp (2 * Real.pi * z.re) := by
      rw [← Real.exp_add]; ring_nf
    calc 2 ^ k * (2 ^ k * M₁ * (2 ^ k * (k ! * S * D₂ ^ k) * (k ! * Mψ * D₃ ^ k))) *
          ((4 * Real.pi) ^ k * Real.exp (-(4 * Real.pi) * z.re))
        = Cst * (S * (1 + |z.re|) ^ k * Real.exp (-(6 * Real.pi) * z.re)) *
            Real.exp (2 * Real.pi * z.re) := by
          rw [eD, ee, hCst]; ring
      _ ≤ Cst * K * Real.exp (2 * Real.pi * z.re) := by gcongr
  · have hev : (glw257_ψ ∘ μ) =ᶠ[𝓝 q] fun _ => 0 := by
      have hμq : μ q < -(3 / 5) := by
        have : μ q = h p * z.re := by simp [μ, L, q, fst', snd']
        rw [this]; exact not_le.1 hgood
      filter_upwards [hμc.continuous.continuousAt.eventually (gt_mem_nhds hμq)] with y hy
      exact glw257_ψ_zero hy.le
    refine (chain 0 fun i _ => by rw [glw257_iter_of_ev hev, norm_zero]).trans ?_
    rw [mul_zero, mul_zero, mul_zero, zero_mul]
    positivity

end Decay

end GWMemoir.Neck.Trans257
