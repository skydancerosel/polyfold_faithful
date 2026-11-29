import GWMemoir.Pull257Pull
import GWMemoir.Embed257Witness

/-!
# A family with `r ≠ 0` for Theorem 2.57

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58).

`GWMemoir.Neck.Trans257.memoir_theorem_2_57_of_lifts` proves Theorem 2.57 for families
`tr257_Data` whose transition maps `φ^±` lift to the half-cylinders (`pull257_Lifts`) and move the
middle circle by less than `1/2` (`pull257_Middle`).  This file gives a family of this kind whose
remainder `r` is not zero.

## The family

`W = ℝ`, `V = ℝ`, `ε = 1/2`, `b(a) = a/(1 + ν(a))` and `c(a) ≥ 1` as in
`em257_shiftData 1` (so `R(b(a)) = R(a) + 2c(a)` and `ϑ(b(a)) = ϑ(a)`), and

* `φ⁺(z) = z + c(a) + λ(a) e^{-2πz}`,
* `φ⁻(z') = z' - c(a) + λ(a) (a/|a|) e^{-2πR(a)} e^{-2πz'}`,

with `λ(a) = lam₀ ρ(a)`, `ρ` a bump function with support in the disc `|a - 1/5| < 1/40` and
`ρ(1/5) = 1`, and `lam₀ > 0` small.  The two formulas are the same map through
`[s', t'] = [s - R(a), t - ϑ(a)]`, because `a/|a| = e^{-2πiϑ(a)}`.  The remainder
`r(a)(z) = λ(a) e^{-2πz}` is holomorphic, `1`-periodic, decays as `s → ∞`, and is not zero at
`a = 1/5`.  Since `ρ` vanishes near `a = 0`, the family is smooth in `a`, and the parameters `a`
with `r ≠ 0` have `R(a) < e⁶`.

The lifts `Ψ^±` to `ℝ^± × S¹` are `x + (c(a), 0) + λ(a) g(x)` and
`x - (c(a), 0) + λ(a) (a/|a|) g(s + R(a), t)`, with `g(s, t) = κ(s) e^{-2π(s + it)}` and `κ` a
cut-off independent of `a`, equal to `1` on `[0, e⁶]`; they agree with `φ^±` on the windows of `pull257_Lifts`
and satisfy the normal-form hypotheses `c51_NormalForm` of Theorem 5.1.

## Main results

* `pull257_witData`: the family (a `tr257_Data ℝ`).
* `pull257_witData_r_ne`: `φ⁺_{(1/5, 0)}(z) - z` is not constant.
* `pull257_witData_lifts`, `pull257_witData_middle`: the hypotheses of
  `memoir_theorem_2_57_of_lifts`.
* **`pull257_witData_theorem`**: Theorem 2.57 for this family, with `δ_m = m + 1` and two
  different cut-offs.
-/

set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. Bounds for periodic functions with bounded support in `s` -/

section Bound

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous function on `P × ℝ²`, `1`-periodic in `t` and zero for `|s| > K`, is bounded on
`B(p₀, 1) × ℝ²`. -/
lemma pull257_bound_loc {F : P × (ℝ × ℝ) → E} (hF : Continuous F)
    (hper : ∀ z, F (z + ((0 : P), ((0 : ℝ), (1 : ℝ)))) = F z) {K : ℝ}
    (hK : ∀ p x, K < |x.1| → F (p, x) = 0) (p₀ : P) :
    ∃ C, ∀ p ∈ Metric.ball p₀ 1, ∀ x, ‖F (p, x)‖ ≤ C := by
  have hc : IsCompact (Metric.closedBall p₀ 1 ×ˢ (Icc (-K) K ×ˢ Icc (0 : ℝ) 1)) :=
    (isCompact_closedBall p₀ 1).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max C 0, fun p hp x => ?_⟩
  by_cases hs : K < |x.1|
  · rw [hK p x hs, norm_zero]; exact le_max_right _ _
  · have hP : Function.Periodic F ((0 : P), ((0 : ℝ), (1 : ℝ))) := hper
    have e : F (p, x) = F (p, (x.1, Int.fract x.2)) := by
      have := hP.zsmul ⌊x.2⌋ (p, (x.1, Int.fract x.2))
      rw [← this]
      congr 1
      ext <;> simp [Int.fract_add_floor]
    rw [e]
    have hx := abs_le.1 (not_lt.1 hs)
    exact (hC _ ⟨Metric.ball_subset_closedBall hp, ⟨hx.1, hx.2⟩, Int.fract_nonneg _,
      (Int.fract_lt_one _).le⟩).trans (le_max_left _ _)

/-- **Smooth functions on `P × ℝ²`, `1`-periodic in `t` and zero for `|s| > K`, are in the class
`c51_Bdd`.** -/
lemma pull257_bdd (B : Set P) {G : P × (ℝ × ℝ) → E} (hG : ContDiff ℝ ∞ G)
    (hper : ∀ p s t, G (p, (s, t + 1)) = G (p, (s, t))) {K : ℝ}
    (hK : ∀ p x, K < |x.1| → G (p, x) = 0) : GWMemoir.Comp51.c51_Bdd B G := by
  intro n p₀ _
  have hper' : ∀ z, iteratedFDeriv ℝ n G (z + ((0 : P), ((0 : ℝ), (1 : ℝ)))) =
      iteratedFDeriv ℝ n G z := by
    intro z
    have e : (fun w => G (w + ((0 : P), ((0 : ℝ), (1 : ℝ))))) = G := by
      funext w
      obtain ⟨p, s, t⟩ := w
      simpa using hper p s t
    rw [← iteratedFDeriv_comp_add_right, e]
  have hK' : ∀ p x, K < |x.1| → iteratedFDeriv ℝ n G (p, x) = 0 := by
    intro p x hx
    have ho : IsOpen {z : P × (ℝ × ℝ) | K < |z.2.1|} :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_fst.comp continuous_snd))
    have hev : G =ᶠ[𝓝 (p, x)] fun _ => 0 := by
      filter_upwards [ho.mem_nhds hx] with z hz using hK z.1 z.2 hz
    rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero]
    rfl
  obtain ⟨C, hC⟩ := pull257_bound_loc
    (hG.continuous_iteratedFDeriv (GWMemoir.Comp51.le_inf_nat n)) hper' hK' p₀
  exact ⟨C, Filter.mem_of_superset (Metric.ball_mem_nhds p₀ one_pos) fun p hp x => hC p hp x⟩

/-- The same bound for functions of `x` alone. -/
lemma pull257_bound_glob {F : ℝ × ℝ → E} (hF : Continuous F)
    (hper : ∀ x, F (x + ((0 : ℝ), (1 : ℝ))) = F x) {K : ℝ}
    (hK : ∀ x, K < |x.1| → F x = 0) : ∃ C, ∀ x, ‖F x‖ ≤ C := by
  obtain ⟨C, hC⟩ := pull257_bound_loc (P := ℝ) (F := fun z => F z.2) (hF.comp continuous_snd)
    (fun z => by simpa using hper z.2) (fun _ x hx => hK x hx) 0
  exact ⟨C, fun x => hC 0 (Metric.mem_ball_self one_pos) x⟩

end Bound

/-! ## 2. The profile `g(s, t) = κ(s) e^{-2π(s + it)}` -/

section Profile

/-- `e⁶`, a bound for `R(a)` where the remainder is not zero. -/
def pull257_K : ℝ := Real.exp 6

lemma pull257_K_pos : 0 < pull257_K := Real.exp_pos 6

/-- The cut-off `κ`: `1` on `[0, e⁶]`, `0` outside `[-2, e⁶ + 2]`. -/
def pull257_κ (σ : ℝ) : ℝ := stdCutoff (-σ - 1) * stdCutoff (σ - pull257_K - 1)

lemma pull257_contDiff_κ : ContDiff ℝ ∞ pull257_κ :=
  (isCutoff_stdCutoff.smooth.comp (contDiff_id.neg.sub contDiff_const)).mul
    (isCutoff_stdCutoff.smooth.comp ((contDiff_id.sub contDiff_const).sub contDiff_const))

lemma pull257_κ_one {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ pull257_K) : pull257_κ σ = 1 := by
  rw [pull257_κ, isCutoff_stdCutoff.one_of_le _ (by linarith),
    isCutoff_stdCutoff.one_of_le _ (by linarith), mul_one]

lemma pull257_κ_zero {σ : ℝ} (h : pull257_K + 2 < |σ|) : pull257_κ σ = 0 := by
  have hK := pull257_K_pos
  rcases lt_abs.1 h with h | h
  · rw [pull257_κ, isCutoff_stdCutoff.zero_of_ge (s := σ - pull257_K - 1) (by linarith),
      mul_zero]
  · rw [pull257_κ, isCutoff_stdCutoff.zero_of_ge (s := -σ - 1) (by linarith), zero_mul]

/-- The profile `g(s, t) = κ(s) e^{-2π(s + it)}`. -/
def pull257_g (x : ℝ × ℝ) : ℂ :=
  (pull257_κ x.1 : ℂ) * Complex.exp (-(2 * Real.pi) * ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I))

lemma pull257_contDiff_g : ContDiff ℝ ∞ pull257_g := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => (pull257_κ x.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (pull257_contDiff_κ.comp contDiff_fst)
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      -(2 * Real.pi : ℂ) * ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I) :=
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))
  exact h1.mul ((Complex.contDiff_exp (𝕜 := ℝ)).comp h2)

lemma pull257_exp_per (z : ℂ) :
    Complex.exp (-(2 * Real.pi) * (z + Complex.I)) = Complex.exp (-(2 * Real.pi) * z) := by
  have e : -(2 * Real.pi : ℂ) * (z + Complex.I) =
      -(2 * Real.pi) * z + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma pull257_exp_int (z : ℂ) (k : ℤ) :
    Complex.exp (-(2 * Real.pi) * (z + k * Complex.I)) = Complex.exp (-(2 * Real.pi) * z) := by
  have e : -(2 * Real.pi : ℂ) * (z + k * Complex.I) =
      -(2 * Real.pi) * z + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma pull257_g_per (s t : ℝ) : pull257_g (s, t + 1) = pull257_g (s, t) := by
  simp only [pull257_g]
  rw [show ((s : ℂ) + ((t + 1 : ℝ) : ℂ) * Complex.I) = ((s : ℂ) + (t : ℂ) * Complex.I) +
    Complex.I by push_cast; ring, pull257_exp_per]

lemma pull257_g_zero {x : ℝ × ℝ} (h : pull257_K + 2 < |x.1|) : pull257_g x = 0 := by
  simp [pull257_g, pull257_κ_zero h]

lemma pull257_g_one {x : ℝ × ℝ} (h0 : 0 ≤ x.1) (h1 : x.1 ≤ pull257_K) :
    pull257_g x = Complex.exp (-(2 * Real.pi) * ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I)) := by
  simp [pull257_g, pull257_κ_one h0 h1]

lemma pull257_fderiv_g_zero {x : ℝ × ℝ} (h : pull257_K + 2 < |x.1|) :
    fderiv ℝ pull257_g x = 0 := by
  have ho : IsOpen {y : ℝ × ℝ | pull257_K + 2 < |y.1|} :=
    isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
  have hev : pull257_g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [ho.mem_nhds h] with y hy using pull257_g_zero hy
  rw [hev.fderiv_eq]
  simp

/-- A common bound for `g` and `Dg`. -/
lemma pull257_g_bound : ∃ M : ℝ, 0 ≤ M ∧ (∀ x, ‖pull257_g x‖ ≤ M) ∧
    ∀ x, ‖fderiv ℝ pull257_g x‖ ≤ M := by
  obtain ⟨C₀, h₀⟩ := pull257_bound_glob pull257_contDiff_g.continuous
    (fun x => by obtain ⟨s, t⟩ := x; simpa using pull257_g_per s t)
    (fun x hx => pull257_g_zero hx)
  obtain ⟨C₁, h₁⟩ := pull257_bound_glob
    (pull257_contDiff_g.continuous_fderiv (by simp))
    (fun x => by simpa using GWMemoir.Comp51.c51_fderiv_per pull257_g_per x 1)
    (fun x hx => pull257_fderiv_g_zero hx)
  exact ⟨max (max C₀ C₁) 0, le_max_right _ _,
    fun x => (h₀ x).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun x => (h₁ x).trans ((le_max_right _ _).trans (le_max_left _ _))⟩

/-- The bound `M_g`. -/
def pull257_Mg : ℝ := Classical.choose pull257_g_bound

lemma pull257_Mg_nonneg : 0 ≤ pull257_Mg := (Classical.choose_spec pull257_g_bound).1

lemma pull257_norm_g (x : ℝ × ℝ) : ‖pull257_g x‖ ≤ pull257_Mg :=
  (Classical.choose_spec pull257_g_bound).2.1 x

lemma pull257_lip_g (x y : ℝ × ℝ) : ‖pull257_g x - pull257_g y‖ ≤ pull257_Mg * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (pull257_contDiff_g.differentiable (by simp)) z)
    (fun z _ => (Classical.choose_spec pull257_g_bound).2.2 z) (mem_univ y) (mem_univ x)

/-- `ε₀` of `c51_det_near_id`. -/
def pull257_ε₀ : ℝ := Classical.choose GWMemoir.Comp51.c51_det_near_id

lemma pull257_ε₀_pos : 0 < pull257_ε₀ :=
  (Classical.choose_spec GWMemoir.Comp51.c51_det_near_id).1

lemma pull257_det (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (hA : ‖A‖ ≤ pull257_ε₀) :
    1 / 2 ≤ |(ContinuousLinearMap.id ℝ (ℝ × ℝ) + A).det| :=
  (Classical.choose_spec GWMemoir.Comp51.c51_det_near_id).2 A hA

/-- The size `lam₀` of the remainder. -/
def pull257_lam₀ : ℝ := min (1 / 8) pull257_ε₀ / (pull257_Mg + 1)

lemma pull257_lam₀_pos : 0 < pull257_lam₀ := by
  have := pull257_Mg_nonneg
  have := pull257_ε₀_pos
  unfold pull257_lam₀
  positivity

lemma pull257_lam₀_mul_le : pull257_lam₀ * pull257_Mg ≤ min (1 / 8) pull257_ε₀ := by
  have hM := pull257_Mg_nonneg
  have hm : 0 ≤ min (1 / 8 : ℝ) pull257_ε₀ := le_min (by norm_num) pull257_ε₀_pos.le
  unfold pull257_lam₀
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

lemma pull257_lam₀_le : pull257_lam₀ ≤ 1 / 8 := by
  have hM := pull257_Mg_nonneg
  have hm : min (1 / 8 : ℝ) pull257_ε₀ ≤ 1 / 8 := min_le_left _ _
  have hm0 : 0 ≤ min (1 / 8 : ℝ) pull257_ε₀ := le_min (by norm_num) pull257_ε₀_pos.le
  unfold pull257_lam₀
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Profile

/-! ## 3. The coefficients -/

section Coef

/-- The bump `ρ`: support the disc `|a - 1/5| < 1/40`, `1` on `|a - 1/5| ≤ 1/80`. -/
def pull257_ρ : ContDiffBump (1 / 5 : ℂ) := ⟨1 / 80, 1 / 40, by norm_num, by norm_num⟩

/-- `λ(a) = λ₀ ρ(a)`. -/
def pull257_lam (a : ℂ) : ℝ := pull257_lam₀ * pull257_ρ a

lemma pull257_contDiff_lam : ContDiff ℝ ∞ pull257_lam :=
  contDiff_const.mul pull257_ρ.contDiff

lemma pull257_lam_nonneg (a : ℂ) : 0 ≤ pull257_lam a :=
  mul_nonneg pull257_lam₀_pos.le pull257_ρ.nonneg

lemma pull257_lam_le (a : ℂ) : pull257_lam a ≤ pull257_lam₀ :=
  mul_le_of_le_one_right pull257_lam₀_pos.le pull257_ρ.le_one

lemma pull257_lam_le8 (a : ℂ) : pull257_lam a ≤ 1 / 8 :=
  (pull257_lam_le a).trans pull257_lam₀_le

lemma pull257_lam_ne {a : ℂ} (h : pull257_lam a ≠ 0) :
    a ≠ 0 ∧ 1 / 6 < ‖a‖ ∧ ‖a‖ < 1 / 2 := by
  have h1 : pull257_ρ a ≠ 0 := fun h' => h (by simp [pull257_lam, h'])
  have h2 : a ∈ Metric.ball (1 / 5 : ℂ) pull257_ρ.rOut := pull257_ρ.support_eq ▸ h1
  change dist a (1 / 5) < 1 / 40 at h2
  rw [dist_eq_norm] at h2
  have h3 := norm_sub_norm_le a (1 / 5)
  have h4 := norm_sub_norm_le (1 / 5 : ℂ) a
  rw [norm_sub_rev] at h4
  have h5 : ‖(1 / 5 : ℂ)‖ = 1 / 5 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]
  exact ⟨norm_pos_iff.1 (by linarith), by linarith, by linarith⟩

lemma pull257_lam_zero : pull257_lam 0 = 0 := by
  by_contra h
  exact (pull257_lam_ne h).1 rfl

lemma pull257_lam_ev : pull257_lam =ᶠ[𝓝 0] 0 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 6)] with a ha
  by_contra h
  have := (pull257_lam_ne h).2.1
  rw [Metric.mem_ball, dist_zero_right] at ha
  linarith

lemma pull257_lam_fifth : pull257_lam (1 / 5) = pull257_lam₀ := by
  rw [pull257_lam, pull257_ρ.one_of_mem_closedBall
    (Metric.mem_closedBall_self (by norm_num [pull257_ρ])), mul_one]

lemma pull257_len_lt {a : ℂ} (h : pull257_lam a ≠ 0) : glLength a < pull257_K := by
  obtain ⟨_, h1, _⟩ := pull257_lam_ne h
  have h6 : ‖a‖⁻¹ < 6 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
  unfold glLength expProfile pull257_K
  have := Real.exp_lt_exp.2 h6
  have := Real.exp_pos 1
  linarith

lemma pull257_contDiffAt_len {a : ℂ} (ha : a ≠ 0) : ContDiffAt ℝ ∞ glLength a := by
  change ContDiffAt ℝ ∞ (fun a : ℂ => Real.exp ‖a‖⁻¹ - Real.exp 1) a
  exact (Real.contDiff_exp.contDiffAt.comp a
    ((contDiffAt_norm ℝ ha).inv (norm_ne_zero_iff.2 ha))).sub contDiffAt_const

/-- `u(a) = a/|a|`. -/
def pull257_u (a : ℂ) : ℂ := a * ((‖a‖ : ℂ))⁻¹

lemma pull257_norm_u_le (a : ℂ) : ‖pull257_u a‖ ≤ 1 := by
  by_cases ha : a = 0
  · simp [pull257_u, ha]
  · rw [pull257_u, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 ha)]

lemma pull257_contDiffAt_u {a : ℂ} (ha : a ≠ 0) : ContDiffAt ℝ ∞ pull257_u a :=
  contDiffAt_id.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp a (contDiffAt_norm ℝ ha)).inv
    (by simpa using ha))

/-- `a/|a| = e^{-2πiϑ(a)}`. -/
lemma pull257_u_twist {a : ℂ} (ha : a ≠ 0) :
    pull257_u a * Complex.exp (2 * Real.pi * Complex.I * (glTwist a : ℂ)) = 1 := by
  have hn : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by simpa using ha
  have hs := glTwist_spec a
  have hu : pull257_u a = Complex.exp (-2 * Real.pi * Complex.I * (glTwist a : ℂ)) := by
    rw [pull257_u, ← div_eq_mul_inv, div_eq_iff hn, mul_comm]
    exact hs
  rw [hu, ← Complex.exp_add]
  rw [show -2 * (Real.pi : ℂ) * Complex.I * (glTwist a : ℂ) +
    2 * Real.pi * Complex.I * (glTwist a : ℂ) = 0 by ring, Complex.exp_zero]

/-- `λ(a) a/|a|`, the coefficient of the `-` lift. -/
def pull257_Lm (a : ℂ) : ℂ := (pull257_lam a : ℂ) * pull257_u a

/-- `λ(a) (a/|a|) e^{-2πR(a)}`, the coefficient of `φ⁻`. -/
def pull257_Lf (a : ℂ) : ℂ := pull257_Lm a * (Real.exp (-(2 * Real.pi) * glLength a) : ℂ)

lemma pull257_Lm_of {a : ℂ} (h : pull257_lam a = 0) : pull257_Lm a = 0 := by
  simp [pull257_Lm, h]

lemma pull257_Lf_of {a : ℂ} (h : pull257_lam a = 0) : pull257_Lf a = 0 := by
  simp [pull257_Lf, pull257_Lm_of h]

lemma pull257_contDiff_of_local {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → F} (π : X →L[ℝ] ℂ)
    (h0 : ∀ x, π x = 0 → f =ᶠ[𝓝 x] fun _ => 0) (h : ∀ x, π x ≠ 0 → ContDiffAt ℝ ∞ f x) :
    ContDiff ℝ ∞ f :=
  contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : π x = 0
    · exact contDiffAt_const.congr_of_eventuallyEq (h0 x hx)
    · exact h x hx

lemma pull257_lam_ev_of {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (π : X →L[ℝ] ℂ)
    {x : X} (hx : π x = 0) : ∀ᶠ y in 𝓝 x, pull257_lam (π y) = 0 := by
  have := π.continuous.tendsto x
  rw [hx] at this
  exact this.eventually pull257_lam_ev

lemma pull257_contDiff_Lm : ContDiff ℝ ∞ pull257_Lm :=
  pull257_contDiff_of_local (ContinuousLinearMap.id ℝ ℂ)
    (fun x hx => by
      filter_upwards [pull257_lam_ev_of (ContinuousLinearMap.id ℝ ℂ) hx] with y hy
      exact pull257_Lm_of hy)
    (fun x hx => (Complex.ofRealCLM.contDiff.comp pull257_contDiff_lam).contDiffAt.mul
      (pull257_contDiffAt_u hx))

lemma pull257_contDiff_Lf : ContDiff ℝ ∞ pull257_Lf :=
  pull257_contDiff_of_local (ContinuousLinearMap.id ℝ ℂ)
    (fun x hx => by
      filter_upwards [pull257_lam_ev_of (ContinuousLinearMap.id ℝ ℂ) hx] with y hy
      exact pull257_Lf_of hy)
    (fun x hx => pull257_contDiff_Lm.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul (pull257_contDiffAt_len hx)))))

lemma pull257_norm_Lm_le (a : ℂ) : ‖pull257_Lm a‖ ≤ pull257_lam a := by
  rw [pull257_Lm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pull257_lam_nonneg a)]
  exact mul_le_of_le_one_right (pull257_lam_nonneg a) (pull257_norm_u_le a)

lemma pull257_one_le_c (a : ℂ) : 1 ≤ em257_c 1 a := by
  by_cases ha : a = 0
  · rw [ha, em257_c_zero]
  · rw [em257_c_of_ne ha]
    have hE := em257_E_pos ha
    rw [le_div_iff₀ (by positivity)]
    have := Real.add_one_le_exp (2 * 1 * em257_E a)
    linarith

lemma pull257_c_le (a : ℂ) : em257_c 1 a ≤ Real.exp 2 := by
  have := em257_c_le one_pos a
  simpa using this

end Coef

/-! ## 4. The maps `φ^±` -/

section Maps

/-- `e(z) = e^{-2πz}`. -/
abbrev pull257_e (z : ℂ) : ℂ := Complex.exp (-(2 * Real.pi) * z)

/-- `φ⁺(z) = z + c(a) + λ(a) e^{-2πz}`. -/
def pull257_Fp (p : ℂ × ℝ) (z : ℂ) : ℂ :=
  z + (em257_c 1 p.1 : ℂ) + (pull257_lam p.1 : ℂ) * pull257_e z

/-- `φ⁻(z') = z' - c(a) + λ(a) (a/|a|) e^{-2πR(a)} e^{-2πz'}`. -/
def pull257_Fm (p : ℂ × ℝ) (z : ℂ) : ℂ :=
  z - (em257_c 1 p.1 : ℂ) + pull257_Lf p.1 * pull257_e z

lemma pull257_norm_e (z : ℂ) : ‖pull257_e z‖ = Real.exp (-(2 * Real.pi) * z.re) := by
  rw [pull257_e, Complex.norm_exp]
  congr 1
  simp

lemma pull257_e_int (z : ℂ) (k : ℤ) : pull257_e (z + k * Complex.I) = pull257_e z :=
  pull257_exp_int z k

lemma pull257_hasDerivAt_e (z : ℂ) :
    HasDerivAt pull257_e (pull257_e z * (-(2 * Real.pi))) z := by
  have h := ((hasDerivAt_id z).const_mul (-(2 * Real.pi : ℂ))).cexp
  simp only [id, mul_one] at h
  exact h

/-- `e^{-2πz}` is `2π e^{-2πμ}`-Lipschitz on `Re z ≥ μ`. -/
lemma pull257_lip_e {μ : ℝ} {z w : ℂ} (hz : μ ≤ z.re) (hw : μ ≤ w.re) :
    ‖pull257_e z - pull257_e w‖ ≤ 2 * Real.pi * Real.exp (-(2 * Real.pi) * μ) * ‖z - w‖ := by
  have hc : Convex ℝ {y : ℂ | μ ≤ y.re} := (convex_Ici μ).linear_preimage Complex.reLm
  refine hc.norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (pull257_hasDerivAt_e y).differentiableAt) (fun y hy => ?_) hw hz
  rw [(pull257_hasDerivAt_e y).deriv, norm_mul, pull257_norm_e]
  have h1 : ‖(-(2 * Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [norm_neg]; simp [Real.pi_pos.le]
  rw [h1, mul_comm]
  have : Real.exp (-(2 * Real.pi) * y.re) ≤ Real.exp (-(2 * Real.pi) * μ) :=
    Real.exp_le_exp.2 (by have := Real.pi_pos; change μ ≤ y.re at hy; nlinarith)
  exact mul_le_mul_of_nonneg_left this (by positivity)

lemma pull257_pertP (a : ℂ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖(pull257_lam a : ℂ) * pull257_e z‖ ≤ pull257_lam a := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pull257_lam_nonneg a), pull257_norm_e]
  refine mul_le_of_le_one_right (pull257_lam_nonneg a) (Real.exp_le_one_iff.2 ?_)
  have := Real.pi_pos
  nlinarith

lemma pull257_pertM (a : ℂ) {z : ℂ} (hz : a = 0 ∨ -glLength a ≤ z.re) :
    ‖pull257_Lf a * pull257_e z‖ ≤ pull257_lam a := by
  by_cases hl : pull257_lam a = 0
  · rw [pull257_Lf_of hl, zero_mul, norm_zero, hl]
  have hz' : -glLength a ≤ z.re := hz.resolve_left fun h => hl (by rw [h, pull257_lam_zero])
  rw [pull257_Lf, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    pull257_norm_e, mul_assoc, ← Real.exp_add]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)).trans
    (pull257_norm_Lm_le a)
  have := Real.pi_pos
  nlinarith

lemma pull257_re_le (w : ℂ) {m : ℝ} (h : ‖w‖ ≤ m) : |w.re| ≤ m :=
  (Complex.abs_re_le_norm w).trans h

lemma pull257_Fp_re (p : ℂ × ℝ) (z : ℂ) :
    (pull257_Fp p z).re = z.re + em257_c 1 p.1 + ((pull257_lam p.1 : ℂ) * pull257_e z).re := by
  rw [pull257_Fp, Complex.add_re, Complex.add_re, Complex.ofReal_re]

lemma pull257_Fm_re (p : ℂ × ℝ) (z : ℂ) :
    (pull257_Fm p z).re = z.re - em257_c 1 p.1 + (pull257_Lf p.1 * pull257_e z).re := by
  rw [pull257_Fm, Complex.add_re, Complex.sub_re, Complex.ofReal_re]

lemma pull257_eq_of_le {x : ℂ} {q : ℝ} (hq : q < 1) (h : ‖x‖ ≤ q * ‖x‖) : x = 0 := by
  by_contra hx
  have := norm_pos_iff.2 hx
  nlinarith

lemma pull257_pi8 : 2 * Real.pi * (1 / 8) < 1 := by
  have := Real.pi_lt_d2
  linarith

end Maps

/-! ## 5. The data -/

section Data

lemma pull257_contDiff_Fp : ContDiff ℝ ∞ (fun q : (ℂ × ℝ) × ℂ => pull257_Fp q.1 q.2) :=
  (contDiff_snd.add (Complex.ofRealCLM.contDiff.comp
    (em257_contDiff_c.comp (contDiff_fst.comp contDiff_fst)))).add
    ((Complex.ofRealCLM.contDiff.comp (pull257_contDiff_lam.comp
      (contDiff_fst.comp contDiff_fst))).mul
      ((Complex.contDiff_exp (𝕜 := ℝ)).comp (contDiff_const.mul contDiff_snd)))

lemma pull257_contDiff_Fm : ContDiff ℝ ∞ (fun q : (ℂ × ℝ) × ℂ => pull257_Fm q.1 q.2) :=
  (contDiff_snd.sub (Complex.ofRealCLM.contDiff.comp
    (em257_contDiff_c.comp (contDiff_fst.comp contDiff_fst)))).add
    ((pull257_contDiff_Lf.comp (contDiff_fst.comp contDiff_fst)).mul
      ((Complex.contDiff_exp (𝕜 := ℝ)).comp (contDiff_const.mul contDiff_snd)))

lemma pull257_differentiable_e : Differentiable ℂ pull257_e :=
  fun z => (pull257_hasDerivAt_e z).differentiableAt

lemma pull257_Fp_holo (p : ℂ × ℝ) : Differentiable ℂ (pull257_Fp p) :=
  (differentiable_id.add_const _).add ((differentiable_const _).mul pull257_differentiable_e)

lemma pull257_Fm_holo (p : ℂ × ℝ) : Differentiable ℂ (pull257_Fm p) :=
  (differentiable_id.sub_const _).add ((differentiable_const _).mul pull257_differentiable_e)

lemma pull257_Fp_per (p : ℂ × ℝ) (z : ℂ) :
    pull257_Fp p (z + Complex.I) = pull257_Fp p z + Complex.I := by
  simp only [pull257_Fp, pull257_e, pull257_exp_per]; ring

lemma pull257_Fm_per (p : ℂ × ℝ) (z : ℂ) :
    pull257_Fm p (z + Complex.I) = pull257_Fm p z + Complex.I := by
  simp only [pull257_Fm, pull257_e, pull257_exp_per]; ring

lemma pull257_Fp_inj (p : ℂ × ℝ) {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re)
    (h : ∃ k : ℤ, pull257_Fp p z = pull257_Fp p w + k * Complex.I) :
    ∃ k : ℤ, z = w + k * Complex.I := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  set w' := w + k * Complex.I with hw'def
  have hw' : w'.re = w.re := by simp [w']
  have h1 : pull257_Fp p w' = pull257_Fp p w + k * Complex.I := by
    simp only [pull257_Fp, w', pull257_e_int]; ring
  have h2 := hk.trans h1.symm
  simp only [pull257_Fp] at h2
  have h3 : z - w' = (pull257_lam p.1 : ℂ) * (pull257_e w' - pull257_e z) := by
    linear_combination h2
  have h4 : ‖z - w'‖ ≤ (2 * Real.pi * (1 / 8)) * ‖z - w'‖ := by
    have hl := pull257_lip_e (μ := 0) (z := w') (w := z) (by rw [hw']; exact hw.le) hz.le
    rw [mul_zero, Real.exp_zero, mul_one, norm_sub_rev w' z] at hl
    calc ‖z - w'‖ = pull257_lam p.1 * ‖pull257_e w' - pull257_e z‖ := by
          rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pull257_lam_nonneg _)]
      _ ≤ (1 / 8) * (2 * Real.pi * ‖z - w'‖) :=
          mul_le_mul (pull257_lam_le8 _) hl (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  exact sub_eq_zero.1 (pull257_eq_of_le pull257_pi8 h4)

lemma pull257_norm_Lf_le (a : ℂ) :
    ‖pull257_Lf a‖ ≤ pull257_lam a * Real.exp (-(2 * Real.pi) * glLength a) := by
  rw [pull257_Lf, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (pull257_norm_Lm_le a) (Real.exp_pos _).le

lemma pull257_Fm_inj (p : ℂ × ℝ) {z w : ℂ} (hz : z ∈ tr257_stripM p.1)
    (hw : w ∈ tr257_stripM p.1)
    (h : ∃ k : ℤ, pull257_Fm p z = pull257_Fm p w + k * Complex.I) :
    ∃ k : ℤ, z = w + k * Complex.I := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  set w' := w + k * Complex.I with hw'def
  have hw' : w'.re = w.re := by simp [w']
  have h1 : pull257_Fm p w' = pull257_Fm p w + k * Complex.I := by
    simp only [pull257_Fm, w', pull257_e_int]; ring
  have h2 := hk.trans h1.symm
  simp only [pull257_Fm] at h2
  have h3 : z - w' = pull257_Lf p.1 * (pull257_e w' - pull257_e z) := by
    linear_combination h2
  by_cases hl : pull257_lam p.1 = 0
  · rw [pull257_Lf_of hl, zero_mul] at h3
    exact sub_eq_zero.1 h3
  have hne : p.1 ≠ 0 := fun h => hl (by rw [h, pull257_lam_zero])
  have hz' : -glLength p.1 ≤ z.re := (hz.2.resolve_left hne).le
  have hw'' : -glLength p.1 ≤ w'.re := by rw [hw']; exact (hw.2.resolve_left hne).le
  have h4 : ‖z - w'‖ ≤ (2 * Real.pi * (1 / 8)) * ‖z - w'‖ := by
    have hl' := pull257_lip_e (z := w') (w := z) hw'' hz'
    rw [norm_sub_rev w' z] at hl'
    have he : Real.exp (-(2 * Real.pi) * glLength p.1) *
        Real.exp (-(2 * Real.pi) * -glLength p.1) = 1 := by
      rw [← Real.exp_add]; simp
    calc ‖z - w'‖ = ‖pull257_Lf p.1‖ * ‖pull257_e w' - pull257_e z‖ := by
          rw [h3, norm_mul]
      _ ≤ (pull257_lam p.1 * Real.exp (-(2 * Real.pi) * glLength p.1)) *
            (2 * Real.pi * Real.exp (-(2 * Real.pi) * -glLength p.1) * ‖z - w'‖) :=
          mul_le_mul (pull257_norm_Lf_le _) hl' (norm_nonneg _)
            (mul_nonneg (pull257_lam_nonneg _) (Real.exp_pos _).le)
      _ = pull257_lam p.1 * (2 * Real.pi * ‖z - w'‖) := by
          linear_combination (pull257_lam p.1 * (2 * Real.pi * ‖z - w'‖)) * he
      _ ≤ (1 / 8) * (2 * Real.pi * ‖z - w'‖) :=
          mul_le_mul_of_nonneg_right (pull257_lam_le8 _) (by positivity)
      _ = _ := by ring
  exact sub_eq_zero.1 (pull257_eq_of_le pull257_pi8 h4)

lemma pull257_Fp_maps (p : ℂ × ℝ) {z : ℂ} (hz : z ∈ tr257_stripP p.1) :
    pull257_Fp p z ∈ tr257_stripP (em257_b 1 p.1) := by
  have hc := pull257_one_le_c p.1
  have hr := abs_le.1 (pull257_re_le _ ((pull257_pertP p.1 hz.1.le).trans (pull257_lam_le8 _)))
  refine ⟨by rw [pull257_Fp_re]; linarith [hz.1], ?_⟩
  by_cases ha : p.1 = 0
  · left; rw [ha, em257_b_zero]
  · right
    have h := hz.2.resolve_left ha
    rw [em257_len one_pos.le ha, pull257_Fp_re]
    linarith

lemma pull257_Fm_maps (p : ℂ × ℝ) {z : ℂ} (hz : z ∈ tr257_stripM p.1) :
    pull257_Fm p z ∈ tr257_stripM (em257_b 1 p.1) := by
  have hc := pull257_one_le_c p.1
  have hr := abs_le.1 (pull257_re_le _ ((pull257_pertM p.1 (hz.2.imp id le_of_lt)).trans
    (pull257_lam_le8 _)))
  refine ⟨by rw [pull257_Fm_re]; linarith [hz.1], ?_⟩
  by_cases ha : p.1 = 0
  · left; rw [ha, em257_b_zero]
  · right
    have h := hz.2.resolve_left ha
    rw [em257_len one_pos.le ha, pull257_Fm_re]
    linarith

lemma pull257_compat (p : ℂ × ℝ) (ha : p.1 ≠ 0) (z : ℂ) :
    pull257_Fm p (z - (glLength p.1 + glTwist p.1 * Complex.I)) =
      pull257_Fp p z - (glLength (em257_b 1 p.1) + glTwist (em257_b 1 p.1) * Complex.I) +
        ((0 : ℤ) : ℂ) * Complex.I := by
  rw [em257_len one_pos.le ha, em257_twist_b one_pos.le]
  have hexp : pull257_e (z - (glLength p.1 + glTwist p.1 * Complex.I)) =
      pull257_e z * ((Real.exp (2 * Real.pi * glLength p.1) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (glTwist p.1 : ℂ))) := by
    rw [pull257_e, pull257_e, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h1 : (Real.exp (-(2 * Real.pi) * glLength p.1) : ℂ) *
      (Real.exp (2 * Real.pi * glLength p.1) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  have h2 := pull257_u_twist ha
  simp only [pull257_Fm, pull257_Fp, pull257_Lf, pull257_Lm, hexp]
  push_cast at h1 ⊢
  linear_combination ((pull257_lam p.1 : ℂ) * pull257_e z *
    Complex.exp (-(2 * Real.pi) * (glLength p.1 : ℂ)) *
    Complex.exp (2 * Real.pi * (glLength p.1 : ℂ))) * h2 +
    ((pull257_lam p.1 : ℂ) * pull257_e z) * h1

lemma pull257_covP (p : ℂ × ℝ) (w : ℂ) (hw1 : Real.exp 2 + 1 ≤ w.re)
    (hw2 : p.1 = 0 ∨ w.re ≤ glLength (em257_b 1 p.1) - (Real.exp 2 + 1)) :
    ∃ z ∈ tr257_stripP p.1, ∃ k : ℤ, pull257_Fp p z = w + k * Complex.I := by
  have hc1 := pull257_one_le_c p.1
  have hc2 := pull257_c_le p.1
  set T : ℂ → ℂ := fun z => w - (em257_c 1 p.1 : ℂ) - (pull257_lam p.1 : ℂ) * pull257_e z
    with hT
  set S : Set ℂ := {z | 0 ≤ z.re} with hS
  have hTre : ∀ z ∈ S, |(T z).re - (w.re - em257_c 1 p.1)| ≤ 1 / 8 := by
    intro z hz
    have e : (T z).re - (w.re - em257_c 1 p.1) = -((pull257_lam p.1 : ℂ) * pull257_e z).re := by
      simp only [T, Complex.sub_re, Complex.ofReal_re]; ring
    rw [e, abs_neg]
    exact pull257_re_le _ ((pull257_pertP p.1 hz).trans (pull257_lam_le8 _))
  have hmaps : MapsTo T S S := fun z hz => by
    have := abs_le.1 (hTre z hz)
    change 0 ≤ (T z).re
    linarith
  have hπ : (0 : ℝ) ≤ Real.pi / 4 := by positivity
  have hK : (Real.pi / 4).toNNReal < 1 := by
    rw [Real.toNNReal_lt_one]
    have := Real.pi_lt_d2
    linarith
  have hlip : LipschitzWith (Real.pi / 4).toNNReal (hmaps.restrict T S S) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply,
      dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hπ]
    have e : T x - T y = (pull257_lam p.1 : ℂ) * (pull257_e y - pull257_e x) := by
      simp only [T]; ring
    have hl := pull257_lip_e (μ := 0) (z := (y : ℂ)) (w := (x : ℂ)) y.2 x.2
    rw [mul_zero, Real.exp_zero, mul_one, norm_sub_rev (y : ℂ) x] at hl
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pull257_lam_nonneg _)]
    calc pull257_lam p.1 * ‖pull257_e y - pull257_e x‖
        ≤ (1 / 8) * (2 * Real.pi * ‖(x : ℂ) - y‖) :=
          mul_le_mul (pull257_lam_le8 _) hl (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  obtain ⟨y, hyS, hfix, -⟩ := ContractingWith.exists_fixedPoint'
    (isClosed_le continuous_const Complex.continuous_re).isComplete hmaps ⟨hK, hlip⟩
    (x := 0) (by simp) (edist_ne_top _ _)
  have hy : T y = y := hfix
  have hre := abs_le.1 (hTre y hyS)
  rw [hy] at hre
  refine ⟨y, ⟨by linarith, ?_⟩, 0, ?_⟩
  · by_cases ha : p.1 = 0
    · exact Or.inl ha
    · right
      have h := hw2.resolve_left ha
      rw [em257_len one_pos.le ha] at h
      linarith
  · have : pull257_Fp p y = T y + (em257_c 1 p.1 : ℂ) + (pull257_lam p.1 : ℂ) * pull257_e y := by
      rw [hy]; rfl
    rw [this]
    simp only [T]
    push_cast
    ring

lemma pull257_covM (p : ℂ × ℝ) (ha : p.1 = 0) (w : ℂ) (hw : w.re ≤ -(Real.exp 2 + 1)) :
    ∃ z ∈ tr257_stripM p.1, ∃ k : ℤ, pull257_Fm p z = w + k * Complex.I := by
  have hc2 := pull257_c_le p.1
  have hl : pull257_lam p.1 = 0 := by rw [ha, pull257_lam_zero]
  refine ⟨w + (em257_c 1 p.1 : ℂ), ⟨?_, Or.inl ha⟩, 0, ?_⟩
  · simp only [Complex.add_re, Complex.ofReal_re]; linarith
  · simp only [pull257_Fm, pull257_Lf_of hl]; push_cast; ring

/-- **The family with `r ≠ 0`** (see the module docstring). -/
def pull257_witData : tr257_Data ℝ where
  ε := 1 / 2
  ε_pos := by norm_num
  ε_le := le_rfl
  V := univ
  isOpen_V := isOpen_univ
  b p := em257_b 1 p.1
  b_smooth := (em257_shiftData 1 one_pos).b_smooth
  b_zero := (em257_shiftData 1 one_pos).b_zero
  b_lt := (em257_shiftData 1 one_pos).b_lt
  b_ne := (em257_shiftData 1 one_pos).b_ne
  Fp := pull257_Fp
  Fm := pull257_Fm
  Fp_smooth := pull257_contDiff_Fp.contDiffOn
  Fm_smooth := pull257_contDiff_Fm.contDiffOn
  Fp_holo p _ := (pull257_Fp_holo p).differentiableOn
  Fm_holo p _ := (pull257_Fm_holo p).differentiableOn
  Fp_per := pull257_Fp_per
  Fm_per := pull257_Fm_per
  Fp_inj p _ _ hz _ hw h := pull257_Fp_inj p hz.1 hw.1 h
  Fm_inj p _ _ hz _ hw h := pull257_Fm_inj p hz hw h
  Fp_maps p _ _ hz := pull257_Fp_maps p hz
  Fm_maps p _ _ hz := pull257_Fm_maps p hz
  compat p _ ha z _ := ⟨0, pull257_compat p ha z⟩
  H := Real.exp 2 + 1
  H_pos := by positivity
  covP p _ w hw1 hw2 := pull257_covP p w hw1 hw2
  covM p _ ha w hw := pull257_covM p ha w hw

end Data

/-! ## 6. The middle condition -/

/-- **`φ⁺` moves the middle circle by less than `1/2`.** -/
theorem pull257_witData_middle : pull257_Middle pull257_witData := by
  intro p _ ha z hz
  have hr := abs_le.1 (pull257_re_le _ ((pull257_pertP p.1 hz.1.le).trans (pull257_lam_le8 _)))
  change (_ → (pull257_Fp p z).re < glLength (em257_b 1 p.1) / 2 + 1) ∧
    (_ → glLength (em257_b 1 p.1) / 2 - 1 < (pull257_Fp p z).re)
  rw [em257_len one_pos.le ha, pull257_Fp_re]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

/-! ## 7. The lifts -/

section Lifts

/-- `u ↦ (Re u, Im u)`. -/
def pull257_vec (u : ℂ) : ℝ × ℝ := (u.re, u.im)

lemma pull257_contDiff_vec : ContDiff ℝ ∞ pull257_vec := by
  have : pull257_vec = Complex.equivRealProdCLM := by
    funext u; simp [pull257_vec]
  rw [this]
  exact Complex.equivRealProdCLM.contDiff

lemma pull257_norm_vec (u : ℂ) : ‖pull257_vec u‖ ≤ ‖u‖ := by
  simp only [pull257_vec, Prod.norm_def, Real.norm_eq_abs]
  exact max_le (Complex.abs_re_le_norm u) (Complex.abs_im_le_norm u)

lemma pull257_vec_sub (u v : ℂ) : pull257_vec u - pull257_vec v = pull257_vec (u - v) := by
  simp [pull257_vec]

lemma pull257_vec_zero : pull257_vec 0 = 0 := by simp [pull257_vec]

lemma pull257_eq_of_le2 {x : ℝ × ℝ} {q : ℝ} (hq : q < 1) (h : ‖x‖ ≤ q * ‖x‖) : x = 0 := by
  by_contra hx
  have := norm_pos_iff.2 hx
  nlinarith

/-- **Normal forms with small Lipschitz remainder** satisfy `c51_NormalForm`. -/
lemma pull257_nf {B : Set (ℂ × ℝ)} (hB : IsOpen B) {d : ℂ × ℝ → ℝ × ℝ}
    {r : (ℂ × ℝ) × (ℝ × ℝ) → ℝ × ℝ} (hd : ContDiff ℝ ∞ d) (hr : ContDiff ℝ ∞ r)
    (hper : ∀ p s t, r (p, (s, t + 1)) = r (p, (s, t))) {K : ℝ}
    (hK : ∀ p x, K < |x.1| → r (p, x) = 0)
    (hlip : ∀ p x y, ‖r (p, x) - r (p, y)‖ ≤ min (1 / 8) pull257_ε₀ * ‖x - y‖) :
    GWMemoir.Comp51.c51_NormalForm B d r where
  isOpen := hB
  smooth_d := hd
  smooth_r := hr
  per_r := hper
  bdd_r := pull257_bdd B hr hper hK
  decay _ _ ε hε := ⟨K, Eventually.of_forall fun p x hx => by
    have ho : IsOpen {y : ℝ × ℝ | K < |y.1|} :=
      isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
    have hev : (fun y => r (p, y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [ho.mem_nhds hx] with y hy using hK p y hy
    rw [hev.fderiv_eq]
    simpa using hε.le⟩
  inj p _ := by
    intro x y k h
    refine ⟨k, ?_⟩
    have hP : Function.Periodic (fun x => r (p, x)) ((0 : ℝ), (1 : ℝ)) := fun x => by
      obtain ⟨s, t⟩ := x; simpa using hper p s t
    have e : (k : ℤ) • ((0 : ℝ), (1 : ℝ)) = (0, (k : ℝ)) := by ext <;> simp
    have hy : r (p, y + (0, (k : ℝ))) = r (p, y) := by
      have := hP.zsmul k y
      rw [e] at this
      exact this
    have h' : x + d p + r (p, x) = y + d p + r (p, y) + (0, (k : ℝ)) := h
    have h2 : x - (y + (0, (k : ℝ))) = r (p, y + (0, (k : ℝ))) - r (p, x) := by
      rw [hy]
      have := congrArg (fun v => v - (d p + r (p, x)) - (y + (0, (k : ℝ)))) h'
      rw [show x + d p + r (p, x) - (d p + r (p, x)) - (y + (0, (k : ℝ))) =
        x - (y + (0, (k : ℝ))) by abel] at this
      rw [this]
      abel
    have h3 : ‖x - (y + (0, (k : ℝ)))‖ ≤ (1 / 8) * ‖x - (y + (0, (k : ℝ)))‖ :=
      calc ‖x - (y + (0, (k : ℝ)))‖ = ‖r (p, y + (0, (k : ℝ))) - r (p, x)‖ := by rw [h2]
        _ ≤ min (1 / 8) pull257_ε₀ * ‖y + (0, (k : ℝ)) - x‖ := hlip p _ _
        _ ≤ _ := by
          rw [norm_sub_rev (y + _) x]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
    exact sub_eq_zero.1 (pull257_eq_of_le2 (by norm_num) h3)
  det_ne p _ x := by
    rw [GWMemoir.Comp51.c51_fderiv_nf_slice hr p x]
    have hm : 0 ≤ min (1 / 8 : ℝ) pull257_ε₀ := le_min (by norm_num) pull257_ε₀_pos.le
    have hL : LipschitzWith (min (1 / 8 : ℝ) pull257_ε₀).toNNReal (fun y => r (p, y)) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hm]
        exact hlip p x y
    have hA := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hL
    rw [Real.coe_toNNReal _ hm] at hA
    have := pull257_det _ (hA.trans (min_le_right _ _))
    intro h0
    rw [h0, abs_zero] at this
    norm_num at this

/-- `d⁺(a) = (c(a), 0)`. -/
def pull257_dP (p : ℂ × ℝ) : ℝ × ℝ := (em257_c 1 p.1, 0)

/-- `r⁺(a, x) = λ(a) g(x)`. -/
def pull257_rP (q : (ℂ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  pull257_vec ((pull257_lam q.1.1 : ℂ) * pull257_g q.2)

/-- `d⁻(a) = (-c(a), 0)`. -/
def pull257_dM (p : ℂ × ℝ) : ℝ × ℝ := (-em257_c 1 p.1, 0)

/-- `r⁻(a, x) = λ(a) (a/|a|) g(s + R(a), t)`. -/
def pull257_rM (q : (ℂ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  pull257_vec (pull257_Lm q.1.1 * pull257_g (q.2.1 + glLength q.1.1, q.2.2))

/-- The lift `Ψ⁺`. -/
abbrev pull257_Ψp : (ℂ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := GWMemoir.Comp51.c51_nf pull257_dP pull257_rP

/-- The lift `Ψ⁻`. -/
abbrev pull257_Ψm : (ℂ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := GWMemoir.Comp51.c51_nf pull257_dM pull257_rM

lemma pull257_contDiff_dP : ContDiff ℝ ∞ pull257_dP :=
  (em257_contDiff_c.comp contDiff_fst).prodMk contDiff_const

lemma pull257_contDiff_dM : ContDiff ℝ ∞ pull257_dM :=
  (em257_contDiff_c.comp contDiff_fst).neg.prodMk contDiff_const

lemma pull257_contDiff_rP : ContDiff ℝ ∞ pull257_rP :=
  pull257_contDiff_vec.comp ((Complex.ofRealCLM.contDiff.comp (pull257_contDiff_lam.comp
    (contDiff_fst.comp contDiff_fst))).mul (pull257_contDiff_g.comp contDiff_snd))

lemma pull257_contDiff_rM : ContDiff ℝ ∞ pull257_rM := by
  refine pull257_contDiff_of_local ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℂ × ℝ) (ℝ × ℝ))) (fun q hq => ?_) (fun q hq => ?_)
  · filter_upwards [pull257_lam_ev_of _ hq] with y hy
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst']
      at hy
    simp [pull257_rM, pull257_Lm_of hy, pull257_vec_zero]
  · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst']
      at hq
    have h1 : ContDiffAt ℝ ∞ (fun q : (ℂ × ℝ) × (ℝ × ℝ) => glLength q.1.1) q :=
      ContDiffAt.comp (g := glLength) (f := fun q : (ℂ × ℝ) × (ℝ × ℝ) => q.1.1) q
        (pull257_contDiffAt_len hq) (contDiff_fst.comp contDiff_fst).contDiffAt
    exact pull257_contDiff_vec.contDiffAt.comp q
      ((pull257_contDiff_Lm.comp (contDiff_fst.comp contDiff_fst)).contDiffAt.mul
        (pull257_contDiff_g.contDiffAt.comp q
          (((contDiff_fst.comp contDiff_snd).contDiffAt.add h1).prodMk
            (contDiff_snd.comp contDiff_snd).contDiffAt)))

lemma pull257_rP_per (p : ℂ × ℝ) (s t : ℝ) :
    pull257_rP (p, (s, t + 1)) = pull257_rP (p, (s, t)) := by
  simp only [pull257_rP, pull257_g_per]

lemma pull257_rM_per (p : ℂ × ℝ) (s t : ℝ) :
    pull257_rM (p, (s, t + 1)) = pull257_rM (p, (s, t)) := by
  simp only [pull257_rM, pull257_g_per]

lemma pull257_rP_zero (p : ℂ × ℝ) (x : ℝ × ℝ) (hx : pull257_K + 2 < |x.1|) :
    pull257_rP (p, x) = 0 := by
  simp [pull257_rP, pull257_g_zero hx, pull257_vec_zero]

lemma pull257_rM_zero (p : ℂ × ℝ) (x : ℝ × ℝ) (hx : 2 * pull257_K + 2 < |x.1|) :
    pull257_rM (p, x) = 0 := by
  by_cases hl : pull257_lam p.1 = 0
  · simp [pull257_rM, pull257_Lm_of hl, pull257_vec_zero]
  have hR := pull257_len_lt hl
  have hR0 := (four_lt_glLength (pull257_lam_ne hl).1 (pull257_lam_ne hl).2.2)
  have : pull257_K + 2 < |x.1 + glLength p.1| := by
    rcases lt_abs.1 hx with h | h
    · rw [lt_abs]; left; linarith
    · rw [lt_abs]; right; linarith
  simp [pull257_rM, pull257_g_zero (x := (x.1 + glLength p.1, x.2)) this, pull257_vec_zero]

lemma pull257_lip_rP (p : ℂ × ℝ) (x y : ℝ × ℝ) :
    ‖pull257_rP (p, x) - pull257_rP (p, y)‖ ≤ min (1 / 8) pull257_ε₀ * ‖x - y‖ := by
  rw [pull257_rP, pull257_rP, pull257_vec_sub, ← mul_sub]
  refine (pull257_norm_vec _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pull257_lam_nonneg _)]
  calc pull257_lam p.1 * ‖pull257_g x - pull257_g y‖
      ≤ pull257_lam₀ * (pull257_Mg * ‖x - y‖) :=
        mul_le_mul (pull257_lam_le _) (pull257_lip_g x y) (norm_nonneg _) pull257_lam₀_pos.le
    _ = (pull257_lam₀ * pull257_Mg) * ‖x - y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right pull257_lam₀_mul_le (norm_nonneg _)

lemma pull257_lip_rM (p : ℂ × ℝ) (x y : ℝ × ℝ) :
    ‖pull257_rM (p, x) - pull257_rM (p, y)‖ ≤ min (1 / 8) pull257_ε₀ * ‖x - y‖ := by
  rw [pull257_rM, pull257_rM, pull257_vec_sub, ← mul_sub]
  refine (pull257_norm_vec _).trans ?_
  rw [norm_mul]
  have e : ((x.1 + glLength p.1, x.2) : ℝ × ℝ) - (y.1 + glLength p.1, y.2) = x - y := by
    ext <;> simp
  have hg := pull257_lip_g (x.1 + glLength p.1, x.2) (y.1 + glLength p.1, y.2)
  rw [e] at hg
  calc ‖pull257_Lm p.1‖ * ‖pull257_g (x.1 + glLength p.1, x.2) -
        pull257_g (y.1 + glLength p.1, y.2)‖
      ≤ pull257_lam₀ * (pull257_Mg * ‖x - y‖) :=
        mul_le_mul ((pull257_norm_Lm_le _).trans (pull257_lam_le _)) hg (norm_nonneg _)
          pull257_lam₀_pos.le
    _ = (pull257_lam₀ * pull257_Mg) * ‖x - y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right pull257_lam₀_mul_le (norm_nonneg _)

lemma pull257_norm_rP (p : ℂ × ℝ) (x : ℝ × ℝ) : ‖pull257_rP (p, x)‖ ≤ 1 / 8 := by
  refine (pull257_norm_vec _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pull257_lam_nonneg _)]
  calc pull257_lam p.1 * ‖pull257_g x‖ ≤ pull257_lam₀ * pull257_Mg :=
        mul_le_mul (pull257_lam_le _) (pull257_norm_g x) (norm_nonneg _) pull257_lam₀_pos.le
    _ ≤ _ := pull257_lam₀_mul_le.trans (min_le_left _ _)

lemma pull257_norm_rM (p : ℂ × ℝ) (x : ℝ × ℝ) : ‖pull257_rM (p, x)‖ ≤ 1 / 8 := by
  refine (pull257_norm_vec _).trans ?_
  rw [norm_mul]
  calc ‖pull257_Lm p.1‖ * ‖pull257_g (x.1 + glLength p.1, x.2)‖ ≤ pull257_lam₀ * pull257_Mg :=
        mul_le_mul ((pull257_norm_Lm_le _).trans (pull257_lam_le _)) (pull257_norm_g _)
          (norm_nonneg _) pull257_lam₀_pos.le
    _ ≤ _ := pull257_lam₀_mul_le.trans (min_le_left _ _)

lemma pull257_nfP : GWMemoir.Comp51.c51_NormalForm pull257_witData.dom pull257_dP pull257_rP :=
  pull257_nf pull257_witData.isOpen_dom pull257_contDiff_dP pull257_contDiff_rP pull257_rP_per
    pull257_rP_zero pull257_lip_rP

lemma pull257_nfM : GWMemoir.Comp51.c51_NormalForm pull257_witData.dom pull257_dM pull257_rM :=
  pull257_nf pull257_witData.isOpen_dom pull257_contDiff_dM pull257_contDiff_rM pull257_rM_per
    pull257_rM_zero pull257_lip_rM

lemma pull257_fst_le (v : ℝ × ℝ) {m : ℝ} (h : ‖v‖ ≤ m) : |v.1| ≤ m :=
  (GWMemoir.Comp51.abs_fst_le_norm' v).trans h

/-- On the windows, `λ(a) g(x) = λ(a) e^{-2πz}`. -/
lemma pull257_lam_g (p : ℂ × ℝ) (hp : ‖p.1‖ < 1 / 2) {x : ℝ × ℝ} (h0 : 0 < x.1)
    (h : p.1 = 0 ∨ x.1 < glLength p.1 / 2 + 1) :
    (pull257_lam p.1 : ℂ) * pull257_g x =
      (pull257_lam p.1 : ℂ) * pull257_e ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I) := by
  by_cases hl : pull257_lam p.1 = 0
  · simp [hl]
  have hne := (pull257_lam_ne hl).1
  have hR := pull257_len_lt hl
  have hR4 := four_lt_glLength hne hp
  have h1 := h.resolve_left hne
  rw [pull257_g_one h0.le (by linarith)]

lemma pull257_Lm_g (p : ℂ × ℝ) (hp : ‖p.1‖ < 1 / 2) {x : ℝ × ℝ} (h0 : x.1 < 0)
    (h : p.1 = 0 ∨ -(glLength p.1 / 2 + 1) < x.1) :
    pull257_Lm p.1 * pull257_g (x.1 + glLength p.1, x.2) =
      pull257_Lf p.1 * pull257_e ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I) := by
  by_cases hl : pull257_lam p.1 = 0
  · simp [pull257_Lm_of hl, pull257_Lf_of hl]
  have hne := (pull257_lam_ne hl).1
  have hR := pull257_len_lt hl
  have hR4 := four_lt_glLength hne hp
  have h1 := h.resolve_left hne
  rw [pull257_g_one (by simp; linarith) (by simp; linarith), pull257_Lf, mul_assoc]
  congr 1
  rw [pull257_e, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The lifts of `φ^±` to the half-cylinders.** -/
theorem pull257_witData_lifts : pull257_Lifts pull257_witData pull257_Ψp pull257_Ψm where
  pos := ⟨pull257_nfP.mapHyp, fun p _ x hx => by
    have hc := pull257_one_le_c p.1
    have hr := abs_le.1 (pull257_fst_le _ (pull257_norm_rP p x))
    change 0 < (x + pull257_dP p + pull257_rP (p, x)).1
    simp only [Prod.fst_add, pull257_dP]
    linarith⟩
  neg := ⟨pull257_nfM.mapHyp, fun p _ x hx => by
    have hc := pull257_one_le_c p.1
    have hr := abs_le.1 (pull257_fst_le _ (pull257_norm_rM p x))
    change (x + pull257_dM p + pull257_rM (p, x)).1 < 0
    simp only [Prod.fst_add, pull257_dM]
    linarith⟩
  eqP p hp x hx h := by
    change x + pull257_dP p + pull257_rP (p, x) = ((pull257_Fp p _).re, (pull257_Fp p _).im)
    rw [pull257_rP, pull257_lam_g p hp.1 hx h]
    ext <;> simp [pull257_dP, pull257_vec, pull257_Fp]
  eqM p hp x hx h := by
    change x + pull257_dM p + pull257_rM (p, x) = ((pull257_Fm p _).re, (pull257_Fm p _).im)
    rw [pull257_rM, pull257_Lm_g p hp.1 hx h]
    ext
    · simp [pull257_dM, pull257_vec, pull257_Fm]; ring
    · simp [pull257_dM, pull257_vec, pull257_Fm]

end Lifts

/-! ## 8. Theorem 2.57 for the family -/

/-- **The remainder is not zero**: `φ⁺_{(1/5, 0)}(z) - z` is not constant. -/
theorem pull257_witData_r_ne :
    pull257_witData.Fp (1 / 5, 0) 1 - 1 ≠ pull257_witData.Fp (1 / 5, 0) 2 - 2 := by
  intro h
  change pull257_Fp (1 / 5, 0) 1 - 1 = pull257_Fp (1 / 5, 0) 2 - 2 at h
  simp only [pull257_Fp, pull257_e, pull257_lam_fifth] at h
  have h2 : (pull257_lam₀ : ℂ) *
      (Complex.exp (-(2 * Real.pi) * 1) - Complex.exp (-(2 * Real.pi) * 2)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact pull257_lam₀_pos.ne' (Complex.ofReal_eq_zero.1 h3)
  · have e1 : Complex.exp (-(2 * Real.pi) * 1) = (Real.exp (-(2 * Real.pi)) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have e2 : Complex.exp (-(2 * Real.pi) * 2) = (Real.exp (-(4 * Real.pi)) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [e1, e2, ← Complex.ofReal_sub, Complex.ofReal_eq_zero, sub_eq_zero] at h3
    have := Real.exp_injective h3
    linarith [Real.pi_pos]

/-- **Theorem 2.57 for the family with `r ≠ 0`** (HWZ, *Applications of Polyfold Theory I*,
Theorem 2.57, p. 58), with `δ_m = m + 1` and two different cut-offs `β = cc257_altCutoff`,
`β' = stdCutoff`: the transition map of `pull257_witData` is sc-smooth. -/
theorem pull257_witData_theorem :
    MemoirTheorem257 (fun m : ℕ => (m : ℝ) + 1) (by positivity)
      (fun i j h => by simp only; exact_mod_cast Nat.add_lt_add_right h 1)
      cc257_isCutoff_alt isCutoff_stdCutoff pull257_witData :=
  memoir_theorem_2_57_of_lifts _ _ _ isCutoff_stdCutoff cc257_isCutoff_alt (by norm_num)
    pull257_witData_lifts pull257_witData_middle

end GWMemoir.Neck.Trans257
