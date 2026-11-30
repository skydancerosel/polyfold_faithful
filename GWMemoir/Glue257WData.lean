import GWMemoir.Glue257WFlat
import GWMemoir.Pull257Wit

/-!
# A family with a remainder that is not Lipschitz-small at `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57
(p. 58).

The family of this file has `W = ℝ`, `V = ℝ`, `ε = 1/2`, `b(a) = a/(1 + ν(a))` and `c(a) ≥ 1` as
in `em257_shiftData 1` (so `R(b(a)) = R(a) + 2c(a)` and `ϑ(b(a)) = ϑ(a)`), and, with `κ = 1/16`,

* `φ⁺(z) = z + c(a) + κ e^{-4πz}`,
* `φ⁻(z') = z' - c(a) + κ L(a) e^{-4πz'}`, `L(a) = (a/|a|)² e^{-4πR(a)}` (`L(0) = 0`).

The two formulas are the same map through `[s', t'] = [s - R(a), t - ϑ(a)]`, because
`(a/|a|)² = e^{-4πiϑ(a)}`.  The coefficient `L` is smooth on `ℂ`: with `E(a) = e^{-1/|a|}`,
`L(a) = a² g(a) F(E(a))`, where `g(a) = E(a)/|a|²` and `F(x) = e^{4πe} e^{-4π/x}/x` are smooth
(`glw257_L_eq`).

At `a = 0` the remainder `φ⁺(z) - z - c(0) = κ e^{-4πz}` has Lipschitz constant `4πκ = π/4` on
`s ≥ 0`: less than `1`, so `φ⁺` is injective, and larger than the bound `q₀ ≤ 1/8` of
`lift257_Ext`.

## Main results

* `glw257_L`, `glw257_contDiff_L`, `glw257_L_eq`: the coefficient `L`.
* **`glw257_data`**: the family (a `tr257_Data ℝ`).
-/

open Set Filter Topology Polynomial
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. The coefficient `L` -/

section Coef

/-- `κ = 1/16`. -/
def glw257_κ : ℝ := 1 / 16

/-- `A(a) = a² E(a)/|a|²`. -/
def glw257_A (a : ℂ) : ℂ := a ^ 2 * (em257_g (X ^ 2) (‖a‖ ^ 2) : ℂ)

/-- `L(a) = A(a) F(E(a))`. -/
def glw257_L (a : ℂ) : ℂ := glw257_A a * (glw257_F (em257_E a) : ℂ)

lemma glw257_contDiff_A : ContDiff ℝ ∞ glw257_A :=
  (contDiff_id.pow 2).mul (Complex.ofRealCLM.contDiff.comp
    ((em257_contDiff_g _).comp (contDiff_norm_sq ℝ)))

lemma glw257_contDiff_L : ContDiff ℝ ∞ glw257_L :=
  glw257_contDiff_A.mul (Complex.ofRealCLM.contDiff.comp
    (glw257_contDiff_F.comp em257_contDiff_E))

lemma glw257_E_zero : em257_E 0 = 0 := by simp [em257_E, expNegInvGlue.zero]

lemma glw257_L_zero : glw257_L 0 = 0 := by simp [glw257_L, glw257_A]

lemma glw257_g2 (a : ℂ) : em257_g (X ^ 2) (‖a‖ ^ 2) = (‖a‖⁻¹) ^ 2 * em257_E a := by
  simp [em257_g, Real.sqrt_sq (norm_nonneg a), em257_E]

/-- `E(a)/|a|² · F(E(a)) = e^{-4πR(a)}/|a|²`. -/
lemma glw257_gF {a : ℂ} (ha : a ≠ 0) :
    (‖a‖⁻¹) ^ 2 * em257_E a * glw257_F (em257_E a) =
      (‖a‖⁻¹) ^ 2 * Real.exp (-(4 * Real.pi) * glLength a) := by
  have hE := em257_E_pos ha
  have hinv : (em257_E a)⁻¹ = Real.exp ‖a‖⁻¹ := by rw [em257_E_of_ne ha, Real.exp_neg, inv_inv]
  have h1 : em257_E a * (em257_E a)⁻¹ = 1 := mul_inv_cancel₀ hE.ne'
  rw [glw257_F_of_pos hE, div_eq_mul_inv]
  calc ‖a‖⁻¹ ^ 2 * em257_E a * (Real.exp (4 * Real.pi * Real.exp 1) * (em257_E a)⁻¹ *
        Real.exp (-(4 * Real.pi * (em257_E a)⁻¹)))
      = ‖a‖⁻¹ ^ 2 * (em257_E a * (em257_E a)⁻¹) * (Real.exp (4 * Real.pi * Real.exp 1) *
          Real.exp (-(4 * Real.pi * (em257_E a)⁻¹))) := by ring
    _ = _ := by
        rw [h1, hinv, mul_one, ← Real.exp_add, glLength, expProfile]
        congr 1
        rw [Real.exp_eq_exp]
        ring

/-- **`L(a) = (a/|a|)² e^{-4πR(a)}`** for `a ≠ 0`. -/
lemma glw257_L_eq {a : ℂ} (ha : a ≠ 0) :
    glw257_L a = pull257_u a ^ 2 * (Real.exp (-(4 * Real.pi) * glLength a) : ℂ) := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (glw257_gF ha)
  rw [glw257_L, glw257_A, glw257_g2, pull257_u]
  push_cast at h ⊢
  linear_combination a ^ 2 * h

lemma glw257_norm_L_le (a : ℂ) : ‖glw257_L a‖ ≤ Real.exp (-(4 * Real.pi) * glLength a) := by
  by_cases ha : a = 0
  · rw [ha, glw257_L_zero, norm_zero]; exact (Real.exp_pos _).le
  · rw [glw257_L_eq ha, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (pow_le_one₀ (norm_nonneg _) (pull257_norm_u_le a))

end Coef

/-! ## 2. The maps `φ^±` -/

section Maps

lemma glw257_e_int (z : ℂ) (k : ℤ) : glw257_e (z + k * Complex.I) = glw257_e z := by
  have e : -(4 * Real.pi : ℂ) * (z + k * Complex.I) =
      -(4 * Real.pi) * z + ((-(2 * k) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [glw257_e, glw257_e, e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma glw257_e_per (z : ℂ) : glw257_e (z + Complex.I) = glw257_e z := by
  simpa using glw257_e_int z 1

lemma glw257_hasDerivAt_e (z : ℂ) :
    HasDerivAt glw257_e (glw257_e z * (-(4 * Real.pi))) z := by
  have h := ((hasDerivAt_id z).const_mul (-(4 * Real.pi : ℂ))).cexp
  simp only [id, mul_one] at h
  exact h

lemma glw257_differentiable_e : Differentiable ℂ glw257_e :=
  fun z => (glw257_hasDerivAt_e z).differentiableAt

/-- `e^{-4πz}` is `4π e^{-4πμ}`-Lipschitz on `Re z ≥ μ`. -/
lemma glw257_lip_e {μ : ℝ} {z w : ℂ} (hz : μ ≤ z.re) (hw : μ ≤ w.re) :
    ‖glw257_e z - glw257_e w‖ ≤ 4 * Real.pi * Real.exp (-(4 * Real.pi) * μ) * ‖z - w‖ := by
  have hc : Convex ℝ {y : ℂ | μ ≤ y.re} := (convex_Ici μ).linear_preimage Complex.reLm
  refine hc.norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (glw257_hasDerivAt_e y).differentiableAt) (fun y hy => ?_) hw hz
  rw [(glw257_hasDerivAt_e y).deriv, norm_mul, glw257_norm_e, glw257_norm_4pi, mul_comm]
  have : Real.exp (-(4 * Real.pi) * y.re) ≤ Real.exp (-(4 * Real.pi) * μ) :=
    Real.exp_le_exp.2 (by have := Real.pi_pos; change μ ≤ y.re at hy; nlinarith)
  exact mul_le_mul_of_nonneg_left this (by positivity)

lemma glw257_pi4 : 4 * Real.pi * glw257_κ < 1 := by
  have := Real.pi_lt_d2
  rw [glw257_κ]; linarith

/-- `φ⁺(z) = z + c(a) + κ e^{-4πz}`. -/
def glw257_Fp (p : ℂ × ℝ) (z : ℂ) : ℂ :=
  z + (em257_c 1 p.1 : ℂ) + (glw257_κ : ℂ) * glw257_e z

/-- `φ⁻(z') = z' - c(a) + κ L(a) e^{-4πz'}`. -/
def glw257_Fm (p : ℂ × ℝ) (z : ℂ) : ℂ :=
  z - (em257_c 1 p.1 : ℂ) + (glw257_κ : ℂ) * glw257_L p.1 * glw257_e z

lemma glw257_pertP {z : ℂ} (hz : 0 ≤ z.re) : ‖(glw257_κ : ℂ) * glw257_e z‖ ≤ glw257_κ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num [glw257_κ]), glw257_norm_e]
  refine mul_le_of_le_one_right (by norm_num [glw257_κ]) (Real.exp_le_one_iff.2 ?_)
  have := Real.pi_pos
  nlinarith

lemma glw257_pertM (a : ℂ) {z : ℂ} (hz : a = 0 ∨ -glLength a ≤ z.re) :
    ‖(glw257_κ : ℂ) * glw257_L a * glw257_e z‖ ≤ glw257_κ := by
  have hκ : (0 : ℝ) ≤ glw257_κ := by norm_num [glw257_κ]
  rcases hz with ha | hz
  · rw [ha, glw257_L_zero, mul_zero, zero_mul, norm_zero]; exact hκ
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ, glw257_norm_e, mul_assoc]
  refine mul_le_of_le_one_right hκ ?_
  calc ‖glw257_L a‖ * Real.exp (-(4 * Real.pi) * z.re)
      ≤ Real.exp (-(4 * Real.pi) * glLength a) * Real.exp (-(4 * Real.pi) * z.re) :=
        mul_le_mul_of_nonneg_right (glw257_norm_L_le a) (Real.exp_pos _).le
    _ ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]
        have := Real.pi_pos
        nlinarith

lemma glw257_κ_le : glw257_κ ≤ 1 / 8 := by norm_num [glw257_κ]

lemma glw257_Fp_re (p : ℂ × ℝ) (z : ℂ) :
    (glw257_Fp p z).re = z.re + em257_c 1 p.1 + ((glw257_κ : ℂ) * glw257_e z).re := by
  rw [glw257_Fp, Complex.add_re, Complex.add_re, Complex.ofReal_re]

lemma glw257_Fm_re (p : ℂ × ℝ) (z : ℂ) :
    (glw257_Fm p z).re =
      z.re - em257_c 1 p.1 + ((glw257_κ : ℂ) * glw257_L p.1 * glw257_e z).re := by
  rw [glw257_Fm, Complex.add_re, Complex.sub_re, Complex.ofReal_re]

lemma glw257_contDiff_Fp : ContDiff ℝ ∞ (fun q : (ℂ × ℝ) × ℂ => glw257_Fp q.1 q.2) :=
  (contDiff_snd.add (Complex.ofRealCLM.contDiff.comp
    (em257_contDiff_c.comp (contDiff_fst.comp contDiff_fst)))).add
    (contDiff_const.mul (glw257_contDiff_e.comp contDiff_snd))

lemma glw257_contDiff_Fm : ContDiff ℝ ∞ (fun q : (ℂ × ℝ) × ℂ => glw257_Fm q.1 q.2) :=
  (contDiff_snd.sub (Complex.ofRealCLM.contDiff.comp
    (em257_contDiff_c.comp (contDiff_fst.comp contDiff_fst)))).add
    ((contDiff_const.mul (glw257_contDiff_L.comp (contDiff_fst.comp contDiff_fst))).mul
      (glw257_contDiff_e.comp contDiff_snd))

lemma glw257_Fp_holo (p : ℂ × ℝ) : Differentiable ℂ (glw257_Fp p) :=
  (differentiable_id.add_const _).add ((differentiable_const _).mul glw257_differentiable_e)

lemma glw257_Fm_holo (p : ℂ × ℝ) : Differentiable ℂ (glw257_Fm p) :=
  (differentiable_id.sub_const _).add ((differentiable_const _).mul glw257_differentiable_e)

lemma glw257_Fp_per (p : ℂ × ℝ) (z : ℂ) :
    glw257_Fp p (z + Complex.I) = glw257_Fp p z + Complex.I := by
  simp only [glw257_Fp, glw257_e_per]; ring

lemma glw257_Fm_per (p : ℂ × ℝ) (z : ℂ) :
    glw257_Fm p (z + Complex.I) = glw257_Fm p z + Complex.I := by
  simp only [glw257_Fm, glw257_e_per]; ring

lemma glw257_Fp_inj (p : ℂ × ℝ) {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re)
    (h : ∃ k : ℤ, glw257_Fp p z = glw257_Fp p w + k * Complex.I) :
    ∃ k : ℤ, z = w + k * Complex.I := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  set w' := w + k * Complex.I with hw'def
  have hw' : w'.re = w.re := by simp [w']
  have h1 : glw257_Fp p w' = glw257_Fp p w + k * Complex.I := by
    simp only [glw257_Fp, w', glw257_e_int]; ring
  have h2 := hk.trans h1.symm
  simp only [glw257_Fp] at h2
  have h3 : z - w' = (glw257_κ : ℂ) * (glw257_e w' - glw257_e z) := by
    linear_combination h2
  have h4 : ‖z - w'‖ ≤ (4 * Real.pi * glw257_κ) * ‖z - w'‖ := by
    have hl := glw257_lip_e (μ := 0) (z := w') (w := z) (by rw [hw']; exact hw.le) hz.le
    rw [mul_zero, Real.exp_zero, mul_one, norm_sub_rev w' z] at hl
    calc ‖z - w'‖ = glw257_κ * ‖glw257_e w' - glw257_e z‖ := by
          rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num [glw257_κ])]
      _ ≤ glw257_κ * (4 * Real.pi * ‖z - w'‖) :=
          mul_le_mul_of_nonneg_left hl (by norm_num [glw257_κ])
      _ = _ := by ring
  exact sub_eq_zero.1 (pull257_eq_of_le glw257_pi4 h4)

lemma glw257_Fm_inj (p : ℂ × ℝ) {z w : ℂ} (hz : z ∈ tr257_stripM p.1)
    (hw : w ∈ tr257_stripM p.1)
    (h : ∃ k : ℤ, glw257_Fm p z = glw257_Fm p w + k * Complex.I) :
    ∃ k : ℤ, z = w + k * Complex.I := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  set w' := w + k * Complex.I with hw'def
  have hw' : w'.re = w.re := by simp [w']
  have h1 : glw257_Fm p w' = glw257_Fm p w + k * Complex.I := by
    simp only [glw257_Fm, w', glw257_e_int]; ring
  have h2 := hk.trans h1.symm
  simp only [glw257_Fm] at h2
  have h3 : z - w' = (glw257_κ : ℂ) * glw257_L p.1 * (glw257_e w' - glw257_e z) := by
    linear_combination h2
  by_cases ha : p.1 = 0
  · rw [ha, glw257_L_zero, mul_zero, zero_mul] at h3
    exact sub_eq_zero.1 h3
  have hz' : -glLength p.1 ≤ z.re := (hz.2.resolve_left ha).le
  have hw'' : -glLength p.1 ≤ w'.re := by rw [hw']; exact (hw.2.resolve_left ha).le
  have h4 : ‖z - w'‖ ≤ (4 * Real.pi * glw257_κ) * ‖z - w'‖ := by
    have hl' := glw257_lip_e (z := w') (w := z) hw'' hz'
    rw [norm_sub_rev w' z] at hl'
    have he : Real.exp (-(4 * Real.pi) * glLength p.1) *
        Real.exp (-(4 * Real.pi) * -glLength p.1) = 1 := by
      rw [← Real.exp_add]; simp
    calc ‖z - w'‖ = glw257_κ * ‖glw257_L p.1‖ * ‖glw257_e w' - glw257_e z‖ := by
          rw [h3, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by norm_num [glw257_κ])]
      _ ≤ glw257_κ * Real.exp (-(4 * Real.pi) * glLength p.1) *
            (4 * Real.pi * Real.exp (-(4 * Real.pi) * -glLength p.1) * ‖z - w'‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (glw257_norm_L_le _) (by norm_num [glw257_κ]))
            hl' (norm_nonneg _) (mul_nonneg (by norm_num [glw257_κ]) (Real.exp_pos _).le)
      _ = (4 * Real.pi * glw257_κ) * ‖z - w'‖ := by
          linear_combination (glw257_κ * (4 * Real.pi * ‖z - w'‖)) * he
  exact sub_eq_zero.1 (pull257_eq_of_le glw257_pi4 h4)

lemma glw257_Fp_maps (p : ℂ × ℝ) {z : ℂ} (hz : z ∈ tr257_stripP p.1) :
    glw257_Fp p z ∈ tr257_stripP (em257_b 1 p.1) := by
  have hc := pull257_one_le_c p.1
  have hr := abs_le.1 (pull257_re_le _ ((glw257_pertP hz.1.le).trans glw257_κ_le))
  refine ⟨by rw [glw257_Fp_re]; linarith [hz.1], ?_⟩
  by_cases ha : p.1 = 0
  · left; rw [ha, em257_b_zero]
  · right
    have h := hz.2.resolve_left ha
    rw [em257_len one_pos.le ha, glw257_Fp_re]
    linarith

lemma glw257_Fm_maps (p : ℂ × ℝ) {z : ℂ} (hz : z ∈ tr257_stripM p.1) :
    glw257_Fm p z ∈ tr257_stripM (em257_b 1 p.1) := by
  have hc := pull257_one_le_c p.1
  have hr := abs_le.1 (pull257_re_le _ ((glw257_pertM p.1 (hz.2.imp id le_of_lt)).trans
    glw257_κ_le))
  refine ⟨by rw [glw257_Fm_re]; linarith [hz.1], ?_⟩
  by_cases ha : p.1 = 0
  · left; rw [ha, em257_b_zero]
  · right
    have h := hz.2.resolve_left ha
    rw [em257_len one_pos.le ha, glw257_Fm_re]
    linarith

lemma glw257_compat (p : ℂ × ℝ) (ha : p.1 ≠ 0) (z : ℂ) :
    glw257_Fm p (z - (glLength p.1 + glTwist p.1 * Complex.I)) =
      glw257_Fp p z - (glLength (em257_b 1 p.1) + glTwist (em257_b 1 p.1) * Complex.I) +
        ((0 : ℤ) : ℂ) * Complex.I := by
  rw [em257_len one_pos.le ha, em257_twist_b one_pos.le]
  set w := Complex.exp (2 * Real.pi * Complex.I * (glTwist p.1 : ℂ)) with hw
  have hexp : glw257_e (z - (glLength p.1 + glTwist p.1 * Complex.I)) =
      glw257_e z * (Real.exp (4 * Real.pi * glLength p.1) : ℂ) * w ^ 2 := by
    rw [glw257_e, glw257_e, Complex.ofReal_exp, hw, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h1 : (Real.exp (-(4 * Real.pi) * glLength p.1) : ℂ) *
      (Real.exp (4 * Real.pi * glLength p.1) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  have h2 : pull257_u p.1 * w = 1 := pull257_u_twist ha
  simp only [glw257_Fm, glw257_Fp, glw257_L_eq ha, hexp]
  push_cast at h1 ⊢
  linear_combination ((glw257_κ : ℂ) * glw257_e z) *
    ((pull257_u p.1 * w) ^ 2 * h1 + (pull257_u p.1 * w + 1) * h2)

lemma glw257_covP (p : ℂ × ℝ) (w : ℂ) (hw1 : Real.exp 2 + 1 ≤ w.re)
    (hw2 : p.1 = 0 ∨ w.re ≤ glLength (em257_b 1 p.1) - (Real.exp 2 + 1)) :
    ∃ z ∈ tr257_stripP p.1, ∃ k : ℤ, glw257_Fp p z = w + k * Complex.I := by
  have hc1 := pull257_one_le_c p.1
  have hc2 := pull257_c_le p.1
  have hκ0 : (0 : ℝ) ≤ glw257_κ := by norm_num [glw257_κ]
  set T : ℂ → ℂ := fun z => w - (em257_c 1 p.1 : ℂ) - (glw257_κ : ℂ) * glw257_e z with hT
  set S : Set ℂ := {z | 0 ≤ z.re} with hS
  have hTre : ∀ z ∈ S, |(T z).re - (w.re - em257_c 1 p.1)| ≤ 1 / 8 := by
    intro z hz
    have e : (T z).re - (w.re - em257_c 1 p.1) = -((glw257_κ : ℂ) * glw257_e z).re := by
      simp only [T, Complex.sub_re, Complex.ofReal_re]; ring
    rw [e, abs_neg]
    exact pull257_re_le _ ((glw257_pertP hz).trans glw257_κ_le)
  have hmaps : MapsTo T S S := fun z hz => by
    have := abs_le.1 (hTre z hz)
    change 0 ≤ (T z).re
    linarith
  have hπ : (0 : ℝ) ≤ 4 * Real.pi * glw257_κ := mul_nonneg (by positivity) hκ0
  have hK : (4 * Real.pi * glw257_κ).toNNReal < 1 := by
    rw [Real.toNNReal_lt_one]; exact glw257_pi4
  have hlip : LipschitzWith (4 * Real.pi * glw257_κ).toNNReal (hmaps.restrict T S S) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply,
      dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hπ]
    have e : T x - T y = (glw257_κ : ℂ) * (glw257_e y - glw257_e x) := by
      simp only [T]; ring
    have hl := glw257_lip_e (μ := 0) (z := (y : ℂ)) (w := (x : ℂ)) y.2 x.2
    rw [mul_zero, Real.exp_zero, mul_one, norm_sub_rev (y : ℂ) x] at hl
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ0]
    calc glw257_κ * ‖glw257_e y - glw257_e x‖
        ≤ glw257_κ * (4 * Real.pi * ‖(x : ℂ) - y‖) := mul_le_mul_of_nonneg_left hl hκ0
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
  · have : glw257_Fp p y = T y + (em257_c 1 p.1 : ℂ) + (glw257_κ : ℂ) * glw257_e y := by
      rw [hy]; rfl
    rw [this]
    simp only [T]
    push_cast
    ring

lemma glw257_covM (p : ℂ × ℝ) (ha : p.1 = 0) (w : ℂ) (hw : w.re ≤ -(Real.exp 2 + 1)) :
    ∃ z ∈ tr257_stripM p.1, ∃ k : ℤ, glw257_Fm p z = w + k * Complex.I := by
  have hc2 := pull257_c_le p.1
  refine ⟨w + (em257_c 1 p.1 : ℂ), ⟨?_, Or.inl ha⟩, 0, ?_⟩
  · simp only [Complex.add_re, Complex.ofReal_re]; linarith
  · simp only [glw257_Fm, ha, glw257_L_zero]; push_cast; ring

end Maps

/-! ## 3. The data -/

/-- **The family** (see the module docstring). -/
def glw257_data : tr257_Data ℝ where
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
  Fp := glw257_Fp
  Fm := glw257_Fm
  Fp_smooth := glw257_contDiff_Fp.contDiffOn
  Fm_smooth := glw257_contDiff_Fm.contDiffOn
  Fp_holo p _ := (glw257_Fp_holo p).differentiableOn
  Fm_holo p _ := (glw257_Fm_holo p).differentiableOn
  Fp_per := glw257_Fp_per
  Fm_per := glw257_Fm_per
  Fp_inj p _ _ hz _ hw h := glw257_Fp_inj p hz.1 hw.1 h
  Fm_inj p _ _ hz _ hw h := glw257_Fm_inj p hz hw h
  Fp_maps p _ _ hz := glw257_Fp_maps p hz
  Fm_maps p _ _ hz := glw257_Fm_maps p hz
  compat p _ ha z _ := ⟨0, glw257_compat p ha z⟩
  H := Real.exp 2 + 1
  H_pos := by positivity
  covP p _ w hw1 hw2 := glw257_covP p w hw1 hw2
  covM p _ ha w hw := glw257_covM p ha w hw

end GWMemoir.Neck.Trans257
