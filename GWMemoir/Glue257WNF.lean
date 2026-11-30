import GWMemoir.Glue257WData
import GWMemoir.Glue257Germ

/-!
# A family with `glue257_DetGerm` and without `germ257_NFGerm`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57
(p. 58), and Appendix 5.1, (5.4)–(5.5) and p. 135.

`GWMemoir.Neck.Trans257.memoir_theorem_2_57_germ_det` proves Theorem 2.57 (`h = 0`) near
`{0} × V` under `glue257_DetGerm`: a normal form (5.4)–(5.5) on small windows, with `Dφ̃^±`
invertible on the closed half-planes at `a = 0`.  The hypothesis `germ257_NFGerm` of
`memoir_theorem_2_57_germ` gives it (`glue257_detGerm_of_nfGerm`).  This file shows that the
first hypothesis is weaker: the family `glw257_data` of `GWMemoir.Neck.Trans257.Glue257WData`
satisfies `glue257_DetGerm` and not `germ257_NFGerm`.

## The normal form

For a window `Δ > 1` we take the window `|a| < min(1/2, x₀(Δ))` of `a`, with `E(a) ≤ x₀(Δ)` on
it, and

* `d⁺ = c(a)`, `r⁺(a)(z) = κ e^{-4πz}`;
* `d⁻ = -c(a)`, `r⁻(a)(z') = κ L(a) ψ(E(a) Re z') e^{-4πz'}`,

with the cut-off `ψ` of `glw257_ψ` (`1` on `σ ≥ -11/20`, `0` on `σ ≤ -3/5`).  On the window
`-(R(a)/2 + Δ) ≤ s' < 0` of (5.4), `E(a) s' ≥ -1/2 - E(a)Δ ≥ -11/20`, so `r⁻ = φ⁻ - id - d⁻`
there.  The cut-off keeps `r⁻` decaying as `s' → -∞` (`glw257_decay`), and for `x₀(Δ)` small
it makes `id + d⁻ + r⁻` injective on `s' ≤ 0`.

## Main results

* `glw257_nf`: the normal form on the windows.
* **`glw257_detGerm`**: `glue257_DetGerm glw257_data`; at `a = 0` the derivative of
  `z ↦ z + c + κ e^{-4πz}` is `1 - 4πκ e^{-4πz} ≠ 0`.
* **`glw257_not_nfGerm`**: `¬ germ257_NFGerm glw257_data`.  At `a = 0`, (5.4) holds on the whole
  half-cylinder, so every normal form has `r⁺(0)(z) = κ e^{-4πz} + const` for `s > 0`, whose
  Lipschitz constant is more than `1/8 ≥ q₀` (compare the points `s = 1/100`, `t = 0, 1/4`).
* **`glw257_theorem`**: Theorem 2.57 (`h = 0`) for the family near `{0} × ℝ`, through
  `memoir_theorem_2_57_germ_det`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. The remainders -/

section Rem

/-- `d⁺(a) = c(a)`. -/
def glw257_dp (p : ℂ × ℝ) : ℂ := (em257_c 1 p.1 : ℂ)

/-- `d⁻(a) = -c(a)`. -/
def glw257_dm (p : ℂ × ℝ) : ℂ := -(em257_c 1 p.1 : ℂ)

/-- `r⁺(a)(z) = κ e^{-4πz}`. -/
def glw257_rp (_ : ℂ × ℝ) (z : ℂ) : ℂ := (glw257_κ : ℂ) * glw257_e z

/-- `α(p) = κ A(a)`. -/
def glw257_α (p : ℂ × ℝ) : ℂ := (glw257_κ : ℂ) * glw257_A p.1

/-- `h(p) = E(a)`. -/
def glw257_h (p : ℂ × ℝ) : ℝ := em257_E p.1

/-- `r⁻(a)(z') = κ L(a) ψ(E(a) Re z') e^{-4πz'}`. -/
def glw257_rm (p : ℂ × ℝ) (z : ℂ) : ℂ := glw257_R glw257_α glw257_h (p, z)

/-- `g_{K,E}(z) = K ψ(E Re z) e^{-4πz}`. -/
def glw257_g (K : ℂ) (E : ℝ) (z : ℂ) : ℂ := K * ((glw257_ψ (E * z.re) : ℂ) * glw257_e z)

lemma glw257_rm_eq (p : ℂ × ℝ) (z : ℂ) :
    glw257_rm p z = (glw257_κ : ℂ) * glw257_L p.1 * (glw257_ψ (em257_E p.1 * z.re) : ℂ) *
      glw257_e z := by
  simp only [glw257_rm, glw257_R, glw257_α, glw257_h, glw257_L]
  push_cast
  ring

lemma glw257_rm_g (p : ℂ × ℝ) :
    glw257_rm p = glw257_g ((glw257_κ : ℂ) * glw257_L p.1) (em257_E p.1) :=
  funext fun z => by rw [glw257_rm_eq, glw257_g]; ring

lemma glw257_contDiff_α : ContDiff ℝ ∞ glw257_α :=
  contDiff_const.mul (glw257_contDiff_A.comp contDiff_fst)

lemma glw257_contDiff_h : ContDiff ℝ ∞ glw257_h := em257_contDiff_E.comp contDiff_fst

lemma glw257_contDiff_rm : ContDiff ℝ ∞ (fun q : (ℂ × ℝ) × ℂ => glw257_rm q.1 q.2) :=
  glw257_contDiff_R glw257_contDiff_α glw257_contDiff_h

lemma glw257_contDiff_rp : ContDiff ℝ ∞ (fun q : (ℂ × ℝ) × ℂ => glw257_rp q.1 q.2) :=
  contDiff_const.mul (glw257_contDiff_e.comp contDiff_snd)

lemma glw257_rm_int (p : ℂ × ℝ) (z : ℂ) (k : ℤ) :
    glw257_rm p (z + k * Complex.I) = glw257_rm p z := by
  have h : (z + k * Complex.I).re = z.re := by simp
  rw [glw257_rm_eq, glw257_rm_eq, glw257_e_int, h]

lemma glw257_rm_per (p : ℂ × ℝ) (z : ℂ) : glw257_rm p (z + Complex.I) = glw257_rm p z := by
  simpa using glw257_rm_int p z 1

lemma glw257_rp_per (p : ℂ × ℝ) (z : ℂ) : glw257_rp p (z + Complex.I) = glw257_rp p z := by
  simp only [glw257_rp, glw257_e_per]

/-- **Decay of `r⁺`.** -/
lemma glw257_rp_decay (B : Set (ℂ × ℝ)) : em257_Decay B em257_halfP 1 glw257_rp := by
  intro ε hε k p₀ _
  refine ⟨univ, univ_mem, 2 ^ k * glw257_κ * (4 * Real.pi) ^ k, fun p _ z hz => ?_⟩
  have hz' : 0 ≤ z.re := hz
  set snd' := ContinuousLinearMap.snd ℝ (ℂ × ℝ) ℂ
  have h := glw257_mul_le (f := fun _ : (ℂ × ℝ) × ℂ => (glw257_κ : ℂ))
    (g := glw257_e ∘ snd') contDiff_const (glw257_contDiff_e.comp snd'.contDiff) (p, z) k
    (a := glw257_κ) (b := (4 * Real.pi) ^ k * Real.exp (-(4 * Real.pi) * z.re))
    (fun i _ => (glw257_iter_const_le _ _ i).trans
      (by rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num [glw257_κ])]))
    (fun i hi => (glw257_comp_clm_le glw257_contDiff_e snd'
      (ContinuousLinearMap.norm_snd_le ℝ (ℂ × ℝ) ℂ) _ i).trans (by
        rw [glw257_iter_e]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ glw257_one_le_4pi hi)
          (Real.exp_pos _).le)) k le_rfl
  change ‖iteratedFDeriv ℝ k (fun y : (ℂ × ℝ) × ℂ => (glw257_κ : ℂ) * (glw257_e ∘ snd') y)
    (p, z)‖ ≤ _
  refine h.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num [glw257_κ]; positivity)
  have := Real.pi_gt_three
  nlinarith

/-- **Decay of `r⁻`.** -/
lemma glw257_rm_decay (B : Set (ℂ × ℝ)) : em257_Decay B em257_halfM (-1) glw257_rm := by
  intro ε hε k p₀ _
  obtain ⟨U, hU, C, hC0, hC⟩ := glw257_decay glw257_contDiff_α glw257_contDiff_h
    (fun p => em257_E_nonneg _) (fun p => em257_E_le_one _) k p₀
  refine ⟨U, hU, C, fun p hp z hz => ?_⟩
  have hz' : z.re ≤ 0 := hz
  change ‖iteratedFDeriv ℝ k (glw257_R glw257_α glw257_h) (p, z)‖ ≤ _
  refine (hC p hp.1 z hz').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0)
  nlinarith

end Rem

/-! ## 2. Bounds for `r⁻` on the windows -/

section Small

/-- `ψ'` is bounded. -/
lemma glw257_ψ_deriv_bound : ∃ M, 1 ≤ M ∧ ∀ σ, |deriv glw257_ψ σ| ≤ M := by
  obtain ⟨M, hM1, hM⟩ := glw257_ψ_bound 1
  refine ⟨M, hM1, fun σ => ?_⟩
  have := hM 1 le_rfl σ
  rwa [norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs] at this

/-- The bound `M₁` for `|ψ'|`. -/
def glw257_M1 : ℝ := Classical.choose glw257_ψ_deriv_bound

lemma glw257_one_le_M1 : 1 ≤ glw257_M1 := (Classical.choose_spec glw257_ψ_deriv_bound).1

lemma glw257_deriv_ψ_le (σ : ℝ) : |deriv glw257_ψ σ| ≤ glw257_M1 :=
  (Classical.choose_spec glw257_ψ_deriv_bound).2 σ

/-- `K_d = κ e^{4πe} (4π + M₁)`. -/
def glw257_Kd : ℝ := glw257_κ * Real.exp (4 * Real.pi * Real.exp 1) * (4 * Real.pi + glw257_M1)

lemma glw257_Kd_pos : 0 < glw257_Kd := by
  have := glw257_one_le_M1
  unfold glw257_Kd glw257_κ
  positivity

lemma glw257_E_le_norm (a : ℂ) : em257_E a ≤ ‖a‖ := by
  by_cases ha : a = 0
  · rw [ha, glw257_E_zero, norm_zero]
  · have hn := norm_pos_iff.2 ha
    rw [em257_E_of_ne ha, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hn]
    linarith [Real.add_one_le_exp ‖a‖⁻¹]

lemma glw257_len_E {a : ℂ} (ha : a ≠ 0) : glLength a = (em257_E a)⁻¹ - Real.exp 1 := by
  rw [em257_E_of_ne ha, Real.exp_neg, inv_inv, glLength, expProfile]

/-- **The basic estimate** on the support of `ψ(E Re z)`. -/
lemma glw257_core {a : ℂ} (ha : a ≠ 0) (hE : em257_E a ≤ 1 / (2 * glw257_Kd)) {s : ℝ}
    (hsupp : -(3 / 5) ≤ em257_E a * s) :
    glw257_κ * ‖glw257_L a‖ * Real.exp (-(4 * Real.pi) * s) * (4 * Real.pi + glw257_M1) ≤
      1 / 2 := by
  have hπ := Real.pi_pos
  have hE0 := em257_E_pos ha
  set E := em257_E a with hEdef
  set t := E⁻¹ with ht
  have hEt : E * t = 1 := mul_inv_cancel₀ hE0.ne'
  have ht0 : 0 < t := inv_pos.2 hE0
  have hs : -s ≤ 3 / 5 * t := by nlinarith [mul_le_mul_of_nonneg_left hsupp ht0.le]
  set y := 8 * Real.pi / 5 * t with hy
  have hy0 : 0 < y := by positivity
  have h1 : -(4 * Real.pi) * glLength a + -(4 * Real.pi) * s ≤ 4 * Real.pi * Real.exp 1 - y := by
    rw [glw257_len_E ha, ← hEdef, ← ht, hy]; nlinarith
  have h2 : Real.exp (-y) ≤ E := by
    rw [Real.exp_neg]
    have hle : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    have hyE : t ≤ y := by rw [hy]; nlinarith [Real.pi_gt_three]
    calc (Real.exp y)⁻¹ ≤ t⁻¹ := inv_anti₀ ht0 (hyE.trans hle)
      _ = E := by rw [ht, inv_inv]
  have hM := glw257_one_le_M1
  have hκ : (0 : ℝ) < glw257_κ := by norm_num [glw257_κ]
  have h3 : ‖glw257_L a‖ * Real.exp (-(4 * Real.pi) * s) ≤
      Real.exp (4 * Real.pi * Real.exp 1) * E := by
    calc ‖glw257_L a‖ * Real.exp (-(4 * Real.pi) * s)
        ≤ Real.exp (-(4 * Real.pi) * glLength a) * Real.exp (-(4 * Real.pi) * s) :=
          mul_le_mul_of_nonneg_right (glw257_norm_L_le a) (Real.exp_pos _).le
      _ ≤ Real.exp (4 * Real.pi * Real.exp 1 - y) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 h1
      _ = Real.exp (4 * Real.pi * Real.exp 1) * Real.exp (-y) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hKd := glw257_Kd_pos
  calc glw257_κ * ‖glw257_L a‖ * Real.exp (-(4 * Real.pi) * s) * (4 * Real.pi + glw257_M1)
      = glw257_κ * (‖glw257_L a‖ * Real.exp (-(4 * Real.pi) * s)) *
          (4 * Real.pi + glw257_M1) := by ring
    _ ≤ glw257_κ * (Real.exp (4 * Real.pi * Real.exp 1) * E) * (4 * Real.pi + glw257_M1) := by
        gcongr
    _ = glw257_Kd * E := by rw [glw257_Kd]; ring
    _ ≤ glw257_Kd * (1 / (2 * glw257_Kd)) := mul_le_mul_of_nonneg_left hE hKd.le
    _ = 1 / 2 := by field_simp

lemma glw257_ψ_ev_zero {σ : ℝ} (h : σ < -(3 / 5)) : glw257_ψ =ᶠ[𝓝 σ] fun _ => 0 := by
  filter_upwards [gt_mem_nhds h] with y hy
  exact glw257_ψ_zero hy.le

/-- The derivative of `g_{K,E}`. -/
lemma glw257_hasFDerivAt_g (K : ℂ) {E : ℝ} (hE : 0 ≤ E) (z : ℂ) :
    ∃ G : ℂ →L[ℝ] ℂ, HasFDerivAt (glw257_g K E) G z ∧
      ‖G‖ ≤ ‖K‖ * ((4 * Real.pi * glw257_ψ (E * z.re) + |deriv glw257_ψ (E * z.re)| * E) *
        ‖glw257_e z‖) := by
  have hre : HasFDerivAt (fun z : ℂ => E * Complex.reCLM z) (E • Complex.reCLM) z :=
    Complex.reCLM.hasFDerivAt.const_mul E
  have hψd : HasDerivAt glw257_ψ (deriv glw257_ψ (E * z.re)) (E * z.re) :=
    ((glw257_contDiff_ψ.differentiable (by simp)) _).hasDerivAt
  have h1 := hψd.comp_hasFDerivAt z hre
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp z h1
  have h3 := ((glw257_hasDerivAt_e z).hasFDerivAt).restrictScalars ℝ
  have h4 := h2.fun_mul h3
  have h5 := h4.const_mul K
  refine ⟨_, h5, ?_⟩
  rw [norm_smul]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.ofRealCLM_apply,
    Complex.norm_real, Real.norm_of_nonneg (glw257_ψ_nonneg _)]
  have hd1 : ‖(((1 : ℂ →L[ℂ] ℂ).smulRight (glw257_e z * -(4 * Real.pi : ℂ))).restrictScalars
      ℝ : ℂ →L[ℝ] ℂ)‖ ≤ ‖glw257_e z‖ * (4 * Real.pi) := by
    rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_smulRight_apply,
      norm_mul, glw257_norm_4pi]
    exact mul_le_of_le_one_left (by positivity) ContinuousLinearMap.norm_id_le
  have hd2 : ‖Complex.ofRealCLM.comp (deriv glw257_ψ (E * z.re) • E • Complex.reCLM)‖ ≤
      |deriv glw257_ψ (E * z.re)| * E := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.ofRealCLM_norm, one_mul, norm_smul, norm_smul, Complex.reCLM_norm, mul_one,
      Real.norm_eq_abs, Real.norm_of_nonneg hE]
  calc glw257_ψ (E * z.re) * ‖(((1 : ℂ →L[ℂ] ℂ).smulRight
      (glw257_e z * -(4 * Real.pi : ℂ))).restrictScalars ℝ : ℂ →L[ℝ] ℂ)‖ + ‖glw257_e z‖ *
        ‖Complex.ofRealCLM.comp (deriv glw257_ψ (E * z.re) • E • Complex.reCLM)‖
      ≤ glw257_ψ (E * z.re) * (‖glw257_e z‖ * (4 * Real.pi)) +
          ‖glw257_e z‖ * (|deriv glw257_ψ (E * z.re)| * E) := by
        gcongr
        exact glw257_ψ_nonneg _
    _ = _ := by ring

/-- **`r⁻` is small, with derivative of norm at most `1/2`**, when `E(a) ≤ 1/(2K_d)`. -/
lemma glw257_rm_deriv {p : ℂ × ℝ} (hp : em257_E p.1 ≤ 1 / (2 * glw257_Kd)) (z : ℂ) :
    ‖glw257_rm p z‖ ≤ 1 / 2 ∧ ∃ G : ℂ →L[ℝ] ℂ, HasFDerivAt (glw257_rm p) G z ∧ ‖G‖ ≤ 1 / 2 := by
  have hE0 := em257_E_nonneg p.1
  have hE1 := em257_E_le_one p.1
  have hκ : (0 : ℝ) ≤ glw257_κ := by norm_num [glw257_κ]
  obtain ⟨G, hG, hGb⟩ := glw257_hasFDerivAt_g ((glw257_κ : ℂ) * glw257_L p.1) hE0 z
  rw [← glw257_rm_g] at hG
  have hnK : ‖(glw257_κ : ℂ) * glw257_L p.1‖ = glw257_κ * ‖glw257_L p.1‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ]
  rw [hnK] at hGb
  have hval : ‖glw257_rm p z‖ = glw257_κ * ‖glw257_L p.1‖ * glw257_ψ (em257_E p.1 * z.re) *
      ‖glw257_e z‖ := by
    rw [glw257_rm_eq, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hκ, Real.norm_of_nonneg (glw257_ψ_nonneg _)]
  by_cases ha : p.1 = 0
  · have hL : glw257_L p.1 = 0 := by rw [ha, glw257_L_zero]
    rw [hL, norm_zero, mul_zero, zero_mul] at hGb
    rw [hval, hL, norm_zero, mul_zero, zero_mul, zero_mul]
    exact ⟨by norm_num, G, hG, hGb.trans (by norm_num)⟩
  by_cases hsupp : -(3 / 5) ≤ em257_E p.1 * z.re
  · have hc := glw257_core ha hp hsupp
    rw [← glw257_norm_e] at hc
    have hψ1 := glw257_ψ_le_one (em257_E p.1 * z.re)
    have hψ0 := glw257_ψ_nonneg (em257_E p.1 * z.re)
    have hd := glw257_deriv_ψ_le (em257_E p.1 * z.re)
    have hM := glw257_one_le_M1
    have hA : 0 ≤ glw257_κ * ‖glw257_L p.1‖ * ‖glw257_e z‖ := by positivity
    refine ⟨?_, G, hG, hGb.trans ?_⟩
    · rw [hval]
      calc glw257_κ * ‖glw257_L p.1‖ * glw257_ψ (em257_E p.1 * z.re) * ‖glw257_e z‖
          = (glw257_κ * ‖glw257_L p.1‖ * ‖glw257_e z‖) * glw257_ψ (em257_E p.1 * z.re) := by
            ring
        _ ≤ (glw257_κ * ‖glw257_L p.1‖ * ‖glw257_e z‖) * (4 * Real.pi + glw257_M1) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) hA
        _ ≤ 1 / 2 := hc
    · calc glw257_κ * ‖glw257_L p.1‖ * ((4 * Real.pi * glw257_ψ (em257_E p.1 * z.re) +
            |deriv glw257_ψ (em257_E p.1 * z.re)| * em257_E p.1) * ‖glw257_e z‖)
          = (glw257_κ * ‖glw257_L p.1‖ * ‖glw257_e z‖) * (4 * Real.pi *
              glw257_ψ (em257_E p.1 * z.re) + |deriv glw257_ψ (em257_E p.1 * z.re)| *
                em257_E p.1) := by ring
        _ ≤ (glw257_κ * ‖glw257_L p.1‖ * ‖glw257_e z‖) * (4 * Real.pi + glw257_M1) := by
            have h1 : 4 * Real.pi * glw257_ψ (em257_E p.1 * z.re) ≤ 4 * Real.pi :=
              mul_le_of_le_one_right (by positivity) hψ1
            have h2 : |deriv glw257_ψ (em257_E p.1 * z.re)| * em257_E p.1 ≤ glw257_M1 :=
              (mul_le_of_le_one_right (abs_nonneg _) hE1).trans hd
            exact mul_le_mul_of_nonneg_left (by linarith) hA
        _ ≤ 1 / 2 := hc
  · have hlt := not_le.1 hsupp
    have hψ : glw257_ψ (em257_E p.1 * z.re) = 0 := glw257_ψ_zero hlt.le
    have hd : deriv glw257_ψ (em257_E p.1 * z.re) = 0 := by
      rw [(glw257_ψ_ev_zero hlt).deriv_eq]; simp
    rw [hψ, hd, abs_zero, zero_mul, mul_zero, add_zero, zero_mul, mul_zero] at hGb
    rw [hval, hψ, mul_zero, zero_mul]
    exact ⟨by norm_num, G, hG, hGb.trans (by norm_num)⟩

/-- **`r⁻` is `1/2`-Lipschitz** when `E(a) ≤ 1/(2K_d)`. -/
lemma glw257_rm_lip {p : ℂ × ℝ} (hp : em257_E p.1 ≤ 1 / (2 * glw257_Kd)) (z w : ℂ) :
    ‖glw257_rm p z - glw257_rm p w‖ ≤ 1 / 2 * ‖z - w‖ := by
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun y _ => ?_)
    (fun y _ => ?_) (mem_univ w) (mem_univ z)
  · obtain ⟨G, hG, -⟩ := (glw257_rm_deriv hp y).2
    exact hG.differentiableAt
  · obtain ⟨G, hG, hGb⟩ := (glw257_rm_deriv hp y).2
    rw [hG.fderiv]; exact hGb

end Small

/-! ## 3. The normal form on the windows -/

section NF

/-- `x₀(Δ) = min(1/(2K_d), 1/(20Δ))`. -/
def glw257_x₀ (Δ : ℝ) : ℝ := min (1 / (2 * glw257_Kd)) (1 / (20 * Δ))

lemma glw257_x₀_pos {Δ : ℝ} (hΔ : 1 < Δ) : 0 < glw257_x₀ Δ := by
  have := glw257_Kd_pos
  unfold glw257_x₀
  have hΔ0 : 0 < Δ := by linarith
  exact lt_min (by positivity) (by positivity)

/-- **The window** `|a| < min(1/2, x₀(Δ))`, `v ∈ ℝ`. -/
def glw257_win {Δ : ℝ} (hΔ : 1 < Δ) : germ257_Win glw257_data.ε glw257_data.V where
  ε' := min (1 / 2) (glw257_x₀ Δ)
  V' := univ
  pos := lt_min (by norm_num) (glw257_x₀_pos hΔ)
  le := min_le_left _ _
  isOpen := isOpen_univ
  sub := subset_rfl

lemma glw257_win_E {Δ : ℝ} {hΔ : 1 < Δ} {p : ℂ × ℝ}
    (hp : p ∈ (germ257_restrict glw257_data (glw257_win hΔ)).dom) :
    em257_E p.1 ≤ glw257_x₀ Δ :=
  (glw257_E_le_norm _).trans (hp.1.le.trans (min_le_right _ _))

lemma glw257_extP_inj (d : ℂ) {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re)
    (h : ∃ k : ℤ, z + d + (glw257_κ : ℂ) * glw257_e z =
      w + d + (glw257_κ : ℂ) * glw257_e w + k * Complex.I) :
    ∃ k : ℤ, z = w + k * Complex.I := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  set w' := w + k * Complex.I with hw'def
  have hw' : w'.re = w.re := by simp [w']
  have h3 : z - w' = (glw257_κ : ℂ) * (glw257_e w' - glw257_e z) := by
    rw [glw257_e_int]; linear_combination hk
  have h4 : ‖z - w'‖ ≤ (4 * Real.pi * glw257_κ) * ‖z - w'‖ := by
    have hl := glw257_lip_e (μ := 0) (z := w') (w := z) (by rw [hw']; exact hw) hz
    rw [mul_zero, Real.exp_zero, mul_one, norm_sub_rev w' z] at hl
    calc ‖z - w'‖ = glw257_κ * ‖glw257_e w' - glw257_e z‖ := by
          rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num [glw257_κ])]
      _ ≤ glw257_κ * (4 * Real.pi * ‖z - w'‖) :=
          mul_le_mul_of_nonneg_left hl (by norm_num [glw257_κ])
      _ = _ := by ring
  exact sub_eq_zero.1 (pull257_eq_of_le glw257_pi4 h4)

lemma glw257_extM_inj {p : ℂ × ℝ} (hp : em257_E p.1 ≤ 1 / (2 * glw257_Kd)) (d : ℂ) {z w : ℂ}
    (h : ∃ k : ℤ, z + d + glw257_rm p z = w + d + glw257_rm p w + k * Complex.I) :
    ∃ k : ℤ, z = w + k * Complex.I := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  set w' := w + k * Complex.I with hw'def
  have h3 : z - w' = glw257_rm p w' - glw257_rm p z := by
    rw [glw257_rm_int]; linear_combination hk
  have h4 : ‖z - w'‖ ≤ (1 / 2) * ‖z - w'‖ :=
    calc ‖z - w'‖ = ‖glw257_rm p w' - glw257_rm p z‖ := by rw [h3]
      _ ≤ 1 / 2 * ‖w' - z‖ := glw257_rm_lip hp w' z
      _ = 1 / 2 * ‖z - w'‖ := by rw [norm_sub_rev]
  exact sub_eq_zero.1 (pull257_eq_of_le (by norm_num) h4)

/-- **The normal form (5.4)–(5.5)** on the window `glw257_win hΔ`. -/
theorem glw257_nf {Δ : ℝ} (hΔ : 1 < Δ) :
    em257_NormalForm (germ257_restrict glw257_data (glw257_win hΔ)) Δ glw257_dp glw257_dm
      glw257_rp glw257_rm where
  one_lt_Δ := hΔ
  dp_smooth := (Complex.ofRealCLM.contDiff.comp (em257_contDiff_c.comp contDiff_fst)).contDiffOn
  dm_smooth :=
    (Complex.ofRealCLM.contDiff.comp (em257_contDiff_c.comp contDiff_fst)).neg.contDiffOn
  rp_smooth := glw257_contDiff_rp
  rm_smooth := glw257_contDiff_rm
  rp_per := glw257_rp_per
  rm_per := glw257_rm_per
  rp_decay := glw257_rp_decay _
  rm_decay := glw257_rm_decay _
  extP_maps p _ z hz := by
    have hz' : 0 ≤ z.re := hz
    have hc := pull257_one_le_c p.1
    have hr := abs_le.1 (pull257_re_le _ ((glw257_pertP hz').trans glw257_κ_le))
    change 0 ≤ (z + glw257_dp p + (glw257_κ : ℂ) * glw257_e z).re
    simp only [Complex.add_re, glw257_dp, Complex.ofReal_re]
    linarith
  extM_maps p hp z hz := by
    have hz' : z.re ≤ 0 := hz
    have hc := pull257_one_le_c p.1
    have hE : em257_E p.1 ≤ 1 / (2 * glw257_Kd) := (glw257_win_E hp).trans (min_le_left _ _)
    have hr := abs_le.1 (pull257_re_le _ (glw257_rm_deriv hE z).1)
    change (z + glw257_dm p + glw257_rm p z).re ≤ 0
    simp only [Complex.add_re, glw257_dm, Complex.neg_re, Complex.ofReal_re]
    linarith
  extP_inj p _ z hz w hw h := glw257_extP_inj (glw257_dp p) hz hw h
  extM_inj p hp z _ w _ h :=
    glw257_extM_inj ((glw257_win_E hp).trans (min_le_left _ _)) (glw257_dm p) h
  Fp_eq p _ z _ := by
    change glw257_Fp p z = _
    simp only [glw257_Fp, glw257_dp, glw257_rp]
  Fm_eq p hp z hz := by
    change glw257_Fm p z = _
    rw [glw257_rm_eq]
    by_cases ha : p.1 = 0
    · simp only [glw257_Fm, glw257_dm, ha, glw257_L_zero]; ring
    have hE := glw257_win_E hp
    have hE0 := em257_E_pos ha
    have hz1 : -(glLength p.1 / 2 + Δ) ≤ z.re := hz.2.resolve_left ha
    have hER : em257_E p.1 * glLength p.1 ≤ 1 := by
      rw [glw257_len_E ha, mul_sub, mul_inv_cancel₀ hE0.ne']
      nlinarith [Real.exp_pos 1]
    have hEΔ : em257_E p.1 * Δ ≤ 1 / 20 := by
      have h1 : em257_E p.1 ≤ 1 / (20 * Δ) := hE.trans (min_le_right _ _)
      have hΔ0 : 0 < Δ := by linarith
      calc em257_E p.1 * Δ ≤ 1 / (20 * Δ) * Δ := mul_le_mul_of_nonneg_right h1 hΔ0.le
        _ = 1 / 20 := by field_simp
    have hmul := mul_le_mul_of_nonneg_left hz1 hE0.le
    rw [glw257_ψ_one (by nlinarith)]
    simp only [glw257_Fm, glw257_dm]
    push_cast
    ring

end NF

/-! ## 4. The derivative at `a = 0` -/

section Det

lemma glw257_det_of_injective {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} (hA : Function.Injective A) :
    A.det ≠ 0 := by
  have h : IsUnit (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :=
    (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 hA)
  exact ((LinearMap.isUnit_iff_isUnit_det _).1 h).ne_zero

/-- **The derivative of a lift of a holomorphic map** with nonzero complex derivative is
invertible. -/
lemma glw257_det_holo {Φ : ℂ → ℂ} {x : ℝ × ℝ} {w : ℂ}
    (hΦ : HasDerivAt Φ w (lift257_toC x)) (hw : w ≠ 0) :
    (fderiv ℝ (fun y => pull257_vec (Φ (lift257_toC y))) x).det ≠ 0 := by
  have h1 := (hΦ.hasFDerivAt.restrictScalars ℝ).comp x lift257_toC.hasFDerivAt
  have h2 := (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt.comp x h1
  have e : (fun y => pull257_vec (Φ (lift257_toC y))) =
      (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) ∘ (Φ ∘ lift257_toC) := by
    funext y; simp [pull257_vec]
  rw [e, h2.fderiv]
  refine glw257_det_of_injective fun u v huv => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars'] at huv
  have h3 := Complex.equivRealProdCLM.injective huv
  have h4 := mul_right_cancel₀ hw h3
  have h5 : lift257_toC u = lift257_toC v := h4
  exact (Complex.equivRealProdCLM.symm.injective h5)

/-- At `a = 0`, `φ̃⁺ = id + c + κ e^{-4πz}` has invertible derivative on `s ≥ 0`. -/
lemma glw257_detP (v₀ : ℝ) (x : ℝ × ℝ) (hx : 0 ≤ x.1) :
    (fderiv ℝ (fun y => lift257_Ψ glw257_dp glw257_rp (((0 : ℂ), v₀), y)) x).det ≠ 0 := by
  have e : (fun y => lift257_Ψ glw257_dp glw257_rp (((0 : ℂ), v₀), y)) =
      fun y => pull257_vec ((fun u => u + glw257_dp ((0 : ℂ), v₀) + (glw257_κ : ℂ) *
        glw257_e u) (lift257_toC y)) := by
    funext y; rw [lift257_Ψ_eq]; rfl
  rw [e]
  set u := lift257_toC x
  have hu : u.re = x.1 := by simp [u, lift257_toC_apply]
  have hd : HasDerivAt (fun u => u + glw257_dp ((0 : ℂ), v₀) + (glw257_κ : ℂ) * glw257_e u)
      (1 + (glw257_κ : ℂ) * (glw257_e u * -(4 * Real.pi))) u :=
    ((hasDerivAt_id u).add_const _).add ((glw257_hasDerivAt_e u).const_mul _)
  refine glw257_det_holo hd fun h0 => ?_
  have hn : ‖(glw257_κ : ℂ) * (glw257_e u * -(4 * Real.pi))‖ < 1 := by
    rw [norm_mul, norm_mul, glw257_norm_4pi, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num [glw257_κ]), glw257_norm_e, hu]
    have hex : Real.exp (-(4 * Real.pi) * x.1) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    calc glw257_κ * (Real.exp (-(4 * Real.pi) * x.1) * (4 * Real.pi))
        ≤ glw257_κ * (1 * (4 * Real.pi)) := by
          gcongr; norm_num [glw257_κ]
      _ < 1 := by have := glw257_pi4; linarith
  have : (glw257_κ : ℂ) * (glw257_e u * -(4 * Real.pi)) = -1 := by linear_combination h0
  rw [this, norm_neg, norm_one] at hn
  exact lt_irrefl _ hn

/-- At `a = 0`, `r⁻ = 0`, so `φ̃⁻ = id - c` has derivative the identity. -/
lemma glw257_detM (v₀ : ℝ) (x : ℝ × ℝ) :
    (fderiv ℝ (fun y => lift257_Ψ glw257_dm glw257_rm (((0 : ℂ), v₀), y)) x).det ≠ 0 := by
  have e : (fun y => lift257_Ψ glw257_dm glw257_rm (((0 : ℂ), v₀), y)) =
      fun y => pull257_vec ((fun u => u + glw257_dm ((0 : ℂ), v₀)) (lift257_toC y)) := by
    funext y
    rw [lift257_Ψ_eq, glw257_rm_eq]
    simp [glw257_L_zero]
  rw [e]
  exact glw257_det_holo ((hasDerivAt_id _).add_const _) one_ne_zero

end Det

/-! ## 5. The hypothesis `glue257_DetGerm`, and `germ257_NFGerm` -/

section Main

/-- **`glue257_DetGerm` holds for the family.** -/
theorem glw257_detGerm : glue257_DetGerm glw257_data := fun v₀ _ _ hΔ =>
  ⟨glw257_win hΔ, mem_univ _, glw257_dp, glw257_dm, glw257_rp, glw257_rm, glw257_nf hΔ,
    fun x hx => glw257_detP v₀ x hx, fun x _ => glw257_detM v₀ x⟩

lemma glw257_e_fst : glw257_e (lift257_toC ((1 / 100 : ℝ), (0 : ℝ))) =
    (Real.exp (-(Real.pi / 25)) : ℂ) := by
  rw [lift257_toC_apply, glw257_e, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma glw257_e_snd : glw257_e (lift257_toC ((1 / 100 : ℝ), (1 / 4 : ℝ))) =
    -(Real.exp (-(Real.pi / 25)) : ℂ) := by
  rw [lift257_toC_apply, glw257_e, Complex.ofReal_exp]
  have e : -(4 * (Real.pi : ℂ)) * (((1 / 100 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.I) =
      ((-(Real.pi / 25) : ℝ) : ℂ) + -(Real.pi * Complex.I) := by push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
  ring

/-- **`germ257_NFGerm` does not hold for the family**: at `a = 0` every normal form has
`r⁺(0)(z) = κ e^{-4πz} + const` for `s > 0`, which is not `q₀`-Lipschitz. -/
theorem glw257_not_nfGerm : ¬ germ257_NFGerm glw257_data := by
  intro hG
  obtain ⟨w, hv, dp, dm, rp, rm, hE⟩ := hG 0 (mem_univ _) 2 (by norm_num)
  set p : ℂ × ℝ := ((0 : ℂ), 0)
  have hp : p ∈ (germ257_restrict glw257_data w).dom :=
    ⟨by change ‖(0 : ℂ)‖ < w.ε'; simpa using w.pos, hv⟩
  have hrp : ∀ u : ℂ, 0 < u.re → rp p u = (em257_c 1 0 : ℂ) + (glw257_κ : ℂ) * glw257_e u -
      dp p := fun u hu => by
    have h := hE.nf.Fp_eq p hp u ⟨⟨hu, Or.inl rfl⟩, Or.inl rfl⟩
    change glw257_Fp p u = _ at h
    simp only [glw257_Fp, p] at h
    linear_combination -h
  set x : ℝ × ℝ := ((1 / 100 : ℝ), (0 : ℝ))
  set y : ℝ × ℝ := ((1 / 100 : ℝ), (1 / 4 : ℝ))
  have hx : 0 < (lift257_toC x).re := by simp [x, lift257_toC_apply]
  have hy : 0 < (lift257_toC y).re := by simp [y, lift257_toC_apply]
  have hlip := hE.rp_lip p hp x y
  have hdiff : lift257_vecR rp (p, x) - lift257_vecR rp (p, y) =
      pull257_vec (((2 * glw257_κ * Real.exp (-(Real.pi / 25)) : ℝ) : ℂ)) := by
    rw [lift257_vecR, lift257_vecR, pull257_vec_sub, hrp _ hx, hrp _ hy, glw257_e_fst,
      glw257_e_snd]
    congr 1
    push_cast
    ring
  have hxy : ‖x - y‖ = 1 / 4 := by
    simp [x, y, Prod.norm_def]
  rw [hdiff, hxy] at hlip
  have hlow : 2 * glw257_κ * Real.exp (-(Real.pi / 25)) ≤
      ‖pull257_vec (((2 * glw257_κ * Real.exp (-(Real.pi / 25)) : ℝ) : ℂ))‖ := by
    have h := norm_fst_le (pull257_vec (((2 * glw257_κ * Real.exp (-(Real.pi / 25)) : ℝ) : ℂ)))
    have e : (pull257_vec (((2 * glw257_κ * Real.exp (-(Real.pi / 25)) : ℝ) : ℂ))).1 =
        2 * glw257_κ * Real.exp (-(Real.pi / 25)) := by
      simp only [pull257_vec, Complex.ofReal_re]
    rw [e, Real.norm_of_nonneg (mul_pos (by norm_num [glw257_κ]) (Real.exp_pos _)).le] at h
    exact h
  have hq := lift257_q_le
  have hq0 := lift257_q_nonneg
  have hexp : 1 - Real.pi / 25 ≤ Real.exp (-(Real.pi / 25)) := by
    linarith [Real.add_one_le_exp (-(Real.pi / 25))]
  have := Real.pi_lt_d2
  have h1 : lift257_q * (1 / 4) ≤ 1 / 32 := by nlinarith
  have h2 := hlow.trans hlip
  rw [glw257_κ] at h2
  nlinarith

end Main

/-! ## 6. Theorem 2.57 for the family -/

section Thm

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono

/-- **Theorem 2.57 (`h = 0`) for the family near `{0} × ℝ`** (HWZ, *Applications of Polyfold
Theory I*, Theorem 2.57), through `memoir_theorem_2_57_germ_det`: the transition map is
sc-smooth on `O ⊕ E` for an open `O ⊇ {0} × ℝ`.  The family does not satisfy
`germ257_NFGerm` (`glw257_not_nfGerm`). -/
theorem glw257_theorem (hδ : 0 < δ 0) :
    ∃ O : Set (ℂ × ℝ), IsOpen O ∧ O ⊆ glw257_data.dom ∧ (∀ v : ℝ, ((0 : ℂ), v) ∈ O) ∧
      IsScSmooth (famDom Ep O) (tr257_Φ δ h0 hmono hβ hβ' glw257_data) := by
  obtain ⟨O, hO, hOD, h0O, hS⟩ :=
    memoir_theorem_2_57_germ_det δ h0 hmono hβ hβ' hδ glw257_detGerm
  exact ⟨O, hO, hOD, fun v => h0O v (mem_univ v), hS⟩

end Thm

end GWMemoir.Neck.Trans257
