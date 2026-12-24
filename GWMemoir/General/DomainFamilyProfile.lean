import GWMemoir.General.DeligneMumfordTopology
import GWMemoir.General.GluingConstantSmooth
import GWMemoir.H257Param

/-!
# Products of gluing constants for the exponential gluing profile

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 13–14, 17 and Theorems 2.13, 2.19.

A change of the coordinates at a nodal pair changes the plumbing parameter `c` into `c u` with `u ≠ 0`.  For the
exponential gluing profile `c = c(a)`, and `c(a) u = c(a')` with

  `a' = (u a / |u|) / (1 + |a| log(1 - λ e^{-1/|a|}))`,  `λ = log|u| / 2π`.

The functions `e^{-1/|a|}` and `|a| e^{-1/|a|}` are smooth on `ℂ`, so that `a'` is a smooth function of `(a, u)`, also at `a = 0`.

## Main results

* `mulPar`: the function `(a, u) ↦ a'`; **`gluingConst_mulPar`**, **`contDiffAt_mulPar`**.
* `mulPar_eq_zero_iff`, `mulPar_unique`.
* **`exists_gluingPar_of_mul`**: families of gluing parameters: if `c'_e = c(b_e) λ_e` with `λ_e ≠ 0`, then `c'` belongs to
  the gluing parameters `mulPar (b_e, λ_e)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

open Neck Neck.Trans257

/-! ## 1. The function `(a, u) ↦ a'` -/

/-- `λ = log|u| / 2π`: the gluing length of `c u` is the gluing length of `c` minus `λ`. -/
def lengthShift (u : ℂ) : ℝ := Real.log ‖u‖ / (2 * Real.pi)

/-- The factor `1 + |a| log(1 - λ e^{-1/|a|})`. -/
def mulFactor (p : ℂ × ℂ) : ℝ :=
  1 + (‖p.1‖ * em257_E p.1) * (-lengthShift p.2 * h257_ℓ 1 (-lengthShift p.2 * em257_E p.1))

/-- **The gluing parameter `a'` with `c(a') = c(a) u`.** -/
def mulPar (p : ℂ × ℂ) : ℂ := (((mulFactor p)⁻¹ * ‖p.2‖⁻¹ : ℝ) : ℂ) * (p.2 * p.1)

@[simp] lemma mulPar_zero_left (u : ℂ) : mulPar (0, u) = 0 := by simp [mulPar]

/-- For `|c(a) u| < 1` the numbers in the formula are positive. -/
lemma mulPar_pos {a u : ℂ} (hu : u ≠ 0) (h : ‖gluingConst a * u‖ < 1) :
    0 < 1 + 1 * (-lengthShift u * em257_E a) ∧ 0 < mulFactor (a, u) := by
  by_cases ha : a = 0
  · subst ha; simp [mulFactor, em257_E]
  have hpi := Real.pi_pos
  have hr := norm_pos_iff.2 ha
  have hE := em257_E_pos ha
  have hEx := h257_E_mul_exp ha
  have hun := norm_pos_iff.2 hu
  -- the gluing length of the product is positive
  have h1 : Real.exp 1 < Real.exp ‖a‖⁻¹ - lengthShift u := by
    rw [norm_mul, norm_gluingConst ha] at h
    have h2 : ‖u‖ = Real.exp (2 * Real.pi * lengthShift u) := by
      rw [lengthShift, mul_div_cancel₀ _ (by positivity), Real.exp_log hun]
    rw [h2, ← Real.exp_add, Real.exp_lt_one_iff, glLength, expProfile] at h
    have h3 : 2 * Real.pi * (Real.exp ‖a‖⁻¹ - lengthShift u - Real.exp 1) > 0 := by linarith
    have := (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 2 * Real.pi)).1 h3
    linarith
  have h1' : 1 < Real.exp ‖a‖⁻¹ - lengthShift u := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : 1 + 1 * (-lengthShift u * em257_E a) = em257_E a * (Real.exp ‖a‖⁻¹ - lengthShift u) := by
    linear_combination -hEx
  have h3 : em257_E a < 1 + 1 * (-lengthShift u * em257_E a) := by
    rw [h2]; exact lt_mul_of_one_lt_right hE h1'
  have h4 : 0 < 1 + 1 * (-lengthShift u * em257_E a) := hE.trans h3
  refine ⟨h4, ?_⟩
  have h5 : Real.log (em257_E a) < Real.log (1 + 1 * (-lengthShift u * em257_E a)) := Real.log_lt_log hE h3
  rw [em257_E_of_ne ha, Real.log_exp, ← em257_E_of_ne ha] at h5
  have h6 := mul_lt_mul_of_pos_left h5 hr
  rw [mul_neg, mul_inv_cancel₀ hr.ne'] at h6
  have h7 : mulFactor (a, u) = 1 + ‖a‖ * Real.log (1 + 1 * (-lengthShift u * em257_E a)) := by
    rw [mulFactor, ← h257_mul_ℓ 1 h4]; ring
  rw [h7]; linarith

lemma mulFactor_eq {a u : ℂ} (hu : u ≠ 0) (h : ‖gluingConst a * u‖ < 1) :
    mulFactor (a, u) = 1 + ‖a‖ * Real.log (1 + 1 * (-lengthShift u * em257_E a)) := by
  rw [mulFactor, ← h257_mul_ℓ 1 (mulPar_pos hu h).1]; ring

/-- **`c(a') = c(a) u`.** -/
theorem gluingConst_mulPar {a u : ℂ} (hu : u ≠ 0) (h : ‖gluingConst a * u‖ < 1) :
    gluingConst (mulPar (a, u)) = gluingConst a * u := by
  by_cases ha : a = 0
  · subst ha; simp
  have hpi := Real.pi_pos
  have hr := norm_pos_iff.2 ha
  have hun := norm_pos_iff.2 hu
  obtain ⟨h1, h2⟩ := mulPar_pos hu h
  have h3 := mulFactor_eq hu h
  set A := mulFactor (a, u) with hA
  have hn : ‖mulPar (a, u)‖ = ‖a‖ / A := by
    rw [mulPar, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul]
    dsimp only
    rw [← hA]; field_simp
  have hE := em257_E_pos ha
  have hEx := h257_E_mul_exp ha
  have h4 : expProfile ‖mulPar (a, u)‖ = expProfile ‖a‖ - lengthShift u := by
    have h5 : (‖a‖ / A)⁻¹ = ‖a‖⁻¹ + Real.log (1 + 1 * (-lengthShift u * em257_E a)) := by
      rw [inv_div, h3]; field_simp
    rw [hn, expProfile, expProfile, h5, Real.exp_add, Real.exp_log h1]
    linear_combination (-lengthShift u) * hEx
  have h6 : Real.exp (-2 * Real.pi * (expProfile ‖a‖ - lengthShift u)) =
      Real.exp (-2 * Real.pi * expProfile ‖a‖) * ‖u‖ := by
    have : ‖u‖ = Real.exp (2 * Real.pi * lengthShift u) := by
      rw [lengthShift, mul_div_cancel₀ _ (by positivity), Real.exp_log hun]
    rw [this, ← Real.exp_add]; congr 1; ring
  have hrc : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have huc : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hun.ne'
  have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  rw [gluingConst, gluingConst, gluingConstOf, gluingConstOf, h4, h6, hn, mulPar, ← hA]
  push_cast
  field_simp

/-- The new gluing parameter lies in the unit disc. -/
lemma norm_mulPar_lt_one {a u : ℂ} (hu : u ≠ 0) (h : ‖gluingConst a * u‖ < 1) : ‖mulPar (a, u)‖ < 1 := by
  have h1 : ‖gluingConst 1‖ = 1 := by rw [norm_gluingConst one_ne_zero]; simp [glLength, expProfile]
  have h2 := norm_gluingConst_lt_iff (a := mulPar (a, u)) (b := 1) one_ne_zero
  rw [gluingConst_mulPar hu h, h1, norm_one] at h2
  exact h2.1 h

lemma mulPar_eq_zero_iff {a u : ℂ} (hu : u ≠ 0) (h : ‖gluingConst a * u‖ < 1) : mulPar (a, u) = 0 ↔ a = 0 := by
  rw [← gluingConst_eq_zero_iff, gluingConst_mulPar hu h, mul_eq_zero, gluingConst_eq_zero_iff, or_iff_left hu]

/-- The gluing parameter is determined by the gluing constant. -/
lemma mulPar_unique {a a' u : ℂ} (hu : u ≠ 0) (h : ‖gluingConst a * u‖ < 1) (h' : gluingConst a' = gluingConst a * u) :
    a' = mulPar (a, u) := gluingConst_inj (h'.trans (gluingConst_mulPar hu h).symm)

lemma mulPar_one {a : ℂ} (h : ‖gluingConst a‖ < 1) : mulPar (a, 1) = a :=
  (mulPar_unique one_ne_zero (by rwa [mul_one]) (mul_one _).symm).symm

/-- **`a'` is a smooth function of `(a, u)`**, also at `a = 0`. -/
theorem contDiffAt_mulPar {a u : ℂ} (hu : u ≠ 0) (h : ‖gluingConst a * u‖ < 1) : ContDiffAt ℝ ∞ mulPar (a, u) := by
  obtain ⟨h1, h2⟩ := mulPar_pos hu h
  have k0 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.2‖) (a, u) := (contDiffAt_norm ℝ hu).comp (a, u) contDiffAt_snd
  have k1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => -lengthShift p.2) (a, u) :=
    ((k0.log (norm_ne_zero_iff.2 hu)).div_const _).neg
  have k2 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => em257_E p.1) (a, u) := (em257_contDiff_E.comp contDiff_fst).contDiffAt
  have k3 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.1‖ * em257_E p.1) (a, u) :=
    (em257_contDiff_normE.comp contDiff_fst).contDiffAt
  have hS : IsOpen {x : ℝ | 0 < 1 + 1 * x} := isOpen_lt continuous_const (by fun_prop)
  have k4 : ContDiffAt ℝ ∞ (h257_ℓ 1) (-lengthShift u * em257_E a) := (h257_contDiffOn_ℓ 1).contDiffAt (hS.mem_nhds h1)
  have k5 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => h257_ℓ 1 (-lengthShift p.2 * em257_E p.1)) (a, u) :=
    ContDiffAt.comp (a, u) (g := h257_ℓ 1) k4 (k1.mul k2)
  have k6 : ContDiffAt ℝ ∞ mulFactor (a, u) := contDiffAt_const.add (k3.mul (k1.mul k5))
  have k7 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (mulFactor p)⁻¹ * ‖p.2‖⁻¹) (a, u) :=
    (k6.inv h2.ne').mul (k0.inv (norm_ne_zero_iff.2 hu))
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp (a, u) k7).mul (contDiffAt_snd.mul contDiffAt_fst)

/-! ## 2. Gluing parameters of noded surfaces -/

variable {m m' : ℕ} {X : NodalSurface m}

/-- The gluing parameters `mulPar (b_e, λ_e)`. -/
def mulParVec (b lam : X.nodes → ℂ) : X.nodes → ℂ := fun e => mulPar (b e, lam e)

/-- Plumbing parameters which are products `c(b_e) λ_e` are the plumbing parameters of `mulPar (b_e, λ_e)`. -/
lemma gluingConst_mulParVec {b lam : X.nodes → ℂ} {c : PlumbingPar X} (hc : ∀ e, c.1 e = gluingConst (b e) * lam e)
    (hl : ∀ e, lam e ≠ 0) (e : X.nodes) : gluingConst (mulParVec b lam e) = c.1 e := by
  rw [mulParVec, gluingConst_mulPar (hl e) (by rw [← hc]; exact c.2 e), hc]

lemma contDiffAt_mulParVec {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {b lam : W → X.nodes → ℂ} {w₀ : W}
    (hb : ContDiffAt ℝ ∞ b w₀) (hlam : ContDiffAt ℝ ∞ lam w₀) (hl : ∀ e, lam w₀ e ≠ 0)
    (h : ∀ e, ‖gluingConst (b w₀ e) * lam w₀ e‖ < 1) : ContDiffAt ℝ ∞ (fun w => mulParVec (b w) (lam w)) w₀ :=
  contDiffAt_pi.2 fun e => ContDiffAt.comp w₀ (g := mulPar) (f := fun w => (b w e, lam w e))
    (contDiffAt_mulPar (hl e) (h e)) ((contDiffAt_pi.1 hb e).prodMk (contDiffAt_pi.1 hlam e))

lemma continuousAt_mulParVec {T : Type*} [TopologicalSpace T] {b lam : T → X.nodes → ℂ} {t₀ : T}
    (hb : ContinuousAt b t₀) (hlam : ContinuousAt lam t₀) (hl : ∀ e, lam t₀ e ≠ 0)
    (h : ∀ e, ‖gluingConst (b t₀ e) * lam t₀ e‖ < 1) : ContinuousAt (fun t => mulParVec (b t) (lam t)) t₀ :=
  continuousAt_pi.2 fun e => ContinuousAt.comp (g := mulPar) (f := fun t => (b t e, lam t e))
    (contDiffAt_mulPar (hl e) (h e)).continuousAt ((continuousAt_pi.1 hb e).prodMk (continuousAt_pi.1 hlam e))

/-- **The gluing parameters after a change of the coordinates.**  Let `c'(t)_e = c(b(t)_e) λ(t)_e` with `λ(t)_e ≠ 0`, and let
`c'(t₀)` be so small that it belongs to a gluing parameter.  Near `t₀` there are gluing parameters `a(t)` with `c(a(t)) = c'(t)`;
they are continuous at `t₀`, and `a(t)_e = 0` if and only if `b(t)_e = 0`. -/
theorem exists_gluingPar_of_mul {T : Type*} [TopologicalSpace T] {b : T → GluingPar X} {lam : T → X.nodes → ℂ}
    {c' : T → PlumbingPar X} {t₀ : T} (hc : ∀ᶠ t in 𝓝 t₀, ∀ e, (c' t).1 e = (b t).toPlumbing.1 e * lam t e)
    (hl : ∀ᶠ t in 𝓝 t₀, ∀ e, lam t e ≠ 0) (hb : ContinuousAt b t₀) (hlam : ContinuousAt lam t₀)
    (h0 : ∀ e, ‖(c' t₀).1 e‖ < ‖gluingConst ((1 / 2 : ℝ) : ℂ)‖) :
    ∃ a : T → GluingPar X, ContinuousAt a t₀ ∧ ∀ᶠ t in 𝓝 t₀, (a t).toPlumbing = c' t ∧
      (a t).1 = mulParVec (b t).1 (lam t) ∧ ∀ e, (a t).1 e = 0 ↔ (b t).1 e = 0 := by
  classical
  have hb' : ContinuousAt (fun t => (b t).1) t₀ := continuous_subtype_val.continuousAt.comp hb
  have hlt : ∀ᶠ t in 𝓝 t₀, ∀ e, ‖gluingConst ((b t).1 e) * lam t e‖ < 1 := by
    filter_upwards [hc] with t ht e
    have := ht e; change _ = gluingConst _ * _ at this
    rw [← this]; exact (c' t).2 e
  have hcont := continuousAt_mulParVec hb' hlam hl.self_of_nhds hlt.self_of_nhds
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ e, ‖mulParVec (b t).1 (lam t) e‖ < 1 / 2 := by
    refine eventually_all.2 fun e => ?_
    refine (continuousAt_pi.1 hcont e).norm.eventually (gt_mem_nhds ?_)
    have h2 := gluingConst_mulParVec (c := c' t₀) hc.self_of_nhds hl.self_of_nhds e
    have h3 := h0 e
    rw [← h2, norm_gluingConst_lt_iff (by norm_num), Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at h3
    exact h3
  have hex : ∀ t, ∃ a : GluingPar X, (∀ e, ‖mulParVec (b t).1 (lam t) e‖ < 1 / 2) → a.1 = mulParVec (b t).1 (lam t) := by
    intro t
    by_cases h : ∀ e, ‖mulParVec (b t).1 (lam t) e‖ < 1 / 2
    · exact ⟨⟨_, h⟩, fun _ => rfl⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose a ha using hex
  refine ⟨a, ?_, ?_⟩
  · refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hcont.congr ?_)
    filter_upwards [h1] with t ht using (ha t ht).symm
  · filter_upwards [h1, hc, hl, hlt] with t a1 a2 a3 a4
    refine ⟨Subtype.ext (funext fun e => ?_), ha t a1, fun e => ?_⟩
    · change gluingConst ((a t).1 e) = _
      rw [ha t a1]; exact gluingConst_mulParVec a2 a3 e
    · rw [ha t a1]; exact mulPar_eq_zero_iff (a3 e) (a4 e)

end GWMemoir.General
