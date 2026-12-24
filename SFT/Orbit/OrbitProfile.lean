import GWMemoir.Gluing
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The gluing length of a periodic orbit as a smooth function

Fish–Hofer, *Notes on Polyfold Constructions II*, Definition 3.12, Definition 3.17, Lemma 3.18, Appendix H.

Let `φ(r) = e^{1/r} - e` be the exponential gluing profile (`GWMemoir.Neck.expProfile`) and `T > 0` the period.  Given a
gluing parameter `r` in the target and the difference `c = c^y - c^x` of two asymptotic constants, the gluing parameter
`ρ` in the domain is the solution of

  `T φ(ρ) = φ(r) + c`.

This file shows that `ρ` is a smooth function of `(r, c)`, up to and including `r = 0`.  With `E(r) = e^{-1/r}` for `r > 0`
and `E(r) = 0` for `r ≤ 0` one has

  `ρ(r, c) = r / (1 + r log (1/T + (e + (c - e)/T) E(r)))`,

which is defined and smooth on an open set of `ℝ²` containing `{0} × ℝ`.

## Main results

* `orbitRho T r c`: the function `ρ`; `rhoDomain T`: its open domain; `isOpen_rhoDomain`, `zero_mem_rhoDomain`;
  `mem_rhoDomain_iff`: for `r > 0` it is given by `φ(r) + c > T (1 - e)`.
* `orbitRho_spec`, `eq_orbitRho`: for `r > 0` it is the unique positive solution of `T φ(ρ) = φ(r) + c`.
* **`contDiffOn_orbitRho`**: `ρ` is `C^∞` on `rhoDomain T`, in `(r, c)` jointly.
* `orbitRho_zero`, `hasFDerivAt_orbitRho_zero`: `ρ(0, c) = 0`, `∂_r ρ(0, c) = 1`, `∂_c ρ(0, c) = 0`.
* `hasDerivAt_orbitRho_left`, `hasDerivAt_orbitRho_right`: the derivatives for `r > 0`; they are `> 0` and `< 0`.
* `lengthDomain T`: the condition of Definition 3.12, in the form `φ(r) + c > T (e⁴ - e)`;
  `mem_lengthDomain_iff_exists`: this is `φ⁻¹((φ(r) + c)/T) ∈ (0, 1/4)`; `lengthDomain_eq`: it is relatively open in
  `[0, 1) × ℝ`; **`contDiffOn_orbitRho_lengthDomain`**.
* `orbitRho_inv`: `r` is recovered from `ρ` and `c` by the same formula, with `1/T` and `-c/T`.
* `orbitGluing T r c ϑ = ρ(r, c) e^{-2πiϑ}`: the complex gluing parameter (Lemma 3.18);
  **`contDiffOn_orbitGluing`**, `mul_glLength_orbitGluing`, `norm_orbitGluing_lt`.
-/

set_option autoImplicit false

open Set Function Filter Topology
open scoped ContDiff
open GWMemoir.Neck (expProfile glLength glTwist)

noncomputable section

namespace SFT

/-! ## 1. The profile -/

theorem expProfile_quarter : expProfile (1 / 4) = Real.exp 4 - Real.exp 1 := by
  norm_num [expProfile]

/-- The profile is strictly decreasing on `(0, ∞)`. -/
theorem expProfile_lt_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : expProfile r < expProfile s ↔ s < r := by
  rw [expProfile, expProfile, sub_lt_sub_iff_right, Real.exp_lt_exp, inv_lt_inv₀ hr hs]

theorem injOn_expProfile : InjOn expProfile (Ioi 0) := fun r hr s hs h => by
  rcases lt_trichotomy r s with h1 | h1 | h1
  · exact absurd h ((expProfile_lt_iff hs hr).2 h1).ne'
  · exact h1
  · exact absurd h ((expProfile_lt_iff hr hs).2 h1).ne

theorem expProfile_pos {r : ℝ} (hr : 0 < r) (h1 : r < 1) : 0 < expProfile r := by
  have h := (expProfile_lt_iff one_pos hr).2 h1
  simpa [expProfile] using h

theorem one_sub_exp_lt_expProfile {r : ℝ} (hr : 0 < r) : 1 - Real.exp 1 < expProfile r := by
  have h : 1 < Real.exp r⁻¹ := Real.one_lt_exp_iff.2 (inv_pos.2 hr)
  rw [expProfile]; linarith

theorem hasDerivAt_expProfile {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt expProfile (-(Real.exp r⁻¹ / r ^ 2)) r := by
  have h := ((hasDerivAt_inv hr).exp).sub_const (Real.exp 1)
  exact h.congr_deriv (by ring)

/-! ## 2. The function `ρ` -/

/-- The factor `g(r, c) = 1/T + (e + (c - e)/T) E(r)`. -/
def rhoFactor (T r c : ℝ) : ℝ :=
  1 / T + (Real.exp 1 + (c - Real.exp 1) / T) * expNegInvGlue r

/-- **The gluing parameter in the domain**: `ρ(r, c) = r / (1 + r log g(r, c))`, the solution of `T φ(ρ) = φ(r) + c`. -/
def orbitRho (T r c : ℝ) : ℝ := r / (1 + r * Real.log (rhoFactor T r c))

/-- The open set on which the formula for `ρ` is used. -/
def rhoDomain (T : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < rhoFactor T p.1 p.2 ∧ 0 < 1 + p.1 * Real.log (rhoFactor T p.1 p.2)}

variable {T : ℝ}

@[simp] theorem rhoFactor_zero (T c : ℝ) : rhoFactor T 0 c = 1 / T := by simp [rhoFactor]

@[simp] theorem orbitRho_zero (T c : ℝ) : orbitRho T 0 c = 0 := by simp [orbitRho]

theorem contDiff_rhoFactor (T : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => rhoFactor T p.1 p.2 := by
  have hE : ContDiff ℝ ∞ fun p : ℝ × ℝ => expNegInvGlue p.1 := expNegInvGlue.contDiff.comp contDiff_fst
  exact contDiff_const.add ((contDiff_const.add ((contDiff_snd.sub contDiff_const).div_const T)).mul hE)

/-- `{0} × ℝ` lies in the domain. -/
theorem zero_mem_rhoDomain (hT : 0 < T) (c : ℝ) : ((0 : ℝ), c) ∈ rhoDomain T := by
  simp [rhoDomain, hT]

theorem isOpen_rhoDomain (T : ℝ) : IsOpen (rhoDomain T) := by
  have hg := (contDiff_rhoFactor T).continuous
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨h1, h2⟩
  have hc : ContinuousAt (fun p : ℝ × ℝ => 1 + p.1 * Real.log (rhoFactor T p.1 p.2)) p :=
    continuousAt_const.add (continuousAt_fst.mul (hg.continuousAt.log h1.ne'))
  exact inter_mem (hg.continuousAt.eventually_mem (Ioi_mem_nhds h1)) (hc.eventually_mem (Ioi_mem_nhds h2))

/-- **`ρ` is smooth in `(r, c)` jointly**, also at `r = 0` (Notes II, Lemma 3.18 and Appendix H). -/
theorem contDiffOn_orbitRho (T : ℝ) : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => orbitRho T p.1 p.2) (rhoDomain T) :=
  contDiff_fst.contDiffOn.div (contDiffOn_const.add (contDiff_fst.contDiffOn.mul
    ((contDiff_rhoFactor T).contDiffOn.log fun _ hp => hp.1.ne'))) fun _ hp => hp.2.ne'

theorem contDiffAt_orbitRho {p : ℝ × ℝ} (hp : p ∈ rhoDomain T) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => orbitRho T p.1 p.2) p :=
  (contDiffOn_orbitRho T).contDiffAt ((isOpen_rhoDomain T).mem_nhds hp)

/-- For `r > 0`: `g(r, c) = e^{-1/r} (e + (φ(r) + c)/T)`. -/
theorem rhoFactor_of_pos (T : ℝ) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    rhoFactor T r c = Real.exp (-r⁻¹) * (Real.exp 1 + (expProfile r + c) / T) := by
  have h : Real.exp (-r⁻¹) * Real.exp r⁻¹ = 1 := by rw [← Real.exp_add]; simp
  rw [rhoFactor, expNegInvGlue, if_neg hr.not_ge, expProfile]
  linear_combination (-1 / T) * h

theorem one_add_mul_log (hT : 0 < T) {r : ℝ} (hr : 0 < r) {c : ℝ} (h : 0 < Real.exp 1 + (expProfile r + c) / T) :
    1 + r * Real.log (rhoFactor T r c) = r * Real.log (Real.exp 1 + (expProfile r + c) / T) := by
  rw [rhoFactor_of_pos T hr, Real.log_mul (Real.exp_pos _).ne' h.ne', Real.log_exp]
  field_simp
  ring

/-- For `r > 0` the domain is given by the inequality `φ(r) + c > T (1 - e)`. -/
theorem mem_rhoDomain_iff (hT : 0 < T) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    (r, c) ∈ rhoDomain T ↔ T * (1 - Real.exp 1) < expProfile r + c := by
  have key : T * (1 - Real.exp 1) < expProfile r + c ↔ 1 < Real.exp 1 + (expProfile r + c) / T := by
    rw [← sub_lt_iff_lt_add' (a := (1 : ℝ)), lt_div_iff₀ hT, mul_comm]
  rw [key]
  constructor
  · rintro ⟨h1, h2⟩
    simp only at h1 h2
    rw [rhoFactor_of_pos T hr] at h1
    have h3 := pos_of_mul_pos_right h1 (Real.exp_pos _).le
    rw [one_add_mul_log hT hr h3] at h2
    exact (Real.log_pos_iff h3.le).1 (pos_of_mul_pos_right h2 hr.le)
  · intro h
    have h3 := one_pos.trans h
    refine ⟨?_, ?_⟩
    · simp only; rw [rhoFactor_of_pos T hr]; exact mul_pos (Real.exp_pos _) h3
    · simp only; rw [one_add_mul_log hT hr h3]; exact mul_pos hr (Real.log_pos h)

theorem mem_rhoDomain_of_nonneg (hT : 0 < T) {r c : ℝ} (hr : 0 < r) (h : 0 ≤ expProfile r + c) :
    (r, c) ∈ rhoDomain T :=
  (mem_rhoDomain_iff hT hr c).2 ((mul_neg_of_pos_of_neg hT (by
    have := Real.one_lt_exp_iff.2 one_pos; linarith)).trans_le h)

/-- The closed formula `1/ρ = log (e + (φ(r) + c)/T)`. -/
theorem orbitRho_eq_inv_log (hT : 0 < T) {r c : ℝ} (hr : 0 < r) (h : (r, c) ∈ rhoDomain T) :
    orbitRho T r c = (Real.log (Real.exp 1 + (expProfile r + c) / T))⁻¹ := by
  have h1 := h.1
  simp only at h1
  rw [rhoFactor_of_pos T hr] at h1
  rw [orbitRho, one_add_mul_log hT hr (pos_of_mul_pos_right h1 (Real.exp_pos _).le), div_mul_eq_div_div, div_self hr.ne',
    one_div]

theorem orbitRho_pos {r c : ℝ} (hr : 0 < r) (h : (r, c) ∈ rhoDomain T) : 0 < orbitRho T r c := div_pos hr h.2

theorem orbitRho_nonneg {r c : ℝ} (hr : 0 ≤ r) (h : (r, c) ∈ rhoDomain T) : 0 ≤ orbitRho T r c :=
  div_nonneg hr h.2.le

theorem orbitRho_eq_zero_iff {r c : ℝ} (h : (r, c) ∈ rhoDomain T) : orbitRho T r c = 0 ↔ r = 0 := by
  rw [orbitRho, div_eq_zero_iff, or_iff_left h.2.ne']

/-- **`ρ` solves `T φ(ρ) = φ(r) + c`.** -/
theorem orbitRho_spec (hT : 0 < T) {r c : ℝ} (hr : 0 < r) (h : (r, c) ∈ rhoDomain T) :
    T * expProfile (orbitRho T r c) = expProfile r + c := by
  have h1 := h.1
  simp only at h1
  rw [rhoFactor_of_pos T hr] at h1
  rw [orbitRho_eq_inv_log hT hr h, expProfile, inv_inv, Real.exp_log (pos_of_mul_pos_right h1 (Real.exp_pos _).le)]
  field_simp
  ring

/-- **Uniqueness**: a positive solution of `T φ(s) = φ(r) + c` is `ρ(r, c)`, and then `(r, c)` lies in the domain. -/
theorem eq_orbitRho (hT : 0 < T) {r c s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : T * expProfile s = expProfile r + c) :
    (r, c) ∈ rhoDomain T ∧ s = orbitRho T r c := by
  have h1 : (r, c) ∈ rhoDomain T := (mem_rhoDomain_iff hT hr c).2
    (h ▸ mul_lt_mul_of_pos_left (one_sub_exp_lt_expProfile hs) hT)
  exact ⟨h1, injOn_expProfile hs (orbitRho_pos hr h1)
    (mul_left_cancel₀ hT.ne' (h.trans (orbitRho_spec hT hr h1).symm))⟩

/-- Upper bounds for `ρ` are lower bounds for `φ(r) + c`. -/
theorem orbitRho_lt_iff (hT : 0 < T) {r c s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : (r, c) ∈ rhoDomain T) :
    orbitRho T r c < s ↔ T * expProfile s < expProfile r + c := by
  rw [← orbitRho_spec hT hr h, mul_lt_mul_iff_right₀ hT, expProfile_lt_iff hs (orbitRho_pos hr h)]

/-- For `T = 1` and `c = 0` the function `ρ` is the identity. -/
theorem orbitRho_one_zero {r : ℝ} (hr : 0 < r) : orbitRho 1 r 0 = r :=
  (eq_orbitRho one_pos hr hr (by ring)).2.symm

/-- **`r` is recovered from `ρ` and `c`**, by the same formula with `1/T` and `-c/T`. -/
theorem orbitRho_inv (hT : 0 < T) {r c : ℝ} (hr : 0 < r) (h : (r, c) ∈ rhoDomain T) :
    (orbitRho T r c, -c / T) ∈ rhoDomain (1 / T) ∧ orbitRho (1 / T) (orbitRho T r c) (-c / T) = r := by
  have h1 := eq_orbitRho (one_div_pos.2 hT) (c := -c / T) (orbitRho_pos hr h) hr (by
    have := orbitRho_spec hT hr h
    field_simp
    linarith)
  exact ⟨h1.1, h1.2.symm⟩

/-! ## 3. The derivatives -/

/-- **The derivative at `r = 0`**: `∂_r ρ(0, c) = 1`, `∂_c ρ(0, c) = 0`. -/
theorem hasFDerivAt_orbitRho_zero (hT : 0 < T) (c : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => orbitRho T p.1 p.2) (ContinuousLinearMap.fst ℝ ℝ ℝ) ((0 : ℝ), c) := by
  have hm := zero_mem_rhoDomain hT c
  have hq : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (1 + p.1 * Real.log (rhoFactor T p.1 p.2))⁻¹) ((0 : ℝ), c) :=
    (contDiffAt_const.add (contDiffAt_fst.mul ((contDiff_rhoFactor T).contDiffAt.log hm.1.ne'))).inv hm.2.ne'
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), c))).mul (hq.differentiableAt (by simp)).hasFDerivAt
  refine (h.congr_fderiv ?_)
  ext <;> simp

theorem hasDerivAt_orbitRho_zero (hT : 0 < T) (c : ℝ) : HasDerivAt (fun r => orbitRho T r c) 1 0 := by
  have h := (hasFDerivAt_orbitRho_zero hT c).comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) c))
  exact h

/-- For `r > 0`: `∂_r ρ = φ'(r) / (T φ'(ρ)) = (ρ²/r²) e^{1/r - 1/ρ} / T`. -/
theorem hasDerivAt_orbitRho_left (hT : 0 < T) {r c : ℝ} (hr : 0 < r) (h : (r, c) ∈ rhoDomain T) :
    HasDerivAt (fun r => orbitRho T r c)
      (orbitRho T r c ^ 2 / r ^ 2 * Real.exp (r⁻¹ - (orbitRho T r c)⁻¹) / T) r := by
  have hd : DifferentiableAt ℝ (fun r => orbitRho T r c) r :=
    ((contDiffAt_orbitRho h).differentiableAt (by simp)).comp (f := fun r : ℝ => (r, c)) r
      (differentiableAt_id.prodMk (differentiableAt_const c))
  have hρ := orbitRho_pos hr h
  have h1 := ((hasDerivAt_expProfile hρ.ne').comp r hd.hasDerivAt).const_mul T
  have h2 : (fun r => T * (expProfile ∘ fun r => orbitRho T r c) r) =ᶠ[𝓝 r] fun r => expProfile r + c := by
    have hcont : ContinuousAt (fun r : ℝ => (r, c)) r := by fun_prop
    filter_upwards [hcont.eventually_mem ((isOpen_rhoDomain T).mem_nhds h), Ioi_mem_nhds hr] with r' h3 h4
    exact orbitRho_spec hT h4 h3
  have h3 := (h1.congr_of_eventuallyEq h2.symm).unique ((hasDerivAt_expProfile hr.ne').add_const c)
  refine hd.hasDerivAt.congr_deriv ?_
  have he := Real.exp_pos (orbitRho T r c)⁻¹
  rw [Real.exp_sub]
  field_simp at h3 ⊢
  linarith

theorem deriv_orbitRho_left_pos (hT : 0 < T) {r c : ℝ} (hr : 0 ≤ r) (h : (r, c) ∈ rhoDomain T) :
    0 < deriv (fun r => orbitRho T r c) r := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [(hasDerivAt_orbitRho_zero hT c).deriv]; exact one_pos
  · have := orbitRho_pos hr h
    rw [(hasDerivAt_orbitRho_left hT hr h).deriv]; positivity

/-- For `r > 0`: `∂_c ρ = 1 / (T φ'(ρ)) = -ρ² e^{-1/ρ} / T`. -/
theorem hasDerivAt_orbitRho_right (hT : 0 < T) {r c : ℝ} (hr : 0 < r) (h : (r, c) ∈ rhoDomain T) :
    HasDerivAt (fun c => orbitRho T r c)
      (-(orbitRho T r c ^ 2 * Real.exp (-(orbitRho T r c)⁻¹) / T)) c := by
  have hd : DifferentiableAt ℝ (fun c => orbitRho T r c) c :=
    ((contDiffAt_orbitRho h).differentiableAt (by simp)).comp (f := fun c : ℝ => (r, c)) c
      ((differentiableAt_const r).prodMk differentiableAt_id)
  have hρ := orbitRho_pos hr h
  have h1 := ((hasDerivAt_expProfile hρ.ne').comp c hd.hasDerivAt).const_mul T
  have h2 : (fun c => T * (expProfile ∘ fun c => orbitRho T r c) c) =ᶠ[𝓝 c] fun c => expProfile r + c := by
    have hcont : ContinuousAt (fun c : ℝ => (r, c)) c := by fun_prop
    filter_upwards [hcont.eventually_mem ((isOpen_rhoDomain T).mem_nhds h)] with c' h3
    exact orbitRho_spec hT hr h3
  have h3 := (h1.congr_of_eventuallyEq h2.symm).unique ((hasDerivAt_id c).const_add (expProfile r))
  refine hd.hasDerivAt.congr_deriv ?_
  have he := Real.exp_pos (orbitRho T r c)⁻¹
  rw [Real.exp_neg]
  field_simp at h3 ⊢
  linarith

theorem deriv_orbitRho_right_neg (hT : 0 < T) {r c : ℝ} (hr : 0 < r) (h : (r, c) ∈ rhoDomain T) :
    deriv (fun c => orbitRho T r c) c < 0 := by
  have := orbitRho_pos hr h
  rw [(hasDerivAt_orbitRho_right hT hr h).deriv, neg_neg_iff_pos]; positivity

/-! ## 4. The condition of Definition 3.12 -/

/-- **The domain of the gluing construction** (Notes II, Definition 3.12) in terms of `r` and `c = c^y - c^x`:
`r ∈ [0, 1)` and either `r = 0` or `φ(r) + c > T (e⁴ - e)`. -/
def lengthDomain (T : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 < 1 ∧ (p.1 = 0 ∨ T * (Real.exp 4 - Real.exp 1) < expProfile p.1 + p.2)}

theorem zero_mem_lengthDomain (T c : ℝ) : ((0 : ℝ), c) ∈ lengthDomain T := ⟨le_rfl, one_pos, Or.inl rfl⟩

private theorem exp_four_sub_pos : 0 < Real.exp 4 - Real.exp 1 :=
  sub_pos.2 (Real.exp_lt_exp.2 (by norm_num))

theorem expProfile_add_pos (hT : 0 < T) {r c : ℝ} (hr : 0 < r) (h : (r, c) ∈ lengthDomain T) :
    0 < expProfile r + c :=
  (mul_pos hT exp_four_sub_pos).trans (h.2.2.resolve_left hr.ne')

theorem lengthDomain_subset_rhoDomain (hT : 0 < T) : lengthDomain T ⊆ rhoDomain T := by
  rintro ⟨r, c⟩ h
  rcases h.1.eq_or_lt with h0 | h0
  · obtain rfl : (0 : ℝ) = r := h0
    exact zero_mem_rhoDomain hT c
  · exact mem_rhoDomain_of_nonneg hT h0 (expProfile_add_pos hT h0 h).le

/-- **Condition (2) of Definition 3.12**: for `r ∈ (0, 1)`, `(r, c)` lies in the domain if and only if `φ(r) + c = T φ(s)` for
some `s ∈ (0, 1/4)`, that is, `φ⁻¹((φ(r) + c)/T) ∈ (0, 1/4)`. -/
theorem mem_lengthDomain_iff_exists (hT : 0 < T) {r c : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (r, c) ∈ lengthDomain T ↔ ∃ s ∈ Ioo (0 : ℝ) (1 / 4), T * expProfile s = expProfile r + c := by
  constructor
  · intro h
    have h1 := lengthDomain_subset_rhoDomain hT h
    refine ⟨orbitRho T r c, ⟨orbitRho_pos hr h1, ?_⟩, orbitRho_spec hT hr h1⟩
    rw [orbitRho_lt_iff hT hr (by norm_num) h1, expProfile_quarter]
    exact h.2.2.resolve_left hr.ne'
  · rintro ⟨s, hs, h⟩
    refine ⟨hr.le, hr1, Or.inr ?_⟩
    simp only
    rw [← h, ← expProfile_quarter]
    exact mul_lt_mul_of_pos_left ((expProfile_lt_iff (by norm_num) hs.1).2 hs.2) hT

/-- On the domain, `ρ < 1/4`. -/
theorem orbitRho_lt_quarter (hT : 0 < T) {r c : ℝ} (h : (r, c) ∈ lengthDomain T) : orbitRho T r c < 1 / 4 := by
  rcases h.1.eq_or_lt with h0 | h0
  · obtain rfl : (0 : ℝ) = r := h0
    rw [orbitRho_zero]; norm_num
  · rw [orbitRho_lt_iff hT h0 (by norm_num) (lengthDomain_subset_rhoDomain hT h), expProfile_quarter]
    exact h.2.2.resolve_left h0.ne'

/-- The open set of `ℝ²` which cuts out the domain. -/
def lengthOpen (T : ℝ) : Set (ℝ × ℝ) := {p | p ∈ rhoDomain T ∧ orbitRho T p.1 p.2 < 1 / 4}

theorem isOpen_lengthOpen (T : ℝ) : IsOpen (lengthOpen T) :=
  (contDiffOn_orbitRho T).continuousOn.isOpen_inter_preimage (isOpen_rhoDomain T) isOpen_Iio

/-- **The domain is relatively open in `[0, 1) × ℝ`** (the first part of Notes II, Lemma 3.13). -/
theorem lengthDomain_eq (hT : 0 < T) : lengthDomain T = lengthOpen T ∩ {p | 0 ≤ p.1 ∧ p.1 < 1} := by
  ext ⟨r, c⟩
  constructor
  · exact fun h => ⟨⟨lengthDomain_subset_rhoDomain hT h, orbitRho_lt_quarter hT h⟩, h.1, h.2.1⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨h3, h4, ?_⟩
    rcases h3.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    · right
      rwa [orbitRho_lt_iff hT h0 (by norm_num) h1, expProfile_quarter] at h2

/-- **Smoothness on the whole domain**, boundary `r = 0` included. -/
theorem contDiffOn_orbitRho_lengthDomain (hT : 0 < T) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => orbitRho T p.1 p.2) (lengthDomain T) :=
  (contDiffOn_orbitRho T).mono (lengthDomain_subset_rhoDomain hT)

/-- The domain is not empty beyond `r = 0`: for every `c` all small `r > 0` belong to it. -/
theorem eventually_mem_lengthDomain (hT : 0 < T) (c : ℝ) : ∀ᶠ r in 𝓝[≥] (0 : ℝ), (r, c) ∈ lengthDomain T := by
  have h1 : ((0 : ℝ), c) ∈ lengthOpen T := ⟨zero_mem_rhoDomain hT c, by simp⟩
  have hc : ContinuousAt (fun r : ℝ => (r, c)) 0 := by fun_prop
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.eventually_mem ((isOpen_lengthOpen T).mem_nhds h1)),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with r h2 h3 h4
  rw [lengthDomain_eq hT]
  exact ⟨h2, h3, h4⟩

/-! ## 5. The complex gluing parameter (Lemma 3.18) -/

/-- **The gluing parameter** `a = ρ(r, c) e^{-2πiϑ}` (Notes II, Definition 3.17). -/
def orbitGluing (T r c ϑ : ℝ) : ℂ := (orbitRho T r c : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ϑ)

@[simp] theorem orbitGluing_zero (T c ϑ : ℝ) : orbitGluing T 0 c ϑ = 0 := by simp [orbitGluing]

theorem orbitGluing_add_one (T r c ϑ : ℝ) : orbitGluing T r c (ϑ + 1) = orbitGluing T r c ϑ := by
  have h : -2 * (Real.pi : ℂ) * Complex.I * ((ϑ + 1 : ℝ) : ℂ) =
      -2 * Real.pi * Complex.I * ϑ - 2 * Real.pi * Complex.I := by push_cast; ring
  rw [orbitGluing, h, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, ← orbitGluing]

/-- **Lemma 3.18, smoothness**: the gluing parameter is smooth in `(r, c, ϑ)` jointly, also at `r = 0`. -/
theorem contDiffOn_orbitGluing (T : ℝ) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => orbitGluing T p.1.1 p.1.2 p.2) (rhoDomain T ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => (orbitRho T p.1.1 p.1.2 : ℂ)) (rhoDomain T ×ˢ univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_orbitRho T).comp contDiff_fst.contDiffOn fun p hp => hp.1)
  have h2 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => Complex.exp (-2 * Real.pi * Complex.I * (p.2 : ℂ))) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp
  exact h1.mul h2.contDiffOn

theorem norm_orbitGluing {r c : ℝ} (hr : 0 ≤ r) (h : (r, c) ∈ rhoDomain T) (ϑ : ℝ) :
    ‖orbitGluing T r c ϑ‖ = orbitRho T r c := by
  have h2 : -2 * (Real.pi : ℂ) * Complex.I * (ϑ : ℂ) = ((-2 * Real.pi * ϑ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [orbitGluing, norm_mul, h2, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (orbitRho_nonneg hr h)]

theorem orbitGluing_eq_zero_iff {r c : ℝ} (h : (r, c) ∈ rhoDomain T) (ϑ : ℝ) :
    orbitGluing T r c ϑ = 0 ↔ r = 0 := by
  rw [orbitGluing, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), Complex.ofReal_eq_zero, orbitRho_eq_zero_iff h]

/-- On the domain of Definition 3.12, `|a| < 1/4`. -/
theorem norm_orbitGluing_lt (hT : 0 < T) {r c : ℝ} (h : (r, c) ∈ lengthDomain T) (ϑ : ℝ) :
    ‖orbitGluing T r c ϑ‖ < 1 / 4 := by
  rw [norm_orbitGluing h.1 (lengthDomain_subset_rhoDomain hT h)]
  exact orbitRho_lt_quarter hT h

/-- **The gluing length** `R = φ(|a|)` satisfies `T R = φ(r) + c`. -/
theorem mul_glLength_orbitGluing (hT : 0 < T) {r c : ℝ} (hr : 0 < r) (h : (r, c) ∈ rhoDomain T) (ϑ : ℝ) :
    T * glLength (orbitGluing T r c ϑ) = expProfile r + c := by
  rw [glLength, norm_orbitGluing hr.le h, orbitRho_spec hT hr h]

/-- **The twist** of the gluing parameter is `ϑ`, modulo `ℤ`. -/
theorem glTwist_orbitGluing {r c : ℝ} (hr : 0 < r) (h : (r, c) ∈ rhoDomain T) (ϑ : ℝ) :
    ∃ n : ℤ, glTwist (orbitGluing T r c ϑ) = ϑ + n := by
  have h1 := GWMemoir.Neck.glTwist_spec (orbitGluing T r c ϑ)
  rw [norm_orbitGluing hr.le h] at h1
  have h2 : (orbitRho T r c : ℂ) ≠ 0 := by exact_mod_cast (orbitRho_pos hr h).ne'
  have h3 := mul_left_cancel₀ h2 h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  refine ⟨n, ?_⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h4 : (2 * Real.pi * Complex.I) * (glTwist (orbitGluing T r c ϑ) : ℂ) =
      (2 * Real.pi * Complex.I) * (ϑ + n) := by linear_combination hn
  have h5 := mul_left_cancel₀ (by simp [hpi]) h4
  exact_mod_cast h5

end SFT
