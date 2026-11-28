import GWMemoir.ScSmoothHatTwoDeriv

/-!
# Theorem 2.50(2): the map `(a, ξ) ↦ π̂_a ξ` is sc¹

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, pp. 51–52.

This file constructs the derivative family of `π̂ : B_{1/2} ⊕ F → F`,
`D(a, ξ)(b, η) = π̂_a η + (∂_a π̂_a ξ) b` for `a ≠ 0` and `D(0, ξ)(b, η) = η`, and proves the
three conditions of Definition 1.1.15 (2021 p. 10) for it.  The result is
`memoir_theorem_2_50_two_sc1`: `π̂` is `IsSck 1`, with no hypothesis.

The proof.
* `glD`: the derivative of the gluing parameters `a ↦ (R, ϑ) = (φ(|a|), -arg(a)/2π)` at `a ≠ 0`
  (the twist through a local lift, `exists_twist_lift_deriv`), with `‖glD a‖ ≤ glBound a`.
* `tendsto_decay_glBound`: the loss factor `e^{2δ_m} e^{-(δ_{m+1}-δ_m)(R/2-1)}` beats
  `glBound a ~ e^{1/|a|}/|a|²` as `a → 0`, since `R = e^{1/|a|} - e`.
* `piHatDa`: `∂_a π̂_a ξ` for `ξ ∈ F_{m+1}`, into `F_m`; on representatives it is
  `repHatD ∘ glD` (`GWMemoir.ScSmoothHatTwoDeriv`).  `piHatDl` is the bounded linear map
  `ξ ↦ ∂_a π̂_a ξ`, set to `0` at `a = 0`, and `‖piHatDl m a‖ → 0` as `a → 0`.
* The product rule `hasFDerivAt_apply_prod` for `(a, ξ) ↦ T(a) ξ`, with `a ↦ T(a)` Lipschitz on
  `F_1 → F_0` near `a₀ ≠ 0` (mean value theorem), gives condition (2) for `a ≠ 0`.
* The tangent map on level `m` is `((a, ξ), (b, η)) ↦ (π̂_a ξ, π̂_a η + (∂_a π̂_a ξ) b)`; its
  continuity at `a = 0` is the decay above, and at `a ≠ 0` the density argument
  `continuousAt_apply_of_dense`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff
open Polyfold Polyfold.CylinderSobolev

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. The derivatives of the gluing parameters -/

/-- The derivative of `R = φ(|a|) = e^{1/|a|} - e` at `a ≠ 0`. -/
def glLengthD (a : ℂ) : ℂ →L[ℝ] ℝ :=
  (Real.exp ‖a‖⁻¹ * -(‖a‖ ^ 2)⁻¹) • fderiv ℝ (fun z : ℂ => ‖z‖) a

/-- The derivative `h ↦ -Im(h/a)/2π` of the twist `ϑ = -arg(a)/2π`. -/
def glTwistD (a : ℂ) : ℂ →L[ℝ] ℝ :=
  (-(2 * Real.pi)⁻¹) • (Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ a⁻¹))

/-- The derivative of `a ↦ (R, ϑ)`. -/
def glD (a : ℂ) : ℂ →L[ℝ] ℝ × ℝ := (glLengthD a).prod (glTwistD a)

/-- The bound `e^{1/|a|}/|a|² + 1/|a|` for `‖glD a‖`. -/
def glBound (a : ℂ) : ℝ := Real.exp ‖a‖⁻¹ * (‖a‖⁻¹) ^ 2 + ‖a‖⁻¹

lemma hasFDerivAt_norm_ne {a : ℂ} (h : a ≠ 0) :
    HasFDerivAt (fun z : ℂ => ‖z‖) (fderiv ℝ (fun z : ℂ => ‖z‖) a) a :=
  ((contDiffAt_norm ℝ h (n := 1)).differentiableAt one_ne_zero).hasFDerivAt

lemma hasFDerivAt_glLength {a : ℂ} (h : a ≠ 0) : HasFDerivAt glLength (glLengthD a) a := by
  have hinv := (hasDerivAt_inv (norm_ne_zero_iff.2 h)).comp_hasFDerivAt a (hasFDerivAt_norm_ne h)
  have hexp := (Real.hasDerivAt_exp _).comp_hasFDerivAt a hinv
  have := hexp.sub_const (Real.exp 1)
  exact this.congr_fderiv (by rw [smul_smul]; rfl)

lemma norm_fderiv_norm_le (a : ℂ) : ‖fderiv ℝ (fun z : ℂ => ‖z‖) a‖ ≤ 1 := by
  have := norm_fderiv_le_of_lipschitz ℝ (x₀ := a) (lipschitzWith_one_norm (E := ℂ))
  simpa using this

lemma norm_glLengthD_le (a : ℂ) : ‖glLengthD a‖ ≤ Real.exp ‖a‖⁻¹ * (‖a‖⁻¹) ^ 2 := by
  unfold glLengthD
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (by positivity : 0 ≤ (‖a‖ ^ 2)⁻¹), ← inv_pow]
  exact mul_le_of_le_one_right (by positivity) (norm_fderiv_norm_le a)

lemma norm_glTwistD_le (a : ℂ) : ‖glTwistD a‖ ≤ ‖a‖⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  have h1 := Complex.abs_im_le_norm (a⁻¹ * h)
  rw [norm_mul, norm_inv] at h1
  have h2 : |-(2 * Real.pi)⁻¹| ≤ 1 := by
    rw [abs_neg, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have e : glTwistD a h = -(2 * Real.pi)⁻¹ * (a⁻¹ * h).im := rfl
  rw [e, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc _ ≤ 1 * (‖a‖⁻¹ * ‖h‖) := mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma norm_glD_le (a : ℂ) : ‖glD a‖ ≤ glBound a := by
  unfold glD glBound
  rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  have h1 := norm_glLengthD_le a
  have h2 := norm_glTwistD_le a
  have h3 : 0 ≤ Real.exp ‖a‖⁻¹ * (‖a‖⁻¹) ^ 2 := by positivity
  have h4 : 0 ≤ ‖a‖⁻¹ := by positivity
  exact max_le (by linarith) (by linarith)

lemma continuousAt_glD {a₀ : ℂ} (h : a₀ ≠ 0) : ContinuousAt glD a₀ := by
  have hn : ContinuousAt (fun a : ℂ => ‖a‖⁻¹) a₀ :=
    continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 h)
  have hL : ContinuousAt glLengthD a₀ := by
    have hs : ContinuousAt (fun a : ℂ => Real.exp ‖a‖⁻¹ * -(‖a‖ ^ 2)⁻¹) a₀ :=
      hn.rexp.mul ((continuous_norm.continuousAt.pow 2).inv₀
        (pow_ne_zero 2 (norm_ne_zero_iff.2 h))).neg
    have hf : ContinuousAt (fderiv ℝ (fun z : ℂ => ‖z‖)) a₀ :=
      ((contDiffAt_norm ℝ h (n := 1)).fderiv_right (m := 0) (by norm_num)).continuousAt
    exact hs.smul hf
  have hT : ContinuousAt glTwistD a₀ := by
    have : ContinuousAt (fun a : ℂ => ContinuousLinearMap.mul ℝ ℂ a⁻¹) a₀ :=
      (ContinuousLinearMap.mul ℝ ℂ).continuous.continuousAt.comp (continuousAt_inv₀ h)
    have h2 : ContinuousAt (fun a : ℂ => Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ a⁻¹))
        a₀ := continuousAt_const.clm_comp this
    exact h2.const_smul (-(2 * Real.pi)⁻¹ : ℝ)
  exact continuousAt_clm_apply.2 fun y =>
    (hL.clm_apply continuousAt_const).prodMk (hT.clm_apply continuousAt_const)

lemma continuousAt_glBound {a₀ : ℂ} (h : a₀ ≠ 0) : ContinuousAt glBound a₀ := by
  have hn : ContinuousAt (fun a : ℂ => ‖a‖⁻¹) a₀ :=
    continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 h)
  exact (hn.rexp.mul (hn.pow 2)).add hn

lemma hasFDerivAt_arg_slit {a : ℂ} (hs : a ∈ Complex.slitPlane) :
    HasFDerivAt (fun z : ℂ => Complex.arg z)
      (Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ a⁻¹)) a := by
  have h1 := (Complex.hasStrictDerivAt_log hs).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h2 := Complex.imCLM.hasFDerivAt.comp a h1
  have e : (fun z : ℂ => Complex.arg z) = Complex.imCLM ∘ Complex.log :=
    funext fun z => (Complex.log_im z).symm
  rw [e]
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  simp [mul_comm]

lemma hasFDerivAt_glTwist {a : ℂ} (hs : a ∈ Complex.slitPlane) :
    HasFDerivAt glTwist (glTwistD a) a := by
  have := (hasFDerivAt_arg_slit hs).const_mul (-(2 * Real.pi)⁻¹)
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp only [glTwist]
  ring

lemma hasFDerivAt_twistNeg {a : ℂ} (hs : -a ∈ Complex.slitPlane) :
    HasFDerivAt (fun z : ℂ => -Complex.arg (-z) / (2 * Real.pi) + 1 / 2) (glTwistD a) a := by
  have h1 := (hasFDerivAt_arg_slit hs).comp (x := a) ((hasFDerivAt_id a).neg)
  have h2 := (h1.const_mul (-(2 * Real.pi)⁻¹)).add_const (1 / 2)
  refine (h2.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  · simp [glTwistD]
  · simp only [Function.comp]
    ring

/-- Near `a₀ ≠ 0` the twist agrees, up to integers, with a function differentiable near `a₀`
with derivative `glTwistD`. -/
lemma exists_twist_lift_deriv {a₀ : ℂ} (h : a₀ ≠ 0) :
    ∃ θ : ℂ → ℝ, (∀ a : ℂ, a ≠ 0 → ∃ k : ℤ, glTwist a = θ a + k) ∧
      ∀ᶠ a in 𝓝 a₀, HasFDerivAt θ (glTwistD a) a := by
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane h with hs | hs
  · refine ⟨glTwist, fun a _ => ⟨0, by simp⟩, ?_⟩
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hs] with a ha
    exact hasFDerivAt_glTwist ha
  · refine ⟨fun a => -Complex.arg (-a) / (2 * Real.pi) + 1 / 2, fun a ha => ?_, ?_⟩
    · have e := Complex.arg_neg_coe_angle ha
      rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at e
      obtain ⟨k, hk⟩ := e
      refine ⟨k, ?_⟩
      have hpi := Real.pi_pos
      simp only [glTwist]
      field_simp
      linarith
    · filter_upwards [(Complex.isOpen_slitPlane.preimage continuous_neg).mem_nhds hs] with a ha
      exact hasFDerivAt_twistNeg ha

/-! ## 2. The decay of the loss factor against `glBound` -/

lemma decay_profile_le {κ C t : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) (ht : 1 ≤ t) :
    C * Real.exp (-(κ * ((Real.exp t - Real.exp 1) / 2 - 1))) * (Real.exp t * t ^ 2 + t) ≤
      C * Real.exp (κ * Real.exp 1 / 2 + κ) * (16 / κ ^ 3) *
        ((κ / 2 * Real.exp t) ^ 3 * Real.exp (-(κ / 2 * Real.exp t))) := by
  have hts : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hs1 : 1 ≤ Real.exp t := by linarith
  have e1 : Real.exp (-(κ * ((Real.exp t - Real.exp 1) / 2 - 1))) =
      Real.exp (κ * Real.exp 1 / 2 + κ) * Real.exp (-(κ / 2 * Real.exp t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hB : Real.exp t * t ^ 2 + t ≤ 2 * Real.exp t ^ 3 := by
    have h1 : t ^ 2 ≤ Real.exp t ^ 2 := pow_le_pow_left₀ (by linarith) hts 2
    have h2 : Real.exp t * t ^ 2 ≤ Real.exp t * Real.exp t ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : Real.exp t ≤ Real.exp t ^ 3 := by
      have : 1 ≤ Real.exp t ^ 2 := one_le_pow₀ hs1
      nlinarith
    nlinarith
  have e2 : 2 * Real.exp t ^ 3 = (16 / κ ^ 3) * (κ / 2 * Real.exp t) ^ 3 := by
    field_simp; ring
  rw [e1]
  calc C * (Real.exp (κ * Real.exp 1 / 2 + κ) * Real.exp (-(κ / 2 * Real.exp t))) *
        (Real.exp t * t ^ 2 + t)
      ≤ C * (Real.exp (κ * Real.exp 1 / 2 + κ) * Real.exp (-(κ / 2 * Real.exp t))) *
        (2 * Real.exp t ^ 3) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by rw [e2]; ring

section Decay

variable (δ : ℕ → ℝ) (hmono : StrictMono δ) (m : ℕ)

include hmono in
lemma decayB_le_exp {R : ℝ} (hR : 2 ≤ R) : decayB δ m R ≤ Real.exp (2 * δ m) := by
  unfold decayB
  have hκ : 0 ≤ δ (m + 1) - δ m := sub_nonneg.2 (hmono.monotone (Nat.le_succ m))
  have : Real.exp (-((δ (m + 1) - δ m) * (R / 2 - 1))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ (by linarith)))
  exact mul_le_of_le_one_right (Real.exp_pos _).le this

include hmono in
/-- **The loss factor beats the parameter derivative**: `decayB(R) · glBound(a) → 0` as `a → 0`. -/
theorem tendsto_decay_glBound :
    Tendsto (fun a : ℂ => decayB δ m (glLength a) * glBound a) (𝓝[≠] 0) (𝓝 0) := by
  set κ := δ (m + 1) - δ m with hκdef
  have hκ : 0 < κ := sub_pos.2 (hmono (Nat.lt_succ_self m))
  set K := Real.exp (2 * δ m) * Real.exp (κ * Real.exp 1 / 2 + κ) * (16 / κ ^ 3)
  have hx : Tendsto (fun a : ℂ => κ / 2 * Real.exp ‖a‖⁻¹) (𝓝[≠] 0) atTop := by
    have h1 : Tendsto (fun a : ℂ => ‖a‖⁻¹) (𝓝[≠] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
    exact (Real.tendsto_exp_atTop.comp h1).const_mul_atTop (by positivity)
  have hf := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hx).const_mul K
  rw [mul_zero] at hf
  refine squeeze_zero' ?_ ?_ hf
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have : a ≠ 0 := ha
    exact mul_nonneg (decayB_pos δ m _).le (by unfold glBound; positivity)
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)] with a ha h1
    have ha0 : a ≠ 0 := ha
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have ht : 1 ≤ ‖a‖⁻¹ := (one_le_inv₀ (norm_pos_iff.2 ha0)).2 h1
    have := decay_profile_le hκ (Real.exp_pos (2 * δ m)).le ht
    unfold decayB glLength expProfile glBound
    simp only [Function.comp]
    exact this

end Decay

/-! ## 3. The parameter derivative `∂_a π̂_a` on the levels -/

section Term

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {d : ℝ}

lemma continuous_stH_apply {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (n : ℕ)
    (hd : 0 ≤ d) (x : H n hd) : Continuous fun c => stH hβ hF α γ n hd c x := by
  have h1 : Continuous fun c : ℝ × ℝ => shH (γ c).1 (γ c).2 x := by
    have := (continuous_shH_joint (k := n) (hd := hd)).comp
      (γ.continuous.prodMk (continuous_const (y := x)))
    exact this
  have h2 := (mulHL (fun s => F (βa β 0 s)) (multβ hβ 0 hF n)).continuous.comp h1
  have := (continuous_shH_joint (k := n) (hd := hd)).comp (α.continuous.prodMk h2)
  exact this

lemma continuous_dStH_apply {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) {n : ℕ}
    {hd : 0 ≤ d} (W : H (n + 1) hd) (e : ℝ × ℝ) :
    Continuous fun c => dStH hβ hF α γ c W e := by
  have h1 := continuous_stH_apply hβ hF α γ (n + 1) hd W
  have h2 := continuous_stH_apply hβ hF α γ n hd (dirH W (γ e))
  have h3 : Continuous fun c => dirH (stH hβ hF α γ (n + 1) hd c W) (α e) := by
    simp only [dirCLM_apply]
    exact ((continuous_const (y := (α e).1)).smul ((dsH n hd).continuous.comp h1)).add
      ((continuous_const (y := (α e).2)).smul ((dtH n hd).continuous.comp h1))
  exact (h3.add h2).neg

end Term

section Lvl

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β) (m : ℕ)

local notation "hdm" => δ_nonneg δ h0 hmono m
local notation "hdm1" => δ_nonneg δ h0 hmono (m + 1)
local notation "Fh" => scFHat ℓ δ h0 hmono

lemma continuous_repHatD (u v : H (ℓ + m + 1) hdm1) :
    Continuous (repHatD ℓ δ h0 hmono hβ m u v) := by
  refine continuous_clm_apply.2 fun e => ?_
  have h1 := continuous_dStH_apply hβ contDiff_A1f lA lB (inclW ℓ δ h0 hmono m u) e
  have h2 := continuous_dStH_apply hβ contDiff_A2f lA lC (inclW ℓ δ h0 hmono m v) e
  have h3 := continuous_dStH_apply hβ contDiff_B1f lD lB (inclW ℓ δ h0 hmono m u) e
  have h4 := continuous_dStH_apply hβ contDiff_B2f lD lC (inclW ℓ δ h0 hmono m v) e
  exact ((qPo ℓ δ h0 hmono m).continuous.comp (h1.add h2)).prodMk
    ((qNo ℓ δ h0 hmono m).continuous.comp (h3.add h4))

/-- On representatives, near `a ≠ 0`: `a' ↦ π̂_{a'} ξ` has derivative `repHatD ∘ glD`. -/
theorem hasFDerivAt_piHatT_rep {θ : ℂ → ℝ}
    (hθk : ∀ a : ℂ, a ≠ 0 → ∃ k : ℤ, glTwist a = θ a + k)
    {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (hθ : HasFDerivAt θ (glTwistD a) a)
    (u v : H (ℓ + m + 1) hdm1) :
    HasFDerivAt (fun a' => piHatT ℓ δ h0 hmono hβ m a'
        ((Fh).incl m (qPo ℓ δ h0 hmono (m + 1) u, qNo ℓ δ h0 hmono (m + 1) v)))
      ((repHatD ℓ δ h0 hmono hβ m u v (glLength a, θ a)).comp (glD a)) a := by
  have hev : ∀ᶠ a' in 𝓝 a, a' ≠ 0 ∧ ‖a'‖ < 1 / 2 :=
    (isOpen_ne.and (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨ha, ha'⟩
  have h1 := (hasFDerivAt_repHat ℓ δ h0 hmono hβ m u v (glLength a, θ a)).comp a
    ((hasFDerivAt_glLength ha).prodMk hθ)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hev] with a' h
  obtain ⟨k, hk⟩ := hθk a' h.1
  simp only [piHatT, dif_pos h, Function.comp]
  rw [← repHat_int ℓ δ h0 hmono hβ m _ _ k, ← hk]
  exact piHatLvl_rep ℓ δ h0 hmono hβ m _ _ _ _

/-- `∂_a π̂_a ξ` for `ξ ∈ F_{m+1}`, into `F_m`. -/
def piHatDa (a : ℂ) (ξ : (Fh) (m + 1)) : ℂ →L[ℝ] (Fh) m :=
  fderiv ℝ (fun a' => piHatT ℓ δ h0 hmono hβ m a' ((Fh).incl m ξ)) a

lemma exists_repsHat (ξ : (Fh) (m + 1)) : ∃ u v : H (ℓ + m + 1) hdm1,
    ξ = (qPo ℓ δ h0 hmono (m + 1) u, qNo ℓ δ h0 hmono (m + 1) v) := by
  obtain ⟨p, q⟩ := ξ
  obtain ⟨u, rfl⟩ : ∃ u, qPo ℓ δ h0 hmono (m + 1) u = p := Submodule.mkQ_surjective _ p
  obtain ⟨v, rfl⟩ : ∃ v, qNo ℓ δ h0 hmono (m + 1) v = q := Submodule.mkQ_surjective _ q
  exact ⟨u, v, rfl⟩

theorem hasFDerivAt_piHatDa {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (ξ : (Fh) (m + 1)) :
    HasFDerivAt (fun a' => piHatT ℓ δ h0 hmono hβ m a' ((Fh).incl m ξ))
      (piHatDa ℓ δ h0 hmono hβ m a ξ) a := by
  obtain ⟨u, v, rfl⟩ := exists_repsHat ℓ δ h0 hmono m ξ
  obtain ⟨θ, hθk, hθ⟩ := exists_twist_lift_deriv ha
  exact (hasFDerivAt_piHatT_rep ℓ δ h0 hmono hβ m hθk ha ha' hθ.self_of_nhds u v
    ).differentiableAt.hasFDerivAt

theorem piHatDa_eq {θ : ℂ → ℝ} (hθk : ∀ a : ℂ, a ≠ 0 → ∃ k : ℤ, glTwist a = θ a + k)
    {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (hθ : HasFDerivAt θ (glTwistD a) a)
    (u v : H (ℓ + m + 1) hdm1) :
    piHatDa ℓ δ h0 hmono hβ m a (qPo ℓ δ h0 hmono (m + 1) u, qNo ℓ δ h0 hmono (m + 1) v) =
      (repHatD ℓ δ h0 hmono hβ m u v (glLength a, θ a)).comp (glD a) :=
  (hasFDerivAt_piHatDa ℓ δ h0 hmono hβ m ha ha' _).unique
    (hasFDerivAt_piHatT_rep ℓ δ h0 hmono hβ m hθk ha ha' hθ u v)

lemma piHatDa_add {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (ξ ξ' : (Fh) (m + 1)) :
    piHatDa ℓ δ h0 hmono hβ m a (ξ + ξ') =
      piHatDa ℓ δ h0 hmono hβ m a ξ + piHatDa ℓ δ h0 hmono hβ m a ξ' :=
  (hasFDerivAt_piHatDa ℓ δ h0 hmono hβ m ha ha' (ξ + ξ')).unique
    (((hasFDerivAt_piHatDa ℓ δ h0 hmono hβ m ha ha' ξ).add
      (hasFDerivAt_piHatDa ℓ δ h0 hmono hβ m ha ha' ξ')).congr_of_eventuallyEq
      (Eventually.of_forall fun a' => by simp only [map_add, Pi.add_apply]))

lemma piHatDa_smul {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (c : ℝ) (ξ : (Fh) (m + 1)) :
    piHatDa ℓ δ h0 hmono hβ m a (c • ξ) = c • piHatDa ℓ δ h0 hmono hβ m a ξ :=
  (hasFDerivAt_piHatDa ℓ δ h0 hmono hβ m ha ha' (c • ξ)).unique
    (((hasFDerivAt_piHatDa ℓ δ h0 hmono hβ m ha ha' ξ).const_smul c).congr_of_eventuallyEq
      (Eventually.of_forall fun a' => by simp only [map_smul, Pi.smul_apply]))

lemma glBound_nonneg (a : ℂ) : 0 ≤ glBound a := by unfold glBound; positivity

/-- `‖∂_a π̂_a ξ‖_{F_m} ≤ A e^{2δ_m} e^{-(δ_{m+1}-δ_m)(R/2-1)} glBound(a) ‖ξ‖_{F_{m+1}}`. -/
theorem norm_piHatDa_le : ∃ A, 0 ≤ A ∧ ∀ a : ℂ, a ≠ 0 → ‖a‖ < 1 / 2 → ∀ ξ : (Fh) (m + 1),
    ‖piHatDa ℓ δ h0 hmono hβ m a ξ‖ ≤ A * (decayB δ m (glLength a) * glBound a) * ‖ξ‖ := by
  obtain ⟨A, hA, hb⟩ := norm_repHatD_le ℓ δ h0 hmono hβ m
  refine ⟨2 * A, by positivity, fun a ha ha' ξ => ?_⟩
  have hR := two_le_glLength ha ha'
  have hB0 := decayB_pos δ m (glLength a)
  have hG := glBound_nonneg a
  obtain ⟨θ, hθk, hθ⟩ := exists_twist_lift_deriv ha
  obtain ⟨p, q⟩ := ξ
  set M := A * decayB δ m (glLength a) * glBound a with hMdef
  have hM : 0 ≤ M := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η := ε / (2 * (M + 1)) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨u, hu, hu'⟩ := Submodule.Quotient.norm_mk_lt p hη
  obtain ⟨v, hv, hv'⟩ := Submodule.Quotient.norm_mk_lt q hη
  have hn : ‖((p, q) : (Fh) (m + 1))‖ = max ‖p‖ ‖q‖ := rfl
  have hpq : ‖p‖ + ‖q‖ ≤ 2 * ‖((p, q) : (Fh) (m + 1))‖ := by
    rw [hn]; linarith [le_max_left ‖p‖ ‖q‖, le_max_right ‖p‖ ‖q‖]
  have e : ((qPo ℓ δ h0 hmono (m + 1) u, qNo ℓ δ h0 hmono (m + 1) v) : (Fh) (m + 1)) = (p, q) :=
    Prod.ext hu hv
  have key : piHatDa ℓ δ h0 hmono hβ m a (p, q) =
      (repHatD ℓ δ h0 hmono hβ m u v (glLength a, θ a)).comp (glD a) := by
    rw [← e]; exact piHatDa_eq ℓ δ h0 hmono hβ m hθk ha ha' hθ.self_of_nhds u v
  rw [key]
  have h1 := hb (glLength a, θ a) hR u v
  have h2 := norm_glD_le a
  have h3 := ContinuousLinearMap.opNorm_comp_le
    (repHatD ℓ δ h0 hmono hβ m u v (glLength a, θ a)) (glD a)
  have h2η : M * (2 * η) ≤ ε := by
    have e2 : M * (2 * η) = ε * (M / (M + 1)) := by
      simp only [η]; field_simp
    rw [e2]
    have : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    nlinarith
  have hu'' : ‖(u : H (ℓ + (m + 1)) hdm1)‖ < ‖p‖ + η := hu'
  have hv'' : ‖(v : H (ℓ + (m + 1)) hdm1)‖ < ‖q‖ + η := hv'
  have huv : ‖(u : H (ℓ + (m + 1)) hdm1)‖ + ‖(v : H (ℓ + (m + 1)) hdm1)‖ ≤
      2 * ‖((p, q) : (Fh) (m + 1))‖ + 2 * η := by linarith
  calc _ ≤ _ := h3
    _ ≤ A * decayB δ m (glLength a) * (‖u‖ + ‖v‖) * glBound a :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = M * (‖u‖ + ‖v‖) := by rw [hMdef]; ring
    _ ≤ M * (2 * ‖((p, q) : (Fh) (m + 1))‖ + 2 * η) := mul_le_mul_of_nonneg_left huv hM
    _ = 2 * A * (decayB δ m (glLength a) * glBound a) * ‖((p, q) : (Fh) (m + 1))‖ +
          M * (2 * η) := by rw [hMdef]; ring
    _ ≤ _ := add_le_add_right h2η _

lemma piHatDa_bound {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) :
    ∃ C, ∀ ξ, ‖piHatDa ℓ δ h0 hmono hβ m a ξ‖ ≤ C * ‖ξ‖ := by
  obtain ⟨A, -, hA⟩ := norm_piHatDa_le ℓ δ h0 hmono hβ m
  exact ⟨_, hA a ha ha'⟩

/-- **The parameter derivative** `ξ ↦ ∂_a π̂_a ξ`, a bounded linear map `F_{m+1} → L(ℂ, F_m)`,
set to `0` for `a = 0` (and for `|a| ≥ 1/2`). -/
def piHatDl (a : ℂ) : (Fh) (m + 1) →L[ℝ] (ℂ →L[ℝ] (Fh) m) :=
  if h : a ≠ 0 ∧ ‖a‖ < 1 / 2 then
    LinearMap.mkContinuousOfExistsBound
      { toFun := piHatDa ℓ δ h0 hmono hβ m a
        map_add' := piHatDa_add ℓ δ h0 hmono hβ m h.1 h.2
        map_smul' := piHatDa_smul ℓ δ h0 hmono hβ m h.1 h.2 }
      (piHatDa_bound ℓ δ h0 hmono hβ m h.1 h.2)
  else 0

lemma piHatDl_apply {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (ξ : (Fh) (m + 1)) :
    piHatDl ℓ δ h0 hmono hβ m a ξ = piHatDa ℓ δ h0 hmono hβ m a ξ := by
  simp only [piHatDl, dif_pos (And.intro ha ha')]
  rfl

lemma piHatDl_of_not {a : ℂ} (h : ¬ (a ≠ 0 ∧ ‖a‖ < 1 / 2)) : piHatDl ℓ δ h0 hmono hβ m a = 0 := by
  simp only [piHatDl, dif_neg h]

theorem norm_piHatDl_le : ∃ A, 0 ≤ A ∧ ∀ a : ℂ, a ≠ 0 → ‖a‖ < 1 / 2 →
    ‖piHatDl ℓ δ h0 hmono hβ m a‖ ≤ A * (decayB δ m (glLength a) * glBound a) := by
  obtain ⟨A, hA, h⟩ := norm_piHatDa_le ℓ δ h0 hmono hβ m
  refine ⟨A, hA, fun a ha ha' => ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hA (mul_nonneg (decayB_pos δ m _).le (glBound_nonneg a))) fun ξ => ?_⟩
  rw [piHatDl_apply ℓ δ h0 hmono hβ m ha ha']
  exact h a ha ha' ξ

include hmono in
/-- `∂_a π̂_a → 0` in norm as `a → 0`. -/
theorem continuousAt_piHatDl_zero : ContinuousAt (piHatDl ℓ δ h0 hmono hβ m) 0 := by
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt,
    piHatDl_of_not ℓ δ h0 hmono hβ m (by simp)]
  obtain ⟨A, hA, h⟩ := norm_piHatDl_le ℓ δ h0 hmono hβ m
  have ht := (tendsto_decay_glBound δ hmono m).const_mul A
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with a ha h1
  rw [Metric.mem_ball, dist_zero_right] at h1
  exact h a ha h1

lemma toBase_piHatT (a : ℂ) (x : (Fh) m) :
    (Fh).toBase m (piHatT ℓ δ h0 hmono hβ m a x) =
      piHatT ℓ δ h0 hmono hβ 0 a ((Fh).toBase m x) := by
  unfold piHatT
  split_ifs with h
  · exact toBase_piHatLvl ℓ δ h0 hmono hβ _ _ m x
  · rfl

lemma shift_toBase_piHatT (a : ℂ) (ξ : (Fh) (m + 1)) :
    (Fh).shift.toBase m (piHatT ℓ δ h0 hmono hβ (m + 1) a ξ) =
      piHatT ℓ δ h0 hmono hβ 1 a ((Fh).shift.toBase m ξ) := by
  apply (Fh).toBase_injective 1
  rw [← ScBanach.shift_toBase, toBase_piHatT, toBase_piHatT ℓ δ h0 hmono hβ 1,
    ← ScBanach.shift_toBase]

lemma toBase_piHatDl (a : ℂ) (ξ : (Fh) (m + 1)) (b : ℂ) :
    (Fh).toBase m (piHatDl ℓ δ h0 hmono hβ m a ξ b) =
      piHatDl ℓ δ h0 hmono hβ 0 a ((Fh).shift.toBase m ξ) b := by
  by_cases h : a ≠ 0 ∧ ‖a‖ < 1 / 2
  · rw [piHatDl_apply ℓ δ h0 hmono hβ m h.1 h.2, piHatDl_apply ℓ δ h0 hmono hβ 0 h.1 h.2]
    have h1 := ((Fh).toBase m).hasFDerivAt.comp a (hasFDerivAt_piHatDa ℓ δ h0 hmono hβ m h.1 h.2 ξ)
    have e : ((Fh).toBase m) ∘ (fun a' => piHatT ℓ δ h0 hmono hβ m a' ((Fh).incl m ξ)) =
        fun a' => piHatT ℓ δ h0 hmono hβ 0 a' ((Fh).incl 0 ((Fh).shift.toBase m ξ)) := by
      funext a'
      rw [Function.comp_apply, toBase_piHatT, ← ScScale.toBase_succ, ScBanach.shift_toBase]
      rfl
    rw [e] at h1
    rw [(hasFDerivAt_piHatDa ℓ δ h0 hmono hβ 0 h.1 h.2 _).unique h1]
    rfl
  · rw [piHatDl_of_not ℓ δ h0 hmono hβ m h, piHatDl_of_not ℓ δ h0 hmono hβ 0 h]
    simp

end Lvl

/-! ## 4. The product rule for `(a, ξ) ↦ T(a) ξ` -/

/-- If `a ↦ T(a) ξ₀` is differentiable at `a₀` and `a ↦ T(a)` is Lipschitz near `a₀` in operator
norm, then `(a, ξ) ↦ T(a) ξ` is differentiable at `(a₀, ξ₀)`. -/
theorem hasFDerivAt_apply_prod {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T : ℂ → X →L[ℝ] Z) {a₀ : ℂ} {ξ₀ : X}
    {L : ℂ →L[ℝ] Z} (hL : HasFDerivAt (fun a => T a ξ₀) L a₀) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ᶠ a in 𝓝 a₀, ∀ η, ‖T a η - T a₀ η‖ ≤ K * ‖a - a₀‖ * ‖η‖) :
    HasFDerivAt (fun y : ℂ × X => T y.1 y.2)
      (L.comp (ContinuousLinearMap.fst ℝ ℂ X) + (T a₀).comp (ContinuousLinearMap.snd ℝ ℂ X))
      (a₀, ξ₀) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have e : ∀ h : ℂ × X, (T (h.1 + a₀) ξ₀ - T a₀ ξ₀ - L h.1) + (T (h.1 + a₀) h.2 - T a₀ h.2) =
      T ((a₀, ξ₀) + h).1 ((a₀, ξ₀) + h).2 - T (a₀, ξ₀).1 (a₀, ξ₀).2 -
        (L.comp (ContinuousLinearMap.fst ℝ ℂ X) +
          (T a₀).comp (ContinuousLinearMap.snd ℝ ℂ X)) h := by
    intro h
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [add_comm h.1 a₀]
    abel
  refine (Asymptotics.IsLittleO.add ?_ ?_).congr_left e
  · have h1 := hasFDerivAt_iff_isLittleO_nhds_zero.1 hL
    have ht : Tendsto (fun h : ℂ × X => h.1) (𝓝 0) (𝓝 0) := by
      have := (continuous_fst (X := ℂ) (Y := X)).tendsto 0
      simpa using this
    have h2 := h1.comp_tendsto ht
    have hO : (fun h : ℂ × X => h.1) =O[𝓝 0] fun h => h :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h => by
        rw [one_mul]; exact norm_fst_le h)
    refine (h2.trans_isBigO hO).congr_left fun h => ?_
    simp only [Function.comp, add_comm a₀ h.1]
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    have ht2 : Tendsto (fun h : ℂ × X => h.1 + a₀) (𝓝 0) (𝓝 a₀) := by
      have := ((continuous_fst (X := ℂ) (Y := X)).add (continuous_const (y := a₀))).tendsto 0
      rw [Pi.add_apply, Prod.fst_zero, zero_add] at this
      exact this
    filter_upwards [ht2.eventually hK, Metric.ball_mem_nhds (0 : ℂ × X)
      (by positivity : 0 < c / (K + 1))] with h hh hb
    rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ (by positivity)] at hb
    have h1 := hh h.2
    rw [add_sub_cancel_right] at h1
    have a1 : K * ‖h.1‖ * ‖h.2‖ ≤ K * ‖h‖ * ‖h‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (norm_fst_le h) hK0) (norm_snd_le h) (norm_nonneg _)
        (by positivity)
    have a2 : K * ‖h‖ * ‖h‖ ≤ c * ‖h‖ :=
      mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg h]) (norm_nonneg h)
    linarith

/-! ## 5. The derivative family and Theorem 2.50(2), the sc¹ step -/

section Sc1

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "Fh" => scFHat ℓ δ h0 hmono
local notation "Eh" => ScBanach.prod (ScBanach.const ℂ) (scFHat ℓ δ h0 hmono)

/-- **The derivative family** of `π̂`: `D(a, ξ)(b, η) = π̂_a η + (∂_a π̂_a ξ) b`, and
`D(0, ξ)(b, η) = η`. -/
def piHatDer (x : (Eh) 1) : (Eh) 0 →L[ℝ] (Fh) 0 :=
  (piHatT ℓ δ h0 hmono hβ 0 x.1).comp (ContinuousLinearMap.snd ℝ ℂ ((Fh) 0)) +
    (piHatDl ℓ δ h0 hmono hβ 0 x.1 x.2).comp (ContinuousLinearMap.fst ℝ ℂ ((Fh) 0))

lemma piHatT_zero (m : ℕ) : piHatT ℓ δ h0 hmono hβ m 0 = ContinuousLinearMap.id ℝ _ := by
  unfold piHatT
  rw [dif_neg (by simp)]

/-- Condition (2) at `a = 0`: `D(0, ξ) = (b, η) ↦ η`. -/
theorem isHatDerivFamily_piHatDer :
    IsHatDerivFamily ℓ δ h0 hmono (piHatDer ℓ δ h0 hmono hβ) := by
  intro ξ
  have h2 : piHatDl ℓ δ h0 hmono hβ 0 (0 : ℂ) = 0 := piHatDl_of_not ℓ δ h0 hmono hβ 0 (by simp)
  simp only [piHatDer, piHatT_zero, h2, zero_apply,
    ContinuousLinearMap.zero_comp, add_zero, ContinuousLinearMap.id_comp]

/-- **Condition (2) for `a ≠ 0`**: `π̂ ∘ ι₁` has the derivative `D(a, ξ) ∘ ι₁` at `(a, ξ)`. -/
theorem hatDerivOffZero_piHatDer :
    HatDerivOffZero ℓ δ h0 hmono hβ (piHatDer ℓ δ h0 hmono hβ) := by
  rintro ⟨a₀, ξ₀⟩ hx ha₀
  have ha : ‖a₀‖ < 1 / 2 := by
    have := hx
    rw [ScBanach.mem_lvlSet, ScBanach.prod_toBase, ScBanach.const_toBase] at this
    exact this
  change a₀ ≠ 0 at ha₀
  set T : ℂ → (Fh) 1 →L[ℝ] (Fh) 0 := fun a => (piHatT ℓ δ h0 hmono hβ 0 a).comp ((Fh).incl 0)
    with hTdef
  have ef : (piHatSc ℓ δ h0 hmono hβ ∘ (Eh).toBase 1) = fun y : ℂ × (Fh) 1 => T y.1 y.2 := by
    funext y
    rw [Function.comp_apply, piHatSc_toBase, toBase_piHatT]
    rfl
  obtain ⟨A, hA, hDl⟩ := norm_piHatDl_le ℓ δ h0 hmono hβ 0
  set M := A * (Real.exp (2 * δ 0) * (glBound a₀ + 1)) with hMdef
  have hM : 0 ≤ M := mul_nonneg hA (mul_nonneg (Real.exp_pos _).le
    (by linarith [glBound_nonneg a₀]))
  have hg1 : ∀ᶠ a in 𝓝 a₀, a ≠ 0 ∧ ‖a‖ < 1 / 2 :=
    (isOpen_ne.and (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨ha₀, ha⟩
  have hgood : ∀ᶠ a in 𝓝 a₀, (a ≠ 0 ∧ ‖a‖ < 1 / 2) ∧ glBound a < glBound a₀ + 1 :=
    hg1.and ((continuousAt_glBound ha₀).eventually (Iio_mem_nhds (lt_add_one _)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hgood
  have hbd : ∀ a ∈ Metric.ball a₀ r, ‖piHatDl ℓ δ h0 hmono hβ 0 a‖ ≤ M := by
    intro a h
    obtain ⟨⟨h1, h2⟩, h3⟩ := hball h
    refine (hDl a h1 h2).trans (mul_le_mul_of_nonneg_left ?_ hA)
    exact mul_le_mul (decayB_le_exp δ hmono 0 (two_le_glLength h1 h2)) h3.le
      (glBound_nonneg a) (Real.exp_pos _).le
  have hK : ∀ᶠ a in 𝓝 a₀, ∀ η, ‖T a η - T a₀ η‖ ≤ M * ‖a - a₀‖ * ‖η‖ := by
    filter_upwards [Metric.ball_mem_nhds a₀ hr] with a ha' η
    have hd : ∀ a' ∈ Metric.ball a₀ r, HasFDerivWithinAt (fun a => T a η)
        (piHatDl ℓ δ h0 hmono hβ 0 a' η) (Metric.ball a₀ r) a' := by
      intro a' h'
      obtain ⟨⟨h1, h2⟩, -⟩ := hball h'
      rw [piHatDl_apply ℓ δ h0 hmono hβ 0 h1 h2]
      exact (hasFDerivAt_piHatDa ℓ δ h0 hmono hβ 0 h1 h2 η).hasFDerivWithinAt
    have hb : ∀ a' ∈ Metric.ball a₀ r, ‖piHatDl ℓ δ h0 hmono hβ 0 a' η‖ ≤ M * ‖η‖ :=
      fun a' h' => ((piHatDl ℓ δ h0 hmono hβ 0 a').le_opNorm η).trans
        (mul_le_mul_of_nonneg_right (hbd a' h') (norm_nonneg _))
    have := (convex_ball a₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb
      (Metric.mem_ball_self hr) ha'
    calc _ ≤ M * ‖η‖ * ‖a - a₀‖ := this
      _ = _ := by ring
  have hL := hasFDerivAt_piHatDa ℓ δ h0 hmono hβ 0 ha₀ ha ξ₀
  have key := hasFDerivAt_apply_prod T hL hM hK
  rw [ef]
  refine (key.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)).hasFDerivWithinAt
  obtain ⟨b, η⟩ := y
  rw [ContinuousLinearMap.comp_apply, ScBanach.prod_toBase, ScBanach.const_toBase]
  simp only [piHatDer, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hTdef,
    piHatDl_apply ℓ δ h0 hmono hβ 0 ha₀ ha]
  rw [add_comm]
  rfl

lemma eh_shift_toBase (m : ℕ) (x : (Eh) (m + 1)) :
    (Eh).shift.toBase m x = ((x.1, (Fh).shift.toBase m x.2) : (Eh) 1) := by
  apply (Eh).toBase_injective 1
  rw [← ScBanach.shift_toBase, ScBanach.prod_toBase, ScBanach.prod_toBase,
    ScBanach.const_toBase, ScBanach.const_toBase, ← ScBanach.shift_toBase]

/-- The tangent map of `π̂` on level `m`:
`((a, ξ), (b, η)) ↦ (π̂_a ξ, π̂_a η + (∂_a π̂_a ξ) b)`. -/
def piHatTan (m : ℕ) (p : (Eh).tangent m) : (Fh).tangent m :=
  (piHatT ℓ δ h0 hmono hβ (m + 1) p.1.1 p.1.2,
    piHatT ℓ δ h0 hmono hβ m p.1.1 p.2.2 + piHatDl ℓ δ h0 hmono hβ m p.1.1 p.1.2 p.2.1)

lemma toBase_piHatTan (m : ℕ) (p : (Eh).tangent m) :
    (Fh).tangent.toBase m (piHatTan ℓ δ h0 hmono hβ m p) =
      tangentMapWith (piHatSc ℓ δ h0 hmono hβ) (piHatDer ℓ δ h0 hmono hβ)
        ((Eh).tangent.toBase m p) := by
  rw [ScBanach.tangent_toBase, ScBanach.tangent_toBase, eh_shift_toBase, ScBanach.prod_toBase,
    ScBanach.const_toBase]
  unfold tangentMapWith piHatTan
  refine Prod.ext ?_ ?_
  · simp only
    rw [shift_toBase_piHatT]
    exact (levelMap_eq_of_toBase_eq (piHatSc_toBase ℓ δ h0 hmono hβ 1
      ((p.1.1, (Fh).shift.toBase m p.1.2) : (Eh) 1)).symm).symm
  · simp only [piHatDer, map_add, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', toBase_piHatT, toBase_piHatDl]

include hmono in
/-- Joint continuity of `(a, ξ) ↦ ∂_a π̂_a ξ` on `B_{1/2} × F_{m+1}`, into `L(ℂ, F_m)`. -/
theorem continuousAt_piHatDl (m : ℕ) {a₀ : ℂ} (ha : ‖a₀‖ < 1 / 2) (ξ₀ : (Fh) (m + 1)) :
    ContinuousAt (fun q : ℂ × (Fh) (m + 1) => piHatDl ℓ δ h0 hmono hβ m q.1 q.2) (a₀, ξ₀) := by
  by_cases h : a₀ = 0
  · subst h
    have h1 : ContinuousAt (fun q : ℂ × (Fh) (m + 1) => piHatDl ℓ δ h0 hmono hβ m q.1) (0, ξ₀) :=
      (continuousAt_piHatDl_zero ℓ δ h0 hmono hβ m).comp
        (f := fun q : ℂ × (Fh) (m + 1) => q.1) (x := (0, ξ₀)) continuousAt_fst
    exact h1.clm_apply continuousAt_snd
  · obtain ⟨A, hA, hDl⟩ := norm_piHatDl_le ℓ δ h0 hmono hβ m
    have hg1 : ∀ᶠ a in 𝓝 a₀, a ≠ 0 ∧ ‖a‖ < 1 / 2 :=
      (isOpen_ne.and (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨h, ha⟩
    have hgood : ∀ᶠ a in 𝓝 a₀, (a ≠ 0 ∧ ‖a‖ < 1 / 2) ∧ glBound a < glBound a₀ + 1 :=
      hg1.and ((continuousAt_glBound h).eventually (Iio_mem_nhds (lt_add_one _)))
    refine continuousAt_apply_of_dense (piHatDl ℓ δ h0 hmono hβ m)
      (C := A * (Real.exp (2 * δ m) * (glBound a₀ + 1))) ?_ dense_univ (fun ξ _ => ?_) ξ₀
    · filter_upwards [hgood] with a ha'
      obtain ⟨⟨h1, h2⟩, h3⟩ := ha'
      refine (hDl a h1 h2).trans (mul_le_mul_of_nonneg_left ?_ hA)
      exact mul_le_mul (decayB_le_exp δ hmono m (two_le_glLength h1 h2)) h3.le
        (glBound_nonneg a) (Real.exp_pos _).le
    · obtain ⟨u, v, rfl⟩ := exists_repsHat ℓ δ h0 hmono m ξ
      obtain ⟨θ, hθk, hθ⟩ := exists_twist_lift_deriv h
      have e : (fun a => piHatDl ℓ δ h0 hmono hβ m a
            (qPo ℓ δ h0 hmono (m + 1) u, qNo ℓ δ h0 hmono (m + 1) v)) =ᶠ[𝓝 a₀]
          fun a => (repHatD ℓ δ h0 hmono hβ m u v (glLength a, θ a)).comp (glD a) := by
        filter_upwards [hgood, hθ] with a ha' hθa
        obtain ⟨⟨h1, h2⟩, -⟩ := ha'
        exact (piHatDl_apply ℓ δ h0 hmono hβ m h1 h2 _).trans
          (piHatDa_eq ℓ δ h0 hmono hβ m hθk h1 h2 hθa u v)
      refine ContinuousAt.congr ?_ e.symm
      have hc : ContinuousAt (fun a => (glLength a, θ a)) a₀ :=
        (continuousAt_glLength h).prodMk hθ.self_of_nhds.continuousAt
      exact ((continuous_repHatD ℓ δ h0 hmono hβ m u v).continuousAt.comp hc).clm_comp
        (continuousAt_glD h)

include hmono in
/-- **Condition (3)**: the tangent map `Tπ̂` is sc⁰ on `TU`. -/
theorem hatTangentSc0_piHatDer : HatTangentSc0 ℓ δ h0 hmono hβ (piHatDer ℓ δ h0 hmono hβ) where
  mem_range m p _ := ⟨piHatTan ℓ δ h0 hmono hβ m p, toBase_piHatTan ℓ δ h0 hmono hβ m p⟩
  continuousOn m := by
    refine ContinuousOn.congr (f := piHatTan ℓ δ h0 hmono hβ m) (fun p hp => ?_)
      (fun p _ => levelMap_eq_of_toBase_eq (toBase_piHatTan ℓ δ h0 hmono hβ m p))
    have ha : ‖p.1.1‖ < 1 / 2 := by
      have := (ScBanach.mem_lvlSet_tangentSet _).1 hp
      rw [ScBanach.mem_lvlSet, ScBanach.prod_toBase, ScBanach.const_toBase] at this
      exact this
    have c1 : ContinuousAt (fun p : (Eh).tangent m =>
        piHatT ℓ δ h0 hmono hβ (m + 1) p.1.1 p.1.2) p := by
      exact (continuousAt_piHatT ℓ δ h0 hmono hβ (m + 1) ha p.1.2).comp
        (f := fun p : (Eh).tangent m => p.1) (x := p) continuousAt_fst
    have c2 : ContinuousAt (fun p : (Eh).tangent m =>
        piHatT ℓ δ h0 hmono hβ m p.1.1 p.2.2) p := by
      have hf : ContinuousAt (fun p : (Eh).tangent m => ((p.1.1, p.2.2) : ℂ × (Fh) m)) p :=
        continuousAt_fst.fst.prodMk continuousAt_snd.snd
      exact (continuousAt_piHatT ℓ δ h0 hmono hβ m ha p.2.2).comp
        (f := fun p : (Eh).tangent m => ((p.1.1, p.2.2) : ℂ × (Fh) m)) (x := p) hf
    have c3 : ContinuousAt (fun p : (Eh).tangent m =>
        piHatDl ℓ δ h0 hmono hβ m p.1.1 p.1.2 p.2.1) p := by
      have h1 := (continuousAt_piHatDl ℓ δ h0 hmono hβ m ha p.1.2).comp
        (f := fun p : (Eh).tangent m => p.1) (x := p) continuousAt_fst
      have h2 : ContinuousAt (fun p : (Eh).tangent m => p.2.1) p :=
        continuousAt_snd.fst
      exact h1.clm_apply h2
    exact (c1.prodMk (c2.add c3)).continuousWithinAt

include hmono in
/-- **Theorem 2.50(2), the sc¹ step** (Memoir p. 52), for every offset `ℓ`: `π̂` satisfies
Definition 1.1.15 (2021 p. 10) on `B_{1/2} ⊕ F` with the derivative family `piHatDer`. -/
theorem isSc1_piHatSc :
    IsSc1With {p : (Eh) 0 | ‖p.1‖ < 1 / 2} (piHatSc ℓ δ h0 hmono hβ)
      (piHatDer ℓ δ h0 hmono hβ) :=
  isSc1_piHatSc_of ℓ δ h0 hmono hβ (isHatDerivFamily_piHatDer ℓ δ h0 hmono hβ)
    (hatDerivOffZero_piHatDer ℓ δ h0 hmono hβ) (hatTangentSc0_piHatDer ℓ δ h0 hmono hβ)

end Sc1

section Memoir

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hmono in
/-- **Theorem 2.50(2), the sc¹ step, in the memoir's form** (`ℓ = 2`, Memoir p. 52): the map
`π̂ : B_{1/2} ⊕ F → F`, `(a, ξ) ↦ π̂_a ξ`, is `IsSck 1`. -/
theorem memoir_theorem_2_50_two_sc1 :
    IsSck 1 ((ScBanach.const ℂ).prod (scFHat 2 δ h0 hmono)) (scFHat 2 δ h0 hmono)
      {p | ‖p.1‖ < 1 / 2} (piHatSc 2 δ h0 hmono hβ) :=
  memoir_theorem_2_50_two_sc1_of δ h0 hmono hβ (isHatDerivFamily_piHatDer 2 δ h0 hmono hβ)
    (hatDerivOffZero_piHatDer 2 δ h0 hmono hβ) (hatTangentSc0_piHatDer 2 δ h0 hmono hβ)

end Memoir

end GWMemoir.Neck
