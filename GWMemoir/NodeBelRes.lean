import GWMemoir.NodeBelMul

/-!
# The Beltrami resolvent on H^s(ℂ) (partial result)

For s ≥ 0, a multiplier μ is measured by ‖w_{s/2}·𝓕μ‖_{L¹}, and the Beltrami operator
T_μ = μB acts on H^s (`nodeBel_TH`), with ‖T_μ‖ ≤ 2^{s/2}‖w_{s/2}·𝓕μ‖_{L¹}.

* `nodeBel_beltrami_H_unique_partial`: when 2^{s/2}‖w_{s/2}·𝓕μ‖_{L¹} < 1, the Beltrami equation
  h − μBh = g has a unique solution h ∈ H^s for every g ∈ H^s.
* `nodeBel_RH`: the solution operator (1 − μB)⁻¹ on H^s. It is analytic in the multiplier
  (`nodeBel_RH_analyticAt_partial`), with derivative ν ↦ νB at 0
  (`nodeBel_RH_hasFDerivAt_zero_partial`).
* `nodeBel_small_witness_partial`: for every s there is a nonzero μ ∈ C_c^∞(ℂ) meeting the
  smallness condition.

The multiplier K ∈ L¹ stands for the function μ with w_{s/2}·𝓕μ = K. For a Schwartz function μ
this is `nodeBel_mulK s μ`, and on Schwartz functions the operator is the product
(`nodeBel_MulH_schwartz_partial`).
-/

set_option linter.unusedSectionVars false

open MeasureTheory Complex Function
open scoped ENNReal FourierTransform SchwartzMap Real NNReal

noncomputable section

namespace GWMemoir

/-- The Beltrami operator T_K = M_K ∘ B on H^s, continuous linear in the multiplier K. -/
def nodeBel_TH (s : ℝ≥0) : nodeBel_L1 →L[ℂ] nodeBel_H s →L[ℂ] nodeBel_H s :=
  ((ContinuousLinearMap.compL ℂ (nodeBel_H s) (nodeBel_H s) (nodeBel_H s)).flip
    (nodeBel_Msym : nodeBel_L2 →L[ℂ] nodeBel_L2)).comp (nodeBel_MulH s)

lemma nodeBel_TH_apply (s : ℝ≥0) (K : nodeBel_L1) (h : nodeBel_H s) :
    nodeBel_TH s K h = nodeBel_MulH s K (nodeBel_Msym h) := rfl

lemma nodeBel_norm_Msym_le : ‖(nodeBel_Msym : nodeBel_L2 →L[ℂ] nodeBel_L2)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => by
    simp [nodeBel_Msym.norm_map]

lemma nodeBel_norm_TH_le (s : ℝ≥0) (K : nodeBel_L1) :
    ‖nodeBel_TH s K‖ ≤ 2 ^ ((s : ℝ) / 2) * ‖K‖ := by
  change ‖(nodeBel_MulH s K).comp (nodeBel_Msym : nodeBel_L2 →L[ℂ] nodeBel_L2)‖ ≤ _
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  simpa using mul_le_mul (nodeBel_norm_MulH_le s K) nodeBel_norm_Msym_le (norm_nonneg _)
    (by positivity)

/-- For 2^{s/2}‖K‖ < 1, the operator 1 − T_K on H^s as a unit (Neumann series). -/
def nodeBel_unitH {s : ℝ≥0} {K : nodeBel_L1} (hK : 2 ^ ((s : ℝ) / 2) * ‖K‖ < 1) :
    (nodeBel_H s →L[ℂ] nodeBel_H s)ˣ :=
  Units.oneSub (nodeBel_TH s K) ((nodeBel_norm_TH_le s K).trans_lt hK)

lemma nodeBel_unitH_val {s : ℝ≥0} {K : nodeBel_L1} (hK : 2 ^ ((s : ℝ) / 2) * ‖K‖ < 1) :
    (nodeBel_unitH hK : nodeBel_H s →L[ℂ] nodeBel_H s) = 1 - nodeBel_TH s K := rfl

/-- **Beltrami equation on H^s**: for 2^{s/2}‖K‖ < 1 and g ∈ H^s, the equation h − μBh = g has
a unique solution h ∈ H^s. -/
theorem nodeBel_beltrami_H_unique_partial {s : ℝ≥0} {K : nodeBel_L1}
    (hK : 2 ^ ((s : ℝ) / 2) * ‖K‖ < 1) (g : nodeBel_H s) :
    ∃! h : nodeBel_H s, h - nodeBel_MulH s K (nodeBel_Msym h) = g := by
  set u := nodeBel_unitH hK
  have key : ∀ h, h - nodeBel_MulH s K (nodeBel_Msym h) =
      (u : nodeBel_H s →L[ℂ] nodeBel_H s) h := by
    intro h
    rw [nodeBel_unitH_val, sub_apply, one_apply_eq_self, nodeBel_TH_apply]
  refine ⟨(↑u⁻¹ : nodeBel_H s →L[ℂ] nodeBel_H s) g, ?_, ?_⟩
  · change _ = g
    rw [key, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
  · intro h hh
    rw [key] at hh
    rw [← hh, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]

/-- The Beltrami solution operator (1 − μB)⁻¹ on H^s (equal to 0 where 1 − μB is not
invertible). -/
def nodeBel_RH (s : ℝ≥0) (K : nodeBel_L1) : nodeBel_H s →L[ℂ] nodeBel_H s :=
  Ring.inverse (1 - nodeBel_TH s K)

lemma nodeBel_RH_eq {s : ℝ≥0} {K : nodeBel_L1} (hK : 2 ^ ((s : ℝ) / 2) * ‖K‖ < 1) :
    nodeBel_RH s K = ↑(nodeBel_unitH hK)⁻¹ := by
  unfold nodeBel_RH
  rw [← nodeBel_unitH_val hK, Ring.inverse_unit]

/-- The solution operator solves the Beltrami equation on H^s. -/
theorem nodeBel_RH_spec_partial {s : ℝ≥0} {K : nodeBel_L1}
    (hK : 2 ^ ((s : ℝ) / 2) * ‖K‖ < 1) (g : nodeBel_H s) :
    nodeBel_RH s K g - nodeBel_MulH s K (nodeBel_Msym (nodeBel_RH s K g)) = g := by
  have e : nodeBel_RH s K g - nodeBel_MulH s K (nodeBel_Msym (nodeBel_RH s K g)) =
      ((nodeBel_unitH hK : nodeBel_H s →L[ℂ] nodeBel_H s) * ↑(nodeBel_unitH hK)⁻¹) g := by
    rw [nodeBel_RH_eq hK, mul_apply_eq_comp, nodeBel_unitH_val hK]
    rfl
  rw [e, Units.mul_inv]
  rfl

/-- **Analytic dependence on the multiplier** on H^s. -/
theorem nodeBel_RH_analyticAt_partial {s : ℝ≥0} {K : nodeBel_L1}
    (hK : 2 ^ ((s : ℝ) / 2) * ‖K‖ < 1) : AnalyticAt ℂ (nodeBel_RH s) K := by
  have h1 : AnalyticAt ℂ (fun ν : nodeBel_L1 => 1 - nodeBel_TH s ν) K :=
    analyticAt_const.sub ((nodeBel_TH s).analyticAt K)
  have h2 := analyticAt_inverse (𝕜 := ℂ) (nodeBel_unitH hK)
  rw [nodeBel_unitH_val] at h2
  change AnalyticAt ℂ (Ring.inverse ∘ fun ν : nodeBel_L1 => 1 - nodeBel_TH s ν) K
  exact AnalyticAt.comp (f := fun ν : nodeBel_L1 => 1 - nodeBel_TH s ν) (x := K) h2 h1

theorem nodeBel_RH_contDiffAt_partial {s : ℝ≥0} {K : nodeBel_L1}
    (hK : 2 ^ ((s : ℝ) / 2) * ‖K‖ < 1) {n : WithTop ℕ∞} : ContDiffAt ℂ n (nodeBel_RH s) K :=
  (nodeBel_RH_analyticAt_partial hK).contDiffAt

/-- **Derivative at 0** on H^s: the derivative of μ ↦ (1 − μB)⁻¹ at μ = 0 is ν ↦ νB. -/
theorem nodeBel_RH_hasFDerivAt_zero_partial (s : ℝ≥0) :
    HasFDerivAt (nodeBel_RH s) (nodeBel_TH s) 0 := by
  have h1 : HasFDerivAt (fun ν : nodeBel_L1 => 1 - nodeBel_TH s ν) (-nodeBel_TH s) 0 := by
    have h := (hasFDerivAt_const (1 : nodeBel_H s →L[ℂ] nodeBel_H s) (0 : nodeBel_L1)).sub
      ((nodeBel_TH s).hasFDerivAt (x := 0))
    rw [zero_sub] at h
    exact h
  have h2 := hasFDerivAt_ringInverse (𝕜 := ℂ) (1 : (nodeBel_H s →L[ℂ] nodeBel_H s)ˣ)
  have e : (1 : nodeBel_H s →L[ℂ] nodeBel_H s) - nodeBel_TH s 0 =
      ((1 : (nodeBel_H s →L[ℂ] nodeBel_H s)ˣ) : nodeBel_H s →L[ℂ] nodeBel_H s) := by simp
  rw [← e] at h2
  refine (h2.comp (0 : nodeBel_L1) h1).congr_fderiv ?_
  ext ν : 1
  simp [ContinuousLinearMap.mulLeftRight_apply]

/-! ## A witness for the smallness condition -/

/-- A nonzero smooth compactly supported function: a bump at 0, equal to 1 on the unit
disc. -/
def nodeBel_bump : 𝓢(ℂ, ℂ) :=
  let φ : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)

lemma nodeBel_bump_zero : nodeBel_bump 0 = 1 := by
  let φ : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  have : φ 0 = 1 := φ.one_of_mem_closedBall (by simpa using φ.rIn_pos.le)
  change ((φ 0 : ℝ) : ℂ) = 1
  rw [this, Complex.ofReal_one]

lemma nodeBel_bump_hasCompactSupport : HasCompactSupport nodeBel_bump :=
  let φ : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  φ.hasCompactSupport.comp_left Complex.ofReal_zero

lemma nodeBel_mulK_smul (s : ℝ≥0) (c : ℂ) (μ : 𝓢(ℂ, ℂ)) :
    nodeBel_mulK s (c • μ) = c • nodeBel_mulK s μ := by
  have e1 : (nodeBel_mulK s (c • μ) : ℂ → ℂ) =ᵐ[volume] nodeBel_wF s (c • μ) :=
    SchwartzMap.coeFn_toLp _ _ _
  have e3 : (nodeBel_mulK s μ : ℂ → ℂ) =ᵐ[volume] nodeBel_wF s μ :=
    SchwartzMap.coeFn_toLp _ _ _
  apply Lp.ext
  filter_upwards [e1, Lp.coeFn_smul c (nodeBel_mulK s μ), e3] with ξ h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, nodeBel_wF_apply, nodeBel_wF_apply,
    FourierTransform.fourier_smul, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- **Witness**: for every s ≥ 0 there is a nonzero μ ∈ C_c^∞(ℂ) with
2^{s/2}‖w_{s/2}·𝓕μ‖_{L¹} < 1; so the hypotheses of `nodeBel_beltrami_H_unique_partial` and
`nodeBel_RH_analyticAt_partial` are met by `nodeBel_mulK s μ`. -/
theorem nodeBel_small_witness_partial (s : ℝ≥0) :
    ∃ μ : 𝓢(ℂ, ℂ), HasCompactSupport μ ∧ μ ≠ 0 ∧
      2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1 := by
  set A := ‖nodeBel_mulK s nodeBel_bump‖
  have hA : 0 ≤ A := norm_nonneg _
  have h2 : 0 < (2 : ℝ) ^ ((s : ℝ) / 2) := by positivity
  set c : ℝ := (2 ^ ((s : ℝ) / 2) * (A + 1))⁻¹
  have hc : 0 < c := by positivity
  refine ⟨(c : ℂ) • nodeBel_bump, ?_, ?_, ?_⟩
  · have : ⇑((c : ℂ) • nodeBel_bump) = (fun _ : ℂ => (c : ℂ)) * ⇑nodeBel_bump := by
      funext x
      simp
    rw [this]
    exact nodeBel_bump_hasCompactSupport.mul_left
  · intro h
    have := congrArg (fun g : 𝓢(ℂ, ℂ) => g 0) h
    simp only [smul_apply, nodeBel_bump_zero, smul_eq_mul, mul_one,
      zero_apply, Complex.ofReal_eq_zero] at this
    exact hc.ne' this
  · rw [nodeBel_mulK_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    have : 2 ^ ((s : ℝ) / 2) * (c * A) = A / (A + 1) := by
      simp only [c]
      field_simp
    rw [this, div_lt_one (by linarith)]
    linarith

end GWMemoir
