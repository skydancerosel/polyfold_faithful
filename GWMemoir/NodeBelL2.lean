import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# The Beurling transform and the Beltrami resolvent on L²(ℂ) (partial result)

This file is the first stage of the Beltrami route to the uniformization with parameters on S²
(the reading of U in Prop 2.4). It works on L²(ℂ) only; the Sobolev stage, the Cauchy transform
and the global normalization are not part of it.

* `nodeBel_M`: multiplication by an L^∞ function, a bounded bilinear map L^∞ × L² → L².
* `nodeBel_sym`: the symbol ξ̄/ξ, and `nodeBel_Msym`, multiplication by it, a linear isometry
  equivalence of L².
* `nodeBel_B`: the Beurling transform 𝓕⁻¹ ∘ (ξ̄/ξ) ∘ 𝓕, a linear isometry equivalence of L².
* `nodeBel_B_dbar_partial`: for a Schwartz function f, B(∂̄f) = ∂f in L².
* `nodeBel_T`: the Beltrami operator T_μ = μB, continuous linear in μ, with ‖T_μ‖ ≤ ‖μ‖_∞.
* `nodeBel_beltrami_unique_partial`: for ‖μ‖_∞ < 1 the equation h − μBh = g has a unique
  solution h ∈ L² for every g ∈ L².
* `nodeBel_R`: the solution operator (1 − T_μ)⁻¹, analytic in μ on ‖μ‖_∞ < 1
  (`nodeBel_R_analyticAt_partial`), with derivative ν ↦ νB at μ = 0
  (`nodeBel_R_hasFDerivAt_zero_partial`).
-/

set_option linter.unusedSectionVars false

open MeasureTheory Complex
open scoped ENNReal FourierTransform SchwartzMap Real

noncomputable section

namespace GWMemoir

/-- L²(ℂ), with values in ℂ. -/
abbrev nodeBel_L2 : Type := Lp (α := ℂ) ℂ 2 volume

/-- L^∞(ℂ), with values in ℂ. -/
abbrev nodeBel_Linf : Type := Lp (α := ℂ) ℂ ∞ volume

/-! ## Multiplication operators -/

/-- Multiplication by an L^∞ function, as a continuous bilinear map L^∞ × L² → L². -/
def nodeBel_M : nodeBel_Linf →L[ℂ] nodeBel_L2 →L[ℂ] nodeBel_L2 :=
  ContinuousLinearMap.holderL volume ∞ 2 2 (ContinuousLinearMap.mul ℂ ℂ)

lemma nodeBel_M_ae (g : nodeBel_Linf) (f : nodeBel_L2) :
    (nodeBel_M g f : ℂ → ℂ) =ᵐ[volume] fun x => g x * f x := by
  exact ContinuousLinearMap.coeFn_holder _ _ _

lemma nodeBel_opNorm_M_le : ‖nodeBel_M‖ ≤ 1 :=
  (ContinuousLinearMap.norm_holderL_le _).trans (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)

lemma nodeBel_norm_M_le (g : nodeBel_Linf) : ‖nodeBel_M g‖ ≤ ‖g‖ :=
  calc ‖nodeBel_M g‖ ≤ ‖nodeBel_M‖ * ‖g‖ := nodeBel_M.le_opNorm g
    _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right nodeBel_opNorm_M_le (norm_nonneg g)
    _ = ‖g‖ := one_mul _

/-! ## The symbol ξ̄/ξ -/

/-- The symbol of the Beurling transform, ξ̄/ξ (equal to 0 at ξ = 0). -/
def nodeBel_sym (ξ : ℂ) : ℂ := starRingEnd ℂ ξ / ξ

/-- The symbol of the inverse, ξ/ξ̄. -/
def nodeBel_symc (ξ : ℂ) : ℂ := ξ / starRingEnd ℂ ξ

lemma nodeBel_norm_sym_le (ξ : ℂ) : ‖nodeBel_sym ξ‖ ≤ 1 := by
  unfold nodeBel_sym
  rcases eq_or_ne ξ 0 with h | h
  · simp [h]
  · rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 h)]

lemma nodeBel_norm_symc_le (ξ : ℂ) : ‖nodeBel_symc ξ‖ ≤ 1 := by
  unfold nodeBel_symc
  rcases eq_or_ne ξ 0 with h | h
  · simp [h]
  · rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 h)]

lemma nodeBel_norm_sym {ξ : ℂ} (h : ξ ≠ 0) : ‖nodeBel_sym ξ‖ = 1 := by
  unfold nodeBel_sym
  rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 h)]

lemma nodeBel_sym_symc {ξ : ℂ} (h : ξ ≠ 0) : nodeBel_sym ξ * nodeBel_symc ξ = 1 := by
  have h' : starRingEnd ℂ ξ ≠ 0 := (map_ne_zero _).2 h
  unfold nodeBel_sym nodeBel_symc
  field_simp

lemma nodeBel_sym_mul (ξ : ℂ) : nodeBel_sym ξ * ξ = starRingEnd ℂ ξ := by
  unfold nodeBel_sym
  rcases eq_or_ne ξ 0 with h | h
  · simp [h]
  · field_simp

lemma nodeBel_measurable_sym : Measurable nodeBel_sym :=
  Complex.continuous_conj.measurable.div measurable_id

lemma nodeBel_measurable_symc : Measurable nodeBel_symc :=
  measurable_id.div Complex.continuous_conj.measurable

/-- The symbol ξ̄/ξ as an element of L^∞. -/
def nodeBel_symL : nodeBel_Linf :=
  (memLp_top_of_bound nodeBel_measurable_sym.aestronglyMeasurable 1
    (Filter.Eventually.of_forall nodeBel_norm_sym_le)).toLp _

/-- The symbol ξ/ξ̄ as an element of L^∞. -/
def nodeBel_symcL : nodeBel_Linf :=
  (memLp_top_of_bound nodeBel_measurable_symc.aestronglyMeasurable 1
    (Filter.Eventually.of_forall nodeBel_norm_symc_le)).toLp _

lemma nodeBel_symL_ae : (nodeBel_symL : ℂ → ℂ) =ᵐ[volume] nodeBel_sym :=
  MemLp.coeFn_toLp _

lemma nodeBel_symcL_ae : (nodeBel_symcL : ℂ → ℂ) =ᵐ[volume] nodeBel_symc :=
  MemLp.coeFn_toLp _

lemma nodeBel_ae_ne_zero : ∀ᵐ ξ ∂(volume : Measure ℂ), ξ ≠ 0 := by
  have : (volume : Measure ℂ) {(0 : ℂ)} = 0 := measure_singleton 0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with ξ hξ
  simpa using hξ

lemma nodeBel_norm_Msym (f : nodeBel_L2) : ‖nodeBel_M nodeBel_symL f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae (g := (f : ℂ → ℂ))]
  filter_upwards [nodeBel_M_ae nodeBel_symL f, nodeBel_symL_ae, nodeBel_ae_ne_zero]
    with ξ h1 h2 h3
  rw [h1, norm_mul, h2, nodeBel_norm_sym h3, one_mul]

lemma nodeBel_Msym_symc (f : nodeBel_L2) :
    nodeBel_M nodeBel_symL (nodeBel_M nodeBel_symcL f) = f := by
  apply Lp.ext
  filter_upwards [nodeBel_M_ae nodeBel_symL (nodeBel_M nodeBel_symcL f),
    nodeBel_M_ae nodeBel_symcL f, nodeBel_symL_ae, nodeBel_symcL_ae, nodeBel_ae_ne_zero]
    with ξ h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, ← mul_assoc, nodeBel_sym_symc h5, one_mul]

/-- Multiplication by ξ̄/ξ, as a linear isometry equivalence of L². -/
def nodeBel_Msym : nodeBel_L2 ≃ₗᵢ[ℂ] nodeBel_L2 :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (nodeBel_M nodeBel_symL).toLinearMap
      norm_map' := nodeBel_norm_Msym }
    (fun f => ⟨nodeBel_M nodeBel_symcL f, nodeBel_Msym_symc f⟩)

lemma nodeBel_Msym_apply (f : nodeBel_L2) : nodeBel_Msym f = nodeBel_M nodeBel_symL f := rfl

/-! ## The Beurling transform -/

/-- The Beurling transform B = 𝓕⁻¹ ∘ (ξ̄/ξ) ∘ 𝓕, a linear isometry equivalence of L²(ℂ). -/
def nodeBel_B : nodeBel_L2 ≃ₗᵢ[ℂ] nodeBel_L2 :=
  ((Lp.fourierTransformₗᵢ ℂ ℂ).trans nodeBel_Msym).trans (Lp.fourierTransformₗᵢ ℂ ℂ).symm

lemma nodeBel_B_apply (f : nodeBel_L2) : nodeBel_B f = 𝓕⁻ (nodeBel_Msym (𝓕 f)) := rfl

/-- The operator ∂̄ = (∂ₓ + i ∂_y)/2 on Schwartz functions. -/
def nodeBel_dbar (f : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) :=
  (1 / 2 : ℂ) • (LineDeriv.lineDerivOp (1 : ℂ) f + I • LineDeriv.lineDerivOp I f)

/-- The operator ∂ = (∂ₓ − i ∂_y)/2 on Schwartz functions. -/
def nodeBel_del (f : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) :=
  (1 / 2 : ℂ) • (LineDeriv.lineDerivOp (1 : ℂ) f + (-I) • LineDeriv.lineDerivOp I f)

lemma nodeBel_fourier_lineDeriv (f : 𝓢(ℂ, ℂ)) (m ξ : ℂ) :
    𝓕 (LineDeriv.lineDerivOp m f) ξ = (2 * π * I) * ((inner ℝ ξ m : ℝ) * 𝓕 f ξ) := by
  have hg : (fun x : ℂ => inner ℝ x m).HasTemperateGrowth :=
    ((innerSL ℝ).flip m).hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg]
  simp [smul_eq_mul, Complex.real_smul]

lemma nodeBel_inner_one (ξ : ℂ) : inner ℝ ξ (1 : ℂ) = ξ.re := by
  simp [Complex.inner]

lemma nodeBel_inner_I (ξ : ℂ) : inner ℝ ξ I = ξ.im := by
  simp [Complex.inner]

lemma nodeBel_fourier_dbar (f : 𝓢(ℂ, ℂ)) (ξ : ℂ) :
    𝓕 (nodeBel_dbar f) ξ = (π * I) * (ξ * 𝓕 f ξ) := by
  unfold nodeBel_dbar
  rw [FourierTransform.fourier_smul, FourierTransform.fourier_add,
    FourierTransform.fourier_smul, smul_apply, add_apply, smul_apply,
    nodeBel_fourier_lineDeriv, nodeBel_fourier_lineDeriv, nodeBel_inner_one, nodeBel_inner_I]
  have hξ : ξ = (ξ.re : ℂ) + (ξ.im : ℂ) * I := (Complex.re_add_im ξ).symm
  simp only [smul_eq_mul]
  linear_combination (-((π : ℂ) * I * 𝓕 f ξ)) * hξ

lemma nodeBel_fourier_del (f : 𝓢(ℂ, ℂ)) (ξ : ℂ) :
    𝓕 (nodeBel_del f) ξ = (π * I) * (starRingEnd ℂ ξ * 𝓕 f ξ) := by
  unfold nodeBel_del
  rw [FourierTransform.fourier_smul, FourierTransform.fourier_add,
    FourierTransform.fourier_smul, smul_apply, add_apply, smul_apply,
    nodeBel_fourier_lineDeriv, nodeBel_fourier_lineDeriv, nodeBel_inner_one, nodeBel_inner_I]
  have hξ : starRingEnd ℂ ξ = (ξ.re : ℂ) - (ξ.im : ℂ) * I := by
    apply Complex.ext <;> simp
  simp only [smul_eq_mul]
  linear_combination (-((π : ℂ) * I * 𝓕 f ξ)) * hξ

/-- **The Beurling transform takes ∂̄f to ∂f** for every Schwartz function f. This identifies
`nodeBel_B` with the classical Beurling transform. -/
theorem nodeBel_B_dbar_partial (f : 𝓢(ℂ, ℂ)) :
    nodeBel_B ((nodeBel_dbar f).toLp 2) = (nodeBel_del f).toLp 2 := by
  have hM : nodeBel_Msym ((𝓕 (nodeBel_dbar f)).toLp 2) = (𝓕 (nodeBel_del f)).toLp 2 := by
    rw [nodeBel_Msym_apply]
    apply Lp.ext
    filter_upwards [nodeBel_M_ae nodeBel_symL ((𝓕 (nodeBel_dbar f)).toLp 2),
      nodeBel_symL_ae, SchwartzMap.coeFn_toLp (𝓕 (nodeBel_dbar f)) 2 volume,
      SchwartzMap.coeFn_toLp (𝓕 (nodeBel_del f)) 2 volume] with ξ h1 h2 h3 h4
    rw [h1, h2, h3, h4, nodeBel_fourier_dbar, nodeBel_fourier_del, ← nodeBel_sym_mul ξ]
    ring
  rw [nodeBel_B_apply, SchwartzMap.toLp_fourier_eq, hM, SchwartzMap.toLp_fourierInv_eq,
    FourierTransform.fourierInv_fourier_eq]

/-! ## The Beltrami operator and its resolvent -/

/-- The Beltrami operator T_μ = μB on L², as a continuous linear map of μ ∈ L^∞. -/
def nodeBel_T : nodeBel_Linf →L[ℂ] nodeBel_L2 →L[ℂ] nodeBel_L2 :=
  ((ContinuousLinearMap.compL ℂ nodeBel_L2 nodeBel_L2 nodeBel_L2).flip
    (nodeBel_B : nodeBel_L2 →L[ℂ] nodeBel_L2)).comp nodeBel_M

lemma nodeBel_T_apply (μ : nodeBel_Linf) (h : nodeBel_L2) :
    nodeBel_T μ h = nodeBel_M μ (nodeBel_B h) := rfl

lemma nodeBel_norm_B_le : ‖(nodeBel_B : nodeBel_L2 →L[ℂ] nodeBel_L2)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => by
    simp [nodeBel_B.norm_map]

lemma nodeBel_norm_T_le (μ : nodeBel_Linf) : ‖nodeBel_T μ‖ ≤ ‖μ‖ := by
  change ‖(nodeBel_M μ).comp (nodeBel_B : nodeBel_L2 →L[ℂ] nodeBel_L2)‖ ≤ ‖μ‖
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  simpa using mul_le_mul (nodeBel_norm_M_le μ) nodeBel_norm_B_le (norm_nonneg _)
    (norm_nonneg μ)

/-- For ‖μ‖_∞ < 1, the operator 1 − T_μ as a unit (Neumann series). -/
def nodeBel_unit {μ : nodeBel_Linf} (hμ : ‖μ‖ < 1) : (nodeBel_L2 →L[ℂ] nodeBel_L2)ˣ :=
  Units.oneSub (nodeBel_T μ) ((nodeBel_norm_T_le μ).trans_lt hμ)

lemma nodeBel_unit_val {μ : nodeBel_Linf} (hμ : ‖μ‖ < 1) :
    (nodeBel_unit hμ : nodeBel_L2 →L[ℂ] nodeBel_L2) = 1 - nodeBel_T μ := rfl

/-- **Beltrami equation on L²**: for ‖μ‖_∞ < 1 and g ∈ L², the equation h − μBh = g has a
unique solution h ∈ L². -/
theorem nodeBel_beltrami_unique_partial {μ : nodeBel_Linf} (hμ : ‖μ‖ < 1) (g : nodeBel_L2) :
    ∃! h : nodeBel_L2, h - nodeBel_M μ (nodeBel_B h) = g := by
  set u := nodeBel_unit hμ
  have key : ∀ h, h - nodeBel_M μ (nodeBel_B h) = (u : nodeBel_L2 →L[ℂ] nodeBel_L2) h := by
    intro h
    rw [nodeBel_unit_val, sub_apply, one_apply_eq_self,
      nodeBel_T_apply]
  refine ⟨(↑u⁻¹ : nodeBel_L2 →L[ℂ] nodeBel_L2) g, ?_, ?_⟩
  · change _ = g
    rw [key, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
  · intro h hh
    rw [key] at hh
    rw [← hh, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]

/-- The Beltrami solution operator R_μ = (1 − μB)⁻¹ (equal to 0 where 1 − μB is not
invertible). -/
def nodeBel_R (μ : nodeBel_Linf) : nodeBel_L2 →L[ℂ] nodeBel_L2 :=
  Ring.inverse (1 - nodeBel_T μ)

lemma nodeBel_R_eq {μ : nodeBel_Linf} (hμ : ‖μ‖ < 1) :
    nodeBel_R μ = ↑(nodeBel_unit hμ)⁻¹ := by
  unfold nodeBel_R
  rw [← nodeBel_unit_val hμ, Ring.inverse_unit]

/-- R_μ solves the Beltrami equation: h = R_μ g satisfies h − μBh = g. -/
theorem nodeBel_R_spec_partial {μ : nodeBel_Linf} (hμ : ‖μ‖ < 1) (g : nodeBel_L2) :
    nodeBel_R μ g - nodeBel_M μ (nodeBel_B (nodeBel_R μ g)) = g := by
  have e : nodeBel_R μ g - nodeBel_M μ (nodeBel_B (nodeBel_R μ g)) =
      ((nodeBel_unit hμ : nodeBel_L2 →L[ℂ] nodeBel_L2) * ↑(nodeBel_unit hμ)⁻¹) g := by
    rw [nodeBel_R_eq hμ, mul_apply_eq_comp, nodeBel_unit_val hμ]
    rfl
  rw [e, Units.mul_inv]
  rfl

/-- **Analytic dependence on μ**: the solution operator is analytic on ‖μ‖_∞ < 1. -/
theorem nodeBel_R_analyticAt_partial {μ : nodeBel_Linf} (hμ : ‖μ‖ < 1) :
    AnalyticAt ℂ nodeBel_R μ := by
  have h1 : AnalyticAt ℂ (fun ν : nodeBel_Linf => 1 - nodeBel_T ν) μ :=
    analyticAt_const.sub (nodeBel_T.analyticAt μ)
  have h2 := analyticAt_inverse (𝕜 := ℂ) (nodeBel_unit hμ)
  rw [nodeBel_unit_val] at h2
  change AnalyticAt ℂ (Ring.inverse ∘ fun ν : nodeBel_Linf => 1 - nodeBel_T ν) μ
  exact AnalyticAt.comp (f := fun ν : nodeBel_Linf => 1 - nodeBel_T ν) (x := μ) h2 h1

/-- Smooth dependence on μ, in every order. -/
theorem nodeBel_R_contDiffAt_partial {μ : nodeBel_Linf} (hμ : ‖μ‖ < 1) {n : WithTop ℕ∞} :
    ContDiffAt ℂ n nodeBel_R μ :=
  (nodeBel_R_analyticAt_partial hμ).contDiffAt

/-- **Derivative at μ = 0**: the derivative of μ ↦ (1 − μB)⁻¹ at μ = 0 is ν ↦ νB. -/
theorem nodeBel_R_hasFDerivAt_zero_partial : HasFDerivAt nodeBel_R nodeBel_T 0 := by
  have h1 : HasFDerivAt (fun ν : nodeBel_Linf => 1 - nodeBel_T ν) (-nodeBel_T) 0 := by
    have h := (hasFDerivAt_const (1 : nodeBel_L2 →L[ℂ] nodeBel_L2) (0 : nodeBel_Linf)).sub
      (nodeBel_T.hasFDerivAt (x := 0))
    rw [zero_sub] at h
    exact h
  have h2 := hasFDerivAt_ringInverse (𝕜 := ℂ) (1 : (nodeBel_L2 →L[ℂ] nodeBel_L2)ˣ)
  have e : (1 : nodeBel_L2 →L[ℂ] nodeBel_L2) - nodeBel_T 0 =
      ((1 : (nodeBel_L2 →L[ℂ] nodeBel_L2)ˣ) : nodeBel_L2 →L[ℂ] nodeBel_L2) := by simp
  rw [← e] at h2
  refine (h2.comp (0 : nodeBel_Linf) h1).congr_fderiv ?_
  ext ν : 1
  simp [ContinuousLinearMap.mulLeftRight_apply]

end GWMemoir
