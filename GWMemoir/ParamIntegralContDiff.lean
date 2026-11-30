import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Parametric integrals of smooth functions are smooth

For a finite-dimensional real normed space `X`, a complete real normed space `E` and a `C^∞`
function `F : X × ℝ → E`, the parametric integral `x ↦ ∫₀¹ F(x, s) ds` is `C^∞`
(`paramInt_contDiff`), with derivative `∫₀¹ ∂ₓF(x, s) ds` (`paramInt_hasFDerivAt`).  This is the
generic input for Hadamard's lemma with parameters used in `GWMemoir.SobolevCompNC1J`.
-/

set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace GWMemoir

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- The partial derivative in `x` of `F : X × ℝ → E`. -/
def paramInt_dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : X × ℝ → E)
    (p : X × ℝ) : X →L[ℝ] E :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ X ℝ)

lemma paramInt_contDiff_dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X × ℝ → E} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (paramInt_dx F) :=
  (hF.fderiv_right (m := ∞) le_rfl).clm_comp contDiff_const

/-- **Differentiation under the integral sign** for `C^∞` integrands on `[0, 1]`. -/
theorem paramInt_hasFDerivAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : X × ℝ → E} (hF : ContDiff ℝ ∞ F) (x₀ : X) :
    HasFDerivAt (fun x => ∫ s in (0 : ℝ)..1, F (x, s))
      (∫ s in (0 : ℝ)..1, paramInt_dx F (x₀, s)) x₀ := by
  have hdc : Continuous (paramInt_dx F) := (paramInt_contDiff_dx hF).continuous
  obtain ⟨B, hB⟩ := ((isCompact_closedBall x₀ 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    ).exists_bound_of_continuousOn hdc.continuousOn
  have hdiff : ∀ (x : X) (t : ℝ), HasFDerivAt (fun x => F (x, t)) (paramInt_dx F (x, t)) x :=
    fun x t => ((hF.differentiable (by simp)) (x, t)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left x t)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun _ => B) (Metric.closedBall_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x =>
      (hF.continuous.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable)
    ((hF.continuous.comp (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable
      _ _)
    ((hdc.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun t ht x hx => hB (x, t) ⟨hx, ?_⟩) intervalIntegrable_const
    (ae_of_all _ fun t _ x _ => hdiff x t)
  rw [uIoc_of_le zero_le_one] at ht
  exact ⟨ht.1.le, ht.2⟩

/-- **Parametric integrals of `C^∞` functions are `C^∞`**: `x ↦ ∫₀¹ F(x, s) ds`. -/
theorem paramInt_contDiff_nat : ∀ (n : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : X × ℝ → E}, ContDiff ℝ ∞ F →
      ContDiff ℝ n (fun x => ∫ s in (0 : ℝ)..1, F (x, s))
  | 0, E, _, _, _, F, hF => contDiff_zero.2
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x s => F (x, s)) hF.continuous 0 1)
  | n + 1, E, _, _, _, F, hF => by
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (paramInt_hasFDerivAt hF x).differentiableAt, by simp, ?_⟩
    rw [funext fun x => (paramInt_hasFDerivAt hF x).fderiv]
    exact paramInt_contDiff_nat n (paramInt_contDiff_dx hF)

theorem paramInt_contDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : X × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x => ∫ s in (0 : ℝ)..1, F (x, s)) :=
  contDiff_infty.2 fun n => paramInt_contDiff_nat n hF

end GWMemoir
