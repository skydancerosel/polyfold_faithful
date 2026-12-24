import GWMemoir.General.DiskStructure
import GWMemoir.Embed257Witness

/-!
# The gluing constant is a smooth function of the gluing parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, pp. 13–14 and 23–24.

The glued surface `S_a` depends on the gluing parameter `a` through the number
`c(a) = e^{-2π(R + iϑ)}`, `R = e^{1/|a|} - e`, `a = |a| e^{-2πiϑ}` (`gluingConst`).

* **`contDiff_gluingConst`**: `a ↦ c(a)` is smooth on `ℂ`, also at `a = 0`, where it is flat.
  This is the passage from the exponential to the logarithmic gluing profile on p. 24: the identity
  map from the space with the exponential to the space with the logarithmic smooth structure is
  smooth.
-/

open scoped ContDiff
open Polynomial

noncomputable section

namespace GWMemoir.General

open Neck Neck.Trans257

/-- `a ↦ (E(a)/|a|) a`, `E(a) = e^{-1/|a|}`, is smooth. -/
lemma contDiff_flat_direction : ContDiff ℝ ∞ fun a : ℂ => ((‖a‖⁻¹ * em257_E a : ℝ) : ℂ) * a := by
  have e : (fun a : ℂ => ‖a‖⁻¹ * em257_E a) = fun a => em257_g X (‖a‖ ^ 2) := by
    funext a
    simp [em257_E, em257_g, Real.sqrt_sq (norm_nonneg a)]
  have h : ContDiff ℝ ∞ fun a : ℂ => ‖a‖⁻¹ * em257_E a := by
    rw [e]; exact (em257_contDiff_g X).comp (contDiff_norm_sq ℝ)
  exact (Complex.ofRealCLM.contDiff.comp h).mul contDiff_id

lemma gluingConst_eq_flat (a : ℂ) :
    gluingConst a = ((Real.exp (2 * Real.pi * Real.exp 1) * (2 * Real.pi)⁻¹ *
      ((em257_E a / (2 * Real.pi))⁻¹ * expNegInvGlue (em257_E a / (2 * Real.pi))) : ℝ) : ℂ) *
        (((‖a‖⁻¹ * em257_E a : ℝ) : ℂ) * a) := by
  by_cases ha : a = 0
  · simp [ha]
  have hE := em257_E_pos ha
  have hpi := Real.pi_pos
  have h1 : expNegInvGlue (em257_E a / (2 * Real.pi)) =
      Real.exp (-(2 * Real.pi) * Real.exp ‖a‖⁻¹) := by
    rw [expNegInvGlue, if_neg (not_le.2 (by positivity)), em257_E_of_ne ha]
    congr 1
    rw [Real.exp_neg, div_eq_mul_inv, mul_inv, inv_inv, inv_inv]; ring
  have h2 : Real.exp (-2 * Real.pi * expProfile ‖a‖) =
      Real.exp (2 * Real.pi * Real.exp 1) * Real.exp (-(2 * Real.pi) * Real.exp ‖a‖⁻¹) := by
    rw [← Real.exp_add, expProfile]; congr 1; ring
  have hE' : (em257_E a : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha
  rw [gluingConst, gluingConstOf, h2, h1]
  push_cast
  field_simp

/-- **`a ↦ c(a)` is smooth**, also at `a = 0`. -/
theorem contDiff_gluingConst : ContDiff ℝ ∞ gluingConst := by
  rw [funext gluingConst_eq_flat]
  have h1 : ContDiff ℝ ∞ fun x : ℝ => x⁻¹ * expNegInvGlue x := by
    simpa using expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) X
  have h2 : ContDiff ℝ ∞ fun a : ℂ => em257_E a / (2 * Real.pi) := em257_contDiff_E.div_const _
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (h1.comp h2))).mul
    contDiff_flat_direction

end GWMemoir.General
