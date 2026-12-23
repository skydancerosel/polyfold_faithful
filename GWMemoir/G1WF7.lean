import GWMemoir.G1WD11
import GWMemoir.G1WF6

/-!
# The integral of `pr^*(dx ∧ dy)` for the complex orientation

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 9.5.6
(p. 439), Theorem 15.4.1 (pp. 701–702) and Theorem 16.6.6 (p. 739).

* **`g1wOrRepT2_integral_dxDy`**: for the bundle `g1wBundle g1wPT2` over `|G1wObj × T²|`, the complex
  orientation of `f = (0, w)` with the orientation `(∂_x, ∂_y)` of `T² = ℝ²/ℤ²`, every pair that
  controls compactness and every admissible canonically oriented perturbation `Q`:
  `∫_Q pr^*(dx ∧ dy) = -1/24`.
* `g1wOrRepT2_integral_dxDy_exists`: such perturbations exist.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization

variable {n : (g1wAM g1wPT2).E.toEpGroupoid.OrbitSpace → ℝ}
  {U : Set (g1wAM g1wPT2).X.OrbitSpace}

/-- **`∫_Q pr^*(dx ∧ dy) = -1/24`** for the complex orientation, every pair `(n, U)` that controls
compactness and every admissible perturbation `Q` with the canonical orientation; the effective
integral is the same. -/
theorem g1wOrRepT2_integral_dxDy
    (hcc : (g1wFredholmSection isLocallyRn_g1wPT2).1.ControlsCompactness n U)
    {Q : OrientedPerturbation (g1wFredholmSection isLocallyRn_g1wPT2).1 1}
    (hQ : Q.IsAdmissible n U) (hcan : IsCanonicalSolutionSet g1wOrRepT2 Q) :
    Q.integral (g1wPrForm g1wDxDy contMDiffForm_g1wDxDy) = -(1 / 24) ∧
      Q.integralEff (g1wPrForm g1wDxDy contMDiffForm_g1wDxDy) = -(1 / 24) := by
  have h := g1wOrRepT2_integral hcc hQ hcan g1wDxDy contMDiffForm_g1wDxDy
  have e : -(1 / 24 : ℝ) * g1wTInt (stdLattice 1) g1wStdON g1wDxDy = -(1 / 24) := by
    rw [g1wTInt_g1wDxDy, mul_one]
  exact ⟨h.1.trans e, h.2.trans e⟩

/-- There is an admissible canonically oriented `Q` with `∫_Q pr^*(dx ∧ dy) = -1/24`. -/
theorem g1wOrRepT2_integral_dxDy_exists
    (hcc : (g1wFredholmSection isLocallyRn_g1wPT2).1.ControlsCompactness n U) :
    ∃ Q : OrientedPerturbation (g1wFredholmSection isLocallyRn_g1wPT2).1 1,
      Q.IsAdmissible n U ∧ IsCanonicalSolutionSet g1wOrRepT2 Q ∧
        Q.integral (g1wPrForm g1wDxDy contMDiffForm_g1wDxDy) = -(1 / 24) := by
  have h := g1wOrRepT2_exists hcc
  obtain ⟨Q, a, c⟩ := h
  exact ⟨Q, a, c, (g1wOrRepT2_integral_dxDy hcc a c).1⟩

end GWMemoir
