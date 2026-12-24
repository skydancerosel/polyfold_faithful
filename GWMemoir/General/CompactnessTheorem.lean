import GWMemoir.General.CompactnessGromov
import GWMemoir.General.CompactnessContraction
import GWMemoir.General.DomainCompactnessTheorem

/-!
# The compactness theorem

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 9, Theorem 2.2, Proposition 4.9 and Remark 4.10.

Let `(Q, ω)` be a closed symplectic manifold with a compatible almost complex structure `J`.

* **`gromovCompactness`**: every sequence of `J`-holomorphic stable maps of arithmetic genus `g` with `m` marked points in the
  class `A` has a subsequence which converges geometrically to a `J`-holomorphic stable map.
* **`isCompact_holomorphicClasses_of_thm213`**: the classes of these maps form a compact subset of `Z_{g,m,A}`; the hypothesis
  is the memoir's Theorem 2.13.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [CompactSpace Q] [T2Space Q]
  {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}

/-- **Gromov compactness** for `J`-holomorphic stable maps into a closed symplectic manifold, `J` compatible with `ω`. -/
theorem gromovCompactness (hJ : IsCompatible om J) (m : ℕ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 2 * Real.pi) :
    GromovCompactness om J m h0 h1 :=
  gromovCompactness_of_contraction hJ (domainCompactness m) (contractsConstantComponents hJ) h0 h1

/-- **The classes of the `J`-holomorphic stable maps of genus `g` and class `A` form a compact subset of `Z`** (p. 9), from the
memoir's Theorem 2.13. -/
theorem isCompact_holomorphicClasses_of_thm213 (hJ : IsCompatible om J) {m : ℕ} {δ : ℕ → ℝ} {h0 : 0 < δ 0}
    {h1 : δ 0 < 2 * Real.pi} (h213 : Theorem_2_13 Unit .exponential) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    {CS : CSPred (goodUniformizers om m δ)} (D : PolyfoldData (goodUniformizers om m δ) CS) (g : ℤ)
    (A : Module.Dual ℝ (DeRhamH2 E Q)) :
    @IsCompact _ (orbitTop D.compatible D.cover) ((stableMaps om m δ).π ''
      {a | HasInvariants h0 h1 g A a.1 ∧ IsJHolMap J a.1.dom a.1.u}) :=
  isCompact_holomorphicClasses_of_contraction hJ (domainCompactness m) (contractsConstantComponents hJ) h213 hmono hlt D g A

end GWMemoir.General
