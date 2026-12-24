import GWMemoir.General.CompactnessConvergence
import GWMemoir.General.GoodFamilyClass

/-!
# Gromov compactness, the statement

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 9 and Section 4.1.

* **`GromovCompactness om J m`**: every sequence of `J`-holomorphic stable maps with `m` marked points, of arithmetic genus `g` and
  of class `A` has a subsequence which converges geometrically to a `J`-holomorphic stable map.

For a closed symplectic manifold `(Q, ω)` and an `ω`-compatible `J` this is Gromov's compactness theorem.  The limit has the
type `(g, m)` and the class `A` as well; this is not part of the statement.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Filter

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **Gromov compactness** for the `J`-holomorphic stable maps of type `(g, m)` and class `A`, for all `g` and `A`. -/
def GromovCompactness (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (m : ℕ) {δ : ℝ} (h0 : 0 < δ)
    (h1 : δ < 2 * Real.pi) : Prop :=
  ∀ (g : ℤ) (A : Module.Dual ℝ (DeRhamH2 E Q)) (αs : ℕ → StableMap om m 3 δ),
    (∀ n, IsJHolMap J (αs n).dom (αs n).u) → (∀ n, HasInvariants h0 h1 g A (αs n)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ α : StableMap om m 3 δ, IsJHolMap J α.dom α.u ∧
        Nonempty (GeometricConvergence J (fun n => αs (φ n)) α)

end GWMemoir.General
