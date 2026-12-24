import GWMemoir.General.BubbleTreeUnstable

/-!
# The contraction of unstable components: the statement

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.2 and Proposition 4.9.  Let
`J`-holomorphic maps `U_n : Y_n → Q`, not constant on the unstable components of `Y_n`, converge to a map `V` on a noded
surface `X`.  If `V` is constant on an unstable component of `X`, then this component is contracted: the `Y_n` are also
glued surfaces of the noded surface without it.

## Main results

* `ContractsConstantComponents om J m`: the surface `X` can be chosen such that the limit is not constant on its unstable
  components.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter Metric Function

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **The contraction of the unstable components on which the limit is constant.** -/
def ContractsConstantComponents (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (m : ℕ) : Prop :=
  ∀ {Y : ℕ → NodalSurface m} {U : ∀ n, (Y n).S → Q} {C : ℝ≥0∞} (D : GluedSeq Y) (V : D.X.S → Q),
    IsHolSeq om J U C →
    (∀ n x, (Y n).IsUnstableComponent x → ∃ y ∈ connectedComponent x, U n y ≠ U n x) → BubbleLimit om J U D V →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (D' : GluedSeq fun n => Y (φ n)) (V' : D'.X.S → Q),
      BubbleLimit om J (fun n => U (φ n)) D' V' ∧
        ∀ x, D'.X.IsUnstableComponent x → ∃ y ∈ connectedComponent x, V' y ≠ V' x

end GWMemoir.General
