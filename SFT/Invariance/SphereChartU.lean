import SFT.Invariance.SpherePair
import SFT.Building.BundleUniformizer

/-!
# The chart with another value on the marked sphere is full after a restriction

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 11, 14 and 15.

Let `X` be a chart which is adapted to the marked sphere, and `X_q` the chart with the value `q` on the sphere.

* **`exists_chartU`**: for a smaller neighbourhood of the centre, the chart `X_q` is full and has the data of the Cauchy–Riemann section.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle Building ChartData SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [T2Space Q] [CompactSpace Q]

/-- **After a restriction to a smaller neighbourhood of the centre the chart `X_q` is full and has the data of the Cauchy–Riemann section.** -/
theorem ChartData.IsSphereChart.exists_chartU {X : ChartData δ} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i) {q : Q} (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q) :
    ∃ (U : Set ((hX.chart q hq).Sp 0)) (u1 : IsOpen U) (u2 : (hX.chart q hq).center ∈ U) (u3 : (hX.chart q hq).𝓕.IsInvariant (hX.chart q hq).h₀ (hX.chart q hq).hP U) (u4 : U ⊆ (hX.chart q hq).U),
      (hX.chartU hq u1 u2 u3 u4).IsFull ∧ Nonempty (hX.chartU hq u1 u2 u3 u4).CRData := by
  obtain ⟨W, hW, h1⟩ := (hX.chart q hq).exists_nhds_crData (.of_compactSpace (hX.chart q hq).L.smooth (hX.chart q hq).L.embedding.injective (hX.chart q hq).L.immersion)
  obtain ⟨U, a1, a2, a3, a4, h2, -, h3⟩ := (hX.chart q hq).exists_isFull hW
  exact ⟨U, a1, a2, a3, a4, h3, h1 U a1 a2 a3 a4 h2⟩

end SFT
