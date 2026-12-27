import SFT.Perturbation.InductionCollar
import SFT.Perturbation.VisibleLimitsFinal

/-!
# Decompositions near the identity

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

`NearDecompositionId` (`InductionCollar.lean`) is formulated for the points of the charts at `p`. Here it is compared with a formulation for the classes of buildings.

* `NearDecomposition`: all buildings with class in a neighbourhood of `[p]` have decompositions, without a condition on `Θ`.
* **`NearDecompositionId.toNear`**: `NearDecompositionId` implies `NearDecomposition`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SFT.Perturbation SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

variable [CompactSpace Q] {ρ : EndStraightening H} {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ}

variable (ρ p db) in
/-- For all full charts `X_b` at the pieces `b` of `p`, all large scales `σ`, all neighbourhoods `U_b` of the centres and all large `L` there is a neighbourhood `W` of `p`, such that every building in `W` is isomorphic to a building `α` which has an exact decomposition with the property `G`,
at the depth `L`, into buildings `β_b`, isomorphic to members of `X_b` with parameters in `U_b`. -/
def NearDecomposition (G : ∀ {L : ℝ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}, Decomposition ρ L db β α → Prop) : Prop :=
  ∀ X : p.floorPieces → ChartData δ, (∀ b, (X b).IsFull ∧ Nonempty (Building.Iso (p.piece b) ((X b).glued (X b).center (X b).center_mem))) → ∀ᶠ σ in atTop, ∀ U : ∀ b, Set ((X b).Sp 0), (∀ b, U b ∈ 𝓝 (X b).center) → ∀ᶠ L in atTop,
    ∃ W : Set (buildingsData δ).gct.toGroupoidStr.OrbitSpace, IsOpen W ∧ buildingClass δ p ∈ W ∧ ∀ γ : Building H 3 (δ.δ 0).δ, buildingClass δ γ ∈ W →
      ∃ (α : Building H 3 (δ.δ 0).δ) (q : ∀ b, (X b).Sp 0) (hq : ∀ b, q b ∈ (X b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((X b).glued (q b) (hq b))), Nonempty (Building.Iso γ α) ∧ (∀ b, q b ∈ U b) ∧
        ∃ D : Decomposition ρ L db β α, D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (X b) (db b) σ (q b) (hq b))) ∧ G D

/-- `NearDecompositionId` implies `NearDecomposition`. -/
theorem NearDecompositionId.toNear {G : ∀ {L : ℝ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}, Decomposition ρ L db β α → Prop} (h : NearDecompositionId ρ p db G) : NearDecomposition ρ p db G := by
  intro Xb hXb
  obtain ⟨X, hX, ⟨Φ⟩⟩ := SFT.Perturbation.exists_center p
  filter_upwards [h X Xb Φ (fun b => (hXb b).2.some) hX fun b => (hXb b).1] with σ hσ U hU
  filter_upwards [hσ U hU (.empty _ _ _ _)] with L hL
  obtain ⟨r, r1, r2⟩ := Metric.eventually_nhds_iff_ball.1 hL
  obtain ⟨W, w1, w2, w3⟩ := exists_nhds_ball hX r1
  refine ⟨W, w1, ?_, fun γ hγ => ?_⟩
  · rw [show buildingClass δ p = buildingClass δ (X.glued X.center X.center_mem) from (buildingClass_eq_iff none).2 ⟨Φ⟩]; exact w2
  · obtain ⟨x, hx, h1, h2⟩ := w3 γ hγ
    obtain ⟨α, Ψ₀, q, hq, β, Ψ, h3, D, h4, -, h5⟩ := r2 x h1 hx
    exact ⟨α, q, hq, β, Ψ, ⟨h2.some.trans Ψ₀.symm⟩, h3, D, h4, h5⟩

end SFT
