import SFT.Perturbation.DecompositionCoherent
import SFT.Perturbation.InductionStatements

/-!
# Decompositions near the identity

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

Let `X` be a chart at the building `p` and `X_b` charts at its pieces `b`. A decomposition of a member of `X` into members of the `X_b` is *near the identity* if `Θ` is near the inclusions of the pieces `b → p` at finitely many points.

* `Decomposition.IsNearId`: the condition, for test points and neighbourhoods `𝒩 : NearTest`.
* `NearDecompositionId`: like `NearDecomposition`, for all points near the centre of every chart at `p`, with decompositions near the identity.
* **`NearDecompositionId.toNear`**: it implies `NearDecomposition`.

For two decompositions of the *same* member of `X`, both near the identity, no permutation of the pieces and no automorphism of `p` has to be considered.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

variable {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem))

/-- **Test points on the pieces and neighbourhoods**: finitely many points `y` of the surfaces of the `X_b`, off the punctures and the nodal points, a neighbourhood `V'_y` of `y`, and a neighbourhood `V_y` of the point which corresponds to `y` under the inclusion `b → p`. -/
structure NearTest where
  T : ∀ b, Finset (NodedSurface.sigma (Xb b).Y).S
  off : ∀ b, ∀ y ∈ T b, y ∉ (Xb b).B.punct ∪ (NodedSurface.sigma (Xb b).Y).nodalPts
  V' : ∀ b, (NodedSurface.sigma (Xb b).Y).S → Set (NodedSurface.sigma (Xb b).Y).S
  V : ∀ b, (NodedSurface.sigma (Xb b).Y).S → Set (NodedSurface.sigma X.Y).S
  mem' : ∀ b, ∀ y ∈ T b, V' b y ∈ 𝓝 y
  mem : ∀ b, ∀ y ∈ T b, ∀ s, X.pr X.center s = Φ.φ.φ (p.pieceIncl b ((Φb b).φ.symm.φ ((Xb b).pr (Xb b).center y))) → V b y ∈ 𝓝 s

/-- **The decomposition is near the identity** for the test `𝒩`: for every test point `y` on the piece `b` there is a point `y'` near `y` such that the point `[y']` of `β_b` is mapped by `Θ` to a point `[s]` of the member `x` of `X`, `s` near the point which corresponds to `y`. -/
def _root_.SFT.Decomposition.IsNearId {ρ : EndStraightening H} {L : ℝ} {d : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition ρ L d β α) (𝒩 : NearTest Φ Φb)
    {x : X.Sp 0} {hx : x ∈ X.O} (Ψ₀ : Building.Iso α (X.glued x hx)) {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) : Prop :=
  ∀ b, ∀ y ∈ 𝒩.T b, ∃ y' ∈ 𝒩.V' b y, ∃ s ∈ 𝒩.V b y, Ψ₀.φ.φ (D.Θ ⟨b, (Ψ b).φ.symm.φ ((Xb b).pr (q b) y')⟩) = X.pr x s

variable [CompactSpace Q] (ρ : EndStraightening H) (p) (db : p.floorPieces → DiscFam δ)

/-- **Decompositions near the identity.** For all full charts `X` at `p` and `X_b` at the pieces, with given isomorphisms, all large scales `σ`, all neighbourhoods `U_b`, all tests `𝒩` and all large `L`: for every point `x` of `X` near the centre a building `α ≅ Ψ(x)` has an exact decomposition with the property `G`, at the depth `L`, into
buildings `β_b`, isomorphic to members of `X_b` with parameters in `U_b`, near the identity. -/
def NearDecompositionId (G : ∀ {L : ℝ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}, Decomposition ρ L db β α → Prop) : Prop :=
  ∀ (X : ChartData δ) (Xb : p.floorPieces → ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), X.IsFull → (∀ b, (Xb b).IsFull) →
    ∀ᶠ σ in atTop, ∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ 𝒩 : NearTest Φ Φb, ∀ᶠ L in atTop, ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O,
      ∃ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))), (∀ b, q b ∈ U b) ∧
        ∃ D : Decomposition ρ L db β α, D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) ∧ D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ ∧ G D

variable {ρ p db}

/-- The empty test. -/
def NearTest.empty : NearTest Φ Φb := ⟨fun _ => ∅, fun _ _ h => absurd h (Finset.notMem_empty _), fun _ _ => univ, fun _ _ => univ, fun _ _ h => absurd h (Finset.notMem_empty _), fun _ _ h => absurd h (Finset.notMem_empty _)⟩

/-- `NearDecompositionId` implies `NearDecomposition`, if `p` is at the centre of a full chart. -/
theorem NearDecompositionId.toNear {G : ∀ {L : ℝ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}, Decomposition ρ L db β α → Prop} (h : NearDecompositionId p ρ db G) (hX : X.IsFull) (Φ : Building.Iso p (X.glued X.center X.center_mem)) :
    NearDecomposition ρ p db G := by
  intro Xb hXb
  filter_upwards [h X Xb Φ (fun b => (hXb b).2.some) hX fun b => (hXb b).1] with σ hσ U hU
  filter_upwards [hσ U hU (.empty _ _)] with L hL
  obtain ⟨r, r1, r2⟩ := Metric.eventually_nhds_iff_ball.1 hL
  obtain ⟨W, w1, w2, w3⟩ := exists_nhds_ball hX r1
  refine ⟨W, w1, ?_, fun γ hγ => ?_⟩
  · rw [show buildingClass δ p = buildingClass δ (X.glued X.center X.center_mem) from (buildingClass_eq_iff none).2 ⟨Φ⟩]; exact w2
  · obtain ⟨x, hx, h1, h2⟩ := w3 γ hγ
    obtain ⟨α, Ψ₀, q, hq, β, Ψ, h3, D, h4, -, h5⟩ := r2 x h1 hx
    exact ⟨α, q, hq, β, Ψ, ⟨h2.some.trans Ψ₀.symm⟩, h3, D, h4, h5⟩

end SFT.Perturbation
