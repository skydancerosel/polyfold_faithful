import SFT.Perturbation.TwoFloors
import SFT.Perturbation.DecompositionAllPieces

/-!
# Decompositions near a building with two floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4 and D1.C3.

The example for the conditions on decompositions near the identity in which ends are paired: the building with two floors over a simply covered Reeb orbit (`twoFloorsBuilding`), with exactly one pair of interface punctures and without trivial cylinders.

* `HasPairedDec p`: all members near the centre of a chart at `p` have a decomposition with `IsNearDec` and a pair of ends.
* **`hasPairedDec_twoFloors`**: this holds for the building with two floors; no hypothesis is left.
* `exists_hasPairedDec_ellipsoid`: so for the irrational ellipsoids there is such a building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold SFT.NodedSurface

noncomputable section

namespace SFT

open SFT.Perturbation ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ}

/-- **All members near the centre of a full chart at `p` have a decomposition which is near the identity (`IsNearDec`) and has a pair of ends**, for full charts at the pieces and fields of discs. -/
def HasPairedDec [HasProperEmbedding E Q] {δ : WeightSequence J} (p : Building H 3 (δ.δ 0).δ) : Prop :=
  ∃ (X : ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Xb : p.floorPieces → ChartData δ) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (db : p.floorPieces → DiscFam δ) (σ ε₀ L : ℝ),
    X.IsFull ∧ (∀ b, (Xb b).IsFull) ∧ (∀ b, IsDiscField (members (Xb b)) (db b)) ∧
    ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, ∃ (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (D : Decomposition stdRho L db β (X.glued x hx)),
      IsNearDec Φ Φb σ ε₀ D (Building.Iso.refl _) Ψ (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) ∧ ∃ e ∈ D.𝔓.A, D.𝔓.σ e ∈ D.𝔓.A ∧ D.𝔓.σ e ≠ e

/-- **The building with two floors** has one pair of interface punctures and no trivial cylinder, and the members of a chart at it have decompositions with a pair of ends. -/
theorem hasPairedDec_twoFloors [HasProperEmbedding E Q] (δ : WeightSequence J) (q₀ : Q) {P : orbits H} {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) :
    HasPairedDec (δ := δ) (twoFloorsBuilding q₀ hγ le_rfl (δ.δ 0).δ) := by
  have : Nonempty Q := ⟨q₀⟩
  obtain ⟨X, Φ, 𝔛, ΦA, hX, h⟩ := exists_onePieceInput (δ := δ) (twoFloorsBuilding q₀ hγ le_rfl (δ.δ 0).δ)
  obtain ⟨Xb, Φb, db, σ, ε₀, L, h1, h2, h3⟩ := exists_isNearDec_paired 𝔛.area Φ ΦA (𝔛.hasPieceMaps fun b y _ => (h b y _).2 rfl) ((isIface_twoFloors q₀ hγ _ _).2 ⟨rfl, rfl⟩) (not_isTrivialCyl_twoFloors q₀ hγ _) (not_isTrivialCyl_twoFloors q₀ hγ _)
  exact ⟨X, Φ, Xb, Φb, db, σ, ε₀, L, hX, h1, h2, h3⟩

open Ellipsoid in
/-- **Irrational ellipsoids**: there is a building with two floors, without trivial cylinders, for which the members of a chart have decompositions with a pair of ends. -/
theorem exists_hasPairedDec_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (p : Building (ellSH hb) 3 (δ.δ 0).δ), p.data.top = 1 ∧ (∀ x, ¬ p.data.IsTrivialCyl x) ∧ HasPairedDec p := by
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb hirr)
  obtain ⟨γ, hγ⟩ := (planeOrbit hb).1.reps_nonempty
  exact ⟨δ, twoFloorsBuilding (γ.1 0) hγ le_rfl (δ.δ 0).δ, rfl, not_isTrivialCyl_twoFloors _ hγ, hasPairedDec_twoFloors δ _ hγ⟩

end SFT
