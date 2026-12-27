import SFT.Perturbation.DecompositionOneChartCont
import SFT.Perturbation.DecompositionCylEnds
import SFT.Perturbation.DecompositionContinuousExists
import SFT.Perturbation.StraightMembers

/-!
# The pieces of the buildings near every building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12, 13 and 18; blueprint for the consistent perturbations, D1.4, D1.7 and D1.C5.

* `exists_onePieceInput`: at every building `p` there is a full chart with families at the pieces of `p`, for which the relation `famRel` is the inclusion of the pieces.
* **`exists_onePieceEnds`**: for this chart the coordinates at the free ends of the pieces give coordinates on the glued buildings (`HasPieceEnds`).
* **`nearDecompositionCont`**: near every building `p` there are exact decompositions near the identity, and they depend continuously on the point of the chart. The coordinates `d_b` are arbitrary fields of discs near the pieces of `p`.
* **`coherentDiscsExist_of_uniqueEnds`**: the coherent fields of discs exist, if the decompositions near the identity are unique (`UniqueEndsNearId`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [CompactSpace Q]

/-- **A full chart at `p` with families at the pieces of `p`**; the relation `famRel` is the inclusion of the pieces. -/
theorem exists_onePieceInput (p : Building H 3 (δ.δ 0).δ) [p.Partition] :
    ∃ (X : ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (𝔛 : PieceInput X p.floorPieces) (ΦA : ∀ b, Building.Iso (p.piece b) ((𝔛.fam b).glued (𝔛.fam b).center (𝔛.fam b).center_mem)),
      X.IsFull ∧ ∀ b y s, famRel (A := 𝔛.fam) Φ ΦA b y s ↔ s = 𝔛.e b y := by
  obtain ⟨X, hX, ⟨f⟩, -, h⟩ := exists_fullChart_parts p
  obtain ⟨Φ, 𝔛, ΦA, h1⟩ := exists_rel_of_parts f h
  exact ⟨X, Φ, 𝔛, ΦA, hX, h1⟩

/-- A manifold which is the target of a building is not empty. -/
theorem nonempty_of_building (p : Building H 3 (δ.δ 0).δ) : Nonempty Q := let ⟨x, _⟩ := p.isBuilding.nontrivial _ le_rfl; ⟨p.data.u x⟩

variable [HasProperEmbedding E Q]

/-- **The coordinates at the ends of the pieces**, for one full chart at every building `p`. -/
theorem exists_onePieceEnds (p : Building H 3 (δ.δ 0).δ) [p.Partition] :
    ∃ (X : ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (A : p.floorPieces → CenterFam δ) (ΦA : ∀ b, Building.Iso (p.piece b) ((A b).glued (A b).center (A b).center_mem)), X.IsFull ∧ HasPieceEnds stdRho X A (famRel Φ ΦA) := by
  have := nonempty_of_building p
  obtain ⟨X, Φ, 𝔛, ΦA, hX, h⟩ := exists_onePieceInput p
  exact ⟨X, Φ, 𝔛.fam, ΦA, hX, 𝔛.hasPieceEnds fun b y _ => (h b y _).2 rfl⟩

/-- **Decompositions near every building `p`, near the identity, which depend continuously on the point of the chart**, for fields of discs `d_b` near the pieces of `p`. -/
theorem nearDecompositionCont (p : Building H 3 (δ.δ 0).δ) [p.Partition] {db : p.floorPieces → DiscFam δ} {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} (hdb : ∀ b, IsDiscField (V b) (db b)) (hVb : ∀ b, p.piece b ∈ V b) : NearDecompositionCont stdRho p db := by
  have := nonempty_of_building p
  obtain ⟨X, Φ, 𝔛, ΦA, -, h⟩ := exists_onePieceInput p
  exact nearDecompositionCont_of_chart (nearDecompositionContAt_of_hasPieceCont stdRho Φ hdb hVb ⟨𝔛.fam, ΦA, 𝔛.hasPieceCont fun b y _ => (h b y _).2 rfl⟩)

/-- **Coherent fields of discs exist** (D1.C5), from the uniqueness of the decompositions near the identity. -/
theorem coherentDiscsExist_of_uniqueEnds {K : Type} [PartKeys δ K] {R : CRRep δ}
    (hU : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) → UniqueEndsNearId p db) : CoherentDiscsExist K R :=
  coherentDiscsExist_of_onePieceEnds hU (fun p _ _ _ hdb hVb => nearDecompositionCont p hdb hVb) (fun X _ d => hasStraightMembers X d) fun p => exists_onePieceEnds p

end SFT.Perturbation
