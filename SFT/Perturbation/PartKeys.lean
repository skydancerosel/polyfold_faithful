import SFT.Perturbation.PieceLimitsPieces
import SFT.Perturbation.DataKeys
import SFT.Perturbation.PieceLimitsRange

/-!
# Keys of the parts of a limit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 7 and 8.

* **`PartKeys δ K`**: keys as in `DataKeys`, with the keys of the parts `p|_c` of a building `p` near which the parts of the buildings near `p` lie.
* The instance for the classes of buildings: every part has its class as key.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks SmallDiskStructure SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  [CompactSpace Q] [HasProperEmbedding E Q]

/-! ### Keys of the parts of a limit -/

/-- **Keys of the parts `p|_c` of a building `p`.** `Fits a p P`: the part `P` can be the limit of a part of buildings with the key `a`; `partKey a p P` is its key. `Side a α c p P`: the part `c` of `α` and the part `P` of `p` have the same position. For the classes of buildings the last two conditions are empty. -/
class PartKeys (δ : WeightSequence J) (K : Type) extends DataKeys δ K where
  Fits : K → ∀ p : Building H 3 (δ.δ 0).δ, PartData p → Prop
  partKey : K → ∀ p : Building H 3 (δ.δ 0).δ, PartData p → K
  Side : ∀ (a : K) (α : Building H 3 (δ.δ 0).δ), (part a α).idx → ∀ p : Building H 3 (δ.δ 0).δ, PartData p → Prop
  /-- (K0) -/
  mem_partKey : ∀ (a : K) (p : Building H 3 (δ.δ 0).δ) (P : PartData p), Mem a p → Fits a p P → Mem (partKey a p P) P.y
  /-- (K2): the parts of `P.y` are the parts of `p` in `P.W`, with the same keys. -/
  pieces : ∀ (a : K) (p : Building H 3 (δ.δ 0).δ) (P : PartData p), Mem a p → Fits a p P → letI := part (partKey a p P) P.y; letI := part a p
    ∃ f : P.y.floorPieces → p.floorPieces, Injective f ∧ Set.range f = {b | Building.pieceSet b ⊆ P.W} ∧
      ∀ b', key (partKey a p P) P.y b' = key a p (f b') ∧ ∃ Ψ : Building.Iso (P.y.piece b') (p.piece (f b')), ∀ z, p.pieceIncl (f b') (Ψ.φ.φ z) = P.ε (P.y.pieceIncl b' z)
  /-- a fitting part contains with a point of a part of `p` the whole part. -/
  subset_of_fits : ∀ (a : K) (p : Building H 3 (δ.δ 0).δ) (P : PartData p), Mem a p → Fits a p P → letI := part a p; ∀ b : p.floorPieces, Building.pieceBase b ∈ P.W → Building.pieceSet b ⊆ P.W
  /-- (K3) (a): **the parts of the members near `p`.** Let `p` be given on the surface of a family, `α` be isomorphic to a member, and let the part `c` of `α` consist of the points over `P.W`, where `P.l, …, P.h` are floors which are glued to one floor and are separated from the other floors. Then `P` fits, and `c` and `P` have the same position. -/
  near : ∀ (a : K) (p : Building H 3 (δ.δ 0).δ), Mem a p → ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} (Θ : Building.Iso (⟨_, B, hB⟩ : Building H 3 (δ.δ 0).δ) p)
    {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F) {N : ℕ} {L : BaseLoops B N} {β : ℝ → ℝ} {p' : (𝓕.PSp N hB) 0} (hp : IsMember 𝓕 L β p'), SameAreas (𝓕.agrees_parO p') H B.u (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p') p'.1).u →
    ∀ (α : Building H 3 (δ.δ 0).δ) (e : Building.Iso α hp.bld), Mem a α → ∀ (c : (part a α).idx) (P : PartData p), P.h ≤ p.data.top →
      (letI := part a α; ∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p'.1), 𝓕.prP p' y ∈ e.φ.φ '' Building.pieceSet c ↔ Θ.φ.φ y ∈ P.W) → GluedNextTo (B.Kept (Θ.φ.φ ⁻¹' P.W)) P.l P.h p'.1.1 →
      (letI := part a α; floorIndex p'.1.1 P.l = Building.pieceFloor c ∧ floorIndex p'.1.1 P.h = Building.pieceFloor c) → Fits a p P ∧ Side a α c p P
  /-- (K3) (b): parts with the same position and the same class have the same key. -/
  key_eq : ∀ (a : K) (α : Building H 3 (δ.δ 0).δ) (c : (part a α).idx) (p : Building H 3 (δ.δ 0).δ) (P : PartData p), Mem a α → Mem a p → Fits a p P → Side a α c p P → (letI := part a α; (α.piece c).cls) = P.y.cls → key a α c = partKey a p P


/-! ### The classes as keys -/

/-- **The classes of buildings as keys.** All parts fit, and the key of a part is its class. -/
@[reducible] instance partKeysClass (δ : WeightSequence J) : PartKeys δ (BClass H) where
  toDataKeys := dataKeysClass δ
  Fits _ _ _ := True
  partKey _ _ P := P.y.cls
  Side _ _ _ _ _ := True
  mem_partKey _ _ _ _ _ := rfl
  pieces _ _ P _ _ := by
    obtain ⟨f, h1, h2, h3⟩ := P.piecesOfPart
    exact ⟨f, h1, h2, fun b => ⟨(Building.cls_iso (h3 b).choose le_rfl (δ.δ 0).pos (δ.δ 0).lt).symm, h3 b⟩⟩
  subset_of_fits _ p P _ _ b hb := fun _ hy =>
    NodedSurface.mem_of_pieceOf_eq (X := p.data.inner) P.range.clopen (fun z z' h => P.range.node z z' (BuildingData.mem_inner_nodes.1 h)) (Eq.symm hy) hb
  near := by intros; exact ⟨trivial, trivial⟩
  key_eq _ _ _ _ _ _ _ _ _ h := h

end SFT
