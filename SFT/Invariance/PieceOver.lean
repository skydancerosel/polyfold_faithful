import SFT.Invariance.PartSolutions
import SFT.Invariance.MarkedKeys

/-!
# The pieces of a part, in the pieces of the building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 13 and §18.3.

Let `P` be a part of `p` which contains the marked sphere, and let `p` and `P.y` be divided into the block with the marked sphere and the connected pieces of the other floors.

* `PartData.PieceOver`: an injective map `f` of the pieces of `P.y` to the pieces of `p`, such that the `k`-th piece of `P.y` lies in the piece `f(k)` of `p` and is its intersection with `P`.
* **`PartData.exists_pieceOver`**: it exists, with the block over the block, and all other pieces of `P.y` are pieces of `p`.
* `PartData.PieceOver.isPart`, `PartData.PieceOver.exists_iso`: the intersection of the piece `f(k)` with `P` is a part, and it is isomorphic to the `k`-th piece of `P.y` by the inclusion `ε`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

namespace PartData

variable {p : Building H 3 (δ.δ 0).δ} (P : PartData p)

/-- **The pieces of `P.y` over the pieces of `p`.** -/
structure PieceOver [p.Partition] [P.y.Partition] (f : P.y.floorPieces → p.floorPieces) : Prop where
  inj : Injective f
  mem : ∀ k z, P.ε (P.y.pieceIncl k z) ∈ Building.pieceSet (f k)
  exists_mem : ∀ b, ∀ w ∈ Building.pieceSet b, w ∈ P.W → ∃ k z, f k = b ∧ P.ε (P.y.pieceIncl k z) = w

namespace PieceOver

variable {P} [p.Partition] [P.y.Partition] {f : P.y.floorPieces → p.floorPieces} (hf : P.PieceOver f)

/-- The intersection of the piece `b` of `p` with `P`. -/
def _root_.SFT.PartData.over (P : PartData p) (b : p.floorPieces) : Set (p.piece b).dom.S := {w | p.pieceIncl b w ∈ P.W}

include hf in
theorem mem_over_iff {k : P.y.floorPieces} {w : (p.piece (f k)).dom.S} : w ∈ P.over (f k) ↔ ∃ z, P.ε (P.y.pieceIncl k z) = p.pieceIncl (f k) w := by
  constructor
  · intro h
    obtain ⟨k', z, h1, h2⟩ := hf.exists_mem (f k) _ ((p.dom.range_incl _).subset ⟨w, rfl⟩) h
    obtain rfl := hf.inj h1
    exact ⟨z, h2⟩
  · rintro ⟨z, hz⟩
    have h := (P.drop.range.subset ⟨P.y.pieceIncl k z, rfl⟩).1
    rw [hz] at h
    exact h

include hf in
/-- **The intersection of the piece `f(k)` with `P` is a part.** -/
theorem isPart (k : P.y.floorPieces) : (p.piece (f k)).data.IsPart (P.over (f k)) 0 0 := by
  have hA := p.agree_piece (f k)
  have h0 : ∀ z, (p.piece (f k)).data.floor z = 0 := fun z => Nat.le_zero.1 (((p.piece (f k)).isBuilding.floor_le z).trans (Nat.sub_self _).le)
  refine ⟨P.range.clopen.preimage hA.emb.emb.continuous, fun x y hxy hx => ?_, le_rfl, fun _ _ => Nat.zero_le _, fun x _ => (h0 x).le, fun z _ _ _ => h0 z, fun z _ _ _ => h0 z, fun j _ hj => ?_⟩
  · refine P.range.node _ _ ⟨(hA.nodes x y).2 hxy.1, ?_⟩ hx
    rw [hA.floor, hA.floor, h0, h0]
  · obtain ⟨z, -, -⟩ := (P.y.piece k).isBuilding.nontrivial 0 (Nat.zero_le _)
    obtain ⟨w, hw⟩ := (p.dom.range_incl (isPart_pieceSet (f k)).clopen).superset (hf.mem k z)
    exact ⟨w, hf.mem_over_iff.2 ⟨z, hw.symm⟩, (h0 w).trans (Nat.le_zero.1 hj).symm, not_cyl_piece (f k) w⟩

include hf in
/-- **The `k`-th piece of `P.y` is the intersection of the piece `f(k)` with `P`.** -/
theorem exists_iso (k : P.y.floorPieces) : ∃ g : Building.Iso (P.y.piece k) (Building.part (hf.isPart k)), ∀ z, p.pieceIncl (f k) (Building.partIncl (hf.isPart k) (g.φ.φ z)) = P.ε (P.y.pieceIncl k z) := by
  have hr : ∀ z, P.ε (P.y.pieceIncl k z) ∈ Building.pieceSet (f k) := hf.mem k
  have h1 := P.agree_floor (isPart_pieceSet k) (m := pieceFloor (f k)) fun z hz => by
    obtain ⟨w, rfl⟩ := (P.y.dom.range_incl (isPart_pieceSet k).clopen).superset hz
    exact floor_of_mem_pieceSet (hr w)
  have h2 := (p.agree_piece (f k)).comp (agree_part (hf.isPart k))
  rw [zero_add] at h2
  have e3 : Set.range (Building.partIncl (hf.isPart k)) = P.over (f k) := (p.piece (f k)).dom.range_incl _
  have h3 : (fun z => (Building.Iso.refl p).φ.φ (P.ε (P.y.pieceIncl k z))) '' univ = Set.range fun z => p.pieceIncl (f k) (Building.partIncl (hf.isPart k) z) := by
    rw [image_univ]
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨v, hv⟩ := (p.dom.range_incl (isPart_pieceSet (f k)).clopen).superset (hr w)
      obtain ⟨v', rfl⟩ := e3.superset (hf.mem_over_iff.2 ⟨w, hv.symm⟩)
      exact ⟨v', hv⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨z, hz⟩ := hf.mem_over_iff.1 (e3.subset ⟨v, rfl⟩)
      exact ⟨z, hz⟩
  exact ⟨isoOfAgree h1 h2 (Building.Iso.refl p) h3, isoOfAgree_apply h1 h2 (Building.Iso.refl p) h3⟩

end PieceOver

/-- **The pieces of a part which contains the marked sphere**, for the partitions with one block. -/
theorem exists_pieceOver (hm : p.IsMarked) (hP : p.data.sphereMark ⊆ P.W) (hy : P.y.IsMarked) : letI := p.blockPartition; letI := P.y.blockPartition
    ∃ f : P.y.floorPieces → p.floorPieces, P.PieceOver f ∧ f none = none ∧ (∀ k, Position.of P.y.sphereFloor (pieceFloor k) = Position.of p.sphereFloor (pieceFloor (f k))) ∧ ∀ k, k ≠ none → f k ≠ none ∧ P.over (f k) = univ ∧ (p.piece (f k)).cls.IsConn := by
  classical
  obtain ⟨g, g1, g2, g3⟩ := P.piecesOfPart
  have hD := P.drop
  have hpos := position_floor hm hP hy
  have h1 : ∀ c, Position.of P.y.sphereFloor (pieceFloor c) = Position.of p.sphereFloor (pieceFloor (g c)) := fun c => by
    obtain ⟨Ψ, hΨ⟩ := g3 c
    obtain ⟨z, -, -⟩ := (P.y.piece c).isBuilding.nontrivial 0 (Nat.zero_le _)
    have a1 : P.y.data.floor (P.y.pieceIncl c z) = pieceFloor c := floor_of_mem_pieceSet ((P.y.dom.range_incl _).subset ⟨z, rfl⟩)
    have a2 : p.data.floor (p.pieceIncl (g c) (Ψ.φ.φ z)) = pieceFloor (g c) := floor_of_mem_pieceSet ((p.dom.range_incl _).subset ⟨_, rfl⟩)
    rw [← a1, ← a2, hΨ, hpos]
  have h2 : ∀ c, pieceFloor c ≠ P.y.sphereFloor → pieceFloor (g c) ≠ p.sphereFloor := fun c hc h => hc (Position.of_eq_block.1 ((h1 c).trans (Position.of_eq_block.2 h)))
  have h3 : ∀ c, Building.pieceSet (g c) ⊆ P.W := fun c => g2.subset ⟨c, rfl⟩
  have hfl : ∀ z, P.ε z ∈ p.floorPart p.sphereFloor ↔ z ∈ P.y.floorPart P.y.sphereFloor := fun z => by
    refine and_congr ?_ (not_congr (hD.trivial z).symm)
    rw [← Position.of_eq_block, ← hpos, Position.of_eq_block]
  have r0 : ∀ c, Set.range (p.pieceIncl c) = Building.pieceSet c := fun c => p.dom.range_incl _
  have r1 : ∀ c, Set.range (P.y.pieceIncl c) = Building.pieceSet c := fun c => P.y.dom.range_incl _
  have r2 : ∀ c, (p.piece (g c)).cls.IsConn := fun c => cls_pieceBuilding_isConn (g c)
  have key : ∀ b : p.floorPieces, pieceFloor b ≠ p.sphereFloor → ∀ w ∈ Building.pieceSet b, w ∈ P.W → ∃ c, ∃ _ : pieceFloor c ≠ P.y.sphereFloor, ∃ z, g c = b ∧ P.ε (P.y.pieceIncl c z) = w := fun b hb w hw hW => by
    obtain ⟨z, rfl⟩ := hD.range.superset ⟨hW, P.range.floor_le _ hW, w, hW, rfl, not_isTrivialCyl_of_mem_pieceSet hw⟩
    obtain ⟨c, hc⟩ := exists_pieceSet fun h => not_isTrivialCyl_of_mem_pieceSet hw ((hD.trivial z).1 h)
    obtain ⟨z, rfl⟩ := (r1 c).superset hc
    obtain ⟨Ψ, hΨ⟩ := g3 c
    have h4 : g c = b := by
      by_contra hne
      exact disjoint_left.1 (pieceSet_disjoint hne) ((r0 _).subset ⟨_, hΨ z⟩) hw
    exact ⟨c, fun h => hb (h4 ▸ Position.of_eq_block.1 ((h1 c).symm.trans (Position.of_eq_block.2 h))), z, h4, rfl⟩
  let _ := p.blockPartition
  let _ := P.y.blockPartition
  let f : P.y.blockPartition.idx → p.blockPartition.idx := Option.map fun c => ⟨g c.1, h2 c.1 c.2⟩
  refine ⟨f, ⟨Option.map_injective fun c c' h => Subtype.ext (g1 (congrArg Subtype.val h)), ?_, ?_⟩, rfl, ?_, ?_⟩
  · rintro (_ | c) z
    · exact (hfl _).2 ((P.y.dom.range_incl _).subset ⟨z, rfl⟩)
    · obtain ⟨Ψ, hΨ⟩ := g3 c.1
      exact (r0 (g c.1)).subset ⟨_, hΨ z⟩
  · rintro (_ | b) w hw hW
    · have hw : w ∈ p.floorPart p.sphereFloor := hw
      obtain ⟨z, rfl⟩ := hD.range.superset ⟨hW, P.range.floor_le _ hW, w, hW, rfl, hw.2⟩
      obtain ⟨z, rfl⟩ := (P.y.dom.range_incl (P.y.isPart_floorPart P.y.sphereFloor_le).clopen).superset ((hfl z).1 hw)
      exact ⟨none, z, rfl, rfl⟩
    · obtain ⟨c, h5, z, h4, h6⟩ := key b.1 b.2 w hw hW
      exact ⟨some ⟨c, h5⟩, z, congrArg some (Subtype.ext h4), h6⟩
  · rintro (_ | c)
    · exact (Position.of_eq_block.2 floor_base_none).trans (Position.of_eq_block.2 floor_base_none).symm
    · exact h1 c.1
  · rintro (_ | c) hc
    · exact absurd rfl hc
    · refine ⟨Option.some_ne_none _, eq_univ_of_forall fun w => h3 c.1 ((r0 _).subset ⟨w, rfl⟩), ?_⟩
      exact r2 c.1

end PartData

end SFT
