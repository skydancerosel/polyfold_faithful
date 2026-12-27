import SFT.Perturbation.ProductPositionSystem

/-!
# Isomorphisms of buildings and partitions of the floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3.3.

An isomorphism of buildings maps the connected pieces of the floors to the connected pieces. For other partitions of the floors into parts this is a condition.

* `Building.Iso.CarriesParts`: the isomorphism `f : α ≅ β` maps every part of `α` onto a part of `β`.
* **`Building.exists_partsEquiv`**: such an isomorphism gives a bijection of the parts, with isomorphisms of the parts over it.
* `Building.Partition.map`: the partition of `β` which corresponds to a partition of `α`.
* `Building.InvariantParts`: the automorphisms of `α` carry the parts to parts. This holds for the connected pieces, and for a part which is distinguished by the marked points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

namespace Building

variable [T2Space Q] {δ : WeightSequence J} {α β : Building H 3 (δ.δ 0).δ}

/-- **The isomorphism `f` maps every part of `α` onto a part of `β`.** -/
def Iso.CarriesParts [α.Partition] [β.Partition] (f : Iso α β) : Prop := ∀ c : α.floorPieces, ∃ c' : β.floorPieces, ∀ y, f.φ.φ y ∈ pieceSet c' ↔ y ∈ pieceSet c

/-- Isomorphisms carry connected pieces to connected pieces. -/
theorem Iso.carriesParts (f : Iso α β) : f.CarriesParts := fun c => by
  obtain ⟨c', g, hg⟩ := exists_iso_piece_apply f c
  have h1 : range (β.pieceIncl c') = pieceSet c' := β.dom.range_incl _
  have h2 : range (α.pieceIncl c) = pieceSet c := α.dom.range_incl _
  refine ⟨c', fun y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨z, hz⟩ := h1.superset h
    obtain ⟨w, rfl⟩ := g.φ.surjective z
    rw [← f.φ.injective ((hg w).symm.trans hz)]
    exact h2.subset ⟨w, rfl⟩
  · obtain ⟨w, rfl⟩ := h2.superset h
    exact h1.subset ⟨g.φ.φ w, hg w⟩

/-- **An isomorphism which carries the parts to parts gives a bijection of the parts**, with isomorphisms of the parts over it. -/
theorem exists_partsEquiv [α.Partition] [β.Partition] (f : Iso α β) (hf : f.CarriesParts) : ∃ κ : α.floorPieces → β.floorPieces, Bijective κ ∧ ∀ c, ∃ g : Iso (α.piece c) (β.piece (κ c)), ∀ y, β.pieceIncl (κ c) (g.φ.φ y) = f.φ.φ (α.pieceIncl c y) := by
  choose κ hκ using hf
  refine ⟨κ, ⟨fun c c' h => ?_, fun d => ?_⟩, fun c => ?_⟩
  · by_contra hne
    have h1 := (hκ c _).2 (pieceBase_mem_pieceSet c)
    rw [h] at h1
    exact disjoint_left.1 (pieceSet_disjoint hne) (pieceBase_mem_pieceSet c) ((hκ c' _).1 h1)
  · obtain ⟨x, hx⟩ := f.φ.surjective (pieceBase d)
    have hx0 : ¬ α.data.IsTrivialCyl x := fun h => pieceBase_not d (hx ▸ (isTrivialCyl_iso f x).2 h)
    obtain ⟨c, hc⟩ := exists_pieceSet hx0
    refine ⟨c, ?_⟩
    by_contra hne
    exact disjoint_left.1 (pieceSet_disjoint hne) ((hκ c x).2 hc) (hx ▸ pieceBase_mem_pieceSet d)
  · have hfl : pieceFloor (κ c) = pieceFloor c := (floor_of_mem_pieceSet ((hκ c _).2 (pieceBase_mem_pieceSet c))).symm.trans (f.floor _)
    have h1 : range (β.pieceIncl (κ c)) = pieceSet (κ c) := β.dom.range_incl _
    have h2 : range (α.pieceIncl c) = pieceSet c := α.dom.range_incl _
    have hr : (fun y => f.φ.φ (α.pieceIncl c y)) '' univ = range (β.pieceIncl (κ c)) := by
      rw [h1, image_univ, range_comp' f.φ.φ, h2]
      ext y
      obtain ⟨y, rfl⟩ := f.φ.surjective y
      rw [hκ, f.φ.injective.mem_set_image]
    exact ⟨isoOfAgree (α.agree_piece c) (hfl ▸ β.agree_piece (κ c)) f hr, isoOfAgree_apply _ _ f hr⟩

/-- **The partition of `β` which corresponds to a partition of `α`** by an isomorphism. It is not an instance. -/
@[reducible] def Partition.map (P : α.Partition) (f : Iso α β) : β.Partition where
  idx := P.idx
  fintype := P.fintype
  base c := f.φ.φ (P.base c)
  set c := f.φ.symm.φ ⁻¹' P.set c
  base_mem c := by
    change f.φ.symm.φ (f.φ.φ (P.base c)) ∈ P.set c
    rw [f.φ.symm_φ_apply]; exact P.base_mem c
  isPart c := by
    have hP := P.isPart c
    have e : ∀ x, f.φ.symm.φ (f.φ.φ x) = x := f.φ.symm_φ_apply
    have hm : ∀ {x}, f.φ.φ x ∈ f.φ.symm.φ ⁻¹' P.set c ↔ x ∈ P.set c := fun {x} => by rw [mem_preimage, e]
    have hi : ∀ x y, β.data.IsIface (f.φ.φ x) (f.φ.φ y) ↔ α.data.IsIface x y := fun x y => by
      rw [← BuildingData.isIface_pull]; rw [f.rel.isIface]
    have hn : ∀ x, f.φ.φ x ∈ β.data.negAll ↔ x ∈ α.data.negAll := fun x => Set.ext_iff.1 ((BuildingData.negAll_pull (B := β.data) (e := f.φ)).symm.trans f.rel.negAll) x
    have hp : ∀ x, f.φ.φ x ∈ β.data.posAll ↔ x ∈ α.data.posAll := fun x => Set.ext_iff.1 ((BuildingData.posAll_pull (B := β.data) (e := f.φ)).symm.trans f.rel.posAll) x
    rw [f.floor]
    refine ⟨hP.clopen.preimage f.φ.symm.φ.continuous, fun x y => ?_, le_rfl, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun i h1 h2 => ?_⟩
    · obtain ⟨x, rfl⟩ := f.φ.surjective x
      obtain ⟨y, rfl⟩ := f.φ.surjective y
      rw [hm, hm]
      rintro ⟨h1, h2⟩
      rw [f.floor, f.floor] at h2
      exact hP.node x y ⟨(f.φ.mem_nodes_iff x y).1 h1, h2⟩
    · obtain ⟨x, rfl⟩ := f.φ.surjective x
      rw [hm, f.floor]; exact hP.floor_ge x
    · obtain ⟨x, rfl⟩ := f.φ.surjective x
      rw [hm, f.floor]; exact hP.floor_le x
    · obtain ⟨x, rfl⟩ := f.φ.surjective x
      rw [hm, hn, f.floor]
      exact fun h1 h2 h3 => hP.neg x h1 h2 fun w hw => fun h => h3 _ ((hi w x).2 hw) (hm.2 h)
    · obtain ⟨x, rfl⟩ := f.φ.surjective x
      rw [hm, hp, f.floor]
      exact fun h1 h2 h3 => hP.pos x h1 h2 fun w hw => fun h => h3 _ ((hi x w).2 hw) (hm.2 h)
    · obtain ⟨x, h3, h4, h5⟩ := hP.nontrivial i h1 h2
      exact ⟨f.φ.φ x, hm.2 h3, (f.floor x).trans h4, fun h => h5 ((isTrivialCyl_iso f x).1 h)⟩
  disjoint h := (P.disjoint h).preimage _
  not_cyl {c x} hx h := by
    obtain ⟨x, rfl⟩ := f.φ.surjective x
    refine P.not_cyl hx ?_
    rw [f.φ.symm_φ_apply]; exact (isTrivialCyl_iso f x).1 h
  exists_mem {x} hx := by
    obtain ⟨x, rfl⟩ := f.φ.surjective x
    obtain ⟨c, hc⟩ := P.exists_mem fun h => hx ((isTrivialCyl_iso f x).2 h)
    exact ⟨c, by rw [mem_preimage, f.φ.symm_φ_apply]; exact hc⟩

theorem Partition.map_carriesParts (P : α.Partition) (f : Iso α β) : @Iso.CarriesParts _ _ _ _ _ _ _ _ _ _ _ _ _ _ P (P.map f) f := fun c =>
  ⟨c, fun y => by change f.φ.symm.φ (f.φ.φ y) ∈ P.set c ↔ _; rw [f.φ.symm_φ_apply]; exact Iff.rfl⟩

/-- **The automorphisms of `α` carry the parts to parts.** -/
class InvariantParts (α : Building H 3 (δ.δ 0).δ) [α.Partition] : Prop where
  carries : ∀ f : Iso α α, f.CarriesParts

/-- The connected pieces are invariant. -/
instance (α : Building H 3 (δ.δ 0).δ) : α.InvariantParts := ⟨fun f => f.carriesParts⟩

end Building

end SFT
