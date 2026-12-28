import SFT.Invariance.BlockInvariants
import SFT.Invariance.PartsConverge
import SFT.Perturbation.PieceLimitsPieces

/-!
# The solutions among the parts of a building with a marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 16 and 18.

Let `p` be a building with a marked sphere, on any number of floors, and `P` a part of `p` which contains the marked points; `P.y` is this part without the floors on which it consists of trivial cylinders.

* `Building.nonempty_iso_comp_part`: the parts `b_i ⊔ c` of a part which contains the sphere `c` are parts `b_i ⊔ c` of the building.
* `PartData.nonempty_iso_block`: the block of `P.y` is the part of the block of `p` over `P`.
* `block_mem_sols`: the block of a solution is a solution.
* **`isBlockSol_of_partData`**: if `P.y` is a solution, then so are the pieces of `p` in `P` which do not lie on the floor of the sphere, for their positions, and the components `b_i ⊔ c` of the block of `p` with `b_i` in `P`.
* **`not_isEmpty_of_comp`**: if the keys of the parts `b_i ⊔ c` are not empty, then the key of the building is not empty.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. The components of a part -/

namespace Building

variable {α : Building H 3 (δ.δ 0).δ}

/-- **The parts `b_i ⊔ c` of a part which contains the marked sphere** are parts `b_i ⊔ c` of the building. -/
theorem nonempty_iso_comp_part (h : α.IsMarked) (ht : α.data.top = 0) {W : Set α.dom.S} (hp : α.data.IsPart W 0 0) (hn : ∀ x y, s(x, y) ∈ α.dom.nodes → x ∈ W → y ∈ W) (hW : α.data.sphereMark ⊆ W) (h' : (Building.part hp).IsMarked) (ht' : (Building.part hp).data.top = 0) (z : (Building.part hp).dom.S) :
    Nonempty (Iso (comp h' ht' ((Building.part hp).dom.pieceOf z)) (comp h ht (α.dom.pieceOf (Building.partIncl hp z)))) ∧ ((Building.part hp).dom.pieceOf z = sphereIdx h' ↔ α.dom.pieceOf (Building.partIncl hp z) = sphereIdx h) := by
  have hA := agree_part hp
  have hr : range (Building.partIncl hp) = W := α.dom.range_incl hp.clopen
  obtain ⟨x, hx, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  obtain ⟨x, rfl⟩ := hr.superset (hW hx)
  have hx' : x ∈ (Building.part hp).data.sphereMark := (hA.sphereMark x).1 hx
  have hs : ∀ w, (Building.part hp).dom.pieceOf w = sphereIdx h' ↔ α.dom.pieceOf (Building.partIncl hp w) = sphereIdx h := fun w => by
    rw [← pieceOf_eq_sphereIdx h' hx', ← pieceOf_eq_sphereIdx h hx]
    exact (pieceOf_partIncl_iff hp hn w x).symm
  refine ⟨⟨isoOfAgree (hA.comp (agree_part (isPart_withSphere h' ht' _))) (agree_part (isPart_withSphere h ht _)) (Iso.refl α) ?_⟩, hs z⟩
  have h1 : range (Building.partIncl (isPart_withSphere h' ht' ((Building.part hp).dom.pieceOf z))) = withSphere h' ((Building.part hp).dom.pieceOf z) := range_compIncl h' ht' _
  have h2 : range (Building.partIncl (isPart_withSphere h ht (α.dom.pieceOf (Building.partIncl hp z)))) = withSphere h (α.dom.pieceOf (Building.partIncl hp z)) := range_compIncl h ht _
  have h3 : ∀ w, Building.partIncl hp w ∈ withSphere h (α.dom.pieceOf (Building.partIncl hp z)) ↔ w ∈ withSphere h' ((Building.part hp).dom.pieceOf z) := fun w =>
    or_congr (pieceOf_partIncl_iff hp hn w z) (hs w).symm
  have h4 : ∀ a b, α.dom.pieceOf a = α.dom.pieceOf b → a ∈ W → b ∈ W := fun a b hab ha => NodedSurface.mem_of_pieceOf_eq hp.clopen hn hab ha
  rw [image_univ, h2]
  ext a
  constructor
  · rintro ⟨w, rfl⟩
    exact (h3 _).2 (h1.subset ⟨w, rfl⟩)
  · intro ha
    have h5 : a ∈ W := by
      rcases ha with ha | ha
      · exact h4 _ _ (Eq.symm ha) (hr.subset ⟨z, rfl⟩)
      · exact h4 _ _ ((pieceOf_eq_sphereIdx h hx).trans (Eq.symm ha)) (hW hx)
    obtain ⟨w, rfl⟩ := hr.superset h5
    obtain ⟨w', rfl⟩ := h1.superset ((h3 w).1 ha)
    exact ⟨w', rfl⟩

end Building

/-! ## 2. The block of a part -/

namespace PartData

variable {p : Building H 3 (δ.δ 0).δ} (P : PartData p)

/-- One floor of `P.y`, read in `p`. -/
theorem agree_floor {W : Set P.y.dom.S} {j m : ℕ} (hW : P.y.data.IsPart W j j) (hm : ∀ z ∈ W, p.data.floor (P.ε z) = m) : BuildingData.Agree (fun z => P.ε (Building.partIncl hW z)) (Building.part hW).data p.data m := by
  have hD := P.drop
  have hA := agree_part hW
  have hw : ∀ z, Building.partIncl hW z ∈ W := fun z => (P.y.dom.range_incl hW.clopen).subset ⟨z, rfl⟩
  have h0 : ∀ z, (Building.part hW).data.floor z = 0 := fun z => Nat.le_zero.1 (((Building.part hW).isBuilding.floor_le z).trans (Nat.sub_self _).le)
  have hf : ∀ z, p.data.floor (P.ε (Building.partIncl hW z)) = m := fun z => hm _ (hw z)
  have hf' : ∀ z, P.y.data.floor (Building.partIncl hW z) = j := fun z => (hW.floor_le _ (hw z)).antisymm (hW.floor_ge _ (hw z))
  refine ⟨hD.emb.comp hA.emb, fun z => by rw [hf, h0, zero_add], fun z z' => ?_, fun z x hx => ?_, fun z => (hD.mark _).trans (hA.mark z), fun z => (hD.posAll _).trans (hA.pos z), fun z => (hD.negAll _).trans (hA.neg z),
    fun z => (hA.orbit z).trans (hD.orbit _), fun z => (hA.a z).trans (hD.a _), fun z => (hA.u z).trans (hD.u _), fun z z' => ?_⟩
  · rw [← hA.nodes]
    have h1 := hD.node (Building.partIncl hW z) (Building.partIncl hW z')
    simp only [BuildingData.IsNode, hf, hf', and_true] at h1
    exact h1.symm
  · obtain ⟨w, hw⟩ := hD.node_mem P.range _ x hx
    rw [← hw] at hx ⊢
    obtain ⟨z', hz'⟩ := hA.node_mem z w ((hD.node _ _).2 hx)
    exact ⟨z', congrArg P.ε hz'⟩
  · rw [(Building.part hW).isBuilding.angle_empty z z' fun h => by have := h.2; rw [h0, h0] at this; omega, p.isBuilding.angle_empty _ _ fun h => by have := h.2; rw [hf, hf] at this; omega, preimage_empty]

variable {P} (hm : p.IsMarked) (hP : p.data.sphereMark ⊆ P.W)
include hm hP

/-- The floors of `P.y` lie below, on or above the floor of the marked sphere, as in `p`. -/
theorem position_floor (hy : P.y.IsMarked) (z : P.y.dom.S) : Position.of P.y.sphereFloor (P.y.data.floor z) = Position.of p.sphereFloor (p.data.floor (P.ε z)) := by
  have hD := P.drop
  obtain ⟨x, hx, -⟩ := hy.exists_sphere le_rfl (δ.δ 0).pos
  have h1 : p.data.Kept P.W (p.data.floor (P.ε z)) := (hD.range.subset ⟨z, rfl⟩).2.2
  have h2 : p.data.Kept P.W (p.data.floor (P.ε x)) := (hD.range.subset ⟨x, rfl⟩).2.2
  rw [← hy.floor_eq hx, ← hm.floor_eq ((hD.mem_sphereMark P.range p.isBuilding P.y.isBuilding le_rfl (δ.δ 0).pos x).2 hx), hD.floor, hD.floor]
  rcases lt_trichotomy (p.data.floor (P.ε z)) (p.data.floor (P.ε x)) with h | h | h
  · rw [Position.of_lt h, Position.of_lt (BuildingData.rank_lt h h1)]
  · rw [h, Position.of_self, Position.of_self]
  · rw [Position.of_gt h, Position.of_gt (BuildingData.rank_lt h h2)]

theorem isPart_block : p.block.data.IsPart (Building.partIncl (p.isPart_floorPart p.sphereFloor_le) ⁻¹' P.W) 0 0 := by
  have hA := agree_part (p.isPart_floorPart p.sphereFloor_le)
  refine hm.isMarked_block.isPart_of_isClopen (top_floorBlock _) (P.range.clopen.preimage hA.emb.emb.continuous) (fun x y hxy hx => ?_) ?_
  · refine P.range.node _ _ ⟨(hA.nodes x y).2 hxy, ?_⟩ hx
    rw [hA.floor, hA.floor, show p.block.data.floor x = 0 from Nat.le_zero.1 ((p.block.isBuilding.floor_le x).trans (top_floorBlock _).le), show p.block.data.floor y = 0 from Nat.le_zero.1 ((p.block.isBuilding.floor_le y).trans (top_floorBlock _).le)]
  · obtain ⟨x, hx, -⟩ := hm.isMarked_block.exists_sphere le_rfl (δ.δ 0).pos
    exact ⟨x, hP ((hA.sphereMark x).2 hx)⟩

/-- **The block of `P.y` is the part of the block of `p` over `P`.** -/
theorem nonempty_iso_block (hy : P.y.IsMarked) : Nonempty (Building.Iso P.y.block (Building.part (isPart_block hm hP))) := by
  have hD := P.drop
  have hA := agree_part (p.isPart_floorPart p.sphereFloor_le)
  have hfl : ∀ z, P.ε z ∈ p.floorPart p.sphereFloor ↔ z ∈ P.y.floorPart P.y.sphereFloor := fun z => by
    refine and_congr ?_ (not_congr (hD.trivial z).symm)
    rw [← Position.of_eq_block, ← position_floor hm hP hy, Position.of_eq_block]
  have h1 := P.agree_floor (P.y.isPart_floorPart P.y.sphereFloor_le) (m := p.sphereFloor) fun z hz => ((hfl z).2 hz).1
  have h2 := hA.comp (agree_part (isPart_block hm hP))
  rw [zero_add] at h2
  refine ⟨isoOfAgree h1 h2 (Building.Iso.refl p) ?_⟩
  have e1 : Set.range (Building.partIncl (P.y.isPart_floorPart P.y.sphereFloor_le)) = P.y.floorPart P.y.sphereFloor := P.y.dom.range_incl _
  have e2 : Set.range (Building.partIncl (p.isPart_floorPart p.sphereFloor_le)) = p.floorPart p.sphereFloor := p.dom.range_incl _
  have e3 : Set.range (Building.partIncl (isPart_block hm hP)) = _ := p.block.dom.range_incl _
  rw [image_univ]
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    have h3 := (hfl _).2 (e1.subset ⟨w, rfl⟩)
    obtain ⟨v, hv⟩ := e2.superset h3
    obtain ⟨v', rfl⟩ := e3.superset (show v ∈ _ from (show Building.partIncl (p.isPart_floorPart p.sphereFloor_le) v ∈ P.W from hv ▸ (hD.range.subset ⟨_, rfl⟩).1))
    exact ⟨v', hv⟩
  · rintro ⟨v, rfl⟩
    have h3 : Building.partIncl (p.isPart_floorPart p.sphereFloor_le) (Building.partIncl (isPart_block hm hP) v) ∈ P.W := e3.subset ⟨v, rfl⟩
    have h4 := e2.subset ⟨Building.partIncl (isPart_block hm hP) v, rfl⟩
    obtain ⟨z, hz⟩ := hD.range.superset ⟨h3, P.range.floor_le _ h3, _, h3, rfl, h4.2⟩
    obtain ⟨w, rfl⟩ := e1.superset ((hfl z).1 (hz ▸ h4))
    exact ⟨w, hz⟩

end PartData

/-! ## 3. Solutions -/

attribute [local instance] markedDataKeys

variable {𝒟 : Position × BClass H → ClassData δ} {R : CRRep δ} {t : ℝ}

/-- The pieces of a solution for the key of a block, on the floors away from the marked sphere, are solutions for their positions. -/
theorem piece_mem_sols {y : Building H 3 (δ.δ 0).δ} (hy : (buildingClass δ y, t) ∈ (𝒟 (.block, y.cls)).sols) (hg : IsGood R stdRho 𝒟 ((.block, y.cls) : Position × BClass H)) (b : y.floorPieces) (hb : pieceFloor b ≠ y.sphereFloor) :
    (buildingClass δ (y.piece b), t) ∈ (𝒟 (.of y.sphereFloor (pieceFloor b), (y.piece b).cls)).sols := by
  rcases top_eq_zero_or_mem_prodSols hg hy with ⟨-, h1⟩ | h1
  · exact absurd ((Nat.le_zero.1 ((y.isBuilding.floor_le _).trans h1.le)).trans (Nat.le_zero.1 (y.sphereFloor_le.trans h1.le)).symm) hb
  · exact (mem_prodSols.1 h1).2.2.2 (some ⟨b, hb⟩)

/-- **The block of a solution is a solution.** -/
theorem block_mem_sols {y : Building H 3 (δ.δ 0).δ} (hy : (buildingClass δ y, t) ∈ (𝒟 (.block, y.cls)).sols) (hg : IsGood R stdRho 𝒟 ((.block, y.cls) : Position × BClass H)) : (buildingClass δ y.block, t) ∈ (𝒟 (.block, y.block.cls)).sols := by
  have hm : y.IsMarked := (mem_of_mem_sols hg hy).1 rfl
  rcases top_eq_zero_or_mem_prodSols hg hy with ⟨-, h1⟩ | h1
  · obtain ⟨f⟩ := (hm.formClass_block h1 y.cr).1
    rwa [← cls_eq_of_iso f, buildingClass_eq.2 ⟨f⟩]
  · have h2 := (mem_prodSols.1 h1).2.2.2 none
    obtain ⟨f⟩ := nonempty_iso_block y
    change (_, t) ∈ (𝒟 (Position.of _ (y.data.floor (y.blockPartition.base none)), _)).sols at h2
    rw [floor_base_none, Position.of_self, cls_eq_of_iso f, ← buildingClass_eq.2 ⟨f⟩] at h2
    exact h2

/-- **The solutions among the parts of `p`, from one part `P` which contains the marked sphere.** Let `P.y` be a solution for its key. Then `p` is holomorphic on the marked sphere; the pieces of `p` in `P` off the floor of the sphere are solutions for their positions; and the parts `b_i ⊔ c` of the block of `p` with `b_i` in `P` are solutions. -/
theorem isBlockSol_of_partData {p : Building H 3 (δ.δ 0).δ} (hm : p.IsMarked) (P : PartData p) (hP : p.data.sphereMark ⊆ P.W) (hs : (buildingClass δ P.y, t) ∈ (𝒟 (.block, P.y.cls)).sols) (hg : IsGood R stdRho 𝒟 ((.block, P.y.cls) : Position × BClass H)) (hS : HasBlockSols 𝒟 P.y.block.cls) :
    t ∈ Icc (0 : ℝ) 1 ∧ SphereZero p.block.cr ∧ (∀ b : p.floorPieces, pieceFloor b ≠ p.sphereFloor → pieceSet b ⊆ P.W → (buildingClass δ (p.piece b), t) ∈ (𝒟 (.of p.sphereFloor (pieceFloor b), (p.piece b).cls)).sols) ∧
      ∀ x : p.block.dom.S, Building.partIncl (p.isPart_floorPart p.sphereFloor_le) x ∈ P.W → p.block.dom.pieceOf x ≠ sphereIdx hm.isMarked_block →
        (buildingClass δ (comp hm.isMarked_block (top_floorBlock _) (p.block.dom.pieceOf x)), t) ∈ (𝒟 (.block, (comp hm.isMarked_block (top_floorBlock _) (p.block.dom.pieceOf x)).cls)).sols := by
  have hy : P.y.IsMarked := (mem_of_mem_sols hg hs).1 rfl
  have hD := P.drop
  have hA := agree_part (p.isPart_floorPart p.sphereFloor_le)
  obtain ⟨f⟩ := P.nonempty_iso_block hm hP hy
  have hp := PartData.isPart_block hm hP
  have hW : p.block.data.sphereMark ⊆ Building.partIncl (p.isPart_floorPart p.sphereFloor_le) ⁻¹' P.W := fun x hx => hP ((hA.sphereMark x).2 hx)
  have hn : ∀ x y, s(x, y) ∈ p.block.dom.nodes → x ∈ Building.partIncl (p.isPart_floorPart p.sphereFloor_le) ⁻¹' P.W → y ∈ Building.partIncl (p.isPart_floorPart p.sphereFloor_le) ⁻¹' P.W := fun x y hxy hx => by
    refine hp.node x y ⟨hxy, ?_⟩ hx
    rw [show p.block.data.floor x = 0 from Nat.le_zero.1 ((p.block.isBuilding.floor_le x).trans (top_floorBlock _).le), show p.block.data.floor y = 0 from Nat.le_zero.1 ((p.block.isBuilding.floor_le y).trans (top_floorBlock _).le)]
  have hC : (Building.part hp).IsMarked := hy.isMarked_block.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have htC : (Building.part hp).data.top = 0 := Nat.sub_self _
  have h1 := block_mem_sols hs hg
  rw [buildingClass_eq.2 ⟨f⟩] at h1
  obtain ⟨h2, h3, h4⟩ := (hS _ hC htC t (cls_eq_of_iso f)).1 h1
  refine ⟨h2, ?_, fun b hb hbW => ?_, fun x hx hxs => ?_⟩
  · rw [← resPart_cr hp, sphereZero_resPart hp hW] at h3
    exact h3
  · obtain ⟨g, -, h6, h7⟩ := P.piecesOfPart
    obtain ⟨b', rfl⟩ := h6.superset hbW
    obtain ⟨Ψ, hΨ⟩ := h7 b'
    have h8 : Position.of P.y.sphereFloor (pieceFloor b') = Position.of p.sphereFloor (pieceFloor (g b')) := by
      obtain ⟨z, -, -⟩ := (P.y.piece b').isBuilding.nontrivial 0 (Nat.zero_le _)
      have a1 : P.y.data.floor (P.y.pieceIncl b' z) = pieceFloor b' := floor_of_mem_pieceSet ((P.y.dom.range_incl _).subset ⟨z, rfl⟩)
      have a2 : p.data.floor (p.pieceIncl (g b') (Ψ.φ.φ z)) = pieceFloor (g b') := floor_of_mem_pieceSet ((p.dom.range_incl _).subset ⟨_, rfl⟩)
      rw [← a1, ← a2, hΨ, PartData.position_floor hm hP hy]
    have h9 := piece_mem_sols hs hg b' fun h => hb (Position.of_eq_block.1 (h8.symm.trans (Position.of_eq_block.2 h)))
    rwa [h8, buildingClass_eq.2 ⟨Ψ⟩, ← cls_eq_of_iso Ψ] at h9
  · obtain ⟨z, rfl⟩ := (p.block.dom.range_incl hp.clopen).superset hx
    obtain ⟨⟨g⟩, h5⟩ := nonempty_iso_comp_part hm.isMarked_block (top_floorBlock _) hp hn hW hC htC z
    have h6 := h4 _ fun h => hxs (h5.1 h)
    rwa [buildingClass_eq.2 ⟨g⟩, ← cls_eq_of_iso g] at h6

/-! ## 4. The key of a building whose parts have keys which are not empty -/

open Classical in
/-- **If the keys of the parts `b_i ⊔ c` are not empty, then the key of the building is not empty.** -/
theorem not_isEmpty_of_comp {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) (hne : ∀ i, i ≠ sphereIdx h → ¬ Position.Empty δ .block (comp h ht i).cls) : ¬ Position.Empty δ .block α.cls := by
  let _ : Fintype α.dom.PieceIdx := Fintype.ofFinite _
  let A : Finset α.dom.PieceIdx := Finset.univ.erase (sphereIdx h)
  have hA : ∀ i, i ∈ A ↔ i ≠ sphereIdx h := fun i => by simp [A]
  have h0 := fun i hi => maxHeight_comp_ne_zero h ht hi (hne i hi)
  have h1 := sum_maxHeight_comp_le h ht A hA h0
  have h2 : (A.card : ℕ∞) ≤ maxHeight δ α.bInv := by
    refine le_trans ?_ h1
    calc (A.card : ℕ∞) = ∑ _i ∈ A, (1 : ℕ∞) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => Order.one_le_iff_ne_zero.2 (h0 i ((hA i).1 hi))
  have h3 : A.card + 1 = Nat.card α.dom.PieceIdx := by rw [Nat.card_eq_fintype_card, Finset.card_erase_add_one (Finset.mem_univ _)]; rfl
  simp only [Position.Empty, not_not, bInv_cls]
  refine ⟨?_, ?_⟩
  · rcases A.eq_empty_or_nonempty with h4 | ⟨i, hi⟩
    · left
      rw [bInv_eq_sum h ht A hA, h4, Finset.sum_empty]
    · right
      intro h5
      rw [h5] at h2
      exact (Finset.card_pos.2 ⟨i, hi⟩).ne' (by exact_mod_cast le_antisymm h2 zero_le)
  · rw [numParts_cls, card_type_eq, ← h3]
    push_cast
    exact add_le_add h2 le_rfl

end SFT
