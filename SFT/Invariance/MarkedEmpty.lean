import SFT.Invariance.MarkedLaws

/-!
# The invariants of blocks which occur

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 13.

Let `α = b ⊔ c` be a building with a marked sphere `c`. The condition `BlockCond δ v m` on the invariant `v` of `b` and the number `m` of the connected parts of `α` says that `b` is empty or that there is a holomorphic building with the invariant `v`, and that `m` is at most the largest height for `v`, plus `1` for the sphere.

* `Building.exists_punct_of_trivial`: a connected part of a building which consists of trivial cylinders has the invariant of one trivial cylinder. So a building with a marked sphere has no such part (`Building.IsMarked.exists_not_isTrivialCyl`).
* **`Building.IsMarked.blockCond_of_isHolomorphic`**: the condition holds for the holomorphic buildings with a marked sphere.
* **`Building.IsMarked.blockCond_of_parts`**: it holds for `α` if it holds for the block and if the pieces on the other floors have the invariants of holomorphic buildings.
* **`finite_cls_of_blockCond`**: the classes with a given invariant which satisfy the condition are finitely many.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

namespace Building

/-! ## 1. Connected parts which consist of trivial cylinders -/

section Trivial

variable {k : ℕ} {δ : OrbitsStar H → ℝ} {α : Building H k δ}

/-- **The trivial cylinders above a negative puncture** `q` of a connected part which consists of trivial cylinders: their union `U` is closed under the nodal pairs, up to `q`, it contains one positive puncture of the building, with the orbit of `q`, and no negative puncture of the building except possibly `q`. -/
theorem exists_chain_above {d : α.dom.PieceIdx} (h : ∀ x, α.dom.pieceOf x = d → α.data.IsTrivialCyl x) :
    ∀ (m : ℕ) (q : α.dom.S), q ∈ α.data.negAll → α.dom.pieceOf q = d → α.data.top - α.data.floor q = m →
      ∃ (U : Set α.dom.S) (z : α.dom.S), IsClopen U ∧ q ∈ U ∧ (∀ x ∈ U, α.dom.pieceOf x = d) ∧ (∀ a b, s(a, b) ∈ α.dom.nodes → a ∈ U → a ≠ q → b ∈ U) ∧ α.data.pos ∩ U = {z} ∧ (∀ w ∈ α.data.neg, w ∈ U → w = q) ∧ α.data.orbit z = α.data.orbit q := by
  have hB := α.isBuilding
  have hl : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  have hcd : ∀ q, α.dom.pieceOf q = d → ∀ x ∈ connectedComponent q, α.dom.pieceOf x = d := fun q hq x hx =>
    (isPreconnected_connectedComponent (x := q)).subset_isClopen (α.dom.isClopen_piece d) ⟨q, mem_connectedComponent, hq⟩ hx
  intro m
  induction m with
  | zero =>
    intro q hq hqd hm
    obtain ⟨z, hz, z', hz', hzc, hzc', -, ho, hu, hu'⟩ := (h q hqd).exists_punct hB
    have hqz : q = z' := hu' q hq mem_connectedComponent
    have hzp : z ∈ α.data.pos := hz.resolve_right fun ⟨w, hw⟩ => by
      have h1 := hw.2; have h2 := hB.floor_le w; have h3 := hB.floor_component hzc; omega
    refine ⟨connectedComponent q, z, ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩, mem_connectedComponent, hcd q hqd, fun a b hab ha haq => ?_, ?_, fun w hw hwq => (hu' w (.inl hw) hwq).trans hqz.symm, by rw [ho, hqz]⟩
    · exfalso
      have hat : α.data.IsTrivialCyl a := (h q hqd).of_mem ha
      rcases hB.floor_node a b hab with h1 | h1 | h1
      · exact hB.not_isTrivialCyl_of_isNode ⟨hab, h1⟩ hat
      · obtain rfl := hu a (.inr ⟨b, h1⟩) ha
        exact disjoint_left.1 hB.free_nodal (.inr hzp) h1.mem_nodalPts.1
      · exact haq ((hu' a (.inr ⟨b, h1⟩) ha).trans hqz.symm)
    · exact Subset.antisymm (fun w hw => hu w (.inl hw.1) hw.2) (singleton_subset_iff.2 ⟨hzp, hzc⟩)
  | succ m ih =>
    intro q hq hqd hm
    obtain ⟨z, hz, z', hz', hzc, hzc', -, ho, hu, hu'⟩ := (h q hqd).exists_punct hB
    have hqz : q = z' := hu' q hq mem_connectedComponent
    have hf := hB.floor_component hzc
    obtain ⟨w, hw⟩ : ∃ w, α.data.IsIface z w := hz.resolve_left fun h1 => by have h2 := hB.floor_pos z h1; omega
    have hzd : α.dom.pieceOf z = d := hcd q hqd z hzc
    obtain ⟨U, y, hU, hwU, hUd, hUn, hUp, hUm, hUo⟩ := ih w (.inr ⟨z, hw⟩) ((α.dom.pieceOf_eq hw.1).symm.trans hzd) (by have := hw.2; omega)
    refine ⟨connectedComponent q ∪ U, y, .union ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩ hU, .inl mem_connectedComponent, fun x hx => hx.elim (hcd q hqd x) (hUd x), ?_, ?_, ?_, ?_⟩
    · rintro a b hab (ha | ha) haq
      · have hat : α.data.IsTrivialCyl a := (h q hqd).of_mem ha
        rcases hB.floor_node a b hab with h1 | h1 | h1
        · exact (hB.not_isTrivialCyl_of_isNode ⟨hab, h1⟩ hat).elim
        · obtain rfl := hu a (.inr ⟨b, h1⟩) ha
          exact .inr (h1.eq_right hw ▸ hwU)
        · exact (haq ((hu' a (.inr ⟨b, h1⟩) ha).trans hqz.symm)).elim
      · by_cases haw : a = w
        · subst haw
          refine .inl ?_
          have h1 : s(a, z) ∈ α.dom.nodes := by rw [Sym2.eq_swap]; exact hw.1
          rwa [show b = z from BuildingData.eq_of_nodes hab h1]
        · exact .inr (hUn a b hab ha haw)
    · rw [inter_union_distrib_left, hUp, show α.data.pos ∩ connectedComponent q = ∅ from eq_empty_of_forall_notMem fun x hx => ?_, empty_union]
      obtain rfl := hu x (.inl hx.1) hx.2
      exact disjoint_left.1 hB.free_nodal (.inr hx.1) hw.mem_nodalPts.1
    · rintro x hx (hxq | hxU)
      · exact (hu' x (.inl hx) hxq).trans hqz.symm
      · obtain rfl := hUm x hx hxU
        exact (disjoint_left.1 hB.free_nodal (.inl (.inl hx)) hw.mem_nodalPts.2).elim
    · rw [hUo, ← hB.orbit_iface z w hw, ho, hqz]

/-- **A connected part which consists of trivial cylinders has the invariant of one trivial cylinder.** -/
theorem connInv_of_trivial [T2Space Q] [CompactSpace Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {d : α.dom.PieceIdx} (h : ∀ x, α.dom.pieceOf x = d → α.data.IsTrivialCyl x) : ∃ P, α.connInv d = Invariants.cyl {P} := by
  have hB := α.isBuilding
  obtain ⟨q, hq, hqd⟩ := exists_neg_of_trivial α d h
  obtain ⟨U, z, hU, hqU, hd, hn, hp, hm, ho⟩ := exists_chain_above h _ q (.inl hq) hqd rfl
  have hsub : α.connSet d ⊆ U := fun x hx => NodedSurface.mem_of_pieceOf_eq hU (fun a b hab ha => hn a b hab ha fun haq => disjoint_left.1 hB.free_nodal (.inl (.inl hq)) (haq ▸ ⟨_, hab, Sym2.mem_mk_left _ _⟩)) (hqd.trans (show α.dom.pieceOf x = d from hx).symm) hqU
  have e1 : α.data.neg ∩ α.connSet d = {q} := Subset.antisymm (fun w hw => hm w hw.1 (hsub hw.2)) (singleton_subset_iff.2 ⟨hq, hqd⟩)
  have e2 : α.data.pos ∩ α.connSet d = {z} := by
    refine Subset.antisymm (fun w hw => hp.subset ⟨hw.1, hsub hw.2⟩) (singleton_subset_iff.2 ⟨(hp.superset rfl).1, hd z (hp.superset rfl).2⟩)
  refine ⟨α.data.orbit q, ?_⟩
  rw [connInv, e1, e2, labels_singleton, labels_singleton, ho, hB.partInv_trivial hk hδ (α.isClopen_connSet d) fun y hy => h y hy]
  rfl

end Trivial

/-! ## 2. The number of the connected parts -/

section Marked

variable {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J} {α β : Building H 3 (δ.δ 0).δ}

/-- **Every connected part of a building with a marked sphere has a point which does not lie on a trivial cylinder.** -/
theorem IsMarked.exists_not_isTrivialCyl (h : α.IsMarked) (d : α.dom.PieceIdx) : ∃ x, α.dom.pieceOf x = d ∧ ¬ α.data.IsTrivialCyl x := by
  by_contra h1
  push Not at h1
  obtain ⟨P, hP⟩ := connInv_of_trivial le_rfl (δ.δ 0).pos h1
  exact h.no_cyl d P hP

/-- The points of a connected piece of a floor lie in the connected part of its base point. -/
theorem pieceOf_of_mem {c : α.floorPieces} {x : α.dom.S} (hx : x ∈ pieceSet c) : α.dom.pieceOf x = α.dom.pieceOf (pieceBase c) := SFT.pieceSet_subset (d := α.dom.pieceOf (pieceBase c)) rfl hx

theorem card_type_eq (α : Building H 3 (δ.δ 0).δ) : Multiset.card α.type.1 = Nat.card α.dom.PieceIdx := genera_card α.dom

/-- With a marked sphere the number of the connected parts is at most the number of the connected pieces of the floors. -/
theorem IsMarked.card_le_floorPieces (h : α.IsMarked) : Multiset.card α.type.1 ≤ Fintype.card α.floorPieces := by
  rw [card_type_eq, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_surjective (fun c : α.floorPieces => α.dom.pieceOf (pieceBase c)) fun d => ?_
  obtain ⟨x, hx, ht⟩ := h.exists_not_isTrivialCyl d
  obtain ⟨c, hc⟩ := exists_pieceSet ht
  exact ⟨c, (pieceOf_of_mem hc).symm.trans hx⟩

/-- **The connected parts of a building with a marked sphere** are at most those of the block and the pieces on the other floors. -/
theorem IsMarked.card_le_block (h : α.IsMarked) : Multiset.card α.type.1 ≤ Multiset.card α.block.type.1 + α.otherPieces.card := by
  classical
  have hp := α.isPart_floorPart α.sphereFloor_le
  have hA := agree_part hp
  have h1 : ∀ d : α.dom.PieceIdx, ∃ t : α.block.dom.PieceIdx ⊕ α.otherPieces, (∃ y, t = .inl (α.block.dom.pieceOf y) ∧ α.dom.pieceOf (partIncl hp y) = d) ∨ ∃ p : α.otherPieces, t = .inr p ∧ α.dom.pieceOf (pieceBase p.1) = d := fun d => by
    obtain ⟨x, hx, ht⟩ := h.exists_not_isTrivialCyl d
    by_cases hf : α.data.floor x = α.sphereFloor
    · obtain ⟨y, rfl⟩ : x ∈ range (partIncl hp) := by rw [show range (partIncl hp) = _ from α.dom.range_incl hp.clopen]; exact ⟨hf, ht⟩
      exact ⟨_, .inl ⟨y, rfl, hx⟩⟩
    · obtain ⟨c, hc⟩ := exists_pieceSet ht
      exact ⟨_, .inr ⟨⟨c, mem_otherPieces.2 fun h2 => hf ((floor_of_mem_pieceSet hc).trans h2)⟩, rfl, (pieceOf_of_mem hc).symm.trans hx⟩⟩
  choose f hf using h1
  have hinj : Injective f := fun d d' he => by
    rcases hf d with ⟨y, h1, h2⟩ | ⟨c, h1, h2⟩ <;> rcases hf d' with ⟨y', h1', h2'⟩ | ⟨c', h1', h2'⟩ <;> rw [h1, h1'] at he
    · rw [← h2, ← h2']
      exact NodedSurface.mem_of_pieceOf_eq (X := α.block.dom) (U := partIncl hp ⁻¹' (α.dom.pieceOf ⁻¹' {α.dom.pieceOf (partIncl hp y')})) ((α.dom.isClopen_piece _).preimage hA.emb.continuous)
        (fun a b hab ha => (α.dom.pieceOf_eq ((hA.nodes a b).2 hab)).symm.trans ha) (Sum.inl_injective he).symm rfl
    · cases he
    · cases he
    · rw [← h2, ← h2', Sum.inr_injective he]
  rw [card_type_eq, card_type_eq]
  refine (Nat.card_le_card_of_injective f hinj).trans_eq ?_
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := α.otherPieces), Fintype.card_coe]

/-! ## 3. The condition on the invariant and the number of the connected parts -/

end Marked

end Building

section Cond

variable {J : H.CompatibleJ}

/-- The number of the connected parts of the buildings of a class. -/
def BClass.numParts (b : BClass H) : ℕ := Multiset.card b.1.1

theorem Building.numParts_cls {k : ℕ} {δ : OrbitsStar H → ℝ} (α : Building H k δ) : α.cls.numParts = Multiset.card α.type.1 := rfl

/-- **The condition on a block** `b ⊔ c`: `b` is empty or its invariant `v` is that of a holomorphic building, and the number `m` of the connected parts of `b ⊔ c` is at most the largest height for `v`, plus `1`. -/
def BlockCond (δ : WeightSequence J) (v : Invariants H) (m : ℕ) : Prop := (v = 0 ∨ maxHeight δ v ≠ 0) ∧ (m : ℕ∞) ≤ maxHeight δ v + 1

variable {δ : WeightSequence J} {v : Invariants H} {m : ℕ}

/-- The condition implies that `v` is the invariant of trivial cylinders, or that its largest height is not `0`. -/
theorem BlockCond.hasCurves (h : BlockCond δ v m) : (∃ s, none ∉ s ∧ v = Invariants.cyl s) ∨ maxHeight δ v ≠ 0 :=
  h.1.imp_left fun h0 => ⟨0, Multiset.notMem_zero _, h0⟩

variable [T2Space Q] [CompactSpace Q] {α : Building H 3 (δ.δ 0).δ}

namespace Building

/-- With one floor: the number of the pieces is bounded by the height. -/
theorem IsMarked.blockCond_of_top (h : α.IsMarked) (hα : α.IsHolomorphic) (ht : α.data.top = 0) : BlockCond δ α.bInv α.cls.numParts := by
  classical
  obtain ⟨p₀, -, hi⟩ := h.exists_piece_sphere
  obtain ⟨s, hs, h1⟩ := slab_floor (α := α) le_rfl (δ.δ 0).pos 0
  have hf : ∀ x, α.data.floor x = 0 := fun x => Nat.le_zero.1 ((α.isBuilding.floor_le x).trans ht.le)
  have h2 : α.data.slab {x | α.data.floor x = 0} 0 0 = α.inv := by
    have h3 : α.data.slab univ 0 α.data.top = α.inv := BuildingData.slab_univ α
    rw [ht] at h3
    rwa [show {x | α.data.floor x = 0} = univ from eq_univ_of_forall hf]
  rw [h2, Finset.filter_true_of_mem fun (c : α.floorPieces) _ => show pieceFloor c = 0 from hf _, ← Finset.sum_erase_add _ _ (Finset.mem_univ p₀), add_right_comm] at h1
  have h3 := eq_bInv (h1.trans (congrArg (_ + ·) hi))
  have h4 : IsRealized δ α.bInv (∑ p ∈ Finset.univ.erase p₀, ((α.piece p).data.top + 1) + 0) := by
    rw [← h3]
    exact (isRealized_sum _ _ (fun p => (α.piece p).data.top + 1) fun p _ => isRealized_inv_of _ (isHolomorphic_piece hα p)).add (isRealized_cyl hs)
  have h5 : (Finset.univ.erase p₀).card ≤ ∑ p ∈ Finset.univ.erase p₀, ((α.piece p).data.top + 1) := by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun p _ => Nat.le_add_left _ _
  have h6 := h4.le_maxHeight
  rw [add_zero] at h6
  have h7 : ((Finset.univ.erase p₀).card : ℕ∞) ≤ maxHeight δ α.bInv := le_trans (by exact_mod_cast h5) h6
  have h8 : Fintype.card α.floorPieces = (Finset.univ.erase p₀).card + 1 := (Finset.card_erase_add_one (Finset.mem_univ p₀)).symm
  refine ⟨?_, ?_⟩
  · by_cases h9 : (Finset.univ.erase p₀).card = 0
    · left
      have h10 : pieceSet p₀ = univ := eq_univ_of_forall fun x => by
        obtain ⟨c, hc⟩ := exists_pieceSet (h.not_isTrivialCyl le_rfl (δ.δ 0).pos ht x)
        have h11 : c = p₀ := by
          by_contra hne
          exact Finset.notMem_empty c (Finset.card_eq_zero.1 h9 ▸ Finset.mem_erase.2 ⟨hne, Finset.mem_univ c⟩)
        exact h11 ▸ hc
      have h12 : (α.piece p₀).inv = α.inv := by
        rw [show (α.piece p₀).inv = _ from inv_pieceBuilding _ _ p₀, h10, show pieceFloor p₀ = 0 from hf _]
        rwa [show {x | α.data.floor x = 0} = univ from eq_univ_of_forall hf] at h2
      exact (eq_bInv (t := 0) (by rw [zero_add, ← h12, hi])).symm
    · right
      intro h0
      rw [h0] at h7
      exact h9 (by exact_mod_cast le_antisymm h7 zero_le)
  · refine le_trans ?_ (add_le_add h7 le_rfl)
    rw [numParts_cls]
    exact_mod_cast h.card_le_floorPieces.trans h8.le

/-- **The condition passes from the parts to the building**: from the block, and from the pieces on the other floors, whose invariants are those of holomorphic buildings. The building need not be holomorphic. -/
theorem IsMarked.blockCond_of_parts (h : α.IsMarked) (hv : BlockCond δ α.block.bInv α.block.cls.numParts) (hp : ∀ p ∈ α.otherPieces, maxHeight δ (α.piece p).inv ≠ 0) : BlockCond δ α.bInv α.cls.numParts := by
  have h1 : (α.otherPieces.card : ℕ∞) ≤ ∑ p ∈ α.otherPieces, maxHeight δ (α.piece p).inv := by
    calc (α.otherPieces.card : ℕ∞) = ∑ _p ∈ α.otherPieces, (1 : ℕ∞) := by simp
      _ ≤ _ := Finset.sum_le_sum fun p hp' => Order.one_le_iff_ne_zero.2 (hp p hp')
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos α.data.top with ht | ht
    · have h2 : α.block.inv = α.inv := by
        have h3 : α.sphereFloor = 0 := Nat.le_zero.1 (α.sphereFloor_le.trans ht.le)
        refine (BuildingData.inv_restrict (α.isPart_floorPart α.sphereFloor_le) le_rfl (δ.δ 0).pos).trans ?_
        rw [h.floorPart_eq_univ ht, ← BuildingData.slab_univ α, ht, h3]
      have h3 : α.block.bInv = α.bInv := by rw [bInv, h2, bInv]
      exact h3 ▸ hv.1
    · exact .inr (h.maxHeight_bInv_ne_zero ht hv.hasCurves hp)
  · calc (α.cls.numParts : ℕ∞) ≤ (α.block.cls.numParts : ℕ∞) + α.otherPieces.card := by rw [numParts_cls, numParts_cls]; exact_mod_cast h.card_le_block
      _ ≤ (maxHeight δ α.block.bInv + 1) + ∑ p ∈ α.otherPieces, maxHeight δ (α.piece p).inv := add_le_add hv.2 h1
      _ = (maxHeight δ α.block.bInv + ∑ p ∈ α.otherPieces, maxHeight δ (α.piece p).inv) + 1 := add_right_comm _ _ _
      _ ≤ _ := add_le_add (h.add_sum_maxHeight_le' hv.hasCurves hp) le_rfl

/-- **The condition holds for the holomorphic buildings with a marked sphere.** -/
theorem IsMarked.blockCond_of_isHolomorphic (h : α.IsMarked) (hα : α.IsHolomorphic) : BlockCond δ α.bInv α.cls.numParts :=
  h.blockCond_of_parts (h.isMarked_block.blockCond_of_top ((agree_part (α.isPart_floorPart α.sphereFloor_le)).isHolomorphic hα) (top_floorBlock _)) fun p _ => maxHeight_ne_zero_iff.2 ⟨_, isHolomorphic_piece hα p, rfl⟩

end Building

/-! ## 4. Finitely many classes -/

/-- **Finitely many classes** occur for the buildings with a given invariant and a bounded number of connected parts. -/
theorem finite_cls_of_numParts {k : ℕ} {δ : OrbitsStar H → ℝ} (t : Invariants H) (N : ℕ) : {a : BClass H | ∃ α : Building H k δ, α.inv = t ∧ a.numParts ≤ N ∧ α.cls = a}.Finite := by
  classical
  set g : ℤ := 2 * N + |t.1.2.1| + Multiset.card t.2.1 + Multiset.card t.2.2 with hg
  have h1 : (Iic (N • (Finset.Icc 0 g).val)).Finite := finite_Iic _
  refine (h1.image fun s => (((s, t.1.2.2, t.2.1, t.2.2), t.1.1) : BClass H)).subset ?_
  rintro a ⟨α, rfl, hc, rfl⟩
  have h2 : α.data.mark.ncard = α.inv.1.2.2 := by
    change _ = (α.data.mark ∩ univ).ncard
    rw [inter_univ]
  refine ⟨α.type.1, ?_, Prod.ext (Prod.ext rfl (Prod.ext h2.symm rfl)) rfl⟩
  rw [Building.numParts_cls] at hc
  have h3 : ∀ x ∈ α.type.1, 0 ≤ x := fun x hx => by
    obtain ⟨c, rfl⟩ := Building.mem_genera.1 hx
    exact arithGenus_nonneg _
  have h4 := α.euler_eq
  have h5 : (α.type.1.map fun g => 2 - 2 * g).sum = 2 * Multiset.card α.type.1 - 2 * α.type.1.sum := by
    induction α.type.1 using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]; push_cast; ring
  have h6 : ∀ x ∈ α.type.1, x ≤ α.type.1.sum := fun x hx => Multiset.single_le_sum h3 x hx
  have h7 : α.type.1.sum ≤ g := by
    have h8 := neg_abs_le α.inv.1.2.1
    have h9 : (Multiset.card α.type.1 : ℤ) ≤ N := by exact_mod_cast hc
    have e1 : Multiset.card α.type.2.2.1 = Multiset.card α.inv.2.1 := rfl
    have e2 : Multiset.card α.type.2.2.2 = Multiset.card α.inv.2.2 := rfl
    rw [h5, e1, e2] at h4
    have h10 : 0 ≤ α.type.1.sum := Multiset.sum_nonneg h3
    omega
  refine Multiset.le_iff_count.2 fun x => ?_
  by_cases hx : x ∈ α.type.1
  · rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_Icc.2 ⟨h3 x hx, (h6 x hx).trans h7⟩), mul_one]
    exact (Multiset.count_le_card _ _).trans hc
  · rw [Multiset.count_eq_zero_of_notMem hx]; exact Nat.zero_le _

/-- **The classes of the marked buildings with a given invariant which satisfy the condition** are finitely many. -/
theorem finite_cls_of_blockCond (hc : ModuliCompact δ) (i : Invariants H) : {a : BClass H | ∃ α : Building H 3 (δ.δ 0).δ, α.inv = i ∧ BlockCond δ α.bInv α.cls.numParts ∧ α.cls = a}.Finite := by
  let v : Invariants H := ((i.1.1, i.1.2.1 - 2, i.1.2.2 - 3), i.2)
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (hc.maxHeight_lt_top v).ne
  refine (finite_cls_of_numParts (δ := (δ.δ 0).δ) (k := 3) i (N + 1)).subset ?_
  rintro _ ⟨α, h1, h2, rfl⟩
  have h3 : α.bInv = v := by rw [Building.bInv, h1]
  have h4 := h2.2
  rw [h3, ← hN] at h4
  exact ⟨α, h1, by exact_mod_cast h4, rfl⟩

end Cond

end SFT
