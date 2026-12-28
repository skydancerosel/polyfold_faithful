import SFT.Invariance.MarkedBlock

/-!
# The invariant and the height of a building without its marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 13.6.

Let `α = b ⊔ c` be a building with a marked sphere `c`. The induction for the perturbation of these buildings runs over the invariant `t` of `b`, with `inv α = t + sphereInv`, ordered by the largest number of floors `maxHeight δ t` of a holomorphic building with the invariant `t`.

* `Building.bInv α`: the invariant of `b`. **`Building.IsMarked.inv_eq`**: `inv α = bInv α + sphereInv`; `bInv_unique`.
* `Building.slab_sphereFloor`: the floor of `c` consists of the block and of trivial cylinders.
* **`Building.IsMarked.isRealized_bInv`**: if the block without `c` and the pieces on the other floors have the invariants of holomorphic buildings (or of trivial cylinders), then so has `b`, and the numbers of floors add up.
* **`Building.IsMarked.add_sum_maxHeight_le'`**: the height of the block without `c` and the heights of the pieces on the other floors have a sum `≤ maxHeight δ (bInv α)`. The block without `c` may be empty.
* **`Building.IsMarked.maxHeight_block_lt`**: the height of the block without `c` is less than that of `b` if `α` has at least two floors.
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

namespace Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}
  {α : Building H 3 (δ.δ 0).δ}

/-! ## 1. The invariant of `b` -/

/-- **The invariant of `b`** for a building `α = b ⊔ c` with a marked sphere: one takes `sphereInv = ((0, 2, 3), 0, 0)` away. -/
def bInv (α : Building H 3 (δ.δ 0).δ) : Invariants H := ((α.inv.1.1, α.inv.1.2.1 - 2, α.inv.1.2.2 - 3), α.inv.2)

theorem eq_bInv {t : Invariants H} (h : α.inv = t + sphereInv) : t = α.bInv := by
  rw [bInv, h]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  · exact (add_zero _).symm
  · exact (add_sub_cancel_right t.1.2.1 (2 : ℤ)).symm
  · exact (Nat.add_sub_cancel (n := t.1.2.2) (m := 3)).symm
  · exact (add_zero _).symm
  · exact (add_zero _).symm

theorem bInv_unique {t t' : Invariants H} (h : t + sphereInv = t' + sphereInv) : t = t' := add_right_cancel h

/-- The marked sphere as an open and closed set. -/
theorem IsMarked.exists_clopen (h : α.IsMarked) : ∃ C : Set α.dom.S, IsClopen C ∧ C ⊆ α.floorPart α.sphereFloor ∧ (∀ x y, α.data.IsIface x y → (x ∈ C ↔ y ∈ C)) ∧ C.Nonempty ∧ ∀ l k, α.data.slab C l k = sphereInv := by
  obtain ⟨x, hx, -, hsp, hc, hi⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  have hl : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  have hC : IsClopen (connectedComponent x) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hp : ∀ y ∈ connectedComponent x, y ∉ α.data.punct := fun y hy h1 => by
    have h2 : y ∈ α.data.special ∩ connectedComponent x := by
      refine ⟨?_, hy⟩
      rcases h1 with (h1 | ⟨w, h1⟩) | (h1 | ⟨w, h1⟩)
      exacts [Or.inl (Or.inr h1), Or.inr h1.mem_nodalPts.1, Or.inl (Or.inl (Or.inl h1)), Or.inr h1.mem_nodalPts.2]
    rw [hsp] at h2
    exact notMem_punct_of_mark h2.1 h1
  refine ⟨connectedComponent x, hC, component_subset (α.isPart_floorPart α.sphereFloor_le).clopen (h.mark_subset hx), fun a b hab => ⟨fun h1 => (hp a h1 (Or.inl (Or.inr ⟨b, hab⟩))).elim, fun h1 => (hp b h1 (Or.inr (Or.inr ⟨a, hab⟩))).elim⟩, ⟨x, mem_connectedComponent⟩, fun l k => ?_⟩
  have h3 : ∀ A : Set α.dom.S, A ⊆ α.data.punct → labels (A ∩ connectedComponent x) α.data.orbit = 0 := fun A hA => by
    rw [show A ∩ connectedComponent x = ∅ from eq_empty_of_forall_notMem fun y hy => hp y hy.2 (hA hy.1)]
    exact Multiset.eq_zero_of_forall_notMem fun o ho => by
      obtain ⟨y, hy, -⟩ := (mem_labels finite_empty).1 ho; exact hy
  refine Prod.ext ?_ (Prod.ext (h3 _ fun y hy => Or.inr hy.1) (h3 _ fun y hy => Or.inl hy.1))
  rw [← hc]; exact congrArg (fun t => t.1) hi

/-- **`inv α = inv b + sphereInv`.** -/
theorem IsMarked.inv_eq (h : α.IsMarked) : α.inv = α.bInv + sphereInv := by
  obtain ⟨C, hC, -, -, -, hs⟩ := h.exists_clopen
  have h1 : α.inv = α.data.slab Cᶜ 0 α.data.top + sphereInv := by
    rw [← hs 0 α.data.top, ← α.isBuilding.slab_union le_rfl (δ.δ 0).pos hC.compl hC disjoint_compl_left, compl_union_self, BuildingData.slab_univ]
  rw [← eq_bInv h1]; exact h1

/-! ## 2. The floors -/

/-- **The floor of the marked sphere** consists of the block and of trivial cylinders. -/
theorem slab_sphereFloor (α : Building H 3 (δ.δ 0).δ) :
    ∃ s, none ∉ s ∧ α.data.slab {x | α.data.floor x = α.sphereFloor} α.sphereFloor α.sphereFloor = α.block.inv + Invariants.cyl s := by
  have hB := α.isBuilding
  set i := α.sphereFloor
  set T : Set α.dom.S := {x | α.data.floor x = i} ∩ {x | α.data.IsTrivialCyl x} with hT
  have hTc : IsClopen T := (hB.isClopen_floor (· = i)).inter BuildingData.isClopen_trivialCyl
  have h1 : {x | α.data.floor x = i} = α.floorPart i ∪ T := by
    ext x
    by_cases h : α.data.IsTrivialCyl x <;> simp [floorPart, hT, h]
  have h3 : Disjoint (α.floorPart i) T := disjoint_left.2 fun x hx hx' => hx.2 hx'.2
  refine ⟨labels (α.data.negAll ∩ T) α.data.orbit, fun h => ?_, ?_⟩
  · obtain ⟨x, hx, h4⟩ := (mem_labels (hB.finite_punct.subset fun x hx => Or.inr hx.1)).1 h
    exact (hB.orbit_none x).1 h4 (Or.inr hx.1)
  · rw [h1, hB.slab_union le_rfl (δ.δ 0).pos (α.isPart_floorPart α.sphereFloor_le).clopen hTc h3, hB.slab_trivial le_rfl (δ.δ 0).pos hTc (fun x hx => hx.2) fun x hx => hx.1]
    exact congrArg (· + _) (BuildingData.inv_restrict (α.isPart_floorPart α.sphereFloor_le) le_rfl (δ.δ 0).pos).symm

variable {c : α.floorPieces → ℕ} {j : ℕ}

/-- **The invariant of `b` is realized** by buildings which realize the block without `c` and the pieces on the other floors, one above the other. -/
theorem IsMarked.isRealized_bInv (h : α.IsMarked) (hj : IsRealized δ α.block.bInv j) (hc : ∀ p, pieceFloor p ≠ α.sphereFloor → IsRealized δ (α.piece p).inv (c p)) :
    IsRealized δ α.bInv (j + ∑ p ∈ Finset.univ.filter (fun p : α.floorPieces => pieceFloor p ≠ α.sphereFloor), c p) := by
  classical
  obtain ⟨C, hC, hCi, hCs, -, hs⟩ := h.exists_clopen
  have hB := α.isBuilding
  set i₀ := α.sphereFloor with hi₀
  have h0 : α.bInv = α.data.slab Cᶜ 0 α.data.top := by
    refine (eq_bInv ?_).symm
    rw [← hs 0 α.data.top, ← hB.slab_union le_rfl (δ.δ 0).pos hC.compl hC disjoint_compl_left, compl_union_self, BuildingData.slab_univ]
  let f : ℕ → ℕ := fun i => if i = i₀ then j else ∑ p ∈ Finset.univ.filter (fun p : α.floorPieces => pieceFloor p = i), c p
  have h1 := hB.floorInduction le_rfl (δ.δ 0).pos (V := Cᶜ) hC.compl (fun x y hxy => not_congr (hCs x y hxy)) (IsRealized δ) (fun t t' i j hm h h' => h.comp h' hm) f (Nat.zero_le _) le_rfl
    fun i _ _ => by
      by_cases hi : i = i₀
      · subst hi
        simp only [f, if_pos rfl]
        obtain ⟨s, hs1, hs2⟩ := α.slab_sphereFloor
        have h2 : α.data.slab (Cᶜ ∩ {x | α.data.floor x = i₀}) i₀ i₀ = α.block.bInv + Invariants.cyl s := by
          refine bInv_unique ?_
          have h3 : Cᶜ ∩ {x | α.data.floor x = i₀} ∪ C = {x | α.data.floor x = i₀} := by
            ext x
            by_cases hx : x ∈ C
            · simp only [mem_union, hx, or_true, true_iff]; exact (hCi hx).1
            · simp [hx]
          rw [← hs i₀ i₀, ← hB.slab_union le_rfl (δ.δ 0).pos (hC.compl.inter (hB.isClopen_floor (· = i₀))) hC (disjoint_left.2 fun x hx hx' => hx.1 hx'), h3, hs i₀ i₀, hs2, h.isMarked_block.inv_eq]
          exact add_right_comm _ _ _
        rw [h2]
        exact hj.add (isRealized_cyl hs1)
      · simp only [f, if_neg hi]
        have h3 : Cᶜ ∩ {x | α.data.floor x = i} = {x | α.data.floor x = i} := inter_eq_right.2 fun x hx hx' => hi ((hx : α.data.floor x = i).symm.trans (hCi hx').1)
        obtain ⟨s, hs1, hs2⟩ := slab_floor (α := α) le_rfl (δ.δ 0).pos i
        rw [h3, hs2]
        exact (isRealized_sum _ _ c fun p hp => hc p ((Finset.mem_filter.1 hp).2.trans_ne hi)).add (isRealized_cyl hs1)
  have h2 : Cᶜ ∩ {x | 0 ≤ α.data.floor x ∧ α.data.floor x ≤ α.data.top} = Cᶜ := inter_eq_left.2 fun x _ => ⟨Nat.zero_le _, hB.floor_le x⟩
  rw [h2, ← h0] at h1
  convert h1 using 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_Icc.2 ⟨Nat.zero_le i₀, α.sphereFloor_le⟩), add_comm]
  refine congrArg₂ _ ?_ (if_pos rfl).symm
  rw [Finset.sum_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi), ← Finset.sum_fiberwise_of_maps_to (g := pieceFloor) (t := (Finset.Icc 0 α.data.top).erase i₀) fun p hp => Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hp).2, Finset.mem_Icc.2 ⟨Nat.zero_le _, hB.floor_le _⟩⟩]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.ne_of_mem_erase hi, h⟩⟩

/-! ## 3. The heights -/

/-- The pieces which do not lie on the floor of the marked sphere. -/
def otherPieces (α : Building H 3 (δ.δ 0).δ) : Finset α.floorPieces := Finset.univ.filter fun p => pieceFloor p ≠ α.sphereFloor

theorem mem_otherPieces {p : α.floorPieces} : p ∈ α.otherPieces ↔ pieceFloor p ≠ α.sphereFloor := by rw [otherPieces, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)

/-- A building with at least two floors has a piece off the floor of the marked sphere. -/
theorem otherPieces_nonempty (ht : 0 < α.data.top) : α.otherPieces.Nonempty := by
  obtain ⟨i, hi, hne⟩ : ∃ i ≤ α.data.top, i ≠ α.sphereFloor := by
    rcases eq_or_ne α.sphereFloor 0 with h | h
    exacts [⟨α.data.top, le_rfl, by omega⟩, ⟨0, Nat.zero_le _, h.symm⟩]
  obtain ⟨x, hx, hx'⟩ := α.isBuilding.nontrivial i hi
  obtain ⟨p, hp⟩ := exists_pieceSet hx'
  exact ⟨p, mem_otherPieces.2 (((floor_of_mem_pieceSet hp).symm.trans hx).trans_ne hne)⟩

/-- **The heights add up**, if the block without `c` is empty or consists of trivial cylinders. -/
theorem IsMarked.sum_maxHeight_le (h : α.IsMarked) {s : Multiset (OrbitsStar H)} (hs : none ∉ s) (hv : α.block.bInv = Invariants.cyl s) (hp : ∀ p ∈ α.otherPieces, maxHeight δ (α.piece p).inv ≠ 0) :
    ∑ p ∈ α.otherPieces, maxHeight δ (α.piece p).inv ≤ maxHeight δ α.bInv :=
  sum_maxHeight_le_of _ _ hp fun c hc => by
    have h1 := h.isRealized_bInv (c := c) (j := 0) (hv ▸ isRealized_cyl hs) fun p hp => hc p (mem_otherPieces.2 hp)
    rw [zero_add] at h1
    exact h1.le_maxHeight

/-- **The heights add up**: the height of the block without `c` and those of the pieces on the other floors. -/
theorem IsMarked.add_sum_maxHeight_le (h : α.IsMarked) (hv : maxHeight δ α.block.bInv ≠ 0) (hp : ∀ p ∈ α.otherPieces, maxHeight δ (α.piece p).inv ≠ 0) :
    maxHeight δ α.block.bInv + ∑ p ∈ α.otherPieces, maxHeight δ (α.piece p).inv ≤ maxHeight δ α.bInv := by
  classical
  have h1 := sum_maxHeight_le_of (δ := δ) (Finset.insertNone α.otherPieces) (fun o => o.elim α.block.bInv fun p => (α.piece p).inv) (fun o ho => ?_) (M := maxHeight δ α.bInv) fun c hc => ?_
  · rwa [Finset.sum_insertNone] at h1
  · rcases o with _ | p
    exacts [hv, hp p (Finset.some_mem_insertNone.1 ho)]
  · rw [Finset.sum_insertNone]
    exact (h.isRealized_bInv (c := fun p => c (some p)) (hc none (Finset.none_mem_insertNone)) fun p hp => hc (some p) (Finset.some_mem_insertNone.2 (mem_otherPieces.2 hp))).le_maxHeight

/-- The invariant of trivial cylinders is not the invariant of a building, and so its height is `0`. -/
theorem maxHeight_cyl (s : Multiset (OrbitsStar H)) : maxHeight δ (Invariants.cyl s) = 0 := by
  by_contra h
  obtain ⟨γ, -, h1⟩ := maxHeight_ne_zero_iff.1 h
  obtain ⟨x, -, hx⟩ := γ.isBuilding.nontrivial 0 (Nat.zero_le _)
  have h2 := γ.isBuilding.one_le_of_partArea_eq_zero le_rfl (δ.δ 0).pos isClopen_univ (congrArg (fun t => t.1.1) h1) (mem_univ x) hx
  have h3 : γ.data.partEuler univ = 0 := congrArg (fun t => t.1.2.1) h1
  have h4 : γ.data.partMarks univ = 0 := congrArg (fun t => t.1.2.2) h1
  rw [h3, h4] at h2
  norm_num at h2

/-- **The heights add up**, for a block without `c` which is empty, consists of trivial cylinders, or has the invariant of a holomorphic building. -/
theorem IsMarked.add_sum_maxHeight_le' (h : α.IsMarked) (hv : (∃ s, none ∉ s ∧ α.block.bInv = Invariants.cyl s) ∨ maxHeight δ α.block.bInv ≠ 0) (hp : ∀ p ∈ α.otherPieces, maxHeight δ (α.piece p).inv ≠ 0) :
    maxHeight δ α.block.bInv + ∑ p ∈ α.otherPieces, maxHeight δ (α.piece p).inv ≤ maxHeight δ α.bInv := by
  rcases hv with ⟨s, hs, hv⟩ | hv
  · have h1 := h.sum_maxHeight_le hs hv hp
    rwa [← zero_add (∑ p ∈ α.otherPieces, _), ← maxHeight_cyl (δ := δ) s, ← hv] at h1
  · exact h.add_sum_maxHeight_le hv hp

/-- **`b` has the invariant of a holomorphic building** if `α` has at least two floors. -/
theorem IsMarked.maxHeight_bInv_ne_zero (h : α.IsMarked) (ht : 0 < α.data.top) (hv : (∃ s, none ∉ s ∧ α.block.bInv = Invariants.cyl s) ∨ maxHeight δ α.block.bInv ≠ 0) (hp : ∀ p ∈ α.otherPieces, maxHeight δ (α.piece p).inv ≠ 0) :
    maxHeight δ α.bInv ≠ 0 := by
  obtain ⟨p, hpm⟩ := otherPieces_nonempty ht
  have h1 := h.add_sum_maxHeight_le' hv hp
  have h2 := Finset.single_le_sum (f := fun p => maxHeight δ (α.piece p).inv) (fun _ _ => zero_le) hpm
  exact fun h0 => hp p hpm (le_antisymm ((h2.trans (le_add_self.trans h1)).trans h0.le) zero_le)

/-- **The block comes earlier in the induction**: if `α` has at least two floors, then the height of the block without `c` is less than the height of `b`. -/
theorem IsMarked.maxHeight_block_lt (h : α.IsMarked) (ht : 0 < α.data.top) (hf : maxHeight δ α.bInv < ⊤) (hv : (∃ s, none ∉ s ∧ α.block.bInv = Invariants.cyl s) ∨ maxHeight δ α.block.bInv ≠ 0)
    (hp : ∀ p ∈ α.otherPieces, maxHeight δ (α.piece p).inv ≠ 0) : maxHeight δ α.block.bInv < maxHeight δ α.bInv := by
  obtain ⟨p, hpm⟩ := otherPieces_nonempty ht
  have h1 := h.add_sum_maxHeight_le' hv hp
  have h2 := Finset.single_le_sum (f := fun p => maxHeight δ (α.piece p).inv) (fun _ _ => zero_le) hpm
  have h3 : maxHeight δ α.block.bInv + 1 ≤ maxHeight δ α.bInv := (add_le_add le_rfl ((Order.one_le_iff_ne_zero.2 (hp p hpm)).trans h2)).trans h1
  exact (ENat.add_one_le_iff (ne_of_lt (lt_of_le_of_lt (le_self_add.trans h1) hf))).1 h3

/-- The pieces off the floor of the marked sphere have at most the height of `b`. -/
theorem IsMarked.maxHeight_piece_le (h : α.IsMarked) (hv : (∃ s, none ∉ s ∧ α.block.bInv = Invariants.cyl s) ∨ maxHeight δ α.block.bInv ≠ 0) (hp : ∀ p ∈ α.otherPieces, maxHeight δ (α.piece p).inv ≠ 0) {p : α.floorPieces} (hpm : p ∈ α.otherPieces) :
    maxHeight δ (α.piece p).inv ≤ maxHeight δ α.bInv :=
  (Finset.single_le_sum (f := fun p => maxHeight δ (α.piece p).inv) (fun _ _ => zero_le) hpm).trans (le_add_self.trans (h.add_sum_maxHeight_le' hv hp))

end Building

end SFT
