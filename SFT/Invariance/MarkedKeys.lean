import SFT.Invariance.BlockPartition
import SFT.Invariance.MarkedOpen
import SFT.Invariance.MarkedEmpty
import SFT.Perturbation.DataKeys

/-!
# Keys for the parts of the buildings with a marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 and 18.

Let `Λ⁻`, `Λ⁺` be two perturbations. A perturbation for the buildings with a marked sphere has the data of `Λ⁻` for the pieces below the marked sphere, those of `Λ⁺` for the pieces above it, and its own data for the block, which is the floor of the sphere. The key of a part is its position `below`, `block` or `above` together with its class.

* **`markedDataKeys δ`**: the keys `Position × BClass H`. The buildings with the key `(block, b)` are the buildings of the class `b` with a marked sphere, with the partition `blockPartition`; the keys `(below, b)`, `(above, b)` belong to the class `b` with the connected pieces. It is a definition and not an instance.
* The height of the key `(block, b)` is the height of `b` without the sphere, plus `1`: the constant sphere and a building with one floor lie on two floors, and the height without the sphere is that of the building.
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

open NodedSurface SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q]

/-! ## 1. Positions -/

/-- **The position of a part** with respect to the marked sphere. -/
inductive Position
  | below
  | block
  | above
  deriving DecidableEq

/-- The position of the floor `i`, if the marked sphere lies on the floor `s`. -/
def Position.of (s i : ℕ) : Position := if i = s then .block else if i < s then .below else .above

theorem Position.of_self (s : ℕ) : Position.of s s = .block := if_pos rfl
theorem Position.of_lt {s i : ℕ} (h : i < s) : Position.of s i = .below := (if_neg h.ne).trans (if_pos h)
theorem Position.of_gt {s i : ℕ} (h : s < i) : Position.of s i = .above := (if_neg h.ne').trans (if_neg h.not_gt)

theorem Position.of_eq_block {s i : ℕ} : Position.of s i = .block ↔ i = s := by
  refine ⟨fun h => ?_, fun h => h ▸ of_self _⟩
  rcases lt_trichotomy i s with h1 | h1 | h1
  · rw [of_lt h1] at h; cases h
  · exact h1
  · rw [of_gt h1] at h; cases h

/-- The invariant of the class `b` without the marked sphere. -/
def BClass.bInv (b : BClass H) : Invariants H := ((b.inv.1.1, b.inv.1.2.1 - 2, b.inv.1.2.2 - 3), b.inv.2)

theorem bInv_cls {δ : WeightSequence J} (α : Building H 3 (δ.δ 0).δ) : α.cls.bInv = α.bInv := by rw [BClass.bInv, Building.inv_cls, Building.bInv]

/-- The invariant `v` belongs to trivial cylinders, to nothing, or to a holomorphic building. -/
def HasCurves (δ : WeightSequence J) (v : Invariants H) : Prop := (∃ s, none ∉ s ∧ v = Invariants.cyl s) ∨ maxHeight δ v ≠ 0

/-! ## 2. The parts -/

section Parts

variable {δ : WeightSequence J}

/-- The block as a part of the partition is the block. -/
theorem nonempty_iso_block (α : Building H 3 (δ.δ 0).δ) : letI := α.blockPartition; Nonempty (Building.Iso α.block (α.piece (none : α.blockPartition.idx))) :=
  buildingClass_eq.1 (formClass_part_congr floor_base_none.symm floor_base_none.symm (α.isPart_floorPart α.sphereFloor_le) (α.blockPartition.isPart none) α.cr).1

/-- The partition of the floors for a position. -/
@[reducible] def Position.part (β : Building H 3 (δ.δ 0).δ) : Position → β.Partition
  | .below => β.connPartition
  | .block => β.blockPartition
  | .above => β.connPartition

/-- The positions of the parts of a building: for the block key by the floors, and otherwise the same as for the building. -/
def Position.key (β : Building H 3 (δ.δ 0).δ) : ∀ a : Position, (a.part β).idx → Position
  | .below, _ => .below
  | .block, c => .of β.sphereFloor (β.data.floor (β.blockPartition.base c))
  | .above, _ => .above

/-- The buildings with the key `(a, b)`. -/
def Position.Mem (a : Position) (b : BClass H) (β : Building H 3 (δ.δ 0).δ) : Prop := (a = .block → β.IsMarked) ∧ β.cls = b

/-- The key `(a, b)` is empty: there are no holomorphic buildings. For the block the sphere is taken away. -/
def Position.Empty (δ : WeightSequence J) : Position → BClass H → Prop
  | .below, b => b ∈ emptyClasses δ
  | .block, b => ¬ BlockCond δ b.bInv b.numParts
  | .above, b => b ∈ emptyClasses δ

/-- The height of a key. -/
def Position.ht (δ : WeightSequence J) : Position → BClass H → ℕ∞
  | .below, b => b.height δ
  | .block, b => maxHeight δ b.bInv + 1
  | .above, b => b.height δ

/-- The rank of a key. -/
def Position.rank (δ : WeightSequence J) : Position → BClass H → ℕ∞ ×ₗ ℕ
  | .below, b => b.rank δ
  | .block, b => toLex (maxHeight δ b.bInv + 1, 0)
  | .above, b => b.rank δ

variable {β : Building H 3 (δ.δ 0).δ}

/-- What the keys of the parts say on the block and on the other pieces. -/
theorem hasCurves_of_parts (hne : ∀ c : β.blockPartition.idx, ¬ Position.Empty δ (Position.key β .block c) (letI := β.blockPartition; (β.piece c).cls)) :
    BlockCond δ β.block.bInv β.block.cls.numParts ∧ ∀ p ∈ β.otherPieces, maxHeight δ (β.piece p).inv ≠ 0 := by
  constructor
  · have h1 := hne none
    obtain ⟨f⟩ := nonempty_iso_block β
    rw [Position.key, floor_base_none, Position.of_self, cls_eq_of_iso f] at h1
    simp only [Position.Empty, not_not, bInv_cls] at h1
    exact h1
  · intro p hp
    have h0 := mem_otherPieces.1 hp
    have h1 := hne (some ⟨p, h0⟩)
    have h2 : β.data.floor (β.blockPartition.base (some ⟨p, h0⟩)) = pieceFloor p := rfl
    rw [Position.key, h2] at h1
    have h3 : (β.piece p).cls ∉ emptyClasses δ := by
      rcases lt_or_gt_of_ne h0 with h3 | h3
      · rw [Position.of_lt h3] at h1; exact h1
      · rw [Position.of_gt h3] at h1; exact h1
    rw [← Building.height_cls]
    exact h3

/-- The number of the floors away from the marked sphere is at most the height without the sphere. -/
theorem top_le_maxHeight (h : β.IsMarked) (hv : HasCurves δ β.block.bInv) (hp : ∀ p ∈ β.otherPieces, maxHeight δ (β.piece p).inv ≠ 0) : ((β.data.top : ℕ) : ℕ∞) ≤ maxHeight δ β.bInv := by
  classical
  have h1 := h.add_sum_maxHeight_le' hv hp
  refine le_trans ?_ (le_add_self.trans h1)
  have h2 : (Finset.range (β.data.top + 1)).erase β.sphereFloor ⊆ β.otherPieces.image pieceFloor := fun i hi => by
    obtain ⟨hi1, hi2⟩ := Finset.mem_erase.1 hi
    obtain ⟨x, hx, hx'⟩ := β.isBuilding.nontrivial i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi2))
    obtain ⟨c, hc⟩ := Building.exists_pieceSet hx'
    have h3 : pieceFloor c = i := (Building.floor_of_mem_pieceSet hc).symm.trans hx
    exact Finset.mem_image.2 ⟨c, mem_otherPieces.2 (h3 ▸ hi1), h3⟩
  have h3 := (Finset.card_le_card h2).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_range.2 (Nat.lt_succ_of_le β.sphereFloor_le)), Finset.card_range, Nat.succ_eq_add_one, Nat.add_sub_cancel] at h3
  calc ((β.data.top : ℕ) : ℕ∞) ≤ (β.otherPieces.card : ℕ∞) := by exact_mod_cast h3
    _ = ∑ _p ∈ β.otherPieces, (1 : ℕ∞) := by simp
    _ ≤ ∑ p ∈ β.otherPieces, maxHeight δ (β.piece p).inv := Finset.sum_le_sum fun p hp' => Order.one_le_iff_ne_zero.2 (hp p hp')

/-- **A building with a marked sphere and one floor is its only part.** -/
theorem exists_partIso_block (h : β.IsMarked) (ht : β.data.top = 0) (c : β.blockPartition.idx) : letI := β.blockPartition; c = none ∧ ∃ f : Building.Iso (β.piece c) β, ∀ y, f.φ.φ y = β.pieceIncl c y := by
  letI := β.blockPartition
  have hs : β.sphereFloor = 0 := Nat.le_zero.1 (β.sphereFloor_le.trans ht.le)
  have h0 : pieceFloor c = 0 := Nat.le_zero.1 ((β.isBuilding.floor_le _).trans ht.le)
  have hc : c = none := (floor_base_eq_iff c).1 (h0.trans hs.symm)
  refine ⟨hc, ?_⟩
  have hr : (fun y => (Iso.refl β).φ.φ (β.pieceIncl c y)) '' univ = range fun x : β.dom.S => x := by
    rw [image_univ]
    refine ((β.dom.range_incl (Building.isPart_pieceSet c).clopen).trans ?_).trans range_id.symm
    subst hc
    exact h.floorPart_eq_univ ht
  have hA := β.agree_piece c
  rw [h0] at hA
  exact ⟨isoOfAgree hA (BuildingData.Agree.refl β.data) (Iso.refl β) hr, fun y => isoOfAgree_apply hA (BuildingData.Agree.refl β.data) (Iso.refl β) hr y⟩

/-- The multiset of the keys of the parts. -/
theorem map_key_block {T : Type} (β : Building H 3 (δ.δ 0).δ) (F : Position → BClass H → T) : letI := β.blockPartition
    (Finset.univ : Finset β.floorPieces).val.map (fun c => F (Position.key β .block c) (β.piece c).cls) =
      F .block β.block.cls ::ₘ (((letI := β.connPartition; (Finset.univ.filter fun p : β.floorPieces => pieceFloor p < β.sphereFloor).val.map fun p => (β.piece p).cls).map (F .below)) +
        ((letI := β.connPartition; (Finset.univ.filter fun p : β.floorPieces => β.sphereFloor < pieceFloor p).val.map fun p => (β.piece p).cls).map (F .above))) := by
  classical
  let G : β.floorPieces → T := fun p => F (.of β.sphereFloor (pieceFloor p)) (β.piece p).cls
  let G' : Option {p : β.floorPieces // pieceFloor p ≠ β.sphereFloor} → T := fun c => F (Position.key β .block c) (letI := β.blockPartition; (β.piece (show β.blockPartition.idx from c)).cls)
  have h0 : (Finset.univ : Finset β.blockPartition.idx) = (Finset.univ : Finset (Option {p : β.floorPieces // pieceFloor p ≠ β.sphereFloor})) := by
    ext c; exact iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)
  have h1 : (Finset.univ : Finset (Option {p : β.floorPieces // pieceFloor p ≠ β.sphereFloor})).val.map G' = G' none ::ₘ (Finset.univ : Finset {p : β.floorPieces // pieceFloor p ≠ β.sphereFloor}).val.map fun p => G' (some p) := by
    rw [univ_option, show (Finset.insertNone (Finset.univ : Finset {p : β.floorPieces // pieceFloor p ≠ β.sphereFloor})).val = none ::ₘ (Finset.univ : Finset {p : β.floorPieces // pieceFloor p ≠ β.sphereFloor}).val.map some from rfl, Multiset.map_cons, Multiset.map_map]; rfl
  have h2 : (Finset.univ : Finset {p : β.floorPieces // pieceFloor p ≠ β.sphereFloor}).val.map (fun p => G' (some p)) = (Finset.univ.filter fun p : β.floorPieces => pieceFloor p ≠ β.sphereFloor).val.map G := by
    have h3 := Finset.subtype_map (s := (Finset.univ : Finset β.floorPieces)) (fun p => pieceFloor p ≠ β.sphereFloor)
    rw [← h3, Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr (by rw [Finset.subtype_univ]) fun _ _ => rfl
  have h4 : (Finset.univ.filter fun p : β.floorPieces => pieceFloor p ≠ β.sphereFloor).val = (Finset.univ.filter fun p : β.floorPieces => pieceFloor p < β.sphereFloor).val + (Finset.univ.filter fun p : β.floorPieces => β.sphereFloor < pieceFloor p).val := by
    rw [← Finset.disjUnion_val _ _ (Finset.disjoint_filter.2 fun p _ h4 h5 => h4.not_gt h5)]
    refine congrArg Finset.val (Finset.ext fun p => ?_)
    simp only [Finset.mem_disjUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have h5 : G' none = F .block β.block.cls := by
    obtain ⟨f⟩ := nonempty_iso_block β
    change F (Position.of _ _) _ = _
    rw [floor_base_none, Position.of_self, ← cls_eq_of_iso f]
  change (Finset.univ : Finset β.blockPartition.idx).val.map G' = _
  rw [h0, h1, h2, h4, Multiset.map_add, h5, Multiset.map_map, Multiset.map_map]
  refine congrArg _ (congrArg₂ _ (Multiset.map_congr rfl fun p hp => ?_) (Multiset.map_congr rfl fun p hp => ?_))
  · change F (Position.of _ _) _ = _
    rw [Position.of_lt (Finset.mem_filter.1 hp).2]; rfl
  · change F (Position.of _ _) _ = _
    rw [Position.of_gt (Finset.mem_filter.1 hp).2]; rfl

end Parts

/-! ## 3. The keys -/

/-- **The keys for the buildings with a marked sphere**: the position of a part, and its class. -/
@[reducible] def markedDataKeys (δ : WeightSequence J) : DataKeys δ (Position × BClass H) where
  cls a := a.2
  Mem a β := a.1.Mem a.2 β
  memSet a := {z | a.1 = .block → z ∈ markedSet δ} ∩ classSet δ a.2
  mem_memSet a β := and_congr (imp_congr Iff.rfl mem_markedSet) (π_mem_classSet (a := a.2) (β, none))
  isClopen_memSet a := by
    refine IsClopen.inter ?_ (isClopen_classSet a.2)
    by_cases h : a.1 = .block
    · simpa [h] using isClopen_markedSet (δ := δ)
    · simp [h, isClopen_univ]
  cls_eq _ _ h := h.2
  free a := a.1 = .block ∨ a.2.IsConn
  part a β := a.1.part β
  key a β c := (a.1.key β c, letI := a.1.part β; (β.piece c).cls)
  mem_key := by
    rintro ⟨_ | _ | _, b⟩ β h c
    · exact ⟨fun h => (by cases h), rfl⟩
    · refine ⟨fun h1 => ?_, rfl⟩
      obtain rfl := (floor_base_eq_iff c).1 (Position.of_eq_block.1 h1)
      obtain ⟨f⟩ := nonempty_iso_block β
      exact (h.1 rfl).isMarked_block.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt
    · exact ⟨fun h => (by cases h), rfl⟩
  carries := by
    rintro ⟨_ | _ | _, b⟩ β β' h f
    · exact f.carriesParts
    · exact carriesParts_block (h.1 rfl) ((h.1 rfl).iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt) f
    · exact f.carriesParts
  key_iso := by
    rintro ⟨_ | _ | _, b⟩ β β' h f c c' g hg
    · exact Prod.ext rfl (cls_eq_of_iso g)
    · refine Prod.ext ?_ (cls_eq_of_iso g)
      letI := β.blockPartition; letI := β'.blockPartition
      change Position.of _ (pieceFloor c') = Position.of _ (pieceFloor c)
      obtain ⟨y, -, -⟩ := (β.piece c).isBuilding.nontrivial 0 (Nat.zero_le _)
      have h1 : β.data.floor (β.pieceIncl c y) = pieceFloor c := floor_of_mem_pieceSet ((β.dom.range_incl _).subset ⟨y, rfl⟩)
      have h2 : β'.data.floor (β'.pieceIncl c' (g.φ.φ y)) = pieceFloor c' := floor_of_mem_pieceSet ((β'.dom.range_incl _).subset ⟨_, rfl⟩)
      rw [(h.1 rfl).sphereFloor_iso ((h.1 rfl).iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt) f, ← h1, ← h2, hg, f.floor]
    · exact Prod.ext rfl (cls_eq_of_iso g)
  free_key := by
    rintro ⟨_ | _ | _, b⟩ β h c
    · exact .inr (Building.cls_pieceBuilding_isConn c)
    · cases c with
      | none => exact .inl (Position.of_eq_block.2 floor_base_none)
      | some p => exact .inr (Building.cls_pieceBuilding_isConn p.1)
    · exact .inr (Building.cls_pieceBuilding_isConn c)
  IsEmpty a := a.1.Empty δ a.2
  not_isEmpty := by
    rintro ⟨_ | _ | _, b⟩ β h h'
    · exact h.2 ▸ h'.cls_notMem
    · obtain ⟨h1, rfl⟩ := h
      simp only [Position.Empty, not_not, bInv_cls]
      exact (h1 rfl).blockCond_of_isHolomorphic h'
    · exact h.2 ▸ h'.cls_notMem
  ht a := a.1.ht δ a.2
  ht_lt_top := by
    rintro hc ⟨_ | _ | _, b⟩
    · exact hc.maxHeight_lt_top b.inv
    · exact ENat.add_lt_top.2 ⟨hc.maxHeight_lt_top b.bInv, ENat.one_lt_top⟩
    · exact hc.maxHeight_lt_top b.inv
  le_ht := by
    rintro ⟨_ | _ | _, b⟩ β h hne
    · exact floors_lt_height h.2 hne
    · obtain ⟨h1, rfl⟩ := h
      obtain ⟨h2, h3⟩ := hasCurves_of_parts hne
      simp only [Position.ht, bInv_cls, Nat.cast_add, Nat.cast_one]
      exact add_le_add (top_le_maxHeight (h1 rfl) h2.hasCurves h3) le_rfl
    · exact floors_lt_height h.2 hne
  not_isEmpty_of_parts := by
    rintro ⟨_ | _ | _, b⟩ β h hne
    · exact h.2 ▸ cls_notMem_of_pieces hne
    · obtain ⟨h1, rfl⟩ := h
      obtain ⟨h2, h3⟩ := hasCurves_of_parts hne
      simp only [Position.Empty, not_not, bInv_cls]
      exact (h1 rfl).blockCond_of_parts h2 h3
    · exact h.2 ▸ cls_notMem_of_pieces hne
  finite_keys := by
    rintro hc ⟨_ | _ | _, b⟩
    · refine ((finite_pieceClasses hc b).image (Multiset.map fun b => (Position.below, b))).subset ?_
      rintro _ ⟨β, h1, h2, rfl⟩
      exact ⟨_, ⟨β, h1.2, h2, rfl⟩, by rw [pieceClasses, Multiset.map_map]; rfl⟩
    · refine ((finite_markedPatterns hc b).image fun t => (Position.block, t.1) ::ₘ (t.2.1.map (Prod.mk Position.below) + t.2.2.map (Prod.mk Position.above))).subset ?_
      rintro _ ⟨β, h1, h2, rfl⟩
      obtain ⟨h3, h4⟩ := hasCurves_of_parts h2
      exact ⟨_, ⟨β, h1.1 rfl, h1.2, h3.hasCurves, h4, rfl⟩, (map_key_block β Prod.mk).symm⟩
    · refine ((finite_pieceClasses hc b).image (Multiset.map fun b => (Position.above, b))).subset ?_
      rintro _ ⟨β, h1, h2, rfl⟩
      exact ⟨_, ⟨β, h1.2, h2, rfl⟩, by rw [pieceClasses, Multiset.map_map]; rfl⟩
  rank a := a.1.rank δ a.2
  key_lt := by
    rintro ⟨_ | _ | _, b⟩ β ⟨h1, rfl⟩ hf hne c
    · exact (β.cls_piece hf hne c).imp id fun ⟨h2, h3, h4⟩ => ⟨.inr h2, h3, Prod.ext rfl h4⟩
    · obtain ⟨h2, h3⟩ := hasCurves_of_parts hne
      have hf' : maxHeight δ β.bInv < ⊤ := by
        simp only [Position.ht, bInv_cls] at hf
        exact lt_of_le_of_lt le_self_add hf
      cases c with
      | none =>
        obtain ⟨f⟩ := nonempty_iso_block β
        rcases Nat.eq_zero_or_pos β.data.top with ht | ht
        · refine .inr ⟨.inl rfl, ht, Prod.ext (Position.of_eq_block.2 floor_base_none) ?_⟩
          obtain ⟨g⟩ := ((h1 rfl).formClass_block ht β.cr).1
          exact (cls_eq_of_iso f).trans (cls_eq_of_iso g).symm
        · refine .inl ?_
          have h4 := (h1 rfl).maxHeight_block_lt ht hf' h2.hasCurves h3
          change Position.rank δ (Position.of _ (β.data.floor (β.blockPartition.base none))) _ < _
          rw [floor_base_none, Position.of_self]
          simp only [Position.rank, cls_eq_of_iso f, bInv_cls]
          exact Prod.Lex.toLex_lt_toLex.2 (.inl ((ENat.add_lt_add_iff_right ENat.one_ne_top).2 h4))
      | some p =>
        refine .inl ?_
        have h4 := (h1 rfl).maxHeight_piece_le h2.hasCurves h3 (mem_otherPieces.2 p.2)
        have h5 : BClass.rank δ (β.piece p.1).cls < toLex (maxHeight δ β.bInv + 1, 0) :=
          Prod.Lex.toLex_lt_toLex.2 (.inl (lt_of_le_of_lt ((Building.height_cls _).le.trans h4) (ENat.lt_add_one_iff hf'.ne |>.2 le_rfl)))
        change Position.rank δ (Position.of _ (pieceFloor p.1)) (β.piece p.1).cls < toLex (maxHeight δ β.cls.bInv + 1, 0)
        rw [bInv_cls]
        rcases lt_or_gt_of_ne p.2 with h6 | h6
        · rw [Position.of_lt h6]; exact h5
        · rw [Position.of_gt h6]; exact h5
    · exact (β.cls_piece hf hne c).imp id fun ⟨h2, h3, h4⟩ => ⟨.inr h2, h3, Prod.ext rfl h4⟩
  piece_iso := by
    rintro ⟨_ | _ | _, b⟩ β ⟨h1, rfl⟩ hc ht c
    · have hc := hc.resolve_left (by simp)
      exact ⟨Prod.ext rfl (β.cls_piece_eq hc ht c), Building.exists_pieceIso hc ht c⟩
    · obtain ⟨rfl, f, hf⟩ := exists_partIso_block (h1 rfl) ht c
      exact ⟨Prod.ext (Position.of_eq_block.2 floor_base_none) (cls_eq_of_iso f).symm, f, hf⟩
    · have hc := hc.resolve_left (by simp)
      exact ⟨Prod.ext rfl (β.cls_piece_eq hc ht c), Building.exists_pieceIso hc ht c⟩
  not_isTrivialCyl := by
    rintro ⟨_ | _ | _, b⟩ β ⟨h1, rfl⟩ hc ht x
    · exact Building.not_isTrivialCyl_of_isConn (hc.resolve_left (by simp)) ht x
    · exact (h1 rfl).not_isTrivialCyl le_rfl (δ.δ 0).pos ht x
    · exact Building.not_isTrivialCyl_of_isConn (hc.resolve_left (by simp)) ht x

end SFT
