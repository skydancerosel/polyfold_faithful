import SFT.Perturbation.InductionClasses
import SFT.Perturbation.PartitionIso
import SFT.Building.BuildingConvergeFamily

/-!
# Keys for the data of the pieces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 18; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4.

A consistent perturbation is constructed by an induction over the classes of buildings: the data of a building with several floors are formed with the data of its pieces, and the data of a piece depend on its class only. For the buildings with a marked sphere the class of a piece does not suffice: a piece below the marked sphere has the
data of one perturbation, and a piece above it those of another one, also if the two pieces are isomorphic. Here the index of the data is a key, which contains the class and may contain more.

* **`DataKeys δ K`**: a type `K` of keys with the set `Mem a` of the buildings with the key `a`, a partition of the floors of these buildings, the keys of the parts, and an order for the induction.
* The instance for `K = BClass H`: the key of a building is its class, and the parts are the connected pieces. This is the case of a consistent perturbation; the statements for this `K` are the statements about classes.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q]

/-- **The number of floors** of a building whose pieces have classes with holomorphic buildings is at most the height of its class. -/
theorem floors_lt_height {δ : WeightSequence J} {a : BClass H} {α : Building H 3 (δ.δ 0).δ} (hα : α.cls = a) (h : ∀ p : α.floorPieces, (α.piece p).cls ∉ emptyClasses δ) : ((α.data.top + 1 : ℕ) : ℕ∞) ≤ a.height δ := by
  have h1 : ∀ p : α.floorPieces, maxHeight δ (α.piece p).inv ≠ 0 := fun p => by rw [← Building.height_cls]; exact h p
  have h2 := Building.sum_maxHeight_le h1
  rw [← hα, Building.height_cls]
  refine le_trans ?_ h2
  have h3 : ∀ i : Fin (α.data.top + 1), ∃ p : α.floorPieces, Building.pieceFloor p = i := fun i => by
    obtain ⟨x, hx, hx'⟩ := α.isBuilding.nontrivial i (Nat.lt_succ_iff.1 i.2)
    obtain ⟨c, hc⟩ := Building.exists_pieceSet hx'
    exact ⟨c, (Building.floor_of_mem_pieceSet hc).symm.trans hx⟩
  choose f hf using h3
  have h4 : Function.Injective f := fun i j hij => Fin.ext (by rw [← hf i, ← hf j, hij])
  have h5 := Fintype.card_le_of_injective f h4
  rw [Fintype.card_fin] at h5
  calc ((α.data.top + 1 : ℕ) : ℕ∞) ≤ (Fintype.card α.floorPieces : ℕ∞) := by exact_mod_cast h5
    _ = ∑ _p : α.floorPieces, (1 : ℕ∞) := by simp
    _ ≤ ∑ p : α.floorPieces, maxHeight δ (α.piece p).inv := Finset.sum_le_sum fun p _ => Order.one_le_iff_ne_zero.2 (h1 p)

/-- If all pieces of `α` have classes with holomorphic buildings, then so has `α`. -/
theorem cls_notMem_of_pieces {δ : WeightSequence J} {α : Building H 3 (δ.δ 0).δ} (h : ∀ p : α.floorPieces, (α.piece p).cls ∉ emptyClasses δ) : α.cls ∉ emptyClasses δ := fun ha => by
  have h1 : ∀ p : α.floorPieces, maxHeight δ (α.piece p).inv ≠ 0 := fun p => by rw [← Building.height_cls]; exact h p
  have h2 := Building.sum_maxHeight_le h1
  have h3 : maxHeight δ α.inv = 0 := by rw [← Building.height_cls]; exact ha
  let p₀ : α.floorPieces := Classical.arbitrary _
  exact h1 p₀ (le_antisymm (((Finset.single_le_sum (f := fun p : α.floorPieces => maxHeight δ (α.piece p).inv) (fun _ _ => zero_le) (Finset.mem_univ p₀)).trans h2).trans h3.le) zero_le)

/-- The classes of the pieces, as a multiset. -/
def pieceClasses {δ : WeightSequence J} (α : Building H 3 (δ.δ 0).δ) : Multiset (BClass H) := (Finset.univ : Finset α.floorPieces).val.map fun c => (α.piece c).cls

/-- **Only finitely many multisets of classes occur for the pieces** of buildings of the class `a`, if the classes of all pieces have holomorphic buildings. -/
theorem finite_pieceClasses {δ : WeightSequence J} (hc : ModuliCompact δ) (a : BClass H) :
    {m : Multiset (BClass H) | ∃ α : Building H 3 (δ.δ 0).δ, α.cls = a ∧ (∀ c, (α.piece c).cls ∉ emptyClasses δ) ∧ pieceClasses α = m}.Finite := by
  refine (hc.finite_piece_classes a.inv).subset ?_
  rintro _ ⟨α, h1, h2, rfl⟩
  exact ⟨α, by rw [← h1, Building.inv_cls], fun c => by rw [← Building.height_cls]; exact h2 c, rfl⟩

/-- **Keys for the data of the pieces.** `Mem a β`: the building `β` has the key `a`; then it has the class `cls a`. The floors of `β` are divided by the partition `part a β`, and its part `c` has the key `key a β c`. For a key with `free a` only the buildings with at least two floors are products of smaller data; for the other keys this holds
for all buildings. `IsEmpty a`: there is no holomorphic building with the key `a`. `ht a` bounds the number of the floors, and `rank a` is the order of the induction. All laws are required for the buildings with the key `a` only. -/
class DataKeys (δ : WeightSequence J) (K : Type) where
  cls : K → BClass H
  Mem : K → Building H 3 (δ.δ 0).δ → Prop
  /-- the set of the buildings with the key `a`, in the space of buildings -/
  memSet : K → Set (buildingsData δ).gct.toGroupoidStr.OrbitSpace
  mem_memSet : ∀ (a : K) (β : Building H 3 (δ.δ 0).δ), buildingClass δ β ∈ memSet a ↔ Mem a β
  isClopen_memSet : ∀ a, IsClopen (memSet a)
  cls_eq : ∀ (a : K) (β : Building H 3 (δ.δ 0).δ), Mem a β → β.cls = cls a
  free : K → Prop
  part : K → ∀ β : Building H 3 (δ.δ 0).δ, β.Partition
  key : ∀ (a : K) (β : Building H 3 (δ.δ 0).δ), (part a β).idx → K
  /-- (K0): the parts have their keys. -/
  mem_key : ∀ (a : K) (β : Building H 3 (δ.δ 0).δ), Mem a β → letI := part a β; ∀ c : β.floorPieces, Mem (key a β c) (β.piece c)
  /-- (K1): isomorphisms carry the parts to parts. -/
  carries : ∀ (a : K) (β β' : Building H 3 (δ.δ 0).δ), Mem a β → ∀ f : Building.Iso β β', letI := part a β; letI := part a β'; f.CarriesParts
  /-- (K1): isomorphisms keep the keys of the parts. -/
  key_iso : ∀ (a : K) (β β' : Building H 3 (δ.δ 0).δ), Mem a β → ∀ f : Building.Iso β β', letI := part a β; letI := part a β'; ∀ (c : β.floorPieces) (c' : β'.floorPieces) (g : Building.Iso (β.piece c) (β'.piece c')), (∀ y, β'.pieceIncl c' (g.φ.φ y) = f.φ.φ (β.pieceIncl c y)) → key a β' c' = key a β c
  /-- the keys of the parts are free -/
  free_key : ∀ (a : K) (β : Building H 3 (δ.δ 0).δ), Mem a β → ∀ c, free (key a β c)
  IsEmpty : K → Prop
  /-- a key with a holomorphic building is not empty -/
  not_isEmpty : ∀ (a : K) (β : Building H 3 (δ.δ 0).δ), Mem a β → β.IsHolomorphic → ¬ IsEmpty a
  ht : K → ℕ∞
  ht_lt_top : ModuliCompact δ → ∀ a, ht a < ⊤
  /-- the number of the floors, if no key of a part is empty -/
  le_ht : ∀ (a : K) (β : Building H 3 (δ.δ 0).δ), Mem a β → (∀ c, ¬ IsEmpty (key a β c)) → ((β.data.top + 1 : ℕ) : ℕ∞) ≤ ht a
  /-- a building whose parts have keys which are not empty has a key which is not empty -/
  not_isEmpty_of_parts : ∀ (a : K) (β : Building H 3 (δ.δ 0).δ), Mem a β → (∀ c, ¬ IsEmpty (key a β c)) → ¬ IsEmpty a
  /-- (K5): only finitely many multisets of keys occur for the parts of the buildings with the key `a`, if the keys of the parts are not empty. -/
  finite_keys : ModuliCompact δ → ∀ a, {m : Multiset K | ∃ β : Building H 3 (δ.δ 0).δ, Mem a β ∧ (∀ c, ¬ IsEmpty (key a β c)) ∧ (letI := part a β; (Finset.univ : Finset β.floorPieces).val.map (key a β)) = m}.Finite
  rank : K → ℕ∞ ×ₗ ℕ
  /-- (K4): the keys of the parts come before `a`, or `a` is free and the building has one floor and one part. -/
  key_lt : ∀ (a : K) (β : Building H 3 (δ.δ 0).δ), Mem a β → ht a < ⊤ → (∀ c, ¬ IsEmpty (key a β c)) → ∀ c, rank (key a β c) < rank a ∨ (free a ∧ β.data.top = 0 ∧ key a β c = a)
  /-- a building with a free key and one floor is its only part -/
  piece_iso : ∀ (a : K) (β : Building H 3 (δ.δ 0).δ), Mem a β → free a → β.data.top = 0 → letI := part a β; ∀ c : β.floorPieces, key a β c = a ∧ ∃ f : Building.Iso (β.piece c) β, ∀ y, f.φ.φ y = β.pieceIncl c y
  not_isTrivialCyl : ∀ (a : K) (β : Building H 3 (δ.δ 0).δ), Mem a β → free a → β.data.top = 0 → ∀ x, ¬ β.data.IsTrivialCyl x

/-- **The keys of a consistent perturbation are the classes**, and the parts are the connected pieces. -/
@[reducible] instance dataKeysClass (δ : WeightSequence J) : DataKeys δ (BClass H) where
  cls a := a
  Mem a β := β.cls = a
  memSet a := classSet δ a
  mem_memSet a β := π_mem_classSet (a := a) (β, none)
  isClopen_memSet := isClopen_classSet
  cls_eq _ _ h := h
  free a := a.IsConn
  part _ β := β.connPartition
  key _ β c := (β.piece c).cls
  mem_key _ _ _ _ := rfl
  carries _ _ _ _ f := f.carriesParts
  key_iso _ _ _ _ _ _ _ g _ := Building.cls_iso g le_rfl (δ.δ 0).pos (δ.δ 0).lt
  free_key _ β _ c := Building.cls_pieceBuilding_isConn c
  IsEmpty a := a ∈ emptyClasses δ
  not_isEmpty _ _ h h' := h ▸ h'.cls_notMem
  ht a := a.height δ
  ht_lt_top hc a := hc.maxHeight_lt_top a.inv
  le_ht a β hβ h := floors_lt_height hβ h
  not_isEmpty_of_parts _ _ h h' := h ▸ cls_notMem_of_pieces h'
  finite_keys hc a := finite_pieceClasses hc a
  rank a := a.rank δ
  key_lt a β h hf hne c := by
    subst h
    exact β.cls_piece hf hne c
  piece_iso a β h hc ht c := by
    subst h
    exact ⟨β.cls_piece_eq hc ht c, Building.exists_pieceIso hc ht c⟩
  not_isTrivialCyl a β h hc ht x := Building.not_isTrivialCyl_of_isConn (h ▸ hc) ht x

namespace DataKeys

variable {δ : WeightSequence J} {K : Type} [DataKeys δ K]

variable (δ) in
/-- The order of the induction: the key `b` comes before the key `a`. -/
def Lt (b a : K) : Prop := rank (δ := δ) b < rank (δ := δ) a

theorem lt_wf : WellFounded (Lt δ : K → K → Prop) := InvImage.wf _ wellFounded_lt

theorem Lt.trans {a b c : K} (h : Lt δ a b) (h' : Lt δ b c) : Lt δ a c := lt_trans (α := ℕ∞ ×ₗ ℕ) h h'

/-- Isomorphic buildings have the same keys. -/
theorem Mem.iso {a : K} {β β' : Building H 3 (δ.δ 0).δ} (h : Mem a β) (f : Building.Iso β β') : Mem a β' := by
  have e : buildingClass δ β = buildingClass δ β' := (buildingClass_eq_iff none).2 ⟨f⟩
  exact (mem_memSet a β').1 (e ▸ (mem_memSet a β).2 h)

/-- **An isomorphism gives for every part of `β'` an isomorphic part of `β` with the same key.** -/
theorem exists_iso_part {a : K} {β β' : Building H 3 (δ.δ 0).δ} (h : Mem a β) (f : Building.Iso β β') : letI := part a β; letI := part a β'; ∀ c' : β'.floorPieces, ∃ c : β.floorPieces, Nonempty (Building.Iso (β.piece c) (β'.piece c')) ∧ key a β' c' = key a β c := by
  letI := part a β; letI := part a β'
  intro c'
  obtain ⟨κ, hκ, hg⟩ := Building.exists_partsEquiv f (carries a β β' h f)
  obtain ⟨c, rfl⟩ := hκ.2 c'
  obtain ⟨g, hg⟩ := hg c
  exact ⟨c, ⟨g⟩, key_iso a β β' h f c (κ c) g hg⟩

/-- The keys of the parts come before `a`, if they are not empty and the building has at least two floors for a free key `a`. -/
theorem key_lt' (hc : ModuliCompact δ) {a : K} {β : Building H 3 (δ.δ 0).δ} (h : Mem a β) (ht : free (δ := δ) a → 1 ≤ β.data.top) (hne : ∀ c, ¬ IsEmpty (δ := δ) (key a β c)) (c : (part a β).idx) : Lt δ (key a β c) a := by
  rcases key_lt a β h (ht_lt_top hc a) hne c with h1 | ⟨h1, h2, -⟩
  · exact h1
  · exact absurd (ht h1) (by rw [h2]; exact Nat.not_succ_le_zero 0)

/-- Only finitely many keys occur for the parts of the buildings with the key `a`, if the keys of the parts are not empty. -/
theorem finite_partKeys (hc : ModuliCompact δ) (a : K) : {b : K | ∃ (β : Building H 3 (δ.δ 0).δ) (c : (part a β).idx), Mem a β ∧ (∀ c, ¬ IsEmpty (δ := δ) (key a β c)) ∧ key a β c = b}.Finite := by
  classical
  refine ((finite_keys hc a).biUnion fun m _ => m.toFinset.finite_toSet).subset ?_
  rintro _ ⟨β, c, h1, h2, rfl⟩
  letI := part a β
  exact mem_iUnion₂.2 ⟨_, ⟨β, h1, h2, rfl⟩, Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨c, Finset.mem_univ c, rfl⟩)⟩

/-- A key `a` with a building whose parts have keys which are not empty has the height `≥ 1`. -/
theorem one_le_ht {a : K} {β : Building H 3 (δ.δ 0).δ} (h : Mem a β) (hne : ∀ c, ¬ IsEmpty (δ := δ) (key a β c)) : 1 ≤ ht (δ := δ) a :=
  le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)) (le_ht a β h hne)

end DataKeys

end SFT
