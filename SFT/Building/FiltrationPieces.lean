import SFT.Building.FiltrationUnion

/-!
# The filtration of the invariants by the height

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.4, 3.5 and 13. The general structure is a stable Hamiltonian structure `(λ, ω)` on a closed manifold `Q`.

* **`maxHeight δ t`**: the supremum of the heights (numbers of floors) of the holomorphic buildings with the invariant `t`; it is `0` if there are none.
* **`maxHeight_comp`**: `h(t) + h(t') ≤ h(t ∘ t')`, and **`maxHeight_add`**: `h(t) + h(t') ≤ h(t + t')`, if holomorphic buildings with the invariants `t` and `t'` exist.
* `Building.Partition`: partitions of the floors, up to trivial cylinders, into parts, each inside one floor; `Building.connPartition`: the connected pieces, which are meant wherever no partition is named (`Building.floorPieces_eq`).
* `Building.floorPieces`, `Building.pieceBuilding`: the parts of a partition, by default the connected pieces of the floors which are not trivial cylinders, as buildings with one floor.
* **`Building.sum_maxHeight_le`**: let `α` be a stable building, not necessarily holomorphic, such that for every piece `α_c` there is a holomorphic building with the same invariant. Then `∑_c h(t(α_c)) ≤ h(t(α))`.
  **`Building.maxHeight_piece_lt`**: if `α` has at least two such pieces and `h(t(α)) < ∞`, then `h(t(α_c)) < h(t(α))` for every piece.
* `IsRealized δ t i`: `t` is the invariant of a holomorphic building with `i ≥ 1` floors, or of trivial cylinders, `i = 0`. `Building.isRealized_inv`, `Building.exists_split`: the invariant of `α` is composed from the invariants of the pieces.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. Realized invariants -/

section Realized

variable [T2Space Q] {J : H.CompatibleJ} (δ : WeightSequence J)

/-- **`t` is the invariant of a holomorphic building with `i ≥ 1` floors, or of trivial cylinders**, with `i = 0`. -/
def IsRealized (t : Invariants H) (i : ℕ) : Prop :=
  (i = 0 ∧ ∃ s, none ∉ s ∧ t = Invariants.cyl s) ∨ ∃ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic ∧ γ.inv = t ∧ γ.data.top + 1 = i

variable {δ} {t t' : Invariants H} {i i' : ℕ}

theorem IsRealized.exists_building (h : IsRealized δ t i) (hi : i ≠ 0) : ∃ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic ∧ γ.inv = t ∧ γ.data.top + 1 = i :=
  h.resolve_left fun h => hi h.1

theorem isRealized_cyl {s : Multiset (OrbitsStar H)} (hs : none ∉ s) : IsRealized δ (Invariants.cyl s) 0 := Or.inl ⟨rfl, s, hs, rfl⟩

theorem isRealized_inv_of (γ : Building H 3 (δ.δ 0).δ) (h : γ.IsHolomorphic) : IsRealized δ γ.inv (γ.data.top + 1) := Or.inr ⟨γ, h, rfl, rfl⟩

theorem IsRealized.none_notMem_neg (h : IsRealized δ t i) : none ∉ t.2.1 := by
  rcases h with ⟨-, s, hs, rfl⟩ | ⟨γ, -, rfl, -⟩
  exacts [hs, γ.none_notMem_neg]

theorem IsRealized.none_notMem_pos (h : IsRealized δ t i) : none ∉ t.2.2 := by
  rcases h with ⟨-, s, hs, rfl⟩ | ⟨γ, -, rfl, -⟩
  exacts [hs, γ.none_notMem_pos]

/-- **Stacking.** -/
theorem IsRealized.comp (h : IsRealized δ t i) (h' : IsRealized δ t' i') (hm : t.2.2 = t'.2.1) : IsRealized δ (t.comp t') (i + i') := by
  rcases h with ⟨rfl, s, hs, rfl⟩ | ⟨γ, h1, rfl, rfl⟩
  · obtain rfl : s = t'.2.1 := hm
    rw [Invariants.cyl_comp, zero_add]; exact h'
  · rcases h' with ⟨rfl, s, hs, rfl⟩ | ⟨γ', h2, rfl, rfl⟩
    · obtain rfl : γ.inv.2.2 = s := hm
      rw [Invariants.comp_cyl]; exact isRealized_inv_of γ h1
    · obtain ⟨M⟩ := Building.exists_matching_of_inv le_rfl (δ.δ 0).pos (δ.δ 0).lt hm
      exact Or.inr ⟨_, Building.isHolomorphic_stack M h1 h2, Building.inv_stack _ _ M, by rw [Building.top_stack]; omega⟩

variable [CompactSpace Q]

/-- **Unions.** -/
theorem IsRealized.add (h : IsRealized δ t i) (h' : IsRealized δ t' i') : IsRealized δ (t + t') (i + i') := by
  rcases h with ⟨rfl, s, hs, rfl⟩ | ⟨γ, h1, rfl, rfl⟩ <;> rcases h' with ⟨rfl, s', hs', rfl⟩ | ⟨γ', h2, rfl, rfl⟩
  · rw [← Invariants.cyl_add]
    exact isRealized_cyl fun h => (Multiset.mem_add.1 h).elim hs hs'
  · obtain ⟨β, h3, h4, h5⟩ := Building.exists_add_cyl h2 s hs
    exact Or.inr ⟨β, h3, by rw [h5, add_comm], by omega⟩
  · obtain ⟨β, h3, h4, h5⟩ := Building.exists_add_cyl h1 s' hs'
    exact Or.inr ⟨β, h3, h5, by omega⟩
  · obtain ⟨β, h3, h4, h5⟩ := Building.exists_add h1 h2
    exact Or.inr ⟨β, h3, h5, by omega⟩

theorem isRealized_sum {I : Type*} (A : Finset I) (f : I → Invariants H) (c : I → ℕ) (h : ∀ a ∈ A, IsRealized δ (f a) (c a)) : IsRealized δ (∑ a ∈ A, f a) (∑ a ∈ A, c a) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact isRealized_cyl (s := 0) (Multiset.notMem_zero _)
  | insert a A ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

end Realized

/-! ## 2. The largest height -/

section Height

variable [T2Space Q] {J : H.CompatibleJ} (δ : WeightSequence J)

/-- **The largest number of floors of a holomorphic building with the invariant `t`**, `∞` if it is not bounded, and `0` if there is no such building. -/
def maxHeight (t : Invariants H) : ℕ∞ := ⨆ γ : {γ : Building H 3 (δ.δ 0).δ // γ.IsHolomorphic ∧ γ.inv = t}, ((γ.1.data.top + 1 : ℕ) : ℕ∞)

variable {δ} {t t' : Invariants H}

theorem le_maxHeight {γ : Building H 3 (δ.δ 0).δ} (h : γ.IsHolomorphic) : ((γ.data.top + 1 : ℕ) : ℕ∞) ≤ maxHeight δ γ.inv :=
  le_iSup (fun γ' : {γ' : Building H 3 (δ.δ 0).δ // γ'.IsHolomorphic ∧ γ'.inv = γ.inv} => ((γ'.1.data.top + 1 : ℕ) : ℕ∞)) ⟨γ, h, rfl⟩

theorem maxHeight_ne_zero_iff : maxHeight δ t ≠ 0 ↔ ∃ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic ∧ γ.inv = t := by
  constructor
  · intro h
    by_contra h1
    refine h ?_
    have : IsEmpty {γ : Building H 3 (δ.δ 0).δ // γ.IsHolomorphic ∧ γ.inv = t} := ⟨fun γ => h1 ⟨γ.1, γ.2⟩⟩
    rw [maxHeight, iSup_of_empty]; rfl
  · rintro ⟨γ, h, rfl⟩ h0
    have := le_maxHeight h
    rw [h0] at this
    simp at this

theorem IsRealized.le_maxHeight {i : ℕ} (h : IsRealized δ t i) : (i : ℕ∞) ≤ maxHeight δ t := by
  rcases h with ⟨rfl, -⟩ | ⟨γ, h1, rfl, rfl⟩
  · simp
  · exact SFT.le_maxHeight h1

/-- If the largest height is finite and not `0`, then it is attained. -/
theorem exists_maxHeight (h0 : maxHeight δ t ≠ 0) (h : maxHeight δ t < ⊤) : ∃ i : ℕ, i ≠ 0 ∧ (i : ℕ∞) = maxHeight δ t ∧ IsRealized δ t i := by
  obtain ⟨γ, h1, h2⟩ := maxHeight_ne_zero_iff.1 h0
  have : Nonempty {γ : Building H 3 (δ.δ 0).δ // γ.IsHolomorphic ∧ γ.inv = t} := ⟨⟨γ, h1, h2⟩⟩
  obtain ⟨γ', h3⟩ := ENat.exists_eq_iSup_of_lt_top h
  exact ⟨_, Nat.succ_ne_zero _, h3, Or.inr ⟨γ'.1, γ'.2.1, γ'.2.2, rfl⟩⟩

/-- A sum of suprema is at most `M` if the sums of the values are. -/
theorem sum_maxHeight_le_of {I : Type*} (A : Finset I) (f : I → Invariants H) (h0 : ∀ a ∈ A, maxHeight δ (f a) ≠ 0) {M : ℕ∞}
    (hM : ∀ c : I → ℕ, (∀ a ∈ A, IsRealized δ (f a) (c a)) → ((∑ a ∈ A, c a : ℕ) : ℕ∞) ≤ M) : ∑ a ∈ A, maxHeight δ (f a) ≤ M := by
  classical
  rcases eq_or_ne M ⊤ with rfl | hMt
  · exact le_top
  have h2 : ∀ a ∈ A, ∃ i : ℕ, IsRealized δ (f a) i := fun a ha => by
    obtain ⟨γ, h1, h2⟩ := maxHeight_ne_zero_iff.1 (h0 a ha)
    exact ⟨_, Or.inr ⟨γ, h1, h2, rfl⟩⟩
  choose! j hj using h2
  have h1 : ∀ a ∈ A, maxHeight δ (f a) < ⊤ := fun a ha => by
    refine lt_of_le_of_lt (iSup_le fun β => ?_) (lt_top_iff_ne_top.2 hMt)
    refine le_trans ?_ (hM (fun b => if b = a then β.1.data.top + 1 else j b) fun b hb => ?_)
    · refine Nat.cast_le.2 ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun b => if b = a then β.1.data.top + 1 else j b) (fun _ _ => Nat.zero_le _) ha)
      simp
    · by_cases hba : b = a
      · subst hba
        exact Or.inr ⟨β.1, β.2.1, β.2.2, by simp⟩
      · simp only [hba, if_false]; exact hj b hb
  choose! c hc0 hc1 hc2 using fun a (ha : a ∈ A) => exists_maxHeight (h0 a ha) (h1 a ha)
  refine le_trans (le_of_eq ?_) (hM c hc2)
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun a ha => (hc1 a ha).symm

/-- **The first inequality**: `h(t) + h(t') ≤ h(t ∘ t')`, if the positive orbits of `t` are the negative orbits of `t'` and both invariants occur. -/
theorem maxHeight_comp (hm : t.2.2 = t'.2.1) (h : maxHeight δ t ≠ 0) (h' : maxHeight δ t' ≠ 0) : maxHeight δ t + maxHeight δ t' ≤ maxHeight δ (t.comp t') := by
  have h1 := sum_maxHeight_le_of (δ := δ) (Finset.univ : Finset Bool) (fun b => if b then t else t') (by rintro (_ | _) - <;> simpa) (M := maxHeight δ (t.comp t')) fun c hc => by
    rw [Fintype.sum_bool]
    exact (IsRealized.comp (hc true (Finset.mem_univ _)) (hc false (Finset.mem_univ _)) hm).le_maxHeight
  rwa [Fintype.sum_bool] at h1

/-- **The second inequality**: `h(t) + h(t') ≤ h(t + t')`, if both invariants occur. -/
theorem maxHeight_add [CompactSpace Q] (h : maxHeight δ t ≠ 0) (h' : maxHeight δ t' ≠ 0) : maxHeight δ t + maxHeight δ t' ≤ maxHeight δ (t + t') := by
  have h1 := sum_maxHeight_le_of (δ := δ) (Finset.univ : Finset Bool) (fun b => if b then t else t') (by rintro (_ | _) - <;> simpa) (M := maxHeight δ (t + t')) fun c hc => by
    rw [Fintype.sum_bool]
    exact (IsRealized.add (hc true (Finset.mem_univ _)) (hc false (Finset.mem_univ _))).le_maxHeight
  rwa [Fintype.sum_bool] at h1

end Height

/-! ## 3. The pieces of the floors -/

/-- A continuous function with values in `ℕ` which has the same value at the two points of each nodal pair is constant on the connected pieces. -/
theorem NodedSurface.eq_of_pieceOf {X : NodedSurface} {f : X.S → ℕ} (hf : Continuous f) (hn : ∀ x y, s(x, y) ∈ X.nodes → f x = f y) {x y : X.S} (h : X.pieceOf x = X.pieceOf y) : f x = f y := by
  have h1 : Continuous (Quot.lift f hn : X.Quo → ℕ) := continuous_quot_lift _ hf
  have h2 : (Quot.mk _ x : X.Quo) ∈ connectedComponent (Quot.mk _ y : X.Quo) := ConnectedComponents.coe_eq_coe'.1 h
  exact (isPreconnected_connectedComponent.image _ h1.continuousOn).subsingleton ⟨_, h2, rfl⟩ ⟨_, mem_connectedComponent, rfl⟩

namespace BuildingData

variable {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ}

theorem IsNode.symm {x y : X.S} (h : B.IsNode x y) : B.IsNode y x := ⟨by rw [Sym2.eq_swap]; exact h.1, h.2.symm⟩

/-- A nodal point inside a floor does not lie on a trivial cylinder. -/
theorem IsBuilding.not_isTrivialCyl_of_isNode (hB : B.IsBuilding k δ) {x y : X.S} (h : B.IsNode x y) : ¬ B.IsTrivialCyl x := fun ht =>
  hB.notMem_punct h (ht.mem_punct ⟨_, h.1, Sym2.mem_mk_left _ _⟩)

/-- A piece of a floor which contains a point of a trivial cylinder consists of trivial cylinders. -/
theorem IsBuilding.isTrivialCyl_iff_of_pieceOf (hB : B.IsBuilding k δ) {x y : X.S} (h : B.inner.pieceOf x = B.inner.pieceOf y) : B.IsTrivialCyl x ↔ B.IsTrivialCyl y := by
  classical
  let f : X.S → ℕ := fun x => if B.IsTrivialCyl x then 1 else 0
  have hf : Continuous f := continuous_const.if (fun x hx => by
    rw [isClopen_trivialCyl.frontier_eq] at hx; exact hx.elim) continuous_const
  have h1 : f x = f y := NodedSurface.eq_of_pieceOf (X := B.inner) hf (fun a b hab => by
    have h2 := mem_inner_nodes.1 hab
    have h3 : B.IsNode b a := h2.symm
    rw [show f a = 0 from if_neg (hB.not_isTrivialCyl_of_isNode h2), show f b = 0 from if_neg (hB.not_isTrivialCyl_of_isNode h3)]) h
  by_cases h2 : B.IsTrivialCyl x <;> by_cases h3 : B.IsTrivialCyl y <;> simp_all [f]

end BuildingData

namespace Building

section Pieces

variable {k : ℕ} {δ : OrbitsStar H → ℝ} (α : Building H k δ)

/-- **A partition of the floors of `α` into parts**, up to trivial cylinders: finitely many disjoint parts, each of them inside one floor and without trivial cylinders, which contain all points not on trivial cylinders. A part need not be connected.

**Where a statement names no partition, the connected pieces of the floors are meant**: `connPartition` is the only instance with global scope (`floorPieces_eq`, `mem_pieceSet_iff`). Every other partition is given explicitly, as a local instance or as an argument. -/
class Partition where
  idx : Type
  [fintype : Fintype idx]
  /-- a point of the part -/
  base : idx → α.dom.S
  set : idx → Set α.dom.S
  base_mem : ∀ c, base c ∈ set c
  isPart : ∀ c, α.data.IsPart (set c) (α.data.floor (base c)) (α.data.floor (base c))
  disjoint : ∀ {c c'}, c ≠ c' → Disjoint (set c) (set c')
  not_cyl : ∀ {c x}, x ∈ set c → ¬ α.data.IsTrivialCyl x
  exists_mem : ∀ {x}, ¬ α.data.IsTrivialCyl x → ∃ c, x ∈ set c

/-- **The connected pieces of the floors which are not trivial cylinders.** -/
def connPieces : Finset α.data.inner.PieceIdx := by
  classical
  exact (Set.toFinite {c | ∃ x, α.data.inner.pieceOf x = c ∧ ¬ α.data.IsTrivialCyl x}).toFinset

theorem mem_floorPieces {c : α.data.inner.PieceIdx} : c ∈ α.connPieces ↔ ∃ x, α.data.inner.pieceOf x = c ∧ ¬ α.data.IsTrivialCyl x := by
  rw [connPieces, Finite.mem_toFinset]; rfl

/-- **The partition of the floors into their connected pieces.** -/
instance (priority := low) connPartition : α.Partition where
  idx := α.connPieces
  base c := (α.mem_floorPieces.1 c.2).choose
  set c := {x | α.data.inner.pieceOf x = α.data.inner.pieceOf (α.mem_floorPieces.1 c.2).choose}
  base_mem _ := rfl
  isPart c := α.isBuilding.isPart_piece (α.mem_floorPieces.1 c.2).choose_spec.2
  disjoint {c c'} h := disjoint_left.2 fun _ hx hx' => h (Subtype.ext ((α.mem_floorPieces.1 c.2).choose_spec.1.symm.trans ((hx.symm.trans hx').trans (α.mem_floorPieces.1 c'.2).choose_spec.1)))
  not_cyl {c _} hx h := (α.mem_floorPieces.1 c.2).choose_spec.2 ((α.isBuilding.isTrivialCyl_iff_of_pieceOf hx).1 h)
  exists_mem {x} hx := ⟨⟨α.data.inner.pieceOf x, α.mem_floorPieces.2 ⟨x, rfl, hx⟩⟩, (α.mem_floorPieces.1 (α.mem_floorPieces.2 ⟨x, rfl, hx⟩)).choose_spec.1.symm⟩

/-- **The parts of the floors** in a partition; by default the connected pieces. -/
abbrev floorPieces [P : α.Partition] : Type := P.idx

instance [P : α.Partition] : Fintype α.floorPieces := P.fintype

variable {α}

/-- A point of the piece `c`. -/
def pieceBase [P : α.Partition] (c : α.floorPieces) : α.dom.S := P.base c

/-- For the partition into the connected pieces: the piece of the point `pieceBase c` is `c`. -/
theorem pieceBase_mem (c : α.floorPieces) : α.data.inner.pieceOf (pieceBase c) = c.1 := (α.mem_floorPieces.1 c.2).choose_spec.1

variable (α) in
/-- **If no partition is named, the parts are the connected pieces** of the floors which are not trivial cylinders. -/
theorem floorPieces_eq : α.floorPieces = α.connPieces := rfl

variable [P : α.Partition]

/-- The floor of the piece `c`. -/
def pieceFloor (c : α.floorPieces) : ℕ := α.data.floor (pieceBase c)

/-- The points of the piece `c`. -/
def pieceSet (c : α.floorPieces) : Set α.dom.S := P.set c

/-- The points of the connected piece `c`, if no partition is named. -/
theorem mem_pieceSet_iff (α : Building H k δ) (c : α.floorPieces) (x : α.dom.S) : x ∈ pieceSet c ↔ α.data.inner.pieceOf x = c.1 := by
  rw [← pieceBase_mem c]; exact Iff.rfl

theorem pieceBase_mem_pieceSet (c : α.floorPieces) : pieceBase c ∈ pieceSet c := P.base_mem c

theorem isPart_pieceSet (c : α.floorPieces) : α.data.IsPart (pieceSet c) (pieceFloor c) (pieceFloor c) := P.isPart c

theorem not_isTrivialCyl_of_mem_pieceSet {c : α.floorPieces} {x : α.dom.S} (hx : x ∈ pieceSet c) : ¬ α.data.IsTrivialCyl x := P.not_cyl hx

theorem pieceBase_not (c : α.floorPieces) : ¬ α.data.IsTrivialCyl (pieceBase c) := not_isTrivialCyl_of_mem_pieceSet (pieceBase_mem_pieceSet c)

theorem floor_of_mem_pieceSet {c : α.floorPieces} {x : α.dom.S} (hx : x ∈ pieceSet c) : α.data.floor x = pieceFloor c := ((isPart_pieceSet c).floor_le x hx).antisymm ((isPart_pieceSet c).floor_ge x hx)

theorem pieceSet_disjoint {c c' : α.floorPieces} (h : c ≠ c') : Disjoint (pieceSet c) (pieceSet c') := P.disjoint h

theorem exists_pieceSet {x : α.dom.S} (hx : ¬ α.data.IsTrivialCyl x) : ∃ c : α.floorPieces, x ∈ pieceSet c := P.exists_mem hx

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o)

/-- **The piece `c` as a stable building with one floor.** -/
def pieceBuilding (c : α.floorPieces) : Building H k δ := α.restrict hk hδ (isPart_pieceSet c)

theorem inv_pieceBuilding (c : α.floorPieces) : (pieceBuilding hk hδ c).inv = α.data.slab (pieceSet c) (pieceFloor c) (pieceFloor c) := BuildingData.inv_restrict _ hk hδ

theorem top_pieceBuilding (c : α.floorPieces) : (pieceBuilding hk hδ c).data.top = 0 := Nat.sub_self _

/-- **A floor is the union of its pieces and of trivial cylinders.** -/
theorem slab_floor [CompactSpace Q] (i : ℕ) :
    ∃ s, none ∉ s ∧ α.data.slab {x | α.data.floor x = i} i i = (∑ c ∈ Finset.univ.filter (fun c : α.floorPieces => pieceFloor c = i), (pieceBuilding hk hδ c).inv) + Invariants.cyl s := by
  classical
  have hB := α.isBuilding
  set A := Finset.univ.filter (fun c : α.floorPieces => pieceFloor c = i) with hA
  set T : Set α.dom.S := {x | α.data.floor x = i} ∩ {x | α.data.IsTrivialCyl x} with hT
  have hTc : IsClopen T := (hB.isClopen_floor (· = i)).inter BuildingData.isClopen_trivialCyl
  have h1 : {x | α.data.floor x = i} = (⋃ c ∈ A, pieceSet c) ∪ T := by
    ext x
    simp only [mem_union, mem_iUnion, exists_prop, hT, mem_inter_iff, mem_ofPred_eq, hA, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      by_cases h : α.data.IsTrivialCyl x
      · exact Or.inr ⟨hx, h⟩
      · obtain ⟨c, hc⟩ := exists_pieceSet h
        exact Or.inl ⟨c, (floor_of_mem_pieceSet hc).symm.trans hx, hc⟩
    · rintro (⟨c, hc, hx⟩ | h)
      · exact (floor_of_mem_pieceSet hx).trans hc
      · exact h.1
  have h2 : IsClopen (⋃ c ∈ A, pieceSet c) := isClopen_biUnion_finset fun c _ => (isPart_pieceSet c).clopen
  have h3 : Disjoint (⋃ c ∈ A, pieceSet c) T := disjoint_left.2 fun x hx hx' => by
    obtain ⟨c, -, hc⟩ := mem_iUnion₂.1 hx
    exact not_isTrivialCyl_of_mem_pieceSet hc hx'.2
  refine ⟨labels (α.data.negAll ∩ T) α.data.orbit, fun h => ?_, ?_⟩
  · obtain ⟨x, hx, h4⟩ := (mem_labels (hB.finite_punct.subset fun x hx => Or.inr hx.1)).1 h
    exact (hB.orbit_none x).1 h4 (Or.inr hx.1)
  · rw [h1, hB.slab_union hk hδ h2 hTc h3, hB.slab_biUnion hk hδ A _ (fun c _ => (isPart_pieceSet c).clopen) (fun c _ c' _ h => pieceSet_disjoint h),
      hB.slab_trivial hk hδ hTc (fun x hx => hx.2) fun x hx => hx.1]
    refine congrArg (· + _) (Finset.sum_congr rfl fun c hc => ?_)
    rw [inv_pieceBuilding, (Finset.mem_filter.1 hc).2]

end Pieces

section Holomorphic

variable [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J} {α : Building H 3 (δ.δ 0).δ} [α.Partition]

/-- The numbers of floors of the pieces on the floor `i`. -/
theorem isRealized_floor (c : α.floorPieces → ℕ) (hc : ∀ p, IsRealized δ (pieceBuilding le_rfl (δ.δ 0).pos p).inv (c p)) (i : ℕ) :
    IsRealized δ (α.data.slab {x | α.data.floor x = i} i i) (∑ p ∈ Finset.univ.filter (fun p : α.floorPieces => pieceFloor p = i), c p) := by
  obtain ⟨s, hs, h⟩ := slab_floor (α := α) le_rfl (δ.δ 0).pos i
  rw [h]
  exact (isRealized_sum _ _ c fun p _ => hc p).add (isRealized_cyl hs)

/-- **The invariant of `α` is realized by the floors of the buildings which realize the pieces**, one after the other. -/
theorem isRealized_slab (c : α.floorPieces → ℕ) (hc : ∀ p, IsRealized δ (pieceBuilding le_rfl (δ.δ 0).pos p).inv (c p)) {l h : ℕ} (hl : l ≤ h) (hh : h ≤ α.data.top) :
    IsRealized δ (α.data.slab {x | l ≤ α.data.floor x ∧ α.data.floor x ≤ h} l h) (∑ i ∈ Finset.Icc l h, ∑ p ∈ Finset.univ.filter (fun p : α.floorPieces => pieceFloor p = i), c p) := by
  have h1 := α.isBuilding.floorInduction le_rfl (δ.δ 0).pos (V := univ) isClopen_univ (fun _ _ _ => Iff.rfl) (IsRealized δ) (fun t t' i j hm h h' => h.comp h' hm) _ hl hh
    fun i _ _ => by rw [univ_inter]; exact isRealized_floor c hc i
  rwa [univ_inter] at h1

theorem isRealized_inv (c : α.floorPieces → ℕ) (hc : ∀ p, IsRealized δ (pieceBuilding le_rfl (δ.δ 0).pos p).inv (c p)) : IsRealized δ α.inv (∑ p, c p) := by
  classical
  have h1 := isRealized_slab c hc (Nat.zero_le _) le_rfl
  have h2 : {x | 0 ≤ α.data.floor x ∧ α.data.floor x ≤ α.data.top} = univ := eq_univ_of_forall fun x => ⟨Nat.zero_le _, α.isBuilding.floor_le x⟩
  rw [h2, BuildingData.slab_univ] at h1
  rwa [Finset.sum_fiberwise_of_maps_to (g := pieceFloor) (fun p _ => Finset.mem_Icc.2 ⟨Nat.zero_le _, α.isBuilding.floor_le _⟩)] at h1

/-- **`∑_c h(t(α_c)) ≤ h(t(α))`** for the pieces `α_c` of the floors of a stable building `α` which are not trivial cylinders, if the invariant of every piece is the invariant of a holomorphic building. The building `α`
need not be holomorphic. -/
theorem sum_maxHeight_le (h : ∀ p : α.floorPieces, maxHeight δ (pieceBuilding le_rfl (δ.δ 0).pos p).inv ≠ 0) :
    ∑ p : α.floorPieces, maxHeight δ (pieceBuilding le_rfl (δ.δ 0).pos p).inv ≤ maxHeight δ α.inv :=
  sum_maxHeight_le_of _ _ (fun p _ => h p) fun c hc => (isRealized_inv c fun p => hc p (Finset.mem_univ _)).le_maxHeight

/-- **The induction decreases**: if there are at least two pieces, and `h(t(α))` is finite, then `h(t(α_c)) < h(t(α))` for every piece. -/
theorem maxHeight_piece_lt (h : ∀ p : α.floorPieces, maxHeight δ (pieceBuilding le_rfl (δ.δ 0).pos p).inv ≠ 0) (hf : maxHeight δ α.inv < ⊤) {p p' : α.floorPieces} (hp : p ≠ p') :
    maxHeight δ (pieceBuilding le_rfl (δ.δ 0).pos p).inv < maxHeight δ α.inv := by
  classical
  have h1 := sum_maxHeight_le h
  have h2 : ∑ q ∈ {p, p'}, maxHeight δ (pieceBuilding le_rfl (δ.δ 0).pos q).inv ≤ maxHeight δ α.inv :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans h1
  rw [Finset.sum_pair hp] at h2
  refine lt_of_lt_of_le ?_ h2
  refine (ENat.add_one_le_iff (ne_of_lt (lt_of_le_of_lt (le_self_add.trans h2) hf))).1 ?_
  gcongr
  exact Order.one_le_iff_ne_zero.2 (h p')

/-- The number of the pieces is at most `h(t(α))`. -/
theorem card_floorPieces_le (h : ∀ p : α.floorPieces, maxHeight δ (pieceBuilding le_rfl (δ.δ 0).pos p).inv ≠ 0) : (Fintype.card α.floorPieces : ℕ∞) ≤ maxHeight δ α.inv := by
  refine le_trans ?_ (sum_maxHeight_le h)
  rw [← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum]
  exact Finset.sum_le_sum fun p _ => by rw [Nat.cast_one]; exact Order.one_le_iff_ne_zero.2 (h p)

/-- **The invariant of one piece `b` as a difference.** `t(α) = x ∘ ((b + (0, 0, 0, s, s)) ∘ y)`, where `x`, `y` are invariants of holomorphic buildings or of trivial cylinders. -/
theorem exists_split (h : ∀ p : α.floorPieces, maxHeight δ (pieceBuilding le_rfl (δ.δ 0).pos p).inv ≠ 0) (p : α.floorPieces) :
    ∃ (x y : Invariants H) (s : Multiset (OrbitsStar H)), none ∉ s ∧ (∃ i, IsRealized δ x i) ∧ (∃ j, IsRealized δ y j) ∧ x.2.2 = (pieceBuilding le_rfl (δ.δ 0).pos p).inv.2.1 + s ∧
      y.2.1 = (pieceBuilding le_rfl (δ.δ 0).pos p).inv.2.2 + s ∧ α.inv = x.comp (((pieceBuilding le_rfl (δ.δ 0).pos p).inv + Invariants.cyl s).comp y) := by
  classical
  have hB := α.isBuilding
  have hδ := (δ.δ 0).pos
  have hk : 3 ≤ 3 := le_rfl
  choose γ hγ1 hγ2 using fun q => maxHeight_ne_zero_iff.1 (h q)
  let c : α.floorPieces → ℕ := fun q => (γ q).data.top + 1
  have hc : ∀ q, IsRealized δ (pieceBuilding le_rfl (δ.δ 0).pos q).inv (c q) := fun q => Or.inr ⟨γ q, hγ1 q, hγ2 q, rfl⟩
  set i := pieceFloor p with hi
  have hit : i ≤ α.data.top := hB.floor_le _
  set b := (pieceBuilding le_rfl (δ.δ 0).pos p).inv with hb
  obtain ⟨s₀, hs₀, h1⟩ := slab_floor (α := α) hk hδ i
  set A := Finset.univ.filter (fun q : α.floorPieces => pieceFloor q = i) with hA
  have hpA : p ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  -- the other pieces of the floor of `p`
  set r : Invariants H := (∑ q ∈ A.erase p, (pieceBuilding hk hδ q).inv) + Invariants.cyl s₀ with hr
  have hrR : IsRealized δ r (∑ q ∈ A.erase p, c q) := (isRealized_sum _ _ c fun q _ => hc q).add (isRealized_cyl hs₀)
  have h2 : α.data.slab {x | α.data.floor x = i} i i = b + r := by rw [h1, hr, ← add_assoc, hb, Finset.add_sum_erase A (fun q => (pieceBuilding hk hδ q).inv) hpA]
  set f := α.data.slab {x | α.data.floor x = i} i i with hf
  have hnb : none ∉ b.2.2 := none_notMem_pos _
  -- the floors below and above
  obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x, (∃ i, IsRealized δ x i) ∧ x.2.2 = f.2.1 ∧ α.data.slab {x | 0 ≤ α.data.floor x ∧ α.data.floor x ≤ i} 0 i = x.comp f := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · refine ⟨Invariants.cyl f.2.1, ⟨0, isRealized_cyl (isRealized_floor c hc i).none_notMem_neg⟩, rfl, ?_⟩
      rw [Invariants.cyl_comp, hf, h0]
      congr 1; ext x; simp
    · obtain ⟨i', hi'⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h3 := hB.slab_comp hk hδ (V := univ) isClopen_univ (l := 0) (m := i') (h := i) (Nat.zero_le _) (by omega)
      have h4 := hB.slab_match (V := univ) (fun _ _ _ => Iff.rfl) (m := i') (by omega)
      have e : {x | i' + 1 ≤ α.data.floor x ∧ α.data.floor x ≤ i} = {x | α.data.floor x = i} := by ext x; simp only [mem_ofPred_eq]; omega
      rw [univ_inter, univ_inter, univ_inter, e] at h3
      refine ⟨_, ⟨_, isRealized_slab c hc (Nat.zero_le i') (by omega)⟩, ?_, by rw [h3, hf, hi']⟩
      refine Eq.trans (congrArg (fun A => labels A α.data.orbit) (Set.ext fun x => ?_)) (h4.trans (congrArg (fun A => labels A α.data.orbit) (Set.ext fun x => ?_)))
      · simp only [mem_inter_iff, mem_ofPred_eq, mem_univ, and_true]
        refine and_iff_left_of_imp fun h1 => ?_
        have := h1.2; omega
      · simp only [mem_inter_iff, mem_ofPred_eq, mem_univ, and_true, hi']
        exact (and_iff_left_of_imp fun h1 => h1.2).symm
  obtain ⟨y, hy1, hy2, hy3⟩ : ∃ y, (∃ i, IsRealized δ y i) ∧ f.2.2 = y.2.1 ∧ α.inv = (α.data.slab {x | 0 ≤ α.data.floor x ∧ α.data.floor x ≤ i} 0 i).comp y := by
    have h5 : {x | 0 ≤ α.data.floor x ∧ α.data.floor x ≤ α.data.top} = univ := eq_univ_of_forall fun x => ⟨Nat.zero_le _, hB.floor_le x⟩
    rcases hit.eq_or_lt with h0 | h0
    · refine ⟨Invariants.cyl f.2.2, ⟨0, isRealized_cyl (isRealized_floor c hc i).none_notMem_pos⟩, rfl, ?_⟩
      have h6 : (α.data.slab {x | 0 ≤ α.data.floor x ∧ α.data.floor x ≤ i} 0 i).2.2 = f.2.2 := by rw [hx3]; rfl
      rw [← h6, Invariants.comp_cyl, h0, h5, BuildingData.slab_univ]
    · have h3 := hB.slab_comp hk hδ (V := univ) isClopen_univ (l := 0) (m := i) (h := α.data.top) (Nat.zero_le _) h0
      have h4 := hB.slab_match (V := univ) (fun _ _ _ => Iff.rfl) (m := i) h0
      rw [univ_inter, univ_inter, univ_inter, h5, BuildingData.slab_univ] at h3
      refine ⟨_, ⟨_, isRealized_slab c hc (show i + 1 ≤ α.data.top from h0) le_rfl⟩, ?_, h3⟩
      refine Eq.trans (congrArg (fun A => labels A α.data.orbit) (Set.ext fun x => ?_)) (h4.trans (congrArg (fun A => labels A α.data.orbit) (Set.ext fun x => ?_)))
      · simp only [mem_inter_iff, mem_ofPred_eq, mem_univ, and_true]
        exact and_iff_left_of_imp fun h1 => h1.2
      · simp only [mem_inter_iff, mem_ofPred_eq, mem_univ, and_true]
        refine (and_iff_left_of_imp fun h1 => ?_).symm
        have := h1.2; omega
  -- the piece `p` first, then the other pieces of its floor
  have h7 : f = (b + Invariants.cyl r.2.1).comp (Invariants.cyl b.2.2 + r) := by rw [Invariants.comp_add_cyl, h2]
  obtain ⟨_, hy1⟩ := hy1
  refine ⟨x, (Invariants.cyl b.2.2 + r).comp y, r.2.1, hrR.none_notMem_neg, hx1, ⟨_, ((isRealized_cyl hnb).add hrR).comp hy1 ?_⟩, ?_, rfl, ?_⟩
  · rw [← hy2, h2]; rfl
  · rw [hx2, h2]; rfl
  · rw [hy3, hx3, h7]
    rw [Invariants.comp_assoc, Invariants.comp_assoc]

end Holomorphic

end Building

end SFT
