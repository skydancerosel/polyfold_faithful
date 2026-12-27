import SFT.Building.FiltrationClasses

/-!
# The classes of buildings and the order of the induction

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 and 18; blueprint for the consistent perturbations, Sections 3 and 5.

* **`BClass H`**: a class `a` is a type (genera, number of the marked points, orbits at the free punctures) together with an area. `Building.cls α` is the class of `α`, `BClass.inv a` the invariant `((A, χ, m), N, P)` of the buildings of the class `a`.
* **`classSet δ a`**: the set `Z_a` of the points of the space of stable buildings which have the class `a`; `isClopen_classSet`.
* `BClass.height δ a`: the largest number of floors of a holomorphic building with the invariant of `a`, and `0` if there is none. (`D(a)` of the blueprint is `height - 1`.)
* **`BClass.Lt δ a b`**: the order of the induction: first the height, and for equal heights the connected classes come before the other ones. `BClass.lt_wf`.
* **`Building.cls_piece`**: if all pieces of `α` (which are not trivial cylinders) have classes with holomorphic buildings, then the class of every piece comes before the class of `α`, or `α` is connected and has only one floor, and the piece has the class of `α`.
* **`exists_recursion`**: a construction by recursion with choices along a well-founded order, with data which are never changed later. On a set of indices (the classes without holomorphic buildings) the data are given in advance.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface

/-! ## 1. Recursion with choices -/

section Recursion

universe u v

variable {ι : Type u} {T : ι → Type v}

/-- **Recursion with choices.** `lt` is well-founded, on `N` the data are `x₀`, and `G 𝒟 c` is a condition on the data `𝒟` at `c`, which reads `𝒟` only at `N`, at `c`, and at the indices before `c`. If one can always choose new data at `c`, and only there, as soon as the conditions hold before `c`, then
there are data `𝒟` with all conditions. -/
theorem exists_recursion {lt : ι → ι → Prop} (hwf : WellFounded lt) (N : Set ι) (x₀ : ∀ c, T c) (G : (∀ c, T c) → ι → Prop)
    (hloc : ∀ (𝒟 𝒟' : ∀ c, T c) (c : ι), c ∉ N → (∀ b ∈ N, 𝒟 b = x₀ b) → (∀ b ∈ N, 𝒟' b = x₀ b) → 𝒟 c = 𝒟' c → (∀ b, lt b c → 𝒟 b = 𝒟' b) → G 𝒟 c → G 𝒟' c)
    (hstep : ∀ (𝒟 : ∀ c, T c) (c : ι), c ∉ N → (∀ b ∈ N, 𝒟 b = x₀ b) → (∀ b, b ∉ N → lt b c → G 𝒟 b) → ∃ 𝒟' : ∀ c, T c, (∀ b, b ≠ c → 𝒟' b = 𝒟 b) ∧ G 𝒟' c) (htr : ∀ a b c, lt a b → lt b c → lt a c) :
    ∃ 𝒟 : ∀ c, T c, (∀ c ∈ N, 𝒟 c = x₀ c) ∧ ∀ c, c ∉ N → G 𝒟 c := by
  classical
  -- the data before `c`, extended by `x₀`
  let ext : ∀ c, (∀ b, lt b c → T b) → ∀ b, T b := fun c f b => if h : b ∉ N ∧ lt b c then f b h.2 else x₀ b
  let good : ∀ c, (∀ b, T b) → Prop := fun c 𝒟 => c ∉ N ∧ (∀ b ∈ N, 𝒟 b = x₀ b) ∧ ∀ b, b ∉ N → lt b c → G 𝒟 b
  let F : ∀ c, (∀ b, lt b c → T b) → T c := fun c f => if h : good c (ext c f) then (hstep _ c h.1 h.2.1 h.2.2).choose c else x₀ c
  let 𝒟 : ∀ c, T c := hwf.fix F
  have h𝒟 : ∀ c, 𝒟 c = F c fun b _ => 𝒟 b := fun c => hwf.fix_eq F c
  have hN : ∀ c ∈ N, 𝒟 c = x₀ c := fun c hc => by
    rw [h𝒟]; exact dif_neg fun h => h.1 hc
  have hext : ∀ c b, b ∈ N ∨ lt b c → ext c (fun b _ => 𝒟 b) b = 𝒟 b := fun c b hb => by
    by_cases h : b ∉ N ∧ lt b c
    · exact dif_pos h
    · refine (dif_neg h).trans (hN b ?_).symm
      by_contra h'
      exact h ⟨h', hb.resolve_left h'⟩
  refine ⟨𝒟, hN, fun c => hwf.induction (C := fun c => c ∉ N → G 𝒟 c) c fun c ih hc => ?_⟩
  have h1 : good c (ext c fun b _ => 𝒟 b) := by
    refine ⟨hc, fun b hb => (hext c b (Or.inl hb)).trans (hN b hb), fun b hb hbc => ?_⟩
    refine hloc 𝒟 _ b hb hN (fun b hb => (hext c b (Or.inl hb)).trans (hN b hb)) (hext c b (Or.inr hbc)).symm (fun b' hb' => (hext c b' (Or.inr (htr _ _ _ hb' hbc))).symm) (ih b hbc hb)
  have h2 : 𝒟 c = (hstep _ c h1.1 h1.2.1 h1.2.2).choose c := (h𝒟 c).trans (dif_pos h1)
  obtain ⟨h3, h4⟩ := (hstep _ c h1.1 h1.2.1 h1.2.2).choose_spec
  exact hloc _ 𝒟 c hc (fun b hb => (h3 b fun h => hc (h ▸ hb)).trans ((hext c b (Or.inl hb)).trans (hN b hb))) hN h2.symm
    (fun b hb => (h3 b fun h => hwf.irrefl.irrefl c (h ▸ hb)).trans (hext c b (Or.inr hb))) h4

end Recursion

/-! ## 2. Classes -/

section Classes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}

/-- **The classes of buildings**: genera, number of the marked points, orbits at the negative and at the positive free punctures, and the area. -/
abbrev BClass (H : StableHamiltonian E Q n) : Type := (Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)) × ℝ

variable {H : StableHamiltonian E Q n}

/-- The invariant `((A, χ, m), N, P)` of the buildings of a class. -/
def BClass.inv (a : BClass H) : Invariants H :=
  ((a.2, (a.1.1.map fun g => 2 - 2 * g).sum - Multiset.card a.1.2.2.1 - Multiset.card a.1.2.2.2, a.1.2.1), a.1.2.2.1, a.1.2.2.2)

/-- A class is connected if it has one genus. -/
def BClass.IsConn (a : BClass H) : Prop := Multiset.card a.1.1 = 1

namespace Building

variable {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- **The class of a building.** -/
def cls (α : Building H k δ) : BClass H := (α.type, α.inv.1.1)

theorem inv_cls (α : Building H k δ) : α.cls.inv = α.inv := by
  refine Prod.ext (Prod.ext rfl (Prod.ext α.euler_eq.symm ?_)) rfl
  change α.data.mark.ncard = (α.data.mark ∩ univ).ncard
  rw [inter_univ]

theorem cls_iso [T2Space Q] {α β : Building H k δ} (f : Iso α β) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) : β.cls = α.cls :=
  Prod.ext (type_iso f hk hδ hδ') (congrArg (fun t => t.1.1) (inv_iso f hk hδ hδ'))

/-- A building whose class is connected has a connected domain (as a noded surface). -/
theorem pieceOf_eq_of_isConn {α : Building H k δ} (h : α.cls.IsConn) (x y : α.dom.S) : α.dom.pieceOf x = α.dom.pieceOf y := by
  classical
  let _ := Fintype.ofFinite α.dom.PieceIdx
  have h1 : Fintype.card α.dom.PieceIdx = 1 := by
    have h2 : Multiset.card ((@Finset.univ α.dom.PieceIdx (Fintype.ofFinite _)).val.map fun c => (α.dom.piece c).arithGenus) = 1 := h
    rw [Multiset.card_map] at h2
    exact h2
  exact (Fintype.card_le_one_iff_subsingleton.1 h1.le).elim _ _

theorem isConn_of_pieceOf_eq (α : Building H k δ) (x₀ : α.dom.S) (hc : ∀ x, α.dom.pieceOf x = α.dom.pieceOf x₀) : α.cls.IsConn := by
  have h1 : α.cls = _ := α.class_eq x₀ hc
  rw [BClass.IsConn, h1]
  exact Multiset.card_singleton _

end Building

variable {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

theorem Building.cls_pieceBuilding_isConn {α : Building H 3 (δ.δ 0).δ} (p : α.floorPieces) : (pieceBuilding le_rfl (δ.δ 0).pos p).cls.IsConn := by
  obtain ⟨y, -, -⟩ := (pieceBuilding le_rfl (δ.δ 0).pos p).isBuilding.nontrivial 0 (Nat.zero_le _)
  exact isConn_of_pieceOf_eq _ y fun y' => pieceOf_pieceBuilding _ _ p y y'

/-! ## 3. The set of a class -/

/-- **The set `Z_a`** of the points of the space of stable buildings with the class `a`. -/
def classSet [CompactSpace Q] (δ : WeightSequence J) (a : BClass H) : Set (buildingsData δ).gct.toGroupoidStr.OrbitSpace :=
  {z | ∃ α : (buildings δ).Obj, (buildingsData δ).gct.toGroupoidStr.π α = z ∧ α.1.cls = a}

section Compact

variable [CompactSpace Q]

theorem π_mem_classSet {a : BClass H} (α : (buildings δ).Obj) : (buildingsData δ).gct.toGroupoidStr.π α ∈ classSet δ a ↔ α.1.cls = a := by
  refine ⟨?_, fun h => ⟨α, rfl, h⟩⟩
  rintro ⟨β, h1, h2⟩
  obtain ⟨f⟩ := (namedBuildings_π_eq_iff _ _ _ _ _).1 h1
  exact (Building.cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt).trans h2

theorem isOpen_classSet_mem (S : Set (BClass H)) : IsOpen (⋃ a ∈ S, classSet δ a) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  obtain ⟨a, ha, α, rfl, h⟩ := mem_iUnion₂.1 hz
  filter_upwards [eventually_profile α] with z hz'
  obtain ⟨β, rfl⟩ := Quotient.exists_rep z
  obtain ⟨-, h1, h2, -⟩ := hz' β rfl
  exact mem_iUnion₂.2 ⟨a, ha, β, rfl, (Prod.ext h2 (congrArg (fun t => t.1.1) h1)).trans h⟩

/-- **`Z_a` is open and closed.** -/
theorem isClopen_classSet (a : BClass H) : IsClopen (classSet δ a) := by
  have h1 : IsOpen (classSet δ a) := by simpa using isOpen_classSet_mem (δ := δ) {a}
  refine ⟨⟨?_⟩, h1⟩
  convert isOpen_classSet_mem (δ := δ) {a}ᶜ using 1
  ext z
  obtain ⟨α, rfl⟩ := Quotient.exists_rep z
  have key : ∀ b : BClass H, Quotient.mk _ α ∈ classSet δ b ↔ α.1.cls = b := fun b => π_mem_classSet (a := b) α
  rw [mem_compl_iff, key, mem_iUnion₂]
  exact ⟨fun h => ⟨_, h, (key _).2 rfl⟩, fun ⟨b, h1, h2⟩ h => h1 (((key b).1 h2).symm.trans h)⟩

end Compact

/-! ## 4. The order -/

/-- **The height of a class**: the largest number of floors of a holomorphic building with the invariant of the class, `0` if there is none. -/
def BClass.height (δ : WeightSequence J) (a : BClass H) : ℕ∞ := SFT.maxHeight δ a.inv

theorem Building.height_cls (α : Building H 3 (δ.δ 0).δ) : α.cls.height δ = SFT.maxHeight δ α.inv := congrArg _ α.inv_cls

open Classical in
/-- The rank of a class: the height, and `0` for connected classes, `1` for the other ones. -/
def BClass.rank (δ : WeightSequence J) (a : BClass H) : ℕ∞ ×ₗ ℕ := toLex (a.height δ, if a.IsConn then 0 else 1)

/-- **The order of the induction**: the class `a` comes before the class `b`. -/
def BClass.Lt (δ : WeightSequence J) (a b : BClass H) : Prop := a.rank δ < b.rank δ

theorem BClass.lt_wf (δ : WeightSequence J) : WellFounded (BClass.Lt δ : BClass H → BClass H → Prop) := InvImage.wf _ wellFounded_lt

theorem BClass.Lt.trans {a b c : BClass H} (h : a.Lt δ b) (h' : b.Lt δ c) : a.Lt δ c := lt_trans (α := ℕ∞ ×ₗ ℕ) h h'

theorem BClass.lt_of_height {a b : BClass H} (h : a.height δ < b.height δ) : a.Lt δ b := Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

theorem BClass.lt_of_isConn {a b : BClass H} (h : a.height δ ≤ b.height δ) (ha : a.IsConn) (hb : ¬ b.IsConn) : a.Lt δ b := by
  refine Prod.Lex.toLex_lt_toLex.2 (h.lt_or_eq.imp id fun h => ⟨h, ?_⟩)
  simp [ha, hb]

variable (δ) in
/-- The classes without holomorphic buildings. -/
def emptyClasses : Set (BClass H) := {a | a.height δ = 0}

theorem Building.IsHolomorphic.cls_notMem {α : Building H 3 (δ.δ 0).δ} (h : α.IsHolomorphic) : α.cls ∉ emptyClasses δ := fun h' =>
  maxHeight_ne_zero_iff.2 ⟨α, h, rfl⟩ (α.height_cls.symm.trans h')

/-! ## 5. The classes of the pieces -/

namespace Building

variable (α : Building H 3 (δ.δ 0).δ)

/-- The piece `α_p` as a building of height one. -/
abbrev piece [α.Partition] (p : α.floorPieces) : Building H 3 (δ.δ 0).δ := pieceBuilding le_rfl (δ.δ 0).pos p

variable {α} in
/-- If the domain of `α` is connected and `α` has only one floor, then every piece is everything. -/
theorem pieceSet_eq_univ (hc : α.cls.IsConn) (ht : α.data.top = 0) (p : α.floorPieces) : pieceSet p = univ := eq_univ_of_forall fun x => by
  have hf : ∀ x, α.data.floor x = 0 := fun x => Nat.le_zero.1 ((α.isBuilding.floor_le x).trans ht.le)
  have hn : ∀ x y, s(x, y) ∈ α.dom.nodes → α.data.inner.pieceOf x = α.data.inner.pieceOf y := fun x y h =>
    α.data.inner.pieceOf_eq (BuildingData.mem_inner_nodes.2 ⟨h, (hf x).trans (hf y).symm⟩)
  have hU : IsClopen (pieceSet p) := α.data.inner.isClopen_piece _
  exact NodedSurface.mem_of_pieceOf_eq hU (fun a b hab ha => (hn a b hab).symm.trans ha) (pieceOf_eq_of_isConn hc (pieceBase p) x) rfl

/-- If the domain of `α` is connected and `α` has only one floor, then every piece has the class of `α`. -/
theorem cls_piece_eq (hc : α.cls.IsConn) (ht : α.data.top = 0) (p : α.floorPieces) : (α.piece p).cls = α.cls := by
  have hf : ∀ x, α.data.floor x = 0 := fun x => Nat.le_zero.1 ((α.isBuilding.floor_le x).trans ht.le)
  have h1 := pieceSet_eq_univ hc ht p
  have h2 : (α.piece p).inv = α.inv := by
    rw [inv_pieceBuilding, h1, show pieceFloor p = 0 from hf _, ← BuildingData.slab_univ α, ht]
  obtain ⟨y, -, -⟩ := (α.piece p).isBuilding.nontrivial 0 (Nat.zero_le _)
  have h3 : (α.piece p).cls = _ := class_eq _ y fun y' => pieceOf_pieceBuilding _ _ p y y'
  have h4 : α.cls = _ := α.class_eq (pieceBase p) fun x => pieceOf_eq_of_isConn hc _ _
  rw [h3, h4, h2]

/-- **The classes of the pieces come before the class of the building**, except for the only piece of a connected building with one floor. It is assumed that the classes of all pieces have holomorphic buildings; `α` need not be holomorphic. -/
theorem cls_piece [CompactSpace Q] (hf : α.cls.height δ < ⊤) (h : ∀ p : α.floorPieces, (α.piece p).cls ∉ emptyClasses δ) (p : α.floorPieces) :
    (α.piece p).cls.Lt δ α.cls ∨ (α.cls.IsConn ∧ α.data.top = 0 ∧ (α.piece p).cls = α.cls) := by
  have h' : ∀ p : α.floorPieces, SFT.maxHeight δ (α.piece p).inv ≠ 0 := fun p h1 => h p ((α.piece p).height_cls.trans h1)
  rw [height_cls] at hf
  by_cases hp : ∃ p' : α.floorPieces, p ≠ p'
  · obtain ⟨p', hp⟩ := hp
    refine Or.inl (BClass.lt_of_height ?_)
    rw [height_cls, height_cls]
    exact maxHeight_piece_lt h' hf hp
  · push Not at hp
    have ht : α.data.top = 0 := by
      by_contra h0
      have key : ∀ i ≤ α.data.top, pieceFloor p = i := fun i hi => by
        obtain ⟨x, hx, hx'⟩ := α.isBuilding.nontrivial i hi
        have h1 := hp ⟨α.data.inner.pieceOf x, α.mem_floorPieces.2 ⟨x, rfl, hx'⟩⟩
        have h2 : x ∈ pieceSet p := by
          change α.data.inner.pieceOf x = α.data.inner.pieceOf (pieceBase p)
          rw [pieceBase_mem, h1]
        exact (floor_of_mem_pieceSet h2).symm.trans hx
      exact h0 ((key _ le_rfl).symm.trans (key 0 (Nat.zero_le _)))
    by_cases hc : α.cls.IsConn
    · exact Or.inr ⟨hc, ht, α.cls_piece_eq hc ht p⟩
    · refine Or.inl (BClass.lt_of_isConn ?_ (cls_pieceBuilding_isConn p) hc)
      rw [height_cls, height_cls]
      exact (Finset.single_le_sum (f := fun p => SFT.maxHeight δ (α.piece p).inv) (fun _ _ => zero_le) (Finset.mem_univ p)).trans (sum_maxHeight_le h')

end Building

end Classes

end SFT
