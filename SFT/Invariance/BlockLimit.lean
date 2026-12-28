import SFT.Invariance.FloorLimit
import SFT.Invariance.BlockIndex
import SFT.Invariance.MarkedOpen

/-!
# Limits of buildings with a block

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3 and 18.1; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapters 8 and 9; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.4.

Let `α_i` be buildings of one class. On one floor, the floor `s`, only the whole part without trivial cylinders is considered, `Building.floorBlock`; on the other floors the connected pieces. If all of these converge, then the `α_i` converge.

* **`floorsInterleave`**: this statement for a floor `s`. The limit `p` contains the floors of the limit `y₀` of the part on the floor `s`, up to trivial cylinders, as the floors `l, …, l + top y₀`; the pieces of `p` below the floor `l` are pieces of limits of pieces below the floor `s`, and the pieces of `p` above these floors are pieces
  of limits of pieces above the floor `s`.
* **`exists_limit_block`**: buildings with a marked sphere, with the block on the floor of the sphere. The block of `p` is the block of `y₀`.

The floors are treated one after the other, from the lowest one: a building is stacked from its lowest floor and the other floors, and stacking is continuous. So the limits of different floors have different floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Floors and pieces of parts -/

namespace Building

variable {α β L U : Building H 3 (δ.δ 0).δ}

/-- The floors of a part which contains whole floors. -/
theorem nonempty_iso_floorBlock_of_agree {ι : L.dom.S → α.dom.S} {s j j' : ℕ} (hA : BuildingData.Agree ι L.data α.data s) (hj : j ≤ L.data.top) (hj' : j' ≤ α.data.top) (e : j' = j + s) (hr : ∀ x, α.data.floor x = j' → x ∈ range ι) :
    Nonempty (Iso (α.floorBlock hj') (L.floorBlock hj)) := by
  subst e
  have h1 := hA.comp (agree_part (L.isPart_floorPart hj))
  have h2 : range (partIncl (L.isPart_floorPart hj)) = L.floorPart j := L.dom.range_incl (L.isPart_floorPart hj).clopen
  refine nonempty_iso_floorBlock h1 hj' (Subset.antisymm ?_ fun x hx => ?_)
  · rintro _ ⟨z, rfl⟩
    have h3 := h2.subset ⟨z, rfl⟩
    exact ⟨(hA.floor _).trans (congrArg (· + s) h3.1), fun h => h3.2 ((hA.isTrivialCyl_iff α.isBuilding.floor_node _).2 h)⟩
  · obtain ⟨z, rfl⟩ := hr x hx.1
    obtain ⟨w, rfl⟩ := h2.superset (show z ∈ L.floorPart j from ⟨by have := hA.floor z; have h4 := hx.1; omega, fun h => hx.2 ((hA.isTrivialCyl_iff α.isBuilding.floor_node _).1 h)⟩)
    exact ⟨w, rfl⟩

/-- Isomorphic floors have the same pieces. -/
theorem exists_piece_of_floorBlock {i j : ℕ} {hi : i ≤ α.data.top} {hj : j ≤ β.data.top} (g : Nonempty (Iso (α.floorBlock hi) (β.floorBlock hj))) {b : α.floorPieces} (hb : pieceFloor b = i) :
    ∃ b' : β.floorPieces, pieceFloor b' = j ∧ buildingClass δ (α.piece b) = buildingClass δ (β.piece b') := by
  obtain ⟨g⟩ := g
  obtain ⟨φ, -, f2, f3⟩ := exists_piecesEquiv_floorBlock hi
  obtain ⟨ψ, -, g2, g3⟩ := exists_piecesEquiv_floorBlock hj
  obtain ⟨κ, -, k2⟩ := exists_piecesEquiv g
  obtain ⟨q, rfl⟩ := (f2 b).2 hb
  obtain ⟨G, -⟩ := k2 q
  refine ⟨ψ (κ q), (g2 _).1 ⟨_, rfl⟩, buildingClass_eq.2 ⟨((f3 q).some.trans G).trans (g3 (κ q)).some.symm⟩⟩

/-- **The pieces of a building which consists of two parts**, with their floors. -/
theorem exists_piecesEquiv_of_agree {ι₁ : L.dom.S → α.dom.S} {ι₂ : U.dom.S → α.dom.S} {s : ℕ} (h1 : BuildingData.Agree ι₁ L.data α.data 0) (h2 : BuildingData.Agree ι₂ U.data α.data s) (hd : ∀ y y', ι₁ y ≠ ι₂ y') (hc : ∀ x, x ∈ range ι₁ ∨ x ∈ range ι₂) :
    ∃ φ : L.floorPieces ⊕ U.floorPieces → α.floorPieces, Bijective φ ∧ (∀ c, bldClass (α.piece (φ (.inl c))) = bldClass (L.piece c) ∧ pieceFloor (φ (.inl c)) = pieceFloor c) ∧
      ∀ c, bldClass (α.piece (φ (.inr c))) = bldClass (U.piece c) ∧ pieceFloor (φ (.inr c)) = pieceFloor c + s := by
  choose f f1 f2 using fun c => exists_piece_of_part h1 le_rfl (δ.δ 0).pos c
  choose g g1 g2 using fun c => exists_piece_of_part h2 le_rfl (δ.δ 0).pos c
  have hf : ∀ c, ι₁ (pieceBase c) ∈ pieceSet (f c) := fun c => (f1 c).superset ⟨_, pieceBase_mem_pieceSet c, rfl⟩
  have hg : ∀ c, ι₂ (pieceBase c) ∈ pieceSet (g c) := fun c => (g1 c).superset ⟨_, pieceBase_mem_pieceSet c, rfl⟩
  refine ⟨Sum.elim f g, ⟨?_, fun p => ?_⟩, fun c => ⟨(buildingClass_eq_iff _).2 (f2 c), ?_⟩, fun c => ⟨(buildingClass_eq_iff _).2 (g2 c), ?_⟩⟩
  · rintro (c | c) (c' | c') h
    · obtain ⟨y, hy, h3⟩ := (f1 c').subset ((show f c = f c' from h) ▸ hf c)
      rw [h1.emb.injective h3] at hy
      exact congrArg _ (eq_of_mem_pieceSet (pieceBase_mem_pieceSet c) hy)
    · obtain ⟨y, hy, h3⟩ := (g1 c').subset ((show f c = g c' from h) ▸ hf c)
      exact (hd _ _ h3.symm).elim
    · obtain ⟨y, hy, h3⟩ := (g1 c).subset ((show g c = f c' from h) ▸ hf c')
      exact (hd _ _ h3.symm).elim
    · obtain ⟨y, hy, h3⟩ := (g1 c').subset ((show g c = g c' from h) ▸ hg c)
      rw [h2.emb.injective h3] at hy
      exact congrArg _ (eq_of_mem_pieceSet (pieceBase_mem_pieceSet c) hy)
  · have h3 := pieceBase_not p
    rcases hc (pieceBase p) with ⟨y, hy⟩ | ⟨y, hy⟩
    · obtain ⟨c, hc⟩ := exists_pieceSet (α := L) (x := y) fun h => h3 (hy ▸ (h1.isTrivialCyl_iff α.isBuilding.floor_node y).1 h)
      exact ⟨.inl c, eq_of_mem_pieceSet ((f1 c).superset ⟨y, hc, hy⟩) (pieceBase_mem_pieceSet p)⟩
    · obtain ⟨c, hc⟩ := exists_pieceSet (α := U) (x := y) fun h => h3 (hy ▸ (h2.isTrivialCyl_iff α.isBuilding.floor_node y).1 h)
      exact ⟨.inr c, eq_of_mem_pieceSet ((g1 c).superset ⟨y, hc, hy⟩) (pieceBase_mem_pieceSet p)⟩
  · exact (floor_of_mem_pieceSet (hf c)).symm.trans (h1.floor _)
  · exact (floor_of_mem_pieceSet (hg c)).symm.trans (h2.floor _)

/-- **The lowest floor and the other floors.** -/
theorem exists_cut {t : ℕ} (hα : α.CylHolomorphic) (ht : α.data.top = t + 1) :
    ∃ (L U : Building H 3 (δ.δ 0).δ) (M : Matching L U), Nonempty (Iso (stack le_rfl (δ.δ 0).pos M) α) ∧ L.CylHolomorphic ∧ U.CylHolomorphic ∧ L.data.top = 0 ∧ U.data.top = t ∧
      (∀ (h : 0 ≤ α.data.top) (h' : 0 ≤ L.data.top), Nonempty (Iso (α.floorBlock h) (L.floorBlock h'))) ∧ (∀ (j : ℕ) (h : j + 1 ≤ α.data.top) (h' : j ≤ U.data.top), Nonempty (Iso (α.floorBlock h) (U.floorBlock h'))) ∧
      ∃ φ : L.floorPieces ⊕ U.floorPieces → α.floorPieces, Bijective φ ∧ (∀ c, bldClass (α.piece (φ (.inl c))) = bldClass (L.piece c) ∧ pieceFloor (φ (.inl c)) = 0) ∧ ∀ c, bldClass (α.piece (φ (.inr c))) = bldClass (U.piece c) ∧ pieceFloor (φ (.inr c)) = pieceFloor c + 1 := by
  let α' : WithIface H 3 (δ.δ 0).δ 0 := ⟨α, by omega⟩
  have h1 := agree_inL le_rfl (δ.δ 0).pos α'
  have h2 := agree_inU le_rfl (δ.δ 0).pos α'
  have hU : (upper le_rfl (δ.δ 0).pos α').data.top = t := by
    rw [top_upper]; change α.data.top - (0 + 1) = t; omega
  obtain ⟨φ, f1, f2, f3⟩ := exists_piecesEquiv_of_agree (α := α) h1 h2 (fun y y' h => by
    have a1 := floor_inL le_rfl (δ.δ 0).pos α' y; have a2 := floor_inU le_rfl (δ.δ 0).pos α' y'
    rw [h] at a1; omega) fun x => (Nat.lt_or_ge 0 (α.data.floor x)).symm.imp (fun h => exists_inL le_rfl (δ.δ 0).pos α' h) fun h => exists_inU le_rfl (δ.δ 0).pos α' h
  refine ⟨_, _, cutMatching le_rfl (δ.δ 0).pos α', ⟨stackCutIso le_rfl (δ.δ 0).pos α'⟩, h1.cylHolomorphic (fun y => (h1.isTrivialCyl_iff α.isBuilding.floor_node y).1) hα, h2.cylHolomorphic (fun y => (h2.isTrivialCyl_iff α.isBuilding.floor_node y).1) hα, rfl, hU,
    fun h h' => nonempty_iso_floorBlock_of_agree h1 h' h rfl fun x hx => exists_inL le_rfl (δ.δ 0).pos α' hx.le,
    fun j h h' => nonempty_iso_floorBlock_of_agree h2 h' h rfl fun x hx => exists_inU le_rfl (δ.δ 0).pos α' (hx.symm ▸ Nat.succ_pos j), φ, f1, fun c => ⟨(f2 c).1, (f2 c).2.trans ?_⟩, f3⟩
  exact Nat.le_zero.1 ((lower le_rfl (δ.δ 0).pos α').isBuilding.floor_le _)

section Stack

variable (M : Matching L U)

/-- The floors of the lower building in the stacked building. -/
theorem nonempty_iso_floorBlock_low {j : ℕ} (h : j ≤ (stack le_rfl (δ.δ 0).pos M).data.top) (h' : j ≤ L.data.top) : Nonempty (Iso ((stack le_rfl (δ.δ 0).pos M).floorBlock h) (L.floorBlock h')) :=
  nonempty_iso_floorBlock_of_agree (α := stack le_rfl (δ.δ 0).pos M) M.agree_low h' h rfl fun x hx => by
    rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨y, rfl⟩
    · have h1 : U.data.floor y + (L.data.top + 1) = j := hx
      omega

/-- The floors of the upper building in the stacked building. -/
theorem nonempty_iso_floorBlock_upp {j j' : ℕ} (e : j' = j + (L.data.top + 1)) (h : j' ≤ (stack le_rfl (δ.δ 0).pos M).data.top) (h' : j ≤ U.data.top) : Nonempty (Iso ((stack le_rfl (δ.δ 0).pos M).floorBlock h) (U.floorBlock h')) :=
  nonempty_iso_floorBlock_of_agree (α := stack le_rfl (δ.δ 0).pos M) M.agree_upp h' h e fun x hx => by
    rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · have h1 : L.data.floor y = j' := hx
      have h2 := L.isBuilding.floor_le y
      omega
    · exact ⟨y, rfl⟩

end Stack

/-! ## 2. Invariants and classes -/

/-- The invariant of a building with one floor, from the part without trivial cylinders. -/
theorem inv_eq_floorBlock_add (h : α.data.top = 0) : ∃ s, α.inv = (α.floorBlock (Nat.zero_le _)).inv + Invariants.cyl s := by
  classical
  let _ := α.onePartition h
  obtain ⟨s, -, hs⟩ := slab_floor (hk := le_rfl) (hδ := (δ.δ 0).pos) (α := α) 0
  have h1 : ∀ x, α.data.floor x = 0 := fun x => Nat.le_zero.1 ((α.isBuilding.floor_le x).trans h.le)
  rw [show {x | α.data.floor x = 0} = univ from eq_univ_of_forall h1, Finset.filter_true_of_mem (p := fun c : α.floorPieces => pieceFloor c = 0) fun c _ => h1 _] at hs
  have h2 := BuildingData.slab_univ α
  rw [h] at h2
  refine ⟨s, h2.symm.trans (hs.trans (congrArg (· + Invariants.cyl s) ?_))⟩
  refine (Fintype.sum_unique (ι := Unit) _).trans ?_
  exact (inv_iso (nonempty_iso_onePartition h).some le_rfl (δ.δ 0).pos (δ.δ 0).lt).symm

/-- **Area, Euler characteristic and marked points** as a sum over the part on the floor `s` and the pieces on the other floors. -/
theorem inv_fst_eq_floorBlock_add {s : ℕ} (hs : s ≤ α.data.top) [Fintype {q : α.floorPieces // pieceFloor q ≠ s}] : α.inv.1 = (α.floorBlock hs).inv.1 + ∑ q : {q : α.floorPieces // pieceFloor q ≠ s}, (α.piece q.1).inv.1 := by
  classical
  obtain ⟨φ, f1, f2, f3⟩ := exists_piecesEquiv_floorBlock hs
  rw [inv_fst_eq_sum le_rfl (δ.δ 0).pos α, inv_fst_eq_sum le_rfl (δ.δ 0).pos (α.floorBlock hs), ← Fintype.sum_subtype_add_sum_subtype (fun q : α.floorPieces => pieceFloor q = s)]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr (Finset.ext fun x => by simp) fun _ _ => rfl)
  let e : (α.floorBlock hs).floorPieces ≃ {q : α.floorPieces // pieceFloor q = s} := Equiv.ofBijective (fun q => ⟨φ q, (f2 _).1 ⟨q, rfl⟩⟩) ⟨fun q q' h => f1 (congrArg Subtype.val h), fun p => by
    obtain ⟨q, hq⟩ := (f2 p.1).2 p.2
    exact ⟨q, Subtype.ext hq⟩⟩
  exact (Fintype.sum_equiv e _ _ fun q => (congrArg Prod.fst (inv_iso (f3 q).some le_rfl (δ.δ 0).pos (δ.δ 0).lt))).symm

/-- A building with one floor has at most as many pieces as its surface has connected parts. -/
theorem card_floorPieces_le_genera (h : α.data.top = 0) : Fintype.card α.floorPieces ≤ Multiset.card α.cls.1.1 := by
  classical
  let _ := Fintype.ofFinite α.dom.PieceIdx
  have h1 : Multiset.card α.cls.1.1 = Fintype.card α.dom.PieceIdx := by
    change Multiset.card (NodedSurface.genera α.dom) = _
    rw [NodedSurface.genera, Multiset.card_map]
    change (@Finset.univ α.dom.PieceIdx (Fintype.ofFinite _)).card = _
    rw [Finset.card_univ]
  rw [h1]
  refine Fintype.card_le_of_injective (fun c => α.dom.pieceOf (pieceBase c)) fun c c' hcc => ?_
  have hf : ∀ x, α.data.floor x = 0 := fun x => Nat.le_zero.1 ((α.isBuilding.floor_le x).trans h.le)
  refine eq_of_mem_pieceSet (x := pieceBase c) (pieceBase_mem_pieceSet c) ?_
  exact NodedSurface.mem_of_pieceOf_eq (X := α.dom) (isPart_pieceSet c').clopen (fun a b hab ha => (isPart_pieceSet c').node a b ⟨hab, by rw [hf, hf]⟩ ha) (Eq.symm hcc) (pieceBase_mem_pieceSet c')

/-- The number of the pieces. -/
theorem card_floorPieces_eq {s : ℕ} (hs : s ≤ α.data.top) : Fintype.card α.floorPieces = Fintype.card (α.floorBlock hs).floorPieces + Nat.card {q : α.floorPieces // pieceFloor q ≠ s} := by
  classical
  obtain ⟨φ, f1, f2, -⟩ := exists_piecesEquiv_floorBlock hs
  rw [Fintype.card_congr (Equiv.sumCompl fun q : α.floorPieces => pieceFloor q = s).symm, Fintype.card_sum, Nat.card_eq_fintype_card]
  refine congrArg₂ (· + ·) (Fintype.card_congr (Equiv.ofBijective (fun q => ⟨φ q, (f2 _).1 ⟨q, rfl⟩⟩) ⟨fun q q' h => f1 (congrArg Subtype.val h), fun p => ?_⟩)).symm (Fintype.card_congr (Equiv.refl _))
  obtain ⟨q, hq⟩ := (f2 p.1).2 p.2
  exact ⟨q, Subtype.ext hq⟩

end Building

/-- For almost all `i` one may pass to a sequence all of whose members have the property. -/
theorem exists_reindex {𝒰 : Ultrafilter ℕ} {P : ℕ → Prop} (h : ∀ᶠ i in (𝒰 : Filter ℕ), P i) : ∃ g : ℕ → ℕ, (∀ i, P (g i)) ∧ ∀ᶠ i in (𝒰 : Filter ℕ), g i = i := by
  classical
  obtain ⟨i₀, h0⟩ := h.exists
  refine ⟨fun i => if P i then i else i₀, fun i => ?_, h.mono fun i hi => if_pos hi⟩
  by_cases hi : P i
  · simpa only [if_pos hi] using hi
  · simpa only [if_neg hi] using h0

/-- **The classes of the lowest floor and of the rest** are constant for almost all `i`, if the class of the building is constant and the numbers of the pieces are bounded. -/
theorem exists_const_cls {𝒰 : Ultrafilter ℕ} {a : BClass H} {α L U : ℕ → Building H 3 (δ.δ 0).δ} {M : ∀ i, Building.Matching (L i) (U i)} (F : ∀ i, Nonempty (Building.Iso (Building.stack le_rfl (δ.δ 0).pos (M i)) (α i))) (h : ∀ i, (α i).cls = a)
    {t₁ : Invariants H} (hL : ∀ᶠ i in (𝒰 : Filter ℕ), ∃ s, (L i).inv = t₁ + Invariants.cyl s) {t₂ : ℝ × ℤ × ℕ} (hU : ∀ᶠ i in (𝒰 : Filter ℕ), (U i).inv.1 = t₂) {N₁ N₂ : ℕ}
    (cL : ∀ᶠ i in (𝒰 : Filter ℕ), Fintype.card (L i).floorPieces ≤ N₁) (cU : ∀ᶠ i in (𝒰 : Filter ℕ), Fintype.card (U i).floorPieces ≤ N₂) :
    ∃ aL aU : BClass H, ∀ᶠ i in (𝒰 : Filter ℕ), (L i).cls = aL ∧ (U i).cls = aU := by
  classical
  have hcomp : ∀ i, a.inv = (L i).inv.comp (U i).inv := fun i => by
    rw [← h i, Building.inv_cls, ← Building.inv_stack (hk := le_rfl) (hδ := (δ.δ 0).pos) (M i)]
    exact (Building.inv_iso (F i).some le_rfl (δ.δ 0).pos (δ.δ 0).lt)
  have h1 : ∀ᶠ i in (𝒰 : Filter ℕ), (L i).inv ∈ (fun s => t₁ + Invariants.cyl s) '' Iic a.inv.2.1 := by
    filter_upwards [hL] with i ⟨s, hs⟩
    refine ⟨s, ?_, hs.symm⟩
    have h4 : a.inv.2.1 = (L i).inv.2.1 := by rw [hcomp i]; rfl
    rw [mem_Iic, h4, hs]
    exact Multiset.le_add_left _ _
  obtain ⟨t, -, ht⟩ := exists_eventually_eq' 𝒰 ((finite_Iic _).image _) h1
  have h2 : ∀ᶠ i in (𝒰 : Filter ℕ), (U i).inv = (t₂, t.2.2, a.inv.2.2) := by
    filter_upwards [hU, ht] with i hi hi'
    exact Prod.ext hi (Prod.ext ((M i).labels_eq.symm.trans (by rw [hi'])) (congrArg (fun t : Invariants H => t.2.2) (hcomp i)).symm)
  obtain ⟨aL, -, hcL⟩ := exists_eventually_eq' 𝒰 (Building.finite_cls (δ.δ 0).δ t N₁) (f := fun i => (L i).cls) (by
    filter_upwards [cL, ht] with i hi hi'
    exact ⟨L i, hi', hi, rfl⟩)
  obtain ⟨aU, -, hcU⟩ := exists_eventually_eq' 𝒰 (Building.finite_cls (δ.δ 0).δ _ N₂) (f := fun i => (U i).cls) (by
    filter_upwards [cU, h2] with i hi hi'
    exact ⟨U i, hi', hi, rfl⟩)
  exact ⟨aL, aU, hcL.and hcU⟩

/-- The invariants of buildings whose classes converge. -/
theorem eventually_inv {𝒰 : Ultrafilter ℕ} {β : ℕ → Building H 3 (δ.δ 0).δ} {w : ℕ → BldSpace δ} (hw : ∀ i, bldClass (β i) = w i) {y : Building H 3 (δ.δ 0).δ} (h : Tendsto w 𝒰 (𝓝 (bldClass y))) :
    ∀ᶠ i in (𝒰 : Filter ℕ), ∀ γ : Building H 3 (δ.δ 0).δ, bldClass γ = w i → γ.cls = y.cls ∧ γ.inv = y.inv := by
  filter_upwards [eventually_cls (h.congr fun i => (hw i).symm)] with i hi γ hγ
  have h1 : γ.cls = (β i).cls := mem_classSet_iff.1 ((show buildingClass δ (β i) = buildingClass δ γ from (hw i).trans hγ.symm) ▸ mem_classSet_iff.2 rfl)
  exact ⟨h1.trans hi, Building.inv_eq_of_cls (h1.trans hi)⟩

/-! ## 3. The induction over the floors -/

/-- `α` is holomorphic on its trivial cylinders, has the class `a` and `t + 1` floors, the part without trivial cylinders on the floor `s` has the class `w₀`, and the pieces on the other floors have the classes `w_c`; those with `c ∈ B` lie below the floor `s`. -/
def HasFloorPieces (a : BClass H) (s t : ℕ) {K : Type} (B : Set K) (w : K → BldSpace δ) (w₀ : BldSpace δ) (α : Building H 3 (δ.δ 0).δ) : Prop :=
  α.CylHolomorphic ∧ α.cls = a ∧ α.data.top = t ∧ (∃ hs : s ≤ α.data.top, bldClass (α.floorBlock hs) = w₀) ∧
    ∃ e : K ≃ {q : α.floorPieces // Building.pieceFloor q ≠ s}, ∀ c, bldClass (α.piece (e c).1) = w c ∧ (c ∈ B ↔ Building.pieceFloor (e c).1 < s)

/-- `p` is a limit of the buildings `α_i`; its floors `l, …, l + top y₀` are those of `y₀`, up to trivial cylinders, its pieces below them are pieces of the `y_c` with `c ∈ B`, and its pieces above them are pieces of the `y_c` with `c ∉ B`. -/
structure IsFloorLimit (𝒰 : Ultrafilter ℕ) (α : ℕ → Building H 3 (δ.δ 0).δ) (a : BClass H) (t : ℕ) {K : Type} (B : Set K) (y : K → Building H 3 (δ.δ 0).δ) (y₀ : Building H 3 (δ.δ 0).δ) (p : Building H 3 (δ.δ 0).δ) (l : ℕ) : Prop where
  lim : Tendsto (fun i => bldClass (α i)) 𝒰 (𝓝 (bldClass p))
  cyl : p.CylHolomorphic
  cls : p.cls = a
  top : t ≤ p.data.top
  le_top : l + y₀.data.top ≤ p.data.top
  floors : ∀ (j j' : ℕ) (_ : j' = l + j) (hj' : j' ≤ p.data.top) (hj : j ≤ y₀.data.top), Nonempty (Building.Iso (p.floorBlock hj') (y₀.floorBlock hj))
  below : ∀ b : p.floorPieces, Building.pieceFloor b < l → ∃ c ∈ B, ∃ b' : (y c).floorPieces, buildingClass δ (p.piece b) = buildingClass δ ((y c).piece b')
  above : ∀ b : p.floorPieces, l + y₀.data.top < Building.pieceFloor b → ∃ c ∉ B, ∃ b' : (y c).floorPieces, buildingClass δ (p.piece b) = buildingClass δ ((y c).piece b')

variable (δ) in
/-- The statement for buildings with `t + 1` floors and the floor `s`, for almost all `i`. -/
def FloorsAt (𝒰 : Ultrafilter ℕ) (s t : ℕ) : Prop :=
  ∀ (a : BClass H) (α : ℕ → Building H 3 (δ.δ 0).δ) (K : Type) [Finite K] (B : Set K) (w : ℕ → K → BldSpace δ) (w₀ : ℕ → BldSpace δ) (y : K → Building H 3 (δ.δ 0).δ) (y₀ : Building H 3 (δ.δ 0).δ),
    (∀ᶠ i in (𝒰 : Filter ℕ), HasFloorPieces a s t B (w i) (w₀ i) (α i)) → (∀ c, (y c).CylHolomorphic) → y₀.CylHolomorphic → (∀ c, Tendsto (fun i => w i c) 𝒰 (𝓝 (bldClass (y c)))) → Tendsto w₀ 𝒰 (𝓝 (bldClass y₀)) →
      ∃ p l, IsFloorLimit 𝒰 α a t B y y₀ p l

theorem floorsAt_of_forall {𝒰 : Ultrafilter ℕ} {s t : ℕ} (h : ∀ (a : BClass H) (α : ℕ → Building H 3 (δ.δ 0).δ) (K : Type) [Finite K] (B : Set K) (w : ℕ → K → BldSpace δ) (w₀ : ℕ → BldSpace δ) (y : K → Building H 3 (δ.δ 0).δ) (y₀ : Building H 3 (δ.δ 0).δ),
    (∀ i, HasFloorPieces a s t B (w i) (w₀ i) (α i)) → (∀ c, (y c).CylHolomorphic) → y₀.CylHolomorphic → (∀ c, Tendsto (fun i => w i c) 𝒰 (𝓝 (bldClass (y c)))) → Tendsto w₀ 𝒰 (𝓝 (bldClass y₀)) →
      ∃ p l, IsFloorLimit 𝒰 α a t B y y₀ p l) : FloorsAt δ 𝒰 s t := fun a α K _ B w w₀ y y₀ h1 h2 h2' h3 h3' => by
  obtain ⟨g, g1, g2⟩ := exists_reindex h1
  obtain ⟨p, l, hp⟩ := h a (α ∘ g) K B (w ∘ g) (w₀ ∘ g) y y₀ g1 h2 h2' (fun c => (h3 c).congr' (g2.mono fun i hi => by simp only [comp_apply, hi])) (h3'.congr' (g2.mono fun i hi => by simp only [comp_apply, hi]))
  exact ⟨p, l, { hp with lim := hp.lim.congr' (g2.mono fun i hi => by simp only [comp_apply, hi]) }⟩

/-- `floorInterleaveOne` for almost all `i`. -/
theorem floorInterleaveOne' {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {a : BClass H} {α : ℕ → Building H 3 (δ.δ 0).δ} {w₀ : ℕ → BldSpace δ} (h : ∀ᶠ i in (𝒰 : Filter ℕ), (α i).CylHolomorphic ∧ (α i).cls = a ∧ (α i).data.top = 0 ∧ bldClass ((α i).floorBlock (Nat.zero_le _)) = w₀ i)
    {y : Building H 3 (δ.δ 0).δ} (hy : y.CylHolomorphic) (hlim : Tendsto w₀ 𝒰 (𝓝 (bldClass y))) :
    ∃ p : Building H 3 (δ.δ 0).δ, Tendsto (fun i => bldClass (α i)) 𝒰 (𝓝 (bldClass p)) ∧ p.CylHolomorphic ∧ p.cls = a ∧ p.data.top = y.data.top ∧
      ∀ (j : ℕ) (hj : j ≤ p.data.top) (hj' : j ≤ y.data.top), Nonempty (Building.Iso (p.floorBlock hj) (y.floorBlock hj')) := by
  obtain ⟨g, g1, g2⟩ := exists_reindex h
  obtain ⟨p, p1, p2⟩ := floorInterleaveOne h𝒰 (α := α ∘ g) (fun i => (g1 i).1) (fun i => (g1 i).2.1) (fun i => (g1 i).2.2.1) hy (hlim.congr' (g2.mono fun i hi => (congrArg w₀ hi).symm.trans (g1 i).2.2.2.symm))
  exact ⟨p, p1.congr' (g2.mono fun i hi => by simp only [comp_apply, hi]), p2⟩

/-- One floor. -/
theorem floorsAt_zero {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) : FloorsAt δ 𝒰 0 0 := fun a α K _ B w w₀ y y₀ h1 h2 h2' h3 h3' => by
  obtain ⟨p, p1, p2, p3, p4, p5⟩ := floorInterleaveOne' h𝒰 (h1.mono fun i hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1.choose_spec⟩) h2' h3'
  refine ⟨p, 0, p1, p2, p3, Nat.zero_le _, by omega, fun j j' e hj' hj => ?_, fun b hb => absurd hb (Nat.not_lt_zero _), fun b hb => ?_⟩
  · obtain rfl : j' = j := by omega
    exact p5 _ hj' hj
  · have h5 : Building.pieceFloor b ≤ p.data.top := p.isBuilding.floor_le _
    omega

/-- A bijection onto the part of a sum. -/
theorem exists_equiv_right {A C K P : Type*} {φ : A ⊕ C → P} (hφ : Bijective φ) {R : P → Prop} (e : K ≃ {q // R q}) (h1 : ∀ a, ¬ R (φ (.inl a))) (h2 : ∀ c, R (φ (.inr c))) : ∃ f : K ≃ C, ∀ c, φ (.inr (f c)) = (e c).1 := by
  have h3 : ∀ c, ∃ d, φ (.inr d) = (e c).1 := fun c => by
    obtain ⟨b | b, hb⟩ := hφ.2 (e c).1
    · exact absurd (hb ▸ (e c).2) (h1 b)
    · exact ⟨b, hb⟩
  choose f hf using h3
  refine ⟨Equiv.ofBijective f ⟨fun c c' h => e.injective (Subtype.ext ((hf c).symm.trans (h ▸ hf c'))), fun d => ⟨e.symm ⟨_, h2 d⟩, ?_⟩⟩, hf⟩
  exact Sum.inr_injective (hφ.1 ((hf _).trans (congrArg Subtype.val (e.apply_symm_apply _))))

/-- **The step, if the given floor is the lowest one.** -/
theorem floorsAt_zero_succ {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {t : ℕ} (ht : InterleaveAt δ 𝒰 t) : FloorsAt δ 𝒰 0 (t + 1) := floorsAt_of_forall fun a α K _ B w w₀ y y₀ h1 h2 h2' h3 h3' => by
  classical
  have := Fintype.ofFinite K
  choose L U M F cL cU tL tU bL bU φ φb φL φU using fun i => Building.exists_cut (h1 i).1 (h1 i).2.2.1
  choose e he using fun i => (h1 i).2.2.2.2
  choose f hf using fun i => exists_equiv_right (φb i) (e i) (fun b h => h (φL i b).2) fun b => by rw [(φU i b).2]; exact Nat.succ_ne_zero _
  have hwL : ∀ i, bldClass ((L i).floorBlock (Nat.zero_le _)) = w₀ i := fun i => ((buildingClass_eq_iff _).2 (bL i (Nat.zero_le _) (Nat.zero_le _))).symm.trans (h1 i).2.2.2.1.choose_spec
  have hwU : ∀ i c, bldClass ((U i).piece (f i c)) = w i c := fun i c => ((φU i _).1.symm.trans (congrArg (fun b => bldClass ((α i).piece b)) (hf i c))).trans (he i c).1
  have hB : ∀ c, c ∉ B := fun c h => Nat.not_lt_zero _ (((he 0 c).2).1 h)
  have i0 := eventually_inv hwL h3'
  have iU : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ c, ((U i).piece (f i c)).inv = (y c).inv := eventually_all.2 fun c => (eventually_inv (fun i => hwU i c) (h3 c)).mono fun i hi => (hi _ (hwU i c)).2
  obtain ⟨aL, aU, hc⟩ := exists_const_cls F (fun i => (h1 i).2.1) (t₁ := y₀.inv) (t₂ := ∑ c, (y c).inv.1) (N₁ := Multiset.card y₀.cls.1.1) (N₂ := Fintype.card K)
    (i0.mono fun i hi => by
      obtain ⟨s, hs⟩ := Building.inv_eq_floorBlock_add (tL i)
      exact ⟨s, hs.trans (congrArg (· + Invariants.cyl s) (hi _ (hwL i)).2)⟩)
    (iU.mono fun i hi => (Building.inv_fst_eq_sum le_rfl (δ.δ 0).pos _).trans (Fintype.sum_equiv (f i) _ _ fun c => (congrArg Prod.fst (hi c)).symm).symm)
    (i0.mono fun i hi => by
      have k1 := Building.card_floorPieces_eq (α := L i) (Nat.zero_le _)
      have k2 : IsEmpty {q : (L i).floorPieces // Building.pieceFloor q ≠ 0} := ⟨fun q => q.2 (Nat.le_zero.1 (((L i).isBuilding.floor_le _).trans (tL i).le))⟩
      rw [Nat.card_of_isEmpty, add_zero] at k1
      rw [k1, ← (hi _ (hwL i)).1]
      exact Building.card_floorPieces_le_genera (Building.top_floorBlock _))
    (.of_forall fun i => (Fintype.card_congr (f i)).symm.le)
  obtain ⟨p₁, p1, p2, p3, p4, p5⟩ := floorInterleaveOne' h𝒰 (α := L) (hc.mono fun i hi => ⟨cL i, hi.1, tL i, hwL i⟩) h2' h3'
  obtain ⟨p₂, q1, q2, q3, q4, q5⟩ := ht aU U K w y (hc.mono fun i hi => ⟨cU i, hi.2, tU i, f i, hwU i⟩) h2 h3
  obtain ⟨M₀, hM₀⟩ := Building.exists_tendsto_stack h𝒰 p1 q1 M
  set p := Building.stack le_rfl (δ.δ 0).pos M₀
  have hlim : Tendsto (fun i => bldClass (α i)) 𝒰 (𝓝 (bldClass p)) := hM₀.congr fun i => (buildingClass_eq_iff _).2 (F i)
  have htop : p.data.top = p₁.data.top + p₂.data.top + 1 := Building.top_stack le_rfl (δ.δ 0).pos M₀
  obtain ⟨i, hi⟩ := (eventually_cls hlim).exists
  refine ⟨p, 0, hlim, Building.stdCyl_iff.1 ((Building.stdCyl_iff.2 p2).stack (Building.stdCyl_iff.2 q2) M₀), hi.symm.trans (h1 i).2.1, by omega, by omega, fun j j' e hj' hj => ?_, fun b hb => absurd hb (Nat.not_lt_zero _), fun b hb => ?_⟩
  · obtain rfl : j' = j := by omega
    exact ⟨(Building.nonempty_iso_floorBlock_low M₀ hj' (hj.trans p4.ge)).some.trans (p5 _ (hj.trans p4.ge) hj).some⟩
  · have h5 : Building.pieceFloor b ≤ p.data.top := p.isBuilding.floor_le _
    obtain ⟨j, hj⟩ : ∃ j, Building.pieceFloor b = j + (p₁.data.top + 1) := ⟨Building.pieceFloor b - (p₁.data.top + 1), by omega⟩
    obtain ⟨b₂, -, h6⟩ := Building.exists_piece_of_floorBlock (Building.nonempty_iso_floorBlock_upp M₀ hj h5 (by omega)) (b := b) rfl
    obtain ⟨c, b', h7⟩ := q5 b₂
    exact ⟨c, hB c, b', h6.trans h7⟩

/-- **The step, if the given floor is not the lowest one.** -/
theorem FloorsAt.succ {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {s t : ℕ} (h0 : InterleaveAt δ 𝒰 0) (ht : FloorsAt δ 𝒰 s t) : FloorsAt δ 𝒰 (s + 1) (t + 1) := floorsAt_of_forall fun a α K _ B w w₀ y y₀ h1 h2 h2' h3 h3' => by
  classical
  have := Fintype.ofFinite K
  choose L U M F cL cU tL tU bL bU φ φb φL φU using fun i => Building.exists_cut (h1 i).1 (h1 i).2.2.1
  choose e he using fun i => (h1 i).2.2.2.2
  have hs : ∀ i, s ≤ (U i).data.top := fun i => by
    have := (h1 i).2.2.2.1.choose; have := (h1 i).2.2.1; have := tU i; omega
  have hwU : ∀ i, bldClass ((U i).floorBlock (hs i)) = w₀ i := fun i => ((buildingClass_eq_iff _).2 (bU i s (h1 i).2.2.2.1.choose (hs i))).symm.trans (h1 i).2.2.2.1.choose_spec
  -- the pieces off the floor `s + 1`
  let ψ : ∀ i, (L i).floorPieces ⊕ {q : (U i).floorPieces // Building.pieceFloor q ≠ s} → {q : (α i).floorPieces // Building.pieceFloor q ≠ s + 1} := fun i =>
    Sum.elim (fun q => ⟨φ i (.inl q), by rw [(φL i q).2]; exact (Nat.succ_ne_zero s).symm⟩) fun q => ⟨φ i (.inr q.1), by rw [(φU i q.1).2]; exact fun h => q.2 (Nat.succ_injective h)⟩
  have ψb : ∀ i, Bijective (ψ i) := fun i => by
    refine ⟨?_, fun q => ?_⟩
    · rintro (q | q) (q' | q') h
      · exact congrArg _ (Sum.inl_injective ((φb i).1 (congrArg Subtype.val h)))
      · exact absurd ((φb i).1 (congrArg Subtype.val h)) Sum.inl_ne_inr
      · exact absurd ((φb i).1 (congrArg Subtype.val h)) Sum.inr_ne_inl
      · exact congrArg _ (Subtype.ext (Sum.inr_injective ((φb i).1 (congrArg Subtype.val h))))
    · obtain ⟨b | b, hb⟩ := (φb i).2 q.1
      · exact ⟨.inl b, Subtype.ext hb⟩
      · exact ⟨.inr ⟨b, fun h => q.2 (by rw [← hb, (φU i b).2, h])⟩, Subtype.ext hb⟩
  obtain ⟨S, -, hS⟩ := exists_eventually_eq' 𝒰 (finite_univ (α := Set K)) (f := fun i => {c | ∃ b, ψ i (.inl b) = e i c}) (.of_forall fun _ => mem_univ _)
  have hsplit : ∀ᶠ i in (𝒰 : Filter ℕ), S ⊆ B ∧ (∃ f : S ≃ (L i).floorPieces, ∀ c, bldClass ((L i).piece (f c)) = w i c.1) ∧
      ∃ g : ↥Sᶜ ≃ {q : (U i).floorPieces // Building.pieceFloor q ≠ s}, ∀ c, bldClass ((U i).piece (g c).1) = w i c.1 ∧ (c.1 ∈ B ↔ Building.pieceFloor (g c).1 < s) := by
    filter_upwards [hS] with i hi
    obtain ⟨⟨f, hf⟩, g, hg⟩ := exists_split_equiv (ψb i) (e i) hi.symm
    have hf' : ∀ c, φ i (.inl (f c)) = (e i c.1).1 := fun c => congrArg Subtype.val (hf c)
    have hg' : ∀ c, φ i (.inr (g c).1) = (e i c.1).1 := fun c => congrArg Subtype.val (hg c)
    refine ⟨fun c hc => (he i c).2.2 ?_, ⟨f, fun c => (φL i _).1.symm.trans ((congrArg (fun b => bldClass ((α i).piece b)) (hf' c)).trans (he i _).1)⟩, g, fun c => ⟨(φU i _).1.symm.trans ((congrArg (fun b => bldClass ((α i).piece b)) (hg' c)).trans (he i _).1), ?_⟩⟩
    · rw [← hf' ⟨c, hc⟩, (φL i _).2]; exact Nat.succ_pos s
    · rw [(he i c.1).2, ← hg' c, (φU i _).2]; omega
  have i0 := eventually_inv hwU h3'
  have iK : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ c, ∀ γ : Building H 3 (δ.δ 0).δ, bldClass γ = w i c → γ.inv = (y c).inv := eventually_all.2 fun c => (eventually_inv (fun i => (he i c).1) (h3 c)).mono fun i hi γ hγ => (hi γ hγ).2
  obtain ⟨aL, aU, hc⟩ := exists_const_cls F (fun i => (h1 i).2.1) (t₁ := ∑ c : S, (y c.1).inv) (t₂ := y₀.inv.1 + ∑ c : ↥Sᶜ, (y c.1).inv.1) (N₁ := Fintype.card S) (N₂ := Multiset.card y₀.cls.1.1 + Nat.card ↥Sᶜ)
    (by
      filter_upwards [hsplit, iK] with i ⟨_, ⟨f, hf⟩, _⟩ hi
      obtain ⟨r, hr⟩ := Building.inv_of_top_eq_zero (tL i)
      exact ⟨r, hr.trans (congrArg (· + Invariants.cyl r) (Fintype.sum_equiv f _ _ fun c => (hi c.1 _ (hf c)).symm).symm)⟩)
    (by
      filter_upwards [hsplit, iK, i0] with i ⟨_, _, g, hg⟩ hi hi0
      refine (Building.inv_fst_eq_floorBlock_add (hs i)).trans (congrArg₂ (· + ·) (congrArg Prod.fst (hi0 _ (hwU i)).2) ?_)
      exact (Fintype.sum_equiv g _ _ fun c => (congrArg Prod.fst (hi c.1 _ (hg c).1)).symm).symm)
    (hsplit.mono fun i ⟨_, ⟨f, _⟩, _⟩ => (Fintype.card_congr f).symm.le)
    (by
      filter_upwards [hsplit, i0] with i ⟨_, _, g, _⟩ hi0
      rw [Building.card_floorPieces_eq (hs i), Nat.card_congr g, ← (hi0 _ (hwU i)).1]
      exact Nat.add_le_add_right (Building.card_floorPieces_le_genera (Building.top_floorBlock _)) _)
  obtain ⟨p₁, p1, p2, p3, p4, p5⟩ := h0 aL L S (fun i c => w i c.1) (fun c => y c.1) (by
    filter_upwards [hsplit, hc] with i hi hi'
    exact ⟨cL i, hi'.1, tL i, hi.2.1⟩) (fun c => h2 c.1) fun c => h3 c.1
  obtain ⟨p₂, l, hq⟩ := ht aU U ↥Sᶜ {c | c.1 ∈ B} (fun i c => w i c.1) w₀ (fun c => y c.1) y₀ (by
    filter_upwards [hsplit, hc] with i hi hi'
    exact ⟨cU i, hi'.2, tU i, ⟨hs i, hwU i⟩, hi.2.2⟩) (fun c => h2 c.1) h2' (fun c => h3 c.1) h3'
  obtain ⟨M₀, hM₀⟩ := Building.exists_tendsto_stack h𝒰 p1 hq.lim M
  set p := Building.stack le_rfl (δ.δ 0).pos M₀
  have hlim : Tendsto (fun i => bldClass (α i)) 𝒰 (𝓝 (bldClass p)) := hM₀.congr fun i => (buildingClass_eq_iff _).2 (F i)
  have htop : p.data.top = p₁.data.top + p₂.data.top + 1 := Building.top_stack le_rfl (δ.δ 0).pos M₀
  have hq1 := hq.top
  have hq2 := hq.le_top
  obtain ⟨i, hi⟩ := (eventually_cls hlim).exists
  -- the pieces of the upper part
  have hupp : ∀ b : p.floorPieces, p₁.data.top < Building.pieceFloor b → ∃ b₂ : p₂.floorPieces, Building.pieceFloor b = Building.pieceFloor b₂ + (p₁.data.top + 1) ∧ buildingClass δ (p.piece b) = buildingClass δ (p₂.piece b₂) := fun b hb => by
    have h5 : Building.pieceFloor b ≤ p.data.top := p.isBuilding.floor_le _
    obtain ⟨j, hj⟩ : ∃ j, Building.pieceFloor b = j + (p₁.data.top + 1) := ⟨Building.pieceFloor b - (p₁.data.top + 1), by omega⟩
    obtain ⟨b₂, h6, h7⟩ := Building.exists_piece_of_floorBlock (Building.nonempty_iso_floorBlock_upp M₀ hj h5 (by omega)) (b := b) rfl
    exact ⟨b₂, by omega, h7⟩
  refine ⟨p, l + (p₁.data.top + 1), hlim, Building.stdCyl_iff.1 ((Building.stdCyl_iff.2 p2).stack (Building.stdCyl_iff.2 hq.cyl) M₀), hi.symm.trans (h1 i).2.1, by omega, by omega, fun j j' e hj' hj => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · have h5 : l + j ≤ p₂.data.top := by omega
    exact ⟨(Building.nonempty_iso_floorBlock_upp M₀ (j := l + j) (by omega) hj' h5).some.trans (hq.floors j _ rfl h5 hj).some⟩
  · by_cases h5 : Building.pieceFloor b ≤ p₁.data.top
    · obtain ⟨b₁, -, h6⟩ := Building.exists_piece_of_floorBlock (Building.nonempty_iso_floorBlock_low M₀ (p.isBuilding.floor_le (Building.pieceBase b)) h5) (b := b) rfl
      obtain ⟨c, b', h7⟩ := p5 b₁
      exact ⟨c.1, hsplit.exists.choose_spec.1 c.2, b', h6.trans h7⟩
    · obtain ⟨b₂, h6, h7⟩ := hupp b (not_le.1 h5)
      obtain ⟨c, hcB, b', h8⟩ := hq.below b₂ (by omega)
      exact ⟨c.1, hcB, b', h7.trans h8⟩
  · obtain ⟨b₂, h6, h7⟩ := hupp b (by omega)
    obtain ⟨c, hcB, b', h8⟩ := hq.above b₂ (by omega)
    exact ⟨c.1, hcB, b', h7.trans h8⟩

/-- **The interleaving of limits with a given floor**: buildings of one class converge if the part without trivial cylinders on the floor `s` and the pieces on the other floors converge. -/
theorem floorsInterleave {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (s t : ℕ) : FloorsAt δ 𝒰 s t := by
  have h0 := (piecesInterleaveOne δ).interleaveAt h𝒰
  have hall : ∀ t, InterleaveAt δ 𝒰 t := fun t => by
    induction t with
    | zero => exact h0
    | succ t ih => exact h0.succ h𝒰 ih
  induction t generalizing s with
  | zero =>
    cases s with
    | zero => exact floorsAt_zero h𝒰
    | succ s =>
      intro a α K _ B w w₀ y y₀ h1
      obtain ⟨i, hi⟩ := h1.exists
      have k1 := hi.2.2.2.1.choose; have k2 := hi.2.2.1
      omega
  | succ t ih =>
    cases s with
    | zero => exact floorsAt_zero_succ h𝒰 (hall t)
    | succ s => exact (ih s).succ h𝒰 h0

/-! ## 4. Buildings with a marked sphere -/

/-- **Limits of buildings with a marked sphere.** Let `α_i` be buildings of one class with a marked sphere and holomorphic trivial cylinders, let their blocks converge to `y₀`, and let their connected pieces which are not on the floor of the sphere converge to `y_c`, all with holomorphic trivial cylinders. Then the `α_i` converge to a
building `p` with a marked sphere. The block of `p` is the block of `y₀`. A piece of `p` below the floor of the sphere is a piece of a `y_c`, where `c` is below the sphere in the `α_i`, or a piece of `y₀` below the floor of the sphere of `y₀`; the same for the pieces above the floor of the sphere. -/
theorem exists_limit_block [HasProperEmbedding E Q] {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {a : BClass H} {α : ℕ → Building H 3 (δ.δ 0).δ} (hm : ∀ i, (α i).IsMarked) (h1 : ∀ i, (α i).CylHolomorphic) (h2 : ∀ i, (α i).cls = a)
    {K : Type} [Finite K] (e : ∀ i, K ≃ {q : (α i).floorPieces // Building.pieceFloor q ≠ (α i).sphereFloor}) {y : K → Building H 3 (δ.δ 0).δ} {y₀ : Building H 3 (δ.δ 0).δ} (hy : ∀ c, (y c).CylHolomorphic) (hy₀ : y₀.CylHolomorphic)
    (h3 : ∀ c, Tendsto (fun i => bldClass ((α i).piece (e i c).1)) 𝒰 (𝓝 (bldClass (y c)))) (h3' : Tendsto (fun i => bldClass (α i).block) 𝒰 (𝓝 (bldClass y₀))) :
    ∃ p : Building H 3 (δ.δ 0).δ, Tendsto (fun i => bldClass (α i)) 𝒰 (𝓝 (bldClass p)) ∧ p.CylHolomorphic ∧ p.cls = a ∧ p.IsMarked ∧ (∀ᶠ i in (𝒰 : Filter ℕ), (α i).data.top ≤ p.data.top) ∧
      y₀.IsMarked ∧ Nonempty (Building.Iso p.block y₀.block) ∧
      ∀ b : p.floorPieces,
        (Building.pieceFloor b < p.sphereFloor →
          (∃ (c : K) (b' : (y c).floorPieces), (∀ᶠ i in (𝒰 : Filter ℕ), Building.pieceFloor (e i c).1 < (α i).sphereFloor) ∧ buildingClass δ (p.piece b) = buildingClass δ ((y c).piece b')) ∨
          ∃ b' : y₀.floorPieces, Building.pieceFloor b' < y₀.sphereFloor ∧ buildingClass δ (p.piece b) = buildingClass δ (y₀.piece b')) ∧
        (p.sphereFloor < Building.pieceFloor b →
          (∃ (c : K) (b' : (y c).floorPieces), (∀ᶠ i in (𝒰 : Filter ℕ), (α i).sphereFloor < Building.pieceFloor (e i c).1) ∧ buildingClass δ (p.piece b) = buildingClass δ ((y c).piece b')) ∨
          ∃ b' : y₀.floorPieces, y₀.sphereFloor < Building.pieceFloor b' ∧ buildingClass δ (p.piece b) = buildingClass δ (y₀.piece b')) := by
  classical
  have i0 := eventually_inv (fun i => rfl) h3'
  have hN : ∀ᶠ i in (𝒰 : Filter ℕ), (α i).data.top ∈ Iio (Multiset.card y₀.cls.1.1 + Nat.card K) := i0.mono fun i hi => by
    have k1 := (α i).top_lt_card_pieces
    rw [Nat.card_eq_fintype_card, Building.card_floorPieces_eq (α i).sphereFloor_le, ← Nat.card_congr (e i)] at k1
    exact k1.trans_le (Nat.add_le_add_right ((Building.card_floorPieces_le_genera (Building.top_floorBlock _)).trans (by rw [(hi _ rfl).1])) _)
  obtain ⟨t, -, ht⟩ := exists_eventually_eq' 𝒰 (finite_Iio _) hN
  obtain ⟨s, -, hs⟩ := exists_eventually_eq' 𝒰 (finite_Iio _) (f := fun i => (α i).sphereFloor) (hN.mono fun i hi => (α i).sphereFloor_le.trans_lt hi)
  obtain ⟨B, -, hB⟩ := exists_eventually_eq' 𝒰 (finite_univ (α := Set K)) (f := fun i => {c | Building.pieceFloor (e i c).1 < (α i).sphereFloor}) (.of_forall fun _ => mem_univ _)
  obtain ⟨p, l, hp⟩ := floorsInterleave h𝒰 s t a α K B (fun i c => bldClass ((α i).piece (e i c).1)) (fun i => bldClass (α i).block) y y₀ (by
    filter_upwards [ht, hs, hB] with i a1 a2 a3
    subst a2
    exact ⟨h1 i, h2 i, a1, ⟨(α i).sphereFloor_le, rfl⟩, e i, fun c => ⟨rfl, Set.ext_iff.1 a3.symm c⟩⟩) hy hy₀ h3 h3'
  have hcl := (isClopen_markedSet (δ := δ)).1
  have mp : p.IsMarked := mem_markedSet.1 (hcl.mem_of_tendsto hp.lim (.of_forall fun i => mem_markedSet.2 (hm i)))
  have my : y₀.IsMarked := mem_markedSet.1 (hcl.mem_of_tendsto h3' (.of_forall fun i => mem_markedSet.2 (hm i).isMarked_block))
  have hle : l + y₀.sphereFloor ≤ p.data.top := (Nat.add_le_add_left y₀.sphereFloor_le l).trans hp.le_top
  obtain ⟨g⟩ := hp.floors y₀.sphereFloor _ rfl hle y₀.sphereFloor_le
  -- the floor of the sphere
  have hsf : p.sphereFloor = l + y₀.sphereFloor := by
    obtain ⟨x, hx, -⟩ := my.isMarked_block.exists_sphere le_rfl (δ.δ 0).pos
    obtain ⟨z, rfl⟩ := g.φ.φ.surjective x
    have h5 : z ∈ (p.floorBlock hle).data.sphereMark := (Building.mem_sphereMark_iso g le_rfl (δ.δ 0).pos z).1 hx
    have hA := Building.agree_part (p.isPart_floorPart hle)
    rw [← mp.floor_eq ((hA.sphereMark z).2 h5)]
    exact ((p.dom.range_incl (p.isPart_floorPart hle).clopen).subset ⟨z, rfl⟩).1
  refine ⟨p, hp.lim, hp.cyl, hp.cls, mp, ht.mono fun i hi => hi.trans_le hp.top, my, Building.nonempty_iso_block hsf hle ⟨g⟩, fun b => ⟨fun hb => ?_, fun hb => ?_⟩⟩
  all_goals
    rw [hsf] at hb
    by_cases h5 : l ≤ Building.pieceFloor b ∧ Building.pieceFloor b ≤ l + y₀.data.top
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h5.1
    obtain ⟨b', h6, h7⟩ := Building.exists_piece_of_floorBlock (hp.floors j _ hj (p.isBuilding.floor_le _) (by omega)) (b := b) rfl
    exact .inr ⟨b', by omega, h7⟩
  · have := y₀.sphereFloor_le
    obtain ⟨c, hc, b', h7⟩ := hp.below b (by omega)
    exact .inl ⟨c, b', hB.mono fun i hi => (Set.ext_iff.1 hi c).2 hc, h7⟩
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h5.1
    obtain ⟨b', h6, h7⟩ := Building.exists_piece_of_floorBlock (hp.floors j _ hj (p.isBuilding.floor_le _) (by omega)) (b := b) rfl
    exact .inr ⟨b', by omega, h7⟩
  · obtain ⟨c, hc, b', h7⟩ := hp.above b (by omega)
    exact .inl ⟨c, b', hB.mono fun i hi => (Nat.lt_or_ge _ _).resolve_right fun h => hc ((Set.ext_iff.1 hi c).1 (h.lt_of_ne (e i c).2)), h7⟩

end SFT
