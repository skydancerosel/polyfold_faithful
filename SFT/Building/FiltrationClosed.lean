import SFT.Building.FiltrationPieces

/-!
# Closed pieces of holomorphic buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 and 3.4. `Q` is a closed manifold with a stable Hamiltonian structure.

A closed piece of a building is a connected piece of the whole surface, with the interface pairs and the nodes, which has no marked points and no free punctures. On some of its floors it may consist of trivial cylinders, so
it is in general not a building.

* **`Building.exists_restack`**: let `V` be a part of a holomorphic building which is closed in this sense, connected or not. The floors on which `V` does not consist of trivial cylinders, stacked with new matching angles, are a
  holomorphic building with the area and the Euler characteristic of `V` and at most as many components.
* **`Building.exists_closed`**: if the building `α` has a closed piece of arithmetic genus `g ≤ 1` and area `A₀`, then there is a connected holomorphic building without marked points and punctures of arithmetic genus `0` or `1`,
  with area in `(0, A₀]`. The number of components decreases as long as the restacked building is not connected.
* `arithGenus_nonneg`, `NodedSurface.nodalEuler_piece`: `g_a ≥ 0`, and `χ(S_c) = 2 - 2 g_a(S_c)`.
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

/-! ## 1. The number of components -/

section Count

variable {S S' : Type} [TopologicalSpace S] [TopologicalSpace S']

/-- The number of the components of `S` which meet `W`. -/
def componentCount (W : Set S) : ℕ := ((fun x => ConnectedComponents.mk x) '' W).ncard

theorem componentCount_union [Finite (ConnectedComponents S)] {V W : Set S} (hV : IsClopen V) (h : Disjoint V W) : componentCount (V ∪ W) = componentCount V + componentCount W := by
  rw [componentCount, image_union]
  refine ncard_union_eq (disjoint_left.2 ?_) (toFinite _) (toFinite _)
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have h1 : y ∈ connectedComponent x := ConnectedComponents.coe_eq_coe'.1 hxy
  exact disjoint_left.1 h (hV.connectedComponent_subset hx h1) hy

theorem componentCount_pos [Finite (ConnectedComponents S)] {W : Set S} (h : W.Nonempty) : 0 < componentCount W := (ncard_pos (toFinite _)).2 (h.image _)

theorem componentCount_mono [Finite (ConnectedComponents S)] {V W : Set S} (h : V ⊆ W) : componentCount V ≤ componentCount W := ncard_le_ncard (image_mono h) (toFinite _)

theorem NodedSurface.IsEmb.componentCount_eq {X Y : NodedSurface} {ι : Y.S → X.S} (h : NodedSurface.IsEmb (X := X) (Y := Y) ι) {W : Set X.S} (hr : W ⊆ range ι) :
    componentCount (ι ⁻¹' W) = componentCount W := by
  let f : ConnectedComponents Y.S → ConnectedComponents X.S := h.continuous.connectedComponentsMap
  have hf : ∀ y, f (ConnectedComponents.mk y) = ConnectedComponents.mk (ι y) := fun y => rfl
  have hi : Injective f := by
    intro C C' hC
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C
    obtain ⟨y', rfl⟩ := ConnectedComponents.surjective_coe C'
    have h1 : ι y ∈ connectedComponent (ι y') := ConnectedComponents.coe_eq_coe'.1 hC
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    rw [← h.image_component] at h1
    exact h.injective.mem_set_image.1 h1
  rw [componentCount, componentCount, ← ncard_image_of_injective _ hi]
  congr 1
  ext C
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨ι y, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := hr hx
    exact ⟨_, ⟨y, hx, rfl⟩, rfl⟩

end Count

/-! ## 2. The arithmetic genus -/

/-- **The arithmetic genus of a connected noded surface is `≥ 0`**: the number of the components is at most the number of the nodes plus one. -/
theorem arithGenus_nonneg {m : ℕ} (X : NodalSurface m) : 0 ≤ X.arithGenus := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  have h1 := p1so_card_le X
  rw [NodalSurface.arithGenus, finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have h3 : (0 : ℤ) ≤ ∑ C : ConnectedComponents X.S, (NodalSurface.genusOf (connectedComponent (Quotient.out C)) ⟨(Quotient.out C : X.S), mem_connectedComponent⟩ : ℤ) :=
    Finset.sum_nonneg fun C _ => Int.natCast_nonneg _
  simp only [nsmul_eq_mul, mul_one]
  have h4 : (Nat.card (ConnectedComponents X.S) : ℤ) ≤ X.nodes.ncard + 1 := by exact_mod_cast h1
  linarith

/-- **The Euler characteristic of a connected piece**, with the nodal points removed, is `2 - 2 g_a`. -/
theorem NodedSurface.nodalEuler_piece (X : NodedSurface) (c : X.PieceIdx) : X.nodalEuler (X.pieceOf ⁻¹' {c}) = 2 - 2 * (X.piece c).arithGenus := by
  have hK := X.isClopen_piece c
  have h0' : LocallyPathConnectedSpace X.S := ChartedSpace.locallyPathConnectedSpace E2 _
  have h0 : LocallyPathConnectedSpace (X.pieceSet c) := ChartedSpace.locallyPathConnectedSpace E2 (X.piece c).S
  have hne : Nonempty (X.pieceSet c) := (X.piece c).connected.toNonempty.elim fun q => ⟨(Quot.exists_rep q).choose⟩
  have he : IsOpenEmbedding (Subtype.val : (X.piece c).S → X.S) := hK.2.isOpenEmbedding_subtypeVal
  have h1 : halfEuler (univ : Set (X.piece c).S) = halfEuler (X.pieceOf ⁻¹' {c}) := by
    have h2 := halfEuler_eq he.toOpenPartialHomeomorph (by rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]; exact isClosed_univ)
      (by rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact (show range Subtype.val = _ from Subtype.range_coe) ▸ hK.1)
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_source, IsOpenEmbedding.toOpenPartialHomeomorph_target] at h2
    exact h2.trans (congrArg halfEuler Subtype.range_coe)
  have h2 : (X.nodalPts ∩ X.pieceOf ⁻¹' {c}).ncard = (General.nodalPts (X.piece c)).ncard := by
    rw [← ncard_image_of_injective (General.nodalPts (X.piece c)) (Subtype.val_injective : Injective (Subtype.val : (X.piece c).S → X.S))]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨p, hp, hxp⟩, hx⟩
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxp
      have hy : X.pieceOf y = c := (X.pieceOf_eq hp).symm.trans hx
      exact ⟨⟨x, hx⟩, ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hp, Sym2.mem_mk_left _ _⟩, rfl⟩
    · rintro ⟨x, ⟨p, hp, hxp⟩, rfl⟩
      exact ⟨⟨_, hp, Sym2.mem_map.2 ⟨x, hxp, rfl⟩⟩, x.2⟩
  rw [nodalEuler, ← h1, halfEuler_nodal, h2, ncard_nodalPts]
  push_cast; ring

/-! ## 3. Stacking the floors of a closed part -/

namespace Building

section Restack

variable [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J}

/-- The components of a stacked building. -/
theorem componentCount_stack {k : ℕ} {δ : OrbitsStar H → ℝ} (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {α β : Building H k δ} (M : Matching α β) :
    componentCount (univ : Set (stack hk hδ M).dom.S) = componentCount (univ : Set α.dom.S) + componentCount (univ : Set β.dom.S) := by
  have hd : Disjoint (range M.low) (range M.upp) := disjoint_left.2 (by rintro _ ⟨y, rfl⟩ ⟨y', h⟩; exact M.low_ne_upp _ _ h.symm)
  have hun : range M.low ∪ range M.upp = univ := eq_univ_of_forall fun x => (M.cases x).imp (fun ⟨y, h⟩ => ⟨y, h.symm⟩) fun ⟨y, h⟩ => ⟨y, h.symm⟩
  have h1 := M.isEmb_low.componentCount_eq Subset.rfl
  have h2 := M.isEmb_upp.componentCount_eq Subset.rfl
  rw [preimage_range] at h1 h2
  rw [h1, h2]
  refine (congrArg componentCount hun.symm).trans ?_
  have hf : Finite (ConnectedComponents (stack hk hδ M).dom.S) := finite_components
  exact @componentCount_union _ _ hf _ _ M.isEmb_low.isClopen_range hd

/-- **Stacking the floors of a closed part.** Let `V ≠ ∅` be an open and closed part of a holomorphic building which contains with one point of a nodal pair the other one, and which has no free punctures. There is a holomorphic
building without free punctures which has the area, the Euler characteristic and the number of marked points of `V`, and at most as many components. -/
theorem exists_restack {α : Building H 3 (δ.δ 0).δ} (hα : α.IsHolomorphic) {V : Set α.dom.S} (hV : IsClopen V) (hne : V.Nonempty) (hs : ∀ x y, s(x, y) ∈ α.dom.nodes → x ∈ V → y ∈ V)
    (hneg : ∀ x ∈ V, x ∉ α.data.neg) (hpos : ∀ x ∈ V, x ∉ α.data.pos) :
    ∃ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic ∧ γ.inv = (α.data.partInv V, 0, 0) ∧ componentCount (univ : Set γ.dom.S) ≤ componentCount V := by
  classical
  have hB := α.isBuilding
  have hδ := (δ.δ 0).pos
  have : Finite (ConnectedComponents α.dom.S) := finite_components
  -- invariants of holomorphic buildings with `c ≥ 1` components, or of trivial cylinders with `c = 0`
  let R : Invariants H → ℕ → Prop := fun t c => (c = 0 ∧ ∃ s, none ∉ s ∧ t = Invariants.cyl s) ∨
    ∃ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic ∧ γ.inv = t ∧ componentCount (univ : Set γ.dom.S) = c
  have hR : ∀ t t' i j, t.2.2 = t'.2.1 → R t i → R t' j → R (t.comp t') (i + j) := by
    rintro t t' i j hm h h'
    rcases h with ⟨rfl, s, hs, rfl⟩ | ⟨γ, h1, rfl, rfl⟩
    · obtain rfl : s = t'.2.1 := hm
      rw [Invariants.cyl_comp, zero_add]; exact h'
    · rcases h' with ⟨rfl, s, hs, rfl⟩ | ⟨γ', h2, rfl, rfl⟩
      · obtain rfl : γ.inv.2.2 = s := hm
        rw [Invariants.comp_cyl]; exact Or.inr ⟨γ, h1, rfl, rfl⟩
      · obtain ⟨M⟩ := exists_matching_of_inv le_rfl (δ.δ 0).pos (δ.δ 0).lt hm
        exact Or.inr ⟨_, isHolomorphic_stack M h1 h2, inv_stack _ _ M, componentCount_stack _ _ M⟩
  have hsi : ∀ x y, α.data.IsIface x y → (x ∈ V ↔ y ∈ V) := fun x y h => ⟨hs x y h.1, hs y x (by rw [Sym2.eq_swap]; exact h.1)⟩
  let F : ℕ → Set α.dom.S := fun i => V ∩ {x | α.data.floor x = i}
  have hF : ∀ i, IsClopen (F i) := fun i => hV.inter (hB.isClopen_floor (· = i))
  let c : ℕ → ℕ := fun i => if ∀ x ∈ F i, α.data.IsTrivialCyl x then 0 else componentCount (F i)
  have hc : ∀ i, R (α.data.slab (F i) i i) (c i) := fun i => by
    by_cases h : ∀ x ∈ F i, α.data.IsTrivialCyl x
    · refine Or.inl ⟨if_pos h, _, fun h1 => ?_, hB.slab_trivial le_rfl hδ (hF i) h fun x hx => hx.2⟩
      obtain ⟨x, hx, h4⟩ := (mem_labels (hB.finite_punct.subset fun x hx => Or.inr hx.1)).1 h1
      exact (hB.orbit_none x).1 h4 (Or.inr hx.1)
    · have hp : α.data.IsPart (F i) i i :=
        { clopen := hF i
          node := fun x y hxy hx => ⟨hs x y hxy.1 hx.1, by rw [mem_ofPred_eq, ← hxy.2]; exact hx.2⟩
          le := le_rfl
          floor_ge := fun x hx => (show α.data.floor x = i from hx.2).ge
          floor_le := fun x hx => (show α.data.floor x = i from hx.2).le
          neg := fun x hx _ _ => hx.2
          pos := fun x hx _ _ => hx.2
          nontrivial := fun j h1 h2 => by
            push Not at h
            obtain ⟨x, hx, h3⟩ := h
            exact ⟨x, hx, (show α.data.floor x = i from hx.2).trans (le_antisymm h1 h2), h3⟩ }
      refine Or.inr ⟨α.restrict le_rfl hδ hp, isHolomorphic_restrict hp hα, BuildingData.inv_restrict hp _ _, ?_⟩
      have h1 := hp.agree.emb.componentCount_eq Subset.rfl
      rw [preimage_range, α.dom.range_incl hp.clopen] at h1
      exact h1.trans (if_neg h).symm
  have h1 := hB.floorInduction le_rfl hδ hV hsi R hR c (Nat.zero_le _) le_rfl fun i _ _ => hc i
  have h2 : V ∩ {x | 0 ≤ α.data.floor x ∧ α.data.floor x ≤ α.data.top} = V := inter_eq_left.2 fun x _ => ⟨Nat.zero_le _, hB.floor_le x⟩
  rw [h2] at h1
  have h3 : α.data.slab V 0 α.data.top = (α.data.partInv V, 0, 0) := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · refine (congrArg (fun A => labels A α.data.orbit) (eq_empty_of_forall_notMem fun x hx => ?_)).trans (labels_empty _)
      exact hneg x hx.2 (hB.mem_neg_iff.2 hx.1)
    · refine (congrArg (fun A => labels A α.data.orbit) (eq_empty_of_forall_notMem fun x hx => ?_)).trans (labels_empty _)
      exact hpos x hx.2 (hB.mem_pos_iff.2 hx.1)
  rw [h3] at h1
  -- the lowest floor of `V` does not consist of trivial cylinders
  have h4 : ∑ i ∈ Finset.Icc 0 α.data.top, c i ≠ 0 := by
    have hex : ∃ i, (F i).Nonempty := hne.elim fun x hx => ⟨_, x, hx, rfl⟩
    obtain ⟨x, hx, hxi⟩ := Nat.find_spec hex
    have h5 : ¬ ∀ y ∈ F (Nat.find hex), α.data.IsTrivialCyl y := fun h => by
      obtain ⟨-, z, -, z', hz', -, hsp, -⟩ := h x ⟨hx, hxi⟩
      have h6 : z' ∈ connectedComponent x := (hsp.symm.subset (Or.inr rfl)).2
      have h7 : z' ∈ V := hV.connectedComponent_subset hx h6
      have h8 : α.data.floor z' = Nat.find hex := (hB.isClopen_floor (· = Nat.find hex)).connectedComponent_subset hxi h6
      rcases hz' with hz' | ⟨w, hw⟩
      · exact hneg _ h7 hz'
      · exact Nat.find_min hex (m := α.data.floor w) (by have := hw.2; omega) ⟨w, (hsi _ _ hw).2 h7, rfl⟩
    have h6 : c (Nat.find hex) ≠ 0 := by
      rw [show c (Nat.find hex) = componentCount (F (Nat.find hex)) from if_neg h5]
      exact (componentCount_pos (W := F (Nat.find hex)) ⟨x, hx, hxi⟩).ne'
    refine fun h => h6 (Finset.sum_eq_zero_iff.1 h _ (Finset.mem_Icc.2 ⟨Nat.zero_le _, ?_⟩))
    rw [← show α.data.floor x = Nat.find hex from hxi]; exact hB.floor_le x
  obtain ⟨γ, h5, h6, h7⟩ := h1.resolve_left fun h => h4 h.1
  refine ⟨γ, h5, h6, h7.le.trans ?_⟩
  -- the components of the floors
  have h8 : ∀ h, ∑ i ∈ Finset.range h, c i ≤ componentCount (V ∩ {x | α.data.floor x < h}) := fun h => by
    induction h with
    | zero => simp
    | succ h ih =>
      have e : V ∩ {x | α.data.floor x < h + 1} = (V ∩ {x | α.data.floor x < h}) ∪ F h := by
        rw [← inter_union_distrib_left]
        congr 1; ext x; simp only [mem_ofPred_eq, mem_union]; omega
      rw [e, componentCount_union (hV.inter (hB.isClopen_floor (· < h))) (disjoint_left.2 fun x h1 h2 => absurd h2.2 (ne_of_lt h1.2)), Finset.sum_range_succ]
      refine add_le_add ih ?_
      by_cases h1 : ∀ x ∈ F h, α.data.IsTrivialCyl x
      · rw [show c h = 0 from if_pos h1]; exact Nat.zero_le _
      · exact (if_neg h1).le
  have h9 : Finset.Icc 0 α.data.top = Finset.range (α.data.top + 1) := by ext i; simp
  rw [h9]
  exact (h8 _).trans (componentCount_mono inter_subset_left)

/-! ## 4. Closed pieces of genus `0` and `1` -/

/-- The area of a part is at most the area of a larger part. -/
theorem _root_.SFT.BuildingData.IsBuilding.partArea_mono {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {V W : Set X.S}
    (hV : IsClopen V) (hW : IsClopen W) (h : V ⊆ W) : B.partArea V ≤ B.partArea W := by
  have h1 := hB.partArea_union hk hδ hV (hW.diff hV) disjoint_sdiff_right
  rw [union_sdiff_cancel h] at h1
  have h2 := (hB.partArea_nonneg hk hδ (hW.diff hV)).1
  linarith

theorem genera_card (X : NodedSurface) : Multiset.card X.genera = Nat.card X.PieceIdx := by
  let _ := Fintype.ofFinite X.PieceIdx
  rw [NodedSurface.genera, Multiset.card_map, Nat.card_eq_fintype_card]
  rfl

theorem mem_genera {X : NodedSurface} {g : ℤ} : g ∈ X.genera ↔ ∃ c, (X.piece c).arithGenus = g := by
  rw [NodedSurface.genera, Multiset.mem_map]
  exact ⟨fun ⟨c, _, h⟩ => ⟨c, h⟩, fun ⟨c, h⟩ => ⟨c, @Finset.mem_univ _ (Fintype.ofFinite _) c, h⟩⟩

/-- **A closed piece of genus `≤ 1` gives a connected closed holomorphic building of genus `0` or `1` with positive area which is not larger.** -/
theorem exists_closed (N : ℕ) : ∀ {α : Building H 3 (δ.δ 0).δ}, α.IsHolomorphic → ∀ p : α.dom.PieceIdx, (∀ x, α.dom.pieceOf x = p → x ∉ α.data.neg ∧ x ∉ α.data.mark ∧ x ∉ α.data.pos) →
    (α.dom.piece p).arithGenus ≤ 1 → componentCount (α.dom.pieceOf ⁻¹' {p}) ≤ N →
    ∃ γ : Building H 3 (δ.δ 0).δ, ∃ g : ℤ, (g = 0 ∨ g = 1) ∧ γ.IsHolomorphic ∧ γ.type = ({g}, 0, 0, 0) ∧ 0 < γ.inv.1.1 ∧ γ.inv.1.1 ≤ α.data.partArea (α.dom.pieceOf ⁻¹' {p}) := by
  induction N with
  | zero =>
    intro α _ p _ _ h
    have : Finite (ConnectedComponents α.dom.S) := finite_components
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe p
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    exact absurd h (not_le.2 (componentCount_pos ⟨x, rfl⟩))
  | succ N ih =>
    intro α hα p hp hg hN
    have hδ := (δ.δ 0).pos
    have hV := α.dom.isClopen_piece p
    have hne : (α.dom.pieceOf ⁻¹' {p}).Nonempty := by
      obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe p
      obtain ⟨x, rfl⟩ := Quot.exists_rep q
      exact ⟨x, rfl⟩
    obtain ⟨γ, h1, h2, h3⟩ := exists_restack hα hV hne (fun x y h hx => (α.dom.pieceOf_eq h).symm.trans hx) (fun x hx => (hp x hx).1) fun x hx => (hp x hx).2.2
    have e1 : γ.inv.1.1 = α.data.partArea (α.dom.pieceOf ⁻¹' {p}) := congrArg (fun t => t.1.1) h2
    have e2 : γ.inv.1.2.1 = 2 - 2 * (α.dom.piece p).arithGenus := by
      refine (congrArg (fun t => t.1.2.1) h2).trans ?_
      change α.data.partEuler _ = _
      rw [BuildingData.partEuler, NodedSurface.nodalEuler_piece, show (α.data.neg ∪ α.data.pos) ∩ α.dom.pieceOf ⁻¹' {p} = ∅ from ?_, ncard_empty]
      · simp
      · exact eq_empty_of_forall_notMem fun x hx => hx.1.elim (hp x hx.2).1 (hp x hx.2).2.2
    have e3 : γ.inv.1.2.2 = 0 := by
      refine (congrArg (fun t => t.1.2.2) h2).trans ?_
      change (α.data.mark ∩ _).ncard = 0
      rw [show α.data.mark ∩ α.dom.pieceOf ⁻¹' {p} = ∅ from eq_empty_of_forall_notMem fun x hx => (hp x hx.2).2.1 hx.1, ncard_empty]
    have e4 : labels γ.data.neg γ.data.orbit = 0 := congrArg (fun t => t.2.1) h2
    have e5 : labels γ.data.pos γ.data.orbit = 0 := congrArg (fun t => t.2.2) h2
    have e6 : γ.data.mark = ∅ := by
      have h : (γ.data.mark ∩ univ).ncard = 0 := e3
      rw [inter_univ] at h
      exact (ncard_eq_zero γ.isBuilding.finite_mark).1 h
    have e7 : γ.data.neg = ∅ := by
      have h := card_labels γ.isBuilding.finite_neg γ.data.orbit
      rw [e4] at h
      exact (ncard_eq_zero γ.isBuilding.finite_neg).1 h.symm
    have e8 : γ.data.pos = ∅ := by
      have h := card_labels γ.isBuilding.finite_pos γ.data.orbit
      rw [e5] at h
      exact (ncard_eq_zero γ.isBuilding.finite_pos).1 h.symm
    have e9 : (γ.dom.genera.map fun g => 2 - 2 * g).sum = 2 - 2 * (α.dom.piece p).arithGenus := by
      have h := γ.euler_eq
      rw [e2, show γ.type.2.2.1 = 0 from e4, show γ.type.2.2.2 = 0 from e5] at h
      simp only [Multiset.card_zero, Nat.cast_zero, sub_zero] at h
      exact h.symm
    have : Finite (ConnectedComponents γ.dom.S) := finite_components
    obtain ⟨x₀, -, hx₀⟩ := γ.isBuilding.nontrivial 0 (Nat.zero_le _)
    have hcard : 0 < Multiset.card γ.dom.genera := by
      rw [genera_card, Nat.card_pos_iff]
      exact ⟨⟨γ.dom.pieceOf x₀⟩, inferInstance⟩
    rcases Nat.lt_or_ge 1 (Multiset.card γ.dom.genera) with hc | hc
    · -- a piece of genus `≤ 1` with fewer components
      obtain ⟨g, hg1, hg2⟩ : ∃ g ∈ γ.dom.genera, g ≤ 1 := by
        by_contra hcon
        push Not at hcon
        have h4 : (γ.dom.genera.map fun g => 2 - 2 * g).sum ≤ Multiset.card (γ.dom.genera.map fun g : ℤ => 2 - 2 * g) • (-1 : ℤ) := Multiset.sum_le_card_nsmul _ _ fun x hx => by
          obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hx
          have := hcon g hg
          omega
        rw [e9, Multiset.card_map, nsmul_eq_mul] at h4
        have : (1 : ℤ) ≤ Multiset.card γ.dom.genera := by exact_mod_cast hcard
        linarith
      obtain ⟨q, rfl⟩ := mem_genera.1 hg1
      have hW := γ.dom.isClopen_piece q
      have h4 : componentCount (γ.dom.pieceOf ⁻¹' {q}) < componentCount (univ : Set γ.dom.S) := by
        rw [genera_card, Finite.one_lt_card_iff_nontrivial] at hc
        obtain ⟨q', hq'⟩ := exists_ne q
        have h5 : (γ.dom.pieceOf ⁻¹' {q})ᶜ.Nonempty := by
          obtain ⟨r, rfl⟩ := ConnectedComponents.surjective_coe q'
          obtain ⟨x, rfl⟩ := Quot.exists_rep r
          exact ⟨x, hq'⟩
        have h6 := componentCount_union hW (disjoint_compl_right (a := γ.dom.pieceOf ⁻¹' {q}))
        rw [union_compl_self] at h6
        have := componentCount_pos h5
        omega
      obtain ⟨γ', g, h5, h6, h7, h8, h9⟩ := ih h1 q (fun x _ => ⟨e7 ▸ notMem_empty x, e6 ▸ notMem_empty x, e8 ▸ notMem_empty x⟩) hg2 (by omega)
      refine ⟨γ', g, h5, h6, h7, h8, h9.trans ?_⟩
      rw [← e1]
      exact γ.isBuilding.partArea_mono le_rfl hδ hW isClopen_univ (subset_univ _)
    · obtain ⟨g, hg'⟩ := Multiset.card_eq_one.1 (le_antisymm hc hcard)
      rw [hg', Multiset.map_singleton, Multiset.sum_singleton] at e9
      have h4 : 0 ≤ (α.dom.piece p).arithGenus := arithGenus_nonneg _
      have h5 : g = 0 ∨ g = 1 := by omega
      refine ⟨γ, g, h5, h1, Prod.ext hg' (Prod.ext ?_ (Prod.ext e4 e5)), ?_, e1.le⟩
      · change γ.data.mark.ncard = 0
        rw [e6, ncard_empty]
      · have h6 : 0 ≤ γ.inv.1.1 := (γ.isBuilding.partArea_nonneg le_rfl hδ isClopen_univ).1
        refine lt_of_le_of_ne h6 fun h0 => ?_
        have h7 := γ.isBuilding.one_le_of_partArea_eq_zero le_rfl hδ isClopen_univ h0.symm (mem_univ x₀) hx₀
        have h8 : γ.data.partEuler univ = 2 - 2 * (α.dom.piece p).arithGenus := e2
        have h9 : γ.data.partMarks univ = 0 := e3
        rw [h8, h9] at h7
        push_cast at h7
        omega

end Restack

end Building

end SFT
