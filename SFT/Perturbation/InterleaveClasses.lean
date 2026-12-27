/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Perturbation.StackLimits
import SFT.Perturbation.InterleaveOne
import SFT.Perturbation.JoinedBuildings
import SFT.Perturbation.JoinedCylinders
import SFT.Perturbation.InductionStepBasics

/-!
# The pieces of a stacked building, and the classes which are possible for given pieces

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.4, 12.3 and 18.1.

* `Building.exists_piecesEquiv_stack`: the pieces of a stacked building are those of the two parts.
* `Building.finite_cls`: finitely many classes occur for the buildings with a given invariant and a bounded number of pieces.
* `Building.inv_fst_eq_sum`: the area, the Euler characteristic and the number of the marked points are the sums over the pieces.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace Building

section Pieces

variable {k : ℕ} {δ : OrbitsStar H → ℝ} {hk : 3 ≤ k} {hδ : ∀ o, 0 < δ o} {α β : Building H k δ}

/-- The pieces of a part are pieces. -/
theorem exists_piece_of_part {ι : α.dom.S → β.dom.S} {s : ℕ} (h : BuildingData.Agree ι α.data β.data s) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (c : α.floorPieces) :
    ∃ p : β.floorPieces, pieceSet p = ι '' pieceSet c ∧ Nonempty (Iso (pieceBuilding hk hδ p) (pieceBuilding hk hδ c)) := by
  obtain ⟨p, -, h2, h3⟩ := exists_piece_of_agree (h.comp (isPart_pieceSet c).agree) (top_pieceBuilding hk hδ c) (fun x y => pieceOf_pieceBuilding hk hδ c y x) hk hδ
  refine ⟨p, h2.trans ?_, h3⟩
  exact (range_comp ι _).trans (congrArg (image ι) (α.dom.range_incl (isPart_pieceSet c).clopen))

/-- **The pieces of a stacked building** are those of the two parts. -/
theorem exists_piecesEquiv_stack (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (M : Matching α β) : ∃ κ : α.floorPieces ⊕ β.floorPieces → (stack hk hδ M).floorPieces, Bijective κ ∧
    (∀ c, Nonempty (Iso (pieceBuilding hk hδ (κ (.inl c))) (pieceBuilding hk hδ c))) ∧ ∀ c, Nonempty (Iso (pieceBuilding hk hδ (κ (.inr c))) (pieceBuilding hk hδ c)) := by
  choose f f1 f2 using fun c => exists_piece_of_part (β := stack hk hδ M) M.agree_low hk hδ c
  choose g g1 g2 using fun c => exists_piece_of_part (β := stack hk hδ M) M.agree_upp hk hδ c
  have hb : ∀ {γ : Building H k δ} (c : γ.floorPieces), pieceBase c ∈ pieceSet c := fun c => rfl
  have key : ∀ {γ : Building H k δ} {c c' : γ.floorPieces} {x : γ.dom.S}, x ∈ pieceSet c → x ∈ pieceSet c' → c = c' := fun h h' => by
    by_contra hne
    exact disjoint_left.1 (pieceSet_disjoint hne) h h'
  refine ⟨Sum.elim f g, ⟨?_, fun p => ?_⟩, f2, g2⟩
  · rintro (c | c) (c' | c') h
    · have h1 : M.low (pieceBase c) ∈ pieceSet (f c') := (show f c = f c' from h) ▸ (f1 c).superset ⟨_, hb c, rfl⟩
      obtain ⟨y, hy, h2⟩ := (f1 c').subset h1
      rw [M.isEmb_low.injective h2] at hy
      exact congrArg _ (key (hb c) hy)
    · have h1 : M.low (pieceBase c) ∈ pieceSet (g c') := (show f c = g c' from h) ▸ (f1 c).superset ⟨_, hb c, rfl⟩
      obtain ⟨y, hy, h2⟩ := (g1 c').subset h1
      exact (M.low_ne_upp _ _ h2.symm).elim
    · have h1 : M.low (pieceBase c') ∈ pieceSet (g c) := (show g c = f c' from h) ▸ (f1 c').superset ⟨_, hb c', rfl⟩
      obtain ⟨y, hy, h2⟩ := (g1 c).subset h1
      exact (M.low_ne_upp _ _ h2.symm).elim
    · have h1 : M.upp (pieceBase c) ∈ pieceSet (g c') := (show g c = g c' from h) ▸ (g1 c).superset ⟨_, hb c, rfl⟩
      obtain ⟨y, hy, h2⟩ := (g1 c').subset h1
      rw [M.isEmb_upp.injective h2] at hy
      exact congrArg _ (key (hb c) hy)
  · have h1 := pieceBase_not p
    rcases M.cases (pieceBase p) with ⟨y, hy⟩ | ⟨y, hy⟩
    · rw [hy] at h1
      obtain ⟨c, hc⟩ := exists_pieceSet (α := α) (x := y) fun h => h1 ((M.agree_low.isTrivialCyl_iff M.floor_node y).1 h)
      exact ⟨.inl c, key ((f1 c).superset ⟨y, hc, hy.symm⟩) (hb p)⟩
    · rw [hy] at h1
      obtain ⟨c, hc⟩ := exists_pieceSet (α := β) (x := y) fun h => h1 ((M.agree_upp.isTrivialCyl_iff M.floor_node y).1 h)
      exact ⟨.inr c, key ((g1 c).superset ⟨y, hc, hy.symm⟩) (hb p)⟩

/-- **Sums over the pieces**: the trivial cylinders do not contribute to the area, the Euler characteristic and the number of the marked points. -/
theorem inv_fst_eq_sum (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (α : Building H k δ) : α.inv.1 = ∑ c : α.floorPieces, (pieceBuilding hk hδ c).inv.1 := by
  classical
  have hB := α.isBuilding
  set T : Set α.dom.S := {x | α.data.IsTrivialCyl x}
  have hTc : IsClopen T := BuildingData.isClopen_trivialCyl
  have hV : ∀ c : α.floorPieces, IsClopen (pieceSet c) := fun c => (isPart_pieceSet c).clopen
  have hU : IsClopen (⋃ c ∈ (Finset.univ : Finset α.floorPieces), pieceSet c) := isClopen_biUnion_finset fun c _ => hV c
  have h1 : (univ : Set α.dom.S) = (⋃ c ∈ (Finset.univ : Finset α.floorPieces), pieceSet c) ∪ T := (eq_univ_of_forall fun x => by
    by_cases hx : α.data.IsTrivialCyl x
    · exact Or.inr hx
    · obtain ⟨c, hc⟩ := exists_pieceSet hx
      exact Or.inl (mem_iUnion₂.2 ⟨c, Finset.mem_univ _, hc⟩)).symm
  have hd : Disjoint (⋃ c ∈ (Finset.univ : Finset α.floorPieces), pieceSet c) T := disjoint_left.2 fun x hx ht => by
    obtain ⟨c, -, hc⟩ := mem_iUnion₂.1 hx
    exact not_isTrivialCyl_of_mem_pieceSet hc ht
  have h2 := congrArg Prod.fst (hB.slab_biUnion hk hδ (Finset.univ : Finset α.floorPieces) pieceSet (fun c _ => hV c) (fun c _ c' _ h => pieceSet_disjoint h) 0 0)
  have h3 : α.data.partInv univ = α.data.partInv (⋃ c ∈ (Finset.univ : Finset α.floorPieces), pieceSet c) + α.data.partInv T := by
    conv_lhs => rw [h1]
    exact hB.partInv_union hk hδ hU hTc hd
  rw [hB.partInv_trivial hk hδ hTc fun x hx => hx, add_zero] at h3
  refine (h3.trans h2).trans ((Prod.fst_sum).trans (Finset.sum_congr rfl fun c _ => ?_))
  exact (congrArg Prod.fst (inv_pieceBuilding hk hδ c)).symm

/-- A connected part of the domain which consists of trivial cylinders contains a negative puncture of the building. -/
theorem exists_neg_of_trivial (α : Building H k δ) (d : α.dom.PieceIdx) (h : ∀ x, α.dom.pieceOf x = d → α.data.IsTrivialCyl x) : ∃ z ∈ α.data.neg, α.dom.pieceOf z = d := by
  classical
  have hB := α.isBuilding
  obtain ⟨⟨x₀⟩, hx₀⟩ := ConnectedComponents.surjective_coe d
  have hex : ∃ i, ∃ x, α.dom.pieceOf x = d ∧ α.data.floor x = i := ⟨_, x₀, hx₀, rfl⟩
  obtain ⟨x, hx, hi⟩ := Nat.find_spec hex
  obtain ⟨-, -, z, hz, -, hzx, -⟩ := (h x hx).exists_punct hB
  have h1 : IsPreconnected (connectedComponent x) := isPreconnected_connectedComponent
  have hc : ∀ (f : α.dom.S → ℕ), (∀ i, IsClopen {y | f y = i}) → f z = f x := fun f hf => h1.subset_isClopen (hf (f x)) ⟨x, mem_connectedComponent, rfl⟩ hzx
  have h2 : α.data.floor z = α.data.floor x := hc _ fun i => hB.isClopen_floor (· = i)
  have h3 : α.dom.pieceOf z = d := (h1.subset_isClopen (α.dom.isClopen_piece (α.dom.pieceOf x)) ⟨x, mem_connectedComponent, rfl⟩ hzx).trans hx
  rcases hz with hz | ⟨w, hw⟩
  · exact ⟨z, hz, h3⟩
  · have h4 := Nat.find_min' hex ⟨w, (α.dom.pieceOf_eq hw.1).trans h3, rfl⟩
    have h5 := hw.2
    omega

/-- The number of the connected parts of the domain. -/
theorem card_pieceIdx_le (α : Building H k δ) : Nat.card α.dom.PieceIdx ≤ Fintype.card α.floorPieces + Multiset.card α.inv.2.1 := by
  classical
  have : Finite α.data.neg := α.isBuilding.finite_neg.to_subtype
  have h1 : ∀ d : α.dom.PieceIdx, ∃ t : α.floorPieces ⊕ α.data.neg, Sum.elim (fun c : α.floorPieces => α.dom.pieceOf (pieceBase c)) (fun z => α.dom.pieceOf z.1) t = d := fun d => by
    by_cases h : ∀ x, α.dom.pieceOf x = d → α.data.IsTrivialCyl x
    · obtain ⟨z, hz, h2⟩ := exists_neg_of_trivial α d h
      exact ⟨.inr ⟨z, hz⟩, h2⟩
    · push_neg at h
      obtain ⟨x, hx, ht⟩ := h
      obtain ⟨c, hc⟩ := exists_pieceSet ht
      refine ⟨.inl c, Eq.trans ?_ hx⟩
      exact NodedSurface.mem_of_pieceOf_eq (X := α.data.inner) (α.dom.isClopen_piece (α.dom.pieceOf x)) (fun a b hab ha => (α.dom.pieceOf_eq (BuildingData.mem_inner_nodes.1 hab).1).symm.trans ha) (show α.data.inner.pieceOf x = α.data.inner.pieceOf (pieceBase c) from hc) rfl
  have h2 := Nat.card_le_card_of_surjective _ h1
  rw [Nat.card_sum] at h2
  refine h2.trans (Nat.add_le_add (le_of_eq (by simp)) (le_of_eq ?_))
  exact (card_labels α.isBuilding.finite_neg _).symm

variable (δ) in
/-- **Finitely many classes** occur for the buildings with a given invariant and a bounded number of pieces. -/
theorem finite_cls (t : Invariants H) (N : ℕ) : {a : BClass H | ∃ α : Building H k δ, α.inv = t ∧ Fintype.card α.floorPieces ≤ N ∧ α.cls = a}.Finite := by
  classical
  set m := N + Multiset.card t.2.1 with hm
  set g : ℤ := 2 * m + |t.1.2.1| + Multiset.card t.2.1 + Multiset.card t.2.2 with hg
  have h1 : (Iic (m • (Finset.Icc 0 g).val)).Finite := finite_Iic _
  refine (h1.image fun s => (((s, t.1.2.2, t.2.1, t.2.2), t.1.1) : BClass H)).subset ?_
  rintro a ⟨α, rfl, hN, rfl⟩
  have h2 : α.data.mark.ncard = α.inv.1.2.2 := by
    change _ = (α.data.mark ∩ univ).ncard
    rw [inter_univ]
  refine ⟨α.type.1, ?_, Prod.ext (Prod.ext rfl (Prod.ext h2.symm rfl)) rfl⟩
  have hc : Multiset.card α.type.1 ≤ m := (genera_card α.dom).trans_le ((card_pieceIdx_le α).trans (Nat.add_le_add_right hN _))
  have h3 : ∀ x ∈ α.type.1, 0 ≤ x := fun x hx => by
    obtain ⟨c, rfl⟩ := mem_genera.1 hx
    exact arithGenus_nonneg _
  have h4 := α.euler_eq
  have h5 : (α.type.1.map fun g => 2 - 2 * g).sum = 2 * Multiset.card α.type.1 - 2 * α.type.1.sum := by
    induction α.type.1 using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]; push_cast; ring
  have h6 : ∀ x ∈ α.type.1, x ≤ α.type.1.sum := fun x hx => Multiset.single_le_sum h3 x hx
  have h7 : α.type.1.sum ≤ g := by
    have h8 := neg_abs_le α.inv.1.2.1
    have h9 : (Multiset.card α.type.1 : ℤ) ≤ m := by exact_mod_cast hc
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

end Pieces

/-- **Parts are holomorphic on their trivial cylinders** if the building is. -/
theorem _root_.SFT.BuildingData.Agree.cylHolomorphic {α β : Building H 3 (δ.δ 0).δ} {ι : α.dom.S → β.dom.S} {s : ℕ} (h : BuildingData.Agree ι α.data β.data s) (ht : ∀ y, α.data.IsTrivialCyl y → β.data.IsTrivialCyl (ι y)) (hβ : β.CylHolomorphic) : α.CylHolomorphic := fun z hz => by
  by_cases h0 : z ∈ α.data.punct ∨ z ∈ α.dom.nodalPts
  · rw [crSection, crForm_of_mem (mem_pts_ends.2 h0)]
  obtain ⟨h1, h2⟩ := not_or.1 h0
  obtain ⟨h3, h4⟩ := h.mem_nodalPts β.isBuilding h1 h2
  refine ContinuousLinearMap.ext fun v => ?_
  have h6 := congrArg (fun L : E2 →L[ℝ] ℝ × E => L (tm α.dom β.dom ι z v)) (hβ (ι z) (ht z hz))
  rw [crSection_apply h1 h2, h.tmap_eq β.isBuilding le_rfl h3 h4, h.tmap_eq β.isBuilding le_rfl h3 h4, h.emb.holo, h.u]
  exact (crSection_apply h3 h4 _).symm.trans h6

end Building

end SFT
