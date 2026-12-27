/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Building.DropConnected
import SFT.Perturbation.PiecesNumbers
import SFT.Perturbation.PieceLimitsPieces

/-!
# The connected parts of a holomorphic building

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3 and 18.1; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Section 7.2.

* `isDrop_isHolomorphic`: a part of a holomorphic building without its trivial floors is holomorphic;
* `isDrop_inv_eq`: its invariant is that of the part, with the labels of the free punctures in the part;
* **`exists_connectedPart`**: a connected part of the domain of a holomorphic building consists of trivial cylinders, or it gives a connected holomorphic building, after removal of the trivial floors;
* `finite_partTypes`: for buildings of a given type the types of these buildings lie in a finite set.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n}

/-! ## 1. A part without its trivial floors -/

section Drop

variable {X Y : NodedSurface} {B : BuildingData H X} {C : BuildingData H Y} {W : Set X.S} {ε : Y.S → X.S} {l m k : ℕ} {δ₁ : OrbitsStar H → ℝ}

theorem isDrop_notMem (D : IsDrop B W m C ε) (hW : B.IsRange W l m) (hB : B.IsBuilding k δ₁) {y : Y.S} (hy : y ∉ C.punct) (hn : y ∉ Y.nodalPts) : ε y ∉ B.punct ∧ ε y ∉ X.nodalPts := by
  have h1 : ε y ∉ B.punct := fun h => hy (h.imp (D.posAll y).1 (D.negAll y).1)
  refine ⟨h1, fun h' => hn ?_⟩
  obtain ⟨x, hx⟩ := hB.exists_isNode h1 h'
  obtain ⟨y', rfl⟩ := D.node_mem hW y x hx
  exact ⟨_, ((D.node _ _).2 hx).1, Sym2.mem_mk_left _ _⟩

theorem isDrop_tmap_eq (D : IsDrop B W m C ε) (hB : B.IsBuilding k δ₁) (hk : 3 ≤ k) {y : Y.S} (hy : ε y ∉ B.punct) (hn : ε y ∉ X.nodalPts) (v : E2) :
    Y.tmap (E := E) C.a C.u y v = X.tmap (E := E) B.a B.u (ε y) (tm Y X ε y v) := by
  have ha : C.a = fun y => B.a (ε y) := funext D.a
  have hu : C.u = fun y => B.u (ε y) := funext D.u
  have h1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (B.a ∘ ε) y = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) B.a (ε y)).comp (tm Y X ε y) := mfderiv_comp y ((hB.contMDiffAt_a hk hy hn).mdifferentiableAt one_ne_zero) (D.emb.mdiff y)
  have h2 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (B.u ∘ ε) y = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) B.u (ε y)).comp (tm Y X ε y) := mfderiv_comp y ((hB.contMDiffAt_u hk hy hn).mdifferentiableAt one_ne_zero) (D.emb.mdiff y)
  rw [ha, hu]
  exact Prod.ext (congrArg (fun L : E2 →L[ℝ] ℝ => L v) h1) (congrArg (fun L : E2 →L[ℝ] E => L v) h2)

variable {h : ℕ}

/-- **The labels of the negative punctures** of the part without its trivial floors. -/
theorem isDrop_labels_neg (D : IsDrop B W B.top C ε) (hB : B.IsBuilding k δ₁) (hC : C.IsBuilding k δ₁) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ₁ o) (hW : IsClopen W) (hs : ∀ x y, B.IsIface x y → (x ∈ W ↔ y ∈ W)) :
    labels C.neg C.orbit = labels (B.neg ∩ W) B.orbit := by
  obtain ⟨y₀, hy₀, -⟩ := hC.nontrivial 0 (Nat.zero_le _)
  have hr := fun y => D.range.subset ⟨y, rfl⟩
  have h0 : ∀ j < B.floor (ε y₀), ¬ B.Kept W j := fun j hj hk' => by
    have := B.rank_lt hj hk'
    rw [← D.floor, hy₀] at this; omega
  have key : ∀ i ≤ B.floor (ε y₀), labels (B.negAll ∩ {x | B.floor x = i} ∩ W) B.orbit = labels (B.negAll ∩ {x | B.floor x = 0} ∩ W) B.orbit := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      have hV : IsClopen (W ∩ {x | B.floor x = i}) := hW.inter (hB.isClopen_floor (· = i))
      have h2 := hB.labels_trivial hV fun x hx => not_kept hx.1 (by rw [show B.floor x = i from hx.2]; exact h0 i (by omega))
      rw [← hB.slab_match hs (by have := hB.floor_le (ε y₀); omega), ← ih (by omega), inter_assoc, inter_assoc, inter_comm {x | B.floor x = i} W]
      exact h2.symm
  have h1 : ε '' C.neg = B.negAll ∩ {x | B.floor x = B.floor (ε y₀)} ∩ W := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h2, h3⟩ := hC.mem_neg_iff.1 hz
      refine ⟨⟨(D.negAll z).2 h2, ?_⟩, (hr z).1⟩
      rw [D.floor] at h3
      rcases lt_trichotomy (B.floor (ε z)) (B.floor (ε y₀)) with h4 | h4 | h4
      · exact absurd (hr z).2.2 (h0 _ h4)
      · exact h4
      · have := B.rank_lt h4 (hr y₀).2.2; omega
    · rintro ⟨⟨h2, h3⟩, h4⟩
      obtain ⟨z, rfl⟩ := D.range.superset ⟨h4, hB.floor_le x, show B.Kept W (B.floor x) by rw [show B.floor x = _ from h3]; exact (hr y₀).2.2⟩
      exact ⟨z, hC.mem_neg_iff.2 ⟨(D.negAll z).1 h2, by rw [D.floor, show B.floor (ε z) = _ from h3, ← D.floor, hy₀]⟩, rfl⟩
  rw [← labels_image (g := ε) D.emb.injective.injOn fun y _ => (D.orbit y).symm, h1, key _ le_rfl]
  exact congrArg (fun A => labels A B.orbit) (Set.ext fun x => and_congr_left fun _ => hB.mem_neg_iff.symm)

/-- **The labels of the positive punctures** of the part without its trivial floors. -/
theorem isDrop_labels_pos (D : IsDrop B W B.top C ε) (hB : B.IsBuilding k δ₁) (hC : C.IsBuilding k δ₁) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ₁ o) (hW : IsClopen W) (hs : ∀ x y, B.IsIface x y → (x ∈ W ↔ y ∈ W)) :
    labels C.pos C.orbit = labels (B.pos ∩ W) B.orbit := by
  obtain ⟨y₀, hy₀, -⟩ := hC.nontrivial C.top le_rfl
  have hr := fun y => D.range.subset ⟨y, rfl⟩
  have hle := hB.floor_le (ε y₀)
  have h0 : ∀ j, B.floor (ε y₀) < j → j ≤ B.top → ¬ B.Kept W j := fun j hj hj' hk' => by
    have h1 := B.rank_lt hj (hr y₀).2.2
    have h2 := B.rank_lt (show j < B.top + 1 by omega) hk'
    have := D.top
    rw [← D.floor, hy₀] at h1; omega
  have key : ∀ i, B.floor (ε y₀) + i ≤ B.top → labels (B.posAll ∩ {x | B.floor x = B.floor (ε y₀) + i} ∩ W) B.orbit = labels (B.posAll ∩ {x | B.floor x = B.floor (ε y₀)} ∩ W) B.orbit := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      have hV : IsClopen (W ∩ {x | B.floor x = B.floor (ε y₀) + i + 1}) := hW.inter (hB.isClopen_floor (· = _))
      have h2 := hB.labels_trivial hV fun x hx => not_kept hx.1 (by rw [show B.floor x = _ from hx.2]; exact h0 _ (by omega) (by omega))
      rw [← ih (by omega), hB.slab_match hs (m := B.floor (ε y₀) + i) (by omega), inter_assoc, inter_assoc, inter_comm _ W, inter_comm _ W, ← add_assoc]
      exact h2.symm
  have h1 : ε '' C.pos = B.posAll ∩ {x | B.floor x = B.floor (ε y₀)} ∩ W := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h2, h3⟩ := hC.mem_pos_iff.1 hz
      refine ⟨⟨(D.posAll z).2 h2, ?_⟩, (hr z).1⟩
      rw [← hy₀, D.floor, D.floor] at h3
      rcases lt_trichotomy (B.floor (ε z)) (B.floor (ε y₀)) with h4 | h4 | h4
      · have := B.rank_lt h4 (hr z).2.2; omega
      · exact h4
      · exact absurd (hr z).2.2 (h0 _ h4 (hB.floor_le _))
    · rintro ⟨⟨h2, h3⟩, h4⟩
      obtain ⟨z, rfl⟩ := D.range.superset ⟨h4, hB.floor_le x, show B.Kept W (B.floor x) by rw [show B.floor x = _ from h3]; exact (hr y₀).2.2⟩
      exact ⟨z, hC.mem_pos_iff.2 ⟨(D.posAll z).1 h2, by rw [D.floor, show B.floor (ε z) = _ from h3, ← D.floor, hy₀]⟩, rfl⟩
  have h5 := key (B.top - B.floor (ε y₀)) (by omega)
  rw [show B.floor (ε y₀) + (B.top - B.floor (ε y₀)) = B.top by omega] at h5
  rw [← labels_image (g := ε) D.emb.injective.injOn fun y _ => (D.orbit y).symm, h1, ← h5]
  exact congrArg (fun A => labels A B.orbit) (Set.ext fun x => and_congr_left fun _ => hB.mem_pos_iff.symm)

end Drop

/-! ## 2. The connected parts of a holomorphic building -/

section Parts

variable {J : H.CompatibleJ} {δ : WeightSequence J} {α : Building H 3 (δ.δ 0).δ}

/-- **A part of a holomorphic building without its trivial floors is holomorphic.** -/
theorem PartData.isHolomorphic (P : PartData α) (hα : α.IsHolomorphic) : P.y.IsHolomorphic := fun y hy hn v => by
  obtain ⟨h1, h2⟩ := isDrop_notMem P.drop P.range α.isBuilding hy hn
  rw [isDrop_tmap_eq P.drop α.isBuilding le_rfl h1 h2, isDrop_tmap_eq P.drop α.isBuilding le_rfl h1 h2, P.drop.emb.holo, P.drop.u]
  exact hα _ h1 h2 _

/-- The points of one connected part of the domain are a range of floors. -/
theorem isRange_piece (c : α.dom.PieceIdx) : α.data.IsRange (α.dom.pieceOf ⁻¹' {c}) 0 α.data.top where
  clopen := α.dom.isClopen_piece c
  node x y h hx := (α.dom.pieceOf_eq h.1).symm.trans hx
  floor_ge _ _ := Nat.zero_le _
  floor_le x _ := α.isBuilding.floor_le x
  neg z hz hz' hw := by
    rcases hz' with h | ⟨w, h⟩
    · exact α.isBuilding.floor_neg z h
    · exact absurd ((α.dom.pieceOf_eq h.1).trans hz) (hw w h)
  pos z hz hz' hw := by
    rcases hz' with h | ⟨w, h⟩
    · exact α.isBuilding.floor_pos z h
    · exact absurd ((α.dom.pieceOf_eq h.1).symm.trans hz) (hw w h)

/-- **A connected part of the domain of a holomorphic building** consists of trivial cylinders, or it gives, without its trivial floors, a connected holomorphic building with the invariants of the part. -/
theorem exists_connectedPart (hα : α.IsHolomorphic) (c : α.dom.PieceIdx) (h : ∃ x ∈ α.dom.pieceOf ⁻¹' {c}, ¬ α.data.IsTrivialCyl x) :
    ∃ P : PartData α, P.W = α.dom.pieceOf ⁻¹' {c} ∧ P.y.IsHolomorphic ∧ P.y.type.1.card = 1 ∧
      P.y.inv = (α.data.partInv (α.dom.pieceOf ⁻¹' {c}), labels (α.data.neg ∩ α.dom.pieceOf ⁻¹' {c}) α.data.orbit, labels (α.data.pos ∩ α.dom.pieceOf ⁻¹' {c}) α.data.orbit) := by
  have hR := isRange_piece c
  have hs : ∀ x x', s(x, x') ∈ α.dom.nodes → x ∈ α.dom.pieceOf ⁻¹' {c} → x' ∈ α.dom.pieceOf ⁻¹' {c} := fun x x' h hx => (α.dom.pieceOf_eq h).symm.trans hx
  have hs' : ∀ x x', α.data.IsIface x x' → (x ∈ α.dom.pieceOf ⁻¹' {c} ↔ x' ∈ α.dom.pieceOf ⁻¹' {c}) := fun x x' h => ⟨hs x x' h.1, hs x' x (by rw [Sym2.eq_swap]; exact h.1)⟩
  obtain ⟨y, ε, D⟩ := Building.exists_drop le_rfl (δ.δ 0).pos α hR (fun z z' _ _ h => hα.cylHolomorphic.isOrbitCyl z z' h) h
  let P : PartData α := ⟨_, 0, α.data.top, y, ε, hR, D⟩
  obtain ⟨y₀, -, -⟩ := y.isBuilding.nontrivial 0 (Nat.zero_le _)
  have h1 := y.class_eq y₀ fun x => isDrop_pieceOf_eq D hR α.isBuilding hs (fun x hx x' hx' => Eq.trans hx (Eq.symm hx')) y₀ x
  refine ⟨P, rfl, P.isHolomorphic hα, ?_, Prod.ext (isDrop_partInv_eq D hR α.isBuilding y.isBuilding le_rfl (δ.δ 0).pos) (Prod.ext ?_ ?_)⟩
  · exact (congrArg (fun t => Multiset.card t.1.1) h1).trans (Multiset.card_singleton _)
  · exact isDrop_labels_neg D α.isBuilding y.isBuilding le_rfl (δ.δ 0).pos hR.clopen hs'
  · exact isDrop_labels_pos D α.isBuilding y.isBuilding le_rfl (δ.δ 0).pos hR.clopen hs'

/-- The types which are possible for a connected part of a building of the type `τ`. -/
def partTypes (τ : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)) : Set (Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)) :=
  (fun t : ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H) => (({(2 - (2 - 2 * t.1 - (Multiset.card t.2.2.1 + Multiset.card t.2.2.2 : ℕ)) - Multiset.card t.2.2.1 - Multiset.card t.2.2.2) / 2} : Multiset ℤ), t.2)) ''
    ({g | g ∈ τ.1} ×ˢ Iic τ.2.1 ×ˢ Iic τ.2.2.1 ×ˢ Iic τ.2.2.2)

/-- **Finitely many types** occur for the connected parts of the buildings of a given type. -/
theorem finite_partTypes (τ : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)) : (partTypes τ).Finite := by
  classical
  refine Finite.image _ (Finite.prod ?_ ((finite_Iic _).prod ((finite_Iic _).prod (finite_Iic _))))
  exact τ.1.toFinset.finite_toSet.subset fun g hg => Multiset.mem_toFinset.2 hg

theorem mem_partTypes {c : α.dom.PieceIdx} {y : Building H 3 (δ.δ 0).δ} (h1 : y.type.1.card = 1)
    (h : y.inv = (α.data.partInv (α.dom.pieceOf ⁻¹' {c}), labels (α.data.neg ∩ α.dom.pieceOf ⁻¹' {c}) α.data.orbit, labels (α.data.pos ∩ α.dom.pieceOf ⁻¹' {c}) α.data.orbit)) : y.type ∈ partTypes α.type := by
  have hB := α.isBuilding
  have hle : ∀ {A : Set α.dom.S} (_ : A.Finite) (V : Set α.dom.S), labels (A ∩ V) α.data.orbit ≤ labels A α.data.orbit := fun {A} hA V => by
    have h2 := labels_union (hA.subset inter_subset_left) (hA.subset sdiff_subset) (disjoint_sdiff_inter.symm) α.data.orbit (A := A ∩ V) (A' := A \ V)
    rw [inter_union_sdiff] at h2
    rw [h2]; exact Multiset.le_add_right _ _
  obtain ⟨y₀, -, -⟩ := y.isBuilding.nontrivial 0 (Nat.zero_le _)
  have h3 := congrArg Prod.fst (y.class_eq y₀ fun x => Building.pieceOf_eq_of_isConn (α := y) h1 x y₀)
  rw [h] at h3
  refine ⟨((α.dom.piece c).arithGenus, α.data.partMarks (α.dom.pieceOf ⁻¹' {c}), labels (α.data.neg ∩ α.dom.pieceOf ⁻¹' {c}) α.data.orbit, labels (α.data.pos ∩ α.dom.pieceOf ⁻¹' {c}) α.data.orbit),
    ⟨Building.mem_genera.2 ⟨c, rfl⟩, ?_, hle hB.finite_neg _, hle hB.finite_pos _⟩, h3.trans ?_ |>.symm⟩
  · exact ncard_le_ncard inter_subset_left hB.finite_mark
  · have h4 : ((α.data.neg ∪ α.data.pos) ∩ α.dom.pieceOf ⁻¹' {c}).ncard = Multiset.card (labels (α.data.neg ∩ α.dom.pieceOf ⁻¹' {c}) α.data.orbit) + Multiset.card (labels (α.data.pos ∩ α.dom.pieceOf ⁻¹' {c}) α.data.orbit) := by
      rw [card_labels (hB.finite_neg.subset inter_subset_left), card_labels (hB.finite_pos.subset inter_subset_left), union_inter_distrib_right]
      refine ncard_union_eq (disjoint_left.2 fun x hx hx' => ?_) (hB.finite_neg.subset inter_subset_left) (hB.finite_pos.subset inter_subset_left)
      exact disjoint_left.1 hB.disjoint_punct (Or.inl hx'.1) (Or.inl hx.1)
    have h5 : α.data.partEuler (α.dom.pieceOf ⁻¹' {c}) = _ := congrArg₂ (fun (a : ℤ) (b : ℕ) => a - b) (α.dom.nodalEuler_piece c) h4
    refine Prod.ext ?_ rfl
    change ({(2 - α.data.partEuler _ - _ - _) / 2} : Multiset ℤ) = _
    rw [h5]

end Parts

end SFT
