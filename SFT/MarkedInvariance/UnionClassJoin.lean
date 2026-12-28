import SFT.MarkedInvariance.UnionClassFormula
import SFT.MarkedInvariance.ConstantSpheres

/-!
# The class of a building and the classes of its parts

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

A building `b ⊔ c` with one floor, with a marked sphere `c`, and a component `b_i` beside the sphere.

* `Building.IsUnion.genera_eq`: the genera of a disjoint union are those of the two parts together.
* **`Building.cls_eq_join`**: the class of `b ⊔ c` is the union of the classes of `b_i ⊔ c` and `(b ∖ b_i) ⊔ c`, in the sense of `BClass.join`.
* `Building.partsOff_comp_cls`: the class of `b_i ⊔ c` has one component beside the sphere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

/-- The values of a function on a disjoint union of two finite types. -/
theorem map_univ_sumEquiv {X Y Z G : Type*} [Fintype X] [Fintype Y] [Fintype Z] (e : X ⊕ Y ≃ Z) {f : Z → G} {g : X → G} {h : Y → G} (hg : ∀ x, f (e (Sum.inl x)) = g x) (hh : ∀ y, f (e (Sum.inr y)) = h y) :
    (Finset.univ : Finset Z).val.map f = (Finset.univ : Finset X).val.map g + (Finset.univ : Finset Y).val.map h := by
  rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map, ← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  exact congrArg₂ (· + ·) (Multiset.map_congr rfl fun x _ => hg x) (Multiset.map_congr rfl fun y _ => hh y)

namespace Building

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- The genus of a connected surface with the invariant `t`. -/
def connGenus (t : Invariants H) : ℤ := (2 - t.1.2.1 - Multiset.card t.2.1 - Multiset.card t.2.2) / 2

theorem arithGenus_piece (α : Building H 3 (δ.δ 0).δ) (c : α.dom.PieceIdx) : (α.dom.piece c).arithGenus = connGenus (α.connInv c) := by
  have hB := α.isBuilding
  have h4 : ((α.data.neg ∪ α.data.pos) ∩ α.dom.pieceOf ⁻¹' {c}).ncard = Multiset.card (labels (α.data.neg ∩ α.dom.pieceOf ⁻¹' {c}) α.data.orbit) + Multiset.card (labels (α.data.pos ∩ α.dom.pieceOf ⁻¹' {c}) α.data.orbit) := by
    rw [card_labels (hB.finite_neg.subset inter_subset_left), card_labels (hB.finite_pos.subset inter_subset_left), union_inter_distrib_right]
    refine ncard_union_eq (disjoint_left.2 fun x hx hx' => ?_) (hB.finite_neg.subset inter_subset_left) (hB.finite_pos.subset inter_subset_left)
    exact disjoint_left.1 hB.disjoint_punct (Or.inl hx'.1) (Or.inl hx.1)
  have h5 : α.data.partEuler (α.dom.pieceOf ⁻¹' {c}) = _ := congrArg₂ (fun (a : ℤ) (b : ℕ) => a - b) (α.dom.nodalEuler_piece c) h4
  change _ = (2 - α.data.partEuler (α.dom.pieceOf ⁻¹' {c}) - (Multiset.card (labels (α.data.neg ∩ α.dom.pieceOf ⁻¹' {c}) α.data.orbit) : ℤ) - (Multiset.card (labels (α.data.pos ∩ α.dom.pieceOf ⁻¹' {c}) α.data.orbit) : ℤ)) / 2
  rw [h5]; push_cast; omega

variable {α a b : Building H 3 (δ.δ 0).δ}

/-- **The genera of a disjoint union** are those of the two parts together. -/
theorem IsUnion.genera_eq {ι : a.dom.S → α.dom.S} {κ : b.dom.S → α.dom.S} (hU : IsUnion α a b ι κ) : α.cls.1.1 = a.cls.1.1 + b.cls.1.1 := by
  let _ := Fintype.ofFinite α.dom.PieceIdx
  let _ := Fintype.ofFinite a.dom.PieceIdx
  let _ := Fintype.ofFinite b.dom.PieceIdx
  choose p hp using fun j => a.exists_pieceOf j
  choose q hq using fun j => b.exists_pieceOf j
  have hbij : Bijective (Sum.elim (fun j => α.dom.pieceOf (ι (p j))) fun j => α.dom.pieceOf (κ (q j))) := by
    refine ⟨?_, fun j => ?_⟩
    · rintro (j | j) (j' | j') h1
      · have h2 := (pieceOf_agree_iff hU.left hU.top _ _).1 h1
        rw [hp, hp] at h2; rw [h2]
      · exact (disjoint_left.1 hU.disj (mem_range_of_pieceOf hU.left hU.top h1) ⟨_, rfl⟩ : False).elim
      · exact (disjoint_left.1 hU.disj ⟨_, rfl⟩ (mem_range_of_pieceOf hU.right hU.top h1) : False).elim
      · have h2 := (pieceOf_agree_iff hU.right hU.top _ _).1 h1
        rw [hq, hq] at h2; rw [h2]
    · obtain ⟨x, rfl⟩ := α.exists_pieceOf j
      rcases hU.cover.superset (mem_univ x) with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · exact ⟨Sum.inl (a.dom.pieceOf z), (pieceOf_agree_iff hU.left hU.top _ _).2 (hp _)⟩
      · exact ⟨Sum.inr (b.dom.pieceOf z), (pieceOf_agree_iff hU.right hU.top _ _).2 (hq _)⟩
  refine map_univ_sumEquiv (Equiv.ofBijective _ hbij) (fun j => ?_) fun j => ?_
  · rw [arithGenus_piece, arithGenus_piece]
    refine congrArg connGenus ((connInv_agree hU.left hU.top (p j)).trans ?_)
    rw [hp]
  · rw [arithGenus_piece, arithGenus_piece]
    refine congrArg connGenus ((connInv_agree hU.right hU.top (q j)).trans ?_)
    rw [hq]

variable {β : Building H 3 (δ.δ 0).δ} (h : β.IsMarked) (ht : β.data.top = 0) (i : β.dom.PieceIdx) (hi : i ≠ sphereIdx h)

/-- The marked sphere alone has the class of a constant sphere. -/
theorem cls_sph : (sph h ht).cls = sphereCls H := by
  refine BClass.eq_of_inv ?_ isConn_sphereCls ?_
  · exact (card_type_eq _).trans (card_pieces_own h ht _)
  · rw [inv_cls, inv_sph]; simp [sphereCls, BClass.inv, sphereInv]

/-- **The class of a building is the union of the classes of its parts** `b_i ⊔ c` and `(b ∖ b_i) ⊔ c`. -/
theorem cls_eq_join : β.cls = BClass.join (comp h ht i).cls (rest h ht i hi).cls := by
  have h1 := inv_comp_add_rest h ht i hi
  rw [← inv_cls, ← inv_cls, ← inv_cls] at h1
  have e1 : (comp h ht i).cls.1.2.1 + (rest h ht i hi).cls.1.2.1 = β.cls.1.2.1 + 3 := congrArg (fun t : Invariants H => t.1.2.2) h1
  have e2 : (comp h ht i).cls.2 + (rest h ht i hi).cls.2 = β.cls.2 := (congrArg (fun t : Invariants H => t.1.1) h1).trans (add_zero _)
  have e3 : (comp h ht i).cls.1.2.2.1 + (rest h ht i hi).cls.1.2.2.1 = β.cls.1.2.2.1 := (congrArg (fun t : Invariants H => t.2.1) h1).trans (add_zero _)
  have e4 : (comp h ht i).cls.1.2.2.2 + (rest h ht i hi).cls.1.2.2.2 = β.cls.1.2.2.2 := (congrArg (fun t : Invariants H => t.2.2) h1).trans (add_zero _)
  obtain ⟨ι, κ, hU, -⟩ := exists_isUnion_comp h ht i hi
  have e5 : (comp h ht i).cls.1.1 = (own h ht i).cls.1.1 + {0} := hU.genera_eq.trans (congrArg (fun c : BClass H => (own h ht i).cls.1.1 + c.1.1) (cls_sph h ht))
  have e6 : β.cls.1.1 = (own h ht i).cls.1.1 + (rest h ht i hi).cls.1.1 := (isUnion_rest h ht i hi).genera_eq
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) e2.symm
  · change β.cls.1.1 = ((comp h ht i).cls.1.1 + (rest h ht i hi).cls.1.1).erase 0
    rw [e5, e6, add_right_comm, add_comm _ ({0} : Multiset ℤ), Multiset.singleton_add, Multiset.erase_cons_head]
  · change β.cls.1.2.1 = (comp h ht i).cls.1.2.1 + (rest h ht i hi).cls.1.2.1 - 3
    omega
  · exact e3.symm.trans (add_comm _ _)
  · exact e4.symm.trans (add_comm _ _)

include hi in
/-- The class of `b_i ⊔ c` has one component beside the sphere. -/
theorem partsOff_comp_cls : (comp h ht i).cls.partsOff = 1 := by
  have h1 := numParts_comp h ht i hi
  change (comp h ht i).cls.numParts - 1 = 1
  rw [h1]

end Building

end SFT
