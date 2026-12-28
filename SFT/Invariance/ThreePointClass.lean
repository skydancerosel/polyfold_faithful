import SFT.Building.UnstableArea
import SFT.Invariance.ThreePointChart

/-!
# Holomorphic buildings of small area with three ends

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3.

* **`UnstableAreaGE.isThreePointSphere`**: a connected holomorphic building of area `< C` with `-χ + #(marked points) = 1` and three free ends and marked points is a sphere with three special points, without nodes, if the unstable components of holomorphic buildings which are not trivial cylinders have area `≥ C`. For area `≥ C` a sphere with one end or a closed torus may be a component of such a building.
* `UnstableAreaGE.top_eq_zero`: it has one floor.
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

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  [T2Space Q] [CompactSpace Q] {δ : WeightSequence J} {C : ℝ} {α : Building H 3 (δ.δ 0).δ}

/-- A holomorphic building of area `< C` with `-χ + #(marked points) ≤ 1` has one floor. -/
theorem UnstableAreaGE.top_eq_zero (h : UnstableAreaGE δ C) (hα : α.IsHolomorphic) (hA : α.inv.1.1 < C) (hν : -α.inv.1.2.1 + (α.inv.1.2.2 : ℕ) ≤ 1) : α.data.top = 0 := by
  have := h.top_le hα hA
  omega

/-- **A connected holomorphic building of small area with three ends is a sphere with three special points.** -/
theorem UnstableAreaGE.isThreePointSphere (h : UnstableAreaGE δ C) (hα : α.IsHolomorphic) (hA : α.inv.1.1 < C) (hν : -α.inv.1.2.1 + (α.inv.1.2.2 : ℕ) = 1) (hc : α.cls.IsConn)
    (h3 : α.data.neg.ncard + α.data.mark.ncard + α.data.pos.ncard = 3) : α.IsThreePointSphere := by
  classical
  have hB := α.isBuilding
  have ht := h.top_eq_zero hα hA hν.le
  have : Finite (ConnectedComponents α.dom.S) := finite_components
  let _ := Fintype.ofFinite (ConnectedComponents α.dom.S)
  obtain ⟨x₀, -, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
  -- each component contributes at least one
  have h1 : ∀ x : α.dom.S, 1 ≤ α.data.stabNumber x := fun x => (h.stabNumber_nonneg hα ((α.area_le_inv x).trans_lt hA)).2 (not_isTrivialCyl_of_isConn hc ht x)
  have h2 := α.neg_euler_add_marks
  rw [hν] at h2
  have h4 : Fintype.card (ConnectedComponents α.dom.S) ≤ 1 := by
    have h5 : (∑ _c : ConnectedComponents α.dom.S, (1 : ℤ)) ≤ 1 := (Finset.sum_le_sum fun c _ => h1 (c.out : α.dom.S)).trans h2.ge
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h5
    exact_mod_cast h5
  have h6 : Subsingleton (ConnectedComponents α.dom.S) := Fintype.card_le_one_iff_subsingleton.1 h4
  have hconn : ConnectedSpace α.dom.S := by
    have : Nonempty α.dom.S := ⟨x₀⟩
    refine connectedSpace_iff_connectedComponent.2 ⟨x₀, eq_univ_of_forall fun y => ?_⟩
    exact ConnectedComponents.coe_eq_coe'.1 (Subsingleton.elim (ConnectedComponents.mk y) (ConnectedComponents.mk x₀))
  have hu : ∀ x : α.dom.S, connectedComponent x = univ := fun x => PreconnectedSpace.connectedComponent_eq_univ x
  have d1 : Disjoint α.data.neg α.data.mark := hB.neg_mark
  have d2 : Disjoint (α.data.neg ∪ α.data.mark) α.data.pos := disjoint_union_left.2 ⟨hB.neg_pos, hB.mark_pos⟩
  have h7 : α.data.special.ncard = 3 + α.dom.nodalPts.ncard := by
    rw [BuildingData.special, ncard_union_eq hB.free_nodal ((hB.finite_neg.union hB.finite_mark).union hB.finite_pos) α.dom.finite_nodalPts, ncard_union_eq d2 (hB.finite_neg.union hB.finite_mark) hB.finite_pos, ncard_union_eq d1 hB.finite_neg hB.finite_mark, h3]
  have h8 : α.data.stabNumber x₀ = 1 := by
    refine le_antisymm ?_ (h1 x₀)
    refine le_trans ?_ h2.ge
    rw [← Finset.sum_subset (Finset.subset_univ {ConnectedComponents.mk x₀}) fun c _ hc => absurd (Finset.mem_singleton.2 (Subsingleton.elim c _)) hc, Finset.sum_singleton, BuildingData.stabNumber, BuildingData.stabNumber, hu, hu, compWeight_of_mem (x := x₀) (y := (ConnectedComponents.mk x₀).out) (by rw [hu]; exact mem_univ _)]
  have h9 := NodedSurface.compWeight_le_one (X := α.dom) x₀
  rw [BuildingData.stabNumber, hu, inter_univ, h7] at h8
  push_cast at h8
  have h10 : α.dom.nodalPts.ncard = 0 := by omega
  have h11 : α.dom.nodalPts = ∅ := (ncard_eq_zero α.dom.finite_nodalPts).1 h10
  refine ⟨hconn, eq_empty_of_forall_notMem fun p hp => ?_, ?_, by rw [h7, h10], h3⟩
  · induction p with | _ x y => exact notMem_empty x (h11 ▸ (⟨_, hp, Sym2.mem_mk_left x y⟩ : x ∈ α.dom.nodalPts))
  · have e : α.inv.1.2.1 = α.dom.nodalEuler univ - (((α.data.neg ∪ α.data.pos) ∩ univ).ncard : ℕ) := rfl
    have e2 : (α.inv.1.2.2 : ℕ) = α.data.mark.ncard := congrArg ncard (inter_univ _)
    rw [inter_univ, ncard_union_eq hB.neg_pos hB.finite_neg hB.finite_pos] at e
    rw [e, e2] at hν
    push_cast at hν
    omega

end SFT
