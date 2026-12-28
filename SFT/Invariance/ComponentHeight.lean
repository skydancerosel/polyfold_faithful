import SFT.Invariance.SphereParts
import SFT.Perturbation.PieceLimitsTrivial

/-!
# The height of a component of a block

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; the blocks are `b ⊔ c` with a constant sphere `c` with three marked points, as in `SFT/Invariance/SphereParts.lean`.

* `Building.IsMarked.inv_comp`: the invariant of `b_i ⊔ c` is the sum of those of `b_i` and `c`.
* `Building.connInv_ne_zero`: the invariant of a component which is not a trivial cylinder is not `0`, by the stability.
* **`Building.IsMarked.maxHeight_connInv_ne_zero`**: if `b_i ⊔ c` has the invariant of the marked sphere alone or of a holomorphic building with the marked sphere, then the largest height for the invariant of `b_i` is not `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

namespace Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}
  {α : Building H 3 (δ.δ 0).δ}

/-- The invariant of a connected part, for a building with one floor. -/
theorem connInv_eq_slab (ht : α.data.top = 0) (i : α.dom.PieceIdx) : α.connInv i = α.data.slab (α.connSet i) 0 0 := by
  have hf : ∀ y, α.data.floor y = 0 := fun y => Nat.le_zero.1 ((α.isBuilding.floor_le y).trans ht.le)
  have h1 : α.data.negAll ∩ {x | α.data.floor x = 0} = α.data.neg := by ext x; exact α.isBuilding.mem_neg_iff.symm
  have h2 : α.data.posAll ∩ {x | α.data.floor x = 0} = α.data.pos := by ext x; rw [α.isBuilding.mem_pos_iff, ht]; rfl
  rw [connInv, BuildingData.slab, h1, h2]

/-- **The invariant of `b_i ⊔ c`** is the sum of those of `b_i` and of the marked sphere. -/
theorem IsMarked.inv_comp (h : α.IsMarked) (ht : α.data.top = 0) {i : α.dom.PieceIdx} (hi : i ≠ sphereIdx h) : (comp h ht i).inv = α.connInv i + sphereInv := by
  refine (BuildingData.inv_restrict (isPart_withSphere h ht i) le_rfl (δ.δ 0).pos).trans ?_
  have hd : Disjoint (α.connSet i) (α.connSet (sphereIdx h)) := disjoint_left.2 fun x h1 h2 => hi ((show α.dom.pieceOf x = i from h1).symm.trans h2)
  rw [withSphere, α.isBuilding.slab_union le_rfl (δ.δ 0).pos (α.isClopen_connSet i) (α.isClopen_connSet _) hd, ← connInv_eq_slab ht, ← connInv_eq_slab ht, connInv_sphereIdx]

/-- **The invariant of a connected part is not `0`** if the part does not consist of trivial cylinders. A torus without marked points on which `ω` has the integral `0` would have the invariant `0`; it is not stable. -/
theorem connInv_ne_zero {i : α.dom.PieceIdx} {x : α.dom.S} (hx : α.dom.pieceOf x = i) (ht : ¬ α.data.IsTrivialCyl x) : α.connInv i ≠ 0 := fun h =>
  ht ((α.isBuilding.trivial_iff le_rfl (δ.δ 0).pos (α.isClopen_connSet i)).2 (congrArg Prod.fst h) x hx)

/-- **The height of a connected part.** Let `α = b₁ ⊔ … ⊔ b_k ⊔ c` be a building with one floor and a marked sphere. If the invariant of `b_i ⊔ c` is that of the marked sphere alone, or that of a holomorphic building and the marked sphere, then the largest height for the invariant of `b_i` is not `0`. -/
theorem IsMarked.maxHeight_connInv_ne_zero (h : α.IsMarked) (ht : α.data.top = 0) {i : α.dom.PieceIdx} (hi : i ≠ sphereIdx h) (hs : (comp h ht i).inv = sphereInv ∨ ∃ t, maxHeight δ t ≠ 0 ∧ (comp h ht i).inv = t + sphereInv) : maxHeight δ (α.connInv i) ≠ 0 := by
  rw [h.inv_comp ht hi] at hs
  rcases hs with hs | ⟨t, h1, h2⟩
  · obtain ⟨x, hx⟩ := α.exists_pieceOf i
    exact absurd (add_right_cancel (hs.trans (zero_add _).symm)) (connInv_ne_zero hx (h.not_isTrivialCyl le_rfl (δ.δ 0).pos ht x))
  · rwa [add_right_cancel h2]

end Building

end SFT
