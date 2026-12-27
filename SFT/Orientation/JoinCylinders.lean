import SFT.Invariance.BlockJoin

/-!
# The trivial cylinders of a joined building

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3.4.

`join v u M` is the building with two floors which has `v` below and `u` above, joined at the punctures of the partial matching `M`, and with trivial cylinders at the other punctures. Let `v` and `u` have no trivial cylinders.

* **`Building.join_cyl_cases`**: a trivial cylinder of `join v u M` is an added one. Either it lies on the lower floor, and at the interface it meets a negative puncture of `u` which is not matched by `M`; or it lies on the upper floor, and at the interface it meets a positive puncture of `v` which is not matched by `M`;
* **`Building.join_not_both_cyl`**: at an interface of `join v u M` there are never trivial cylinders on both sides.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

open CylEnd NodedSurface

namespace Building

variable {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) (M : PMatching v u)

/-- The interfaces of `join v u M`: the pairs of the completed matching. -/
theorem isIface_join {z z' : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S} (h : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsIface z z') :
    ∃ x, z = (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).low x.1 ∧ z' = (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).upp ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e x).1 := by
  set N := coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
  have f1 : ∀ x, (plus M.lowP le_rfl (δ.δ 0).pos hv).data.floor x = 0 := fun x => Nat.le_zero.1 ((Building.isBuilding _).floor_le x)
  have f2 : ∀ x, (plus M.uppP le_rfl (δ.δ 0).pos hu).data.floor x = 0 := fun x => Nat.le_zero.1 ((Building.isBuilding _).floor_le x)
  have h2 : N.data.floor z' = N.data.floor z + 1 := h.2
  rcases N.cases z with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases N.cases z' with ⟨x', rfl⟩ | ⟨x', rfl⟩
  · rw [N.floor_low, N.floor_low, f1, f1] at h2; omega
  · obtain ⟨y, rfl, rfl⟩ := node_cross (N := N) h.1
    exact ⟨y, rfl, rfl⟩
  · rw [N.floor_low, N.floor_upp, f1, f2] at h2; omega
  · rw [N.floor_upp, N.floor_upp, f2, f2] at h2; omega

include nv in
theorem not_isTrivialCyl_joinLow (y : v.dom.S) : ¬ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsTrivialCyl (joinLow hv hu M y) := fun h =>
  nv y (((agree_joinLow hv hu M).isTrivialCyl_iff (Building.isBuilding _).floor_node y).2 h)

include nu in
theorem not_isTrivialCyl_joinUpp (y : u.dom.S) : ¬ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsTrivialCyl (joinUpp hv hu M y) := fun h =>
  nu y (((agree_joinUpp hv hu M).isTrivialCyl_iff (Building.isBuilding _).floor_node y).2 h)

include nv nu in
/-- **At an interface of `join v u M` there are never trivial cylinders on both sides.** -/
theorem join_not_both_cyl {z z' : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S} (h : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsIface z z') :
    ¬ ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsTrivialCyl z ∧ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsTrivialCyl z') := by
  rintro ⟨h1, h2⟩
  have hM := isCore_coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
  obtain ⟨x, rfl, rfl⟩ := isIface_join hv hu M h
  rcases pos_cases x with ⟨y, rfl⟩ | ⟨s, rfl⟩
  · exact not_isTrivialCyl_joinLow hv hu nv M y.1 h1
  · obtain ⟨y, hy⟩ := hM.e_cyl s
    rw [hy] at h2
    exact not_isTrivialCyl_joinUpp hv hu nu M y.1 h2

include nv nu in
/-- **The trivial cylinders of `join v u M` are the added ones.** A trivial cylinder on the lower floor meets at the interface a negative puncture of `u` which `M` does not match; a trivial cylinder on the upper floor meets a positive puncture of `v` which `M` does not match. -/
theorem join_cyl_cases {x : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S} (hx : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsTrivialCyl x) :
    ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.floor x = 0 ∧ ∃ z ∈ connectedComponent x, ∃ y : u.data.neg, y ∉ range M.e ∧ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsIface z (joinUpp hv hu M y.1)) ∨
    ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.floor x = 1 ∧ ∃ z ∈ connectedComponent x, ∃ y : v.data.pos, y ∉ M.dom ∧ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsIface (joinLow hv hu M y.1) z) := by
  have hM := isCore_coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
  have i1 : ∀ y y', (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e y = y' → (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsIface ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).low y.1) ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).upp y'.1) := by
    rintro y y' rfl
    exact (Matching.isIface_cross _ _ _).2 ⟨y, rfl, rfl⟩
  have hsp : ∀ a b : CylEnd.Sp.S, a ∈ connectedComponent b := fun a b => by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial
  rcases (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cases x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
  · exact (not_isTrivialCyl_joinLow hv hu nv M y hx).elim
  · obtain ⟨y', hy'⟩ := hM.e_cyl s
    refine Or.inl ⟨Nat.le_zero.1 ((Building.isBuilding _).floor_le (cyl M.lowP le_rfl (δ.δ 0).pos hv s y)), _, ?_, y', ?_, i1 _ _ hy'⟩
    · exact (agree_lowCyl (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) s).emb.continuous.image_connectedComponent_subset y (mem_image_of_mem _ (hsp p0 y))
    · rintro ⟨z, rfl⟩
      exact oldP_ne ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e.injective ((hM.e_old z).trans hy'.symm))
  · exact (not_isTrivialCyl_joinUpp hv hu nu M y hx).elim
  · obtain ⟨z, hz⟩ := hM.exists_oldP s
    refine Or.inr ⟨congrArg (· + 1) (Nat.le_zero.1 ((Building.isBuilding _).floor_le (cyl M.uppP le_rfl (δ.δ 0).pos hu s y))), _, ?_, z, fun hd => ?_, i1 _ _ hz⟩
    · exact (agree_uppCyl (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) s).emb.continuous.image_connectedComponent_subset y (mem_image_of_mem _ (hsp pI y))
    · exact oldN_ne ((hM.e_old ⟨z, hd⟩).symm.trans hz)

end Building

end SFT
