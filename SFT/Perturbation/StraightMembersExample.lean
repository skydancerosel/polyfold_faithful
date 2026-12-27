import SFT.Perturbation.StraightMembers
import SFT.Building.PlaneExample

/-!
# An example for the straightened members

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12.

**`exists_hasStraightMembers_plane`**: at the plane in the symplectization of the ellipsoid, which has one positive puncture, there are a chart and a field of discs which satisfy all hypotheses of `HasStraightMembers`; so the straightened members exist there.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT.Perturbation

open SFT BuildingDisks NodedSurface ChartData

open Ellipsoid in
/-- **An example with a free puncture**: the plane over the ellipsoid `S³` with an irrational parameter. -/
theorem exists_hasStraightMembers_plane {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (X : ChartData δ) (V : Set (Building (ellSH hb) 3 (δ.δ 0).δ)) (d : DiscFam δ), IsDiscField V d ∧ X.glued X.center X.center_mem ∈ V ∧ (X.glued X.center X.center_mem).IsPlain ∧
      (X.B.neg ∪ X.B.pos).Nonempty ∧ HasStraightMembers X d := by
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb hirr)
  let α : Building (ellSH hb) 3 (δ.δ 0).δ := ⟨spheres Unit, planeData hb, isBuilding_plane hb le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt⟩
  obtain ⟨X, hX, ⟨Φ⟩⟩ := exists_center α
  obtain ⟨d, hd⟩ := exists_isDiscField_members hX
  have hα : α.IsPlain := ⟨rfl, not_isTrivialCyl_plane hb⟩
  obtain ⟨Ψ, -⟩ := X.exists_isoCenter
  have hpos : α.data.pos.Nonempty := singleton_nonempty _
  refine ⟨δ, X, members X, d, hd, glued_mem_members X.center_mem, hα.iso Φ, ?_, hasStraightMembers X d⟩
  obtain ⟨x, hx⟩ := hpos
  have h1 : (Φ.trans Ψ.symm).φ.φ x ∈ X.B.pos := ((Φ.trans Ψ.symm).mem_pos x).2 hx
  exact ⟨_, Or.inr h1⟩

end SFT.Perturbation
