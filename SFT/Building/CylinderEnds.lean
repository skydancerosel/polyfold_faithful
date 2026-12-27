import SFT.Building.DropCylinderChain
import SFT.Building.JoinCount

/-!
# The two ends of a trivial cylinder in a building with two floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3.4.

In a building with two floors exactly one end of every trivial cylinder lies at the interface; the other end is a free end of the building.

* **`BuildingData.IsTrivialCyl.ends_of_top_one`**: on the lower floor the positive puncture lies at the interface, and the negative puncture is a negative end of the building; on the upper floor the negative puncture lies at the interface, and the positive puncture is a positive end;
* `Building.join_cyl_ends`: the case of a joined building `join M`, for every partial matching `M`, also for the empty one.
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

namespace BuildingData

variable {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- **Exactly one end of a trivial cylinder lies at the interface**, in a building with two floors. The punctures of the cylinder are `z` (positive) and `z'` (negative), and there are no others. On the lower floor `z` belongs to an interface pair and `z'` is a free end; on the upper floor `z` is a free end and `z'` belongs to an interface pair. -/
theorem IsTrivialCyl.ends_of_top_one (hB : B.IsBuilding k δ) (ht : B.top = 1) {x : X.S} (hx : B.IsTrivialCyl x) :
    ∃ z ∈ connectedComponent x, ∃ z' ∈ connectedComponent x, z ≠ z' ∧ (∀ w ∈ B.punct, w ∈ connectedComponent x → w = z ∨ w = z') ∧
      ((B.floor x = 0 ∧ (∃ w, B.IsIface z w) ∧ z ∉ B.pos ∧ z' ∈ B.neg ∧ ∀ w, ¬ B.IsIface w z') ∨
        (B.floor x = 1 ∧ z ∈ B.pos ∧ (∀ w, ¬ B.IsIface z w) ∧ (∃ w, B.IsIface w z') ∧ z' ∉ B.neg)) := by
  obtain ⟨z, hz, z', hz', hc, hc', hne, -, u1, u2⟩ := IsTrivialCyl.exists_punct hB hx
  have f1 := hB.floor_component hc
  have f2 := hB.floor_component hc'
  have hle := hB.floor_le x
  have hz : z ∈ B.pos ∨ ∃ w, B.IsIface z w := hz
  have hz' : z' ∈ B.neg ∨ ∃ w, B.IsIface w z' := hz'
  refine ⟨z, hc, z', hc', hne, fun w hw hw' => hw.imp (fun h => u1 w h hw') fun h => u2 w h hw', ?_⟩
  have h01 : B.floor x = 0 ∨ B.floor x = 1 := by omega
  rcases h01 with h | h
  · have n1 : z ∉ B.pos := fun hp => by have := hB.floor_pos z hp; omega
    have n2 : ∀ w, ¬ B.IsIface w z' := fun w hw => by have := hw.2; omega
    exact Or.inl ⟨h, hz.resolve_left n1, n1, hz'.resolve_right fun ⟨w, hw⟩ => n2 w hw, n2⟩
  · have n1 : ∀ w, ¬ B.IsIface z w := fun w hw => by
      have h1 := hw.2
      have h2 := hB.floor_le w
      omega
    have n2 : z' ∉ B.neg := fun hp => by have := hB.floor_neg z' hp; omega
    exact Or.inr ⟨h, hz.resolve_right fun ⟨w, hw⟩ => n1 w hw, n1, hz'.resolve_left n2, n2⟩

end BuildingData

namespace Building

variable [T2Space Q] {k : ℕ} {δ : OrbitsStar H → ℝ} {v u : Building H k δ} (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) (hv : v.data.top = 0) (hu : u.data.top = 0)

/-- **Every trivial cylinder of `join M` has exactly one end at the interface**, for every partial matching `M`, also for `M = ∅`; its other end is a free end of `join M`. -/
theorem join_cyl_ends (M : PMatching v u) {x : (join hk hδ hδ' hv hu M).dom.S} (hx : (join hk hδ hδ' hv hu M).data.IsTrivialCyl x) :
    ∃ z ∈ connectedComponent x, ∃ z' ∈ connectedComponent x, z ≠ z' ∧ (∀ w ∈ (join hk hδ hδ' hv hu M).data.punct, w ∈ connectedComponent x → w = z ∨ w = z') ∧
      (((join hk hδ hδ' hv hu M).data.floor x = 0 ∧ (∃ w, (join hk hδ hδ' hv hu M).data.IsIface z w) ∧ z ∉ (join hk hδ hδ' hv hu M).data.pos ∧ z' ∈ (join hk hδ hδ' hv hu M).data.neg ∧ ∀ w, ¬ (join hk hδ hδ' hv hu M).data.IsIface w z') ∨
        ((join hk hδ hδ' hv hu M).data.floor x = 1 ∧ z ∈ (join hk hδ hδ' hv hu M).data.pos ∧ (∀ w, ¬ (join hk hδ hδ' hv hu M).data.IsIface z w) ∧ (∃ w, (join hk hδ hδ' hv hu M).data.IsIface w z') ∧ z' ∉ (join hk hδ hδ' hv hu M).data.neg)) :=
  BuildingData.IsTrivialCyl.ends_of_top_one (join hk hδ hδ' hv hu M).isBuilding (top_join hk hδ hδ' hv hu M) hx

end Building

end SFT
