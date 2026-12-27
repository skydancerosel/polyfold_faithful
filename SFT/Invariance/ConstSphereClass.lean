import SFT.Invariance.MarkedSphere
import SFT.Invariance.ConstSphereFamily

/-!
# The solutions with the invariant of the constant sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4: the constant spheres with three marked points.

* **`Building.solutionSet_sphereInv`**: the solutions of `∂̄_J̃ = 0` with the invariant `sphereInv` are the classes of the constant spheres.
* **`Building.sphereHomeomorph`**: with the value they are the space `Q`.
-/

set_option autoImplicit false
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
  {P : Set S2} (hP : P.ncard = 3)

variable (J δ) in
/-- The solutions of `∂̄_J̃ = 0` with the invariant `sphereInv`. -/
def sphereSolutions : Set (BldSpace δ) :=
  {z | z ∈ (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).solutionSet ∧ ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z ∧ α.inv = sphereInv}

/-- **The solutions with the invariant of the constant sphere** are the classes of the constant spheres. -/
theorem solutionSet_sphereInv : sphereSolutions J δ = range (constClass δ hP) := by
  have key : ∀ (α : Building H 3 (δ.δ 0).δ), buildingClass δ α ∈ (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).solutionSet ↔ α.IsHolomorphic := fun α =>
    mem_solutionSet_dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions (α, none)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨hz, α, rfl, hi⟩
    obtain ⟨x, -⟩ := exists_sphere_of_inv hi le_rfl (δ.δ 0).pos
    obtain ⟨f⟩ := ((key α).1 hz).exists_iso_constSphere hi hP x
    exact ⟨_, (buildingClass_eq_iff none).2 ⟨f.symm⟩⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨(key _).2 (isHolomorphic_constSphere q hP δ), _, rfl, inv_constSphere q hP⟩

/-- **The space of these solutions is `Q`**, by the value. -/
def sphereHomeomorph : Q ≃ₜ sphereSolutions J δ :=
  (isClosedEmbedding_constClass (δ := δ) hP).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (solutionSet_sphereInv hP).symm)

theorem sphereHomeomorph_apply (q : Q) : (sphereHomeomorph (δ := δ) hP q : BldSpace δ) = constClass δ hP q := rfl

end Building

end SFT
