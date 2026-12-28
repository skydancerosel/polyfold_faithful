import SFT.Perturbation.InductionAssembly
import SFT.Invariance.MarkedPerturbation
import SFT.Invariance.MarkedStepLaws

/-!
# The data of a perturbation for the buildings with a marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* `Building.SphereZero e`: the form `e` is `0` on the components of the marked points of the sphere.
* **`MarkedData R 𝒟₀ 𝒟₁ 𝒟`**: data `𝒟` for the keys `Position × BClass H`, which are `𝒟₀` on the keys below and `𝒟₁` on the keys above the block, and which do not perturb on the marked sphere.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- **The form `e` is `0` on the components of the marked points of the sphere.** In a building with a marked sphere these are the points of the marked sphere (`Building.IsMarked.exists_sphere`). -/
def Building.SphereZero {α : Building H 3 (δ.δ 0).δ} (e : α.Forms) : Prop := ∀ x ∈ α.data.sphereMark, ∀ y ∈ connectedComponent x, ∀ v, e.eval y v = 0

/-- **The data of a perturbation for the buildings with a marked sphere** between two families of data `𝒟₀`, `𝒟₁`. -/
structure MarkedData (R : CRRep δ) (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (𝒟 : Position × BClass H → ClassData δ) : Prop where
  data : letI := markedDataKeys δ; PerturbationData R 𝒟
  below : ∀ b, 𝒟 (.below, b) = 𝒟₀ b
  above : ∀ b, 𝒟 (.above, b) = 𝒟₁ b
  /-- there is no perturbation on the marked sphere -/
  vanish : ∀ (b : BClass H) (α : Building H 3 (δ.δ 0).δ), buildingClass δ α ∈ (𝒟 (.block, b)).Up → ∀ e : α.Forms, 0 < (𝒟 (.block, b)).Λ (formClass α e) → SphereZero e

end SFT
