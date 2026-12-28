import SFT.MarkedInvariance.FormSplitUnion
import SFT.MarkedInvariance.UnionNearby

/-!
# The form `τ ∧ Ω_w` near a union, for the perturbations of the blocks

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.7, 2.3 and 2.4.

* `UnionPerturbation.hasUnionKernels`: the statement `HasUnionKernels` on the operators at the parts of a union.
* **`UnionPerturbation.hasFormSplit`**: `HasFormSplit` for a perturbation which is a product over the parts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ}

/-- **Near a union the maps to the parts take the kernels into kernels.** -/
theorem UnionPerturbation.hasUnionKernels (hP : UnionPerturbation 𝒰 Λ) (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : 𝒰 ⊆ markedSet δ) : HasUnionKernels R 𝒰 Λ :=
  fun _ _ _ _ _ sα _ f => (f.eventually_kernels h hP hR hn (fun _ hγ => mem_markedSet.1 (hs hγ.1))).mono fun _ ha hsol =>
    ⟨fun i => (ha hsol).1 i.castSucc, fun y hy L hL i => (ha hsol).2 y hy L hL i.castSucc⟩

/-- **The forms in the coordinates**, `HasFormSplit`, for a perturbation which is a product over the parts and whose solutions are constant on the sphere. -/
theorem UnionPerturbation.hasFormSplit (hP : UnionPerturbation 𝒰 Λ) (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : 𝒰 ⊆ markedSet δ)
    (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
    (η : ManifoldForm 𝓘(ℝ, E) Q k) (e : E ≃L[ℝ] Par k) : HasFormSplit R 𝒰 Λ hρ Θ β η e :=
  SFT.hasFormSplit h hn hR hs hz (hP.hasUnionKernels h hn hR hs) hρ Θ β η e

end SFT
