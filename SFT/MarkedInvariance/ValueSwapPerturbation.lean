import SFT.MarkedInvariance.ValueSwap
import SFT.MarkedInvariance.HasSphereCoords
import SFT.MarkedInvariance.FormSplitPerturbation
import SFT.MarkedInvariance.KappaNonzero

/-!
# The exchange of the value for perturbations beside a marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §9.5.

Let `Λ` be a perturbation beside a marked sphere (`SpherePerturbation`) which is a product over unions (`UnionPerturbation`), and `k = dim Q`.

* `SpherePerturbation.sphereZero`: at the solutions the form is `0` on the marked sphere.
* `SpherePerturbation.hasFormSplit`: the forms in the coordinates (value of the sphere, rest).
* **`SpherePerturbation.valueSwap`**: the formula `ValueSwap`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

universe u

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ}



variable {𝒰₀ 𝒰₁ : Set (BldSpace δ)} {Λ₀ Λ₁ : FormSpace δ → ℚ≥0} (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hU : UnionPerturbation 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

include h in
/-- At the solutions the form is `0` on the marked sphere. -/
theorem SpherePerturbation.sphereZero (γ : Building H 3 (δ.δ 0).δ) (hγ : IsSolutionFor 𝒰 Λ γ) : SphereZero γ.cr := h.vanish γ hγ.1 γ.cr hγ.2

/-- A linear isomorphism of the model space of `Q` with `ℝᵏ`. -/
def modelIso (hk : k = Module.finrank ℝ E) : E ≃L[ℝ] Par k := ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hk])

include h hU hn hR

theorem SpherePerturbation.hasFormSplit {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1)) (η : ManifoldForm 𝓘(ℝ, E) Q k) (e : E ≃L[ℝ] Par k) : HasFormSplit R 𝒰 Λ hρ Θ β η e :=
  hU.hasFormSplit h.over hn hR h.sub h.sphereZero hρ Θ β η e

/-- **The exchange of the value**, for the degree `k = dim Q`. -/
theorem SpherePerturbation.valueSwap (hk : k = Module.finrank ℝ E) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)} (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
    {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
    (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η) (q₀ : Q) :
    ValueSwap (Λ := Λ) 𝒪 hρ Θ β hΘ hβ η hη q₀ :=
  h.over.valueSwap hn hR h.sub h.sphereZero h.zeroOnSpheres 𝒪 hρ Θ β hΘ hβ η hη (h.hasSphereCoords h.over hU hn hR (modelIso hk)) (h.hasFormSplit hU hn hR hρ Θ β η (modelIso hk)) q₀

end SFT
