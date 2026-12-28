import SFT.MarkedInvariance.UnionIdentityClasses
import SFT.MarkedInvariance.ClosedFormIndependence

/-!
# The product formula for unions between two perturbations, from the formula for each class

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 to 2.5.

* `UnionClassesBetween`: the formula for each class, `UnionClassFormula`, for the perturbations of the blocks between two given perturbations and for the closed forms `η` which occur in `UnionsBetween`.
* **`unionsBetween_of_classes`**: it gives `UnionsBetween`, the hypothesis of `exists_hbarHomologyEquiv_closedForms` and `exists_paperHomologyEquiv_closedForms`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff NNRat NNReal
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] [CompactSpace Q]
  {J : H.CompatibleJ} [HasProperEmbedding E Q] {δ : WeightSequence J}
  (hn : 2 ≤ n) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
  (L : Multiset (OrbitsStar H) → List (Good H)) (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (hN : H.IsNondegenerate)
  {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i))

/-- **The formula for each class**, `UnionClassFormula`, for each perturbation of the blocks between two given perturbations, each closed form `η` as in `UnionsBetween`, and each choice of the orientations. -/
def UnionClassesBetween (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒰₀ 𝒰₁ : Set (BldSpace δ)) (Λ₀ Λ₁ : FormSpace δ → ℚ≥0) : Prop :=
  ∀ (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (_ : UnionPerturbation 𝒰 Λ) (_ : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) (k : ℕ) (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η) (_ : Odd k),
    finrank ℝ E = k → IsPreconnected {q | η q ≠ 0} → (∃ q₁ : Q, closure {q | η q ≠ 0} ⊆ (chartAt E q₁).source) → ManifoldForm.extDeriv η = 0 → h.kappa hn hR 𝔉 isRise_smoothTransition Θ β hΘ hβ η hη ≠ 0 →
    ∀ 𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L, UnionClassFormula h.over hN 𝒪 isRise_smoothTransition Θ β hΘ hβ η hη

/-- **The product formula for unions of blocks follows from the formula for each class.** -/
theorem unionsBetween_of_classes [Finite τ] {R : CRRep δ} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {𝒰₀ 𝒰₁ : Set (BldSpace δ)} {Λ₀ Λ₁ : FormSpace δ → ℚ≥0}
    (hF : UnionClassesBetween hn 𝔉 L hN Θ β hΘ hβ R hR 𝒰₀ 𝒰₁ Λ₀ Λ₁) : UnionsBetween hn 𝔉 L hL hN Θ β hΘ hβ R hR 𝒰₀ 𝒰₁ Λ₀ Λ₁ := fun 𝒰 Λ h hP hz k η hη hk K hK h1 h2 h3 h4 hκ => by
  obtain ⟨𝒪⟩ := h.over.nonempty_classOrientations (hn := hn) (hR := hR) 𝔉 L
  exact h.unionIdentity_of_classFormula hn hR 𝔉 isRise_smoothTransition Θ β hΘ hβ η hη hL 𝒪 hk hN hK hP hκ (hF 𝒰 Λ h hP hz k η hη hk h1 h2 h3 h4 hκ 𝒪)

end SFT
