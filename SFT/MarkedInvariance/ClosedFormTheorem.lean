import SFT.MarkedInvariance.UnionsFromClasses
import SFT.MarkedInvariance.UnionClassPerturbation

/-!
# The homology with closed forms does not depend on the perturbation: the theorem

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 to 2.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 16 and 18.

* `unionsBetween`: the product formula for the unions of blocks holds for all perturbations of the blocks between two perturbations.
* **`hbarHomologyEquiv_closedForms`**, **`paperHomologyEquiv_closedForms`**, **`paperHomologyEquiv_closedForms_contact`**: so the theorems of `ClosedFormIndependence` hold without this hypothesis.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory Module
open scoped Manifold ContDiff NNRat NNReal
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] [CompactSpace Q]

variable {J : H.CompatibleJ} [HasProperEmbedding E Q] {δ : WeightSequence J}

section Independence

variable (hn : 2 ≤ n) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
  (L : Multiset (OrbitsStar H) → List (Good H)) (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (hN : H.IsNondegenerate)
  {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i))

/-- **The product formula for the unions of blocks**, for all perturbations of the blocks between two perturbations. -/
theorem unionsBetween [Finite τ] {R : CRRep δ} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {𝒰₀ 𝒰₁ : Set (BldSpace δ)} {Λ₀ Λ₁ : FormSpace δ → ℚ≥0} : UnionsBetween hn 𝔉 L hL hN Θ β hΘ hβ R hR 𝒰₀ 𝒰₁ Λ₀ Λ₁ :=
  unionsBetween_of_classes hn 𝔉 L hL hN Θ β hΘ hβ fun _ _ h hP _ _ η hη _ hd hc _ _ hκ 𝒪 => h.unionClassFormula hL 𝒪 isRise_smoothTransition Θ β hΘ hβ η hη hP hN hd.symm hc hκ

variable [Nonempty Q] [Finite τ] (hcl : ∀ i, ManifoldForm.extDeriv (Θ i) = 0)

variable (J) in
/-- **The homology with closed forms does not depend on the perturbation and on the choice of the closed forms in their classes.** Let `𝒟₀`, `𝒟₁` be the data of two perturbations, for the same `J`, `δ`, `R` and frames `𝔉`; let `Θ_i` be finitely many closed forms and `β_i` smooth forms. Let `H₀(t)` be the full Hamiltonian for `𝒟₀` and the forms `Θ_i`, and `H₁(t)` that for `𝒟₁` and the forms `Θ_i + dβ_i`. Then the homologies of `[H₀(t), ·]` and `[H₁(t), ·]` on the series with the powers `ħ^g`, `g ≥ 0`, are isomorphic as algebras over the series in `t_i`, `ħ` and `T`, by an isomorphism which preserves the parity.

This is `exists_hbarHomologyEquiv_closedForms` without the hypothesis on the unions of blocks. *What is not stated.* `J`, `δ`, `R` and `𝔉` are the same on both sides, and no isomorphism is named. -/
theorem hbarHomologyEquiv_closedForms : ∃ K₀ : ℝ≥0, ∀ K ≥ K₀, ∀ (δ : WeightSequence J), ∃ hK : ∀ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic → |totalPeriod γ.inv.2.2 - totalPeriod γ.inv.2.1| ≤ K * γ.inv.1.1,
    ∀ (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)),
      ((h₀.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK Θ hΘ hcl).IsoOverCoeff
        ((h₁.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK (fun i => Θ i + primD (β i)) (fun i => contMDiffForm_add_primD (hΘ i) (hβ i)) fun i => extDeriv_add_primD (hΘ i) (hβ i) (hcl i)) := by
  obtain ⟨K₀, h⟩ := exists_hbarHomologyEquiv_closedForms J hn L hL hN Θ β hΘ hβ hcl
  refine ⟨K₀, fun K hK δ => ?_⟩
  obtain ⟨hK', h'⟩ := h K hK δ
  exact ⟨hK', fun R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 => h' R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 (unionsBetween hn 𝔉 L hL hN Θ β hΘ hβ)⟩

variable (J) in
/-- **The independence on the algebra of the source**, if `dλ(v, Jv) ≥ 0` for all `v ∈ ker λ`: `exists_paperHomologyEquiv_closedForms` without the hypothesis on the unions of blocks. -/
theorem paperHomologyEquiv_closedForms (hJ : J.DlamNonneg) (pol : Prop) (hpol : pol → H.om = dForm H.lam) : ∃ K₀ : ℝ≥0, ∀ K ≥ K₀, ∀ (δ : WeightSequence J),
    ∃ hK : ∀ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic → |totalPeriod γ.inv.2.2 - totalPeriod γ.inv.2.1| ≤ K * γ.inv.1.1,
    ∀ (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)),
      ∃ (k₀ : ((vars hN (czParity J)).withForms τ fun i => Odd (d i)).AdmP pol (support ((h₀.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK Θ hΘ hcl).H.1))
        (k₁ : ((vars hN (czParity J)).withForms τ fun i => Odd (d i)).AdmP pol (support ((h₁.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK (fun i => Θ i + primD (β i)) (fun i => contMDiffForm_add_primD (hΘ i) (hβ i)) fun i => extDeriv_add_primD (hΘ i) (hβ i) (hcl i)).H.1)),
        (((h₀.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK Θ hΘ hcl).toPOver k₀).IsoOverCoeff
          (((h₁.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK (fun i => Θ i + primD (β i)) (fun i => contMDiffForm_add_primD (hΘ i) (hβ i)) fun i => extDeriv_add_primD (hΘ i) (hβ i) (hcl i)).toPOver k₁) := by
  obtain ⟨K₀, h⟩ := exists_paperHomologyEquiv_closedForms J hn L hL hN Θ β hΘ hβ hcl hJ pol hpol
  refine ⟨K₀, fun K hK δ => ?_⟩
  obtain ⟨hK', h'⟩ := h K hK δ
  exact ⟨hK', fun R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 => h' R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 (unionsBetween hn 𝔉 L hL hN Θ β hΘ hβ)⟩

variable (J) in
/-- **For contact forms**, `ω = dλ`, every compatible `J` is allowed, and the coefficients are Laurent polynomials in `T`. -/
theorem paperHomologyEquiv_closedForms_contact (hom : H.om = dForm H.lam) : ∃ K₀ : ℝ≥0, ∀ K ≥ K₀, ∀ (δ : WeightSequence J),
    ∃ hK : ∀ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic → |totalPeriod γ.inv.2.2 - totalPeriod γ.inv.2.1| ≤ K * γ.inv.1.1,
    ∀ (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)),
      ∃ (k₀ : ((vars hN (czParity J)).withForms τ fun i => Odd (d i)).AdmP True (support ((h₀.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK Θ hΘ hcl).H.1))
        (k₁ : ((vars hN (czParity J)).withForms τ fun i => Odd (d i)).AdmP True (support ((h₁.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK (fun i => Θ i + primD (β i)) (fun i => contMDiffForm_add_primD (hΘ i) (hβ i)) fun i => extDeriv_add_primD (hΘ i) (hβ i) (hcl i)).H.1)),
        (((h₀.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK Θ hΘ hcl).toPOver k₀).IsoOverCoeff
          (((h₁.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK (fun i => Θ i + primD (β i)) (fun i => contMDiffForm_add_primD (hΘ i) (hβ i)) fun i => extDeriv_add_primD (hΘ i) (hβ i) (hcl i)).toPOver k₁) := by
  obtain ⟨K₀, h⟩ := exists_paperHomologyEquiv_closedForms_contact J hn L hL hN Θ β hΘ hβ hcl hom
  refine ⟨K₀, fun K hK δ => ?_⟩
  obtain ⟨hK', h'⟩ := h K hK δ
  exact ⟨hK', fun R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 => h' R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 (unionsBetween hn 𝔉 L hL hN Θ β hΘ hβ)⟩

end Independence

end SFT
