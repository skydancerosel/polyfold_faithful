import SFT.MarkedInvariance.BlockIdentity
import SFT.MarkedInvariance.BlockEmpty

/-!
# The homology of `H(t)` for two perturbations and cohomologous forms

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 to 2.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 16 and 18.

* `ConsistentPerturbation.periodBound_toPieces`, `genus_toPieces`: the conditions on the periods and the genus for the integrals of the forms.
* **`SpherePerturbation.isBlockData`**: the integrals over the blocks satisfy `IsBlockData` for `H₀(t)` and `H₁(t)` without the constant spheres with three marked points.
* **`SpherePerturbation.isoOverCoeff_closedForms`**: the homologies of the full `H₀(t)`, for `(Λ₀, Θ)`, and `H₁(t)`, for `(Λ₁, Θ + dβ)`, are isomorphic. The hypotheses are the identities `H₀(t)² = 0`, `H₁(t)² = 0`, the product formula for unions of blocks, the product formulas near the pairs of a curve and a block, and `κ ≠ 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat NNReal
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] [CompactSpace Q]
  {J : H.CompatibleJ} [HasProperEmbedding E Q] {δ : WeightSequence J} {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0}
  (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
  (L : Multiset (OrbitsStar H) → List (Good H)) (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (hN : H.IsNondegenerate)
  {K : ℝ≥0} (hK : ∀ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic → |totalPeriod γ.inv.2.2 - totalPeriod γ.inv.2.1| ≤ K * γ.inv.1.1)

/-- `Θ + dβ` is smooth. -/
theorem contMDiffForm_add_primD : ∀ {k : ℕ} {Θ : ManifoldForm 𝓘(ℝ, E) Q k} {β : ManifoldForm 𝓘(ℝ, E) Q (k - 1)}, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ Θ → ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ β → ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ + primD β)
  | 0, Θ, _, hΘ, _ => by rw [show primD _ = (0 : ManifoldForm 𝓘(ℝ, E) Q 0) from rfl, add_zero]; exact hΘ
  | _ + 1, _, _, hΘ, hβ => hΘ.add (ManifoldForm.ContMDiffForm.extDeriv (r := ∞) hβ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (ManifoldForm.extDeriv _))

/-- The genus of a curve is not negative. -/
theorem ClassIntegrals.genus_toPieces {hN : H.IsNondegenerate} {par : orbits H → ZMod 2} {τ : Type*} {odd : τ → Prop} (I : ClassIntegrals hN par odd ℝ) (x : BClass H) (w : List τ) (hx : I.toPieces.c x w ≠ 0) : 0 ≤ I.toPieces.g x :=
  (I.nonneg _ _ (ite_ne_right_iff.1 hx).2).1

include hK in
/-- The bound for the periods of the curves: `T(N) ≤ T(P) + K A`. -/
theorem ConsistentPerturbation.periodBound_toPieces {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : ConsistentPerturbation R 𝒰 Λ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) :
    (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).toPieces.PeriodBound K := ⟨0, fun x w hx => by
  set I := h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ
  have h1 : I.c (x.withMarks w.length) w ≠ 0 := (ite_ne_right_iff.1 hx).2
  obtain ⟨-, -, g1, g2⟩ := I.supp _ _ h1
  obtain ⟨-, α, h2, h3, -⟩ := h.exists_solution_of_coefficient hn hR 𝔉 Θ hΘ h1
  obtain ⟨γ, h4, h5⟩ := h.exists_isHolomorphic h3.1 h3.2
  have h6 := (abs_le.1 (hK γ h4)).1
  have h7 : γ.inv = (x.withMarks w.length).inv := h5.trans ((inv_cls α).symm.trans (congrArg BClass.inv h2))
  rw [h7] at h6
  have e1 : ((I.toPieces.N x).map (vars hN 𝔉.orbPar).T).sum = totalPeriod x.1.2.2.1 := I.sumT_L g1
  have e2 : ((I.toPieces.P x).map (vars hN 𝔉.orbPar).T).sum = totalPeriod x.1.2.2.2 := I.sumT_L g2
  rw [e1, e2]
  change -(K * x.2) ≤ totalPeriod x.1.2.2.2 - totalPeriod x.1.2.2.1 at h6
  change _ ≤ _ + K * x.2 + 0
  linarith⟩

namespace SpherePerturbation

variable (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} [Finite τ] {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i))
  {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η) (hk : Odd k)

include h₀ h₁ in
/-- **The integrals over the blocks satisfy `IsBlockData`**, for the Hamiltonians without the constant spheres with three marked points. -/
theorem isBlockData (hcΘ : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) (hcη : ManifoldForm.extDeriv η = 0) (hκ : h.kappa hn hR 𝔉 hρ Θ β hΘ hβ η hη ≠ 0) (hloc : h.HasLocalBlockProducts h₀ h₁ hn hR 𝔉 hρ Θ β hΘ hβ (fun i => contMDiffForm_add_primD (hΘ i) (hβ i)) η hη hk hN)
    (hU : Weyl.UnionIdentity (h.connFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL (h.kappa hn hR 𝔉 hρ Θ β hΘ hβ η hη) hk hN hK) (h.blockFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL (h.kappa hn hR 𝔉 hρ Θ β hΘ hβ η hη) hk hN hK) BClass.partsOff) :
    Weyl.IsBlockData ((h₀.periodBound_toPieces hn hR 𝔉 L hL hN hK Θ hΘ).select noConstSphere) ((h₁.periodBound_toPieces hn hR 𝔉 L hL hN hK (fun i => Θ i + primD (β i)) (fun i => contMDiffForm_add_primD (hΘ i) (hβ i))).select noConstSphere)
      (h.connFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL (h.kappa hn hR 𝔉 hρ Θ β hΘ hβ η hη) hk hN hK) (h.blockFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL (h.kappa hn hR 𝔉 hρ Θ β hΘ hβ η hη) hk hN hK) BClass.partsOff where
  elem := h.connFam_isElementary hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL _ hk hN hK
  low := h.connFam_low hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL _ hk hN hK
  empty := h.hasEmptyBlock hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL hk hN hK hκ
  union := hU
  boundary := h.blockBoundaryT h₀ h₁ hn hR 𝔉 hρ Θ β hΘ hβ (fun i => contMDiffForm_add_primD (hΘ i) (hβ i)) η hη hk L hL hN _ hK (h₀.periodBound_toPieces hn hR 𝔉 L hL hN hK Θ hΘ) (h₁.periodBound_toPieces hn hR 𝔉 L hL hN hK (fun i => Θ i + primD (β i)) (fun i => contMDiffForm_add_primD (hΘ i) (hβ i))) hcΘ hcη hloc

include h in
/-- **The homology for `(Λ₀, Θ)` and for `(Λ₁, Θ + dβ)`.** Let `H₀(t)` and `H₁(t)` be the full Hamiltonians, with the integrals over all classes. Their homologies on the series with the powers `ħ^g`, `g ≥ 0`, are isomorphic as algebras over the series in `t_i`, `ħ` and `T`, by an isomorphism which preserves the parity.

*The constant spheres with three marked points.* In `H₀(t)` and `H₁(t)` this class has no ends, so that its term, of degree `3` in `t`, contains only `t_i`, `ħ` and `T`. It is in the centre in the graded sense and can be split off: the graded commutators with `H_i(t)` do not change. The relation by the exponential of the blocks is shown for the Hamiltonians without this term. It is not shown that the two terms for `Λ₀, Θ` and `Λ₁, Θ + dβ` are equal.

*The hypotheses.* `hb₀`, `hb₁` are the boundary identities, which give `H₀(t)² = 0` and `H₁(t)² = 0`; `hU` is the product formula for unions of blocks; `hloc` are the product formulas near the pairs of a curve and a block; `hκ` says that the integral of `η` over the marked sphere without a block is not `0`. -/
theorem isoOverCoeff_closedForms (hcΘ : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) (hcη : ManifoldForm.extDeriv η = 0) (hκ : h.kappa hn hR 𝔉 hρ Θ β hΘ hβ η hη ≠ 0) (hloc : h.HasLocalBlockProducts h₀ h₁ hn hR 𝔉 hρ Θ β hΘ hβ (fun i => contMDiffForm_add_primD (hΘ i) (hβ i)) η hη hk hN)
    (hU : Weyl.UnionIdentity (h.connFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL (h.kappa hn hR 𝔉 hρ Θ β hΘ hβ η hη) hk hN hK) (h.blockFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL (h.kappa hn hR 𝔉 hρ Θ β hΘ hβ η hη) hk hN hK) BClass.partsOff)
    (hb₀ : (h₀.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).toPieces.Boundary) (hb₁ : (h₁.classIntegrals hn hR 𝔉 L hL hN (fun i => Θ i + primD (β i)) (fun i => contMDiffForm_add_primD (hΘ i) (hβ i))).toPieces.Boundary) :
    ((h₀.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).toPieces.hbarHam (h₀.periodBound_toPieces hn hR 𝔉 L hL hN hK Θ hΘ) (ClassIntegrals.genus_toPieces _) hb₀).IsoOverCoeff
      ((h₁.classIntegrals hn hR 𝔉 L hL hN (fun i => Θ i + primD (β i)) (fun i => contMDiffForm_add_primD (hΘ i) (hβ i))).toPieces.hbarHam (h₁.periodBound_toPieces hn hR 𝔉 L hL hN hK (fun i => Θ i + primD (β i)) (fun i => contMDiffForm_add_primD (hΘ i) (hβ i))) (ClassIntegrals.genus_toPieces _) hb₁) :=
  (h.isBlockData hn hR 𝔉 L hL hN hK h₀ h₁ hρ Θ β hΘ hβ η hη hk hcΘ hcη hκ hloc hU).isoOverCoeff_of_select (noConstSphere_ends _) (noConstSphere_ends _) _ hb₀ _ hb₁

end SpherePerturbation

end SFT
