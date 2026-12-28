import SFT.Invariance.UnionBlockRule
import SFT.Invariance.HbarInvarianceFromParts

/-!
# The homology over the powers `ħ^g`, `g ≥ 0`, does not depend on the perturbation

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 to 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 to 18.

Let `Q` be a closed manifold of dimension `2n - 1`, `2 ≤ n`, not empty, with a stable Hamiltonian structure whose periodic orbits are non-degenerate, and let `J` be a compatible complex structure on `ker λ`.

* **`exists_hbarHomologyEquiv_perturbation`**: the homology rings of two perturbations which come from the induction (`PerturbationData`) are isomorphic as algebras over the powers of `T` and the powers `ħ^g`, `g ≥ 0`, by an isomorphism which preserves the parity. There is no hypothesis on the perturbations besides `PerturbationData`; the data exist by `exists_homologyData`.
* **`exists_expRel_perturbation`**: the two Hamiltonians are related by one exponential, `H₀ U = U H₁` with `U = :e^F:`. This is the statement from which the isomorphism is obtained.

In these rings `ħ` is not inverted, so elements which a power of `ħ` annihilates are seen. In `exists_homologyEquiv_perturbation` (`HamiltonianTheorem`) `ħ` is inverted.

**What is not stated here.** The pair `(λ, ω)`, `J`, the weight sequence `δ`, the representative `R` of `∂̄_J̃` and the frames `𝔉` are the same for the two perturbations. The theorem asserts that an isomorphism exists; it does not name one, and says nothing on uniqueness, compositions or gradings. There are no marked points and no cobordisms.

**The completion.** The rings are taken in the completion `Weyl.WHat V K`: for each series there is one constant `c` with `T(N) ≤ T(P) + K A + c` and `-c ≤ A` for all its monomials `q^N p^P ħ^h T^A`, and only finitely many monomials have bounded `T(P)`, `A` and `ν`. This is not the algebra of Eliashberg–Givental–Hofer, 2.2. They take all series `∑ f_{Γ,g}(q, z) p^Γ ħ^g` with polynomials in `q` and Laurent polynomials in `z` as coefficients, without a common bound; neither of the two algebras contains the other. The version with the common bound is the general one: it holds for every stable Hamiltonian structure and every compatible `J`. The invariance on the algebra of the source is in `PaperInvarianceTheorem`, for contact forms, and with completed coefficients under the condition `dλ(v, Jv) ≥ 0` on `ker λ`.

The coefficients are rational, and `T` records only the number `∫ u*ω` of a curve. The meaning of the signs in `H` is explained in `HamiltonianTheorem`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff NNRat NNReal
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation SFT.Orientation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q]

/-- **The Hamiltonians of two perturbations are related by one exponential.** The data are those of `exists_hbarHomologyEquiv_perturbation`. There is a series `F` with monomials in `holMons δ`, the monomials of the holomorphic buildings, such that `H₀ U = U H₁` for `U = :e^F:`, and the monomials of `H₀` and `H₁` lie in `holMons δ` (`Weyl.WHat.ExpRel`). -/
theorem exists_expRel_perturbation [Nonempty Q] (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) :
    ∃ K₀ : ℝ≥0, ∀ K ≥ K₀, ∀ (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
      (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α),
      ∃ (S₀ : CountSigns R (unionU 𝒟₀) (unionΛ 𝒟₀) (czParity J) 𝔉.basePoint) (S₁ : CountSigns R (unionU 𝒟₁) (unionΛ 𝒟₁) (czParity J) 𝔉.basePoint), S₀.sgn = signOf (repOr hn hR 𝔉) ∧ S₁.sgn = signOf (repOr hn hR 𝔉) ∧
        ∃ (b₀ : BoundaryIdentity hN (S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
          (b₁ : BoundaryIdentity hN (S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
          (k₀ : (S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K)
          (k₁ : (S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K),
          Weyl.WHat.ExpRel (holMons δ) (((S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hbarHam hN dec (RigidCount.hamiltonian_mul_self _ hN b₀ dec)).toHat k₀)
            (((S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hbarHam hN dec (RigidCount.hamiltonian_mul_self _ hN b₁ dec)).toHat k₁) := by
  obtain ⟨K₀, hK⟩ := exists_expRel_of_blockUnions J hn hN
  exact ⟨K₀, fun K hK₀ δ R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 dec => hK K hK₀ δ R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 dec fun _ _ h => hasBlockUnions_repOr hn hR 𝔉 h⟩

/-- **The homology over `ħ^g`, `g ≥ 0`, does not depend on the perturbation.** Let `𝒟₀` and `𝒟₁` be the data of two perturbations, for the same `J`, `δ`, `R` and `𝔉`. With the signs which belong to the orientations `repOr hn hR 𝔉`, both Hamiltonians satisfy `H H = 0`, and the two homology rings are isomorphic as algebras over `HbarT`, the powers of `T` and the powers `ħ^g`, `g ≥ 0`, by an isomorphism which preserves the parity (`Weyl.HbarHam.IsoOverHbar`). This holds in the completion `Weyl.WHat V K` for all `K ≥ K₀`, where `K₀` depends only on `Q`, `λ`, `ω`, `J`. -/
theorem exists_hbarHomologyEquiv_perturbation [Nonempty Q] (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) :
    ∃ K₀ : ℝ≥0, ∀ K ≥ K₀, ∀ (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
      (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α),
      ∃ (S₀ : CountSigns R (unionU 𝒟₀) (unionΛ 𝒟₀) (czParity J) 𝔉.basePoint) (S₁ : CountSigns R (unionU 𝒟₁) (unionΛ 𝒟₁) (czParity J) 𝔉.basePoint), S₀.sgn = signOf (repOr hn hR 𝔉) ∧ S₁.sgn = signOf (repOr hn hR 𝔉) ∧
        ∃ (b₀ : BoundaryIdentity hN (S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
          (b₁ : BoundaryIdentity hN (S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
          (k₀ : (S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K)
          (k₁ : (S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K),
          (((S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hbarHam hN dec (RigidCount.hamiltonian_mul_self _ hN b₀ dec)).toHat k₀).IsoOverHbar
            (((S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hbarHam hN dec (RigidCount.hamiltonian_mul_self _ hN b₁ dec)).toHat k₁) := by
  obtain ⟨K₀, hK⟩ := exists_expRel_perturbation J hn hN
  refine ⟨K₀, fun K hK₀ δ R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 dec => ?_⟩
  obtain ⟨S₀, S₁, e₀, e₁, b₀, b₁, k₀, k₁, r⟩ := hK K hK₀ δ R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 dec
  exact ⟨S₀, S₁, e₀, e₁, b₀, b₁, k₀, k₁, r.isoOverHbar⟩

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_expRel_perturbation", "exists_hbarHomologyEquiv_perturbation"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
