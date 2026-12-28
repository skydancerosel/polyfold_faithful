import SFT.Invariance.HbarInvarianceTheorem
import SFT.Invariance.PaperPeriods

/-!
# The homology on the Weyl algebra of Eliashberg–Givental–Hofer does not depend on the perturbation

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 to 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 to 18.

The algebra of 2.2.3 consists of all series `∑ f_{Γ,g}(q, z) p^Γ ħ^g`, `g ≥ 0`, where the coefficients are polynomials in the `q` and Laurent polynomials in the `z`. There is no bound which is common to all terms. It is `Weyl.WPPos V True`, see `Weyl.mem_WPPos_iff`, with one change: in place of the `z`, which record the class of a curve in `H₂(Q)`, there are the real powers of `T`, which record its area; see below.

Let `Q` be a closed manifold of dimension `2n - 1`, `2 ≤ n`, not empty, with a stable Hamiltonian structure `(λ, ω)` whose periodic orbits are non-degenerate, and let `J` be a compatible complex structure on `ker λ`.

* **`exists_paperHomologyEquiv_contact`**: for contact forms, `ω = dλ`, the Hamiltonians of two perturbations lie in `ħ⁻¹ W₊` for the algebra `W₊` of the source, and the homology rings of `[H₀, ·]` and `[H₁, ·]` on `W₊` are isomorphic.
* **`exists_paperHomologyEquiv_perturbation`**: the same if `dλ(v, Jv) ≥ 0` for all `v ∈ ker λ`, a condition on `(λ, ω, J)`. Then the coefficients of the `q^N p^P ħ^g` are series in the powers of `T` in which only finitely many terms have an area below a given number (`pol = False`). This contains the case `dλ = 0` of mapping tori. If `ω = dλ`, one can take `pol = True`.

There is no condition on the perturbations besides `PerturbationData`.

**The relation to the version with a common bound.** `exists_hbarHomologyEquiv_perturbation` has no condition on `(λ, ω, J)`; there each series has one constant `c` with `T(N) ≤ T(P) + K A + c` for all its terms. That version stays the general one. Neither of the two algebras contains the other (`PaperExample`), so neither theorem follows from the other; both come from the same relation `H₀ U = U H₁`, `U = :e^F:` (`exists_expRel_perturbation`). Without a condition on `(λ, ω, J)` the periods at the lower ends are not bounded by those at the upper ends, and it is not shown here that `H` acts on the algebra without a common bound.

**What is not stated here.** The restrictions of `HbarInvarianceTheorem` apply: `J`, the weight sequence `δ`, the representative `R` of `∂̄_J̃` and the frames `𝔉` are the same for the two perturbations; the theorems assert that an isomorphism exists and do not name one; there are no marked points and no cobordisms; the coefficients are rational, and `T` records only the number `∫ u*ω` of a curve, not its class in `H₂(Q)`. The contact form or the pair `(λ, ω)` is the same for the two perturbations as well, while the independence of the choice of `λ` and `J` is a part of the invariance in the source. Only the parity is respected, nothing is said on the gradings; the algebra has no variables `t`. The homology rings on the two algebras, or for different constants `K`, are not compared; for an algebraic Hamiltonian they can be different (`PaperHomologyExample`).

**The variable `T` for contact forms.** If `ω = dλ`, then `∫ ω = 0` on every class in `H₂(Q)`, and the area of a curve is `T(P) - T(N)`. So `T` has no information besides the ends, and the substitution `p_γ ↦ T^{T(γ)} p_γ`, `q_γ ↦ T^{-T(γ)} q_γ` removes it from `H`. For contact forms the theorem is therefore the statement of the source with `z = 1` and `t = 0`.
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

/-- **The homology on the algebra without a common bound does not depend on the perturbation**, if `dλ(v, Jv) ≥ 0` for all `v ∈ ker λ`. Let `𝒟₀` and `𝒟₁` be the data of two perturbations, for the same `J`, `δ`, `R` and `𝔉`. With the signs which belong to the orientations `repOr hn hR 𝔉`, both Hamiltonians satisfy `H H = 0`; their supports are admissible for `Weyl.WP V pol`, and the two homology rings on `W₊ = Weyl.WPPos V pol` are isomorphic as algebras over `HbarT`, the powers of `T` and the powers `ħ^g`, `g ≥ 0`, by an isomorphism which preserves the parity.

`pol` chooses the coefficients. For `pol = False` they lie in the completed group ring of `ℝ`. For `pol = True` they are Laurent polynomials in `T`; then `ω = dλ` is needed. -/
theorem exists_paperHomologyEquiv_perturbation [Nonempty Q] (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hJ : J.DlamNonneg) (pol : Prop) (hpol : pol → H.om = dForm H.lam)
      (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
      (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) :
      ∃ (S₀ : CountSigns R (unionU 𝒟₀) (unionΛ 𝒟₀) (czParity J) 𝔉.basePoint) (S₁ : CountSigns R (unionU 𝒟₁) (unionΛ 𝒟₁) (czParity J) 𝔉.basePoint), S₀.sgn = signOf (repOr hn hR 𝔉) ∧ S₁.sgn = signOf (repOr hn hR 𝔉) ∧
        ∃ (b₀ : BoundaryIdentity hN (S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
          (b₁ : BoundaryIdentity hN (S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
          (k₀ : (vars hN (czParity J)).AdmP pol (support ((S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec).1))
          (k₁ : (vars hN (czParity J)).AdmP pol (support ((S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec).1)),
          (((S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hbarHam hN dec (RigidCount.hamiltonian_mul_self _ hN b₀ dec)).toWP k₀).IsoOverHbar
            (((S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hbarHam hN dec (RigidCount.hamiltonian_mul_self _ hN b₁ dec)).toWP k₁) := by
  obtain ⟨K₀, hK⟩ := exists_expRel_perturbation J hn hN
  obtain ⟨S₀, S₁, e₀, e₁, b₀, b₁, k₀, k₁, r⟩ := hK K₀ le_rfl δ R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 dec
  exact ⟨S₀, S₁, e₀, e₁, b₀, b₁, _, _, Weyl.WP.isoOverHbar (isPeriodic_holMons hN (czParity J) hJ hpol) r⟩

/-- **For contact forms the homology on the Weyl algebra of Eliashberg–Givental–Hofer does not depend on the perturbation.** Here `ω = dλ`, and `W₊ = Weyl.WPPos V True` consists of all series `∑ f_{Γ,g}(q, T) p^Γ ħ^g`, `g ≥ 0`, with polynomials in `q` and Laurent polynomials in `T` as coefficients (`Weyl.mem_WPPos_iff`). Every compatible `J` is allowed. The data are those of `exists_paperHomologyEquiv_perturbation`; they exist by `exists_homologyData`. -/
theorem exists_paperHomologyEquiv_contact [Nonempty Q] (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hom : H.om = dForm H.lam)
      (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
      (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) :
      ∃ (S₀ : CountSigns R (unionU 𝒟₀) (unionΛ 𝒟₀) (czParity J) 𝔉.basePoint) (S₁ : CountSigns R (unionU 𝒟₁) (unionΛ 𝒟₁) (czParity J) 𝔉.basePoint), S₀.sgn = signOf (repOr hn hR 𝔉) ∧ S₁.sgn = signOf (repOr hn hR 𝔉) ∧
        ∃ (b₀ : BoundaryIdentity hN (S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
          (b₁ : BoundaryIdentity hN (S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
          (k₀ : (vars hN (czParity J)).AdmP True (support ((S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec).1))
          (k₁ : (vars hN (czParity J)).AdmP True (support ((S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec).1)),
          (((S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hbarHam hN dec (RigidCount.hamiltonian_mul_self _ hN b₀ dec)).toWP k₀).IsoOverHbar
            (((S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hbarHam hN dec (RigidCount.hamiltonian_mul_self _ hN b₁ dec)).toWP k₁) :=
  exists_paperHomologyEquiv_perturbation J hn hN (J.dlamNonneg_of_contact hom) True (fun _ => hom) δ R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 dec

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_paperHomologyEquiv_perturbation", "exists_paperHomologyEquiv_contact"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
