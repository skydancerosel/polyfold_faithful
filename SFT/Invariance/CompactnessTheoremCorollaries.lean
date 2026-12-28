import SFT.Compactness.CompactnessTheorem
import SFT.Invariance.HomologyInvariance

/-!
# `H H = 0` and the invariance of the homology, with the compactness theorem

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.3 and 2.4; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Theorem 10.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12 to 18.

Let `Q` be closed of dimension `2n - 1`, `2 ≤ n`, with a stable Hamiltonian structure whose periodic orbits are non-degenerate, and let `J` be a compatible complex structure on `ker λ`. By `orderedCompactness` the theorems on the Hamiltonian and on the homology need no hypothesis on compactness.

* **`exists_homologyData`**: a representative of `∂̄_J̃`, a consistent perturbation from the induction over the classes, frames for the periodic orbits and decorations exist, with no further hypothesis;
* `exists_consistentPerturbation_of_closed`: consistent perturbations exist for each representative of `∂̄_J̃`;
* **`ConsistentPerturbation.exists_countSigns_hamiltonian_mul_self_of_gluedFloors`**: `H H = 0`;
* **`exists_homologyEquiv_of_gluedFloors`**: the homology does not depend on the perturbation.

**What is assumed** in the last two theorems is the relation `IsGluedFloors` for the orientations at a building which is joined from two floors. It is the only such hypothesis, and it is proved: `isGluedFloors_limDeco` in `SFT/Invariance/HamiltonianTheorem.lean`, where the theorems without it are. `J` and the weight sequence `δ` are fixed; the comparison of two structures `J` is not treated here.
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

/-- **The data for the Hamiltonian and the homology exist**, for each weight sequence `δ`: a representative `R` of `∂̄_J̃`, a result `𝒟` of the induction over the classes, frames `𝔉` for the periodic orbits and decorations; `𝒟` gives a consistent perturbation. Nothing is said about `IsGluedFloors`. -/
theorem exists_homologyData (hn : 2 ≤ n) (δ : WeightSequence J) :
    ∃ (R : CRRep δ) (_ : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒟 : BClass H → ClassData δ) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)), PerturbationData R 𝒟 ∧ Nonempty (∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) :=
  exists_homologyData_of_ordered hn (orderedCompactness J hn) δ

/-- **Consistent perturbations exist**, for each weight sequence `δ` and each representative `R` of `∂̄_J̃`. -/
theorem exists_consistentPerturbation_of_closed (hn : 2 ≤ n) (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) :
    ∃ (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0), ConsistentPerturbation R 𝒰 Λ :=
  exists_consistentPerturbation_of_ordered hn (orderedCompactness J hn) δ R hR

variable {δ : WeightSequence J} {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

/-- **`H H = 0` for the signs of the orientations `limDeco`**, for every consistent perturbation of `∂̄_J̃`.

The hypothesis `IsGluedFloors` for the orientations is proved: `isGluedFloors_limDeco` in `SFT/Invariance/HamiltonianTheorem.lean`. -/
theorem ConsistentPerturbation.exists_countSigns_hamiltonian_mul_self_of_gluedFloors (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hN : H.IsNondegenerate) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
    (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) (hg : IsGluedFloors 𝔉.orbPar (fun _ => True) (repOr hn hR 𝔉)) :
    ∃ S : CountSigns R 𝒰 Λ (czParity J) 𝔉.basePoint, S.sgn = signOf (repOr hn hR 𝔉) ∧ S.hamiltonian h hn hR (moduliCompact hn δ) hN dec * S.hamiltonian h hn hR (moduliCompact hn δ) hN dec = 0 :=
  h.exists_countSigns_hamiltonian_mul_self hn hR (moduliCompact hn δ) hN 𝔉 dec hg

/-- **The homology does not depend on the perturbation**, for the same `J`, weight sequence `δ`, representative `R` and frames `𝔉`. The data exist by `exists_homologyData`, which says nothing about `IsGluedFloors`.

The hypothesis `IsGluedFloors` for the orientations is proved: `isGluedFloors_limDeco` in `SFT/Invariance/HamiltonianTheorem.lean`. -/
theorem exists_homologyEquiv_of_gluedFloors [Nonempty Q] (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) :
    ∃ K : ℝ≥0, ∀ (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
      (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α)
      (_ : IsGluedFloors 𝔉.orbPar (fun _ => True) (repOr hn hR 𝔉)),
      ∃ (S₀ : CountSigns R (unionU 𝒟₀) (unionΛ 𝒟₀) (czParity J) 𝔉.basePoint) (S₁ : CountSigns R (unionU 𝒟₁) (unionΛ 𝒟₁) (czParity J) 𝔉.basePoint), S₀.sgn = signOf (repOr hn hR 𝔉) ∧ S₁.sgn = signOf (repOr hn hR 𝔉) ∧
        ∃ (b₀ : BoundaryIdentity hN (S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
          (b₁ : BoundaryIdentity hN (S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
          (k₀ : S₀.hamiltonian (h₀.consistent hn hR) hn hR (moduliCompact hn δ) hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K) (k₁ : S₁.hamiltonian (h₁.consistent hn hR) hn hR (moduliCompact hn δ) hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K),
          ((S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₀ b₀).IsoOverHT
            ((S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₁ b₁) := by
  obtain ⟨K, hK⟩ := exists_homologyEquiv_of_perturbationData_of_ordered J hn hN
  exact ⟨K, hK (orderedCompactness J hn)⟩

end SFT
