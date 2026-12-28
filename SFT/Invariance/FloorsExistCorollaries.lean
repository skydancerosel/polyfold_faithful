import SFT.Compactness.Assembly
import SFT.Invariance.HomologyInvariance

/-!
# `H H = 0` and the invariance of the homology: compactness from the existence of floors

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Theorem 10.1; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.3 and 2.4.

The theorems on the Hamiltonian and on the homology assume a compactness theorem. By `orderedCompactness_of_floorsExist` it follows from `LimitHasFloors J`, the statement that the components of the limit surface lie on floors after trivial cylinders are inserted. In the theorems of this file compactness is replaced by this statement.

* `sftCompactness_of_floorsExist`, `moduliCompact_of_floorsExist`: the two forms of compactness which are used;
* **`ConsistentPerturbation.exists_countSigns_hamiltonian_mul_self_of_floorsExist`**: `H H = 0`;
* **`exists_homologyEquiv_of_perturbationData_of_floorsExist`**: the homology does not depend on the perturbation;
* `exists_homologyData_of_floorsExist`: the data in these theorems exist.

**The hypotheses.** `LimitHasFloors J` is proved in `limitHasFloors` (`SFT.Compactness.CompactnessTheorem`); the theorems without it are in `SFT.Invariance.CompactnessTheoremCorollaries`. The theorems on `H H = 0` and on the homology assume the relation `IsGluedFloors` for the orientations at a joined building; it is proved, `isGluedFloors_limDeco` in `SFT/Invariance/HamiltonianTheorem.lean`. `2 ≤ n` is assumed, where the manifold has dimension `2n - 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff NNRat NNReal
open SFT.Compactness
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation SFT.Orientation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q]

/-- **The compactness theorem with given periodic orbits.** The hypothesis `LimitHasFloors J` is proved in `limitHasFloors`. -/
theorem sftCompactness_of_floorsExist [CompactSpace Q] (hn : 2 ≤ n) (hfl : LimitHasFloors J) (δ : WeightSequence J) : SFTCompactness δ := sftCompactness_of_ordered hn (orderedCompactness_of_floorsExist hn hfl) δ

/-- **The spaces of holomorphic buildings are compact.** The hypothesis `LimitHasFloors J` is proved in `limitHasFloors`. -/
theorem moduliCompact_of_floorsExist [CompactSpace Q] (hn : 2 ≤ n) (hfl : LimitHasFloors J) (δ : WeightSequence J) : ModuliCompact δ := moduliCompact_of_ordered hn (orderedCompactness_of_floorsExist hn hfl) δ

variable [CompactSpace Q] {δ : WeightSequence J} {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

/-- **`H H = 0` for the signs of the orientations `limDeco`**, for every consistent perturbation of `∂̄_J̃`.

The hypothesis `IsGluedFloors` for the orientations is proved: `isGluedFloors_limDeco` in `SFT/Invariance/HamiltonianTheorem.lean`. The hypothesis `LimitHasFloors J` is proved in `limitHasFloors`. -/
theorem ConsistentPerturbation.exists_countSigns_hamiltonian_mul_self_of_floorsExist (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hfl : LimitHasFloors J) (hN : H.IsNondegenerate) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
    (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) (hg : IsGluedFloors 𝔉.orbPar (fun _ => True) (repOr hn hR 𝔉)) :
    ∃ S : CountSigns R 𝒰 Λ (czParity J) 𝔉.basePoint, S.sgn = signOf (repOr hn hR 𝔉) ∧ S.hamiltonian h hn hR (moduliCompact_of_floorsExist hn hfl δ) hN dec * S.hamiltonian h hn hR (moduliCompact_of_floorsExist hn hfl δ) hN dec = 0 :=
  h.exists_countSigns_hamiltonian_mul_self hn hR (moduliCompact_of_floorsExist hn hfl δ) hN 𝔉 dec hg

/-- **The homology does not depend on the perturbation**: `exists_homologyEquiv_of_perturbationData` with `LimitHasFloors J` in place of `SFTCompactness δ`. The data exist by `exists_homologyData_of_floorsExist`, which says nothing about `IsGluedFloors`.

The hypothesis `IsGluedFloors` for the orientations is proved: `isGluedFloors_limDeco` in `SFT/Invariance/HamiltonianTheorem.lean`. The hypothesis `LimitHasFloors J` is proved in `limitHasFloors`. -/
theorem exists_homologyEquiv_of_perturbationData_of_floorsExist [Nonempty Q] (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) :
    ∃ K : ℝ≥0, ∀ (hfl : LimitHasFloors J) (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
      (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α)
      (_ : IsGluedFloors 𝔉.orbPar (fun _ => True) (repOr hn hR 𝔉)),
      ∃ (S₀ : CountSigns R (unionU 𝒟₀) (unionΛ 𝒟₀) (czParity J) 𝔉.basePoint) (S₁ : CountSigns R (unionU 𝒟₁) (unionΛ 𝒟₁) (czParity J) 𝔉.basePoint), S₀.sgn = signOf (repOr hn hR 𝔉) ∧ S₁.sgn = signOf (repOr hn hR 𝔉) ∧
        ∃ (b₀ : BoundaryIdentity hN (S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_floorsExist hn hfl δ) hN (indOdd_czParity hn hR)))
          (b₁ : BoundaryIdentity hN (S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_floorsExist hn hfl δ) hN (indOdd_czParity hn hR)))
          (k₀ : S₀.hamiltonian (h₀.consistent hn hR) hn hR (moduliCompact_of_floorsExist hn hfl δ) hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K) (k₁ : S₁.hamiltonian (h₁.consistent hn hR) hn hR (moduliCompact_of_floorsExist hn hfl δ) hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K),
          ((S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_floorsExist hn hfl δ) hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₀ b₀).IsoOverHT
            ((S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_floorsExist hn hfl δ) hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₁ b₁) := by
  obtain ⟨K, hK⟩ := exists_homologyEquiv_of_perturbationData_of_ordered J hn hN
  exact ⟨K, fun hfl => hK (orderedCompactness_of_floorsExist hn hfl)⟩

/-- **The data in the two theorems exist**, for each weight sequence `δ`: a representative `R` of `∂̄_J̃`, a result `𝒟` of the induction over the classes, frames `𝔉` for the periodic orbits and decorations; `𝒟` gives a consistent perturbation. Nothing is said about `IsGluedFloors`.

The hypothesis `LimitHasFloors J` is proved in `limitHasFloors`. -/
theorem exists_homologyData_of_floorsExist (hn : 2 ≤ n) (hfl : LimitHasFloors J) (δ : WeightSequence J) :
    ∃ (R : CRRep δ) (_ : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒟 : BClass H → ClassData δ) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)), PerturbationData R 𝒟 ∧ Nonempty (∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) :=
  exists_homologyData_of_ordered hn (orderedCompactness_of_floorsExist hn hfl) δ

end SFT
