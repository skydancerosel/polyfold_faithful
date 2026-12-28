import SFT.Examples.MappingTorusOrbits
import SFT.Invariance.PaperInvarianceTheorem
import SFT.Invariance.PaperPeriods

/-!
# The homology for the mapping torus of a hyperbolic matrix

The mapping torus `Q_A` of a matrix `A ∈ SL(2, ℤ)` with `tr A > 2`, with the stable Hamiltonian structure `(dt, dx ∧ dy)` and the compatible `J` of `SFT/Examples/MappingTorusJ.lean`, is a closed manifold of dimension `3` which has infinitely many periodic orbits, all non-degenerate, odd and not bad, and `dλ = 0`. So all hypotheses of the theorems on the Hamiltonian `H` and on the homology of the algebra with the powers `ħ^g`, `g ≥ 0`, hold for it: consistent perturbations exist, `H H = 0`, and the homology does not depend on the perturbation (Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, arXiv math/0010059, 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Lectures 13 to 18).

* `EigenBasis.dlamNonneg`: `dλ(v, Jv) ≥ 0` on `ker λ`, since `dλ = 0`.
* **`EigenBasis.exists_homologyData`**: the data for the Hamiltonian and the homology exist.
* **`EigenBasis.exists_paperHomologyEquiv`**: the homology does not depend on the perturbation.
* `mat4311`: the matrix `(4 3; 1 1)`, with trace `5`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff NNRat NNReal MatrixGroups
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation SFT.Orientation StrongPolyfoldBundle

variable {A : SL(2, ℤ)}

namespace EigenBasis

variable (e : EigenBasis A)

/-- `dλ(v, Jv) ≥ 0` for `v ∈ ker λ`, since `dλ = 0`. -/
theorem dlamNonneg : e.mappingTorusJ.DlamNonneg := e.mappingTorusJ.dlamNonneg_of_closed (dForm_lam A)

/-- Weight sequences exist. -/
theorem nonempty_weightSequence : Nonempty (WeightSequence e.mappingTorusJ) := exists_weightSequence e.mappingTorusJ e.isNondegenerate

/-- **The data for the Hamiltonian and the homology of `Q_A` exist**, for each weight sequence `δ`. -/
theorem exists_homologyData (δ : WeightSequence e.mappingTorusJ) :
    ∃ (R : CRRep δ) (_ : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒟 : BClass (mappingTorusSH A) → ClassData δ) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)), PerturbationData R 𝒟 ∧ Nonempty (∀ α : Building (mappingTorusSH A) 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) :=
  SFT.exists_homologyData le_rfl δ

/-- **The homology for `Q_A` does not depend on the perturbation**: `exists_paperHomologyEquiv_perturbation` for the mapping torus, with coefficients in the completed group ring of `ℝ`. -/
theorem exists_paperHomologyEquiv (δ : WeightSequence e.mappingTorusJ) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
      (𝒟₀ 𝒟₁ : BClass (mappingTorusSH A) → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building (mappingTorusSH A) 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) :
      ∃ (S₀ : CountSigns R (unionU 𝒟₀) (unionΛ 𝒟₀) (czParity e.mappingTorusJ) 𝔉.basePoint) (S₁ : CountSigns R (unionU 𝒟₁) (unionΛ 𝒟₁) (czParity e.mappingTorusJ) 𝔉.basePoint), S₀.sgn = signOf (repOr le_rfl hR 𝔉) ∧ S₁.sgn = signOf (repOr le_rfl hR 𝔉) ∧
        ∃ (b₀ : BoundaryIdentity e.isNondegenerate (S₀.rigidCount (h₀.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)))
          (b₁ : BoundaryIdentity e.isNondegenerate (S₁.rigidCount (h₁.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)))
          (k₀ : (vars e.isNondegenerate (czParity e.mappingTorusJ)).AdmP False (support ((S₀.rigidCount (h₀.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)).hamiltonian e.isNondegenerate dec).1))
          (k₁ : (vars e.isNondegenerate (czParity e.mappingTorusJ)).AdmP False (support ((S₁.rigidCount (h₁.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)).hamiltonian e.isNondegenerate dec).1)),
          (((S₀.rigidCount (h₀.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)).hbarHam e.isNondegenerate dec (RigidCount.hamiltonian_mul_self _ e.isNondegenerate b₀ dec)).toWP k₀).IsoOverHbar
            (((S₁.rigidCount (h₁.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)).hbarHam e.isNondegenerate dec (RigidCount.hamiltonian_mul_self _ e.isNondegenerate b₁ dec)).toWP k₁) :=
  exists_paperHomologyEquiv_perturbation e.mappingTorusJ le_rfl e.isNondegenerate e.dlamNonneg False False.elim δ R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 dec

end EigenBasis

/-- The matrix `(4 3; 1 1)`. -/
def mat4311 : SL(2, ℤ) := ⟨!![4, 3; 1, 1], by decide⟩

/-- `tr (4 3; 1 1) = 5 > 2`, so the results hold for this matrix. -/
theorem nonempty_eigenBasis_mat4311 : Nonempty (EigenBasis mat4311) := exists_eigenBasis (by decide)

end SFT
