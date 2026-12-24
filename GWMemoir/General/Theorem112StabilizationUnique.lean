import GWMemoir.General.JFamilyClosedForms
import GWMemoir.General.JFamilyJoinedByArcs
import GWMemoir.General.Theorem112StabilizationAll

/-!
# Theorem 1.12 with the space of stable curves: one map for all choices

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §1.4,
Theorem 1.12 and the paragraph after Remark 1.13.

Let `2g + m ≥ 3`.  The multilinear map `Φ : H^*(Q; ℝ)^m → H^*(M̄_{g,m}; ℝ)'` of Theorem 1.12, with the values
`Φ([α₁], …, [α_m])([β]) = ∫_{(S(∂̄_J, λ), ϑ)} γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m`, does not depend on the compatible almost complex structure
`J`, on the covering of the space of stable maps by good uniformizing families, on the pair `(n, U)` which controls compactness, and on
the perturbation `λ` in general position.

## Main results

* **`theorem_1_12_pairing_unique`**: the index `2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m` is positive;
* **`theorem_1_12_pairing_unique_zero`**: the index is `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module CategoryTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain LiftedChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

variable {J₀ : AlmostComplexStructure E Q} (hJ₀ : IsCompatible om J₀)
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  (g : ℤ) (h3 : 3 ≤ 2 * g + m) (c : Module.Dual ℝ (DeRhamH2 E Q)) (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ))

set_option maxHeartbeats 1600000 in -- the orientations are unfolded
include hJ₀ in
/-- **Memoir Theorem 1.12 with the space of stable curves, positive index: one map for all choices.**  Let
`k + 1 = 2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m` for one, hence for every, compatible `J`, and `2g + m ≥ 3`.  There is exactly one multilinear
map `Φ : H^*(Q; ℝ)^m → H^*(M̄_{g,m}; ℝ)'` such that for every compatible `J`, every covering by lifted families adapted to the maps on
surfaces without nodes, every pair `(n, U)` which controls compactness and every perturbation `λ` in general position controlled by it,
`Φ([α₁], …, [α_m])([β]) = ∫_{(S(∂̄_J, λ), ϑ)} γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m`. -/
theorem theorem_1_12_pairing_unique {k : ℕ} (hd : IsExpectedIndex m J₀ g c (k + 1 : ℕ)) :
    ∃! Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ),
      ∀ (J : AlmostComplexStructure E Q) (hJ : IsCompatible om J) (κ : Type) (A : κ → LiftedChart om m δ J)
        (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
        IsGWPairingAll hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ := by
  obtain ⟨Φ, h, hu⟩ := existsUnique_pairing_of_arcs hJ₀ h0 h1 hmono hlt g h3 c D (joinedByArcs hmono hlt) hd
  refine ⟨Φ, fun J hJ κ A hcov hest hA => ?_,
    fun Φ' h' => hu Φ' fun J hJ κ A hcov hest hA => (h' J hJ κ A hcov hest hA).toIsGWPairing⟩
  exact (h J hJ κ A hcov hest hA).all rfl
    (isIndexAt_gwSection (theorem_2_13 Unit) h0 h1 hmono hlt g c D A hcov hest ((isExpectedIndex_iff_of_isCompatible hJ₀ hJ m g c _).2 hd) rfl)
    (compact_solutionSet_gwSection (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A hcov hest)

set_option maxHeartbeats 1600000 in -- the orientations are unfolded
include hJ₀ in
/-- **Memoir Theorem 1.12 with the space of stable curves, index `0`: one map for all choices**, with the weighted signed counts of
`γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m`. -/
theorem theorem_1_12_pairing_unique_zero (hd : IsExpectedIndex m J₀ g c (0 : ℕ)) :
    ∃! Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ),
      ∀ (J : AlmostComplexStructure E Q) (hJ : IsCompatible om J) (κ : Type) (A : κ → LiftedChart om m δ J)
        (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
        IsGWPairingZeroAll hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ := by
  obtain ⟨Φ, h, hu⟩ := existsUnique_pairing_zero_of_arcs hJ₀ h0 h1 hmono hlt g h3 c D (joinedByArcs hmono hlt) hd
  refine ⟨Φ, fun J hJ κ A hcov hest hA => ?_,
    fun Φ' h' => hu Φ' fun J hJ κ A hcov hest hA => (h' J hJ κ A hcov hest hA).toIsGWPairingZero⟩
  exact (h J hJ κ A hcov hest hA).all rfl
    (isIndexAt_gwSection (theorem_2_13 Unit) h0 h1 hmono hlt g c D A hcov hest ((isExpectedIndex_iff_of_isCompatible hJ₀ hJ m g c _).2 hd) rfl)
    (compact_solutionSet_gwSection (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A hcov hest)

end GWMemoir.General
