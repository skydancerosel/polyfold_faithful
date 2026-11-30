import GWMemoir.SaFibWitness
import GWMemoir.GlueKScSmoothMain
import GWMemoir.GlueKGlued

/-!
# The Cauchy–Riemann section over `O` without named inputs

`GWMemoir.SaFibSection` proves that `saDbar` is an sc-smooth section of the strong bundle
retract `K → O`, and Propositions 4.7, 4.25 and 4.23 for `fGlue` on `U = {|a| < a₂}`, from
`GlueKScSmooth` and `GlueCompactZero`. With the standard neck charts both hold
(`glueKScSmooth_std`, `glueCompactZero_uncond`), so:

* **`saDbar_isScSmoothSection_std`**: `saDbar` is an sc-smooth section of `K → O`;
* **`memoir_propositions_saBU_std`**: `R` is a strong bundle retraction, `saDbar` is an
  sc-smooth section, and Propositions 4.7, 4.25 and 4.23 hold for `fGlue` on `U`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "FG" => fGlue J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **The Cauchy–Riemann section is an sc-smooth section of `K → O`**, with the standard neck
charts. -/
theorem saDbar_isScSmoothSection_std :
    IsScSmoothSection (E := linFamDom SE) (F := SF) univ (saO J hsm G δ h0 hmono hA hδ hδ0 hG)
      (saK J hsm G δ h0 hmono hA hδ hδ0 hG) (saDbar J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  saDbar_isScSmoothSection J hsm G δ h0 hmono hA hδ hδ0 hG
    (glueKScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- **The strong bundle over `O` and Propositions 4.7, 4.25, 4.23 on `U`**, with the standard
neck charts. -/
theorem memoir_propositions_saBU_std :
    IsStrongBundleRetraction (E := linFamDom SE) (F := SF)
      (saBU J hsm G δ h0 hmono hA hδ hδ0 hG) (saR J hsm G δ h0 hmono hA hδ hδ0 hG) ∧
    IsScSmoothSection (E := linFamDom SE) (F := SF) univ (saO J hsm G δ h0 hmono hA hδ hδ0 hG)
      (saK J hsm G δ h0 hmono hA hδ hδ0 hG) (saDbar J hsm G δ h0 hmono hA hδ hδ0 hG) ∧
    ∃ hf : IsScSmooth (saBU J hsm G δ h0 hmono hA hδ hδ0 hG) (FG),
      Prop_4_7 (saBU J hsm G δ h0 hmono hA hδ hδ0 hG) (FG) ∧
      Prop_4_25 (saBU J hsm G δ h0 hmono hA hδ hδ0 hG) (FG) (linFamA SE) (linFamH SE) ∧
      Prop_4_23 (saBU J hsm G δ h0 hmono hA hδ hδ0 hG) (FG) (linFamA SE) (linFamH SE) hf := by
  obtain ⟨hR, hS, hf, h47, h425, h423⟩ := memoir_propositions_saBU J hsm G δ h0 hmono hA hδ hδ0
    hG (glueKScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG)
  exact ⟨hR, hS, hf, h47, h425,
    h423 (glueCompactZero_uncond J hsm G δ h0 hmono hA hδ hδ0 hG)⟩

end GWMemoir
