import GWMemoir.GlueKScSmoothMain
import GWMemoir.GlueKGlued

/-!
# Propositions 4.23 and 4.8 near the nodal constant map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.23 (p. 118)
and 4.8 (p. 104), at the constant map `u ≡ q` from two spheres joined at a node, in the
coordinates `(a, η)`.

`GWMemoir.GlueKScSmoothMain` proves both from the uniform estimate `GlueKEstimate`, and
`GWMemoir.GlueKGlued` proves that estimate (`glueKEstimate_uncond`). Together:

* **`memoir_proposition_4_23_glue_std`**: Proposition 4.23 for the filled section `fGlue`,
  with `A = ℂ × 0` and `H = 0 × secScN`.
* **`memoir_proposition_4_8_glue_std`**: Proposition 4.8 for `fGlue`.

With `memoir_proposition_4_7_glue_std`, `memoir_proposition_4_11_glue_std` and
`memoir_proposition_4_25_glue_std`, the propositions of §4.2–§4.3 hold near the nodal constant
map without named inputs.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir

section NodalProps

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **Memoir Proposition 4.23, p. 118, near the nodal constant map**, with `A = ℂ × 0` and
`H = 0 × secScN`. -/
theorem memoir_proposition_4_23_glue_std :
    Prop_4_23 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG)
      (linFamA SE) (linFamH SE) (isScSmooth_fGlue_std J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  memoir_proposition_4_23_glue_of_kEstimate_std J hsm G δ h0 hmono hA hδ hδ0 hG
    (glueKEstimate_uncond J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- **Memoir Proposition 4.8, p. 104, in the coordinates `(a, η)` near the nodal constant
map.** -/
theorem memoir_proposition_4_8_glue_std :
    Prop_4_8 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  memoir_proposition_4_8_glue_of_kEstimate_std J hsm G δ h0 hmono hA hδ hδ0 hG
    (glueKEstimate_uncond J hsm G δ h0 hmono hA hδ hδ0 hG)

end NodalProps

end GWMemoir
