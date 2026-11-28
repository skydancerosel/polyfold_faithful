import GWMemoir.GlueThetaReduction
import GWMemoir.ScSmoothHatAll

/-!
# Propositions 4.7, 4.8, 4.11, 4.23, 4.25 at the nodal constant map, with Theorem 2.50(2) proved

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179: Theorem 2.50, p. 52
(`π̂ : B_{1/2} ⊕ F → F` is sc-smooth), Propositions 4.7 (p. 102), 4.8 (p. 104), 4.11 (p. 106),
4.23 (p. 118) and 4.25 (p. 121).

`Neck.memoir_theorem_2_50_two` proves `MemoirTheorem250Two` for every cut-off, in particular for
`stdCutoff`.  The theorems of `GWMemoir.GlueThetaReduction` then hold without that hypothesis:

* `glueThetaScSmooth_std`: `GlueThetaScSmooth` (`(a, ξ) ↦ (1 - π̂_a) ξ` is sc-smooth on
  `{|a| < a₀} ⊂ ℂ ⊕ F`);
* `memoir_proposition_4_11_glue_K`, `isScSmooth_fGlue_K`, `glueCompactAt_of_ne_K`,
  `memoir_proposition_4_7_glue_K`, `memoir_proposition_4_25_glue_K`: from `GlueKScSmooth`;
* `memoir_proposition_4_23_glue_K`, `memoir_proposition_4_8_glue_K`: from `GlueKScSmooth` and
  `GlueCompactZero`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff)

section Props

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **`(a, ξ) ↦ (1 - π̂_a) ξ` is sc-smooth** on `{|a| < a₀} ⊂ ℂ ⊕ F`: Theorem 2.50(2)
(Memoir p. 52, `Neck.memoir_theorem_2_50_two`) with `glueTheta_of_memoirTheorem250Two`. -/
theorem glueThetaScSmooth_std : GlueThetaScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG :=
  glueTheta_of_memoirTheorem250Two J hsm G δ h0 hmono hA hδ hδ0 hG
    (Neck.memoir_theorem_2_50_two δ h0 hmono isCutoff_stdCutoff)

/-- **Memoir Proposition 4.11, p. 106, at the nodal constant map**, from `GlueKScSmooth`: the hat
gluing part `(a, η) ↦ D η + K_a η` and the hat anti-gluing part
`(a, η) ↦ (1 - π̂_a)(D η + K_a η)` are sc-smooth on `{|a| < a₀} ⊂ ℂ ⊕ E`. -/
theorem memoir_proposition_4_11_glue_K (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG) :
    IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (glueXi J hsm G δ h0 hmono hA hδ hδ0 hG) ∧
      IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG)
        (glueThetaMap J hsm G δ h0 hmono hA hδ hδ0 hG ∘ gluePair J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  memoir_proposition_4_11_glue_of_250 J hsm G δ h0 hmono hA hδ hδ0 hG hK
    (Neck.memoir_theorem_2_50_two δ h0 hmono isCutoff_stdCutoff)

/-- **The filled section is sc-smooth**, from `GlueKScSmooth` (Theorem 2.50(2), Memoir p. 52,
is proved). -/
theorem isScSmooth_fGlue_K (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG) :
    IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  isScSmooth_fGlue_of_250 J hsm G δ h0 hmono hA hδ hδ0 hG hK
    (Neck.memoir_theorem_2_50_two δ h0 hmono isCutoff_stdCutoff)

/-- Bullet (3) of Proposition 4.23 at a parameter `a₀ ≠ 0`, from `GlueKScSmooth`. -/
theorem glueCompactAt_of_ne_K (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG) {a₀ : ℂ}
    (ha : a₀ ≠ 0) (ha0 : ‖a₀‖ < glA0 hG) :
    LinFamCompactAt (glueFam J hsm G δ h0 hmono hA hδ hδ0 hG) (glA0 hG) a₀ :=
  glueCompactAt_of_ne_of_250 J hsm G δ h0 hmono hA hδ hδ0 hG hK
    (Neck.memoir_theorem_2_50_two δ h0 hmono isCutoff_stdCutoff) ha ha0

/-- **Memoir Proposition 4.7, p. 102, near the nodal constant map**, from `GlueKScSmooth`. -/
theorem memoir_proposition_4_7_glue_K (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG) :
    Prop_4_7 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  memoir_proposition_4_7_glue_of_250 J hsm G δ h0 hmono hA hδ hδ0 hG hK
    (Neck.memoir_theorem_2_50_two δ h0 hmono isCutoff_stdCutoff)

/-- **Memoir Proposition 4.23, p. 118, near the nodal constant map**, with `A = ℂ × 0`,
`H = 0 × secScN`, from `GlueKScSmooth` and `GlueCompactZero`. -/
theorem memoir_proposition_4_23_glue_K (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hZ : GlueCompactZero J hsm G δ h0 hmono hA hδ hδ0 hG) :
    Prop_4_23 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG)
      (linFamA SE) (linFamH SE) (isScSmooth_fGlue_K J hsm G δ h0 hmono hA hδ hδ0 hG hK) :=
  memoir_proposition_4_23_glue_of_250 J hsm G δ h0 hmono hA hδ hδ0 hG hK
    (Neck.memoir_theorem_2_50_two δ h0 hmono isCutoff_stdCutoff) hZ

/-- **Memoir Proposition 4.25, p. 121, near the nodal constant map**, from `GlueKScSmooth`. -/
theorem memoir_proposition_4_25_glue_K (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG) :
    Prop_4_25 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG)
      (linFamA SE) (linFamH SE) :=
  memoir_proposition_4_25_glue_of_250 J hsm G δ h0 hmono hA hδ hδ0 hG hK
    (Neck.memoir_theorem_2_50_two δ h0 hmono isCutoff_stdCutoff)

/-- **Memoir Proposition 4.8, p. 104, in the coordinates `(a, η)` near the nodal constant map**,
from `GlueKScSmooth` and `GlueCompactZero` (Proposition 5.5). -/
theorem memoir_proposition_4_8_glue_K (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hZ : GlueCompactZero J hsm G δ h0 hmono hA hδ hδ0 hG) :
    Prop_4_8 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  memoir_proposition_4_8_glue_of_250 J hsm G δ h0 hmono hA hδ hδ0 hG hK
    (Neck.memoir_theorem_2_50_two δ h0 hmono isCutoff_stdCutoff) hZ

end Props

end GWMemoir
