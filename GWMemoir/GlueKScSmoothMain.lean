import GWMemoir.GlueKScSmoothSum
import GWMemoir.GlueKScSmoothB
import GWMemoir.GlueThetaSmooth
import GWMemoir.GlueCompactZero

/-!
# `GlueKScSmooth`, and Propositions 4.7, 4.8, 4.11, 4.23, 4.25 without it

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and
Propositions 4.7 (p. 102), 4.8 (p. 104), 4.11 (p. 106), 4.23 (p. 118), 4.25 (p. 121), at the
constant map `u ≡ q` from two spheres joined at a node.

* **`glueKBase_isScSmooth`**: `(a, η) ↦ K_a η` is sc-smooth on `{|a| < a₀}` into `F` (with
  `K_0 = 0`).  By `glueKBase_eq_sum` it is `∑_k L_k ∘ (∑_i t_i(c(a)))`, a finite sum of families
  in the class of `GWMemoir.ScSmoothHatAllFam` (`isScFam_gkFam`); at `a = 0` the terms vanish with
  the decay `e^{-(δ_{m+1} - δ_m) R/2}` (`dec_of_loc`, `fam0K_famC`).
* **`glueKScSmooth_std`**: `GlueKScSmooth`, with part (b) (`isSc0_glueKMap`).
* The theorems of `GWMemoir.GlueThetaSmooth` without `GlueKScSmooth`:
  `memoir_proposition_4_11_glue_std`, `isScSmooth_fGlue_std`, `glueCompactAt_of_ne_std`,
  `memoir_proposition_4_7_glue_std`, `memoir_proposition_4_25_glue_std`; and Propositions 4.23
  and 4.8 with `GlueKEstimate` as the only input: `memoir_proposition_4_23_glue_of_kEstimate_std`,
  `memoir_proposition_4_8_glue_of_kEstimate_std`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff)

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **Part (a) of `GlueKScSmooth`**: `(a, η) ↦ K_a η` is sc-smooth on `{|a| < a₀}` into `F`. -/
theorem glueKBase_isScSmooth :
    IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (glueKBase J hsm G δ h0 hmono hA hδ hδ0 hG) := by
  have hU : IsScDomain (linFamDom SE) (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) := isScDomain_linFamU
  have hk : ∀ k, IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG)
      (Neck.famMap (gkFam J hsm G δ h0 hmono hA hδ hδ0 hG k)) := fun k =>
    IsScSmooth.of_subset hU
      (fun p (hp : ‖p.1‖ < glA0 hG) => (show ‖ContinuousLinearMap.id ℝ ℂ p.1‖ < 1 / 2 from
        lt_of_lt_of_le hp (glA0_le_half hG)))
      fun n => (isScFam_gkFam J hsm G δ h0 hmono hA hδ hδ0 hG k n).isSck (Neck.isOpen_ballπ _)
  exact (IsScSmooth.finsetSum hU Finset.univ fun k _ => hk k).congr hU fun p hp =>
    (glueKBase_eq_sum J hsm G δ h0 hmono hA hδ hδ0 hG p hp).symm

/-- **`GlueKScSmooth` holds**: the `β_a'` terms `K_a` are sc-smooth in `(a, η)` on `{|a| < a₀}`,
and sc⁰ into `F¹` on `0 < |a| < a₀`. -/
theorem glueKScSmooth_std : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG :=
  ⟨glueKBase_isScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG,
    isSc0_glueKMap J hsm G δ h0 hmono hA hδ hδ0 hG⟩

/-- **Memoir Proposition 4.11, p. 106, at the nodal constant map**: the hat gluing part
`(a, η) ↦ D η + K_a η` and the hat anti-gluing part `(a, η) ↦ (1 - π̂_a)(D η + K_a η)` are
sc-smooth on `{|a| < a₀} ⊂ ℂ ⊕ E`. -/
theorem memoir_proposition_4_11_glue_std :
    IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (glueXi J hsm G δ h0 hmono hA hδ hδ0 hG) ∧
      IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG)
        (glueThetaMap J hsm G δ h0 hmono hA hδ hδ0 hG ∘ gluePair J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  memoir_proposition_4_11_glue_K J hsm G δ h0 hmono hA hδ hδ0 hG
    (glueKScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- **The filled section is sc-smooth** on `{|a| < a₀} ⊂ ℂ ⊕ E`. -/
theorem isScSmooth_fGlue_std :
    IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  isScSmooth_fGlue_K J hsm G δ h0 hmono hA hδ hδ0 hG
    (glueKScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- Bullet (3) of Proposition 4.23 at a parameter `a₀ ≠ 0`. -/
theorem glueCompactAt_of_ne_std {a₀ : ℂ} (ha : a₀ ≠ 0) (ha0 : ‖a₀‖ < glA0 hG) :
    LinFamCompactAt (glueFam J hsm G δ h0 hmono hA hδ hδ0 hG) (glA0 hG) a₀ :=
  glueCompactAt_of_ne_K J hsm G δ h0 hmono hA hδ hδ0 hG
    (glueKScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG) ha ha0

/-- **Memoir Proposition 4.7, p. 102, near the nodal constant map.** -/
theorem memoir_proposition_4_7_glue_std :
    Prop_4_7 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  memoir_proposition_4_7_glue_K J hsm G δ h0 hmono hA hδ hδ0 hG
    (glueKScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- **Memoir Proposition 4.25, p. 121, near the nodal constant map.** -/
theorem memoir_proposition_4_25_glue_std :
    Prop_4_25 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG)
      (linFamA SE) (linFamH SE) :=
  memoir_proposition_4_25_glue_K J hsm G δ h0 hmono hA hδ hδ0 hG
    (glueKScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- **Memoir Proposition 4.23, p. 118, near the nodal constant map**, with `A = ℂ × 0`,
`H = 0 × secScN`, from `GlueKEstimate` alone. -/
theorem memoir_proposition_4_23_glue_of_kEstimate_std
    (hKE : GlueKEstimate J hsm G δ h0 hmono hA hδ hδ0 hG) :
    Prop_4_23 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG)
      (linFamA SE) (linFamH SE) (isScSmooth_fGlue_std J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  memoir_proposition_4_23_glue_of_kEstimate J hsm G δ h0 hmono hA hδ hδ0 hG _
    (glueKScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG)
    (glueThetaScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG) hKE

/-- **Memoir Proposition 4.8, p. 104, in the coordinates `(a, η)` near the nodal constant map**,
from `GlueKEstimate` alone. -/
theorem memoir_proposition_4_8_glue_of_kEstimate_std
    (hKE : GlueKEstimate J hsm G δ h0 hmono hA hδ hδ0 hG) :
    Prop_4_8 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  memoir_proposition_4_8_glue_of_kEstimate J hsm G δ h0 hmono hA hδ hδ0 hG
    (glueKScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG)
    (glueThetaScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG) hKE

end Main

end GWMemoir
