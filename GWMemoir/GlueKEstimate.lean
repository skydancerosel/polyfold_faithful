import GWMemoir.GlueKEstimateAbs
import GWMemoir.GlueKEstimateAntiLvl

/-!
# `GlueKEstimate` and `GlueCompactZero` from the glued bound

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 5.5
(pp. 152–160), at the nodal constant map, `J` constant.

The anti-glued part of the centre bound is proved on every level (`glKE_anti_bound`):
`|c'| + ‖⊖_a(h)(· + R/2) - (1 - 2β)c'‖ ≤ C e^{-δ_m R/2} ‖(D + K_a) h‖` for `R ≥ 4`.  What remains
is the glued part, stated as `GlueKGlued`: on every level `m`,
`‖K_a h‖ ≤ C (‖(D + K_a) h‖ + e^{δ_m R/2} ‖(c', ⊖_a(h)(· + R/2) - (1 - 2β)c')‖) + C' e^{-κR} ‖h‖`
for `R = φ(|a|) ≥ ρ`.  In the proof of Proposition 5.5 this is the step where `K_a h`, which lives
on `|s - R/2| ≤ 2`, is written through the glued and anti-glued parts of `h`, and the glued part
there is bounded by Proposition 4.16 applied to `⊕̂_a((D + K_a) h)`.

* `glueKCentre_of_glued`: `GlueKGlued` gives `GlueKCentre`.
* `glueKEstimate_of_glued`, `glueCompactZero_of_glued`: hence `GlueKEstimate` and
  `GlueCompactZero`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold
open Neck (glLength glTwist isCutoff_stdCutoff)

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **The glued part of the centre bound** (proof of Memoir Proposition 5.5, pp. 152–160): on
every level `m`, `‖K_a h‖ ≤ C (‖(D + K_a) h‖ + e^{δ_m R/2} ‖(c', ⊖_a(h)(· + R/2) - (1 - 2β)c')‖) +
C' e^{-κR} ‖h‖` for `0 < |a| < a₀` with `R = φ(|a|) ≥ ρ`. -/
def GlueKGlued : Prop :=
  ∀ m : ℕ, ∃ C C' κ ρ : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧ 0 < κ ∧ ∀ (a : ℂ) (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG),
    ρ ≤ glLength a → ∀ x : SE m,
      ‖(glueK J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0).toScOperator m x‖ ≤
        C * (‖(DD + (glueK J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0).toScOperator) m x‖ +
          Real.exp (δ m * glLength a / 2) *
            ‖glKEAntiX δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A)
              (glNodeY A) m x.1‖) +
          C' * Real.exp (-(κ * glLength a)) * ‖x‖

/-- **`GlueKGlued` gives `GlueKCentre`**: the anti-glued term is absorbed by
`glKE_anti_bound`. -/
theorem glueKCentre_of_glued (hK : GlueKGlued J hsm G δ h0 hmono hA hδ hδ0 hG) :
    GlueKCentre J hsm G δ h0 hmono hA hδ hδ0 hG := by
  intro m
  obtain ⟨C, C', κ, ρ, hC, hC', hκ, hb⟩ := hK m
  obtain ⟨CA, hCA, hA'⟩ := glKE_anti_bound J hsm G δ h0 hmono hA hδ hδ0 hG m
  refine ⟨C * (1 + CA), C', κ, max ρ 4, by positivity, hC', hκ, fun a ha ha0 hR x => ?_⟩
  set P := ‖(DD + (glueK J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0).toScOperator) m x‖
  have h1 := hb a ha ha0 ((le_max_left _ _).trans hR) x
  have h2 := hA' a ha ha0 ((le_max_right _ _).trans hR) x
  have hE : Real.exp (δ m * glLength a / 2) * Real.exp (-(δ m * glLength a / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hEp := (Real.exp_pos (δ m * glLength a / 2)).le
  have h3 : Real.exp (δ m * glLength a / 2) *
      ‖glKEAntiX δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A)
        (glNodeY A) m x.1‖ ≤ CA * P := by
    calc _ ≤ Real.exp (δ m * glLength a / 2) *
          (CA * Real.exp (-(δ m * glLength a / 2)) * P) := by gcongr
      _ = CA * P * (Real.exp (δ m * glLength a / 2) * Real.exp (-(δ m * glLength a / 2))) := by
          ring
      _ = CA * P := by rw [hE, mul_one]
  calc _ ≤ _ := h1
    _ ≤ C * (P + CA * P) + C' * Real.exp (-(κ * glLength a)) * ‖x‖ := by gcongr
    _ = C * (1 + CA) * P + C' * Real.exp (-(κ * glLength a)) * ‖x‖ := by ring

/-- **`GlueKEstimate` from the glued part.** -/
theorem glueKEstimate_of_glued (hK : GlueKGlued J hsm G δ h0 hmono hA hδ hδ0 hG) :
    GlueKEstimate J hsm G δ h0 hmono hA hδ hδ0 hG :=
  glueKEstimate_of_centre J hsm G δ h0 hmono hA hδ hδ0 hG
    (glueKCentre_of_glued J hsm G δ h0 hmono hA hδ hδ0 hG hK)

/-- **`GlueCompactZero` from the glued part** (`glueThetaScSmooth_std` supplies the bound on
`hatScale a⁻¹`). -/
theorem glueCompactZero_of_glued (hK : GlueKGlued J hsm G δ h0 hmono hA hδ hδ0 hG) :
    GlueCompactZero J hsm G δ h0 hmono hA hδ hδ0 hG :=
  glueCompactZero_of_centre J hsm G δ h0 hmono hA hδ hδ0 hG
    (glueKCentre_of_glued J hsm G δ h0 hmono hA hδ hδ0 hG hK)

end Glue

end GWMemoir
