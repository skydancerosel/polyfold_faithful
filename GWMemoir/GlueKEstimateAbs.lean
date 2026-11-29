import GWMemoir.GlueCompactZero
import GWMemoir.GlueThetaSmooth

/-!
# `GlueKEstimate` from a centre bound with an exponentially small remainder

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 5.5
(pp. 152–160), at the nodal constant map, `J` constant.

`GlueKCentre`: on every level `m` there are `C, C' ≥ 0`, `κ > 0` and `ρ` with
`‖K_a h‖ ≤ C ‖D h + K_a h‖ + C' e^{-κ R} ‖h‖` for `0 < |a| < a₀` with `R = φ(|a|) ≥ ρ`.
The remainder comes from the cut-off of the glued part near the two ends of the neck, where the
weight `e^{-δ'|s - R/2|}` of Proposition 4.16 with `δ' > δ_m` is `e^{-δ'R/2}` times that of `E_m`.

* `glueKEstimate_of_centre`: `GlueKCentre` gives `GlueKEstimate`.  Both sides of the bound
  vanish on the constants, so it applies to `h - c(h)`; `glueD_estimate` gives
  `‖h - c(h)‖ ≤ C_D ‖D h‖ ≤ C_D (‖D h + K_a h‖ + ‖K_a h‖)`, and for `C' C_D e^{-κR} ≤ ½` the
  last term is absorbed.
* `glueCompactZero_of_centre`: with `glueThetaScSmooth_std`, `GlueKCentre` gives
  `GlueCompactZero`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold
open Neck (glLength)

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **The centre bound with an exponentially small remainder**: on every level `m`,
`‖K_a h‖ ≤ C ‖D h + K_a h‖ + C' e^{-κ R} ‖h‖` for `0 < |a| < a₀` with `R = φ(|a|) ≥ ρ`. -/
def GlueKCentre : Prop :=
  ∀ m : ℕ, ∃ C C' κ ρ : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧ 0 < κ ∧ ∀ (a : ℂ) (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG),
    ρ ≤ glLength a → ∀ x : SE m,
      ‖(glueK J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0).toScOperator m x‖ ≤
        C * ‖(DD + (glueK J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0).toScOperator) m x‖ +
          C' * Real.exp (-(κ * glLength a)) * ‖x‖

/-- `e^{-κR} ≤ ε` for `R` large. -/
lemma exists_exp_le {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ ρ : ℝ, ∀ R, ρ ≤ R → Real.exp (-(κ * R)) ≤ ε := by
  refine ⟨-Real.log ε / κ, fun R hR => ?_⟩
  have h1 : -Real.log ε ≤ κ * R := by
    have := mul_le_mul_of_nonneg_left hR hκ.le
    rwa [mul_div_cancel₀ _ hκ.ne'] at this
  calc Real.exp (-(κ * R)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.2 (by linarith)
    _ = ε := Real.exp_log hε

/-- **`GlueKCentre` gives `GlueKEstimate`.** -/
theorem glueKEstimate_of_centre (hC : GlueKCentre J hsm G δ h0 hmono hA hδ hδ0 hG) :
    GlueKEstimate J hsm G δ h0 hmono hA hδ hδ0 hG := by
  intro m
  obtain ⟨C, C', κ, ρ, hC0, hC'0, hκ, hb⟩ := hC m
  obtain ⟨CD, hCD, hD⟩ := glueD_estimate J hsm G δ h0 hmono hA hδ hδ0 hG m
  obtain ⟨ρ', hρ'⟩ := exists_exp_le hκ (show 0 < 1 / (2 * (C' * CD + 1)) by positivity)
  refine ⟨2 * C + 1, glSmall (max ρ ρ'), glSmall_pos _, fun a ha ha0 har x => ?_⟩
  have hR : max ρ ρ' < glLength a := lt_glLength ha har
  set K := (glueK J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0).toScOperator
  set c := glueCstL J hsm G δ h0 hmono hA hδ hδ0 hG m (glueEllL J hsm G δ h0 hmono hA hδ hδ0 hG m x)
  set x' := x - c
  have hKc : K m c = 0 := by
    have h := glueKPlus_glueCst J hsm G δ h0 hmono hA hδ hδ0 hG a m
      (glueEllL J hsm G δ h0 hmono hA hδ hδ0 hG m x)
    rwa [glueKPlus_of J hsm G δ h0 hmono hA hδ hδ0 hG ⟨ha, ha0⟩] at h
  have hDc : DD m c = 0 := crScN_glueCst J hsm G δ h0 hmono hA hδ hδ0 hG m _
  have hKx : K m x' = K m x := by simp only [x', map_sub, hKc, sub_zero]
  have hPx : (DD + K) m x' = (DD + K) m x := by
    simp only [x', ScOperator.add_apply, map_sub, hKc, hDc, add_zero, sub_zero]
  have hDx : DD m x' = DD m x := by simp only [x', map_sub, hDc, sub_zero]
  have hell : glueEllL J hsm G δ h0 hmono hA hδ hδ0 hG m x' = 0 := by
    simp only [x', c, map_sub, glueEllL_cst, sub_self]
  have hx' : ‖x'‖ ≤ CD * ‖DD m x‖ := by
    have := hD x'
    rwa [hell, norm_zero, add_zero, hDx] at this
  have hb' := hb a ha ha0 (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hR)) x'
  rw [hKx, hPx] at hb'
  have he : Real.exp (-(κ * glLength a)) ≤ 1 / (2 * (C' * CD + 1)) :=
    hρ' _ (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hR))
  set P := ‖(DD + K) m x‖
  set k := ‖K m x‖
  have hDle : ‖DD m x‖ ≤ P + k := by
    have e : DD m x = (DD + K) m x - K m x := by
      simp only [ScOperator.add_apply, add_sub_cancel_right]
    rw [e]; exact norm_sub_le _ _
  have h1 : C' * Real.exp (-(κ * glLength a)) * ‖x'‖ ≤ (P + k) / 2 := by
    have hpos : 0 ≤ Real.exp (-(κ * glLength a)) := (Real.exp_pos _).le
    calc C' * Real.exp (-(κ * glLength a)) * ‖x'‖
        ≤ C' * Real.exp (-(κ * glLength a)) * (CD * (P + k)) := by
          gcongr; exact hx'.trans (mul_le_mul_of_nonneg_left hDle hCD)
      _ = (C' * CD) * Real.exp (-(κ * glLength a)) * (P + k) := by ring
      _ ≤ (C' * CD + 1) * (1 / (2 * (C' * CD + 1))) * (P + k) := by
          gcongr
          linarith
      _ = (P + k) / 2 := by field_simp
  have : k ≤ C * P + (P + k) / 2 := hb'.trans (by linarith)
  have hP : 0 ≤ P := norm_nonneg _
  change k ≤ (2 * C + 1) * P
  nlinarith

/-- **`GlueCompactZero` from `GlueKCentre`** (`glueThetaScSmooth_std` supplies the bound on
`hatScale a⁻¹`). -/
theorem glueCompactZero_of_centre (hC : GlueKCentre J hsm G δ h0 hmono hA hδ hδ0 hG) :
    GlueCompactZero J hsm G δ h0 hmono hA hδ hδ0 hG :=
  glueCompactZero_of_kEstimate J hsm G δ h0 hmono hA hδ hδ0 hG
    (glueThetaScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG)
    (glueKEstimate_of_centre J hsm G δ h0 hmono hA hδ hδ0 hG hC)

end Glue

end GWMemoir
