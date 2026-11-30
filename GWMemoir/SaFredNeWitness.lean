import GWMemoir.SaFredNeGerm

/-!
# Witness: the Cauchy–Riemann section of `K → O` is an sc-Fredholm section

For every almost complex structure `J` and every point `q`, with the weights
`δ_m = π - 1/(m+2)` (`nodeWeights`) and the standard cut-off, there are an atlas with the standard
neck charts and gluing data (`exists_glueAtlas_twoSpheres`) on which the Cauchy–Riemann section of
`K → O` is an sc-Fredholm section (Definition 3.1.16 of the book), and `O` has smooth points
`(a₀, 0)` with `a₀ ≠ 0` (`exists_smooth_fst_ne_zero`), where the germ is given by
`saSec_isScFredholmGerm2021_of_fst_ne_zero`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

section Points

variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OO" => saO J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **Smooth points `(a₀, 0)` of `O` with `a₀ ≠ 0`**: `a₀ = a₂/2`; `π_{a₀}0 = 0`. -/
theorem exists_smooth_fst_ne_zero :
    ∃ x : OO, x ∈ (saBase J hsm G δ h0 hmono hA hδ hδ0 hG).smoothSet ∧
      (x : (linFamDom SE) 0).1 ≠ 0 := by
  have hpos := saA2_pos hG
  set a₀ : ℂ := ((saA2 hG / 2 : ℝ) : ℂ) with ha₀
  have hnorm : ‖a₀‖ = saA2 hG / 2 := by
    rw [ha₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hne : a₀ ≠ 0 := fun h => by
    have := congrArg norm h
    rw [hnorm, norm_zero] at this
    linarith
  have hxO : (a₀, (0 : SE 0)) ∈ OO :=
    (mem_saO_iff J hsm G δ h0 hmono hA hδ hδ0 hG _).2 ⟨by rw [hnorm]; linarith, map_zero _⟩
  refine ⟨⟨(a₀, 0), hxO⟩, ?_, hne⟩
  refine (MPolyfold.mem_smoothSet_iff (isChart_retractChart _ _) (mem_univ _)).2 ?_
  refine (linFamDom SE).mem_smooth_iff.2 fun m => ⟨(a₀, 0), ?_⟩
  rw [linFamDom_toBase, map_zero]
  rfl

end Points

/-- **Witness for the sc-Fredholm section.** -/
theorem saFredNe_uncond (J : AlmostComplexStructure E Q) (q : Q) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A),
      (saBundle J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG).IsScFredholmSection2021
        (saSec J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) ∧
      ∃ x ∈ (saBase J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG).smoothSet,
        (x : (linFamDom (secScN J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).1 ≠ 0 := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := E) q
  exact ⟨A, hsm, G, hA, hG, saSec_isScFredholmSection2021 _ _ _ _ _ _ _ _ _ _,
    exists_smooth_fst_ne_zero J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 hG⟩

end GWMemoir
