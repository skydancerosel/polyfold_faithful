import GWMemoir.SaFredGerm

/-!
# Witness: the Cauchy–Riemann section of `K → O` at the nodal point

For every almost complex structure `J` and every point `q`, with the weights
`δ_m = π - 1/(m+2)` (`nodeWeights`) and the standard cut-off, there are an atlas with the standard
neck charts and gluing data (`exists_glueAtlas_twoSpheres`) on which the Cauchy–Riemann section of
the strong bundle `K → O` is sc-smooth and regularizing, is an sc-Fredholm germ at the nodal point
`0`, vanishes there, and has there a linearization of index `dim E + 2`; and Proposition 4.8 holds
for `fGlue` on `U`.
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

/-- **Witness for the Cauchy–Riemann section of `K → O` at the nodal point.** -/
theorem saFred_uncond (J : AlmostComplexStructure E Q) (q : Q) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A),
      (saBundle J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG).IsScSmoothSection
        (saSec J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) ∧
      (∀ m, ∀ x ∈ (saBase J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG).levelSet m,
        saSec J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
            nodeWeights_spec.2.2 nodeWeights_spec.1 hG x ∈
          (saBundle J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
            nodeWeights_spec.2.2 nodeWeights_spec.1 hG).doubleLevel m (m + 1) →
        x ∈ (saBase J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG).levelSet (m + 1)) ∧
      (saBundle J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG).IsScFredholmGerm2021
        (saSec J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (saO0 J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) ∧
      ((saSec J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          (saO0 J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
            nodeWeights_spec.2.2 nodeWeights_spec.1 hG)).1 = 0) ∧
      (∃ hf : IsScSmooth (saBU J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
          (fGlue J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
            nodeWeights_spec.2.2 nodeWeights_spec.1 hG),
        IsScFredholm (derivOpAt hf (zero_mem_lvlSet_saBU _ _ _ _ _ _ _ _ _ _)
          (zero_mem_smoothLvl _ _ _ _ _ _ _ _ _ _)) ∧
        scIndex (derivOpAt hf (zero_mem_lvlSet_saBU _ _ _ _ _ _ _ _ _ _)
          (zero_mem_smoothLvl _ _ _ _ _ _ _ _ _ _)) = Module.finrank ℝ E + 2) ∧
      Prop_4_8 (saBU J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (fGlue J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := E) q
  obtain ⟨hf, h1, h2, -, -⟩ := saSec_index_zero J hsm G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
  exact ⟨A, hsm, G, hA, hG, saSec_isScSmoothSection _ _ _ _ _ _ _ _ _ _,
    saSec_regularizing _ _ _ _ _ _ _ _ _ _, saSec_isScFredholmGerm2021_zero _ _ _ _ _ _ _ _ _ _,
    saSec_zero _ _ _ _ _ _ _ _ _ _, ⟨hf, h1, h2⟩,
    memoir_proposition_4_8_saBU_std _ _ _ _ _ _ _ _ _ _⟩

end GWMemoir
