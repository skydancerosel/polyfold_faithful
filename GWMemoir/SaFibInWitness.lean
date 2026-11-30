import GWMemoir.SaFibInFill

/-!
# Witness: the filled version over `O`

For every almost complex structure `J` and every point `q`, with the weights
`δ_m = π - 1/(m+2)` (`nodeWeights`) and the standard cut-off, there are an atlas with the standard
neck charts and gluing data (`exists_glueAtlas_twoSpheres`) on which `fGlue` is a filled version
of the Cauchy–Riemann section of `K → O` (`memoir_proposition_4_8_filled_std`),
`saDbar x = (x, fGlue x)` on `O`, and `O` has points `(a, 0)` with `a ≠ 0`.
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

/-- **Witness for the filled version over `O`.** -/
theorem saFibIn_uncond (J : AlmostComplexStructure E Q) (q : Q) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A),
      IsFilledVersion
        (saBU_relOpen J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (saR_isStrongBundleRetraction J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (zero_mem_saBU J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (fun x => (saDbar J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG x).2)
        (fGlue J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) ∧
      (∀ x ∈ saO J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG,
        saDbar J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG x =
        (x, fGlue J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG x)) ∧
      ∃ a : ℂ, a ≠ 0 ∧ (a, 0) ∈ saO J hsm G nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := E) q
  have hpos := saA2_pos hG
  refine ⟨A, hsm, G, hA, hG, memoir_proposition_4_8_filled_std _ _ _ _ _ _ _ _ _ _,
    saDbar_eq_of_mem_saO _ _ _ _ _ _ _ _ _ _, ((saA2 hG / 2 : ℝ) : ℂ),
    by exact_mod_cast (by positivity : saA2 hG / 2 ≠ 0), ?_⟩
  rw [mem_saO_iff]
  refine ⟨?_, map_zero _⟩
  change ‖((saA2 hG / 2 : ℝ) : ℂ)‖ < saA2 hG
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  linarith

end GWMemoir
