import GWMemoir.SaFibSection

/-!
# Witness: the fibre splicing and the strong bundle retract over `O`

For every almost complex structure `J` and every point `q`, with the weights
`δ_m = π - 1/(m+2)` (`nodeWeights`) and the standard cut-off, there are an atlas with the standard
neck charts and gluing data (`exists_glueAtlas_twoSpheres`) on which

* `Ŝ_F = (ρ, fibScN, {|a| < a₀})` is an sc-smooth splicing with `ρ_0 = id` whose core over
  `0 < |a| < a₀` is described by the core `K^Ŝ` of Theorem 2.50 (`memoir_theorem_2_50_fib`);
* `R((a, v), ξ) = ((a, π_a v), ρ_a ξ)` is a strong bundle retraction on `U ◁ fibScN`,
  `U = {|a| < a₂}`, `a₂ > 0`, and `K = R(U ◁ fibScN)` a local strong bundle retract;
* the parameters `0 < |a| < a₂` exist, so the description of `K` over `a ≠ 0`
  (`mem_saK_iff_of_ne`) is not vacuous, and over `a = 0` the fibre is all of `fibScN`.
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

/-- **Witness for the fibre splicing and the strong bundle retract over `O`.** -/
theorem saFib_uncond (J : AlmostComplexStructure E Q) (q : Q) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A),
      (∃ S : ScSplicing (ScBanach.const ℂ) (fibScN J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG) univ,
        S.V = {a | ‖a‖ < glA0 hG} ∧ 0 < glA0 hG ∧
        IsScRetract ((ScBanach.const ℂ).prod (fibScN J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) (univ ×ˢ univ)
          S.core) ∧
      IsStrongBundleRetraction
        (E := linFamDom (secScN J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG))
        (F := fibScN J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (saBU J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (saR J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) ∧
      IsStrongBundleRetract
        (E := linFamDom (secScN J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG))
        (F := fibScN J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) univ
        (saK J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) ∧
      0 < saA2 hG ∧ ∃ a : ℂ, a ≠ 0 ∧ ‖a‖ < saA2 hG := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := E) q
  obtain ⟨hpos, ⟨S, hV, -, hR, -⟩, -, -⟩ := memoir_theorem_2_50_fib J hsm G nodeWeights
    nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
  refine ⟨A, hsm, G, hA, hG, ⟨S, hV, hpos, hR⟩, saR_isStrongBundleRetraction _ _ _ _ _ _ _ _ _ _,
    saK_isStrongBundleRetract _ _ _ _ _ _ _ _ _ _, saA2_pos hG,
    ((saA2 hG / 2 : ℝ) : ℂ), ?_, ?_⟩
  · have := saA2_pos hG
    exact_mod_cast (by positivity : saA2 hG / 2 ≠ 0)
  · have := saA2_pos hG
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith

end GWMemoir
