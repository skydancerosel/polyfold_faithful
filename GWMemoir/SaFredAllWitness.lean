import GWMemoir.SaFredAll

/-!
# Witness: the sc-Fredholm germ on the slice `a = 0`

For every almost complex structure `J` and every point `q`, with the weights
`δ_m = π - 1/(m+2)` (`nodeWeights`) and the standard cut-off, there are an atlas with the standard
neck charts and gluing data (`exists_glueAtlas_twoSpheres`) on which the Cauchy–Riemann section of
`K → O` is an sc-Fredholm germ at every smooth point `(0, η₀)` of `O`.  When `dim E > 0` these
points are not only the nodal point: a non-zero element `η₀` of the kernel of
`D = T_0` (index `dim E > 0`) is smooth, and `(0, η₀)` is a smooth point of `O` other than `0`
(`exists_smooth_fst_eq_zero_ne`).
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

/-- **Smooth points `(0, η₀) ≠ 0` of `O`**: for `dim E > 0`, `D = T_0` has index `dim E > 0`,
so its kernel contains some `η₀ ≠ 0`, which is smooth; `(0, η₀)` lies in `O` since `π_0 = 1`. -/
theorem exists_smooth_fst_eq_zero_ne (hE : 0 < Module.finrank ℝ E) :
    ∃ x : OO, x ∈ (saBase J hsm G δ h0 hmono hA hδ hδ0 hG).smoothSet ∧
      (x : (linFamDom SE) 0).1 = 0 ∧ x ≠ saO0 J hsm G δ h0 hmono hA hδ hδ0 hG := by
  obtain ⟨⟨s⟩, hind⟩ := glueFam_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG 0
  have := s.finite_K
  have hK : 0 < Module.finrank ℝ s.K := by
    have h1 := s.index_eq
    rw [hind] at h1
    unfold ScFredholmSplitting.index at h1
    omega
  obtain ⟨η, hη, hη0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.1 hK)
  have hηs : η ∈ (SE).smooth := s.K_le_smooth hη
  have hxO : ((0 : ℂ), η) ∈ OO :=
    (mem_saO_iff J hsm G δ h0 hmono hA hδ hδ0 hG _).2
      ⟨by rw [norm_zero]; exact saA2_pos hG,
        saProj_zero J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff η⟩
  refine ⟨⟨((0 : ℂ), η), hxO⟩, ?_, rfl, fun h => hη0 ?_⟩
  · refine (MPolyfold.mem_smoothSet_iff (isChart_retractChart _ _) (mem_univ _)).2 ?_
    refine (linFamDom SE).mem_smooth_iff.2 fun m => ?_
    obtain ⟨y, hy⟩ := (SE).mem_smooth_iff.1 hηs m
    refine ⟨((0 : ℂ), y), ?_⟩
    rw [linFamDom_toBase, hy]
    rfl
  · have := congrArg (fun z : OO => (z : (linFamDom SE) 0).2) h
    exact this

end Points

/-- **Witness for the sc-Fredholm germ on the slice `a = 0`.** -/
theorem saFredAll_uncond (J : AlmostComplexStructure E Q) (q : Q) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A),
      (∀ x ∈ (saBase J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG).smoothSet,
        (x : (linFamDom (secScN J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).1 = 0 →
        (saBundle J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
            nodeWeights_spec.2.2 nodeWeights_spec.1 hG).IsScFredholmGerm2021
          (saSec J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
            nodeWeights_spec.2.2 nodeWeights_spec.1 hG) x) ∧
      (0 < Module.finrank ℝ E →
        ∃ x ∈ (saBase J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
            nodeWeights_spec.2.2 nodeWeights_spec.1 hG).smoothSet,
          (x : (linFamDom (secScN J hsm G nodeWeights nodeWeights_spec.1.le
            nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).1 = 0 ∧
          x ≠ saO0 J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
            nodeWeights_spec.2.2 nodeWeights_spec.1 hG) := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := E) q
  refine ⟨A, hsm, G, hA, hG, fun x hx hx1 => ?_, fun hE => ?_⟩
  · exact saSec_isScFredholmGerm2021_of_fst_eq_zero _ _ _ _ _ _ _ _ _ _ x hx hx1
  · obtain ⟨x, hx, hx1, hne⟩ := exists_smooth_fst_eq_zero_ne J hsm G nodeWeights
      nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG hE
    exact ⟨x, hx, hx1, hne⟩

end GWMemoir
