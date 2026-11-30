import GWMemoir.SaNlAll
import GWMemoir.SaNlWitness
import GWMemoir.SaFredNeWitness

/-!
# Witness: the nonlinear Cauchy–Riemann section of `K → O` is an sc-Fredholm section

For every almost complex structure `J` on `E` with `Γ` invertible (`NcAnyData`) and every value
`e = u(y₀)` of the centre, with the weights `δ_m = π - 1/(m+2)` (`nodeWeights`), there are an atlas
with the standard neck charts and gluing data (`exists_glueAtlas_twoSpheres`) and data `N` with
`N.D = D` (`nreg_exists_ncNodeData`) on which the nonlinear section of `K → O` is an sc-Fredholm
section (`saNlSec_isScFredholmSection2021`), and `O` has smooth points `(a₀, 0)` with `a₀ ≠ 0`
(`exists_smooth_fst_ne_zero`).  `saNlAll_witness_nonconst` takes the nonconstant `J = ncNodeJ` on
`ℝ²` and a nonconstant centre, along which `J` takes two different values.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witness for the sc-Fredholm property of the nonlinear section, for every `J` and every value
of the centre.** -/
theorem saNlAll_witness (D : NcAnyData E) (e : E) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (N : NcNodeData E A),
      N.D = D ∧ N.u NcNodeData.y0 = e ∧ (∀ j, N.u (A.node j) = 0) ∧
      (saBundle N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG).IsScFredholmSection2021
        (saNlSec N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) ∧
      ∃ x ∈ (saBase N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG).smoothSet,
        (x : (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).1 ≠ 0 := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := E) (0 : E)
  obtain ⟨N, hND, hu0, hun, hχc⟩ := NcNodeData.nreg_exists_ncNodeData hA D e
  exact ⟨A, hsm, G, hA, hG, N, hND, hu0, hun,
    saNlSec_isScFredholmSection2021 N hsm G _ _ _ hA _ _ hG hχc,
    exists_smooth_fst_ne_zero N.D.acs hsm G _ _ _ hA _ _ hG⟩

/-- **Witness with a nonconstant `J`**: `J = ncNodeJ` on `ℝ²` and a nonconstant centre `u` along
which `J` takes two different values; the nonlinear section is an sc-Fredholm section of `K → O`,
and `O` has smooth points `(a₀, 0)` with `a₀ ≠ 0`. -/
theorem saNlAll_witness_nonconst :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (N : NcNodeData NcJR2 A),
      N.D = ncNodeJ ∧ (∃ y y', N.D.acs.J (N.u y) ≠ N.D.acs.J (N.u y')) ∧
      (saBundle N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG).IsScFredholmSection2021
        (saNlSec N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) ∧
      ∃ x ∈ (saBase N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG).smoothSet,
        (x : (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).1 ≠ 0 := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := NcJR2) (0 : NcJR2)
  obtain ⟨N, hND, hu0, hun, hχc⟩ := NcNodeData.nreg_exists_ncNodeData hA ncNodeJ ncNodeE
  obtain ⟨j, -⟩ := A.nodal_node s(Sum.inl (pt 2), Sum.inr (pt 2)) rfl (Sum.inl (pt 2))
    (Sym2.mem_mk_left _ _)
  refine ⟨A, hsm, G, hA, hG, N, hND, ⟨NcNodeData.y0, A.node j, ?_⟩,
    saNlSec_isScFredholmSection2021 N hsm G _ _ _ hA _ _ hG hχc,
    exists_smooth_fst_ne_zero N.D.acs hsm G _ _ _ hA _ _ hG⟩
  rw [hu0, hun j, hND]
  exact ncNodeJ_ne

end GWMemoir
