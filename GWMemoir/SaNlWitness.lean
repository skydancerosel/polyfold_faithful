import GWMemoir.SaNl

/-!
# Witness: the nonlinear Cauchy–Riemann section of `K → O`

For every almost complex structure `J` on `E` with `Γ` invertible (`NcAnyData`) and every value
`e = u(y₀)` of the centre, with the weights `δ_m = π - 1/(m+2)` (`nodeWeights`), there are an atlas
with the standard neck charts and gluing data (`exists_glueAtlas_twoSpheres`) and data `N` with
`N.D = D` (`nreg_exists_ncNodeData`) on which the nonlinear section of `K → O`

* is sc-smooth (`saNlSec_isScSmoothSection`),
* is an sc-Fredholm germ at `(0, 0)` (`saNlSec_isScFredholmGerm2021_zero`), with linearization of
  index `dim E + 2` there (`saNlSec_index_zero`),
* is sc-Fredholm as soon as it is an sc-Fredholm germ at the smooth points other than `(0, 0)`
  (`saNlSec_isScFredholmSection2021_iff`).

`e = 0` gives the nodal constant map; `saNl_witness_nonconst` takes the nonconstant `J = ncNodeJ`
on `ℝ²` and a nonconstant centre, along which `J` takes two different values.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witness for the nonlinear section, for every `J` and every value of the centre.** -/
theorem saNl_witness (D : NcAnyData E) (e : E) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (N : NcNodeData E A),
      N.D = D ∧ N.u NcNodeData.y0 = e ∧ (∀ j, N.u (A.node j) = 0) ∧
      (saBundle N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG).IsScSmoothSection
        (saNlSec N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) ∧
      (saBundle N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG).IsScFredholmGerm2021
        (saNlSec N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (saO0 N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) ∧
      ((saBundle N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG).IsScFredholmSection2021
        (saNlSec N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) ↔
        ∀ x ∈ (saBase N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
            nodeWeights_spec.2.2 nodeWeights_spec.1 hG).smoothSet,
          x ≠ saO0 N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
            nodeWeights_spec.2.2 nodeWeights_spec.1 hG →
          (saBundle N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
            nodeWeights_spec.2.2 nodeWeights_spec.1 hG).IsScFredholmGerm2021
          (saNlSec N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
            nodeWeights_spec.2.2 nodeWeights_spec.1 hG) x) := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := E) (0 : E)
  obtain ⟨N, hND, hu0, hun, hχc⟩ := NcNodeData.nreg_exists_ncNodeData hA D e
  exact ⟨A, hsm, G, hA, hG, N, hND, hu0, hun,
    saNlSec_isScSmoothSection N hsm G _ _ _ hA _ _ hG,
    saNlSec_isScFredholmGerm2021_zero N hsm G _ _ _ hA _ _ hG hχc,
    saNlSec_isScFredholmSection2021_iff N hsm G _ _ _ hA _ _ hG hχc⟩

/-- **Witness with a nonconstant `J`**: `J = ncNodeJ` on `ℝ²` and a nonconstant centre `u` along
which `J` takes two different values; the nonlinear section is sc-smooth and an sc-Fredholm germ at
`(0, 0)`. -/
theorem saNl_witness_nonconst :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (N : NcNodeData NcJR2 A),
      N.D = ncNodeJ ∧ (∃ y y', N.D.acs.J (N.u y) ≠ N.D.acs.J (N.u y')) ∧
      (saBundle N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG).IsScSmoothSection
        (saNlSec N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) ∧
      (saBundle N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG).IsScFredholmGerm2021
        (saNlSec N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (saO0 N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := NcJR2) (0 : NcJR2)
  obtain ⟨N, hND, hu0, hun, hχc⟩ := NcNodeData.nreg_exists_ncNodeData hA ncNodeJ ncNodeE
  obtain ⟨j, -⟩ := A.nodal_node s(Sum.inl (pt 2), Sum.inr (pt 2)) rfl (Sum.inl (pt 2))
    (Sym2.mem_mk_left _ _)
  refine ⟨A, hsm, G, hA, hG, N, hND, ⟨NcNodeData.y0, A.node j, ?_⟩,
    saNlSec_isScSmoothSection N hsm G _ _ _ hA _ _ hG,
    saNlSec_isScFredholmGerm2021_zero N hsm G _ _ _ hA _ _ hG hχc⟩
  rw [hu0, hun j, hND]
  exact ncNodeJ_ne

end GWMemoir
