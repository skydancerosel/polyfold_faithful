import GWMemoir.SaQFred

/-!
# Witness: the nonlinear Cauchy–Riemann section over `O_r` is an sc-Fredholm section

For every almost complex structure `J` on `E` with `Γ` invertible (`NcAnyData`), every value
`e = u(y₀)` of the centre and every `r > 0`, with the weights `δ_m = π - 1/(m+2)`
(`nodeWeights`), there are an atlas with the standard neck charts and gluing data
(`exists_glueAtlas_twoSpheres`) and data `N` with `N.D = D` (`nreg_exists_ncNodeData`) on which
the nonlinear section restricted to the open part `O_r = {‖η‖ < r}` of `O` is an sc-Fredholm
section of `K|O_r → O_r` (`saNlSecOr_isScFredholmSection2021`), of index `dim E + 2` at every
smooth point of `O_r` (`saNlSecOr_index`).  `saQFred_witness_nonconst` takes the nonconstant
`J = ncNodeJ` on `ℝ²` and a nonconstant centre, along which `J` takes two different values.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witness for the sc-Fredholm property over `O_r`, for every `J`, every value of the centre
and every `r > 0`**, with the index `dim E + 2` at every smooth point of `O_r`. -/
theorem saQFred_witness (D : NcAnyData E) (e : E) {r : ℝ} (hr : 0 < r) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (N : NcNodeData E A),
      N.D = D ∧ N.u NcNodeData.y0 = e ∧ (∀ j, N.u (A.node j) = 0) ∧
      (saBundleOr N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG hr).IsScFredholmSection2021
        (saNlSecOr N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG r) ∧
      ∀ x ∈ (saBaseOr N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG hr).smoothSet,
        ∃ (e₁ : (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
            nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 1)
          (hx : e₁ ∈ (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
            nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)).lvlSet
            (glueU N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
              nodeWeights_spec.2.2 nodeWeights_spec.1 hG) 1)
          (hs : e₁ ∈ (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
            nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)).smoothLvl 1),
          IsScFredholm (derivOpAt (N.isScSmooth_fN hsm G nodeWeights nodeWeights_spec.1.le
            nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG) hx hs) ∧
          scIndex (derivOpAt (N.isScSmooth_fN hsm G nodeWeights nodeWeights_spec.1.le
            nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG) hx hs) =
            Module.finrank ℝ E + 2 := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := E) (0 : E)
  obtain ⟨N, hND, hu0, hun, hχc⟩ := NcNodeData.nreg_exists_ncNodeData hA D e
  refine ⟨A, hsm, G, hA, hG, N, hND, hu0, hun,
    saNlSecOr_isScFredholmSection2021 N hsm G _ _ _ hA _ _ hG hχc hr, fun x hx => ?_⟩
  obtain ⟨e₁, -, hx, hs, h⟩ := saNlSecOr_index N hsm G _ _ _ hA _ _ hG hχc hr x hx
  exact ⟨e₁, hx, hs, h⟩

/-- **Witness with a nonconstant `J`**: `J = ncNodeJ` on `ℝ²`, a nonconstant centre `u` along
which `J` takes two different values, and any `r > 0`; the nonlinear section restricted to `O_r`
is an sc-Fredholm section of `K|O_r → O_r`. -/
theorem saQFred_witness_nonconst {r : ℝ} (hr : 0 < r) :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (N : NcNodeData NcJR2 A),
      N.D = ncNodeJ ∧ (∃ y y', N.D.acs.J (N.u y) ≠ N.D.acs.J (N.u y')) ∧
      (saBundleOr N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG hr).IsScFredholmSection2021
        (saNlSecOr N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG r) := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := NcJR2) (0 : NcJR2)
  obtain ⟨N, hND, hu0, hun, hχc⟩ := NcNodeData.nreg_exists_ncNodeData hA ncNodeJ ncNodeE
  obtain ⟨j, -⟩ := A.nodal_node s(Sum.inl (pt 2), Sum.inr (pt 2)) rfl (Sum.inl (pt 2))
    (Sym2.mem_mk_left _ _)
  refine ⟨A, hsm, G, hA, hG, N, hND, ⟨NcNodeData.y0, A.node j, ?_⟩,
    saNlSecOr_isScFredholmSection2021 N hsm G _ _ _ hA _ _ hG hχc hr⟩
  rw [hu0, hun j, hND]
  exact ncNodeJ_ne

end GWMemoir
