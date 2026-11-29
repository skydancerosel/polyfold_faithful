import GWMemoir.NcNodeDerMain

/-!
# A witness for Propositions 4.23 and 4.8 near a nonconstant nodal map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.23 (p. 118)
and 4.8 (p. 104), for the filled section of `GWMemoir.NcNodeFilled`.

The data of `exists_ncNodeData` already have a cut-off `χ` supported in a disc and off the
compact sets `polK j` of the neck charts, which contain the polar regions and the nodal points;
so `χ` vanishes near every point of `ncFrPol` (`ncDer_exists_ncNodeData`), the hypothesis of
`memoir_proposition_4_23_ncNode` and `memoir_proposition_4_8_ncNode`.

**`ncDer_witness`**: on `E = ℝ²`, for the almost complex structure of `ncNodeJ` and the weights
`nodeWeights`, there are an atlas with the standard neck charts, gluing data and data `N` with
`u` nonconstant and `J` not constant along `u`, for which the filled section
`f̃(a, η) = T_a η + Ñ(η)` satisfies Propositions 4.23 and 4.8 in memoir form.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcNodeData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (hA : IsStdNeck A)

include hA in
/-- **Data with a nonconstant map and a cut-off vanishing near the polar regions and the nodal
points**: for every `J` with `Γ` invertible and `e ∈ E` there are `N : NcNodeData E A` with this
`J`, `u(y₀) = e`, `u = 0` at the nodal points and `χ = 0` near every point of `ncFrPol`. -/
theorem ncDer_exists_ncNodeData (D : NcAnyData E) (e : E) :
    ∃ N : NcNodeData E A, N.D = D ∧ N.u y0 = e ∧ (∀ j, N.u (A.node j) = 0) ∧
      ∀ y ∈ ncFrPol A, ∀ᶠ y' in 𝓝 y, N.chi y' = 0 := by
  obtain ⟨i0, hi0⟩ := exists_disc_y0 hA
  set W : Set twoSpheres.S :=
    discSet (A.center i0) (A.ε i0) ∩ ⋂ j : Fin A.nn, (polK (A := A) j)ᶜ with hWdef
  have hW : IsOpen W := (isOpen_discSet _ _).inter
    (isOpen_iInter_of_finite fun j => (isCompact_polK hA j).isClosed.isOpen_compl)
  have hy0 : y0 ∈ W := ⟨hi0, mem_iInter.2 fun j h => y0_not_mem_hol hA j (polK_sub hA j h)⟩
  obtain ⟨f, -, hf⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) y0).mem_iff.1 (hW.mem_nhds hy0)
  have h1 : {y | f y = 1} ∈ 𝓝 y0 := f.eventuallyEq_one
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) y0).mem_iff.1 h1
  have hoff : ∀ y, y ∉ W → f y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hf h)
  refine ⟨⟨D, fun y => b y • e, b.contMDiff.smul contMDiff_const, ⟨f, f.contMDiff⟩,
    fun y => f.nonneg, fun y => f.le_one, fun y hy => ?_, i0, hf.trans inter_subset_left,
    fun j p hp => hoff _ fun h => (mem_iInter.1 h.2 j) (polar_mem_polK j hp)⟩, rfl, ?_,
    fun j => ?_, fun y hy => ?_⟩
  · have : b y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hb h)
    change b y • e = 0
    rw [this, zero_smul]
  · change b y0 • e = e
    rw [b.eq_one, one_smul]
  · have hn : f (A.node j) = 0 := hoff _ fun h => (mem_iInter.1 h.2 j) (node_mem_polK hA j)
    have : b (A.node j) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      have h' : f (A.node j) = 1 := hb h
      rw [hn] at h'
      exact zero_ne_one h'
    change b (A.node j) • e = 0
    rw [this, zero_smul]
  · obtain ⟨j, hj⟩ := ncFrPol_sub_polK hA hy
    have hnot : y ∉ tsupport f := fun h => (mem_iInter.1 (hf h).2 j) hj
    exact (notMem_tsupport_iff_eventuallyEq.1 hnot).mono fun _ h => h

end NcNodeData

open NcNodeData in
/-- **Witness**: on `E = ℝ²`, for the almost complex structure `J` of `ncNodeJ` and the weights
`nodeWeights`, there are an atlas with the standard neck charts, gluing data and data `N` with
`u` nonconstant, `J` not constant along `u` and `χ = 0` near the polar regions and the nodal
points, for which the filled section `f̃(a, η) = T_a η + Ñ(η)` satisfies Proposition 4.23 (with
`A = ℂ × 0`, `H = 0 × H^{3,δ₀}_c`) and Proposition 4.8 in memoir form. -/
theorem ncDer_witness :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (N : NcNodeData NcJR2 A),
      N.D = ncNodeJ ∧
      (∃ y y', N.u y ≠ N.u y') ∧
      (∃ y y', N.D.acs.J (N.u y) ≠ N.D.acs.J (N.u y')) ∧
      (∀ y ∈ ncFrPol A, ∀ᶠ y' in 𝓝 y, N.chi y' = 0) ∧
      Prop_4_23 (glueU N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (N.fN hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (linFamA (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG))
        (linFamH (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG))
        (N.isScSmooth_fN hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) ∧
      Prop_4_8 (glueU N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (N.fN hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := NcJR2) (0 : NcJR2)
  obtain ⟨N, hND, hu0, hun, hχ⟩ := ncDer_exists_ncNodeData hA ncNodeJ ncNodeE
  obtain ⟨j, -⟩ := A.nodal_node s(Sum.inl (pt 2), Sum.inr (pt 2)) rfl (Sum.inl (pt 2))
    (Sym2.mem_mk_left _ _)
  refine ⟨A, hsm, G, hA, hG, N, hND, ⟨y0, A.node j, by rw [hu0, hun j]; exact ncNodeE_ne⟩,
    ⟨y0, A.node j, ?_⟩, hχ, N.memoir_proposition_4_23_ncNode _ _ _ _ _ _ _ _ _ hχ,
    N.memoir_proposition_4_8_ncNode _ _ _ _ _ _ _ _ _ hχ⟩
  rw [hu0, hun j, hND]
  exact ncNodeJ_ne

end GWMemoir
