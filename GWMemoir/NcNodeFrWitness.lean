import GWMemoir.NcNodeFrFred
import GWMemoir.NcNodeWitness

/-!
# A witness for the variable-coefficient operators near the nodal constant map

The hypotheses of `GWMemoir.NcNodeFrFred` can be met with a coefficient `c` that is not `0`: on
`E = ℝ²`, with the atlas, the gluing data and the weights of `ncNode_witness`, the coefficient
`c(y) = f(y) N₀` with `f` a bump function in a disc away from the polar regions and the nodal
points and `N₀ ≠ 0`, `N₀² = 0`, so that `(1 + c)⁻¹ = 1 - c`.

* `ncFr_exists_bump`: a smooth function equal to `1` at a point, which vanishes near every point
  of the polar regions and at the nodal points.
* **`ncFr_witness`**: for these data, every operator `ξ ↦ T_a ξ + D(cξ)` (`ncFrFam`) is
  sc-Fredholm of index `2`, and on level `0` it is `T_a ξ + D(M_c ξ)`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

namespace NcNodeData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (hA : IsStdNeck A)

include hA in
lemma ncFrPol_sub_polK {y : twoSpheres.S} (hy : y ∈ ncFrPol A) : ∃ j, y ∈ polK (A := A) j := by
  rcases hy with ⟨j, p, hp, rfl⟩ | ⟨j, rfl⟩ | ⟨x, hx⟩
  · exact ⟨j, polar_mem_polK j hp⟩
  · exact ⟨j, node_mem_polK hA j⟩
  · obtain ⟨j, hj⟩ := A.nodal_node _ hx y (Sym2.mem_mk_right x y)
    exact ⟨j, hj ▸ node_mem_polK hA j⟩

include hA in
/-- **A bump function on a core**: smooth, `1` at `y₀`, and `0` near every point of the polar
regions and at the nodal points. -/
theorem ncFr_exists_bump : ∃ f : twoSpheres.S → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f ∧
    f y0 = 1 ∧ ∀ y ∈ ncFrPol A, ∀ᶠ y' in 𝓝 y, f y' = 0 := by
  obtain ⟨i0, hi0⟩ := exists_disc_y0 hA
  set W : Set twoSpheres.S :=
    discSet (A.center i0) (A.ε i0) ∩ ⋂ j : Fin A.nn, (polK (A := A) j)ᶜ with hWdef
  have hW : IsOpen W := (isOpen_discSet _ _).inter
    (isOpen_iInter_of_finite fun j => (isCompact_polK hA j).isClosed.isOpen_compl)
  have hy0 : y0 ∈ W := ⟨hi0, mem_iInter.2 fun j h => y0_not_mem_hol hA j (polK_sub hA j h)⟩
  obtain ⟨f, -, hf⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) y0).mem_iff.1 (hW.mem_nhds hy0)
  refine ⟨f, f.contMDiff, f.eq_one, fun y hy => ?_⟩
  obtain ⟨j, hj⟩ := ncFrPol_sub_polK hA hy
  have hnot : y ∉ tsupport f := fun h => (mem_iInter.1 (hf h).2 j) hj
  exact (notMem_tsupport_iff_eventuallyEq.1 hnot).mono fun _ h => h

end NcNodeData

/-! ## The witness on `ℝ²` -/

/-- `N₀ v = v₀ e₁`, with `N₀² = 0`. -/
def ncFrN0 : NcJR2 →L[ℝ] NcJR2 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

lemma ncFrN0_sq (v : NcJR2) : ncFrN0 (ncFrN0 v) = 0 := by
  simp [ncFrN0]

lemma ncFrN0_ne : ncFrN0 ≠ 0 := by
  intro h
  have := congrArg (fun L : NcJR2 →L[ℝ] NcJR2 => L (EuclideanSpace.single 0 1) 1) h
  simp [ncFrN0] at this

lemma ncFr_one_sub_mul (f : twoSpheres.S → ℝ) (y : twoSpheres.S) :
    (ContinuousLinearMap.id ℝ NcJR2 + -(f y • ncFrN0)).comp
        (ContinuousLinearMap.id ℝ NcJR2 + f y • ncFrN0) = ContinuousLinearMap.id ℝ NcJR2 := by
  ext1 v
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, ContinuousLinearMap.id_apply,
    _root_.neg_apply, ContinuousLinearMap.smul_apply, map_add, map_smul, ncFrN0_sq, smul_zero,
    add_zero]
  abel

lemma ncFr_one_add_mul (f : twoSpheres.S → ℝ) (y : twoSpheres.S) :
    (ContinuousLinearMap.id ℝ NcJR2 + f y • ncFrN0).comp
        (ContinuousLinearMap.id ℝ NcJR2 + -(f y • ncFrN0)) = ContinuousLinearMap.id ℝ NcJR2 := by
  ext1 v
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, ContinuousLinearMap.id_apply,
    _root_.neg_apply, ContinuousLinearMap.smul_apply, map_add, map_smul, map_neg, ncFrN0_sq,
    smul_zero, neg_zero, add_zero]
  abel

lemma ncFr_coreZ_zero {A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))} :
    NcFrCoreZ A (0 : twoSpheres.S → NcJR2 →L[ℝ] E2 →L[ℝ] NcJR2) :=
  ⟨fun _ _ _ _ _ => by simpa using contDiff_const, fun _ _ => rfl⟩

lemma ncFr_antiZ_zero (J₀ : NcJR2 →L[ℝ] NcJR2) :
    NcFrAntiZ J₀ (0 : twoSpheres.S → NcJR2 →L[ℝ] E2 →L[ℝ] NcJR2) := fun _ _ _ => by simp

open NcNodeData in
/-- **Witness**: on `E = ℝ²`, for the almost complex structure of `ncNodeJ` and the weights
`nodeWeights`, there are an atlas with the standard neck charts, gluing data and a smooth
coefficient `c ≠ 0` carried by a core, with `1 + c` invertible, such that for every `a` the
operator `ξ ↦ T_a ξ + D(cξ)` is sc-Fredholm of index `2`, and on level `0` it is
`T_a ξ + D(M_c ξ)`. -/
theorem ncFr_witness :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A)
      (c c' : twoSpheres.S → NcJR2 →L[ℝ] NcJR2) (hc : NcFrCoreMat A c) (hc' : NcFrCoreMat A c')
      (hcc : ∀ y, (ContinuousLinearMap.id ℝ NcJR2 + c' y).comp
        (ContinuousLinearMap.id ℝ NcJR2 + c y) = ContinuousLinearMap.id ℝ NcJR2)
      (hcc' : ∀ y, (ContinuousLinearMap.id ℝ NcJR2 + c y).comp
        (ContinuousLinearMap.id ℝ NcJR2 + c' y) = ContinuousLinearMap.id ℝ NcJR2),
      (∃ y, c y ≠ 0) ∧
      ∀ a : ℂ,
        IsScFredholm (ncFrFam ncNodeJ.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG hc hc' hcc hcc'
          ncFr_coreZ_zero (ncFr_antiZ_zero _) a) ∧
        scIndex (ncFrFam ncNodeJ.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG hc hc' hcc hcc'
          ncFr_coreZ_zero (ncFr_antiZ_zero _) a) = 2 ∧
        ∀ x, (ncFrFam ncNodeJ.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG hc hc' hcc hcc'
          ncFr_coreZ_zero (ncFr_antiZ_zero _) a 0 x).1 =
          (glueFam ncNodeJ.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
            nodeWeights_spec.2.2 nodeWeights_spec.1 hG a 0 x).1 +
          (linOpN twoSpheres_chartsOnto G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
            (ncNodeJ.acs.J 0) (ncFrMulL A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
              hc.1 0 x.1) +
            ncFrZerB A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
              (ncFr_coreZ_zero (A := A)).1 x.1) := by
  obtain ⟨A, hsm, G, hA, hG, -⟩ := ncNode_witness
  obtain ⟨f, hf, hf1, hf0⟩ := ncFr_exists_bump hA
  have hc : NcFrCoreMat A fun y => f y • ncFrN0 :=
    ⟨hf.smul contMDiff_const, fun y hy => (hf0 y hy).mono fun y' h => by
      change f y' • ncFrN0 = 0; rw [h, zero_smul]⟩
  have hc' : NcFrCoreMat A fun y => -(f y • ncFrN0) :=
    ⟨(hf.smul contMDiff_const).neg, fun y hy => (hf0 y hy).mono fun y' h => by
      change -(f y' • ncFrN0) = 0; rw [h, zero_smul, neg_zero]⟩
  refine ⟨A, hsm, G, hA, hG, _, _, hc, hc', ncFr_one_sub_mul f, ncFr_one_add_mul f,
    ⟨y0, by simp only [hf1, one_smul]; exact ncFrN0_ne⟩, fun a => ?_⟩
  obtain ⟨h1, h2⟩ := ncFrFam_isScFredholm ncNodeJ.acs hsm G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG hc hc'
    (ncFr_one_sub_mul f) (ncFr_one_add_mul f) ncFr_coreZ_zero (ncFr_antiZ_zero _) a
  refine ⟨h1, h2.trans (by simp), fun x => ?_⟩
  exact ncFrFam_zero_val ncNodeJ.acs hsm G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG hc hc'
    (ncFr_one_sub_mul f) (ncFr_one_add_mul f) ncFr_coreZ_zero (ncFr_antiZ_zero _) a x

end GWMemoir
