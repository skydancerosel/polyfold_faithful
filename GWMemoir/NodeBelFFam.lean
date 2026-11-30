import GWMemoir.NodeBelPDiff

/-!
# Step 7 for families of almost complex structures on S²

A family t ↦ K_t of almost complex structures on S² is jointly smooth when the field
(t, y) ↦ K_t(y) on ℝ × S², read in tangent coordinates, is C^∞ (`nodeBelF_Smooth`, the
parametric form of the field `smooth` of `AlmostComplexStructure`). The chart change of
`nodeBelK_kChart_smooth` with a parameter turns such a family into a smooth family of chart forms
k(t, z) on ℝ × ℂ, and the converse construction gives every such chart family as a jointly
smooth family on S². With `nodeBelP_step7_partial` this gives step 7 for families on S².

* `nodeBelF_Smooth`: joint smoothness of a family on S².
* **`nodeBelF_kChart_smooth`**: for a jointly smooth family, k(t, z) = Dχ ∘ K_t(χ⁻¹ z) ∘ Dχ⁻¹ is
  C^∞ on ℝ × ℂ; `nodeBelF_far`: if each K_t is j outside χ⁻¹ of a disc, k = i outside the disc.
* `nodeBelF_J`, **`nodeBelF_J_smooth`**, `nodeBelF_acs`, `nodeBelF_acs_smooth`: conversely, for k
  smooth on ℝ × ℂ, a complex structure at every point and i outside a disc, the field
  Dχ⁻¹ ∘ k(t, χ y) ∘ Dχ (and j at ∞) is a jointly smooth family on S², j outside χ⁻¹ of the
  disc (`nodeBelF_acs_far`), with chart forms k(t, ·) (`nodeBelF_acs_kChart`).
* **`nodeBelF_step7_partial`**: for a jointly smooth family K_t, each j outside χ⁻¹ of the disc
  of radius R, with μ_t = μ_{k_t} small in C^m: t ↦ ψ_{μ_t}(z) is differentiable with
  derivative D_{μ_t}ψ(μ̇_t)(z), κ(t) = Nψ_{μ_t}(κ₀) is C¹, and for κ₀ ≠ 0, 1 the lift Φ_t of
  Nψ_{μ_t} has Φ_t^* j = K_t and Φ_t : (S², K_t, P(κ₀)) ≅ S(κ(t)).
* Witnesses `nodeBelF_witness`, `nodeBelF_witness_concl`: the family with chart forms
  k_{sin t · μ₀(z)}, jointly smooth, with μ̇_0 = μ₀ ≠ 0, and K_t = Φ_t^* j for t ∈ [−1, 1].
-/

set_option linter.unusedSectionVars false

open scoped Topology ContDiff Manifold NNReal SchwartzMap
open Set Function Filter Metric Complex

noncomputable section

namespace GWMemoir

/-! ## 1. Joint smoothness of a family of almost complex structures -/

/-- **Joint smoothness** of a family `t ↦ K_t` of almost complex structures on `S²`: the field
`(t, y) ↦ K_t(y)` on `ℝ × S²`, read in tangent coordinates, is `C^∞` at every point. -/
def nodeBelF_Smooth (K : ℝ → AlmostComplexStructure E2 S2) : Prop :=
  ∀ p₀ : ℝ × S2, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2 →L[ℝ] E2) ∞
    (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) Prod.snd Prod.snd
      (fun p : ℝ × S2 => (K p.1).J p.2) p₀) p₀

/-! ## 2. The parametric chart change -/

/-- **The parametric chart change**: for a jointly smooth family `K_t`, the chart forms
`k(t, z) = Dχ ∘ K_t(χ⁻¹ z) ∘ Dχ⁻¹` form a smooth field on `ℝ × ℂ`. -/
theorem nodeBelF_kChart_smooth {K : ℝ → AlmostComplexStructure E2 S2} (hK : nodeBelF_Smooth K) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => nodeBel_kChart (K p.1) p.2) := by
  refine contDiff_iff_contDiffAt.2 fun p₀ => ?_
  obtain ⟨t₀, z₀⟩ := p₀
  rw [← contMDiffAt_iff_contDiffAt]
  have hτ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (nodeU_chart.symm : ℂ → S2) :=
    contMDiff_holChart_symm (-1) (by norm_num)
  have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) ∞ (Prod.snd : ℝ × ℂ → ℂ) (t₀, z₀) :=
    contDiff_snd.contMDiff.contMDiffAt
  have hfst : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × ℂ → ℝ) (t₀, z₀) :=
    contDiff_fst.contMDiff.contMDiffAt
  have hA : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2 →L[ℝ] ℂ) ∞
      (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (nodeU_chart.symm : ℂ → S2)
        (fun z => nodeU_chart (nodeU_chart.symm z))
        (fun z => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart (nodeU_chart.symm z)) z₀) z₀ := by
    have hf : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞
        (Function.uncurry fun _ : ℂ => (nodeU_chart : S2 → ℂ)) (z₀, nodeU_chart.symm z₀) :=
      (contMDiffAt_holChart (-1) (by norm_num) (holChart_symm_mem (-1) (by norm_num) z₀)).comp
        (z₀, nodeU_chart.symm z₀) contMDiffAt_snd
    exact ContMDiffAt.mfderiv (fun _ : ℂ => (nodeU_chart : S2 → ℂ)) _ hf (hτ z₀)
      top_add_one_le
  have hC : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] E2) ∞
      (inTangentCoordinates 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) id (fun z => nodeU_chart.symm z)
        (fun z => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (nodeU_chart.symm : ℂ → S2) z) z₀) z₀ :=
    (hτ z₀).mfderiv_const top_add_one_le
  have hg : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) ∞
      (fun p : ℝ × ℂ => ((p.1, nodeU_chart.symm p.2) : ℝ × S2)) (t₀, z₀) :=
    hfst.prodMk ((hτ z₀).comp (t₀, z₀) hsnd)
  have hB : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E2 →L[ℝ] E2) ∞
      (fun p : ℝ × ℂ => inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) Prod.snd Prod.snd
        (fun q : ℝ × S2 => (K q.1).J q.2) (t₀, nodeU_chart.symm z₀)
        (p.1, nodeU_chart.symm p.2)) (t₀, z₀) :=
    (hK (t₀, nodeU_chart.symm z₀)).comp (t₀, z₀) hg
  have hABC := (hA.comp (t₀, z₀) hsnd).clm_comp (hB.clm_comp (hC.comp (t₀, z₀) hsnd))
  refine hABC.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ p in 𝓝 (t₀, z₀), nodeU_chart.symm p.2 ∈
      (chartAt E2 (nodeU_chart.symm z₀)).source :=
    ((hτ.continuous.comp continuous_snd).continuousAt).preimage_mem_nhds
      ((chartAt E2 (nodeU_chart.symm z₀)).open_source.mem_nhds (mem_chart_source E2 _))
  filter_upwards [h2] with p hz
  obtain ⟨t, z⟩ := p
  have hu : ∀ w : ℂ, w ∈ (chartAt ℂ z₀).source := fun w => by
    rw [chartAt_self_eq]; exact mem_univ w
  have e1 := inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℂ)) (x₀ := z₀) (x := z)
    (nodeU_chart.symm : ℂ → S2) (fun z => nodeU_chart (nodeU_chart.symm z))
    (fun z => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart (nodeU_chart.symm z)) hz (hu _)
  have e2 := inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2))
    (x₀ := ((t₀, nodeU_chart.symm z₀) : ℝ × S2)) (x := ((t, nodeU_chart.symm z) : ℝ × S2))
    Prod.snd Prod.snd (fun q : ℝ × S2 => (K q.1).J q.2) hz hz
  have e3 := inTangentCoordinates_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E2)) (x₀ := z₀) (x := z)
    id (fun z => nodeU_chart.symm z)
    (fun z => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (nodeU_chart.symm : ℂ → S2) z) (hu _) hz
  have key : nodeBel_kChart (K t) z =
      (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (nodeU_chart.symm : ℂ → S2)
        (fun z => nodeU_chart (nodeU_chart.symm z))
        (fun z => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart (nodeU_chart.symm z)) z₀ z).comp
      ((inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) Prod.snd Prod.snd
        (fun q : ℝ × S2 => (K q.1).J q.2) (t₀, nodeU_chart.symm z₀)
        (t, nodeU_chart.symm z)).comp
      (inTangentCoordinates 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) id (fun z => nodeU_chart.symm z)
        (fun z => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (nodeU_chart.symm : ℂ → S2) z) z₀ z)) := by
    rw [e1, e2, e3]
    set y := nodeU_chart.symm z
    set y₀ := nodeU_chart.symm z₀
    have hcc : ∀ w : E2, (tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 y₀)
        (achart E2 y) y ((tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 y)
          (achart E2 y₀) y w) = w := fun w => by
      rw [(tangentBundleCore 𝓘(ℝ, E2) S2).coordChange_comp (achart E2 y) (achart E2 y₀)
        (achart E2 y) y ⟨⟨mem_chart_source E2 y, hz⟩, mem_chart_source E2 y⟩,
        (tangentBundleCore 𝓘(ℝ, E2) S2).coordChange_self (achart E2 y) y
          (mem_chart_source E2 y)]
    refine ContinuousLinearMap.ext fun v => ?_
    change nodeBel_kChart (K t) z v =
      (tangentBundleCore 𝓘(ℝ, ℂ) ℂ).coordChange (achart ℂ (nodeU_chart y))
        (achart ℂ (nodeU_chart y₀)) (nodeU_chart y)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart y
          ((tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 y₀) (achart E2 y) y
          ((tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 y) (achart E2 y₀) y
          ((K t).J y ((tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 y₀) (achart E2 y) y
          ((tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 y) (achart E2 y₀) y
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (nodeU_chart.symm : ℂ → S2) z
          ((tangentBundleCore 𝓘(ℝ, ℂ) ℂ).coordChange (achart ℂ z₀) (achart ℂ z) z v))))))))
    rw [tangentBundleCore_coordChange_model_space, tangentBundleCore_coordChange_model_space,
      hcc]
    exact congrArg (fun w => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart y ((K t).J y w)) (hcc _).symm
  exact key

/-- If each `K_t` is `j` outside `χ⁻¹` of the disc of radius `R`, the chart forms are `i`
outside the disc. -/
lemma nodeBelF_far {K : ℝ → AlmostComplexStructure E2 S2} {R : ℝ}
    (hK : ∀ t, ∀ y : S2, y ≠ -pt 2 → R < ‖nodeU_chart y‖ → (K t).J y = jStdMap y) :
    ∀ t z, R < ‖z‖ → nodeBel_kChart (K t) z = nodeBel_Jc := fun t =>
  nodeBelK_far (hK t)

/-! ## 3. The converse: a family on `S²` from a family of chart forms -/

open Classical in
/-- The field on `S²` with chart form `k(t, ·)`: `Dχ⁻¹ ∘ k(t, χ y) ∘ Dχ` at `y ≠ ∞`, and `j`
at `∞`. -/
def nodeBelF_J (k : ℝ × ℂ → ℂ →L[ℝ] ℂ) (t : ℝ) (y : S2) : E2 →L[ℝ] E2 :=
  if y = -pt 2 then jStdMap y else
    (DtauS (-1) (by norm_num) (nodeU_chart y)).comp
      ((k (t, nodeU_chart y)).comp (DsigS (-1) (by norm_num) y))

lemma nodeBelF_J_ne (k : ℝ × ℂ → ℂ →L[ℝ] ℂ) (t : ℝ) {y : S2} (hy : y ≠ -pt 2) :
    nodeBelF_J k t y = (DtauS (-1) (by norm_num) (nodeU_chart y)).comp
      ((k (t, nodeU_chart y)).comp (DsigS (-1) (by norm_num) y)) := by
  rw [nodeBelF_J, if_neg hy]

lemma nodeBelF_DsigS_DtauS {y : S2} (hy : y ≠ -pt 2) (w : ℂ) :
    DsigS (-1) (by norm_num) y (DtauS (-1) (by norm_num) (nodeU_chart y) w) = w := by
  have h := DsigS_DtauS (-1) (by norm_num) (nodeU_chart y) w
  rwa [nodeSa_chi_symm_chi hy] at h

lemma nodeBelF_DtauS_DsigS {y : S2} (hy : y ≠ -pt 2) (v : E2) :
    DtauS (-1) (by norm_num) (nodeU_chart y) (DsigS (-1) (by norm_num) y v) = v := by
  have h := DtauS_DsigS (-1) (by norm_num) (nodeU_chart y) v
  rwa [nodeSa_chi_symm_chi hy] at h

lemma nodeBelF_J_sq {k : ℝ × ℂ → ℂ →L[ℝ] ℂ} (hsq : ∀ p v, k p (k p v) = -v) (t : ℝ) (y : S2) :
    (nodeBelF_J k t y).comp (nodeBelF_J k t y) = -ContinuousLinearMap.id ℝ _ := by
  by_cases hy : y = -pt 2
  · rw [nodeBelF_J, if_pos hy]; exact jStdMap_sq y
  rw [nodeBelF_J_ne k t hy]
  ext1 v
  simp only [ContinuousLinearMap.comp_apply, nodeBelF_DsigS_DtauS hy, hsq, map_neg,
    nodeBelF_DtauS_DsigS hy, neg_apply, ContinuousLinearMap.id_apply]

/-- Where `k = i`, the field is `j`. -/
lemma nodeBelF_J_eq_j {k : ℝ × ℂ → ℂ →L[ℝ] ℂ} {t : ℝ} {y : S2} (hy : y ≠ -pt 2)
    (h : k (t, nodeU_chart y) = nodeBel_Jc) : nodeBelF_J k t y = jStdMap y := by
  rw [nodeBelF_J_ne k t hy, h]
  ext1 v
  simp only [ContinuousLinearMap.comp_apply, nodeBel_Jc_apply]
  rw [DtauS_I, nodeBelF_DtauS_DsigS hy, nodeSa_chi_symm_chi hy]

/-- The chart form of the field is `k`. -/
lemma nodeBelF_J_chart (k : ℝ × ℂ → ℂ →L[ℝ] ℂ) (t : ℝ) (z : ℂ) :
    (DsigS (-1) (by norm_num) (nodeU_chart.symm z)).comp
      ((nodeBelF_J k t (nodeU_chart.symm z)).comp (DtauS (-1) (by norm_num) z)) = k (t, z) := by
  rw [nodeBelF_J_ne k t (nodeSa_chi_symm_ne z)]
  ext1 v
  have h := nodeBelF_DsigS_DtauS (nodeSa_chi_symm_ne z)
  have h' := DsigS_DtauS (-1) (by norm_num) z v
  simp only [nodeSa_chi_chi_symm] at h
  simp only [ContinuousLinearMap.comp_apply, nodeSa_chi_chi_symm, h']
  exact h _


/-- The neighbourhood of `∞` outside `χ⁻¹` of the closed disc of radius `R`. -/
lemma nodeBelF_far_open (R : ℝ) :
    IsOpen (nodeU_chart.symm '' closedBall (0 : ℂ) R)ᶜ :=
  ((isCompact_closedBall _ _).image
    (contMDiff_holChart_symm (-1) (by norm_num)).continuous).isClosed.isOpen_compl

lemma nodeBelF_mem_far {R : ℝ} {y : S2} (hy : y ∈ (nodeU_chart.symm '' closedBall (0 : ℂ) R)ᶜ)
    (hy' : y ≠ -pt 2) : R < ‖nodeU_chart y‖ := by
  by_contra h
  exact hy ⟨nodeU_chart y, by rw [mem_closedBall, dist_zero_right]; linarith,
    nodeSa_chi_symm_chi hy'⟩

lemma nodeBelF_ne_of_near {R : ℝ} {y : S2} (hy : y ∉ (nodeU_chart.symm '' closedBall (0 : ℂ) R)ᶜ) :
    y ≠ -pt 2 := by
  rw [notMem_compl_iff] at hy
  obtain ⟨z, -, rfl⟩ := hy
  exact nodeSa_chi_symm_ne z

/-- **The field with chart form `k` is jointly smooth** on `ℝ × S²` when `k` is smooth on
`ℝ × ℂ` and `i` outside a disc. -/
theorem nodeBelF_J_smooth {k : ℝ × ℂ → ℂ →L[ℝ] ℂ} (hk : ContDiff ℝ ∞ k) {R : ℝ}
    (hfar : ∀ t z, R < ‖z‖ → k (t, z) = nodeBel_Jc) (p₀ : ℝ × S2) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2 →L[ℝ] E2) ∞
      (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) Prod.snd Prod.snd
        (fun p : ℝ × S2 => nodeBelF_J k p.1 p.2) p₀) p₀ := by
  obtain ⟨t₀, y₀⟩ := p₀
  set U := (nodeU_chart.symm '' closedBall (0 : ℂ) R)ᶜ
  have hU := nodeBelF_far_open R
  by_cases hy₀ : y₀ ∈ U
  · have hev : ∀ᶠ p in 𝓝 ((t₀, y₀) : ℝ × S2), p.2 ∈ U :=
      (continuous_snd.continuousAt).preimage_mem_nhds (hU.mem_nhds hy₀)
    refine ((jStdMap_smooth y₀).comp (t₀, y₀) contMDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [hev] with p hp
    have hJ : nodeBelF_J k p.1 p.2 = jStdMap p.2 := by
      by_cases hinf : p.2 = -pt 2
      · rw [nodeBelF_J, if_pos hinf]
      · exact nodeBelF_J_eq_j hinf (hfar _ _ (nodeBelF_mem_far hp hinf))
    exact congrArg (ContinuousLinearMap.inCoordinates E2 (TangentSpace 𝓘(ℝ, E2)) E2
      (TangentSpace 𝓘(ℝ, E2)) y₀ p.2 y₀ p.2) hJ
  have hne := nodeBelF_ne_of_near hy₀
  have hsrc : y₀ ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y₀).2 hne
  have hχ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (nodeU_chart : S2 → ℂ) y₀ :=
    contMDiffAt_holChart (-1) (by norm_num) hsrc
  have hτ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (nodeU_chart.symm : ℂ → S2) :=
    contMDiff_holChart_symm (-1) (by norm_num)
  have hD1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] ℂ) ∞
      (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) id (nodeU_chart : S2 → ℂ)
        (fun y => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart y) y₀) y₀ :=
    hχ.mfderiv_const top_add_one_le
  have hD2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ →L[ℝ] E2) ∞
      (inTangentCoordinates 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (nodeU_chart : S2 → ℂ)
        (fun y => nodeU_chart.symm (nodeU_chart y))
        (fun y => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (nodeU_chart.symm : ℂ → S2) (nodeU_chart y)) y₀)
      y₀ := by
    have hf : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E2) ∞
        (Function.uncurry fun _ : S2 => (nodeU_chart.symm : ℂ → S2)) (y₀, nodeU_chart y₀) :=
      (hτ (nodeU_chart y₀)).comp (y₀, nodeU_chart y₀) contMDiffAt_snd
    exact ContMDiffAt.mfderiv (fun _ : S2 => (nodeU_chart.symm : ℂ → S2)) _ hf hχ
      top_add_one_le
  have hk' : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
      (fun p : ℝ × S2 => k (p.1, nodeU_chart p.2)) (t₀, y₀) :=
    hk.contMDiff.contMDiffAt.comp (t₀, y₀)
      (contMDiffAt_fst.prodMk_space (hχ.comp (t₀, y₀) contMDiffAt_snd))
  have hP := (hD2.comp (t₀, y₀) contMDiffAt_snd).clm_comp
    (hk'.clm_comp (hD1.comp (t₀, y₀) contMDiffAt_snd))
  refine hP.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ p in 𝓝 ((t₀, y₀) : ℝ × S2),
      p.2 ∈ nodeU_chart.source ∩ (chartAt E2 y₀).source :=
    (continuous_snd.continuousAt).preimage_mem_nhds
      ((nodeU_chart.open_source.inter (chartAt E2 y₀).open_source).mem_nhds
        ⟨hsrc, mem_chart_source E2 y₀⟩)
  filter_upwards [hev] with p hp
  obtain ⟨t, y⟩ := p
  obtain ⟨hys, hyc⟩ := hp
  have hy : y ≠ -pt 2 := (nodeSa_mem_chi_source_iff y).1 hys
  have hyy := nodeSa_chi_symm_chi hy
  have hyy₀ := nodeSa_chi_symm_chi hne
  have hu : ∀ w : ℂ, w ∈ (chartAt ℂ (nodeU_chart y₀)).source := fun w => by
    rw [chartAt_self_eq]; exact mem_univ w
  have eJ := inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2))
    (x₀ := ((t₀, y₀) : ℝ × S2)) (x := ((t, y) : ℝ × S2))
    Prod.snd Prod.snd (fun p : ℝ × S2 => nodeBelF_J k p.1 p.2) hyc hyc
  have eD1 := inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℂ)) (x₀ := y₀) (x := y)
    id (nodeU_chart : S2 → ℂ) (fun y => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart y) hyc (hu _)
  have hc2 : nodeU_chart.symm (nodeU_chart y) ∈
      (chartAt E2 (nodeU_chart.symm (nodeU_chart y₀))).source := by
    rw [hyy, hyy₀]; exact hyc
  have eD2 := inTangentCoordinates_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E2)) (x₀ := y₀) (x := y)
    (nodeU_chart : S2 → ℂ) (fun y => nodeU_chart.symm (nodeU_chart y))
    (fun y => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (nodeU_chart.symm : ℂ → S2) (nodeU_chart y)) (hu _) hc2
  have hgen : ∀ (x x' : S2) (w : E2), x = y → x' = y₀ →
      (tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 x) (achart E2 x') x w =
        (tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 y) (achart E2 y₀) y w := by
    rintro _ _ w rfl rfl; rfl
  have key : inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) Prod.snd Prod.snd
      (fun p : ℝ × S2 => nodeBelF_J k p.1 p.2) (t₀, y₀) (t, y) =
      (inTangentCoordinates 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (nodeU_chart : S2 → ℂ)
        (fun y => nodeU_chart.symm (nodeU_chart y))
        (fun y => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (nodeU_chart.symm : ℂ → S2) (nodeU_chart y)) y₀
        y).comp ((k (t, nodeU_chart y)).comp
      (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) id (nodeU_chart : S2 → ℂ)
        (fun y => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart y) y₀ y)) := by
    rw [eJ, eD1, eD2]
    refine ContinuousLinearMap.ext fun v => ?_
    change (tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 y) (achart E2 y₀) y
        (nodeBelF_J k t y ((tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 y₀)
          (achart E2 y) y v)) =
      (tangentBundleCore 𝓘(ℝ, E2) S2).coordChange
        (achart E2 (nodeU_chart.symm (nodeU_chart y)))
        (achart E2 (nodeU_chart.symm (nodeU_chart y₀))) (nodeU_chart.symm (nodeU_chart y))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (nodeU_chart.symm : ℂ → S2) (nodeU_chart y)
          ((tangentBundleCore 𝓘(ℝ, ℂ) ℂ).coordChange (achart ℂ (nodeU_chart y₀))
            (achart ℂ (nodeU_chart y)) (nodeU_chart y)
            (k (t, nodeU_chart y)
              ((tangentBundleCore 𝓘(ℝ, ℂ) ℂ).coordChange (achart ℂ (nodeU_chart y))
                (achart ℂ (nodeU_chart y₀)) (nodeU_chart y)
                (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart y
                  ((tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 y₀)
                    (achart E2 y) y v))))))
    rw [tangentBundleCore_coordChange_model_space, tangentBundleCore_coordChange_model_space]
    refine Eq.trans ?_ (hgen _ _ _ hyy hyy₀).symm
    congr 1
    rw [nodeBelF_J_ne k t hy]
    rfl
  exact key


/-- **The family on `S²` with chart forms `k(t, ·)`**, for `k` smooth on `ℝ × ℂ`, a complex
structure at every point and `i` outside a disc. -/
def nodeBelF_acs {k : ℝ × ℂ → ℂ →L[ℝ] ℂ} (hk : ContDiff ℝ ∞ k) (hsq : ∀ p v, k p (k p v) = -v)
    {R : ℝ} (hfar : ∀ t z, R < ‖z‖ → k (t, z) = nodeBel_Jc) (t : ℝ) :
    AlmostComplexStructure E2 S2 where
  J := nodeBelF_J k t
  sq := nodeBelF_J_sq hsq t
  smooth x₀ := (nodeBelF_J_smooth hk hfar (t, x₀)).comp x₀
    (contMDiffAt_const.prodMk contMDiffAt_id)

/-- **Converse of the parametric chart change**: the family `nodeBelF_acs` is jointly smooth. -/
theorem nodeBelF_acs_smooth {k : ℝ × ℂ → ℂ →L[ℝ] ℂ} (hk : ContDiff ℝ ∞ k)
    (hsq : ∀ p v, k p (k p v) = -v) {R : ℝ} (hfar : ∀ t z, R < ‖z‖ → k (t, z) = nodeBel_Jc) :
    nodeBelF_Smooth (nodeBelF_acs hk hsq hfar) := fun p₀ =>
  nodeBelF_J_smooth hk hfar p₀

lemma nodeBelF_acs_far {k : ℝ × ℂ → ℂ →L[ℝ] ℂ} (hk : ContDiff ℝ ∞ k)
    (hsq : ∀ p v, k p (k p v) = -v) {R : ℝ} (hfar : ∀ t z, R < ‖z‖ → k (t, z) = nodeBel_Jc)
    (t : ℝ) (y : S2) (hy : y ≠ -pt 2) (hR : R < ‖nodeU_chart y‖) :
    (nodeBelF_acs hk hsq hfar t).J y = jStdMap y :=
  nodeBelF_J_eq_j hy (hfar _ _ hR)

lemma nodeBelF_acs_kChart {k : ℝ × ℂ → ℂ →L[ℝ] ℂ} (hk : ContDiff ℝ ∞ k)
    (hsq : ∀ p v, k p (k p v) = -v) {R : ℝ} (hfar : ∀ t z, R < ‖z‖ → k (t, z) = nodeBel_Jc)
    (t : ℝ) (z : ℂ) : nodeBel_kChart (nodeBelF_acs hk hsq hfar t) z = k (t, z) :=
  nodeBelF_J_chart k t z

/-! ## 4. Step 7 for families on `S²` -/

/-- **Steps 6 and 7 for a family on `S²`.** Let `s > 2`, `m > s + 2` and `R` be given. There is
`δ > 0` with the following property. Let `t ↦ K_t` be a jointly smooth family of almost complex
structures on `S²`, each `j` outside `χ⁻¹` of the disc of radius `R`, and let `μ_t`, `μ̇_t` be the
Schwartz maps given by the Beltrami coefficients `μ_{k_t}` of the chart forms and their
`t`-derivatives, with `‖μ_t‖_{C^m} < δ` on `[-1, 1]`. Then:
* `t ↦ ψ_{μ_t}(z)` has derivative `D_{μ_t}ψ(μ̇_t)(z)` on `(-1, 1)`;
* for every `κ₀`, `κ(t) = Nψ_{μ_t}(κ₀)` is `C¹` on `(-1, 1)`;
* for `κ₀ ≠ 0, 1` and `t ∈ [-1, 1]`, the lift `Φ_t` of `Nψ_{μ_t}` has `Φ_t^* j = K_t`,
  `κ(t) ≠ 0, 1` and `Φ_t : (S², K_t, P(κ₀)) ≅ S(κ(t))`. -/
theorem nodeBelF_step7_partial {s : ℝ≥0} (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ K : ℝ → AlmostComplexStructure E2 S2, nodeBelF_Smooth K →
      (∀ t, ∀ y : S2, y ≠ -pt 2 → R < ‖nodeU_chart y‖ → (K t).J y = jStdMap y) →
      ∀ μ ν : ℝ → 𝓢(ℂ, ℂ),
        (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => nodeBel_muK (nodeBel_kChart (K t) z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(ν t) = fun z =>
          nodeBelP_dt (fun p => nodeBel_muK (nodeBel_kChart (K p.1) p.2)) (t, z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ) →
        (∀ z, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun t => nodeBel_psi s (μ t) z)
          (nodeBel_psiD s (μ t) (ν t) z) t) ∧
        ∀ κ₀ : ℂ,
          ContDiffOn ℝ 1 (fun t => nodeBel_N (nodeBel_psi s (μ t)) κ₀) (Ioo (-1 : ℝ) 1) ∧
          ∀ (h0 : κ₀ ≠ 0) (h1 : κ₀ ≠ 1), ∀ t ∈ Icc (-1 : ℝ) 1,
            ∃ φ : ℂ → ℂ, ∃ h : nodeBel_ChartDiffeo (nodeBel_N (nodeBel_psi s (μ t))) φ,
              nodeKT_pullJ (nodeBel_liftD h) jStd = K t ∧
              ∃ (hκ0 : nodeBel_N (nodeBel_psi s (μ t)) κ₀ ≠ 0)
                (hκ1 : nodeBel_N (nodeBel_psi s (μ t)) κ₀ ≠ 1),
                Nonempty ((nodeKT_sphereJ (K t) (nodeDef212_pts κ₀)
                  (nodeDef212_pts_injective h0 h1)).Iso (nodeDef212_sph _ hκ0 hκ1)) := by
  obtain ⟨δ₁, hδ₁, H₁⟩ := nodeBelP_step7_partial hs hm R
  obtain ⟨δ₂, hδ₂, H₂⟩ := nodeBelK_step6 hs hm R
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun K hK hKR μ ν hμ hν hμδ => ?_⟩
  have hfar := nodeBelF_far hKR
  obtain ⟨hd, hκ⟩ := H₁ (fun p => nodeBel_kChart (K p.1) p.2) (nodeBelF_kChart_smooth hK)
    (fun p => nodeBelK_orient (hfar p.1) p.2) (fun t z hz => hfar t z hz) μ ν hμ hν
    (fun t ht => lt_of_lt_of_le (hμδ t ht) (min_le_left _ _))
  refine ⟨hd, fun κ₀ => ⟨hκ κ₀, fun h0 h1 t ht => ?_⟩⟩
  obtain ⟨μ', hμ', -, H'⟩ := H₂ (K t) (hKR t)
  have e : μ' = μ t := SchwartzMap.ext fun z => by
    rw [hμ', hμ t ht]; rfl
  subst e
  obtain ⟨φ, h, hpull, hκ0, hκ1, -, hI⟩ :=
    H' (lt_of_lt_of_le (hμδ t ht) (min_le_right _ _)) κ₀ h0 h1
  exact ⟨φ, h, hpull, hκ0, hκ1, hI⟩


/-! ## 5. Witnesses -/

/-- **Witness** for `nodeBelF_kChart_smooth` and `nodeBelF_step7_partial` (`m = 6`, `R = 2`):
for every `δ > 0`, the family `K_t` on `S²` with chart forms `k_{sin t · μ₀(z)}`, for a small
nonzero `μ₀ ∈ C_c^∞`, is jointly smooth and `j` outside `χ⁻¹` of the disc of radius `2`, with
`μ_t = sin t · μ₀` of `C^6` norm below `δ`, `μ̇_t = cos t · μ₀` and `μ̇_0 ≠ 0`. -/
lemma nodeBelF_witness {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ → AlmostComplexStructure E2 S2, nodeBelF_Smooth K ∧
      (∀ t, ∀ y : S2, y ≠ -pt 2 → 2 < ‖nodeU_chart y‖ → (K t).J y = jStdMap y) ∧
      ∃ μ ν : ℝ → 𝓢(ℂ, ℂ), (∀ t, ⇑(μ t) = fun z => nodeBel_muK (nodeBel_kChart (K t) z)) ∧
        (∀ t, ⇑(ν t) = fun z =>
          nodeBelP_dt (fun p => nodeBel_muK (nodeBel_kChart (K p.1) p.2)) (t, z)) ∧
        (∀ t, nodeBel_Cm 6 (μ t) < δ) ∧ ν 0 ≠ 0 := by
  obtain ⟨F, hF, hR, μ, ν, hμ, hν, hC, h0⟩ := nodeBelP_witness (lt_min hδ one_pos)
  have hsup : ∀ p, ‖F p‖ < 1 := fun p => by
    have e : F p = μ p.1 p.2 := by rw [hμ]
    have h1 := SchwartzMap.norm_le_seminorm ℝ (μ p.1) p.2
    have h2 : SchwartzMap.seminorm ℝ 0 0 (μ p.1) ≤ nodeBel_Cm 6 (μ p.1) :=
      Finset.single_le_sum (f := fun i => SchwartzMap.seminorm ℝ 0 i (μ p.1))
        (fun i _ => apply_nonneg _ _) (Finset.mem_range.2 (by norm_num))
    rw [e]
    linarith [hC p.1, min_le_right δ 1]
  have hk : ContDiff ℝ ∞ (fun p => nodeBel_kOf (F p)) := nodeBelK_contDiff_kOf hF hsup
  have hsq : ∀ p v, nodeBel_kOf (F p) (nodeBel_kOf (F p) v) = -v := fun p v =>
    nodeBel_kOf_sq (hsup p) v
  have hfar : ∀ t z, 2 < ‖z‖ → nodeBel_kOf (F (t, z)) = nodeBel_Jc := fun t z hz => by
    rw [hR t z hz, nodeBel_kOf_zero]
  have eF : (fun p : ℝ × ℂ => nodeBel_muK
      (nodeBel_kChart (nodeBelF_acs hk hsq hfar p.1) p.2)) = F := funext fun p => by
    rw [nodeBelF_acs_kChart]; exact nodeBel_muK_kOf (hsup _)
  refine ⟨nodeBelF_acs hk hsq hfar, nodeBelF_acs_smooth hk hsq hfar,
    fun t y hy hn => nodeBelF_acs_far hk hsq hfar t y hy hn, μ, ν, fun t => ?_, fun t => ?_,
    fun t => lt_of_lt_of_le (hC t) (min_le_left _ _), h0⟩
  · rw [hμ]; funext z; exact (congrFun eF (t, z)).symm
  · rw [hν, eF]

/-- **Witness for the conclusion** of `nodeBelF_step7_partial`: there is a jointly smooth family
`K_t` on `S²`, with `μ̇_0 ≠ 0`, such that for `t ∈ [-1, 1]` the lift `Φ_t` of `Nψ_{μ_t}` has
`Φ_t^* j = K_t` and `(S², K_t, P(2)) ≅ S(κ(t))`, and `κ(t) = Nψ_{μ_t}(2)` is `C¹` on
`(-1, 1)`. -/
lemma nodeBelF_witness_concl :
    ∃ K : ℝ → AlmostComplexStructure E2 S2, nodeBelF_Smooth K ∧
      ∃ μ ν : ℝ → 𝓢(ℂ, ℂ), (∀ t, ⇑(μ t) = fun z => nodeBel_muK (nodeBel_kChart (K t) z)) ∧
        ν 0 ≠ 0 ∧
        ContDiffOn ℝ 1 (fun t => nodeBel_N (nodeBel_psi 3 (μ t)) 2) (Ioo (-1 : ℝ) 1) ∧
        ∀ t ∈ Icc (-1 : ℝ) 1,
          ∃ φ : ℂ → ℂ, ∃ h : nodeBel_ChartDiffeo (nodeBel_N (nodeBel_psi 3 (μ t))) φ,
            nodeKT_pullJ (nodeBel_liftD h) jStd = K t ∧
            ∃ (hκ0 : nodeBel_N (nodeBel_psi 3 (μ t)) 2 ≠ 0)
              (hκ1 : nodeBel_N (nodeBel_psi 3 (μ t)) 2 ≠ 1),
              Nonempty ((nodeKT_sphereJ (K t) (nodeDef212_pts 2)
                (nodeDef212_pts_injective two_ne_zero (by norm_num))).Iso
                  (nodeDef212_sph _ hκ0 hκ1)) := by
  obtain ⟨δ, hδ, H⟩ := nodeBelF_step7_partial (s := 3) (m := 6) (by norm_num) (by norm_num) 2
  obtain ⟨K, hK, hKR, μ, ν, hμ, hν, hC, h0⟩ := nodeBelF_witness hδ
  obtain ⟨-, H'⟩ := H K hK hKR μ ν (fun t _ => hμ t) (fun t _ => hν t) (fun t _ => hC t)
  obtain ⟨hκ, Hκ⟩ := H' 2
  exact ⟨K, hK, μ, ν, hμ, h0, hκ, Hκ two_ne_zero (by norm_num)⟩

end GWMemoir
