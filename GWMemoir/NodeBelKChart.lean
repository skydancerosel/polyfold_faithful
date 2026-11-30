import GWMemoir.NodeBelMob

/-!
# Step 6 on S² with hypotheses on K alone

The step 6 statement `nodeBel_step6_partial` of `GWMemoir.NodeBelMob` asks for its hypotheses
through the chart form k_χ = Dχ ∘ K ∘ Dχ⁻¹ of the almost complex structure K. Here they are
derived from K: smoothness of K in tangent coordinates gives smoothness of k_χ, and K = j outside
χ⁻¹ of a disc gives k_χ = i outside the disc, K = j at ∞ and the orientation.

* **`nodeBelK_kChart_smooth`**: k_χ is C^∞ for every almost complex structure K on S² (the
  chart change: K read in the charts of S² is smooth, and Dχ, Dχ⁻¹ are smooth in tangent
  coordinates).
* `nodeBelK_eq_j_of_kChart`, `nodeBelK_kChart_of_eq_j`: k_χ(z) = i exactly when K = j at χ⁻¹ z.
* **`nodeBelK_inf`**: if k_χ = i outside a disc, then K = j at ∞, by continuity of K in tangent
  coordinates at ∞ along σ⁻¹(w), w → 0.
* `nodeBelK_orient`: if k_χ = i outside a disc, then k_χ induces the orientation everywhere,
  since Im k_χ(z)(1) never vanishes and ℂ is connected.
* **`nodeBelK_step6`**: step 6 for an almost complex structure K on S² that is j outside χ⁻¹ of
  the disc of radius R, with ‖μ_k‖_{C^m} small: Φ^* j = K, Φ(P(κ₀)) = P(κ) with
  κ = N ψ_{μ_k}(κ₀) ≠ 0, 1, and (S², K, P(κ₀)) ≅ S(κ).
* `nodeBelK_step6_witness`, `nodeBelK_step6_witness_iso`: for every δ > 0 a structure K ≠ j
  meets the hypotheses with ‖μ_k‖_{C^6} < δ, and the conclusion holds for it.
-/

set_option linter.unusedSectionVars false

open scoped Topology ContDiff Manifold NNReal SchwartzMap
open Set Function Filter Metric Complex

noncomputable section

namespace GWMemoir

/-! ## 1. The chart form of a smooth almost complex structure is smooth -/

/-- **`k_χ` is smooth**: the chart form `Dχ ∘ K ∘ Dχ⁻¹` of an almost complex structure on `S²`
is a smooth field on `ℂ`. -/
theorem nodeBelK_kChart_smooth (K : AlmostComplexStructure E2 S2) :
    ContDiff ℝ ∞ (nodeBel_kChart K) := by
  refine contDiff_iff_contDiffAt.2 fun z₀ => ?_
  rw [← contMDiffAt_iff_contDiffAt]
  have hτ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (nodeU_chart.symm : ℂ → S2) :=
    contMDiff_holChart_symm (-1) (by norm_num)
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
  have hB : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2 →L[ℝ] E2) ∞
      (fun z => inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id K.J (nodeU_chart.symm z₀)
        (nodeU_chart.symm z)) z₀ :=
    (K.smooth (nodeU_chart.symm z₀)).comp z₀ (hτ z₀)
  have hABC := hA.clm_comp (hB.clm_comp hC)
  refine hABC.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ z in 𝓝 z₀, nodeU_chart.symm z ∈ (chartAt E2 (nodeU_chart.symm z₀)).source :=
    (hτ.continuous.continuousAt).preimage_mem_nhds
      ((chartAt E2 (nodeU_chart.symm z₀)).open_source.mem_nhds (mem_chart_source E2 _))
  filter_upwards [h2] with z hz
  have hu : ∀ w : ℂ, w ∈ (chartAt ℂ z₀).source := fun w => by
    rw [chartAt_self_eq]; exact mem_univ w
  have e1 := inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℂ)) (x₀ := z₀) (x := z)
    (nodeU_chart.symm : ℂ → S2) (fun z => nodeU_chart (nodeU_chart.symm z))
    (fun z => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart (nodeU_chart.symm z)) hz (hu _)
  have e2 := inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2))
    (x₀ := nodeU_chart.symm z₀) (x := nodeU_chart.symm z) id id K.J hz hz
  have e3 := inTangentCoordinates_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E2)) (x₀ := z₀) (x := z)
    id (fun z => nodeU_chart.symm z)
    (fun z => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (nodeU_chart.symm : ℂ → S2) z) (hu _) hz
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
  change nodeBel_kChart K z v =
    (tangentBundleCore 𝓘(ℝ, ℂ) ℂ).coordChange (achart ℂ (nodeU_chart y))
      (achart ℂ (nodeU_chart y₀)) (nodeU_chart y)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart y
        ((tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 y₀) (achart E2 y) y
        ((tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 y) (achart E2 y₀) y
        (K.J y ((tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 y₀) (achart E2 y) y
        ((tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 y) (achart E2 y₀) y
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (nodeU_chart.symm : ℂ → S2) z
        ((tangentBundleCore 𝓘(ℝ, ℂ) ℂ).coordChange (achart ℂ z₀) (achart ℂ z) z v))))))))
  rw [tangentBundleCore_coordChange_model_space, tangentBundleCore_coordChange_model_space,
    hcc]
  exact congrArg (fun w => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart y (K.J y w)) (hcc _).symm

/-! ## 2. `K = j` at `∞` from `k_χ = i` near `∞` -/

/-- `K = j` at `χ⁻¹ z` when `k_χ(z) = i`. -/
lemma nodeBelK_eq_j_of_kChart (K : AlmostComplexStructure E2 S2) {z : ℂ}
    (hz : nodeBel_kChart K z = nodeBel_Jc) :
    K.J (nodeU_chart.symm z) = jStdMap (nodeU_chart.symm z) := by
  ext1 v
  apply injective_DsigS (-1) (by norm_num) z
  have h := nodeBel_kChart_chart K (nodeSa_chi_symm_ne z) v
  rw [nodeSa_chi_chi_symm, hz, nodeBel_Jc_apply] at h
  rw [h, DsigS_j (-1) (by norm_num) _ (holChart_symm_mem (-1) (by norm_num) z)]

/-- `k_χ(z) = i` when `K = j` at `χ⁻¹ z`. -/
lemma nodeBelK_kChart_of_eq_j (K : AlmostComplexStructure E2 S2) {z : ℂ}
    (h : K.J (nodeU_chart.symm z) = jStdMap (nodeU_chart.symm z)) :
    nodeBel_kChart K z = nodeBel_Jc := by
  rw [← nodeBel_kChart_jStd z]
  unfold nodeBel_kChart
  rw [h]
  rfl

lemma nodeBelK_inTC_congr {ϕ ψ : S2 → E2 →L[ℝ] E2} {x₀ x : S2} (h : ϕ x = ψ x) :
    inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id ϕ x₀ x =
      inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id ψ x₀ x := by
  unfold inTangentCoordinates
  rw [h]

lemma nodeBelK_inTC_self (ϕ : S2 → E2 →L[ℝ] E2) (x₀ : S2) :
    inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id ϕ x₀ x₀ = ϕ x₀ := by
  have e := inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (x₀ := x₀) (x := x₀)
    id id ϕ (mem_chart_source E2 x₀) (mem_chart_source E2 x₀)
  rw [e]
  refine ContinuousLinearMap.ext fun v => ?_
  change (tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 x₀) (achart E2 x₀) x₀
    (ϕ x₀ ((tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 x₀) (achart E2 x₀) x₀ v)) = _
  rw [(tangentBundleCore 𝓘(ℝ, E2) S2).coordChange_self (achart E2 x₀) x₀
      (mem_chart_source E2 x₀),
    (tangentBundleCore 𝓘(ℝ, E2) S2).coordChange_self (achart E2 x₀) x₀
      (mem_chart_source E2 x₀)]

/-- **`K = j` at `∞` by continuity** when `k_χ = i` outside a disc. -/
theorem nodeBelK_inf {K : AlmostComplexStructure E2 S2} {R : ℝ}
    (hfar : ∀ z : ℂ, R < ‖z‖ → nodeBel_kChart K z = nodeBel_Jc) :
    K.J (-pt 2) = jStdMap (-pt 2) := by
  have hσ : Continuous (sig.symm : ℂ → S2) :=
    (contMDiff_holChart_symm 1 (by norm_num)).continuous
  have h0 : sig.symm 0 = -pt 2 := nodeSa_sig_symm_zero
  set G : ℂ → E2 →L[ℝ] E2 := fun w =>
    inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id K.J (-pt 2) (sig.symm w)
  set H : ℂ → E2 →L[ℝ] E2 := fun w =>
    inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id jStd.J (-pt 2) (sig.symm w)
  have hG : ContinuousAt G 0 :=
    ((K.smooth (-pt 2)).continuousAt).comp_of_eq hσ.continuousAt h0
  have hH : ContinuousAt H 0 :=
    ((jStd.smooth (-pt 2)).continuousAt).comp_of_eq hσ.continuousAt h0
  have hR : 0 < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hev : G =ᶠ[𝓝[≠] 0] H := by
    have h1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ ball (0 : ℂ) (max R 1)⁻¹ :=
      nhdsWithin_le_nhds (ball_mem_nhds 0 (inv_pos.2 hR))
    filter_upwards [h1, self_mem_nhdsWithin] with w hw hw0
    have hw0' : w ≠ 0 := hw0
    have hy : sig.symm w = nodeU_chart.symm w⁻¹ := (nodeSa_chi_symm_inv hw0').symm
    have hn : R < ‖w⁻¹‖ := by
      rw [mem_ball_zero_iff] at hw
      rw [norm_inv]
      have := (lt_inv_comm₀ (norm_pos_iff.2 hw0') hR).1 hw
      linarith [le_max_left R 1]
    have hK := nodeBelK_eq_j_of_kChart K (hfar _ hn)
    rw [← hy] at hK
    exact nodeBelK_inTC_congr hK
  have hlim := tendsto_nhds_unique (hG.tendsto.mono_left nhdsWithin_le_nhds)
    ((hH.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  simp only [G, H, h0, nodeBelK_inTC_self] at hlim
  exact hlim

/-! ## 3. Step 6 with hypotheses on `K` alone -/

/-- `k_χ` induces the orientation when it is `i` outside a disc: `Im k_χ(z)(1)` never vanishes
and `ℂ` is connected. -/
lemma nodeBelK_orient {K : AlmostComplexStructure E2 S2} {R : ℝ}
    (hfar : ∀ z : ℂ, R < ‖z‖ → nodeBel_kChart K z = nodeBel_Jc) :
    ∀ z, 0 < (nodeBel_kChart K z 1).im := by
  set f : ℂ → ℝ := fun z => (nodeBel_kChart K z 1).im
  have hf : Continuous f := Complex.continuous_im.comp
    ((nodeBelK_kChart_smooth K).continuous.clm_apply continuous_const)
  have hne : ∀ z, f z ≠ 0 := fun z => nodeBel_im_ne_zero (nodeBel_kChart_sq K z)
  set z₂ : ℂ := ((|R| + 1 : ℝ) : ℂ)
  have hz₂ : R < ‖z₂‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [le_abs_self R]
  have hf2 : f z₂ = 1 := by simp [f, hfar z₂ hz₂, nodeBel_Jc_apply]
  intro z
  by_contra hle
  push Not at hle
  obtain ⟨w, -, hw⟩ := (isPreconnected_univ.intermediate_value (mem_univ z) (mem_univ z₂)
    hf.continuousOn) ⟨hle, by rw [hf2]; norm_num⟩
  exact hne w hw

/-- The hypothesis on `K` alone, `K = j` outside `χ⁻¹` of a disc, gives the chart-form
hypotheses of `nodeBel_step6_partial`. -/
lemma nodeBelK_far {K : AlmostComplexStructure E2 S2} {R : ℝ}
    (hK : ∀ y : S2, y ≠ -pt 2 → R < ‖nodeU_chart y‖ → K.J y = jStdMap y) :
    ∀ z : ℂ, R < ‖z‖ → nodeBel_kChart K z = nodeBel_Jc := fun z hz =>
  nodeBelK_kChart_of_eq_j K (hK _ (nodeSa_chi_symm_ne z) (by rwa [nodeSa_chi_chi_symm]))

/-- **Step 6 on `S²`, with hypotheses on `K` alone.** Let `s > 2`, `m > s + 2` and `R` be given.
There is `δ > 0` such that for every (smooth) almost complex structure `K` on `S²` that is `j`
outside `χ⁻¹` of the disc of radius `R`, the Beltrami coefficient `μ_k` of its chart form is a
Schwartz map supported in that disc, and if `‖μ_k‖_{C^m} < δ` then for every `κ₀ ≠ 0, 1`, with
`ψ = ψ_{μ_k}`: `κ = N ψ(κ₀) ≠ 0, 1`, the lift `Φ` of `N ψ` has `Φ^* j = K` and
`Φ(P(κ₀)) = P(κ)`, and `Φ : (S², K, P(κ₀)) ≅ S(κ)`. -/
theorem nodeBelK_step6 {s : ℝ≥0} (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m) (R : ℝ) :
    ∃ δ > 0, ∀ K : AlmostComplexStructure E2 S2,
      (∀ y : S2, y ≠ -pt 2 → R < ‖nodeU_chart y‖ → K.J y = jStdMap y) →
      ∃ μ : 𝓢(ℂ, ℂ), ⇑μ = nodeBel_muF (nodeBel_kChart K) ∧ tsupport μ ⊆ closedBall 0 R ∧
        (nodeBel_Cm m μ < δ → ∀ κ₀ : ℂ, ∀ h0 : κ₀ ≠ 0, ∀ h1 : κ₀ ≠ 1,
          ∃ φ : ℂ → ℂ, ∃ h : nodeBel_ChartDiffeo (nodeBel_N (nodeBel_psi s μ)) φ,
            nodeKT_pullJ (nodeBel_liftD h) jStd = K ∧
            ∃ (hκ0 : nodeBel_N (nodeBel_psi s μ) κ₀ ≠ 0)
              (hκ1 : nodeBel_N (nodeBel_psi s μ) κ₀ ≠ 1),
              (∀ i, nodeBel_liftD h (nodeDef212_pts κ₀ i) =
                nodeDef212_pts (nodeBel_N (nodeBel_psi s μ) κ₀) i) ∧
              Nonempty ((nodeKT_sphereJ K (nodeDef212_pts κ₀)
                (nodeDef212_pts_injective h0 h1)).Iso (nodeDef212_sph _ hκ0 hκ1))) := by
  obtain ⟨δ, hδ, H⟩ := nodeBel_step6_partial hs hm R
  refine ⟨δ, hδ, fun K hK => ?_⟩
  have hfar := nodeBelK_far hK
  exact H K (nodeBelK_kChart_smooth K) (nodeBelK_orient hfar) hfar (nodeBelK_inf hfar)

/-- **Witness**: for every `δ > 0` there is an almost complex structure `K ≠ j` on `S²`, equal
to `j` outside `χ⁻¹` of the disc of radius `2`, whose Beltrami coefficient has `C^6` norm below
`δ`. -/
lemma nodeBelK_step6_witness {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : AlmostComplexStructure E2 S2, K ≠ jStd ∧
      (∀ y : S2, y ≠ -pt 2 → 2 < ‖nodeU_chart y‖ → K.J y = jStdMap y) ∧
      ∀ μ : 𝓢(ℂ, ℂ), ⇑μ = nodeBel_muF (nodeBel_kChart K) → nodeBel_Cm 6 μ < δ := by
  obtain ⟨K, hKj, -, -, hfar, -, hsmall⟩ := nodeBel_step6_witness hδ
  refine ⟨K, hKj, fun y hy hn => ?_, hsmall⟩
  have h := nodeBelK_eq_j_of_kChart K (hfar _ hn)
  rwa [nodeSa_chi_symm_chi hy] at h

/-- **Witness for the conclusion**: there is `K ≠ j` with `(S², K, P(2)) ≅ S(κ)` for some
`κ ≠ 0, 1`, by `nodeBelK_step6`. -/
lemma nodeBelK_step6_witness_iso :
    ∃ K : AlmostComplexStructure E2 S2, K ≠ jStd ∧
      ∃ κ : ℂ, ∃ (h0 : κ ≠ 0) (h1 : κ ≠ 1),
        Nonempty ((nodeKT_sphereJ K (nodeDef212_pts 2)
          (nodeDef212_pts_injective two_ne_zero (by norm_num))).Iso (nodeDef212_sph κ h0 h1)) := by
  obtain ⟨δ, hδ, H⟩ := nodeBelK_step6 (s := 3) (m := 6) (by norm_num) (by norm_num) 2
  obtain ⟨K, hKj, hfar, hsmall⟩ := nodeBelK_step6_witness hδ
  obtain ⟨μ, hμ, -, H'⟩ := H K hfar
  obtain ⟨-, -, -, hκ0, hκ1, -, hI⟩ := H' (hsmall μ hμ) 2 two_ne_zero (by norm_num)
  exact ⟨K, hKj, _, hκ0, hκ1, hI⟩

end GWMemoir
