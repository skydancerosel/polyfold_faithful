import GWMemoir.S2FrPsi

/-!
# `TS² ≅ O(2)`: the bundle map is smooth in the charts of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101) at
`u = id`.  In the chart `φ_z = chartAt z` of `S²` (onto `ℝ²` on `sphere3`), a tangent vector at
`y = φ_z⁻¹(x)` has the coordinate `T_{y → z} v`.  The bundle map `Ψ` of `GWMemoir.S2FrPsi`
and its inverse, read in these coordinates,

  `x ↦ Ψ(φ_z⁻¹ x) ∘ T_{z → y}`,  `x ↦ T_{y → z} ∘ Ψ⁻¹(φ_z⁻¹ x)`,

are smooth on `ℝ²` (`contDiff_s2PsiC`, `contDiff_s2PsiInvC`).  Near a point off `e₂` they are
`(1 − P₂) (0, D(σ ∘ φ_z⁻¹))` and `D(φ_z ∘ σ⁻¹)(σ y) π_{σ(y)}`; near `e₂` the same with `τ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

variable (z : S2)

/-- `φ_z⁻¹`, the inverse of the chart of `S²` at `z`. -/
abbrev s2ci (x : E2) : S2 := (chartAt E2 z).symm x

lemma s2_chart_target : (chartAt E2 z).target = univ :=
  stereographic'_target (n := 2) (-z)

lemma s2ci_mem (x : E2) : s2ci z x ∈ (chartAt E2 z).source :=
  (chartAt E2 z).map_target (by rw [s2_chart_target]; trivial)

lemma s2ci_right (x : E2) : chartAt E2 z (s2ci z x) = x :=
  (chartAt E2 z).right_inv (by rw [s2_chart_target]; trivial)

lemma contMDiff_s2ci : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (s2ci z) :=
  contMDiff_extChartAt_symm sphere3_chartsOnto (X := sphere3) z

lemma s2_mem_ext_source {y : S2} (hy : y ∈ (chartAt E2 z).source) :
    y ∈ (extChartAt 𝓘(ℝ, E2) z).source := by rwa [extChartAt_source]

/-- `dσ_s ∘ T_{z → y} = D(σ_s ∘ φ_z⁻¹)(φ_z y)`. -/
lemma s2_DsigS_tcc {s : ℝ} (hs : s ^ 2 = 1) {y : S2} (hy : y ∈ (holChart s hs).source)
    (hyz : y ∈ (chartAt E2 z).source) :
    DsigS s hs y ∘L tangentCoordChange 𝓘(ℝ, E2) z y y =
      fderiv ℝ (holChart s hs ∘ (chartAt E2 z).symm) (chartAt E2 z y) := by
  have hev : (holChart s hs : S2 → ℂ) =ᶠ[𝓝 y]
      (holChart s hs ∘ (chartAt E2 z).symm) ∘ chartAt E2 z := by
    filter_upwards [(chartAt E2 z).open_source.mem_nhds hyz] with y' hy'
    simp only [Function.comp_apply, (chartAt E2 z).left_inv hy']
  have hσ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (holChart s hs) y := (holChart_holo s hs y hy).1
  have hci : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (chartAt E2 z).symm (chartAt E2 z y) :=
    (contMDiff_s2ci z (chartAt E2 z y)).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (holChart s hs ∘ (chartAt E2 z).symm)
      (chartAt E2 z y) := by
    refine MDifferentiableAt.comp _ ?_ hci
    rwa [(chartAt E2 z).left_inv hyz]
  have hch : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (chartAt E2 z) y :=
    mdifferentiableAt_atlas (ChartedSpace.chart_mem_atlas _) hyz
  have hmf : DsigS s hs y = (fderiv ℝ (holChart s hs ∘ (chartAt E2 z).symm)
      (chartAt E2 z y)).comp (tangentCoordChange 𝓘(ℝ, E2) y z y) := by
    unfold DsigS
    rw [hev.mfderiv_eq, mfderiv_comp y hd hch, mfderiv_eq_fderiv,
      mfderiv_chartAt_eq_tangentCoordChange hyz]
    rfl
  rw [hmf]
  ext1 v
  simp only [ContinuousLinearMap.comp_apply]
  have h1 := tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := z) (x := y) (y := z) (z := y) (v := v)
    ⟨⟨s2_mem_ext_source z hyz, mem_extChartAt_source _⟩, s2_mem_ext_source z hyz⟩
  rw [h1, tangentCoordChange_self (s2_mem_ext_source z hyz)]

/-- `T_{y → z} ∘ dσ_s⁻¹ = D(φ_z ∘ σ_s⁻¹)(σ_s y)`. -/
lemma s2_tcc_DtauS {s : ℝ} (hs : s ^ 2 = 1) {y : S2} (hy : y ∈ (holChart s hs).source)
    (hyz : y ∈ (chartAt E2 z).source) :
    tangentCoordChange 𝓘(ℝ, E2) y z y ∘L DtauS s hs (holChart s hs y) =
      fderiv ℝ (chartAt E2 z ∘ (holChart s hs).symm) (holChart s hs y) := by
  ext1 w
  have hyy : (holChart s hs).symm (holChart s hs y) = y := (holChart s hs).left_inv hy
  have h := tcc_mfderiv (contMDiff_holChart_symm s hs) z (z := holChart s hs y)
    (by rw [hyy]; exact hyz) w
  rw [hyy] at h
  exact h

/-! ## The maps in the chart -/

/-- `Ψ` read in the chart at `z`: `x ↦ Ψ(φ_z⁻¹ x) ∘ T_{z → y}`. -/
def s2PsiC (x : E2) : E2 →L[ℝ] C2 :=
  s2Psi (s2ci z x) ∘L tangentCoordChange 𝓘(ℝ, E2) z (s2ci z x) (s2ci z x)

/-- `Ψ⁻¹` read in the chart at `z`: `x ↦ T_{y → z} ∘ Ψ⁻¹(φ_z⁻¹ x)`. -/
def s2PsiInvC (x : E2) : C2 →L[ℝ] E2 :=
  tangentCoordChange 𝓘(ℝ, E2) (s2ci z x) z (s2ci z x) ∘L s2PsiInv (s2ci z x)

lemma contDiff_P2_ci : ContDiff ℝ ∞ fun x => P2 (s2ci z x) :=
  contMDiff_iff_contDiff.1 ((isSmoothMat_projK 2).comp (contMDiff_s2ci z))

lemma contDiff_s2piP : ContDiff ℝ ∞ s2piP := by
  have h : ContDiff ℝ ∞ fun w : ℂ => ((EuclideanSpace.proj 1 : C2 →L[ℂ] ℂ) -
      (w ^ 2) • (EuclideanSpace.proj 0 : C2 →L[ℂ] ℂ)) :=
    contDiff_const.sub ((contDiff_id.pow 2).smul contDiff_const)
  exact (ContinuousLinearMap.restrictScalarsL ℂ C2 ℂ ℝ ℝ).contDiff.comp h

lemma contDiff_s2piM : ContDiff ℝ ∞ s2piM := by
  have h : ContDiff ℝ ∞ fun w : ℂ => ((EuclideanSpace.proj 0 : C2 →L[ℂ] ℂ) -
      (w ^ 2) • (EuclideanSpace.proj 1 : C2 →L[ℂ] ℂ)) :=
    contDiff_const.sub ((contDiff_id.pow 2).smul contDiff_const)
  exact (ContinuousLinearMap.restrictScalarsL ℂ C2 ℂ ℝ ℝ).contDiff.comp h

lemma isOpen_ci_source {s : ℝ} (hs : s ^ 2 = 1) :
    IsOpen (s2ci z ⁻¹' (holChart s hs).source) :=
  (holChart s hs).open_source.preimage (contMDiff_s2ci z).continuous

/-- `σ_s ∘ φ_z⁻¹` is smooth where it is defined. -/
lemma contDiffOn_sig_ci {s : ℝ} (hs : s ^ 2 = 1) :
    ContDiffOn ℝ ∞ (holChart s hs ∘ (chartAt E2 z).symm) (s2ci z ⁻¹' (holChart s hs).source) :=
  fun x hx => (contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_holChart s hs hx).comp x (contMDiff_s2ci z x))).contDiffWithinAt

lemma isOpen_symm_source {s : ℝ} (hs : s ^ 2 = 1) :
    IsOpen ((holChart s hs).symm ⁻¹' (chartAt E2 z).source) :=
  (chartAt E2 z).open_source.preimage (contMDiff_holChart_symm s hs).continuous

/-- `φ_z ∘ σ_s⁻¹` is smooth where it is defined. -/
lemma contDiffOn_ch_symm {s : ℝ} (hs : s ^ 2 = 1) :
    ContDiffOn ℝ ∞ (chartAt E2 z ∘ (holChart s hs).symm)
      ((holChart s hs).symm ⁻¹' (chartAt E2 z).source) := fun w hw =>
  (contMDiffAt_iff_contDiffAt.1 (((contMDiffOn_chart (x := z)).contMDiffAt
    ((chartAt E2 z).open_source.mem_nhds hw)).comp w
      (contMDiff_holChart_symm s hs w))).contDiffWithinAt

lemma contDiffAt_fderiv_sig_ci {s : ℝ} (hs : s ^ 2 = 1) {x : E2}
    (hx : x ∈ s2ci z ⁻¹' (holChart s hs).source) :
    ContDiffAt ℝ ∞ (fderiv ℝ (holChart s hs ∘ (chartAt E2 z).symm)) x :=
  ((contDiffOn_sig_ci z hs).fderiv_of_isOpen (isOpen_ci_source z hs) (by simp)).contDiffAt
    ((isOpen_ci_source z hs).mem_nhds hx)

lemma contDiffAt_inv_part {s : ℝ} (hs : s ^ 2 = 1) {π : ℂ → C2 →L[ℝ] ℂ}
    (hπ : ContDiff ℝ ∞ π) {x : E2} (hx : x ∈ s2ci z ⁻¹' (holChart s hs).source) :
    ContDiffAt ℝ ∞ (fun x => fderiv ℝ (chartAt E2 z ∘ (holChart s hs).symm)
      ((holChart s hs ∘ (chartAt E2 z).symm) x) ∘L π ((holChart s hs ∘ (chartAt E2 z).symm) x))
      x := by
  have hg : ContDiffAt ℝ ∞ (holChart s hs ∘ (chartAt E2 z).symm) x :=
    (contDiffOn_sig_ci z hs).contDiffAt ((isOpen_ci_source z hs).mem_nhds hx)
  have hW : (holChart s hs ∘ (chartAt E2 z).symm) x ∈
      (holChart s hs).symm ⁻¹' (chartAt E2 z).source := by
    change (holChart s hs).symm (holChart s hs (s2ci z x)) ∈ (chartAt E2 z).source
    rw [(holChart s hs).left_inv hx]
    exact s2ci_mem z x
  have hF : ContDiffAt ℝ ∞ (fderiv ℝ (chartAt E2 z ∘ (holChart s hs).symm))
      ((holChart s hs ∘ (chartAt E2 z).symm) x) :=
    ((contDiffOn_ch_symm z hs).fderiv_of_isOpen (isOpen_symm_source z hs) (by simp)).contDiffAt
      ((isOpen_symm_source z hs).mem_nhds hW)
  exact (hF.comp x hg).clm_comp ((hπ.contDiffAt).comp x hg)

/-- **`Ψ` is smooth in the charts of `S²`.** -/
theorem contDiff_s2PsiC : ContDiff ℝ ∞ (s2PsiC z) := by
  refine contDiff_iff_contDiffAt.2 fun x₀ => ?_
  have key : ∀ {s : ℝ} (hs : s ^ 2 = 1) (ι : ℂ →L[ℝ] C2),
      (∀ x ∈ s2ci z ⁻¹' (holChart s hs).source,
        s2Psi (s2ci z x) = (1 - P2 (s2ci z x)) ∘L ι ∘L DsigS s hs (s2ci z x)) →
      x₀ ∈ s2ci z ⁻¹' (holChart s hs).source → ContDiffAt ℝ ∞ (s2PsiC z) x₀ := by
    intro s hs ι hΨ hx₀
    have hG : ContDiffAt ℝ ∞ (fun x => (1 - P2 (s2ci z x)) ∘L ι ∘L
        fderiv ℝ (holChart s hs ∘ (chartAt E2 z).symm) x) x₀ :=
      (contDiffAt_const.sub (contDiff_P2_ci z).contDiffAt).clm_comp
        (contDiffAt_const.clm_comp (contDiffAt_fderiv_sig_ci z hs hx₀))
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ci_source z hs).mem_nhds hx₀] with x hx
    have h := s2_DsigS_tcc z hs hx (s2ci_mem z x)
    rw [s2ci_right] at h
    rw [s2PsiC, hΨ x hx, ← h]
    rfl
  by_cases h2 : s2ci z x₀ = pt 2
  · exact key (by norm_num) s2vL (fun x hx => s2Psi_tau hx) (by rw [mem_preimage, h2]; exact
      pt2_mem_tauC)
  · exact key (by norm_num) s2vR (fun x hx => s2Psi_sig ((mem_sig_source_iff _).1 hx))
      ((mem_sig_source_iff _).2 h2)

/-- **`Ψ⁻¹` is smooth in the charts of `S²`.** -/
theorem contDiff_s2PsiInvC : ContDiff ℝ ∞ (s2PsiInvC z) := by
  refine contDiff_iff_contDiffAt.2 fun x₀ => ?_
  have key : ∀ {s : ℝ} (hs : s ^ 2 = 1) {π : ℂ → C2 →L[ℝ] ℂ}, ContDiff ℝ ∞ π →
      (∀ x ∈ s2ci z ⁻¹' (holChart s hs).source,
        s2PsiInv (s2ci z x) = DtauS s hs (holChart s hs (s2ci z x)) ∘L
          π (holChart s hs (s2ci z x))) →
      x₀ ∈ s2ci z ⁻¹' (holChart s hs).source → ContDiffAt ℝ ∞ (s2PsiInvC z) x₀ := by
    intro s hs π hπ hΨ hx₀
    refine (contDiffAt_inv_part z hs hπ hx₀).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ci_source z hs).mem_nhds hx₀] with x hx
    have h := s2_tcc_DtauS z hs hx (s2ci_mem z x)
    rw [s2PsiInvC, hΨ x hx, ← ContinuousLinearMap.comp_assoc, h]
    rfl
  by_cases h2 : s2ci z x₀ = pt 2
  · exact key (by norm_num) contDiff_s2piM (fun x hx => s2PsiInv_tau hx)
      (by rw [mem_preimage, h2]; exact pt2_mem_tauC)
  · exact key (by norm_num) contDiff_s2piP
      (fun x hx => s2PsiInv_sig ((mem_sig_source_iff _).1 hx)) ((mem_sig_source_iff _).2 h2)

end GWMemoir
