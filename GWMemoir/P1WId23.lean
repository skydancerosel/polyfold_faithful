import GWMemoir.P1WId22

/-!
# The derivative of a map of class `H³` is of class `H²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2–1.3 (pp. 7–8), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`: the section `∂̄_J` takes values in the forms of class `(2, δ₀)`.

* **`p1wi_fd`**: if `g` is of class `3` near `w` (`SobInvAt`) and continuous near `w`, then `Dg` is
  of class `2` near `w`;
* **`p1wi_end_fd`**: if `F` is of class `(3, δ)` at the end of the half cylinder and `C¹` there,
  then its partial derivatives are of class `(2, δ)`;
* **`p1wi_F_d`**: `Tv` along a map `v : S² → S²` of class `3` is of class `2`, and is continuous.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open AreaR

local notation "β" => Real.smoothTransition

/-! ## 1. In the plane -/

section Plane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : (ℝ × ℝ) ≃L[ℝ] V}

/-- The elements of `H³` have derivatives with continuous periodic representatives of class `2`. -/
theorem p1wi_H3_d {δ : ℝ} {hδ : 0 ≤ δ} (a : H 3 hδ) {F : ℝ × ℝ → ℝ}
    (ha : (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] F) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUs : U ⊆ openStrip) (hF : ContinuousOn F U) : ∀ x ∈ U, HasFDerivAt F
      (gwIsoQ_repH (dsH 2 hδ a) x • ContinuousLinearMap.fst ℝ ℝ ℝ +
        gwIsoQ_repH (dtH 2 hδ a) x • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  obtain ⟨G, gs, gt, hG, hgs, hgt, hwG, hs, ht, hder⟩ := exists_C1_rep a
  have key : ∀ {f g : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}, IsOpen W → W ⊆ openStrip → ContinuousOn f W →
      ContinuousOn g W → f =ᵐ[cyl] g → EqOn f g W := fun {f g W} hW hWs hf hg h => by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hW hf hg
    rw [cyl_eq_restrict] at h
    exact ae_restrict_of_ae_restrict_of_subset
      (hWs.trans (prod_mono le_rfl Ioo_subset_Ioc_self)) h
  have e1 : EqOn F G U := key hU hUs hF hG.continuousOn (ha.symm.trans hwG)
  have e2 : EqOn gs (gwIsoQ_repH (dsH 2 hδ a)) openStrip := key isOpen_openStrip subset_rfl
    hgs.continuousOn (gwIsoQ_repH_continuous _).continuousOn (hs.symm.trans (gwIsoQ_repH_ae _))
  have e3 : EqOn gt (gwIsoQ_repH (dtH 2 hδ a)) openStrip := key isOpen_openStrip subset_rfl
    hgt.continuousOn (gwIsoQ_repH_continuous _).continuousOn (ht.symm.trans (gwIsoQ_repH_ae _))
  intro x hx
  have h1 := hder x (hUs hx)
  rw [e2 (hUs hx), e3 (hUs hx)] at h1
  exact h1.congr_of_eventuallyEq (e1.eventuallyEq_of_mem (hU.mem_nhds hx))

/-- **The derivative of a function of class `3` is of class `2`.** -/
theorem p1wi_fd_scalar {g : V → ℝ} {w : V} {O : Set V} (hO : O ∈ 𝓝 w) (hgc : ContinuousOn g O)
    (h : SobInvAt L 3 g w) (v : V) : SobInvAt L 2 (fun x => fderiv ℝ g x v) w := by
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 hO
  set c : ℝ := r / (‖(L : (ℝ × ℝ) →L[ℝ] V)‖ + 1) with hc
  have hcpos : 0 < c := by positivity
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c := nhdsWithin_le_nhds (gt_mem_nhds hcpos)
  obtain ⟨ε, ⟨hgood, hεc⟩, hε0⟩ := ((h.2.and hev).and self_mem_nhdsWithin).exists
  have hε0' : (0 : ℝ) < ε := hε0
  have hpl : ∀ p ∈ areaHDisc, sobInv_pl L w ε p ∈ O := by
    intro p hp
    apply hrO
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt (sobInv_norm_pl_sub L w (areaHDisc_sub_K hp) hε0'.le) ?_
    have hL := norm_nonneg (L : (ℝ × ℝ) →L[ℝ] V)
    calc ε * ‖(L : (ℝ × ℝ) →L[ℝ] V)‖ ≤ ε * (‖(L : (ℝ × ℝ) →L[ℝ] V)‖ + 1) := by gcongr; simp
      _ < c * (‖(L : (ℝ × ℝ) →L[ℝ] V)‖ + 1) := by gcongr
      _ = r := by rw [hc]; field_simp
  have hplc : Continuous (sobInv_pl L w ε) := (sobInv_contDiff_pl L w ε).continuous
  obtain ⟨a, ha⟩ := hgood (ContinuousLinearMap.id ℝ ℝ)
  have hstrip : areaHDisc ⊆ openStrip := areaHDisc_sub
  have hd := p1wi_H3_d a ha isOpen_areaHDisc hstrip
    ((sobInv_contDiff_χ.continuous.continuousOn).mul (hgc.comp hplc.continuousOn hpl))
  -- on the disc the cut-off is `1`
  have hone : EqOn (fun p => g (sobInv_pl L w ε p))
      (sobInv_cut L g (ContinuousLinearMap.id ℝ ℝ) w ε) areaHDisc := fun p hp => by
    have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 := le_of_lt hp
    simp [sobInv_cut, sobInv_χ_eq_one hp']
  set r₁ := gwIsoQ_repH (dsH 2 (le_refl (0 : ℝ)) a)
  set r₂ := gwIsoQ_repH (dtH 2 (le_refl (0 : ℝ)) a)
  set M : V →L[ℝ] ℝ × ℝ := (L.symm : V →L[ℝ] ℝ × ℝ).comp (ε⁻¹ • ContinuousLinearMap.id ℝ V) with hM
  have hMd : ∀ x, HasFDerivAt (sobInv_plInv L w ε) M x := fun x => by
    have h1 : HasFDerivAt (fun v : V => ε⁻¹ • (v - w)) (ε⁻¹ • ContinuousLinearMap.id ℝ V) x :=
      ((hasFDerivAt_id x).sub_const w).const_smul ε⁻¹
    exact (((L.symm : V →L[ℝ] ℝ × ℝ).hasFDerivAt).comp x h1).add_const _
  have hz : sobInv_plInv L w ε w = ((0 : ℝ), (1 / 2 : ℝ)) := by simp [sobInv_plInv]
  have hIc : Continuous (sobInv_plInv L w ε) := (sobInv_contDiff_plInv L w ε).continuous
  have hcmp : ∀ u : H 2 (le_refl (0 : ℝ)),
      SobInvAt L 2 (fun x => gwIsoQ_repH u (sobInv_plInv L w ε x)) w := fun u =>
    SobInvAt.comp (φ := sobInv_pl L w ε) (gwIsoCmpA_repH_sobInvAt u (0, 1 / 2)) hz
      (Eventually.of_forall fun y => ⟨(sobInv_contDiff_plInv L w ε).contDiffAt,
        sobInv_pl_plInv L w hε0'.ne' y,
        (sobInv_contDiff_pl L w ε).contDiffAt.differentiableAt (by simp)⟩)
  refine ((gwIsoIR_sobInvAt_clm (hcmp (dsH 2 (le_refl (0 : ℝ)) a))
    ((M v).1 • ContinuousLinearMap.id ℝ ℝ)).add
    (gwIsoIR_sobInvAt_clm (hcmp (dtH 2 (le_refl (0 : ℝ)) a))
      ((M v).2 • ContinuousLinearMap.id ℝ ℝ))).congr ?_
  have hn : ∀ᶠ x in 𝓝 w, sobInv_plInv L w ε x ∈ areaHDisc :=
    hIc.continuousAt.preimage_mem_nhds (by
      rw [hz]; exact isOpen_areaHDisc.mem_nhds areaHDisc_center)
  filter_upwards [hn] with x hx
  have h1 := ((hd _ hx).congr_of_eventuallyEq
    (hone.eventuallyEq_of_mem (isOpen_areaHDisc.mem_nhds hx))).comp x (hMd x)
  have e : (fun p => g (sobInv_pl L w ε p)) ∘ sobInv_plInv L w ε = g := by
    funext y; simp [sobInv_pl_plInv L w hε0'.ne']
  rw [e] at h1
  rw [h1.fderiv]
  simp only [Pi.add_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  ring

/-- **The derivative of a map of class `3` is of class `2`.** -/
theorem p1wi_fd [FiniteDimensional ℝ V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : V → E} {w : V} {O : Set V} (hO : O ∈ 𝓝 w) (hgc : ContinuousOn g O)
    (h : SobInvAt L 3 g w) : SobInvAt L 2 (fun x => fderiv ℝ g x) w := by
  have hC : ∀ᶠ x in 𝓝 w, DifferentiableAt ℝ g x :=
    ((areaH_contDiffAt_of_sobInvAt L le_rfl hO hgc h).eventually (by simp)).mono fun x hx =>
      hx.differentiableAt (by simp)
  have h1 := p1wi_sum (L := L) (k := 2) (w := w) Finset.univ fun i _ =>
    p1wi_sum (L := L) (k := 2) (w := w) Finset.univ fun j _ =>
      gwIsoCmpA_sobInvAt_vec (p1wi_fd_scalar hO ((p1wiCo E i).continuous.comp_continuousOn hgc)
        (p1wi_coord h i) (Module.finBasis ℝ V j))
        ((p1wiCo V j).smulRight (Module.finBasis ℝ E i))
  refine h1.congr (hC.mono fun x hx => ContinuousLinearMap.ext fun v => ?_)
  have e : ∀ i u, fderiv ℝ (p1wiCo E i ∘ g) x u = p1wiCo E i (fderiv ℝ g x u) :=
    fun i u => congrArg (fun T : V →L[ℝ] ℝ => T u)
      ((p1wiCo E i).hasFDerivAt.comp x hx.hasFDerivAt).fderiv
  simp only [_root_.sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  conv_rhs => rw [← p1wiCo_sum (fderiv ℝ g x v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e2 : (p1wiCo E i) (fderiv ℝ g x v) =
      ∑ j, p1wiCo V j v * p1wiCo E i (fderiv ℝ g x (Module.finBasis ℝ V j)) := by
    conv_lhs => rw [← p1wiCo_sum v]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [e2, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e, smul_smul, mul_comm]

end Plane

/-! ## 2. At the end of the half cylinder -/

/-- **The partial derivatives of a map of class `(3, δ)` are of class `(2, δ)`.** -/
theorem p1wi_end_fd {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {δ : ℝ}
    {F : ℝ × ℝ → W} (h : P1WiEnd 3 δ F) {s₁ : ℝ} (hC : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → ContDiffAt ℝ 1 F p)
    (e : ℝ × ℝ) : P1WiEnd 2 δ fun p => fderiv ℝ F p e := by
  obtain ⟨s₀, h1, h2, h3⟩ := h
  set a := max s₀ s₁ + 1 with ha
  have ha0 : s₀ < a := by have := le_max_left s₀ s₁; linarith
  have ha1 : s₁ ≤ a := by have := le_max_right s₀ s₁; linarith
  refine ⟨a + 1, fun p hp => ?_, fun s t hs => ?_, fun s hs ℓ => ?_⟩
  · exact ((hC p (by linarith)).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const
  · have hτ : HasFDerivAt (fun q : ℝ × ℝ => q + (0, 1)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (s, t) :=
      (hasFDerivAt_id _).add_const _
    have hD := (hC (s, t + 1) (by simp only; linarith)).differentiableAt (by simp)
    have hD' : HasFDerivAt F (fderiv ℝ F (s, t + 1)) ((fun q : ℝ × ℝ => q + (0, 1)) (s, t)) := by
      have : (fun q : ℝ × ℝ => q + (0, 1)) (s, t) = (s, t + 1) := by simp
      rw [this]; exact hD.hasFDerivAt
    have h4 := hD'.comp (s, t) hτ
    have h5 : F =ᶠ[𝓝 (s, t)] F ∘ fun q : ℝ × ℝ => q + (0, 1) := by
      have : {q : ℝ × ℝ | s₀ < q.1} ∈ 𝓝 (s, t) :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds (by
          simp only [mem_ofPred_eq]; linarith)
      filter_upwards [this] with q hq
      have := h2 q.1 q.2 (le_of_lt hq)
      simp only [comp_apply]
      rw [show q + (0, 1) = (q.1, q.2 + 1) by ext <;> simp, this]
    have h6 := (h4.congr_of_eventuallyEq h5).fderiv
    exact (congrArg (fun T : ℝ × ℝ →L[ℝ] W => T e) h6).symm
  · obtain ⟨hδ, u, hu⟩ := h3 a ha0.le ℓ
    have hfc := p1wi_rd_cont (f := fun p => ℓ (F p)) (s₀ := s₀) (s := a)
      (fun p hp => ℓ.continuous.continuousAt.comp (h1 p hp)) ha0.le
    have hd := p1wi_H3_d u hu isOpen_openStrip subset_rfl hfc.continuousOn
    have k1 : P1WiH 2 δ fun p => gwIsoQ_repH (dsH 2 hδ u) p :=
      ⟨hδ, dsH 2 hδ u, gwIsoQ_repH_ae _⟩
    have k2 : P1WiH 2 δ fun p => gwIsoQ_repH (dtH 2 hδ u) p :=
      ⟨hδ, dtH 2 hδ u, gwIsoQ_repH_ae _⟩
    refine (((k1.smul e.1).add (k2.smul e.2)).cut s).congr ?_
    filter_upwards [ae_openStrip] with p hp
    by_cases hps : p.1 ≤ s
    · simp only [Real.smoothTransition.zero_of_nonpos (show p.1 - s ≤ 0 by linarith), zero_mul]
    · push Not at hps
      congr 1
      have hD := (hC p (by linarith)).differentiableAt (by simp)
      have h4 : (fun p : ℝ × ℝ => β (p.1 - a) * ℓ (F p)) =ᶠ[𝓝 p] fun p => ℓ (F p) := by
        have : {q : ℝ × ℝ | s < q.1} ∈ 𝓝 p :=
          (isOpen_lt continuous_const continuous_fst).mem_nhds hps
        filter_upwards [this] with q hq
        have hq : s < q.1 := hq
        rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
      have h5 := (hd p hp).congr_of_eventuallyEq h4.symm
      have h6 := h5.unique (ℓ.hasFDerivAt.comp p hD.hasFDerivAt)
      have h7 := congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T e) h6
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, ContinuousLinearMap.comp_apply] at h7
      rw [← h7]; ring

/-! ## 3. The tangent map of a map of `S²` -/

section Sphere

variable {v : S2 → S2} {z : S2}

/-- The tangent map in `ℝ³`, as a derivative. -/
lemma p1wi_hat_dv {y : S2} (h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) v y) :
    p1wiHat y (v y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) v y) =
      fderiv ℝ (fun e : E3 => (v (retr e) : E3)) (y : E3) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (y : E3) :=
    (contMDiffAt_retr y).mdifferentiableAt (by simp)
  have h2' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) v (retr (y : E3)) := by rwa [retr_coe]
  have h3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (v (retr (y : E3))) :=
    (contMDiff_coe_sphere (m := ∞) (n := 2)).mdifferentiable (by simp) _
  have e1 := mfderiv_comp (y : E3) (g := (Subtype.val : S2 → E3)) (f := v ∘ retr) h3
    (h2'.comp (y : E3) h1)
  have e2 := mfderiv_comp (y : E3) (g := v) (f := retr) h2' h1
  rw [← mfderiv_eq_fderiv]
  refine Eq.trans ?_ e1.symm
  rw [e2, Function.comp_apply, retr_coe]
  rfl

/-- **A continuous map of class `3` is `C¹`.** -/
theorem p1wi_U_c1 (hv : Continuous v) (h : P1WiU v z) :
    ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 v y := by
  have hgc : Continuous fun x => (v ((extChartAt 𝓘(ℝ, E2) z).symm x) : E3) :=
    continuous_subtype_val.comp (hv.comp (contMDiff_s2_symm z).continuous)
  have h1 := (areaH_contDiffAt_of_sobInvAt sobInv_LE2 le_rfl univ_mem hgc.continuousOn h).eventually
    (by simp)
  have h2 := (continuousAt_extChartAt (I := 𝓘(ℝ, E2)) z).eventually h1
  filter_upwards [h2, extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) z,
    eventually_eventually_nhds.2 (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) z)] with y hy hys hyn
  have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (extChartAt 𝓘(ℝ, E2) z) y :=
    contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hys)
  have h4 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) 1 (fun y => (v y : E3)) y := by
    refine (hy.contMDiffAt.comp y h3).congr_of_eventuallyEq (hyn.mono fun x hx => ?_)
    simp only [comp_apply]
    rw [(extChartAt 𝓘(ℝ, E2) z).left_inv hx]
  have h5 : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) 1 retr (v y : E3) :=
    (contMDiffAt_retr (v y)).of_le (by simp)
  exact (h5.comp y h4).congr_of_eventuallyEq (Eventually.of_forall fun x => (retr_coe _).symm)

/-- **The tangent map of a map of class `3` is of class `2`**, and is continuous. -/
theorem p1wi_F_d (hv : Continuous v) (h : P1WiU v z) :
    P1WiF v (fun y => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) v y) z ∧
      ContinuousAt (p1wiHF v fun y => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) v y) z := by
  set ψ := extChartAt 𝓘(ℝ, E2) z with hψ
  set g : E2 → E3 := fun x => (v (ψ.symm x) : E3) with hg
  have hzs : z ∈ ψ.source := mem_extChartAt_source z
  have hgc : Continuous g :=
    continuous_subtype_val.comp (hv.comp (contMDiff_s2_symm z).continuous)
  have h1 : SobInvAt sobInv_LE2 2 (fun x => fderiv ℝ g x) (ψ z) :=
    p1wi_fd univ_mem hgc.continuousOn h
  have hgC := (areaH_contDiffAt_of_sobInvAt sobInv_LE2 le_rfl univ_mem hgc.continuousOn
    h).eventually (by simp)
  have hψc : ContinuousAt ψ z := continuousAt_extChartAt z
  have key : ∀ᶠ y in 𝓝 z, (fderiv ℝ g (ψ y)).comp (p1wiT1 z (y : E3)) =
      p1wiHat y (v y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) v y) := by
    filter_upwards [p1wi_U_c1 hv h, hψc.eventually hgC, (isOpen_extChartAt_source z).mem_nhds hzs]
      with y h2 h3 h4
    rw [p1wi_hat_dv (h2.mdifferentiableAt (by simp))]
    have h5 := (p1wi_chart_retr h4).self_of_nhds.differentiableAt (by simp)
    have h6 : DifferentiableAt ℝ g (ψ (retr (y : E3))) := by
      rw [retr_coe]; exact h3.differentiableAt (by simp)
    have h7 := h6.hasFDerivAt.comp (y : E3) h5.hasFDerivAt
    have h8 : (fun e : E3 => (v (retr e) : E3)) =ᶠ[𝓝 (y : E3)] g ∘ fun e => ψ (retr e) := by
      have : ∀ᶠ e in 𝓝 (y : E3), retr e ∈ ψ.source := by
        refine (contMDiffAt_retr y).continuousAt.preimage_mem_nhds ?_
        rw [retr_coe]; exact (isOpen_extChartAt_source z).mem_nhds h4
      filter_upwards [this] with e he
      simp only [hg, comp_apply]
      rw [ψ.left_inv he]
    rw [(h7.congr_of_eventuallyEq h8).fderiv, retr_coe]
    rfl
  have hT : SobInvHloc 3 (fun y : S2 => p1wiT1 z (y : E3)) z := by
    refine p1wi_comp (p1wi_hloc_id 3) (T := p1wiT1 z) ?_
    change ∀ᶠ e in 𝓝 (ψ.symm (ψ z) : E3), _
    rw [ψ.left_inv hzs]
    exact p1wiT1_smooth hzs
  constructor
  · refine p1wi_hloc_congr (f := fun y => (fderiv ℝ g (ψ y)).comp (p1wiT1 z (y : E3))) ?_ key
    refine (p1wi_clm23 h1 hT).congr (Eventually.of_forall fun x => ?_)
    simp only [comp_apply]
    rw [ψ.right_inv (by rw [hψ, S2_target]; trivial)]
  · refine ContinuousAt.congr ?_ key
    refine ContinuousAt.clm_comp (ContinuousAt.comp (g := fun x => fderiv ℝ g x) h1.1 hψc) ?_
    exact ContinuousAt.comp (g := p1wiT1 z) (p1wiT1_smooth hzs).self_of_nhds.continuousAt
      continuous_subtype_val.continuousAt

end Sphere

end GWMemoir
