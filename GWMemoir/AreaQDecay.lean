import GWMemoir.AreaQHolo

/-!
# Decay at a nodal point from the class `(3, δ)` in any holomorphic chart

The library's class `(k, δ)` at a nodal point (`IsClassNear`) is read in the polar coordinates
of some `j`-holomorphic chart `φ` at the point, which need not be onto `ℂ`.  This file derives
the power decay at the nodal point of `twoSpheres` from that condition alone.

* `areaQ_memH_mul`: a bounded measurable `F ∈ H^{k,δ}`, `δ ≥ 0`, times a multiplier `χ(s)` is in
  `H^{k,δ}`.
* **`areaQ_decayAt_of_polar_local`**: a map `f : ℂ → E`, continuous on an open `S ⊇ {e^{-2π(s+it)}
  : s ≥ s₀} ∪ {0}`, `C¹` off `0` on a ball, with polar readings `areaPPolar f s₀ ℓ ∈ H^{3,δ}`,
  decays at `0` (`0 < δ ≤ 2π`).  The map is cut off to a globally defined one and the reading is
  shifted by a multiplier, so the global `areaP_decayAt_of_polar` applies.
* **`areaQ_decayAt_side`**: for `η` of class `H^{k,δ}` (`SobInvSec k δ`, `k ≥ 3`), of class
  `(3, δ)` at `ι(e₂)` in the sense of `IsClassNear` (any holomorphic chart), `η ∘ ι` decays at
  `e₂` in the coordinate `σ₋₁`; the change to `σ₋₁` is `areaQ_chart_local`.
* `areaQ_decayAt_inl`, `areaQ_decayAt_inr`: the same in the charts of `twoSpheres`.
-/

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Multipliers on bounded elements of `H^{k,δ}` -/

/-- **A multiplier on a bounded function of class `H^{k,δ}`**. -/
lemma areaQ_memH_mul {k : ℕ} {δ M : ℝ} (hδ : 0 ≤ δ) {F : ℝ × ℝ → ℝ}
    (hFm : AEStronglyMeasurable F cyl) (hFb : ∀ x, |F x| ≤ M) (hH : MemH k δ F)
    {χ : ℝ → ℝ} (hχ : Mult k χ) : MemH k δ fun x => χ x.1 * F x := by
  obtain ⟨g, hg, hgw⟩ := hH 0 0 (by omega)
  have hg2 : MemLp g 2 cyl := memLp_of_weighted hδ hgw
  have hFg : F =ᵐ[cyl] g := areaP_ae_eq_of_weak hFm hFb hg hg2
  have hFL : MemLp F 2 cyl := hg2.ae_eq hFg.symm
  set u : Hsub k hδ := ⟨hFL.toLp F, mem_Hsub_toLp hδ hFL hH⟩
  have hmem : MemH k δ (mulχ χ hχ (u : Lp ℝ 2 cyl)) := mulχ_mem hχ u
  refine memH_congr hmem ?_
  filter_upwards [coeFn_mulχ χ hχ (u : Lp ℝ 2 cyl), hFL.coeFn_toLp] with x h1 h2
  rw [h1]
  change χ x.1 * (hFL.toLp F) x = _
  rw [h2]

/-- The shifted transition `s ↦ β(s - a)` is a multiplier. -/
lemma areaQ_mult_tr (a : ℝ) (m : ℕ) : Mult m fun s => Real.smoothTransition (s - a) := by
  have hc : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (s - a) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  refine mult_of_deriv hc (C := 1) (fun s => by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _) ?_ m
  refine HasCompactSupport.intro (isCompact_Icc (a := a) (b := a + 1)) fun s hs => ?_
  simp only [mem_Icc, not_and_or, not_le] at hs
  rcases hs with hs | hs
  · have h : (fun s => Real.smoothTransition (s - a)) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hs] with y hy
      rw [Real.smoothTransition.zero_of_nonpos (by simp at hy; linarith)]
    rw [h.deriv_eq, deriv_const]
  · have h : (fun s => Real.smoothTransition (s - a)) =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      rw [Real.smoothTransition.one_of_one_le (by simp at hy; linarith)]
    rw [h.deriv_eq, deriv_const]

/-! ## 2. Decay from a local reading -/

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma areaQ_closedBall_subset {S : Set ℂ} {s₀ : ℝ} (h0S : (0 : ℂ) ∈ S)
    (hball : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ S) :
    Metric.closedBall (0 : ℂ) (Real.exp (-2 * Real.pi * s₀)) ⊆ S := by
  intro w hw
  by_cases hw0 : w = 0
  · rw [hw0]; exact h0S
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  have hπ := Real.pi_pos
  have hl : Real.log ‖w‖ ≤ -2 * Real.pi * s₀ := by
    rw [← Real.log_exp (-2 * Real.pi * s₀)]
    exact Real.log_le_log (norm_pos_iff.2 hw0) hw
  have hp : s₀ ≤ (areaPPre w).1 := by
    simp only [areaPPre]
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [← expPolar_areaPPre hw0]
  exact hball _ hp

/-- **Decay at `0` from a local polar reading of class `(3, δ)`.** -/
theorem areaQ_decayAt_of_polar_local {f : ℂ → E} {S : Set ℂ} (hS : IsOpen S)
    (hfS : ContinuousOn f S) {s₀ : ℝ} (h0S : (0 : ℂ) ∈ S)
    (hball : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ S) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hrS : Metric.ball (0 : ℂ) r₁ ⊆ S) (hC1 : ∀ w : ℂ, w ≠ 0 → ‖w‖ < r₁ → ContDiffAt ℝ 1 f w)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi)
    (hH : ∀ ℓ : E →L[ℝ] ℝ, MemH 3 δ (areaPPolar f s₀ ℓ)) : AreaPDecayAt f 0 := by
  have hπ := Real.pi_pos
  -- the polar readings are continuous and bounded
  have hFc : ∀ ℓ : E →L[ℝ] ℝ, Continuous (areaPPolar f s₀ ℓ) := by
    intro ℓ
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.1 < s₀
    · have h : areaPPolar f s₀ ℓ =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q hq
        rw [areaPPolar, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      exact continuousAt_const.congr h.symm
    · push Not at hp
      have hfc : ContinuousAt f (expPolar p) :=
        hfS.continuousAt (hS.mem_nhds (hball p hp))
      unfold areaPPolar
      have hst : Continuous fun q : ℝ × ℝ => Real.smoothTransition (q.1 - s₀) :=
        Real.smoothTransition.continuous.comp (continuous_fst.sub continuous_const)
      exact hst.continuousAt.mul
        (ℓ.continuous.continuousAt.comp ((hfc.comp continuous_expPolar.continuousAt).sub
          continuousAt_const))
  have hsub := areaQ_closedBall_subset h0S hball
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ)
    (Real.exp (-2 * Real.pi * s₀))).exists_bound_of_continuousOn (hfS.mono hsub)
  have hFb : ∀ ℓ : E →L[ℝ] ℝ, ∀ p, |areaPPolar f s₀ ℓ p| ≤ ‖ℓ‖ * (C + ‖f 0‖) := by
    intro ℓ p
    have hC0 : ‖f 0‖ ≤ C := hC 0 (Metric.mem_closedBall_self (Real.exp_pos _).le)
    unfold areaPPolar
    by_cases hp : p.1 ≤ s₀
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, abs_zero]
      exact mul_nonneg (norm_nonneg _) (by linarith [norm_nonneg (f 0)])
    · push Not at hp
      have hmem : expPolar p ∈ Metric.closedBall (0 : ℂ) (Real.exp (-2 * Real.pi * s₀)) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_expPolar]
        exact Real.exp_le_exp.2 (by nlinarith)
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      calc Real.smoothTransition (p.1 - s₀) * |ℓ (f (expPolar p) - f 0)|
          ≤ 1 * (‖ℓ‖ * ‖f (expPolar p) - f 0‖) :=
            mul_le_mul (Real.smoothTransition.le_one _) (ℓ.le_opNorm _) (abs_nonneg _)
              zero_le_one
        _ ≤ ‖ℓ‖ * (C + ‖f 0‖) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hC _ hmem]))
              (norm_nonneg _)
  -- the cut-off map
  set χ : ContDiffBump (0 : ℂ) := ⟨r₁ / 4, r₁ / 2, by positivity, by linarith⟩ with hχdef
  set g : ℂ → E := fun w => f 0 + χ w • (f w - f 0) with hgdef
  have hfar : ∀ w : ℂ, r₁ ≤ ‖w‖ → g =ᶠ[𝓝 w] fun _ => f 0 := by
    intro w hw
    have : ∀ᶠ y in 𝓝 w, r₁ / 2 < ‖y‖ :=
      continuous_norm.continuousAt.eventually (lt_mem_nhds (by linarith))
    filter_upwards [this] with y hy
    have h0 : χ y = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact hy.le)
    simp [hgdef, h0]
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : ‖w‖ < r₁
    · have hfc : ContinuousAt f w :=
        hfS.continuousAt (hS.mem_nhds (hrS (by rwa [Metric.mem_ball, dist_zero_right])))
      exact continuousAt_const.add (χ.continuous.continuousAt.smul (hfc.sub continuousAt_const))
    · push Not at hw
      exact continuousAt_const.congr (hfar w hw).symm
  have hgC1 : ∀ w : ℂ, w ≠ 0 → ContDiffAt ℝ 1 g w := by
    intro w hw0
    by_cases hw : ‖w‖ < r₁
    · exact contDiffAt_const.add ((χ.contDiff (n := 1)).contDiffAt.smul
        ((hC1 w hw0 hw).sub contDiffAt_const))
    · push Not at hw
      exact contDiffAt_const.congr_of_eventuallyEq (hfar w hw)
  have hg0 : g 0 = f 0 := by simp [hgdef]
  -- the shifted reading
  set s₁ : ℝ := max (s₀ + 1) (Real.log (4 / r₁) / (2 * Real.pi)) with hs₁
  have hsmall : Real.exp (-2 * Real.pi * s₁) ≤ r₁ / 4 := by
    have h1 : -2 * Real.pi * s₁ ≤ -Real.log (4 / r₁) := by
      have : Real.log (4 / r₁) / (2 * Real.pi) ≤ s₁ := le_max_right _ _
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    calc Real.exp (-2 * Real.pi * s₁) ≤ Real.exp (-Real.log (4 / r₁)) := Real.exp_le_exp.2 h1
      _ = r₁ / 4 := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
          field_simp
  have hpol : ∀ ℓ : E →L[ℝ] ℝ, areaPPolar g s₁ ℓ =
      fun p => Real.smoothTransition (p.1 - s₁) * areaPPolar f s₀ ℓ p := by
    intro ℓ
    funext p
    simp only [areaPPolar, hg0]
    by_cases hp : p.1 ≤ s₁
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
    · push Not at hp
      have hn : ‖expPolar p‖ ≤ r₁ / 4 := by
        rw [norm_expPolar]
        exact (Real.exp_le_exp.2 (by nlinarith)).trans hsmall
      have h1 : χ (expPolar p) = 1 :=
        χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact hn)
      have hs1 : s₀ + 1 ≤ s₁ := le_max_left _ _
      have h2 : Real.smoothTransition (p.1 - s₀) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      simp only [hgdef, h1, one_smul, add_sub_cancel, h2, one_mul]
  have hHg : ∀ ℓ : E →L[ℝ] ℝ, MemH 3 δ (areaPPolar g s₁ ℓ) := by
    intro ℓ
    rw [hpol ℓ]
    exact areaQ_memH_mul hδ.le (hFc ℓ).aestronglyMeasurable (hFb ℓ) (hH ℓ) (areaQ_mult_tr s₁ 3)
  have hdec := areaP_decayAt_of_polar hg hgC1 hδ hδ' hHg
  refine hdec.congr ?_
  have : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w‖ < r₁ / 4 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp; linarith))
  filter_upwards [this] with w hw
  have h1 : χ w = 1 :=
    χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact hw.le)
  simp [hgdef, h1]

/-- **From the coordinate `σ₋₁` to the chart of `S²`** at `e₂`. -/
theorem areaQ_decay_ext {g : S2 → E} (hdec : AreaPDecayAt (g ∘ nodeU_chart.symm) 0) :
    AreaPDecayAt (g ∘ (extChartAt 𝓘(ℝ, E2) (pt 2)).symm) (extChartAt 𝓘(ℝ, E2) (pt 2) (pt 2)) := by
  have hsm := contMDiff_holChart_symm (-1) (by norm_num)
  set y₀ := extChartAt 𝓘(ℝ, E2) (pt 2) (pt 2) with hy₀
  set τ : E2 → ℂ := fun y => nodeU_chart ((extChartAt 𝓘(ℝ, E2) (pt 2)).symm y) with hτdef
  set σ : ℂ → E2 := fun w => extChartAt 𝓘(ℝ, E2) (pt 2) (nodeU_chart.symm w) with hσdef
  have hsrc : pt 2 ∈ nodeU_chart.source := pt2_mem_holChart_neg_source
  have hsymm0 : (extChartAt 𝓘(ℝ, E2) (pt 2)).symm y₀ = pt 2 := extChartAt_to_inv _
  have hsrc' : (extChartAt 𝓘(ℝ, E2) (pt 2)).symm y₀ ∈ nodeU_chart.source := by
    rw [hsymm0]; exact hsrc
  have htgt : (extChartAt 𝓘(ℝ, E2) (pt 2)).target ∈ 𝓝 y₀ := by
    rw [S2_target]; exact univ_mem
  have hsymmC : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) (pt 2)).symm y₀ :=
    (contMDiffOn_extChartAt_symm (pt 2)).contMDiffAt htgt
  have hτ : ContDiffAt ℝ 1 τ y₀ :=
    contMDiffAt_iff_contDiffAt.1
      (((contMDiffAt_holChart (-1) (by norm_num) hsrc').comp y₀ hsymmC).of_le (by simp))
  have hext : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) (pt 2))
      (nodeU_chart.symm 0) := by
    rw [nodeSa_chi_symm_zero]; exact contMDiffAt_extChartAt
  have hσ : ContDiffAt ℝ 1 σ 0 :=
    contMDiffAt_iff_contDiffAt.1 ((hext.comp 0 hsm.contMDiffAt).of_le (by simp))
  have h0 : τ y₀ = 0 := by
    simp only [τ]; rw [hsymm0]; exact holChart_neg_pt2
  have hnear : ∀ᶠ y in 𝓝 y₀, (extChartAt 𝓘(ℝ, E2) (pt 2)).symm y ∈ nodeU_chart.source :=
    hsymmC.continuousAt.preimage_mem_nhds (nodeU_chart.open_source.mem_nhds hsrc')
  have hστ : ∀ᶠ y in 𝓝 y₀, σ (τ y) = y := by
    filter_upwards [hnear] with y hy
    simp only [σ, τ]
    rw [nodeU_chart.left_inv hy]
    exact PartialEquiv.right_inv _ (by rw [S2_target]; trivial)
  refine (hdec.comp hτ hσ h0 hστ).congr ?_
  filter_upwards [hnear] with y hy
  simp only [Function.comp, τ]
  rw [nodeU_chart.left_inv hy]

end Local

/-! ## 3. Decay at the nodal points of `twoSpheres` -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {k : ℕ} {δ : ℝ} {η : twoSpheres.S → E} {ι : S2 → S22}

/-- **Decay at a nodal point in the coordinate `σ₋₁`** for a section of class `H^{k,δ}`,
`k ≥ 3`, of class `(3, δ)` at `ι(e₂)` in the sense of `IsClassNear` (some holomorphic chart),
`0 < δ ≤ 2π`. -/
theorem areaQ_decayAt_side (hι : AreaQSide ι) (hk : 3 ≤ k) (hη : SobInvSec k δ η)
    (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi)
    (hcl : twoSpheres.IsClassNear (E := E) 3 δ η (ι (pt 2))) :
    AreaPDecayAt ((fun y => η (ι y)) ∘ nodeU_chart.symm) 0 := by
  obtain ⟨φ, hφ, s₀, hs, hH⟩ := hcl
  obtain ⟨W, hWo, h0W, hWt, hW, hψC1, hρψ⟩ := areaQ_chart_local hι hφ rfl
  set f : ℂ → E := fun w => η (φ.symm w) with hfdef
  have hfS : ContinuousOn f φ.target := hη.1.comp_continuousOn φ.continuousOn_symm
  have h0S : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  have hsymm0 : φ.symm 0 = ι (pt 2) := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
  obtain ⟨r₁, hr₁, hrW⟩ := Metric.isOpen_iff.1 hWo 0 h0W
  have hC1 : ∀ w : ℂ, w ≠ 0 → ‖w‖ < r₁ → ContDiffAt ℝ 1 f w := by
    intro w hw0 hwr
    have hwW : w ∈ W := hrW (by rwa [Metric.mem_ball, dist_zero_right])
    obtain ⟨-, hsw, hρC1⟩ := hW w hwW
    have hρ0 : areaQRho φ ι w ≠ 0 := by
      intro h
      apply hw0
      rw [h, nodeSa_chi_symm_zero, ← hsymm0] at hsw
      calc w = φ (φ.symm w) := (φ.right_inv (hWt hwW)).symm
        _ = φ (φ.symm 0) := congrArg φ hsw
        _ = 0 := φ.right_inv h0S
    have hy : nodeU_chart.symm (areaQRho φ ι w) ≠ pt 2 := sobInv_chi_symm_ne_pt2 hρ0
    have hηC : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 η (ι (nodeU_chart.symm (areaQRho φ ι w))) :=
      twoSpheres.contMDiffAt_of_isHlocNear twoSpheres_target hk hη.1
        (hη.2.2 _ (hι.not_nodal hy))
    have hgC : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) 1 (fun z => ι (nodeU_chart.symm z))
        (areaQRho φ ι w) :=
      ((hι.contMDiff.comp (contMDiff_holChart_symm (-1) (by norm_num))).of_le
        (by simp)).contMDiffAt
    have hh : ContDiffAt ℝ 1 (fun z => η (ι (nodeU_chart.symm z))) (areaQRho φ ι w) :=
      contMDiffAt_iff_contDiffAt.1 (hηC.comp (areaQRho φ ι w) hgC)
    refine (hh.comp w hρC1).congr_of_eventuallyEq ?_
    filter_upwards [hWo.mem_nhds hwW] with w' hw'
    simp only [hfdef, Function.comp]
    exact congrArg η (hW w' hw').2.1
  have hHf : ∀ ℓ : E →L[ℝ] ℝ, MemH 3 δ (areaPPolar f s₀ ℓ) := by
    intro ℓ
    convert hH ℓ using 1
    funext p
    simp only [areaPPolar, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, hfdef]
    rw [hsymm0]
    rfl
  have hdec := areaQ_decayAt_of_polar_local φ.open_target hfS h0S (fun p hp => (hs p hp).1)
    hr₁ (hrW.trans hWt) hC1 hδ hδ' hHf
  have h0W' : areaQPsi φ ι 0 = 0 := areaQPsi_zero hφ rfl
  have hρC0 : ContDiffAt ℝ 1 (areaQRho φ ι) 0 := (hW 0 h0W).2.2
  refine (hdec.comp hψC1 hρC0 h0W' hρψ).congr ?_
  filter_upwards [(isOpen_areaQU hι).mem_nhds (zero_mem_areaQU hφ rfl)] with z hz
  simp only [Function.comp, hfdef]
  exact congrArg η (areaQ_symm_psi hz)

lemma areaQ_isClassNear_inl (hη : SobInvSec k δ η) :
    twoSpheres.IsClassNear (E := E) k δ η (Sum.inl (pt 2)) :=
  hη.2.1 _ rfl _ (Sym2.mem_mk_left _ _)

lemma areaQ_isClassNear_inr (hη : SobInvSec k δ η) :
    twoSpheres.IsClassNear (E := E) k δ η (Sum.inr (pt 2)) :=
  hη.2.1 _ rfl _ (Sym2.mem_mk_right _ _)

/-- `IsClassNear` is monotone in the order `k`. -/
lemma areaQ_isClassNear_mono {x : twoSpheres.S} {k' : ℕ} (hk : k' ≤ k)
    (h : twoSpheres.IsClassNear (E := E) k δ η x) : twoSpheres.IsClassNear (E := E) k' δ η x :=
  let ⟨φ, hφ, s₀, hs, hH⟩ := h
  ⟨φ, hφ, s₀, hs, fun ℓ a b hab => hH ℓ a b (hab.trans hk)⟩

/-- **Decay at `inl e₂`** of a section of class `H^{k,δ}`, `k ≥ 3`, `0 < δ ≤ 2π`, in the chart
of `twoSpheres`; the class `(k, δ)` at `inl e₂` is the one of `SobInvSec` (any holomorphic
chart). -/
theorem areaQ_decayAt_inl (hk : 3 ≤ k) (hη : SobInvSec k δ η) (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) :
    AreaPDecayAt (η ∘ twoSpheres.areaPt (Sum.inl (pt 2)))
      (extChartAt 𝓘(ℝ, E2) (Sum.inl (pt 2) : twoSpheres.S) (Sum.inl (pt 2))) := by
  have h := areaQ_decay_ext (areaQ_decayAt_side (Or.inl rfl) hk hη hδ hδ'
    (areaQ_isClassNear_mono hk (areaQ_isClassNear_inl hη)))
  have e1 : η ∘ twoSpheres.areaPt (Sum.inl (pt 2)) =
      (fun y => η (Sum.inl y)) ∘ (extChartAt 𝓘(ℝ, E2) (pt 2)).symm := by
    funext y
    simp only [Function.comp, NodalSurface.areaPt]
    exact congrArg η (congrFun (extChartAt_inl_symm (I := 𝓘(ℝ, E2)) (M' := S2) (pt 2)) y)
  have hpt : extChartAt 𝓘(ℝ, E2) (Sum.inl (pt 2) : twoSpheres.S) (Sum.inl (pt 2)) =
      extChartAt 𝓘(ℝ, E2) (pt 2) (pt 2) := extChartAt_inl_apply
  rw [e1, hpt]
  exact h

/-- **Decay at `inr e₂`**, as `areaQ_decayAt_inl`. -/
theorem areaQ_decayAt_inr (hk : 3 ≤ k) (hη : SobInvSec k δ η) (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) :
    AreaPDecayAt (η ∘ twoSpheres.areaPt (Sum.inr (pt 2)))
      (extChartAt 𝓘(ℝ, E2) (Sum.inr (pt 2) : twoSpheres.S) (Sum.inr (pt 2))) := by
  have h := areaQ_decay_ext (areaQ_decayAt_side (Or.inr rfl) hk hη hδ hδ'
    (areaQ_isClassNear_mono hk (areaQ_isClassNear_inr hη)))
  have e1 : η ∘ twoSpheres.areaPt (Sum.inr (pt 2)) =
      (fun y => η (Sum.inr y)) ∘ (extChartAt 𝓘(ℝ, E2) (pt 2)).symm := by
    funext y
    simp only [Function.comp, NodalSurface.areaPt]
    exact congrArg η (congrFun (extChartAt_inr_symm (I := 𝓘(ℝ, E2)) (M := S2) (pt 2)) y)
  have hpt : extChartAt 𝓘(ℝ, E2) (Sum.inr (pt 2) : twoSpheres.S) (Sum.inr (pt 2)) =
      extChartAt 𝓘(ℝ, E2) (pt 2) (pt 2) := extChartAt_inr_apply
  rw [e1, hpt]
  exact h

end GWMemoir
