import GWMemoir.P1BunR6

/-!
# The part away from the node for a chart with one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §4 (pp. 101–121) and Theorem 1.12.

* **`p1brc_far_N`**: at height `≤ H < 1` on the first sphere of a chart with one node the forms along
  the sections are given by the hat gluing with a small fixed parameter `c`, whose cut-off is `1`
  there: the interface `P1brcFar`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-- A small parameter whose cut-off is `1` at height `≤ H`. -/
lemma p1brc7_param {H : ℝ} (hH : H < 1) {r : ℝ} (hr : 0 < r) : ∃ c ∈ t4kΛ, ‖c‖ < r ∧
    ∀ z, p1nsHt z ≤ H → zyB c z = 1 := by
  obtain ⟨S, hS⟩ := p1brc2_high hH
  obtain ⟨ε, hε, h⟩ := p1bx17_small_b S
  set m : ℝ := min (min ε r) (1 / 2) with hm
  have hm0 : 0 < m := lt_min (lt_min hε hr) (by norm_num)
  have hn : ‖((m / 2 : ℝ) : ℂ)‖ = m / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hlt : ‖((m / 2 : ℝ) : ℂ)‖ < m := by rw [hn]; linarith
  have hΛ : ((m / 2 : ℝ) : ℂ) ∈ t4kΛ :=
    ⟨fun h => by rw [h, norm_zero] at hn; linarith, hlt.trans_le (min_le_right _ _)⟩
  exact ⟨_, hΛ, hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)), fun z hz =>
    (h _ hΛ (hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).1 z (hz.trans hS)⟩

section N

variable (CN C₀ : NTChart sphTree2 ntCentre2) (hN1 : ∀ o, CN.A.s0 o = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (GS : GlueData As)
  {δ : ℕ → ℝ} (hδ0 : 0 < δ 0) (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA δ hδ0.le hmono) (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)

include hN1 GS hG hs1 in
/-- **The far interface for a chart with one node.** -/
theorem p1brc_far_N {r : ℝ} (hr0 : 0 < r) {q₀ : (parDom ℂ (p1NEuSc hA δ hδ0.le hmono hD)) 0}
    (hr : P1bwtRad hA δ hδ0.le hmono hD As q₀.2 r) {H : ℝ} (hH : H < 1) :
    P1brcFar (V := ℂ) (W := p1NEuSc hA δ hδ0.le hmono hD) (X := sphTree2.X)
      (p1brcCh C₀ hδ0 hmono hδ) hAs (ntFib CN)
      (fun F w => IsFormRep (A := CN.ntAtlas) (δ := CN.δ) (h0 := CN.h0) (hmono := CN.hmono) F w.1)
      (fun F => IsAntiOff jStd sphTree2.X ntCentre2.fold F)
      (fun q => p1bxPre (p1NEta hA δ hδ0.le hmono hD q.2))
      (fun q F => p1bucOm (p1NEta hA δ hδ0.le hmono hD q.2) F) q₀ H := by
  obtain ⟨c, hc, hcr, hcb⟩ := p1brc7_param hH (lt_min hr0 (ntSpA1_pos CN))
  obtain ⟨m, hm⟩ := p1bwt_exists_m hAs δ hδ0.le hmono hA δ hδ0.le hmono hD hG hs1 hc
  obtain ⟨G₁, hG₁, hq₁, NA, NB, hNA, hNB, HH⟩ := p1bwt_local CN hAs δ hδ0.le hmono hA δ hδ0.le hmono
    hD GS hN1 hr hc.1 (hcr.trans_le (min_le_left _ _)) (hcr.trans_le (min_le_right _ _)) hm q₀.1
  have hev := hr c hc.1 (hcr.trans_le (min_le_left _ _))
  have hc2 : Continuous fun u : (parDom ℂ (p1NEuSc hA δ hδ0.le hmono hD)) 0 => u.2 :=
    continuous_snd
  obtain ⟨G₂, hG₂s, hG₂, hq₂⟩ := _root_.mem_nhds_iff.1 ((hc2.tendsto q₀).eventually hev)
  have hG : IsOpen (G₁ ∩ G₂) := hG₁.inter hG₂
  refine ⟨p1bxIdD, G₁ ∩ G₂, fun u => p1bxXi c (p1NEta hA δ hδ0.le hmono hD u.2), m, NA, NB,
    p1bxIdD_holo, hG, ⟨hq₁, hq₂⟩, hm.1.of_subset (relOpen_of_isOpen hG).isScDomain (subset_univ _),
    fun u => (hm.2 u).1, fun u hu => (hm.2 u).2 (hG₂s hu.2).1, hev.self_of_nhds.2.2,
    hNA.mono hG inter_subset_left, hNB.mono hG inter_subset_left, fun u hu => ?_⟩
  have Hb := (hG₂s hu.2).2.1
  obtain ⟨n1, n2⟩ := HH u hu.1 Hb
  set η := p1NEta hA δ hδ0.le hmono hD u.2 with hη
  refine ⟨Hb.hS, fun y hy => ?_, fun F w hF hw => ?_, fun ϖ w hϖ hw hv => ?_⟩
  · exact (p1bx8_base_ex Hb y).trans (p1bx10_G_one η (hcb y hy))
  · refine ⟨_, p1bvtNA_anti (π := p1bx6Par c) (l := fun _ => 1) Hb hF, n1 F w hF hw,
      fun y hy => ?_⟩
    have e1 : zwPull p1bxIdD (p1bvtNA Hb F) = p1bvtNA Hb F := p1bx_pull_id _
    have e2 : (ncM_localAddition.transport jStd (ncMU y) (p1bxXi c η y)).comp (p1bvtNA Hb F y) =
        (p1bu1TrN Hb.ha η (p1bu1_hU η)).H F y := by
      refine ContinuousLinearMap.ext fun v => ?_
      rw [ContinuousLinearMap.comp_apply, p1bx8_NA Hb F y v]
      exact ContinuousLinearMap.ext_iff.1 (Ring.mul_inverse_cancel _ (Hb.hS y)) _
    refine (congrArg (fun ζ : Form E2 sphere3 =>
      (ncM_localAddition.transport jStd (ncMU y) (p1bxXi c η y)).comp (ζ y)) e1).trans ?_
    exact e2.trans (p1bx10_H_one Hb.ha η (hcb y hy) F)
  · have hz : ∀ y : S2, H < p1nsHt y → (p1bu1Mz (fun y => ncM_localAddition.transport jStd (ncMU y)
        (p1bxXi c η y)) ϖ : Form E2 sphere3) y = 0 := fun y hy => by
      have h0 : ϖ y = 0 := hv y hy
      refine ContinuousLinearMap.ext fun v => ?_
      change ncM_localAddition.transport jStd (ncMU y) (p1bxXi c η y) (ϖ y v) = 0
      rw [h0]
      exact map_zero _
    refine ⟨p1bvtNB Hb ϖ, n2 ϖ w hϖ hw, fun y hy => ?_, fun y hy => ?_, fun w => ?_⟩
    · rw [p1bx8_NB]
      have e1 : zwPull p1bxIdD ϖ = ϖ := p1bx_pull_id _
      refine (p1bx10_B_one Hb.ha η (hcb y hy) _).trans ?_
      exact congrArg (fun ζ : Form E2 sphere3 =>
        (ncM_localAddition.transport jStd (ncMU y) (p1bxXi c η y)).comp (ζ y)) e1.symm
    · rw [p1bx8_NB]
      exact (congrArg (fun L : E2 →L[ℝ] E2 => (p1bu1M η y).comp L)
        (p1bx10_B_van Hb.ha η (hz y hy))).trans (ContinuousLinearMap.comp_zero _)
    · rw [p1bx8_NB]
      refine (congrArg (fun L : E2 →L[ℝ] E2 => (p1bxKM η w).comp L)
        (p1bx10_B_van2 Hb.ha η ?_)).trans (ContinuousLinearMap.comp_zero _)
      by_cases h : p1nsHt (t4kI c w) ≤ H
      · exact Or.inr (hcb _ h)
      · exact Or.inl (hz _ (not_le.1 h))

end N

end GWMemoir
