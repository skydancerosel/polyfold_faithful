import GWMemoir.P1NSmTo14

/-!
# The ghost-bubble chart and the smooth chart: continuity of the pointwise data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (p. 72), for the
chart map `N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

The section part of the chart map is a pointwise function of `a`, of the triple `p`, of the
point `y` of `S²` and of the two sections `A_q`, `Z_q` (`GWMemoir.P1NSmTo9`).  This file proves
the continuity of these sections in `y`, and the continuity of the pointwise function, which
are used for the openness of the overlap.

* `p1ns_incD_chart`: `ι_y v` read through the chart at `z`;
* **`p1ns_continuous_incD`**: `y ↦ ι_y η(y)` is continuous for a continuous section `η` of the
  first sphere; **`p1ns_continuous_Aq`**: `y ↦ A_q(y)` is continuous;
* **`p1ns_continuous_nodeSec_G`**: `y ↦ nodeSec_G β a η y` is continuous for `η` continuous on
  both spheres (`0 < |a| < 1/2`), read in the charts `χ` and `σ` as in `nodeSec_contMDiff_u`;
  **`p1ns_continuous_Zq`**: `y ↦ Z_q(y)` is continuous;
* **`p1ns_isContSection_exInv`**: `y ↦ ex_y⁻¹(F(y))` is a continuous section for `F` continuous
  with values in the hemispheres;
* `p1nsYS`, **`continuousAt_p1nsYS`**: the normalized point `M_p⁻¹ M_c N(p1nsKE a Θ_a(y) A Z)`
  as a function of `(a, p, y, A, Z)`, continuous where `0 < |a| < 1/2` and `p1nsKE ≠ 0`;
  `p1nsIP`, `continuousAt_p1nsIP`: the inner product `⟪y, Y⟫`.
* `p1nsP32`, `p1nsP32_I23`: a left inverse of the inclusion `p1nsI23 : ℝ² → ℝ³`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The section of the first sphere read in `ℝ³` -/

section IncD

/-- `ι_y v = Dψ_z⁻¹(ψ_z y)(Γ_{y → z} v)` for `y` in the chart at `z`. -/
lemma p1ns_incD_chart (z y : S2) (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) (v : E2) :
    incD y v = fderiv ℝ (s2Inc z) (extChartAt 𝓘(ℝ, E2) z y)
      (tangentCoordChange 𝓘(ℝ, E2) y z y v) := by
  rw [fderiv_s2Inc, ContinuousLinearMap.comp_apply, (extChartAt 𝓘(ℝ, E2) z).left_inv hy,
    s2_tcc_inv z y hy]

/-- **`y ↦ ι_y η(y)` is continuous** for a continuous section `η` along `u₀` (first sphere). -/
theorem p1ns_continuous_incD {η : Section E2 twoSpheres} (hc : IsContSection p1NFold η) :
    Continuous fun y : S2 => incD y (η (Sum.inl y)) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  have h1 : ContinuousAt (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y y₀ y (η (Sum.inl y))) y₀ :=
    (hc (Sum.inl y₀)).comp continuous_inl.continuousAt
  have h2 : ContinuousAt (fun y : S2 => extChartAt 𝓘(ℝ, E2) y₀ y) y₀ := continuousAt_extChartAt y₀
  have h3 : ContinuousAt (fun y : S2 => fderiv ℝ (s2Inc y₀) (extChartAt 𝓘(ℝ, E2) y₀ y)
      (tangentCoordChange 𝓘(ℝ, E2) y y₀ y (η (Sum.inl y)))) y₀ :=
    (((contDiff_s2Inc y₀).continuous_fderiv (by simp)).continuousAt.comp h2).clm_apply h1
  refine h3.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) y₀] with y hy
  exact (p1ns_incD_chart y₀ y hy _).symm

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **`y ↦ A_q(y)` is continuous.** -/
theorem p1ns_continuous_Aq (s : Fin 3)
    (q : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) :
    Continuous (p1nsAq hA δ h0 hmono hD s q) := by
  have hψ : Continuous p1nsPsi := (p1nsCutS' (4 / 5) (9 / 10)).contMDiff.continuous
  have h := hψ.smul (p1ns_continuous_incD (p1NEta_spec hA δ h0 hmono hD q.2).1)
  exact h.comp (p1nsTh s q.1).continuous

end IncD

/-! ## 2. The glued section of the neck -/

section Glued

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {β : ℝ → ℝ}

/-- **The glued section is continuous in the chart `χ`.** -/
lemma p1ns_continuous_G_chi (hβ : IsCutoff β) {a : ℂ} {η : twoSpheres.S → E}
    (h1 : Continuous fun y : S2 => η (Sum.inl y : S22))
    (h2 : Continuous fun y : S2 => η (Sum.inr y : S22)) :
    Continuous (nodeSec_G β a η ∘ nodeU_chart.symm) := by
  have hc0 := nodeSa_c_ne_zero a
  have hχs : Continuous nodeU_chart.symm := (contMDiff_holChart_symm (-1) (by norm_num)).continuous
  have hσs : Continuous sig.symm := (contMDiff_holChart_symm 1 (by norm_num)).continuous
  refine continuous_iff_continuousAt.2 fun w => ?_
  by_cases hw : w = 0
  · subst hw
    have hr : 0 < Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) := Real.exp_pos _
    have hg : ContinuousAt (fun w : ℂ => η (Sum.inr (sig.symm (w / nodeSa_c a)) : S22)) 0 :=
      (h2.comp (hσs.comp (continuous_id.div_const _))).continuousAt
    refine hg.congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw'
    rw [mem_ball_zero_iff] at hw'
    simp only [Function.comp_apply, nodeSec_G_chi]
    split_ifs with h0
    · subst h0; simp [nodeSa_sig_symm_zero]
    · rw [nodeSec_b_eq_zero hβ hw'.le, zero_smul, zero_add, sub_zero, one_smul,
        ← nodeSa_chi_symm_inv (div_ne_zero h0 hc0), inv_div]
  · have hb : ContinuousAt (nodeSec_b β (glLength a)) w :=
      (nodeSec_contDiffAt_b (R := glLength a) hβ hw).continuousAt
    have hdiv : ContinuousAt (fun w : ℂ => nodeSa_c a / w) w :=
      continuousAt_const.div continuousAt_id hw
    have hs : ContinuousAt (fun w : ℂ => nodeSec_b β (glLength a) w •
        η (Sum.inl (nodeU_chart.symm w) : S22) + (1 - nodeSec_b β (glLength a) w) •
          η (Sum.inr (nodeU_chart.symm (nodeSa_c a / w)) : S22)) w :=
      (hb.smul (h1.comp hχs).continuousAt).add ((continuousAt_const.sub hb).smul
        ((h2.comp hχs).continuousAt.comp hdiv))
    refine hs.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with w' hw'
    simp only [Function.comp_apply, nodeSec_G_chi, if_neg hw']

/-- **The glued section is continuous at `0` in the chart `σ`.** -/
lemma p1ns_continuousAt_G_sig (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    {η : twoSpheres.S → E} (h1 : Continuous fun y : S2 => η (Sum.inl y : S22)) :
    ContinuousAt (nodeSec_G β a η ∘ sig.symm) 0 := by
  have hR := four_lt_glLength ha0 ha
  have hpi := Real.pi_pos
  have hσs : Continuous sig.symm := (contMDiff_holChart_symm 1 (by norm_num)).continuous
  refine (h1.comp hσs).continuousAt.congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with ζ hζ'
  rw [mem_ball_zero_iff] at hζ'
  simp only [Function.comp_apply]
  by_cases h0 : ζ = 0
  · subst h0; simp [nodeSec_G, nodeSa_sig_symm_zero]
  · rw [← nodeSa_chi_symm_inv h0, nodeSec_G_chi, if_neg (inv_ne_zero h0)]
    have hb : nodeSec_b β (glLength a) ζ⁻¹ = 1 := by
      refine nodeSec_b_eq_one hβ (inv_ne_zero h0) ?_
      rw [norm_inv]
      have h1 : 1 < ‖ζ‖⁻¹ := one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 h0, hζ'⟩
      refine le_trans ?_ h1.le
      rw [Real.exp_le_one_iff]
      nlinarith
    rw [hb, sub_self, zero_smul, add_zero, one_smul]

/-- **The glued section `nodeSec_G β a η` is continuous on `S²`** for `η` continuous on both
spheres and `0 < |a| < 1/2`. -/
theorem p1ns_continuous_nodeSec_G (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    {η : twoSpheres.S → E} (h1 : Continuous fun y : S2 => η (Sum.inl y : S22))
    (h2 : Continuous fun y : S2 => η (Sum.inr y : S22)) :
    Continuous (nodeSec_G β a η) := by
  have hχ := p1ns_continuous_G_chi hβ (a := a) h1 h2
  have hσ := p1ns_continuousAt_G_sig hβ ha0 ha h1
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y = -pt 2
  · subst hy
    have hsrc : -pt 2 ∈ sig.source := (mem_sig_source_iff _).2 nodeSa_pt2_ne_neg.symm
    have hc : ContinuousAt (nodeSec_G β a η ∘ sig.symm ∘ sig) (-pt 2) := by
      refine ContinuousAt.comp (g := nodeSec_G β a η ∘ sig.symm) ?_ (sig.continuousAt hsrc)
      rw [nodeSa_sig_neg_pt2]
      exact hσ
    refine hc.congr ?_
    filter_upwards [sig.open_source.mem_nhds hsrc] with y' hy'
    simp only [Function.comp_apply, sig.left_inv hy']
  · have hsrc : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
    have hc : ContinuousAt (nodeSec_G β a η ∘ nodeU_chart.symm ∘ nodeU_chart) y :=
      ContinuousAt.comp (g := nodeSec_G β a η ∘ nodeU_chart.symm) hχ.continuousAt
        (nodeU_chart.continuousAt hsrc)
    refine hc.congr ?_
    filter_upwards [nodeU_chart.open_source.mem_nhds hsrc] with y' hy'
    simp only [Function.comp_apply, nodeU_chart.left_inv hy']

end Glued

section Zq

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **`y ↦ Z_q(y)` is continuous** for `0 < |a| < 1/2`. -/
theorem p1ns_continuous_Zq (s : Fin 3)
    (q : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) (ha : q.1 ∈ t4kΛ) :
    Continuous (p1nsZq hA δ h0 hmono hD s q) := by
  have hχ : Continuous p1nsChit := (contMDiff_p1nsCut _ _).continuous
  have hz := p1ns_zeta_continuous hχ (fun y hy => p1nsChit_eq_zero hy)
    (p1NEta_spec hA δ h0 hmono hD q.2).1
  have hG := p1ns_continuous_nodeSec_G isCutoff_stdCutoff ha.1 ha.2
    (hz.comp continuous_inl) (hz.comp continuous_inr)
  exact hG.comp (p1nsTh s q.1).continuous

end Zq

/-! ## 3. Sections given by points of the hemispheres -/

/-- **`y ↦ ex_y⁻¹(F(y))` is a continuous section** for `F : S² → S²` continuous with `F(y)` in
the open hemisphere at `y`. -/
theorem p1ns_isContSection_exInv {F : S2 → S2} (hF : Continuous F)
    (hh : ∀ y, F y ∈ ncM_hemi y) :
    IsContSection ncMU (fun y : sphere3.S => ncM_exInv y (F y)) := by
  suffices key : ∀ y₀ : S2, ContinuousAt
      (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y y₀ y (ncM_exInv y (F y))) y₀ from
    fun y₀ => key y₀
  intro y₀
  have hch : ContinuousAt (fun y : S2 => extChartAt 𝓘(ℝ, E2) y₀ y) y₀ :=
    continuousAt_extChartAt y₀
  have hs : ContinuousAt (fun y : S2 => s2Inc y₀ (extChartAt 𝓘(ℝ, E2) y₀ y)) y₀ :=
    (contDiff_s2Inc y₀).continuous.continuousAt.comp hch
  have hFc : ContinuousAt (fun y : S2 => ((F y : S2) : E3)) y₀ :=
    (continuous_subtype_val.comp hF).continuousAt
  have hs0 : s2Inc y₀ (extChartAt 𝓘(ℝ, E2) y₀ y₀) = (y₀ : E3) := by
    change (((extChartAt 𝓘(ℝ, E2) y₀).symm (extChartAt 𝓘(ℝ, E2) y₀ y₀) : S2) : E3) = _
    rw [(extChartAt 𝓘(ℝ, E2) y₀).left_inv (mem_extChartAt_source y₀)]
  have hne : inner ℝ (s2Inc y₀ (extChartAt 𝓘(ℝ, E2) y₀ y₀)) ((F y₀ : S2) : E3) ≠ 0 := by
    rw [hs0]; exact (show 0 < inner ℝ (y₀ : E3) ((F y₀ : S2) : E3) from hh y₀).ne'
  have hv : ContinuousAt (fun y : S2 =>
      (inner ℝ (s2Inc y₀ (extChartAt 𝓘(ℝ, E2) y₀ y)) ((F y : S2) : E3))⁻¹ • ((F y : S2) : E3) -
        s2Inc y₀ (extChartAt 𝓘(ℝ, E2) y₀ y)) y₀ :=
    (((hs.inner hFc).inv₀ hne).smul hFc).sub hs
  have hG : ContinuousAt (fun y : S2 => lbM y₀ (extChartAt 𝓘(ℝ, E2) y₀ y)
      ((inner ℝ (s2Inc y₀ (extChartAt 𝓘(ℝ, E2) y₀ y)) ((F y : S2) : E3))⁻¹ • ((F y : S2) : E3) -
        s2Inc y₀ (extChartAt 𝓘(ℝ, E2) y₀ y))) y₀ :=
    ((contDiff_lbM y₀).continuous.continuousAt.comp hch).clm_apply hv
  refine hG.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) y₀] with y hy
  have hl : (extChartAt 𝓘(ℝ, E2) y₀).symm (extChartAt 𝓘(ℝ, E2) y₀ y) = y :=
    (extChartAt 𝓘(ℝ, E2) y₀).left_inv hy
  have hY : F y ∈ ncM_hemi ((extChartAt 𝓘(ℝ, E2) y₀).symm (extChartAt 𝓘(ℝ, E2) y₀ y)) := by
    rw [hl]; exact hh y
  have e := p1ns_tcc_exInv y₀ (extChartAt 𝓘(ℝ, E2) y₀ y) hY
  simp only [hl] at e
  exact e.symm

/-! ## 4. The normalized point as a function of `(a, p, y, A, Z)` -/

section YS

variable (s : Fin 3) (c : p1Conf3)

/-- **The normalized point** `M_p⁻¹ M_c N(p1nsKE a Θ_a(y) A Z)` at `w = (a, p, y, A, Z)`. -/
def p1nsYS (w : ℂ × p1Conf3 × S2 × E3 × E2) : S2 :=
  p1MobInv w.2.1 (p1Mob c (retr (p1nsKE stdCutoff w.1 (p1nsThf s (w.1, w.2.2.1)) w.2.2.2.1
    w.2.2.2.2)))

/-- The inner product `⟪y, Y⟫` at `w = (a, p, y, A, Z)`, `Y = p1nsYS w`. -/
def p1nsIP (w : ℂ × p1Conf3 × S2 × E3 × E2) : ℝ :=
  inner ℝ ((w.2.2.1 : S2) : E3) ((p1nsYS s c w : S2) : E3)

/-- **The normalized point is continuous** where `0 < |a| < 1/2` and `p1nsKE ≠ 0`. -/
theorem continuousAt_p1nsYS {w : ℂ × p1Conf3 × S2 × E3 × E2} (ha : w.1 ∈ t4kΛ)
    (hK : p1nsKE stdCutoff w.1 (p1nsThf s (w.1, w.2.2.1)) w.2.2.2.1 w.2.2.2.2 ≠ 0) :
    ContinuousAt (p1nsYS s c) w := by
  have hpr : Continuous fun w : ℂ × p1Conf3 × S2 × E3 × E2 => ((w.1, w.2.2.1) : ℂ × S2) :=
    continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hth : ContinuousAt (fun w : ℂ × p1Conf3 × S2 × E3 × E2 => p1nsThf s (w.1, w.2.2.1)) w :=
    ContinuousAt.comp (g := p1nsThf s) (contMDiffAt_p1nsThf s ha w.2.2.1).continuousAt
      hpr.continuousAt
  have hA : Continuous fun w : ℂ × p1Conf3 × S2 × E3 × E2 => w.2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hZ : Continuous fun w : ℂ × p1Conf3 × S2 × E3 × E2 => w.2.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hin : ContinuousAt (fun w : ℂ × p1Conf3 × S2 × E3 × E2 =>
      ((w.1, p1nsThf s (w.1, w.2.2.1), w.2.2.2.1, w.2.2.2.2) : ℂ × S2 × E3 × E2)) w :=
    continuousAt_fst.prodMk (hth.prodMk (hA.continuousAt.prodMk hZ.continuousAt))
  have hKE0 := (contMDiffAt_p1nsKE (β := stdCutoff) isCutoff_stdCutoff ha.1
    (p1nsThf s (w.1, w.2.2.1)) w.2.2.2.1 w.2.2.2.2).continuousAt
  have hKE : ContinuousAt (fun w : ℂ × p1Conf3 × S2 × E3 × E2 =>
      p1nsKE stdCutoff w.1 (p1nsThf s (w.1, w.2.2.1)) w.2.2.2.1 w.2.2.2.2) w :=
    ContinuousAt.comp (g := fun q : ℂ × S2 × E3 × E2 => p1nsKE stdCutoff q.1 q.2.1 q.2.2.1 q.2.2.2)
      (f := fun w : ℂ × p1Conf3 × S2 × E3 × E2 =>
      ((w.1, p1nsThf s (w.1, w.2.2.1), w.2.2.2.1, w.2.2.2.2) : ℂ × S2 × E3 × E2)) hKE0 hin
  have hr : ContinuousAt (fun w : ℂ × p1Conf3 × S2 × E3 × E2 =>
      retr (p1nsKE stdCutoff w.1 (p1nsThf s (w.1, w.2.2.1)) w.2.2.2.1 w.2.2.2.2)) w :=
    ContinuousAt.comp (g := retr) (ncM_contMDiffAt_retr hK).continuousAt hKE
  have hm : ContinuousAt (fun w : ℂ × p1Conf3 × S2 × E3 × E2 =>
      p1Mob c (retr (p1nsKE stdCutoff w.1 (p1nsThf s (w.1, w.2.2.1)) w.2.2.2.1 w.2.2.2.2))) w :=
    ContinuousAt.comp (g := p1Mob c) (contMDiff_p1Mob_left c).continuous.continuousAt hr
  have hp1 : Continuous fun w : ℂ × p1Conf3 × S2 × E3 × E2 => w.2.1 :=
    continuous_fst.comp continuous_snd
  have hp : ContinuousAt (fun w : ℂ × p1Conf3 × S2 × E3 × E2 =>
      ((w.2.1, p1Mob c (retr (p1nsKE stdCutoff w.1 (p1nsThf s (w.1, w.2.2.1)) w.2.2.2.1
        w.2.2.2.2))) : p1Conf3 × S2)) w :=
    hp1.continuousAt.prodMk hm
  have hinv : Continuous (fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) :=
    contMDiff_p1MobInv.continuous
  have hfin := ContinuousAt.comp (g := fun q : p1Conf3 × S2 => p1MobInv q.1 q.2)
    (f := fun w : ℂ × p1Conf3 × S2 × E3 × E2 =>
      ((w.2.1, p1Mob c (retr (p1nsKE stdCutoff w.1 (p1nsThf s (w.1, w.2.2.1)) w.2.2.2.1
        w.2.2.2.2))) : p1Conf3 × S2)) hinv.continuousAt hp
  exact hfin

theorem continuousAt_p1nsIP {w : ℂ × p1Conf3 × S2 × E3 × E2} (ha : w.1 ∈ t4kΛ)
    (hK : p1nsKE stdCutoff w.1 (p1nsThf s (w.1, w.2.2.1)) w.2.2.2.1 w.2.2.2.2 ≠ 0) :
    ContinuousAt (p1nsIP s c) w := by
  have hy : Continuous fun w : ℂ × p1Conf3 × S2 × E3 × E2 => ((w.2.2.1 : S2) : E3) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hY : ContinuousAt (fun w : ℂ × p1Conf3 × S2 × E3 × E2 => ((p1nsYS s c w : S2) : E3)) w :=
    continuous_subtype_val.continuousAt.comp (continuousAt_p1nsYS s c ha hK)
  exact hy.continuousAt.inner hY

end YS

/-! ## 5. A left inverse of `p1nsI23` -/

/-- The projection `ℝ³ → ℝ²` on the first two coordinates of the chosen bases. -/
def p1nsP32 : E3 →L[ℝ] E2 :=
  ∑ l : Fin (Module.finrank ℝ E2),
    (LinearMap.toContinuousLinearMap
      (crd (E := E3) (Fin.castLE (by simp [finrank_euclideanSpace]) l))).smulRight
      (Module.finBasis ℝ E2 l)

lemma p1nsP32_I23 (Z : E2) : p1nsP32 (p1nsI23 Z) = Z := by
  simp only [p1nsP32, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap']
  simp only [crd_p1nsI23_castLE]
  exact (Module.finBasis ℝ E2).sum_repr Z

/-- `‖Z - Z'‖ ≤ ‖P‖ ‖ι Z - ι Z'‖`. -/
lemma p1ns_norm_sub_le_I23 (Z Z' : E2) :
    ‖Z - Z'‖ ≤ ‖p1nsP32‖ * ‖p1nsI23 Z - p1nsI23 Z'‖ := by
  have e : Z - Z' = p1nsP32 (p1nsI23 Z - p1nsI23 Z') := by
    rw [map_sub, p1nsP32_I23, p1nsP32_I23]
  rw [e]
  exact p1nsP32.le_opNorm _

end GWMemoir
