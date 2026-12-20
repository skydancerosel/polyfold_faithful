import GWMemoir.P1Inp26

/-!
# The glued map of a Möbius map plus its ghost reading, for any smooth family of centres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the charts at a ghost
bubble and at `D₁₂₃`), Lemmas 3.14–3.17 (target composition by Möbius maps), for Theorem 1.12
(three marked points, degree 1: compactness).

`GWMemoir.p1inx_gl` glues the target composition of the Möbius maps `g_w = M_{P(w)}` of the family
`p1intFam` (`g_w(e₁) = e₁`) with their ghost reading.  The argument uses only that `ζ` reads
`g_w` on the main sphere and is the constant `φ(g_w(e₂))` on the ghost sphere.  Here it is stated
for any smooth path `P : ℝ⁴ → Conf₃` with `P(0) = (e₀, e₁, e₂)`, with the reading
`Φ_P(w, z) = φ̃(M_{P(w)}(χ⁻¹ z))` (**`p1inyPhi`**), and applied to the family `p1inuFamT` of the
charts at `D₁₂₃` (`g_w(e₀) = e₀`, `g_w(e₁) = e₁`, `GWMemoir.P1Inp12`): **`p1iny_gl_T`**.

## Main results

* `p1inyPhi`, `contDiff_p1inyPhi`: the reading `Φ_P`, smooth on `ℝ⁴ × ℂ`;
* **`p1iny_gl`**: for a section `ζ` with `exp_{u₀}(ζ) = g_w` on the main sphere and
  `ζ = φ(g_w(e₂))` on the ghost sphere, the glued map of `ζ + etaG β Φ_P m₁ c(a) w` is `g_w`;
* `p1iny_eventually_U`, `p1iny_eventually_Ucc`: its hypothesis near `(w₀, 0)` when
  `g_{w₀}(e₂) ∈ p1inxU`;
* `p1iny_zetaT_inr`, **`p1iny_gl_T`**: the case of `p1inuFamT` and `ζ = p1inuζT w`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The reading of a family of Möbius maps -/

section Phi

variable (P : (Fin 4 → ℝ) → p1Conf3) (hP : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) p1I3 ∞ P)

/-- **The reading `Φ_P(w, z) = φ̃(M_{P(w)}(χ⁻¹ z))`** of the Möbius maps `M_{P(w)}`. -/
def p1inyPhi (z : (Fin 4 → ℝ) × ℂ) : E2 := p1inxPhiT (p1Mob (P z.1) (nodeU_chart.symm z.2))

include hP in
/-- **`Φ_P` is smooth on `ℝ⁴ × ℂ`.** -/
theorem contDiff_p1inyPhi : ContDiff ℝ ∞ (p1inyPhi P) := by
  have h1 : ContMDiff 𝓘(ℝ, (Fin 4 → ℝ) × ℂ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, E2)) ∞
      fun z : (Fin 4 → ℝ) × ℂ => (z.1, nodeU_chart.symm z.2) :=
    contDiff_fst.contMDiff.prodMk
      ((contMDiff_holChart_symm (-1) (by norm_num)).comp contDiff_snd.contMDiff)
  have h2 := (p1mc_contMDiff_mob P hP).comp h1
  have h3 := contMDiff_p1inxPhiT.comp h2
  exact contMDiff_iff_contDiff.1 h3

lemma p1inyPhi_zero {w : Fin 4 → ℝ} (hU : p1Mob (P w) (pt 2) ∈ p1inxU) :
    p1inyPhi P (w, 0) = extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1Mob (P w) (pt 2)) := by
  change p1inxPhiT (p1Mob (P w) (nodeU_chart.symm 0)) = _
  rw [nodeSa_chi_symm_zero]
  exact (p1inxU_ex hU).1

end Phi

/-! ## 2. The glued map -/

section Gl

variable {β : ℝ → ℝ} (P : (Fin 4 → ℝ) → p1Conf3)

/-- **The glued map of `ζ + etaG β Φ_P m₁ c(a) w` is `g_w = M_{P(w)}`**: for `0 < |a| < 1/2`,
`m₁ ≥ 2`, a section `ζ` with `exp_{u₀}(ζ) = g_w` on the main sphere and `ζ = φ(g_w(e₂))` on the
ghost sphere, and `g_w` mapping the points `y ≠ -e₂` with `|χ(y)| < e^{-πR}` into `p1inxU`. -/
theorem p1iny_gl (hβ : IsCutoff β) {m₁ : ℝ} (hm₁ : 2 ≤ m₁) {a : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) {w : Fin 4 → ℝ} {ζ : Section E2 twoSpheres}
    (hζl : ∀ y, p1NLoc.ex ⟨p1NFold (Sum.inl y), ζ (Sum.inl y)⟩ = p1Mob (P w) y)
    (hζr : ∀ q, ζ (Sum.inr q) = extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1Mob (P w) (pt 2)))
    (hU : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ < Real.exp (-Real.pi * glLength a) →
      p1Mob (P w) y ∈ p1inxU) (y : S2) :
    p1NGl β a (p1NPre p1NLoc (ζ + etaG β (p1inyPhi P) m₁ (nodeSa_c a) w)) y =
      p1Mob (P w) y := by
  set g := p1Mob (P w) with hg
  set η := ζ + etaG β (p1inyPhi P) m₁ (nodeSa_c a) w with hηdef
  set φ := extChartAt 𝓘(ℝ, E2) (pt 2 : S2) with hφ
  have hηl : ∀ y, η (Sum.inl y) = ζ (Sum.inl y) := fun y => add_zero _
  have hpre : ∀ y, p1NPre p1NLoc η (Sum.inl y) = g y := fun y => by
    change p1NLoc.ex ⟨p1NFold (Sum.inl y), η (Sum.inl y)⟩ = _
    rw [hηl]
    exact hζl y
  have hU2 : g (pt 2) ∈ p1inxU :=
    hU (pt 2) (pt_ne_neg 2) (by rw [p1ce_chi_pt2, norm_zero]; exact Real.exp_pos _)
  have hη : ∀ q, η (Sum.inr q) = φ (g (pt 2)) + etaGv β (p1inyPhi P) m₁ (nodeSa_c a) w q :=
    fun q => by
      change ζ (Sum.inr q) + etaGv β (p1inyPhi P) m₁ (nodeSa_c a) w q = _
      rw [hζr]
  have hc0 : nodeSa_c a ≠ 0 := nodeSa_c_ne_zero a
  have hR := Neck.four_lt_glLength ha0 ha
  have hpi := Real.pi_pos
  unfold p1NGl
  split_ifs with hc
  · exact hpre y
  · obtain ⟨hy, hb⟩ := not_or.1 hc
    have hlt : ‖nodeU_chart y‖ < Real.exp (-Real.pi * glLength a) := by
      by_cases hw0 : nodeU_chart y = 0
      · rw [hw0, norm_zero]; exact Real.exp_pos _
      · by_contra hge
        exact hb (nodeSec_b_eq_one hβ hw0 (not_lt.1 hge))
    have hgy : g y ∈ p1inxU := hU y hy hlt
    suffices hG : nodeSec_G β a (fun x => φ (p1NPre p1NLoc η x)) y = φ (g y) by
      rw [hG]; exact p1ng_symm_phi (p1inxU_ne hgy)
    by_cases hw0 : nodeU_chart y = 0
    · have hy2 : y = pt 2 := by rw [← p1inw_chi_symm_chi hy, hw0, nodeSa_chi_symm_zero]
      have hη2 : η (Sum.inr (-pt 2)) = φ (g (pt 2)) := by
        rw [hη, etaGv_of_ne (pt_ne_neg 2).symm, nodeSa_sig_neg_pt2, mul_zero, sub_self,
          smul_zero, add_zero]
      rw [nodeSec_G, if_neg hy, if_pos hw0]
      change φ (p1NLoc.ex ⟨pt 2, η (Sum.inr (-pt 2))⟩) = _
      rw [hη2, (p1inxU_ex hU2).2.2, hy2]
    · set v := nodeU_chart y with hvdef
      have hcw : nodeSa_c a / v ≠ 0 := div_ne_zero hc0 hw0
      have hq : nodeU_chart.symm (nodeSa_c a / v) ≠ pt 2 := by
        intro h
        have h' := congrArg nodeU_chart h
        rw [nodeSa_chi_chi_symm, p1ce_chi_pt2] at h'
        exact hcw h'
      have hsig : sig (nodeU_chart.symm (nodeSa_c a / v)) = v / nodeSa_c a := by
        rw [p1ce_sig_chi_symm hcw, inv_div]
      have hcut : etaCw β (ntM m₁ (nodeSa_c a)) (v / nodeSa_c a) = 1 := by
        refine etaCw_eq_one hβ ?_
        rw [ntM_of_norm (nodeSa_norm_c a)]
        have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hw0
        have hl : Real.log ‖v / nodeSa_c a‖ < -Real.pi * glLength a +
            2 * Real.pi * (glLength a + 2) := by
          rw [norm_div, nodeSa_norm_c, Real.log_div hvpos.ne' (Real.exp_pos _).ne',
            Real.log_exp]
          have := (Real.log_lt_iff_lt_exp hvpos).2 hlt
          linarith
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hΦ0 := p1inyPhi_zero P hU2
      have hηq : η (Sum.inr (nodeU_chart.symm (nodeSa_c a / v))) = φ (g y) := by
        rw [hη, etaGv_of_ne hq, hsig, hcut, one_smul, mul_div_cancel₀ _ hc0, hΦ0,
          add_sub_cancel]
        change p1inxPhiT (p1Mob (P w) (nodeU_chart.symm v)) = _
        rw [hvdef, p1inw_chi_symm_chi hy]
        exact (p1inxU_ex hgy).1
      rw [nodeSec_G, if_neg hy, if_neg hw0]
      change _ • φ (p1NPre p1NLoc η (Sum.inl y)) +
        _ • φ (p1NLoc.ex ⟨pt 2, η (Sum.inr (nodeU_chart.symm (nodeSa_c a / v)))⟩) = _
      rw [hpre, hηq, (p1inxU_ex hgy).2.2, ← add_smul, add_sub_cancel, one_smul]

end Gl

/-! ## 3. The hypothesis near `(w₀, 0)` -/

section Ev

variable (P : (Fin 4 → ℝ) → p1Conf3) (hP : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) p1I3 ∞ P)

include hP in
lemma p1iny_continuous_mobChi :
    Continuous fun z : (Fin 4 → ℝ) × ℂ => p1Mob (P z.1) (nodeU_chart.symm z.2) := by
  have h2 : Continuous fun z : (Fin 4 → ℝ) × ℂ => nodeU_chart.symm z.2 :=
    (contMDiff_holChart_symm (-1) (by norm_num)).continuous.comp continuous_snd
  have h3 := (p1mc_contMDiff_mob P hP).continuous.comp (continuous_fst.prodMk h2)
  exact h3

include hP in
/-- **Near `(w₀, 0)` the points of `χ` below a small bound are mapped into `p1inxU`**: there is
`ε > 0` with `g_w(y) ∈ p1inxU` whenever `d(w, w₀) < ε` and `|χ(y)| < ε`, `y ≠ -e₂`. -/
lemma p1iny_exists_ball {w₀ : Fin 4 → ℝ} (hU : p1Mob (P w₀) (pt 2) ∈ p1inxU) :
    ∃ ε > 0, ∀ w : Fin 4 → ℝ, dist w w₀ < ε → ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ < ε →
      p1Mob (P w) y ∈ p1inxU := by
  have hc := (p1iny_continuous_mobChi P hP).continuousAt (x := (w₀, (0 : ℂ)))
  have h0 : p1Mob (P (w₀, (0 : ℂ)).1) (nodeU_chart.symm (w₀, (0 : ℂ)).2) ∈ p1inxU := by
    change p1Mob (P w₀) (nodeU_chart.symm 0) ∈ p1inxU
    rw [nodeSa_chi_symm_zero]
    exact hU
  have hev : ∀ᶠ x in 𝓝 (w₀, (0 : ℂ)), p1Mob (P x.1) (nodeU_chart.symm x.2) ∈ p1inxU :=
    hc.eventually (isOpen_p1inxU.mem_nhds h0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε, hε, fun w hw y hy hlt => ?_⟩
  have hz : dist ((w, nodeU_chart y) : (Fin 4 → ℝ) × ℂ) (w₀, 0) < ε := by
    rw [Prod.dist_eq, dist_zero_right]
    exact max_lt hw hlt
  have h := hball hz
  change p1Mob (P w) (nodeU_chart.symm (nodeU_chart y)) ∈ p1inxU at h
  rwa [p1inw_chi_symm_chi hy] at h

include hP in
/-- **The hypothesis of `p1iny_gl` near `(w₀, 0)`** when `g_{w₀}(e₂) ∈ p1inxU`. -/
theorem p1iny_eventually_U {w₀ : Fin 4 → ℝ} (hU : p1Mob (P w₀) (pt 2) ∈ p1inxU) :
    ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), p.2 ≠ 0 → ∀ y : S2, y ≠ -pt 2 →
      ‖nodeU_chart y‖ < Real.exp (-Real.pi * glLength p.2) → p1Mob (P p.1) y ∈ p1inxU := by
  obtain ⟨ε, hε, hb⟩ := p1iny_exists_ball P hP hU
  have hw : ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), dist p.1 w₀ < ε :=
    (continuous_fst.dist continuous_const).continuousAt.eventually_lt continuousAt_const
      (by rw [dist_self]; exact hε)
  have ha : ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), p.2 ≠ 0 → Real.exp (-Real.pi * glLength p.2) < ε :=
    (continuous_snd.tendsto (w₀, (0 : ℂ))).eventually (p1inx_eventually_exp hε)
  filter_upwards [hw, ha] with p hp1 hp2 hp0 y hy hlt
  exact hb p.1 hp1 y hy (hlt.trans (hp2 hp0))

include hP in
/-- **Near `(w₀, 0)`, `g_w` maps the points `y ≠ -e₂` with `|χ(y)| ≤ |c(a)|` into `p1inxU`.** -/
theorem p1iny_eventually_Ucc {w₀ : Fin 4 → ℝ} (hU : p1Mob (P w₀) (pt 2) ∈ p1inxU) :
    ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), ∀ y : S2, y ≠ -pt 2 →
      ‖nodeU_chart y‖ ≤ ‖nodeDef212_cc p.2‖ → p1Mob (P p.1) y ∈ p1inxU := by
  obtain ⟨ε, hε, hb⟩ := p1iny_exists_ball P hP hU
  have hw : ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), dist p.1 w₀ < ε :=
    (continuous_fst.dist continuous_const).continuousAt.eventually_lt continuousAt_const
      (by rw [dist_self]; exact hε)
  have ha : ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), ‖nodeDef212_cc (p : (Fin 4 → ℝ) × ℂ).2‖ < ε :=
    (continuous_norm.comp (nodeDef212_continuous_cc.comp continuous_snd)).continuousAt
      |>.eventually_lt continuousAt_const
      (by simp only [Function.comp_apply, nodeDef212_cc_zero, norm_zero]; exact hε)
  filter_upwards [hw, ha] with p hp1 hp2 y hy hle
  exact hb p.1 hp1 y hy (hle.trans_lt hp2)

end Ev

/-! ## 4. The family of the charts at `D₁₂₃` -/

section T

/-- `ζ_w = p1inuζT w` on the ghost sphere is the constant `φ(g_w(e₂))` when
`g_w(e₂) ∈ p1inxU`. -/
theorem p1iny_zetaT_inr {w : Fin 4 → ℝ} (hU : p1Mob (p1inuPT w) (pt 2) ∈ p1inxU) (q : S2) :
    p1inuζT w (Sum.inr q) =
      extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1Mob (p1inuPT w) (pt 2)) := by
  change p1NLocInv (pt 2) (p1inuFamT.g (w, p1NLoc.ex ⟨(pt 2 : S2), 0⟩)) = _
  rw [p1NLoc.ex_zero]
  exact p1inx_locInv hU

/-- **The reading `Φ_T` of the family `p1inuFamT`.** -/
abbrev p1inyPhiT : (Fin 4 → ℝ) × ℂ → E2 := p1inyPhi p1inuPT

lemma contDiff_p1inyPhiT : ContDiff ℝ ∞ p1inyPhiT :=
  contDiff_p1inyPhi p1inuPT contMDiff_p1inuPT

/-- **The glued map of `ζ_w + etaG β Φ_T m₁ c(a) w` is `g_w = M_{P'(w)}`** on a tree chart `C`
at `ntCentre2`, for `‖w‖ < mmRad C p1inuFamT`. -/
theorem p1iny_gl_T (C : NTChart sphTree2 ntCentre2) {β : ℝ → ℝ} (hβ : IsCutoff β) {m₁ : ℝ}
    (hm₁ : 2 ≤ m₁) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {w : Fin 4 → ℝ}
    (hw : ‖w‖ < mmRad C p1inuFamT)
    (hU : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ < Real.exp (-Real.pi * glLength a) →
      p1Mob (p1inuPT w) y ∈ p1inxU) (y : S2) :
    p1NGl β a (p1NPre p1NLoc (p1inuζT w + etaG β p1inyPhiT m₁ (nodeSa_c a) w)) y =
      p1Mob (p1inuPT w) y := by
  have hU2 : p1Mob (p1inuPT w) (pt 2) ∈ p1inxU :=
    hU (pt 2) (pt_ne_neg 2) (by rw [p1ce_chi_pt2, norm_zero]; exact Real.exp_pos _)
  exact p1iny_gl p1inuPT hβ hm₁ ha0 ha (fun y => p1inuζT_ex C hw (Sum.inl y))
    (p1iny_zetaT_inr hU2) hU y

end T

end GWMemoir
