import GWMemoir.P1Inp21
import GWMemoir.P1Inp8

/-!
# The glued map of the target composition of a Möbius map plus its ghost reading

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the charts at a ghost
bubble), Lemmas 3.14–3.17 (target composition by Möbius maps), for Theorem 1.12 (three marked
points, degree 1: compactness).

For the Möbius maps `g_w = M_{P(w)}` of the family `GWMemoir.p1intFam` (`g_w(e₁) = e₁`), the
section `ζ_w(y) = ex_{u₀(y)}⁻¹(g_w(u₀(y)))` of `GWMemoir.P1Inp8` reads `g_w` on the main sphere and
is the constant `φ(g_w(e₂))` on the ghost sphere.  Its glued map over `a ≠ 0` interpolates in the
neck between `g_w` and that constant.  Adding the ghost reading `τ_w(c(a)) = etaG β Φ m₁ c(a) w`
of `Φ(w, z) = φ̃(g_w(χ⁻¹ z))` (`φ̃` a smooth function on `S²` equal to the chart `φ` at `e₂` on
the upper hemisphere, `p1inxPhiT`) makes both sides of the neck read `g_w`, so the glued map
of `ζ_w + τ_w(c(a))` is `g_w` (**`p1inx_gl`**), as soon as `g_w` maps the neck into the region
`p1inxU` where `φ̃ = φ` and `exp_{e₂} = φ⁻¹`.  For `w = 0` this is `GWMemoir.p1inw_gl_etaG`.

## Main results

* `p1inxTh`, `p1inxPhiT`, `contMDiff_p1inxPhiT`: the smooth extension `φ̃ = θ φ` of the chart;
* `p1inxPhi`, `contDiff_p1inxPhi`: `Φ(w, z) = φ̃(g_w(χ⁻¹ z))`, smooth on `ℝ⁴ × ℂ`;
* `p1inxU`, `isOpen_p1inxU`, `p1inxU_ex`: the region near `e₂`;
* `p1inx_zeta_inr`: `ζ_w = φ(g_w(e₂))` on the ghost sphere;
* **`p1inx_gl`**: the glued map of `ζ_w + τ_w(c(a))` is `g_w`;
* **`p1inx_eventually_U`**: the hypothesis of `p1inx_gl` holds near `(w₀, 0)` when
  `g_{w₀}(e₂) ∈ p1inxU`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The smooth extension of the chart at `e₂` -/

section Ext

/-- The cut-off `θ(y) = s(2 y₂ + 1)` (`s` the smooth transition): `0` on `y₂ ≤ -1/2`, `1` on
`y₂ ≥ 0`. -/
def p1inxTh (y : S2) : ℝ := Real.smoothTransition (2 * (y : E3) 2 + 1)

/-- **The smooth extension `φ̃ = θ φ`** of the chart `φ` of `S²` at `e₂`. -/
def p1inxPhiT (y : S2) : E2 := p1inxTh y • extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y

lemma contMDiff_p1inx_coord : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ fun y : S2 => (y : E3) 2 :=
  (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.comp_contMDiff contMDiff_coe_sphere

lemma contMDiff_p1inxTh : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1inxTh :=
  Real.smoothTransition.contDiff.comp_contMDiff
    ((contMDiff_const.mul contMDiff_p1inx_coord).add contMDiff_const)

lemma p1inxTh_eq_one {y : S2} (hy : 0 ≤ (y : E3) 2) : p1inxTh y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma p1inxPhiT_eq {y : S2} (hy : 0 ≤ (y : E3) 2) :
    p1inxPhiT y = extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y := by
  rw [p1inxPhiT, p1inxTh_eq_one hy, one_smul]

lemma p1inx_neg_pt2_coord : ((-pt 2 : S2) : E3) 2 = -1 := by
  simp [pt]

/-- **`φ̃` is smooth on `S²`.** -/
theorem contMDiff_p1inxPhiT : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ p1inxPhiT := by
  intro y
  by_cases hy : y = -pt 2
  · have hO : IsOpen {z : S2 | (z : E3) 2 < -1 / 2} :=
      isOpen_lt contMDiff_p1inx_coord.continuous continuous_const
    have hmem : y ∈ {z : S2 | (z : E3) 2 < -1 / 2} := by
      change (y : E3) 2 < -1 / 2
      rw [hy, p1inx_neg_pt2_coord]
      norm_num
    refine (contMDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hmem] with z hz
    change (z : E3) 2 < -1 / 2 at hz
    rw [p1inxPhiT, p1inxTh, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  · have hsrc : y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
      p1n_mem_source_pt2 ((nodeSa_mem_chi_source_iff y).2 hy)
    rw [extChartAt_source] at hsrc
    exact contMDiff_p1inxTh.contMDiffAt.smul (contMDiffAt_extChartAt' hsrc)

/-- **The reading `Φ(w, z) = φ̃(g_w(χ⁻¹ z))`** of the Möbius map `g_w = M_{P(w)}`. -/
def p1inxPhi (z : (Fin 4 → ℝ) × ℂ) : E2 := p1inxPhiT (p1intFam.g (z.1, nodeU_chart.symm z.2))

/-- **`Φ` is smooth on `ℝ⁴ × ℂ`.** -/
theorem contDiff_p1inxPhi : ContDiff ℝ ∞ p1inxPhi := by
  refine contMDiff_iff_contDiff.1 ?_
  have h1 : ContMDiff 𝓘(ℝ, (Fin 4 → ℝ) × ℂ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, E2)) ∞
      fun z : (Fin 4 → ℝ) × ℂ => (z.1, nodeU_chart.symm z.2) :=
    contDiff_fst.contMDiff.prodMk
      ((contMDiff_holChart_symm (-1) (by norm_num)).comp contDiff_snd.contMDiff)
  exact contMDiff_p1inxPhiT.comp (p1intFam.smooth.comp h1)

end Ext

/-! ## 2. The region near `e₂` -/

section Reg

/-- **The region near `e₂`**: the upper hemisphere with `2 |χ| < 1`. -/
def p1inxU : Set S2 := {y | 0 < (y : E3) 2 ∧ 2 * ‖nodeU_chart y‖ < 1}

lemma p1inxU_ne {y : S2} (hy : y ∈ p1inxU) : y ≠ -pt 2 := by
  rintro rfl
  have h := hy.1
  rw [p1inx_neg_pt2_coord] at h
  norm_num at h

theorem isOpen_p1inxU : IsOpen p1inxU := by
  have hO : IsOpen {y : S2 | 0 < (y : E3) 2} :=
    isOpen_lt continuous_const contMDiff_p1inx_coord.continuous
  have hsub : {y : S2 | 0 < (y : E3) 2} ⊆ nodeU_chart.source := fun y hy =>
    (nodeSa_mem_chi_source_iff y).2 fun h => by
      change 0 < (y : E3) 2 at hy
      rw [h, p1inx_neg_pt2_coord] at hy
      norm_num at hy
  have hc : ContinuousOn (fun y : S2 => 2 * ‖nodeU_chart y‖) {y : S2 | 0 < (y : E3) 2} :=
    continuousOn_const.mul (nodeU_chart.continuousOn.mono hsub).norm
  exact hc.isOpen_inter_preimage hO isOpen_Iio

/-- On `p1inxU`, `φ̃ = φ`, `|φ| < 1` and `exp_{e₂}(φ(y)) = y`. -/
theorem p1inxU_ex {y : S2} (hy : y ∈ p1inxU) :
    p1inxPhiT y = extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y ∧
      ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ < 1 ∧
      p1NLoc.ex ⟨(pt 2 : S2), extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y⟩ = y := by
  have hne := p1inxU_ne hy
  refine ⟨p1inxPhiT_eq hy.1.le, by rw [p1ng_norm_phi hne]; exact hy.2, ?_⟩
  have h := p1ce_ex_phi (w := nodeU_chart y) hy.2
  rwa [p1inw_chi_symm_chi hne] at h

/-- `exp_{e₂}⁻¹` on `p1inxU` is `φ`. -/
lemma p1inx_locInv {y : S2} (hy : y ∈ p1inxU) :
    p1NLocInv (pt 2) y = extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y := by
  have h := (p1inxU_ex hy).2.2
  conv_lhs => rw [← h]
  exact p1NLocInv_ex _ _

/-- **`ζ_w` on the ghost sphere is the constant `φ(g_w(e₂))`** when `g_w(e₂) ∈ p1inxU`. -/
theorem p1inx_zeta_inr {w : Fin 4 → ℝ} (hU : p1Mob (p1intP w) (pt 2) ∈ p1inxU) (q : S2) :
    p1intζ w (Sum.inr q) = extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1Mob (p1intP w) (pt 2)) := by
  change p1NLocInv (pt 2) (p1intFam.g (w, p1NLoc.ex ⟨(pt 2 : S2), 0⟩)) = _
  rw [p1NLoc.ex_zero, p1intFam_g]
  exact p1inx_locInv hU

lemma p1inxPhi_zero {w : Fin 4 → ℝ} (hU : p1Mob (p1intP w) (pt 2) ∈ p1inxU) :
    p1inxPhi (w, 0) = extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1Mob (p1intP w) (pt 2)) := by
  change p1inxPhiT (p1intFam.g (w, nodeU_chart.symm 0)) = _
  rw [nodeSa_chi_symm_zero, p1intFam_g]
  exact (p1inxU_ex hU).1

end Reg

/-! ## 3. The glued map -/

section Gl

variable {β : ℝ → ℝ}

/-- **The glued map of `ζ_w + τ_w(c(a))` is `g_w`**: for `0 < |a| < 1/2`, `m₁ ≥ 2`,
`‖w‖ < mmRad` and `g_w` mapping the points `y ≠ -e₂` with `|χ(y)| < e^{-πR}` into `p1inxU`,
`⊕_a exp_{u₀}(ζ_w + etaG β Φ m₁ c(a) w) = g_w` on `S²`. -/
theorem p1inx_gl (C : NTChart sphTree2 ntCentre2) (hβ : IsCutoff β) {m₁ : ℝ} (hm₁ : 2 ≤ m₁)
    {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1intFam)
    (hU : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ < Real.exp (-Real.pi * glLength a) →
      p1Mob (p1intP w) y ∈ p1inxU) (y : S2) :
    p1NGl β a (p1NPre p1NLoc (p1intζ w + etaG β p1inxPhi m₁ (nodeSa_c a) w)) y =
      p1Mob (p1intP w) y := by
  set g := p1Mob (p1intP w) with hg
  set η := p1intζ w + etaG β p1inxPhi m₁ (nodeSa_c a) w with hηdef
  set φ := extChartAt 𝓘(ℝ, E2) (pt 2 : S2) with hφ
  have hηl : ∀ y, η (Sum.inl y) = p1intζ w (Sum.inl y) := fun y => add_zero _
  have hpre : ∀ y, p1NPre p1NLoc η (Sum.inl y) = g y := fun y => by
    change p1NLoc.ex ⟨p1NFold (Sum.inl y), η (Sum.inl y)⟩ = _
    rw [hηl]
    exact p1intζ_ex C hw (Sum.inl y)
  have hU2 : g (pt 2) ∈ p1inxU :=
    hU (pt 2) (pt_ne_neg 2) (by rw [p1ce_chi_pt2, norm_zero]; exact Real.exp_pos _)
  have hη : ∀ q, η (Sum.inr q) = φ (g (pt 2)) + etaGv β p1inxPhi m₁ (nodeSa_c a) w q :=
    fun q => by
      change p1intζ w (Sum.inr q) + etaGv β p1inxPhi m₁ (nodeSa_c a) w q = _
      rw [p1inx_zeta_inr hU2]
  have hc0 : nodeSa_c a ≠ 0 := by
    intro h
    have := nodeSa_norm_c a
    rw [h, norm_zero] at this
    exact (Real.exp_pos _).ne this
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
      have hΦ0 := p1inxPhi_zero hU2
      have hηq : η (Sum.inr (nodeU_chart.symm (nodeSa_c a / v))) = φ (g y) := by
        rw [hη, etaGv_of_ne hq, hsig, hcut, one_smul, mul_div_cancel₀ _ hc0, hΦ0,
          add_sub_cancel]
        change p1inxPhiT (p1intFam.g (w, nodeU_chart.symm v)) = _
        rw [hvdef, p1inw_chi_symm_chi hy, p1intFam_g]
        exact (p1inxU_ex hgy).1
      rw [nodeSec_G, if_neg hy, if_neg hw0]
      change _ • φ (p1NPre p1NLoc η (Sum.inl y)) +
        _ • φ (p1NLoc.ex ⟨pt 2, η (Sum.inr (nodeU_chart.symm (nodeSa_c a / v)))⟩) = _
      rw [hpre, hηq, (p1inxU_ex hgy).2.2, ← add_smul, add_sub_cancel, one_smul]

end Gl

/-! ## 4. The hypothesis near `(w₀, 0)` -/

section Ev

lemma p1inx_continuous_mobChi :
    Continuous fun z : (Fin 4 → ℝ) × ℂ => p1intFam.g (z.1, nodeU_chart.symm z.2) := by
  have h2 : Continuous fun z : (Fin 4 → ℝ) × ℂ => nodeU_chart.symm z.2 :=
    (contMDiff_holChart_symm (-1) (by norm_num)).continuous.comp continuous_snd
  exact p1intFam.smooth.continuous.comp (continuous_fst.prodMk h2)

/-- `e^{-πR(a)} → 0` as `a → 0`, `a ≠ 0`: for `δ > 0`, `e^{-πR(a)} < δ` for small `a ≠ 0`. -/
lemma p1inx_eventually_exp {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝 (0 : ℂ), a ≠ 0 → Real.exp (-Real.pi * glLength a) < δ := by
  have hcc := nodeDef212_continuous_cc.continuousAt (x := (0 : ℂ))
  rw [ContinuousAt, nodeDef212_cc_zero] at hcc
  have hpos : 0 < (δ * Real.exp (-(2 * Real.pi))) ^ 2 := by positivity
  filter_upwards [hcc.eventually (Metric.ball_mem_nhds (0 : ℂ) hpos)] with a ha ha0
  rw [dist_zero_right, nodeDef212_cc_of_ne ha0, nodeSa_norm_c] at ha
  have e : Real.exp (-2 * Real.pi * (glLength a + 2)) =
      (Real.exp (-Real.pi * glLength a) * Real.exp (-(2 * Real.pi))) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e] at ha
  have h1 := (sq_lt_sq₀ (by positivity) (by positivity)).1 ha
  exact lt_of_mul_lt_mul_right h1 (Real.exp_pos _).le

/-- **The hypothesis of `p1inx_gl` near `(w₀, 0)`**: when `g_{w₀}(e₂) ∈ p1inxU`, for `(w, a)` near
`(w₀, 0)` with `a ≠ 0`, `g_w` maps every `y ≠ -e₂` with `|χ(y)| < e^{-πR(a)}` into `p1inxU`. -/
theorem p1inx_eventually_U {w₀ : Fin 4 → ℝ} (hU : p1Mob (p1intP w₀) (pt 2) ∈ p1inxU) :
    ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), p.2 ≠ 0 → ∀ y : S2, y ≠ -pt 2 →
      ‖nodeU_chart y‖ < Real.exp (-Real.pi * glLength p.2) → p1Mob (p1intP p.1) y ∈ p1inxU := by
  have hc := p1inx_continuous_mobChi.continuousAt (x := (w₀, (0 : ℂ)))
  have h0 : p1intFam.g ((w₀, (0 : ℂ)).1, nodeU_chart.symm (w₀, (0 : ℂ)).2) ∈ p1inxU := by
    change p1intFam.g (w₀, nodeU_chart.symm 0) ∈ p1inxU
    rw [nodeSa_chi_symm_zero, p1intFam_g]
    exact hU
  have hev : ∀ᶠ x in 𝓝 (w₀, (0 : ℂ)), p1intFam.g (x.1, nodeU_chart.symm x.2) ∈ p1inxU :=
    hc.eventually (isOpen_p1inxU.mem_nhds h0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hw : ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), dist p.1 w₀ < ε / 2 :=
    (continuous_fst.dist continuous_const).continuousAt.eventually_lt continuousAt_const
      (by rw [dist_self]; positivity)
  have ha : ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), p.2 ≠ 0 → Real.exp (-Real.pi * glLength p.2) < ε / 2 :=
    (continuous_snd.tendsto (w₀, (0 : ℂ))).eventually
      (p1inx_eventually_exp (δ := ε / 2) (by positivity))
  filter_upwards [hw, ha] with p hp1 hp2 hp0 y hy hlt
  have hz : dist ((p.1, nodeU_chart y) : (Fin 4 → ℝ) × ℂ) (w₀, 0) < ε := by
    rw [Prod.dist_eq, dist_zero_right]
    exact max_lt (by linarith) (by linarith [hp2 hp0])
  have h := hball hz
  change p1intFam.g (p.1, nodeU_chart.symm (nodeU_chart y)) ∈ p1inxU at h
  rw [p1inw_chi_symm_chi hy, p1intFam_g] at h
  exact h

end Ev

end GWMemoir
