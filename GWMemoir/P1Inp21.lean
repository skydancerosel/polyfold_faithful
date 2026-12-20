import GWMemoir.P1Inp20
import GWMemoir.NTBundleG5Id

/-!
# The glued map at the points `x(a)` of the ghost-bubble charts is the identity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the charts at a ghost
bubble) and Proposition 3.12, for Theorem 1.12 (three marked points, degree 1: compactness).

The ghost section `τ(c(a)) = etaG β Φ m₁ c(a) 0` of `GWMemoir.P1CptEtaObj`
(`Φ(q, w) = φ(χ⁻¹ w)`, `φ` the chart of `S²` at `e₂`) is `0` on the main sphere and
`y ↦ β(log|σ(y)|/2π - m(c)) φ(χ⁻¹(c σ(y)))` on the ghost sphere.  For `0 < |a| < 1/2` and
`m₁ ≥ 2` the cut-off is `1` wherever the cut-off `b` of the gluing is not `1`, so in the neck
the glued map is `φ⁻¹(b φ(y) + (1 - b) φ(y)) = y`, and away from the neck it is
`exp_y(0) = y`: **`p1inw_gl_etaG`**, `⊕_a exp_{u₀}(τ(c(a))) = id`.

With `GWMemoir.P1Inp20` (`p1inw_gl_proj`: the splicing projection keeps the glued map) the
glued map of `η_{π_a τ(c(a))}`, the section at the point `x(a) = (a, π_a τ(c(a)))` of the
parameter set `O_r` (`p1ceX`), is the identity (**`p1inw_gl_X`**), so the map of the chart at
`x(a)` is `M_c ∘ Ψ_a⁻¹` and `∂̄` of it vanishes (**`p1inw_dbar_X`**).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

section Id

variable {β : ℝ → ℝ}

/-- The point `χ⁻¹(χ(y))` is `y` away from `-e₂`. -/
lemma p1inw_chi_symm_chi {y : S2} (hy : y ≠ -pt 2) : nodeU_chart.symm (nodeU_chart y) = y :=
  nodeU_chart.left_inv ((nodeSa_mem_chi_source_iff y).2 hy)

/-- **The glued map of the ghost section of the identity is the identity**: for
`0 < |a| < 1/2` and `m₁ ≥ 2`, `⊕_a exp_{u₀}(τ(c(a))) = id` on `S²`. -/
theorem p1inw_gl_etaG (hβ : IsCutoff β) {m₁ : ℝ} (hm₁ : 2 ≤ m₁) {a : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) (y : S2) :
    p1NGl β a (p1NPre p1NLoc (etaG β p1cePhi m₁ (nodeSa_c a) 0)) y = y := by
  set η := etaG β p1cePhi m₁ (nodeSa_c a) 0 with hηdef
  have hpre : ∀ y, p1NPre p1NLoc η (Sum.inl y) = y := fun y => p1NLoc.ex_zero y
  have hc0 : nodeSa_c a ≠ 0 := by
    intro h
    have := nodeSa_norm_c a
    rw [h, norm_zero] at this
    exact (Real.exp_pos _).ne this
  have hphiinr : ∀ v : E2, ‖v‖ < 1 → extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
      (p1NLoc.ex ⟨pt 2, v⟩) = v := by
    intro v hv
    have hT : tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) v = v :=
      tangentCoordChange_self (mem_extChartAt_source _)
    obtain ⟨-, -, h3⟩ := p1NLoc_affine.2 (pt 2) v (mem_extChartAt_source _)
      (by rw [p1ng_phi_pt2, norm_zero]; exact one_pos) (by rw [hT]; exact hv)
    rw [h3, p1ng_phi_pt2, zero_add, hT]
  unfold p1NGl
  split_ifs with hc
  · exact hpre y
  · obtain ⟨hy, hb⟩ := not_or.1 hc
    suffices hG : nodeSec_G β a (fun x => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
        (p1NPre p1NLoc η x)) y = extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y by
      rw [hG]; exact p1ng_symm_phi hy
    have hR := Neck.four_lt_glLength ha0 ha
    have hpi := Real.pi_pos
    by_cases hw : nodeU_chart y = 0
    · -- `y = e₂`
      have hy2 : y = pt 2 := by rw [← p1inw_chi_symm_chi hy, hw, nodeSa_chi_symm_zero]
      have hη : η (Sum.inr (-pt 2)) = 0 := by
        change etaGv β p1cePhi m₁ (nodeSa_c a) 0 (-pt 2) = 0
        rw [etaGv_of_ne (pt_ne_neg 2).symm, nodeSa_sig_neg_pt2, mul_zero, sub_self, smul_zero]
      rw [nodeSec_G, if_neg hy, if_pos hw]
      change extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1NLoc.ex ⟨pt 2, η (Sum.inr (-pt 2))⟩) = _
      rw [hη]
      erw [p1NLoc.ex_zero (pt 2 : S2)]
      rw [hy2]
    · set w := nodeU_chart y with hwdef
      have hwlt : ‖w‖ < Real.exp (-Real.pi * glLength a) := by
        by_contra hge
        exact hb (nodeSec_b_eq_one hβ hw (not_lt.1 hge))
      have hcw : nodeSa_c a / w ≠ 0 := div_ne_zero hc0 hw
      have hq : nodeU_chart.symm (nodeSa_c a / w) ≠ pt 2 := by
        intro h
        have h' := congrArg nodeU_chart h
        rw [nodeSa_chi_chi_symm, p1ce_chi_pt2] at h'
        exact hcw h'
      have hsig : sig (nodeU_chart.symm (nodeSa_c a / w)) = w / nodeSa_c a := by
        rw [p1ce_sig_chi_symm hcw, inv_div]
      have hcut : etaCw β (ntM m₁ (nodeSa_c a)) (w / nodeSa_c a) = 1 := by
        refine etaCw_eq_one hβ ?_
        rw [ntM_of_norm (nodeSa_norm_c a)]
        have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
        have hl : Real.log ‖w / nodeSa_c a‖ < -Real.pi * glLength a +
            2 * Real.pi * (glLength a + 2) := by
          rw [norm_div, nodeSa_norm_c, Real.log_div hwpos.ne' (Real.exp_pos _).ne',
            Real.log_exp]
          have := (Real.log_lt_iff_lt_exp hwpos).2 hwlt
          linarith
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hηq : η (Sum.inr (nodeU_chart.symm (nodeSa_c a / w))) =
          extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y := by
        change etaGv β p1cePhi m₁ (nodeSa_c a) 0 _ = _
        rw [etaGv_of_ne hq, hsig, hcut, one_smul, mul_div_cancel₀ _ hc0, p1cePhi_zero, sub_zero]
        change extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm w) = _
        rw [hwdef, p1inw_chi_symm_chi hy]
      have hφy : ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ < 1 := by
        rw [p1ng_norm_phi hy]
        have h2 : Real.exp (-Real.pi * glLength a) ≤ Real.exp (-(2 * Real.pi)) :=
          Real.exp_le_exp.2 (by nlinarith)
        linarith [p1np_exp_lt_half]
      rw [nodeSec_G, if_neg hy, if_neg hw]
      change _ • extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1NPre p1NLoc η (Sum.inl y)) +
        _ • extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
          (p1NLoc.ex ⟨pt 2, η (Sum.inr (nodeU_chart.symm (nodeSa_c a / w)))⟩) = _
      rw [hpre, hηq, hphiinr _ hφy, ← add_smul, add_sub_cancel, one_smul]

/-- `∂̄` of the map of the chart over `a ≠ 0` vanishes when the glued map is the identity. -/
theorem p1inw_dbar_of_gl (s : Fin 3) (c : p1Conf3) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    {η : Section E2 twoSpheres} (hid : p1NGl β a (p1NPre p1NLoc η) = id) :
    (p1NDomSa s a ha0 ha).dbar jStd (p1NMapSa p1NLoc c β a η) = 0 := by
  refine (p1NMapSa_dbar_zero_iff_gl ha0 ha p1NLoc s c β η fun y => ?_).2 ?_
  · rw [hid]; exact mdifferentiableAt_id
  · rw [hid]; exact g5_dbar_sphere3_id

end Id

section X

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {m₁ : ℝ} (hR : EtaGRad A m₁)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

include hR in
/-- **At the points `x(a)` the glued map is the identity**: for necks with `s₀ = 1`,
`δ₀ < 2π`, a radius `r` on which the sections have readings near the node (`P1NGluFam`), there
is `ε > 0` such that for `|a| < ε` the point `x(a) = (a, π_a τ(c(a)))` lies in `O_r` and, for
`a ≠ 0`, `⊕_a exp_{u₀}(η_{π_a τ(c(a))}) = id`. -/
theorem p1inw_gl_X (h1 : ∀ j, A.s0 j = 1) (hδ : δ 0 < 2 * Real.pi) {d r : ℝ} (hr : 0 < r)
    (hF : P1NGluFam hA δ h0 hmono hD p1NLoc 1 d r) :
    ∃ ε > 0, ∀ a : ℂ, ‖a‖ < ε →
      p1ceX hA δ h0 hmono hD hG hσ hβ hR a ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r ∧
      (a ≠ 0 → p1NGl β a (p1NPre p1NLoc
        (p1NEta hA δ h0 hmono hD (p1ceX hA δ h0 hmono hD hG hσ hβ hR a).2)) = id) := by
  obtain ⟨ε₁, hε₁, hO⟩ := p1ce_mem_O hA δ h0 hmono hD hG hσ hδ0 hβ hR hδ hr
  have hτ := (continuousAt_p1ceTau hA δ h0 hmono hD hG hβ hR hδ).eventually
    (Metric.ball_mem_nhds _ hr)
  rw [p1ceTau_zero] at hτ
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.eventually_nhds_iff.1 hτ
  refine ⟨min ε₁ (min ε₂ (min (saA1 hG) (1 / 2))),
    lt_min hε₁ (lt_min hε₂ (lt_min (saA1_pos hG) (by norm_num))), fun a ha => ?_⟩
  have ha1 : ‖a‖ < ε₁ := lt_of_lt_of_le ha (min_le_left _ _)
  have ha2 : ‖a‖ < ε₂ := lt_of_lt_of_le ha ((min_le_right _ _).trans (min_le_left _ _))
  have ha3 : ‖a‖ < saA1 hG := lt_of_lt_of_le ha
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha4 : ‖a‖ < 1 / 2 := lt_of_lt_of_le ha
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hX := hO a ha1
  refine ⟨hX, fun ha0 => ?_⟩
  have hτr : ‖p1ceTau hA δ h0 hmono hD hG hβ hR a‖ < r := by
    have := hball (by rwa [dist_zero_right])
    rwa [dist_zero_right] at this
  have hXr : ‖(p1ceX hA δ h0 hmono hD hG hσ hβ hR a).2‖ < r :=
    ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 hX).2.2
  obtain ⟨ζ, hN⟩ := (hF _ hτr).neck
  obtain ⟨ζ', hN'⟩ := (hF _ hXr).neck
  have hcc : ‖nodeDef212_cc a‖ ≤ 1 := by
    rw [nodeDef212_cc_of_ne ha0, nodeSa_norm_c]
    exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, Neck.four_lt_glLength ha0 ha4])
  funext y
  have hB := p1inw_gl_proj hA δ h0 hmono hD hG hσ hβ h1 ha0 ha3 _ hN hN' y
  change p1NGl β a (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD
    (p1NProj hA δ h0 hmono hD hG hσ hβ a (p1ceTau hA δ h0 hmono hD hG hβ hR a)))) y = y
  rw [hB, p1ceTau_eta hA δ h0 hmono hD hG hβ hR hcc, nodeDef212_cc_of_ne ha0]
  exact p1inw_gl_etaG hβ hR.two_le ha0 ha4 y

include hR in
/-- **The points `x(a)` are zeros of the chart over `a ≠ 0`**: with `ε` as in `p1inw_gl_X`,
`∂̄_{jStd}` of the map of the chart at `x(a)` vanishes on `S_a` for `0 < |a| < ε`, for every
centre `c` and labelling `s`. -/
theorem p1inw_dbar_X (h1 : ∀ j, A.s0 j = 1) (hδ : δ 0 < 2 * Real.pi) {d r : ℝ} (hr : 0 < r)
    (hF : P1NGluFam hA δ h0 hmono hD p1NLoc 1 d r) :
    ∃ ε > 0, ∀ a : ℂ, ‖a‖ < ε →
      p1ceX hA δ h0 hmono hD hG hσ hβ hR a ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r ∧
      ∀ (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (s : Fin 3) (c : p1Conf3),
        (p1NDomSa s a ha0 ha).dbar jStd (p1NMapSa p1NLoc c β a
          (p1NEta hA δ h0 hmono hD (p1ceX hA δ h0 hmono hD hG hσ hβ hR a).2)) = 0 := by
  obtain ⟨ε, hε, h⟩ := p1inw_gl_X hA δ h0 hmono hD hG hσ hδ0 hβ hR h1 hδ hr hF
  exact ⟨ε, hε, fun a ha => ⟨(h a ha).1, fun ha0 ha' s c =>
    p1inw_dbar_of_gl s c ha0 ha' ((h a ha).2 ha0)⟩⟩

end X

end GWMemoir
