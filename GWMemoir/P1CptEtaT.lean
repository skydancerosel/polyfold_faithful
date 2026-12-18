import GWMemoir.P1CptEtaObj
import GWMemoir.P1TripObj

/-!
# The configurations of a `T`-domain are marked values of objects at `D₁₂₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 and Proposition 3.12
(p. 69), for Theorem 1.12, toward Gromov compactness for `Z̄_{0,3}(ℙ¹, [ℙ¹])` (step 12.2 of the
plan: the explicit nodal coordinates of the holomorphic objects, on the charts at `D₁₂₃`).

The objects at `D₁₂₃` (`GWMemoir.p1TripObj`) are the ghost-bubble objects with the marking
`p1TripMarked λ κ`: the ghost carries `χ⁻¹(λ)`, `-e₂`, `χ⁻¹(λκ)` with `e^{-2π} < |λ|, |λκ|`.  On
`S_a` these points sit at `z = c(a)/λ`, `z = 0`, `z = c(a)/(λκ)`, deep in the ghost part of the
neck, where the cut-off `b` of the glued map is `0` (**`p1cet_gl_deep`**, **`p1cet_gl_pt2`**): the
glued map takes there the values of `exp_{u₀}(η)` on the ghost sphere.  So over `a ≠ 0` the marked
values of the forgetful object are `M_c(exp_{e₂} η(χ⁻¹ λ))`, `M_c(exp_{e₂} η(-e₂))`,
`M_c(exp_{e₂} η(χ⁻¹(λκ)))` (**`p1cet_objF_ev`**).

These points of the ghost sphere lie in discs of an atlas whose necks start at `s₀ ≥ 0`
(`p1cet_inDisc`), so at the point `x(a) = (a, π_a τ(c(a)))` of `GWMemoir.P1CptEtaObj` the section
there is the ghost reading `τ(c(a))` of the identity: `φ(χ⁻¹(c(a)/λ))`, `0`, `φ(χ⁻¹(c(a)/(λκ)))`
(`p1cet_eta_disc`, `p1cet_ex_ghost`).  With the inversion `p1cpt_T_invert` at the centre
`c = (s, s', p₁)` this gives `p1cet_T_ev` (in `GWMemoir.P1CptEtaTObj`): there is `ε > 0` such that for every configuration
`p` of the inversion domain `P1cptTGood s λ` with inverted gluing parameter `|a| < ε` the point
`x(a) ∈ O_r` lies over `a`, its section vanishes at `inl e₀`, and every object at `D₁₂₃` over
`x(a)` with `κ = p1cptTK s p` has the marked values `p`.  The bound `ε` does not depend on `s`,
`λ` or the centre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The glued map deep in the ghost -/

section Glued

variable {L : LocalAddition E2 S2} {ρ d : ℝ} {η : Section E2 twoSpheres}
  {ζ : twoSpheres.S → E2} {β : ℝ → ℝ} {a : ℂ}

/-- **The glued map deep in the ghost part of the neck**: for `w ≠ 0` with
`|w| ≤ e^{-2π(R/2 + 2)}` (where `b(w) = 0`) and `2|w| < ρ`,
`⊕_a exp_{u₀}(η)(χ⁻¹ w) = exp_{u₀}(η)(χ⁻¹(c(a)/w), ghost)`. -/
theorem p1cet_gl_deep (hβ : IsCutoff β) (hL : P1NAffine L ρ) (hN : P1NGluNeck ρ d η ζ) {w : ℂ}
    (hw0 : w ≠ 0) (hw : ‖w‖ ≤ Real.exp (-2 * Real.pi * (glLength a / 2 + 2)))
    (hρ : 2 * ‖w‖ < ρ) :
    p1NGl β a (p1NPre L η) (nodeU_chart.symm w) =
      p1NPre L η (Sum.inr (nodeU_chart.symm (nodeSa_c a / w))) := by
  have hy : nodeU_chart.symm w ≠ -pt 2 := nodeSa_chi_symm_ne w
  have hlt : ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm w)‖ < ρ := by
    rw [p1np_norm_phi_symm]; exact hρ
  have hb : nodeSec_b β (glLength a) w = 0 := nodeSec_b_eq_zero hβ hw
  rw [p1NGl_eq_neck hL hN β a hy hlt, nodeSec_G_chi, if_neg hw0, nodeSa_chi_chi_symm, hb,
    zero_smul, zero_smul, zero_add, zero_add, sub_zero, one_smul]
  obtain ⟨h1, h2⟩ := p1ng_pre_inr hL hN (nodeU_chart.symm (nodeSa_c a / w))
  rw [← h2]
  exact (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).left_inv h1

/-- **The glued map at `e₂`** (`z = 0`, the point `-e₂` of the ghost):
`⊕_a exp_{u₀}(η)(e₂) = exp_{u₀}(η)(-e₂, ghost)`. -/
theorem p1cet_gl_pt2 (hL : P1NAffine L ρ) (hN : P1NGluNeck ρ d η ζ) :
    p1NGl β a (p1NPre L η) (pt 2) = p1NPre L η (Sum.inr (-pt 2)) := by
  have hy : (pt 2 : S2) ≠ -pt 2 := p1ce_pt2_ne
  have hlt : ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (pt 2)‖ < ρ := by
    rw [p1ng_phi_pt2, norm_zero]; exact hL.1
  have hG : nodeSec_G β a ζ (pt 2) = ζ (Sum.inr (-pt 2)) := by
    have h := nodeSec_G_chi (β := β) a ζ 0
    rwa [if_pos rfl, nodeSa_chi_symm_zero] at h
  have hb : nodeSec_b β (glLength a) 0 = 0 := if_pos rfl
  rw [p1NGl_eq_neck hL hN β a hy hlt, hG, p1ce_chi_pt2, hb, zero_smul, zero_add]
  obtain ⟨h1, h2⟩ := p1ng_pre_inr hL hN (-pt 2)
  rw [← h2]
  exact (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).left_inv h1

/-- For `0 < |a| < 1/2` and `e^{-2π} < |w|`: `|c(a)/w| ≤ e^{-2π(R/2 + 2)}` and
`2|c(a)/w| < 1`. -/
lemma p1cet_deep_bound (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {w : ℂ}
    (hw : Real.exp (-2 * Real.pi) < ‖w‖) :
    ‖nodeSa_c a / w‖ ≤ Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) ∧
      2 * ‖nodeSa_c a / w‖ < 1 := by
  have hR := Neck.two_le_glLength ha0 ha
  have hπ := Real.pi_pos
  have hwpos : 0 < ‖w‖ := (Real.exp_pos _).trans hw
  have h1 : ‖nodeSa_c a / w‖ < Real.exp (-2 * Real.pi * (glLength a + 1)) := by
    rw [norm_div, nodeSa_norm_c, div_lt_iff₀ hwpos]
    calc Real.exp (-2 * Real.pi * (glLength a + 2)) =
          Real.exp (-2 * Real.pi * (glLength a + 1)) * Real.exp (-2 * Real.pi) := by
            rw [← Real.exp_add]; ring_nf
      _ < Real.exp (-2 * Real.pi * (glLength a + 1)) * ‖w‖ :=
          mul_lt_mul_of_pos_left hw (Real.exp_pos _)
  refine ⟨h1.le.trans (Real.exp_le_exp.2 (by nlinarith)), ?_⟩
  have h2 : Real.exp (-2 * Real.pi * (glLength a + 1)) ≤ Real.exp (-(2 * Real.pi)) :=
    Real.exp_le_exp.2 (by nlinarith)
  linarith [p1nf_small]

end Glued

/-! ## 2. The marked values of the objects at `D₁₂₃` over `a ≠ 0` -/

section Marked

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {l κ : ℂ} (h : P1TripLam l κ) {c : p1Conf3} {r : ℝ} (hR : P1NFRad hA δ h0 hmono hD c r)
  (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)

include hR in
/-- The glued map at the marked point `Ψ_a(inr χ⁻¹ w)`, `w ∈ {λ, λκ}`. -/
lemma p1cet_mapSa_ghost (ha0 : x.1.1 ≠ 0) {w : ℂ} (hw : Real.exp (-2 * Real.pi) < ‖w‖) :
    p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2)
        (nodeU_chart.symm (nodeSa_M (nodeSa_c x.1.1) (nodeSa_c x.1.1 / w))) =
      p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2) (Sum.inr (nodeU_chart.symm w)) := by
  have ha := p1to_half x
  have hw0 : w ≠ 0 := fun e => by rw [e, norm_zero] at hw; linarith [Real.exp_pos (-2 * Real.pi)]
  have hc0 := nodeSa_c_ne_zero x.1.1
  obtain ⟨ζ, hN⟩ := (hR.glu x.1.2 (p1to_lt x)).neck
  have hm : nodeSa_mob (nodeSa_c x.1.1) (nodeU_chart.symm (nodeSa_c x.1.1 / w)) =
      nodeU_chart.symm (nodeSa_M (nodeSa_c x.1.1) (nodeSa_c x.1.1 / w)) :=
    p1td_mob_chi (p1td_div_ne_I (p1tco_norm_c_lt ha0 ha) hw)
  obtain ⟨hb1, hb2⟩ := p1cet_deep_bound ha0 ha hw
  have hcw : nodeSa_c x.1.1 / (nodeSa_c x.1.1 / w) = w := by field_simp
  change p1Mob c (p1NGl β x.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x.1.2))
    (nodeSa_mobInv (nodeSa_c x.1.1) _)) = _
  rw [p1ng_mobInv_eq ha0 ha hm, p1cet_gl_deep hβ p1NLoc_affine hN (div_ne_zero hc0 hw0) hb1 hb2,
    hcw]
  rfl

/-- **The marked point `χ⁻¹(λ)`** of the object over `a ≠ 0`. -/
theorem p1cet_obj_two (ha0 : x.1.1 ≠ 0) :
    (p1TripObj h hR x).u ((p1TripObj h hR x).dom.marked 2) =
      p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2) (Sum.inr (nodeU_chart.symm l)) := by
  rw [p1TripObj_of_ne h hR x ha0]
  change p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2)
    ((p1TripDomSa x.1.1 l κ ha0 (p1to_half x) h).marked 2) = _
  rw [p1TripDomSa_marked_two ha0 (p1to_half x) h]
  exact p1cet_mapSa_ghost hR x ha0 h.2.2.1

/-- **The marked point `-e₂` of the ghost** of the object over `a ≠ 0`. -/
theorem p1cet_obj_three (ha0 : x.1.1 ≠ 0) :
    (p1TripObj h hR x).u ((p1TripObj h hR x).dom.marked 3) =
      p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2) (Sum.inr (-pt 2)) := by
  rw [p1TripObj_of_ne h hR x ha0]
  change p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2)
    ((p1TripDomSa x.1.1 l κ ha0 (p1to_half x) h).marked 3) = _
  rw [p1TripDomSa_marked_three ha0 (p1to_half x) h]
  obtain ⟨ζ, hN⟩ := (hR.glu x.1.2 (p1to_lt x)).neck
  change p1Mob c (p1NGl β x.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x.1.2))
    (nodeSa_mobInv (nodeSa_c x.1.1) _)) = _
  rw [p1ng_mobInv_eq ha0 (p1to_half x) (p1td_mob_pt2 _), p1cet_gl_pt2 p1NLoc_affine hN]
  rfl

/-- **The marked point `χ⁻¹(λκ)`** of the object over `a ≠ 0`. -/
theorem p1cet_obj_four (ha0 : x.1.1 ≠ 0) :
    (p1TripObj h hR x).u ((p1TripObj h hR x).dom.marked 4) =
      p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2)
        (Sum.inr (nodeU_chart.symm (l * κ))) := by
  rw [p1TripObj_of_ne h hR x ha0]
  change p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2)
    ((p1TripDomSa x.1.1 l κ ha0 (p1to_half x) h).marked 4) = _
  rw [p1TripDomSa_marked_four ha0 (p1to_half x) h]
  exact p1cet_mapSa_ghost hR x ha0 h.2.2.2

/-- **The marked values of the forgetful object over `a ≠ 0`**: `M_c(exp_{e₂} η(y))` at the
ghost points `y = χ⁻¹(λ), -e₂, χ⁻¹(λκ)`. -/
theorem p1cet_objF_ev (ha0 : x.1.1 ≠ 0) (i : Fin 3) :
    (p1TripObjF h hR x).u ((p1TripObjF h hR x).dom.marked i) =
      p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2)
        (Sum.inr (![nodeU_chart.symm l, -pt 2, nodeU_chart.symm (l * κ)] i)) := by
  change (p1TripObj h hR x).u ((p1TripObj h hR x).dom.marked (p1TripLab i)) = _
  fin_cases i
  · exact p1cet_obj_two h hR x ha0
  · exact p1cet_obj_three h hR x ha0
  · exact p1cet_obj_four h hR x ha0

end Marked

/-! ## 3. The section of `x(a)` on the ghost -/

section Ghost

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}

/-- **The points `y = -e₂` and `|χ(y)| > e^{-2π}` of either sphere lie in discs** of an atlas
with the standard neck charts whose necks start at `s₀ ≥ 0`. -/
theorem p1cet_inDisc (hA : IsStdNeck A) (hs0 : ∀ j, 0 ≤ A.s0 j) {x : twoSpheres.S} {y : S2}
    (hx : x = Sum.inl y ∨ x = Sum.inr y)
    (hy : y = -pt 2 ∨ Real.exp (-2 * Real.pi) < ‖nodeU_chart y‖) :
    ∃ i, x ∈ discSet (A.center i) (A.ε i) := by
  have hy2 : y ≠ pt 2 := by
    rintro rfl
    rcases hy with h | h
    · exact p1ce_pt2_ne h
    · rw [p1ce_chi_pt2, norm_zero] at h; linarith [Real.exp_pos (-2 * Real.pi)]
  have hneck : ∀ p : ℝ × ℝ, 1 ≤ p.1 → y ≠ nodeU_chart.symm (expPolar p) := by
    intro p hp e
    rcases hy with h | h
    · exact nodeSa_chi_symm_ne _ (e.symm.trans h)
    · rw [e, nodeSa_chi_chi_symm, norm_expPolar] at h
      have : Real.exp (-2 * Real.pi * p.1) ≤ Real.exp (-2 * Real.pi) :=
        Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
      linarith
  rcases A.cover x with ⟨i, p, hp, hx'⟩ | ⟨j, hj | ⟨p, hp, hx'⟩⟩
  · refine ⟨i, ?_⟩
    rw [hx']
    refine ⟨discPt_mem_source twoSpheres_target _ _ p, ?_⟩
    change placeInv _ _ (extChartAt 𝓘(ℝ, E2) _ (twoSpheres.discPt _ _ p)) ∈ discD
    rw [extChartAt_discPt twoSpheres_target, placeInv_place _ (A.ε_pos i).ne']
    exact mem_discD_of_core hp
  · exfalso
    rcases A.node_cases j with h | h <;> rcases hx with rfl | rfl
    · exact hy2 (Sum.inl_injective (hj.trans h))
    · exact Sum.inr_ne_inl (hj.trans h)
    · exact Sum.inl_ne_inr (hj.trans h)
    · exact hy2 (Sum.inr_injective (hj.trans h))
  · exfalso
    rw [NodalSurface.polar_eq, hA j] at hx'
    have hp1 : 1 ≤ p.1 := by linarith [hs0 j]
    rcases A.node_cases j with h | h
    · rw [h] at hx'
      change x = holChartInl.symm _ at hx'
      rw [nodeSec_holChartInl_symm] at hx'
      rcases hx with rfl | rfl
      · exact hneck p hp1 (Sum.inl_injective hx')
      · exact Sum.inr_ne_inl hx'
    · rw [h] at hx'
      change x = holChartInr.symm _ at hx'
      rw [nodeSec_holChartInr_symm] at hx'
      rcases hx with rfl | rfl
      · exact Sum.inl_ne_inr hx'
      · exact hneck p hp1 (Sum.inr_injective hx')

variable {β : ℝ → ℝ}

/-- **`exp_{e₂}` of the ghost reading at `χ⁻¹ w`**: for `|c| ≤ 1`, `e^{-2π} < |w|` and
`2|c/w| < 1` it is `χ⁻¹(c/w)`. -/
lemma p1cet_ex_ghost (hβ : IsCutoff β) {m₁ : ℝ} (hm₁ : 2 ≤ m₁) {cc : ℂ} (hcc : ‖cc‖ ≤ 1)
    {w : ℂ} (hw : Real.exp (-2 * Real.pi) < ‖w‖) (h2 : 2 * ‖cc / w‖ < 1) :
    p1NLoc.ex ⟨(pt 2 : S2), etaGv β p1cePhi m₁ cc 0 (nodeU_chart.symm w)⟩ =
      nodeU_chart.symm (cc / w) := by
  have hπ := Real.pi_pos
  have hwpos : 0 < ‖w‖ := (Real.exp_pos _).trans hw
  have hw0 : w ≠ 0 := norm_pos_iff.1 hwpos
  have hm := ntM_ge (m₁ := m₁) hcc
  have hcw : etaCw β (ntM m₁ cc) w⁻¹ = 1 := by
    refine etaCw_eq_one hβ ?_
    have hl : Real.log ‖w⁻¹‖ < 2 * Real.pi := by
      rw [norm_inv, Real.log_inv, neg_lt]
      have := Real.log_lt_log (Real.exp_pos _) hw
      rw [Real.log_exp] at this
      linarith
    have : Real.log ‖w⁻¹‖ / (2 * Real.pi) < 1 := by
      rw [div_lt_one (by positivity)]; exact hl
    linarith
  rw [etaGv_of_ne (p1ce_chi_symm_ne hw0), p1ce_sig_chi_symm hw0, hcw, one_smul, p1cePhi_zero,
    sub_zero, p1cePhi, ← div_eq_mul_inv]
  exact p1ce_ex_phi h2

/-- `exp_{e₂}` of the ghost reading at `-e₂` is `e₂`. -/
lemma p1cet_ex_neg {m₁ : ℝ} (cc : ℂ) :
    p1NLoc.ex ⟨(pt 2 : S2), etaGv β p1cePhi m₁ cc 0 (-pt 2)⟩ = pt 2 := by
  rw [etaGv_of_ne p1ce_pt2_ne.symm, nodeSa_sig_neg_pt2, mul_zero, sub_self, smul_zero]
  exact p1NLoc.ex_zero _

variable (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono) (hG : GlueCharts A) (hσ : P1NSigDisc A) (hβ : IsCutoff β)
  {m₁ : ℝ} (hM : EtaGRad A m₁) (hs0 : ∀ j, 0 ≤ A.s0 j)

include hs0 in
/-- **The section of `x(a)` at the disc points** `inl y`, `inr y` (`y = -e₂` or
`|χ(y)| > e^{-2π}`) is the ghost section `τ(c(a))`. -/
theorem p1cet_eta_disc {a : ℂ} (ha : ‖nodeDef212_cc a‖ ≤ 1) {x : twoSpheres.S} {y : S2}
    (hx : x = Sum.inl y ∨ x = Sum.inr y)
    (hy : y = -pt 2 ∨ Real.exp (-2 * Real.pi) < ‖nodeU_chart y‖) :
    p1NEta hA δ h0 hmono hD (p1ceX hA δ h0 hmono hD hG hσ hβ hM a).2 x =
      etaG β p1cePhi m₁ (nodeDef212_cc a) 0 x := by
  obtain ⟨i, hi⟩ := p1cet_inDisc hA hs0 hx hy
  rw [p1ceX, p1ce_eta_proj_disc hA δ h0 hmono hD hG hσ hβ a _ i hi,
    p1ceTau_eta hA δ h0 hmono hD hG hβ hM ha]

include hs0 in
/-- **The section of `x(a)` vanishes at `inl e₀`**, for `|c(a)| ≤ 1`. -/
theorem p1cet_eta_pt0 {a : ℂ} (ha : ‖nodeDef212_cc a‖ ≤ 1) :
    p1NEta hA δ h0 hmono hD (p1ceX hA δ h0 hmono hD hG hσ hβ hM a).2 (Sum.inl (pt 0)) = 0 := by
  obtain ⟨i, hi⟩ := p1ce_inDisc hA hs0 (Or.inl rfl) p1ce_norm_chi_pt0
  rw [p1ceX, p1ce_eta_proj_disc hA δ h0 hmono hD hG hσ hβ a _ i hi,
    p1ceTau_eta hA δ h0 hmono hD hG hβ hM ha, etaG_inl]

end Ghost

end GWMemoir
