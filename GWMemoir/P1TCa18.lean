import GWMemoir.P1TCa17

/-!
# The overlaps of the charts at `D₁₂₃` with the corner charts over `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3 (transitions
between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal maps), Theorem 1.12.

* `p1tc1_kap_bd`: a cross-ratio of the region `p1invK C` which is `κ₂(c(a₂))` for a gluing
  parameter `a₂ ≠ 0` of the corner chart;
* **`p1tc1_overlap`**: on every family of `P1FinFam`, every corner chart `C_{2,j'}` has a point
  with `a₁ = 0`, `a₂ ≠ 0` which lies in the overlap with a chart `T_j` at `D₁₂₃`; its partner has
  `a = 0`.  So the hypotheses of `p1tc1_transition_TC` and `p1tc1_transition_CT` hold at points of
  the covering families;
* **`p1tc1_joint_witness`**: below all sizes there is a family with the radius conditions of
  `p1tc1_TCZero` and with such overlap points.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff isCutoff_stdCutoff stdCutoff)

noncomputable section

namespace GWMemoir

/-- **A cross-ratio on the boundary of the region `p1invK C`** is `κ₂(c(a₂))` for some `a₂` with
`0 < |a₂| < p1invRa C`. -/
theorem p1tc1_kap_bd (C : NTChart chain3 ntCentre3) :
    ∃ a₂ : ℂ, a₂ ≠ 0 ∧ ‖a₂‖ < p1invRa C ∧ p1clsKap 2 a₂ ∈ p1invK C := by
  have hρa := p1invRa_pos C
  set ρ := p1invRho (p1invRa C) with hρdef
  have hρ : 0 < ρ := p1invRho_pos _
  have hρ2 : ρ ≤ 1 / 2 := p1invRho_le_half _
  have hn : ‖((ρ : ℝ) : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]
  set E : ℂ := (1 + Complex.I) - Complex.I * (ρ : ℂ) with hE
  have hE1 : 1 ≤ ‖E‖ := by
    have h := Complex.abs_re_le_norm E
    have e : E.re = 1 := by simp [hE]
    rwa [e, abs_one] at h
  have hE0 : E ≠ 0 := norm_pos_iff.1 (by linarith)
  have hρ0 : ((ρ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hc : ‖(ρ : ℂ) / E‖ < min sdnl_η (p1ckR (p1invRa C)) := by
    refine lt_of_lt_of_le ?_ (p1invRho_two_mul (p1invRa C))
    rw [norm_div, hn, div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨a0, aρ, ac⟩ := p1inv_cinv hρa (div_ne_zero hρ0 hE0) hc
  refine ⟨_, a0, aρ, ?_⟩
  have e : p1clsKap 2 (sdnl_cinv ((ρ : ℂ) / E)) = (ρ : ℂ) := by
    change p1cmKap2 (nodeSa_c _) = _
    rw [ac, p1inv_kap2 hE0]
  rw [e]
  refine ⟨hn.ge, ?_, ?_⟩
  · rw [hn]
    refine hρ2.trans (le_trans (by norm_num) ((one_le_inv₀ hρ).2 (by linarith)))
  · have h : ((ρ : ℝ) : ℂ) - 1 = ((ρ - 1 : ℝ) : ℂ) := by push_cast; ring
    change ρ ≤ ‖((ρ : ℝ) : ℂ) - 1‖
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith

section Zero

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC}

/-- The object of the point `(κ - κ_j, 0, ζ_w)` of `T_j` is in the normal form at `D₁₂₃`. -/
theorem p1tc1_TPt_nf (j : Fin nT) {κ : ℂ} (hκ : κ ∈ D.ΛT j) {w : Fin 4 → ℝ}
    (hw : ‖w‖ < mmRad D.CT p1inuFamT) (hz : ‖p1inuZT D.CT w‖ < D.rT j) :
    P1ClsTNF ((p1g2Psi D (.T j)).obj (p1inuTPt j hκ hw hz)).1 (D.lT j) κ (D.hΛT j hκ)
      (p1intQ (D.cT j) (p1inuPT w)) := by
  set y := p1inuTPt j hκ hw hz with hy
  have hu : p1NMap0 p1NLoc (D.cT j) (p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono
      (p1nb_dense D.CT) (p1nbIncl D.CT D.hle (p1tuPt (p1t1In y.down)).1.2)) =
      p1NCentreU (p1intQ (D.cT j) (p1inuPT w)) := by
    change p1NMap0 p1NLoc (D.cT j) (p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono
      (p1nb_dense D.CT) (p1nbIncl D.CT D.hle (p1inuEtaT D.CT D.hEc hw))) = _
    rw [p1inuEtaT_eta D.CT D.hle D.hEc hw]
    exact p1inu_map0T D.CT (D.cT j) hw
  have ha0 : (p1tuPt (p1t1In y.down)).1.1 p1nbJ = 0 := rfl
  refine p1inu_TNF_of (h := p1tuLam (D.hΛT j) (p1t1In y.down)) (D.hΛT j hκ)
    (add_sub_cancel (D.κT j) κ) ?_
  exact p1inu_TNF_NT D.CT D.hle isCutoff_stdCutoff (p1tuLam (D.hΛT j) (p1t1In y.down))
    (D.hRT j) (p1tuPt (p1t1In y.down)) (p1tuPt_lt _) ha0 hu

/-- The object of the point `((0, a₂), ζ_w)`, `a₂ ≠ 0`, of `C_{s,j}` is in the corner normal form
of type `01`. -/
theorem p1tc1_CPt_nf (hσ : P1gcSig D.CC) (s : Fin 3) (j : Fin nC) {a₂ : ℂ} (h₂ : a₂ ≠ 0)
    (ha : ‖a₂‖ < p1invRa D.CC) (h2 : ‖a₂‖ < 1 / 2)
    {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad D.CC p1inuFamT) (hz : ‖p1invZC D.CC w‖ < D.rC s j) :
    P1ClsC01NF ((p1g2Psi D (.C s j)).obj (p1invCPt hσ s j ha hw hz)).1 s a₂ h₂ h2
      (p1intQ (D.κC s j) (p1inuPT w)) := by
  set y := p1invCPt hσ s j ha hw hz with hy
  have hη : ntocEta D.CC (p1cuPt y.down).1.2 = p1invζC w := p1invEtaC_eta D.CC hσ hw
  have h₁ : (p1cuPt y.down).1.1.1 = 0 := rfl
  have h₂' : (p1cuPt y.down).1.1.2 ≠ 0 := h₂
  have e01 := p1CObj_of_01 (D.hRC s j) isCutoff_stdCutoff (p1cuPt y.down) h₁ h₂'
  have hu : p1CMap01 D.CC.L (D.κC s j) stdCutoff a₂ (ntocEta D.CC (p1cuPt y.down).1.2) =
      p1NCentreU (p1intQ (D.κC s j) (p1inuPT w)) := by
    rw [hη, p1inv_map01 D.CC D.hL (D.κC s j) hw]
  obtain ⟨hst, e⟩ := p1cls_forget_congr (p1cdLab (p1cdTau s)) e01
    (p1CObj_forget (D.hRC s j) isCutoff_stdCutoff (p1cuPt y.down) (p1cdTau s))
  have e' : ((p1g2Psi D (.C s j)).obj y).1 = _ := e
  rw [e']
  exact ⟨NodalSurface.Iso.refl _, fun x => (congrFun hu x).symm⟩

/-- **Every corner chart `C_{2,j'}` meets a chart at `D₁₂₃` over `a = 0`**, for families whose
charts at `D₁₂₃` reach the cross-ratios of `p1invK`. -/
theorem p1tc1_overlap_of (hσ : P1gcSig D.CC) (hcov : P1InuTCov D (p1invK D.CC)) (j' : Fin nC) :
    ∃ (j : Fin nT) (q₀ : (p1g2Psi D (.T j)).O) (q₀' : (p1g2Psi D (.C 2 j')).O),
      Nonempty (StableMap.Iso ((p1g2Psi D (.T j)).obj q₀).1 ((p1g2Psi D (.C 2 j')).obj q₀').1) ∧
      p1g2A D j q₀ = 0 ∧ q₀'.down.1.1.1 = 0 ∧ q₀'.down.1.1.2 ≠ 0 := by
  obtain ⟨a₂, h₂, ha, hK⟩ := p1tc1_kap_bd D.CC
  have h2 : ‖a₂‖ < 1 / 2 := ha.trans_le (p1invRa_le_half _)
  have hw : ‖(0 : Fin 4 → ℝ)‖ < mmRad D.CC p1inuFamT := by rw [norm_zero]; exact mmRad_pos _ _
  have hz : ‖p1invZC D.CC 0‖ < D.rC 2 j' := by
    rw [p1invZC_zero, norm_zero]; exact (D.hRC 2 j').pos
  obtain ⟨j, hκ, hw', hz', e2⟩ :=
    hcov (p1Pt (p1intQ (D.κC 2 j') (p1inuPT 0)) 2) _ hK
  have hT := p1tc1_TPt_nf j hκ hw' hz'
  have hC := p1cls_C01_T (D.hΛT j hκ) (p1tc1_CPt_nf hσ 2 j' h₂ ha h2 hw hz)
  refine ⟨j, p1inuTPt j hκ hw' hz', p1invCPt hσ 2 j' ha hw hz, p1cls_iso_T hT hC ?_, rfl, rfl, h₂⟩
  rw [p1intQ_pt, p1inuPT_pt2]
  exact e2

end Zero

/-- **On every covering family the corner charts `C_{2,j'}` meet the charts at `D₁₂₃` over
`a = 0`.** -/
theorem p1tc1_overlap (F : P1FinFam) (j' : Fin F.nC) :
    ∃ (j : Fin F.nT) (q₀ : (p1g2Psi F.D (.T j)).O) (q₀' : (p1g2Psi F.D (.C 2 j')).O),
      q₀ ∈ p1nstV (p1g2Psi F.D (.T j)) (p1g2Psi F.D (.C 2 j')) ∧
      q₀' ∈ p1nstV (p1g2Psi F.D (.C 2 j')) (p1g2Psi F.D (.T j)) ∧
      p1g2A F.D j q₀ = 0 ∧ q₀'.down.1.1.1 = 0 ∧ q₀'.down.1.1.2 ≠ 0 := by
  have hσ : P1gcSig F.D.CC := p1fin_sig F
  obtain ⟨j, q₀, q₀', ⟨g⟩, h⟩ := p1tc1_overlap_of hσ F.tcovV j'
  exact ⟨j, q₀, q₀', ⟨q₀', ⟨g⟩⟩, ⟨q₀, ⟨g.symm⟩⟩, h⟩

/-- **Joint witness for the hypotheses of `p1tc1_transition_TC`, `p1tc1_transition_CT`**: below all
sizes there is a covering family with the conditions `P1tc1RadD`, the bounds of the radii, and
overlap points of a chart at `D₁₂₃` and a corner chart with `a = 0`, `a₁ = 0`, `a₂ ≠ 0`. -/
theorem p1tc1_joint_witness (ρ : P1faSize) : ∃ F : P1FinFam, P1faFit ρ F ∧
    (∃ R R' : p1Conf3 → ℝ, P1tc1RadD F.D R R' ∧ (∀ j, F.D.rT j ≤ R (F.D.cT j)) ∧
      ∀ s j, F.D.rC s j ≤ R' (F.D.κC s j)) ∧
    ∃ (j : Fin F.nT) (j' : Fin F.nC) (q₀ : (p1g2Psi F.D (.T j)).O)
      (q₀' : (p1g2Psi F.D (.C 2 j')).O),
      q₀ ∈ p1nstV (p1g2Psi F.D (.T j)) (p1g2Psi F.D (.C 2 j')) ∧
      q₀' ∈ p1nstV (p1g2Psi F.D (.C 2 j')) (p1g2Psi F.D (.T j)) ∧
      p1g2A F.D j q₀ = 0 ∧ q₀'.down.1.1.1 = 0 ∧ q₀'.down.1.1.2 ≠ 0 := by
  obtain ⟨F, hF, hR, -⟩ := p1tc1_exists_fam ρ
  obtain ⟨j', -⟩ := F.ccov 2 (pt 0)
  obtain ⟨j, q₀, q₀', h⟩ := p1tc1_overlap F j'
  exact ⟨F, hF, hR, j, j', q₀, q₀', h⟩

end GWMemoir
