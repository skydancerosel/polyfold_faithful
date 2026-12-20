import GWMemoir.P1Inp23

/-!
# The points `x_w(a)` of a ghost-bubble chart are zeros, with the marked values of `M_c ∘ g_w`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the charts at a ghost
bubble), Proposition 3.12, Lemmas 3.14–3.17 (target composition by Möbius maps), for
Theorem 1.12 (three marked points, degree 1: compactness).

At the point `x_w(a) = (a, π_a V(w, a))` of `N_{s,j}` (`GWMemoir.p1inxX`) the map of the chart
object is `M_c ∘ g_w ∘ Ψ_a⁻¹ = M_{c'} ∘ Ψ_a⁻¹`, `c' = M_c(P(w))` (`GWMemoir.p1intQ`), for `a ≠ 0`
(`GWMemoir.p1inx_gl_X`), and `M_c ∘ g_w ∘ u₀` for `a = 0` (`GWMemoir.p1int_zero_obj`); in both
cases it is holomorphic, so the point is a zero of the section of the family
(`P1GBNodal.hz0`).  On the discs of the atlas the splicing projection does not change the
section, and there it reads `g_w` at `e₀` and the values `g_w(χ⁻¹ c(a))`, `g_w(χ⁻¹(-i c(a)))`
on the ghost sphere: the marked values of the object are those of `M_{c'}` at `e₀`,
`χ⁻¹ c(a)`, `χ⁻¹(-i c(a))` (`p1inx_ev`).

## Main results

* `p1inx_eventually_Ucc`: near `(w₀, 0)`, `g_w` maps the points with `|χ| ≤ |c(a)|` into
  `p1inxU`;
* **`p1inx_ev`**: the marked values of the chart evaluation at `x_w(a)`;
* **`p1inx_N_zero`**: near `(w₀, 0)` the object of `x_w(a)` in `N_{s,j}` is a zero with marked
  values `M_{c'}(e₀)`, `M_{c'}(χ⁻¹ c(a))`, `M_{c'}(χ⁻¹(-i c(a)))` in the order `p1cptNP s`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

/-! ## 1. The region along the points of small `χ` -/

/-- **Near `(w₀, 0)`, `g_w` maps the points `y ≠ -e₂` with `|χ(y)| ≤ |c(a)|` into `p1inxU`**,
when `g_{w₀}(e₂) ∈ p1inxU`. -/
theorem p1inx_eventually_Ucc {w₀ : Fin 4 → ℝ} (hU : p1Mob (p1intP w₀) (pt 2) ∈ p1inxU) :
    ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), ∀ y : S2, y ≠ -pt 2 →
      ‖nodeU_chart y‖ ≤ ‖nodeDef212_cc p.2‖ → p1Mob (p1intP p.1) y ∈ p1inxU := by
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
  have ha : ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), ‖nodeDef212_cc (p : (Fin 4 → ℝ) × ℂ).2‖ < ε / 2 :=
    (continuous_norm.comp (nodeDef212_continuous_cc.comp continuous_snd)).continuousAt
      |>.eventually_lt continuousAt_const
      (by simp only [Function.comp_apply, nodeDef212_cc_zero, norm_zero]; positivity)
  filter_upwards [hw, ha] with p hp1 hp2 y hy hle
  have hz : dist ((p.1, nodeU_chart y) : (Fin 4 → ℝ) × ℂ) (w₀, 0) < ε := by
    rw [Prod.dist_eq, dist_zero_right]
    exact max_lt (by linarith) (by linarith)
  have h := hball hz
  change p1intFam.g (p.1, nodeU_chart.symm (nodeU_chart y)) ∈ p1inxU at h
  rw [p1inw_chi_symm_chi hy, p1intFam_g] at h
  exact h

lemma p1inx_norm_chi_cc (b : ℂ) : ‖nodeU_chart (nodeU_chart.symm b)‖ = ‖b‖ := by
  rw [nodeSa_chi_chi_symm]

/-! ## 2. The marked values -/

section Ev

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D) {m₁ : ℝ}
  (hR : EtaGRad D.A m₁)

/-- **The marked values of the chart evaluation at `x_w(a)`**: for `‖w‖ < mmRad`, `|a| < 1/2`
and `g_w` mapping the points with `|χ| ≤ |c(a)|` into `p1inxU`, the values of
`M_c ∘ exp_{u₀}(η_{x_w(a)})` at the main label and the two ghost labels are `M_c(g_w(e₀))`,
`M_c(g_w(χ⁻¹ c(a)))`, `M_c(g_w(χ⁻¹(-i c(a))))`. -/
theorem p1inx_ev (s : Fin 3) (c : p1Conf3) {p : (Fin 4 → ℝ) × ℂ}
    (hw : ‖p.1‖ < mmRad NF.C p1intFam) (ha : ‖p.2‖ < 1 / 2)
    (hU : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ ‖nodeDef212_cc p.2‖ →
      p1Mob (p1intP p.1) y ∈ p1inxU) :
    p1nfEv D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s c (p1inxX NF hR p).2 (p1NMain s) =
        p1Mob c (p1Mob (p1intP p.1) (pt 0)) ∧
      p1nfEv D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s c (p1inxX NF hR p).2 (p1NGhost s 0) =
        p1Mob c (p1Mob (p1intP p.1) (nodeU_chart.symm (nodeDef212_cc p.2))) ∧
      p1nfEv D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s c (p1inxX NF hR p).2 (p1NGhost s 1) =
        p1Mob c (p1Mob (p1intP p.1) (nodeU_chart.symm (-Complex.I * nodeDef212_cc p.2))) := by
  set cc := nodeDef212_cc p.2 with hccdef
  set g := p1Mob (p1intP p.1) with hg
  have hcc := p1cpt_norm_cc_lt ha
  have h1 : ‖cc‖ ≤ 1 := by linarith
  have hm := ntM_ge (m₁ := m₁) h1
  have h2 := hR.two_le
  have hs0 : ∀ j, 0 ≤ D.A.s0 j := fun j => by rw [D.h1 j]; norm_num
  set η := p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (p1inxX NF hR p).2 with hη
  have hdisc : ∀ {x : twoSpheres.S} {y : S2}, (x = Sum.inl y ∨ x = Sum.inr y) →
      ‖nodeU_chart y‖ = 1 → η x = (p1intζ p.1 + etaG stdCutoff p1inxPhi m₁ cc p.1) x := by
    intro x y hx hy
    obtain ⟨i, hi⟩ := p1ce_inDisc D.hA hs0 hx hy
    rw [hη]
    change p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (p1NProj D.hA D.CT.δ D.CT.h0 D.CT.hmono
      D.hDN D.hG D.hσ isCutoff_stdCutoff p.2 (p1inxV NF hR p)) x = _
    rw [p1ce_eta_proj_disc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ isCutoff_stdCutoff
      p.2 _ i hi, p1inxV_eta NF hR hw h1]
  have hcw : etaCw stdCutoff (ntM m₁ cc) 1 = 1 :=
    etaCw_eq_one isCutoff_stdCutoff (by rw [norm_one, Real.log_one, zero_div]; linarith)
  have hcw' : etaCw stdCutoff (ntM m₁ cc) (-Complex.I) = 1 :=
    etaCw_eq_one isCutoff_stdCutoff
      (by rw [norm_neg, Complex.norm_I, Real.log_one, zero_div]; linarith)
  have hne0 : (pt 0 : S2) ≠ pt 2 := fun h => absurd (pt_injective h) (by decide)
  have hne1 : (pt 1 : S2) ≠ pt 2 := fun h => absurd (pt_injective h) (by decide)
  have hU2 : g (pt 2) ∈ p1inxU :=
    hU (pt 2) (pt_ne_neg 2) (by rw [p1ce_chi_pt2, norm_zero]; exact norm_nonneg _)
  have hΦ0 := p1inxPhi_zero hU2
  have hval : ∀ (q : S2) (b : ℂ), q ≠ pt 2 → ‖nodeU_chart q‖ = 1 → cc * sig q = b →
      etaCw stdCutoff (ntM m₁ cc) (sig q) = 1 → ‖b‖ = ‖cc‖ →
      p1NLoc.ex ⟨pt 2, η (Sum.inr q)⟩ = g (nodeU_chart.symm b) := by
    intro q b hq hq1 hb hcut hbn
    have hgb : g (nodeU_chart.symm b) ∈ p1inxU :=
      hU _ (nodeSa_chi_symm_ne b) (by rw [p1inx_norm_chi_cc, hbn])
    have e : η (Sum.inr q) = extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (g (nodeU_chart.symm b)) := by
      rw [hdisc (Or.inr rfl) hq1]
      change p1intζ p.1 (Sum.inr q) + etaGv stdCutoff p1inxPhi m₁ cc p.1 q = _
      rw [p1inx_zeta_inr hU2, etaGv_of_ne hq, hcut, one_smul, hb, hΦ0, add_sub_cancel]
      change p1inxPhiT (p1intFam.g (p.1, nodeU_chart.symm b)) = _
      rw [p1intFam_g]
      exact (p1inxU_ex hgb).1
    rw [e]
    exact (p1inxU_ex hgb).2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [p1nfEv_main]
    change p1Mob c (p1NLoc.ex ⟨pt 0, η (Sum.inl (pt 0))⟩) = _
    rw [hdisc (Or.inl rfl) p1ce_norm_chi_pt0]
    have e : (p1intζ p.1 + etaG stdCutoff p1inxPhi m₁ cc p.1) (Sum.inl (pt 0)) =
        p1intζ p.1 (Sum.inl (pt 0)) := add_zero _
    rw [e]
    exact congrArg (p1Mob c) (p1intζ_ex NF.C hw (Sum.inl (pt 0)))
  · rw [p1nfEv_ghost0]
    change p1Mob c (p1NLoc.ex ⟨pt 2, η (Sum.inr (pt 0))⟩) = _
    rw [hval (pt 0) cc hne0 p1ce_norm_chi_pt0 (by rw [nodeSa_sig_pt0, mul_one])
      (by rw [nodeSa_sig_pt0]; exact hcw) rfl]
  · rw [p1nfEv_ghost1]
    change p1Mob c (p1NLoc.ex ⟨pt 2, η (Sum.inr (pt 1))⟩) = _
    rw [hval (pt 1) (-Complex.I * cc) hne1 p1ce_norm_chi_pt1
      (by rw [nodeSa_sig_pt1, mul_comm]) (by rw [nodeSa_sig_pt1]; exact hcw')
      (by rw [norm_mul, norm_neg, Complex.norm_I, one_mul])]

end Ev

/-! ## 3. The zeros -/

section Zero

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)
  (NF : P1GBNFit D) {m₁ : ℝ} (hR : EtaGRad D.A m₁)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)

/-- **The point `x_w(a)` of `N_{s,j}`.** -/
def p1inxPt (s : Fin 3) (j : Fin nN) {p : (Fin 4 → ℝ) × ℂ}
    (hX : p1inxX NF hR p ∈ p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff (D.rN s j)) : (p1g2Psi D (.N s j)).O :=
  ULift.up ⟨p1inxX NF hR p, hX⟩

/-- **Near `(w₀, 0)` the object of `x_w(a)` in `N_{s,j}` is a zero**, with the marked values
`M_{c'}(e₀)`, `M_{c'}(χ⁻¹ c(a))`, `M_{c'}(χ⁻¹(-i c(a)))`, `c' = M_c(P(w))`, in the order
`p1cptNP s`, when `‖w₀‖ < mmRad`, `‖ζ_{w₀}‖ < r_{s,j}` and `g_{w₀}(e₂) ∈ p1inxU`. -/
theorem p1inx_N_zero (s : Fin 3) (j : Fin nN) {w₀ : Fin 4 → ℝ}
    (hw₀ : ‖w₀‖ < mmRad NF.C p1intFam) (hr : ‖p1intZ NF.C w₀‖ < D.rN s j)
    (hU : p1Mob (p1intP w₀) (pt 2) ∈ p1inxU) :
    ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), ∃ hX : p1inxX NF hR p ∈ p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN
        D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff (D.rN s j),
      (⟨ULift.up (.N s j), p1inxPt D NF hR s j hX⟩ : (SA).Obj) ∈ ZS ∧
      p1cptNP s (EVc ⟨ULift.up (.N s j), p1inxPt D NF hR s j hX⟩) =
        (p1Mob (p1intQ (D.cN s j) (p1intP p.1)) (pt 0),
          p1Mob (p1intQ (D.cN s j) (p1intP p.1)) (nodeU_chart.symm (nodeDef212_cc p.2)),
          p1Mob (p1intQ (D.cN s j) (p1intP p.1))
            (nodeU_chart.symm (-Complex.I * nodeDef212_cc p.2))) := by
  filter_upwards [p1inx_gl_X NF hR hw₀ hr (D.hRN s j).glu hU, p1inx_eventually_Ucc hU]
    with p hp hUc
  obtain ⟨hO, hw, ha, hgl⟩ := hp
  refine ⟨hO, ?_, ?_⟩
  · by_cases ha0 : p.2 = 0
    · obtain ⟨w, a⟩ := p
      change a = 0 at ha0
      subst ha0
      have hη : p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN
          (p1inxPt D NF hR s j hO).down.1.2 = p1intζ w := by
        change p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (p1inxX NF hR (w, 0)).2 = _
        rw [p1inxX_zero, p1inxZ_eta NF hw]
      exact (p1int_zero_obj D In h322 N hT k' δ' NF s j hw _ rfl hη).1
    · have ha' : ‖p.2‖ < 1 / 2 := ha
      have hdb : ((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj
          (p1inxPt D NF hR s j hO))).dbar jStd = 0 := by
        change (p1nfObj s (D.hRN s j) (p1inxPt D NF hR s j hO).down).dbar jStd = 0
        rw [p1nfObj_of_ne s (D.hRN s j) _ ha0]
        change (p1NDomSa s p.2 ha0 ha').dbar jStd (p1NMapSa p1NLoc (D.cN s j) stdCutoff p.2
          (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (p1inxX NF hR p).2)) = 0
        have hid := p1inw_gl_etaG isCutoff_stdCutoff hR.two_le ha0 ha'
        have hmap : p1NMapSa p1NLoc (D.cN s j) stdCutoff p.2
            (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (p1inxX NF hR p).2) =
            p1NMapSa p1NLoc (p1intQ (D.cN s j) (p1intP p.1)) stdCutoff p.2
              (etaG stdCutoff p1cePhi m₁ (nodeSa_c p.2) 0) := by
          funext z
          simp only [p1NMapSa, Function.comp_apply]
          rw [hgl ha0, hid, p1intQ_mob]
          rfl
        rw [hmap]
        exact p1inw_dbar_of_gl s _ ha0 ha' (funext hid)
      exact (p1inp_zero_iff D In h322 N hT k' δ' _).2 (N.hz0 (.N s j) (by simp) _ hdb)
  · have hv : ∀ i, (LB ⟨ULift.up (.N s j), p1inxPt D NF hR s j hO⟩).u
        ((LB ⟨ULift.up (.N s j), p1inxPt D NF hR s j hO⟩).dom.marked i) =
        p1nfEv D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s (D.cN s j) (p1inxX NF hR p).2 i :=
      fun i => p1nfObj_ev s (D.hRN s j) (p1inxPt D NF hR s j hO).down i
    have e : EVc ⟨ULift.up (.N s j), p1inxPt D NF hR s j hO⟩ =
        ((fun i => p1nfEv D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s (D.cN s j)
            (p1inxX NF hR p).2 i) 0,
          (fun i => p1nfEv D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s (D.cN s j)
            (p1inxX NF hR p).2 i) 1,
          (fun i => p1nfEv D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s (D.cN s j)
            (p1inxX NF hR p).2 i) 2) :=
      Prod.ext (hv 0) (Prod.ext (hv 1) (hv 2))
    rw [e, p1cm_NP_triple]
    obtain ⟨v0, v1, v2⟩ := p1inx_ev NF hR s (D.cN s j) hw ha hUc
    rw [v0, v1, v2, p1intQ_mob]
    rfl

end Zero

end GWMemoir
