import GWMemoir.P1BunT41

/-!
# The ambient fibre maps of the charts at three marked points on the ghost

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8, Lemma 3.17
(pp. 72–74) and §4 (pp. 101–121): over the overlap of a chart `T_j` with the smooth chart the fibre
map is `NA` of `GWMemoir.P1BunT37` for `Θ_T(a, κ)`, and it carries the filled section of `T_j` to
the section of the smooth chart.

* `p1bv_base_T`: the base data at the points of the overlap;
* `P1BvKT`, `P1BvKTi`: an operator represents the fibre map `NA`, its inverse `NB`;
  `p1bvKT_unique`;
* **`p1bv_exists_HT`**: ambient fibre maps `P1Bt5Amb` for `T_j` which represent `NA` and `NB`;
* **`p1bv_HT_sec`**: they carry the section to the section, for `rT j ≤ p1bwTRad`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Asm

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC}

local notation "ΦT" => p1bcTFam D.CT
local notation "FS" => s2FibSc jStd D.hAs D.δs D.h0s D.hmonos
local notation "VT" => ℂ × (Fin sphTree2.k → ℂ)

/-! ## 1. The base data and the represented maps -/

/-- `P1BvtBase` at the points of the overlap of `T_j` and `Ψ_sm`. -/
theorem p1bv_base_T (j : Fin nT) {x : (p1g2Psi D (.T j)).O} (hx : x ∈ p1g2V D (.T j)) :
    P1BvtBase (x.down.1.1.2 p1nbJ)
      (p1bvThT (D.lT j) (x.down.1.1.2 p1nbJ) (D.κT j + x.down.1.1.1)) (ntKEta D.CT x.down.1.2)
      (p1bu1Aut (D.cT j) (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D .sm) x).1)
      (p1H0Sec D.hAs D.δs D.h0s D.hmonos (p1ssXi D.hAs D.δs D.h0s D.hmonos
        (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D .sm) x)).1) :=
  p1bvT_base (hT := p1g2Sub D (.T j)) (haut := p1g2_haut D) D.rSm_pos D.rSm_le
    (p1g2Sub D .sm) (p1bv_rSm_le D) hx

/-- **`L` represents the fibre map `NA` at `u`**: at the point `x` of the overlap over `u`, `L`
maps the representatives of an anti-linear form `F` along `(id, e₂)` to those of `NA F`. -/
def P1BvKT (j : Fin nT) (u : (parDom VT (ntEuSc D.CT)) 0) (L : (ΦT).X 0 →L[ℝ] (FS) 0) : Prop :=
  ∀ (x : (p1g2Psi D (.T j)).O) (hx : x ∈ p1g2V D (.T j)), x.down.1 = u →
    ∀ (F : Form E2 twoSpheres) (w : (ntFib D.CT) 0),
      IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
      IsFormRep (A := D.CT.ntAtlas) (δ := D.CT.δ) (h0 := D.CT.h0) (hmono := D.CT.hmono)
        (F : Form E2 sphTree2.X) w.1 →
      IsFormRep (A := D.As) (δ := D.δs) (h0 := D.h0s) (hmono := D.hmonos)
        (p1bvtNA (p1bv_base_T j hx) F) (L w).1

/-- **`M` represents the inverse fibre map `NB` at `u`**: `M` maps the representatives of an
anti-linear form `ϖ` along the identity to those of `NB ϖ`. -/
def P1BvKTi (j : Fin nT) (u : (parDom VT (ntEuSc D.CT)) 0) (M : (FS) 0 →L[ℝ] (ΦT).X 0) : Prop :=
  ∀ (x : (p1g2Psi D (.T j)).O) (hx : x ∈ p1g2V D (.T j)), x.down.1 = u →
    ∀ (ϖ : Form E2 sphere3) (w : (FS) 0), IsAntiOff jStd sphere3 ncMU ϖ →
      IsFormRep (A := D.As) (δ := D.δs) (h0 := D.h0s) (hmono := D.hmonos) ϖ w.1 →
      IsFormRep (A := D.CT.ntAtlas) (δ := D.CT.δ) (h0 := D.CT.h0) (hmono := D.CT.hmono)
        (p1bvtNB (p1bv_base_T j hx) ϖ : Form E2 sphTree2.X) ((M w : (ntFib D.CT) 0)).1

/-- **At most one operator represents the fibre map** at a point of the overlap. -/
lemma p1bvKT_unique {j : Fin nT} {x : (p1g2Psi D (.T j)).O} (hx : x ∈ p1g2V D (.T j))
    {L L' : (ΦT).X 0 →L[ℝ] (FS) 0} (h : P1BvKT j x.down.1 L) (h' : P1BvKT j x.down.1 L') :
    L = L' := by
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨F, hF, hr⟩ := p1bz9_ex_form (w : (ntFib D.CT) 0).2
  exact Subtype.ext ((h x hx rfl F w hF hr).unique (h' x hx rfl F w hF hr))

/-- The point `(a, η)` of a point of `T_j`: `‖a‖ < a₁`, `π_a η = η`, `‖η‖ < rT j`. -/
lemma p1bv_mem_T {j : Fin nT} (x : (p1g2Psi D (.T j)).O) : ‖x.down.1.1.2‖ < ntSpA1 D.CT ∧
    ntProj D.CT isCutoff_stdCutoff x.down.1.1.2 x.down.1.2 = x.down.1.2 ∧
      ‖x.down.1.2‖ < D.rT j := by
  obtain ⟨⟨-, hO, -⟩, -⟩ := x.down.2
  exact (ntO_mem_iff D.CT isCutoff_stdCutoff).1 hO

/-- The projection of the family at a point of `T_j` is `ρ_a`. -/
lemma p1bv_P_T {j : Fin nT} (x : (p1g2Psi D (.T j)).O) :
    (ΦT).P x.down.1.1 = p1b3Rho D.CT (fun _ => x.down.1.1.2 p1nbJ) := by
  have hae : (fun _ => x.down.1.1.2 p1nbJ : Fin sphTree2.k → ℂ) = x.down.1.1.2 :=
    funext fun k => by rw [p1nb_fin_eq k]
  rw [hae]
  exact p1bcFam_P ℂ (p1b3Fam D.CT) (ntSpA1_pos D.CT) (p1bc_ntSpA1_lt_ntA0 D.CT) one_pos
    (p1bv_mem_T x).1.le

/-! ## 2. The ambient fibre maps -/

/-- **The ambient fibre maps of `T_j`** over its overlap with the smooth chart, representing the
fibre map `NA`, and its inverse `NB`, at every point. -/
theorem p1bv_exists_HT (j : Fin nT) :
    ∃ H : P1Bt5Amb (p1t1O D.CT isCutoff_stdCutoff (D.ΛT j) (D.κT j) (D.rT j) (D.ρT j)) (ΦT) (FS)
        (p1g2V D (.T j)),
      ∀ x ∈ p1g2V D (.T j), P1BvKT j x.down.1 (H.A x.down.1) ∧
        P1BvKTi j x.down.1 (H.B x.down.1) := by
  have hSo : IsOpen (p1g2V D (.T j)) := (p1g2_chartTo_T D j).choose_spec.isOpen
  refine Exists.elim (p1bu1_exists_amb (Φ := ΦT) (F := FS)
    (p1t1_isScRetract D.CT isCutoff_stdCutoff (D.hΛo j) (D.κT j) (D.rT j) (D.ρT j)) hSo
    (fun u L => P1BvKT j u L ∧ ∃ M : (FS) 0 →L[ℝ] (ΦT).X 0, P1BvKTi j u M ∧
      ∀ ζ, (ΦT).P u.1 0 ζ = ζ → M (L ζ) = ζ)
    (fun x hx L L' h h' => p1bvKT_unique hx h.1 h'.1) fun x₀ hx₀ => ?_) fun H hH => ?_
  rotate_left
  · refine ⟨H, fun x hx => ⟨(hH x hx).1, ?_⟩⟩
    obtain ⟨-, M, hM, hML⟩ := hH x hx
    have e : H.B x.down.1 = M := ContinuousLinearMap.ext fun w => by
      have h := hML (H.B x.down.1 w) (H.hBK x.down.1 x.down.2 w)
      rw [H.hAB x hx w] at h
      exact h.symm
    rw [e]; exact hM
  obtain ⟨G, hGo, hx₀G, m, hm, hmq⟩ := p1bvT_exists_amb (hT := p1g2Sub D (.T j))
    (haut := p1g2_haut D) D.rSm_pos D.rSm_le (p1g2Sub D .sm) hx₀
  have hlam := fun {x : (p1g2Psi D (.T j)).O} (hx : x ∈ p1g2V D (.T j)) =>
    p1bvT_lam (hT := p1g2Sub D (.T j)) (haut := p1g2_haut D) D.rSm_pos D.rSm_le
      (p1g2Sub D .sm) hx
  obtain ⟨m1, m2⟩ := hmq x₀ hx₀ hx₀G
  obtain ⟨k1, k2, k3, k4⟩ := hlam hx₀
  have hspec := fun x : (p1g2Psi D (.T j)).O => p1H0Sec_spec D.hAs D.δs D.h0s D.hmonos
    (p1ssXi D.hAs D.δs D.h0s D.hmonos (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D .sm) x)).1
  have H₀ := p1bv_base_T j hx₀
  have ha₀ : x₀.down.1.1.2 p1nbJ ∈ t4kΛ := H₀.ha
  obtain ⟨O⟩ := p1bvT_exists_ops D.CT D.As D.δs D.h0s D.hmonos (D.lT j) (D.κT j) p1bwT_hs0 ha₀
    (p1tuLam (D.hΛT j) (p1t1In x₀.down))
  have H₀' : P1BvtBase ((p1bvPT (D.lT j) (D.κT j) (D.cT j)).a ((m x₀.down.1).1 : Fin 10 → ℝ))
      ((p1bvPT (D.lT j) (D.κT j) (D.cT j)).Θ ((m x₀.down.1).1 : Fin 10 → ℝ))
      (ntKEta D.CT x₀.down.1.2)
      ((p1bvPT (D.lT j) (D.κT j) (D.cT j)).N ((m x₀.down.1).1 : Fin 10 → ℝ))
      (p1H0Sec D.hAs D.δs D.h0s D.hmonos (p1ssXi D.hAs D.δs D.h0s D.hmonos
        (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D .sm) x₀)).1) := by
    rw [m1, k2, k3, k4]; exact H₀
  obtain ⟨G', hG'o, hxG', hG'G, A, Bm, hA, hB, hall'⟩ := p1bvt_local D.CT D.hAs D.δs D.h0s D.hmonos
    (p1bvPT (D.lT j) (D.κT j) (D.cT j)) D.GS p1bwT_hs0 hGo hx₀G hm (hspec x₀).1
    (by rw [m2]; exact (hspec x₀).2)
    (by
      rw [m1]
      intro h
      apply ha₀.1
      rw [← k2, h]
      change (p1tsEnc.symm 0).1.1 = 0
      rw [map_zero]; rfl)
    (by
      rw [m1]
      filter_upwards [(isOpen_p1tsLamU (D.lT j) (D.κT j) (D.cT j)).mem_nhds k1] with l hl
      exact p1bvPT_smAt hl)
    O H₀'
    (fun i p hp => by
      have hsm := s2_small_of_norm_lt jStd (hspec x₀).1 (hspec x₀).2
        ((p1ss_xi_lt (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D .sm) x₀)).trans_le (p1bv_rSm_le D))
        i p (closedDisc_sub_KP hp)
      exact s2BlkEps_spec jStd D.As i p (closedDisc_sub_KP hp) _
        (hsm.trans (by linarith [s2BlkEps_pos jStd D.As])))
  obtain ⟨Dl, hDA, hDB⟩ := p1bv_loc (Φ := ΦT) (F := FS) hA hB
  refine ⟨G', hG'o, hxG', Dl, fun y hy hyG => ?_⟩
  obtain ⟨n1, n2⟩ := hmq y hy (hG'G hyG)
  obtain ⟨-, e2, e3, e4⟩ := hlam hy
  have hall := hall' y.down.1 hyG _ _ _ (by rw [n1]; exact e2) (by rw [n1]; exact e3)
    (by rw [n1]; exact e4) ((norm_le_pi_norm _ p1nbJ).trans_lt (p1bv_mem_T y).1) (hspec y).1
    (by rw [n2]; exact (hspec y).2) (p1bv_base_T j hy)
  have hP := p1bv_P_T y
  rw [hDA, hDB]
  refine ⟨⟨fun x hx hxy F w hF hw => ?_, Bm y.down.1, fun x hx hxy ϖ w hϖ hw => ?_,
    fun ζ hζ => ?_⟩, fun w => ?_, fun ζ hζ => ?_, hall.2.2.2.2⟩
  · obtain rfl : x = y := ULift.ext _ _ (Subtype.ext hxy)
    exact hall.1 F w hF hw
  · obtain rfl : x = y := ULift.ext _ _ (Subtype.ext hxy)
    exact hall.2.1 ϖ w hϖ hw
  · rw [hP] at hζ; exact hall.2.2.2.1 ζ hζ
  · rw [hP]; exact hall.2.2.1 w
  · rw [hP] at hζ; exact hall.2.2.2.1 ζ hζ

/-! ## 3. The section -/

/-- `B(∂̄ G)` is anti-linear along `(id, e₂)` when `NA (B(∂̄ G))` is anti-linear along the
identity. -/
lemma p1bvt_secForm_anti {a : ℂ} {Θ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞}
    {η : Section E2 twoSpheres} {N : HolAutS2} {ξ : Section E2 sphere3}
    (H : P1BvtBase a Θ η N ξ)
    (h : IsAntiOff jStd sphere3 ncMU (p1bvtNA H (p1bvF H.ha η H.hU))) :
    IsAntiOff jStd sphTree2.X ntCentre2.fold (p1bvF H.ha η H.hU : Form E2 sphTree2.X) := by
  have h1 := p1bvtNB_anti (π := (⟨fun _ => a, fun _ => Θ, fun _ => N⟩ : P1BvtPar 0)) (l := 0) H h
  have hB : p1bvtNB H (p1bvtNA H (p1bvF H.ha η H.hU)) = p1bvF H.ha η H.hU := by
    rw [p1bvt_NBA, ← P1Bu1Tr.BH _ H.ha]
    exact congrArg (p1bu1TrN H.ha η H.hU).B ((p1bu1TrN H.ha η H.hU).HB H.ha _)
  exact (congrArg (fun F : Form E2 twoSpheres =>
    IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X)) hB).mp h1

/-- **The ambient fibre maps of `T_j` carry the section**: for `rT j ≤ p1bwTRad TF` the filled
section is carried to the section of the smooth chart. -/
theorem p1bv_HT_sec (TF : P1GBTFit D) (In : P1G2TransIn D)
    (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (j : Fin nT) (hrT : D.rT j ≤ p1bwTRad TF)
    {x : (p1gbΨ D In h322 (.T j)).O} (hx : x ∈ p1g2V D (.T j))
    {L : (ΦT).X 0 →L[ℝ] (FS) 0} (hL : P1BvKT j x.down.1 L) :
    L (p1bcTG D.CT ntNodeDiscs_centre2 (fun _ => ntcE D.CT) x.down.1) =
      ((p1gbGsm D In h322 (p1bt3Tau (.T j) x)).1).down := by
  have H := p1bv_base_T j hx
  have hm := p1bwT_mem In h322 j x
  have HZ := (p1bzRad_spec D.CT TF.hL p1bwT_hs0 (hm.2.2.trans_le hrT)).1
  have hlen : 8 < glLength (x.down.1.1.2 p1nbJ) :=
    p1bv_len (p := parPr ℂ (Fin sphTree2.k → ℂ) (ntEuSc D.CT) 0 x.down.1) hm.1 H.ha.1
  have hG := fun z => p1bz5_gl_mdifferentiableAt isCutoff_stdCutoff
    (p1bv_reg D.CT ntNodeDiscs_centre2 TF.hL HZ).regD (a := x.down.1.1.2 p1nbJ)
    (by linarith) z
  have hF := p1bvF_sec H.ha (ntKEta D.CT x.down.1.2) H.hU hG
  have hr := p1bvF_isFormRep TF.hL p1bwT_hs0 (p1bcT_capBall TF) (p1bwT_pp TF In h322 j x)
    hm.1 hm.2.1 HZ H.ha
  have hsm := p1bv_isFormRep_sm In h322 (p1bt3Tau (.T j) x)
  have e := p1bvtNA_sec H hG hF
  have ha' : IsAntiOff jStd sphere3 ncMU (p1bvtNA H
      (p1bvF H.ha (ntKEta D.CT x.down.1.2) H.hU)) := by
    rw [e]
    refine s2Fu_isAntiOff_of_small jStd D.As _ fun i p hp => ?_
    have hsp := p1H0Sec_spec D.hAs D.δs D.h0s D.hmonos
      (p1ssXi D.hAs D.δs D.h0s D.hmonos (p1bt3Tau (In := In) (h322 := h322) (.T j) x)).1
    exact (s2_small_of_norm_lt jStd hsp.1 hsp.2
      ((p1ss_xi_lt (p1bt3Tau (In := In) (h322 := h322) (.T j) x)).trans_le
        (p1bv_rSm_le D)) i p hp).trans (by linarith [s2BlkEps_pos jStd D.As])
  have hanti := p1bvt_secForm_anti H ha'
  have h := hL x hx rfl _ (p1bcTG D.CT ntNodeDiscs_centre2 (fun _ => ntcE D.CT) x.down.1) hanti hr
  rw [e] at h
  exact Subtype.ext (h.unique hsm)

end Asm

end GWMemoir
