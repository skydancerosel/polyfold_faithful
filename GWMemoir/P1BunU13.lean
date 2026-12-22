import GWMemoir.P1BunU12

/-!
# The fibre maps of a transition near two nodes: existence

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), Theorem 2.57 (p. 57), (4.18) (p. 116) and Theorem 1.12 (p. 9), for the
corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`, near a stable map on the chain `A – B – C`.

* `P1bucSrad`: the condition on the radius at a point of the chart: the sections in the three charts
  on two spheres are small, and their readings at the nodes are at most `1/4`;
* **`p1buc13_core`**: fibre maps, sc-smooth on a neighbourhood of a point over `a₁ = a₂ = 0`, for the
  form on the target given by `P1bucCond`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

section Core

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) (As : SectionAtlas (E := E2) sphere3 ncMU)

/-- **The condition on the radius.** -/
structure P1bucSrad (r : ℝ) (x : (ntEuSc C) 0) : Prop where
  r₁ : P1bx6Rad (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) As r
  r₂ : P1bx6Rad (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (p1ccD2 C) As r
  r₃ : P1bx6Rad (p1buc3_A3_std C) C.δ C.h0 C.hmono (p1bucD3 C) As r
  l₁ : ‖p1ccOA hσ 0 x‖ < r
  l₂ : ‖p1ccOB h1 0 x‖ < r
  l₃ : ‖p1bucOC h1 0 x‖ < r

/-- The readings at the nodes are small near `x`. -/
def P1bucSm (x : (ntEuSc C) 0) : Prop := ∀ᶠ y in 𝓝 x,
  P1bxSmN C.δ C.h0 C.hmono (p1csA1_isStdNeck C) (p1ccD1 C) (p1ccOA hσ 0 y) ∧
    P1bxSmN C.δ C.h0 C.hmono (p1csA2_isStdNeck C) (p1ccD2 C) (p1ccPB h1 y)

variable {As} (hAs : DiscsInCharts As)

set_option hygiene false in
local notation "QQ" => (parDom (ℂ × ℂ) (ntEuSc C)) 0
set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

variable {κ κ' : p1Conf3} {r r' : ℝ} {D : HolAutS2} {z₀ : (parDom (ℂ × ℂ) (ntEuSc C)) 0}
  {x₀' : (ntEuSc C) 0}
  {AB : ℂ × ℂ} {K1 K2 Dp Dm : ℂ × p1ccPar → ℂ} {M : ℝ} {Vw : Set p1ccPar}
  {L1 L2 Ep Em : ℂ × p1ccPar → ℂ} {M' : ℝ} {Vw' : Set p1ccPar} {N : Set (ℂ × p1ccPar)}
  {V : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0)} {w : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → ℂ × ℂ}
  {q : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → ℂ × p1ccPar}
  {X : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (ntEuSc C) 0}
  {W : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0)}

include hσ h1 hAs in
set_option maxHeartbeats 12000000 in
-- the statement has seven parts, each along sc-smooth parameters
/-- **The fibre maps near two nodes.** -/
theorem p1buc13_core (H : P1ccAmb C isCutoff_stdCutoff κ κ' r' D z₀ x₀' AB K1 K2 Dp Dm M Vw
      L1 L2 Ep Em M' Vw' N V w q X W) (hz₀ : z₀.1 = 0)
    (hr : P1bucSrad hσ h1 As r z₀.2) (hr' : P1bucSrad hσ h1 As r x₀') (hsm : P1bucSm hσ h1 z₀.2) :
    ∃ (G : Set QQ) (T : QQ → (ntFib C) 0 →L[ℝ] (ntFib C) 0), IsOpen G ∧ z₀ ∈ G ∧ G ⊆ W ∧
      P1BvFib (V := ℂ × ℂ) (W := ntEuSc C) (X := ntFib C) (Y := ntFib C) G T ∧
      ∀ z ∈ G,
        P1bucGeo (p1bxMd (p1ttCf K1 K2 Dp (q z))) (p1bxMd (p1ttCg K1 K2 Dm (q z)))
          (p1bxMd (p1ttCg L1 L2 Em (p1ccSw (q z)))) (p1bxMd (p1ttCf L1 L2 Ep (p1ccSw (q z))))
          z.1 (p1ccPrj C isCutoff_stdCutoff (q z) (X z)).1 ∧
        ∀ (F : Form E2 chain3.X) (v : (ntFib C) 0), IsAntiOff jStd chain3.X ntCentre3.fold F →
          repC F v.1 → ∃ F' : Form E2 chain3.X, repC F' (T z v).1 ∧
            P1bucCond (p1bxTg κ κ') (p1bxMd (p1ttCf K1 K2 Dp (q z)))
              (p1bxMd (p1ttCg K1 K2 Dm (q z))) (p1bxMd (p1ttCg L1 L2 Em (p1ccSw (q z))))
              (p1bxMd (p1ttCf L1 L2 Ep (p1ccSw (q z)))) z.1
              (p1ccPrj C isCutoff_stdCutoff (q z) (X z)).1 (p1byU (ntKEta C z.2))
              (p1byU (ntKEta C (p1ccPrj C isCutoff_stdCutoff (q z) (X z)).2))
              (p1bucL (ntKEta C z.2) F)
              (p1bucL (ntKEta C (p1ccPrj C isCutoff_stdCutoff (q z) (X z)).2) F') := by
  have hnd := H.loc.nd
  have hW := H.isOpen
  have hWd : IsScDomain (parDom (ℂ × ℂ) (ntEuSc C)) W := (relOpen_of_isOpen hW).isScDomain
  have huq := isScDomain_univ (parDom (ℂ × ℂ) (ntEuSc C))
  have hqs : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ScBanach.const (ℂ × p1ccPar)) W q :=
    H.loc.q_smooth.of_subset hWd H.sub
  have hq2s : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ScBanach.const (ℂ × p1ccPar)) W
      fun z => p1ccSw (q z) := p1cc_sm_comp p1ccSw_contDiff hW hqs
  have has : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ScBanach.const (ℂ × ℂ)) W
      fun z => z.1 := ((ScBanach.const (ℂ × ℂ)).prodFstOp (ntEuSc C)).isScSmooth hWd
  have hxs : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ntEuSc C) W
      fun z => z.2 := ((ScBanach.const (ℂ × ℂ)).prodSndOp (ntEuSc C)).isScSmooth hWd
  have hxs' : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ntEuSc C) W
      fun z => (p1ccPrj C isCutoff_stdCutoff (q z) (X z)).2 :=
    IsScSmooth.comp hWd huq (((ScBanach.const (ℂ × ℂ)).prodSndOp (ntEuSc C)).isScSmooth huq)
      H.smooth (mapsTo_univ _ _)
  have ops : ∀ {Y : ScBanach} (T : ScOperator (ntEuSc C) Y) {f : QQ → (ntEuSc C) 0},
      IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ntEuSc C) W f →
      IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := Y) W fun z => T 0 (f z) :=
    fun {Y} T {f} hf => IsScSmooth.comp hWd (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hf
      (mapsTo_univ _ _)
  have hx0' : (p1ccPrj C isCutoff_stdCutoff (q z₀) (X z₀)).2 = x₀' := by rw [H.zero]
  have hq0 := H.loc.q_zero
  have hN₀ := H.loc.q_mem z₀ (H.sub H.mem)
  -- the relations at the centre
  have hrel₀ := H.rel h1 H.mem
  have gB : (p1bxTg κ κ').φ (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 z₀.2)) (Sum.inr (pt 2))) ∈
      (φp).source := by
    have e := hrel₀.B (by rw [hz₀]; rfl) (by rw [hz₀]; rfl) (pt 2)
    rw [hnd.base_B hN₀ (by rw [hq0])] at e
    rw [(p1buc9_v1B hσ z₀.2 0 (w := pt 2) (by rw [p1nsHt_pt2]; norm_num)).1]
    change p1ng1Tg κ κ' (p1byU (ntKEta C z₀.2) _) ∈ _
    rw [p1buc9_U]
    refine Eq.subst (motive := fun p => p ∈ (φp).source) e ?_
    rw [← p1buc9_U]
    exact p1by_src_ghost _ (by decide) _
  have gC : (p1bxTg κ κ').φ (p1bxPre (p1ccEt2 C (p1ccPB h1 z₀.2)) (Sum.inr (pt 2))) ∈
      (φp).source := by
    have e := hrel₀.C (by rw [hz₀]; rfl) (pt 2)
    rw [hnd.base_C hN₀ (by rw [hq0, sdnl_cZ_zero, zero_mul])] at e
    change p1ng1Tg κ κ' (p1NPre p1NLoc (p1ccEt2 C (p1ccPB h1 z₀.2)) (Sum.inr (pt 2))) ∈ _
    rw [p1ccUx_PB_inr h1]
    refine Eq.subst (motive := fun p => p ∈ (φp).source) e ?_
    rw [← p1buc9_U]
    exact p1by_src_ghost _ (by decide) _
  -- the necks
  have hqc : ContinuousAt q z₀ :=
    (hqs.isSc1.isSc0.continuousOn_base).continuousAt (hW.mem_nhds H.mem)
  have c2 : ContinuousAt (fun z : QQ => z.2) z₀ := continuous_snd.continuousAt
  have small : ∀ᶠ z in 𝓝 z₀, z ∈ W ∧ ‖(q z).1‖ < 1 / 2 ∧ ‖(q z).2.1‖ < 1 / 2 := by
    have e1 : ∀ᶠ z in 𝓝 z₀, ‖(q z).1‖ < 1 / 2 := hqc.fst.norm.eventually
      (gt_mem_nhds (by change ‖(q z₀).1‖ < 1 / 2; rw [hq0, norm_zero]; norm_num))
    have e2 : ∀ᶠ z in 𝓝 z₀, ‖(q z).2.1‖ < 1 / 2 := hqc.snd.fst.norm.eventually
      (gt_mem_nhds (by change ‖(q z₀).2.1‖ < 1 / 2; rw [hq0, norm_zero]; norm_num))
    have e0 : ∀ᶠ z in 𝓝 z₀, z ∈ W := hW.mem_nhds H.mem
    exact e0.and (e1.and e2)
  obtain ⟨G₀, hG₀, hG₀o, hz₀G⟩ := _root_.mem_nhds_iff.1 small
  have hGW : G₀ ⊆ W := fun z hz => (hG₀ hz).1
  have hGd : IsScDomain (parDom (ℂ × ℂ) (ntEuSc C)) G₀ := (relOpen_of_isOpen hG₀o).isScDomain
  have hsm1 := (c2.eventually hsm).mono fun z hz => hz.1
  have hsm2 := (c2.eventually hsm).mono fun z hz => hz.2
  obtain ⟨S₁, hS₁, neck₁⟩ := p1buc11_neck (p1bucC1 C h1) (p1cc_s0A1 h1) (p1csA1_isStdNeck C)
    (p1ccD1 C) (p1cc_s0A1 h1) hnd.co1 hG₀o (P := q) (hqs.of_subset hGd hGW) hz₀G hq0
    (aS := fun z => z.1.1) (p1cc_sm_comp contDiff_fst hG₀o (has.of_subset hGd hGW))
    (by rw [hz₀]; rfl) (fun z hz => (hG₀ hz).2.1) (fun z hz => (H.zero_iff (hGW hz)).1)
    (fun z hz => H.loc.cz₁ z (H.sub (hGW hz)))
    (x := fun z => p1ccOA hσ 0 z.2) ((ops (p1ccOA hσ) hxs).of_subset hGd hGW) hsm1
    (p1bxTg κ κ') gB
  have hPB : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := p1ccE2 C) W
      fun z => p1ccPB h1 z.2 := IsScSmooth.comp hWd (isScDomain_univ _)
    (p1ccPB_smooth h1 (isScDomain_univ _)) hxs (mapsTo_univ _ _)
  obtain ⟨S₂, hS₂, neck₂⟩ := p1buc11_neck (p1bucC2 C h1) (p1cc_s0A2 h1) (p1csA2_isStdNeck C)
    (p1ccD2 C) (p1cc_s0A2 h1) hnd.co2 hG₀o (P := fun z => p1ccSw (q z))
    (hq2s.of_subset hGd hGW) hz₀G (by rw [hq0]; rfl)
    (aS := fun z => z.1.2) (p1cc_sm_comp contDiff_snd hG₀o (has.of_subset hGd hGW))
    (by rw [hz₀]; rfl) (fun z hz => (hG₀ hz).2.2) (fun z hz => (H.zero_iff (hGW hz)).2)
    (fun z hz => H.loc.cz₂ z (H.sub (hGW hz)))
    (x := fun z => p1ccPB h1 z.2) (hPB.of_subset hGd hGW) hsm2 (p1bxTg κ κ') gC
  -- the height of the cut-offs
  obtain ⟨S₃, hS₃⟩ := p1buc12_exists_ht (c := 399 / 400 + 1 / 1600) (by norm_num)
  obtain ⟨S₄, hS₄, disc₁⟩ := p1bx9_exists_S (p1bvA0 (p1bucC1 C h1)) (p1bvA0_glue _) S₁
  obtain ⟨S₅, hS₅, disc₂⟩ := p1bx9_exists_S (p1bvA0 (p1bucC2 C h1)) (p1bvA0_glue _) S₂
  set S := max S₃ (max S₄ S₅) with hS
  have m4 : S₄ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have m5 : S₅ ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨G₁, hG₁o, hz₁, hG₁, Tn₁, hTn₁, HTn₁⟩ := neck₁ S (hS₄.trans m4) (disc₁.mono _ m4)
  obtain ⟨G₂, hG₂o, hz₂, hG₂, Tn₂, hTn₂, HTn₂⟩ := neck₂ S (hS₅.trans m5) (disc₂.mono _ m5)
  -- the parts away from the nodes
  obtain ⟨o1, cf, cg⟩ := p1tt_families hnd.co1.k1_smooth hnd.co1.k2_smooth hnd.co1.dp_smooth
    hnd.co1.dm_smooth
  obtain ⟨o2, cf', cg'⟩ := p1tt_families hnd.co2.k1_smooth hnd.co2.k2_smooth hnd.co2.dp_smooth
    hnd.co2.dm_smooth
  have m1 : q z₀ ∈ p1ttLa K1 K2 := hnd.la1 _ hN₀
  have m2 : p1ccSw (q z₀) ∈ p1ttLa L1 L2 := hnd.la2 _ hN₀
  have hΘ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (p1bxTh S) := contMDiff_p1bxTh S
  have hϖ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (p1nsCut (-1 / 4) (1 / 4)) := contMDiff_p1nsCut _ _
  have h1Θ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ fun z => 1 - p1bxTh S z := contMDiff_const.sub hΘ
  have low : ∀ z, 1 - p1bxTh S z ≠ 0 → p1nsHt z ≤ p1nnHs (S + 1) := fun z hz => by
    by_contra hh
    exact hz (by rw [p1bxTh_one (not_le.1 hh).le, sub_self])
  have low' : ∀ (z : S2) (c : ℝ), (1 - p1bxTh S z) * c ≠ 0 → p1nsHt z ≤ p1nnHs (S + 1) :=
    fun z c h => low z (left_ne_zero_of_mul h)
  have xA' := ops (p1ccOA hσ) hxs'
  have xB' := ops (p1ccOB h1) hxs'
  have xC' := ops (p1bucOC h1) hxs'
  obtain ⟨GA, hGA, zA, sGA, -, TA, hTA, HTA⟩ := p1buc2_far1 (p1bucC1 C h1) hAs
    (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) (p1csA1_glueCharts C) (p1cc_s0A1 h1)
    (p1cc_s0A1 h1) hr.r₁ hW H.mem (ops (p1ccOA hσ) hxs) xA' hr.l₁
    (by change ‖p1ccOA hσ 0 (p1ccPrj C isCutoff_stdCutoff (q z₀) (X z₀)).2‖ < r
        rw [hx0']; exact hr'.l₁) (p1bxTg κ κ') h1Θ low o1
    (D := fun k => p1bxMd (p1ttCf K1 K2 Dp k))
    (fun k hk y => p1buc12_sm (cf k hk) y) (fun _ _ _ => rfl) (fun _ _ => p1bxMd_holo _) hqs m1
    (p1tt_cf_zero_at (by rw [hq0]))
  obtain ⟨GB, hGB, zB, sGB, -, TB, hTB, HTB⟩ := p1buc2_far2 (p1bucC1 C h1) hAs
    (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) (p1csA1_glueCharts C) (p1cc_s0A1 h1)
    (p1cc_s0A1 h1) hr.r₁ hW H.mem (ops (p1ccOA hσ) hxs) xA' hr.l₁
    (by change ‖p1ccOA hσ 0 (p1ccPrj C isCutoff_stdCutoff (q z₀) (X z₀)).2‖ < r
        rw [hx0']; exact hr'.l₁) (p1bxTg κ κ')
    (Ω := fun w => (1 - p1bxTh S w) * p1nsCut (-1 / 4) (1 / 4) w) (h1Θ.mul hϖ)
    (fun z => low' z _) o1
    (D := fun k => p1bxMd (p1ttCg K1 K2 Dm k))
    (fun k hk y => p1buc12_sm (cg k hk) y) (fun _ _ _ => rfl) (fun _ _ => p1bxMd_holo _) hqs m1
    (hnd.base_B hN₀ (by rw [hq0]) _)
  obtain ⟨GC, hGC, zC, sGC, -, TC, hTC, HTC⟩ := p1buc2_far2 (p1bucC2 C h1) hAs
    (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (p1ccD2 C) (p1csA2_glueCharts C) (p1cc_s0A2 h1)
    (p1cc_s0A2 h1) hr.r₂ hW H.mem (ops (p1ccOB h1) hxs) xB' hr.l₂
    (by change ‖p1ccOB h1 0 (p1ccPrj C isCutoff_stdCutoff (q z₀) (X z₀)).2‖ < r
        rw [hx0']; exact hr'.l₂) (p1bxTg κ κ') h1Θ low o2
    (D := fun k => p1bxMd (p1ttCg L1 L2 Em k))
    (fun k hk y => p1buc12_sm (cg' k hk) y) (fun _ _ _ => rfl) (fun _ _ => p1bxMd_holo _) hq2s m2
    (hnd.base_C hN₀ (by rw [hq0, sdnl_cZ_zero, zero_mul]) _)
  obtain ⟨GD, hGD, zD, sGD, -, TD, hTD, HTD⟩ := p1buc2_far2 (p1bucC3 C h1) hAs
    (p1buc3_A3_std C) C.δ C.h0 C.hmono (p1bucD3 C) (p1buc3_A3_glue C) (p1buc3_A3_s0 C h1)
    (p1buc3_A3_s0 C h1) hr.r₃ hW H.mem (ops (p1bucOC h1) hxs) xC' hr.l₃
    (by change ‖p1bucOC h1 0 (p1ccPrj C isCutoff_stdCutoff (q z₀) (X z₀)).2‖ < r
        rw [hx0']; exact hr'.l₃) (p1bxTg κ κ')
    (Ω := fun z => (1 - p1bxTh S z) * (1 - p1nsCut (-1 / 4) (1 / 4) (gwIso_R z)))
    (h1Θ.mul (contMDiff_const.sub (hϖ.comp gwIso_R.contMDiff)))
    (fun z => low' z _) o2
    (D := fun k => p1bxMd (p1ttCf L1 L2 Ep k))
    (fun k hk y => p1buc12_sm (cf' k hk) y) (fun _ _ _ => rfl) (fun _ _ => p1bxMd_holo _) hq2s m2
    (p1tt_cf_zero_at (by rw [hq0]; rfl))
  -- the neighbourhood
  obtain ⟨ε, hε, ecut⟩ := p1buc12_cut hnd (S := S)
    (hS₃.le.trans (p1nnHs_mono' (le_max_left _ _)))
  have hqc' : Tendsto q (𝓝 z₀) (𝓝 ((0 : ℂ), ((0 : ℂ), AB))) := hq0 ▸ hqc
  have ea : ∀ᶠ z in 𝓝 z₀, ‖z.1‖ < ε := continuous_fst.continuousAt.norm.eventually
    (gt_mem_nhds (by change ‖z₀.1‖ < ε; rw [hz₀, norm_zero]; exact hε))
  obtain ⟨G₃, hG₃, hG₃o, hz₃⟩ := _root_.mem_nhds_iff.1
    (ea.and ((hqc'.eventually ecut).and (hqc'.eventually (p1cc_exists_ht hnd))))
  set G := ((G₁ ∩ G₂) ∩ (GA ∩ GB)) ∩ ((GC ∩ GD) ∩ G₃) with hGdef
  have hGo : IsOpen G := ((hG₁o.inter hG₂o).inter (hGA.inter hGB)).inter ((hGC.inter hGD).inter hG₃o)
  obtain ⟨I₁, hI₁⟩ := p1buc5_in1 C h1
  obtain ⟨I₂, hI₂⟩ := p1buc5_in2 C h1
  obtain ⟨I₃, hI₃⟩ := p1buc5_in3 C h1
  obtain ⟨O₁, hO₁⟩ := p1buc5_out1 C h1
  obtain ⟨O₂, hO₂⟩ := p1buc5_out2 C h1
  obtain ⟨O₃, hO₃⟩ := p1buc5_out3 C h1
  have F₁ := (P1BvFib.op (V := ℂ × ℂ) (W := ntEuSc C) hGo O₁).comp hGo
    ((((hTA.mono hGo fun z hz => hz.1.2.1).add hGo (hTB.mono hGo fun z hz => hz.1.2.2)).add hGo
      (hTn₁.mono hGo fun z hz => hz.1.1.1)).comp hGo (P1BvFib.op hGo I₁))
  have F₂ := (P1BvFib.op (V := ℂ × ℂ) (W := ntEuSc C) hGo O₂).comp hGo
    (((hTC.mono hGo fun z hz => hz.2.1.1).add hGo
      (hTn₂.mono hGo fun z hz => hz.1.1.2)).comp hGo (P1BvFib.op hGo I₂))
  have F₃ := (P1BvFib.op (V := ℂ × ℂ) (W := ntEuSc C) hGo O₃).comp hGo
    ((hTD.mono hGo fun z hz => hz.2.1.2).comp hGo (P1BvFib.op hGo I₃))
  refine ⟨G, _, hGo, ⟨⟨⟨hz₁, hz₂⟩, zA, zB⟩, ⟨zC, zD⟩, hz₃⟩, fun z hz => sGA hz.1.2.1,
    (F₁.add hGo F₂).add hGo F₃, fun z hz => ?_⟩
  obtain ⟨⟨⟨u₁, u₂⟩, uA, uB⟩, ⟨uC, uD⟩, u₃⟩ := hz
  have hzW : z ∈ W := sGA uA
  have hzN := H.loc.q_mem z (H.sub hzW)
  obtain ⟨-, l₁', l₂'⟩ := hG₀ (hG₁ u₁)
  obtain ⟨n1, N₁⟩ := HTn₁ z u₁
  obtain ⟨n2, N₂⟩ := HTn₂ z u₂
  obtain ⟨v1, v2, v3⟩ := hG₃ u₃
  have Q := p1buc12_geo hnd hzN (a := z.1) n1 n2 l₁' l₂' (H.zero_iff hzW).1 (H.zero_iff hzW).2
    (H.loc.cz₁ z (H.sub hzW)) (H.loc.cz₂ z (H.sub hzW)) v3.2
  have K := v2 z.1 v1 l₁' l₂'
  have R := (H.rel h1 hzW).toRl
    (DA := p1bxMd (p1ttCf K1 K2 Dp (q z))) (DB := p1bxMd (p1ttCg K1 K2 Dm (q z)))
    (DC := p1bxMd (p1ttCg L1 L2 Em (p1ccSw (q z)))) (E := p1bxMd (p1ttCf L1 L2 Ep (p1ccSw (q z)))) Q
    (fun w => by rw [← p1buc9_U]; exact p1by_src_ghost _ (by decide) w)
    (fun w => by rw [← p1buc9_U]; exact p1by_src_ghost _ (by decide) w)
  rw [← p1buc9_U, ← p1buc9_U] at R
  refine ⟨Q, fun F v hF hv => ?_⟩
  have t1 : ∀ z : S2, 1 - p1bxTh S z ≠ 0 → p1bxTh S z ≠ 1 := fun z h h' => h (by rw [h', sub_self])
  obtain ⟨μA, rA, hA, -, hA0⟩ := HTA z uA (fun y hy => p1buc12_relA hσ Q K R y (t1 y hy))
    (p1bucI1 F) (I₁ 0 v) (p1buc5_I1_anti hF) (hI₁ F v hv)
  obtain ⟨μB, rB, hB, -, hB0⟩ := HTB z uB (fun y hy => p1buc12_relB hσ Q K R y
      (t1 y (left_ne_zero_of_mul hy)) (by
        by_contra hc
        exact right_ne_zero_of_mul hy (K.zero y (not_le.1 hc).le)))
    (p1bucI1 F) (I₁ 0 v) (p1buc5_I1_anti hF) (hI₁ F v hv)
  obtain ⟨μC, rC, hC, -, hC0⟩ := HTC z uC (fun y hy => p1buc12_relC h1 Q K R y (t1 y hy))
    (p1bucI2 F) (I₂ 0 v) (p1bvUf_anti (p1buc5_I2_anti hF)) (hI₂ F v hv)
  obtain ⟨μD, rD, hD', -, hD0⟩ := HTD z uD (fun y hy => p1buc12_relD h1 Q K R y
      (t1 y (left_ne_zero_of_mul hy)) (by
        by_contra hc
        refine right_ne_zero_of_mul hy ?_
        have hr := p1bv_ht_R y
        rw [K.one (gwIso_R y) (by linarith [not_le.1 hc]), sub_self]))
    (p1bucI3 F) (I₃ 0 v) (p1bvUf_anti (p1buc5_I3_anti hF)) (hI₃ F v hv)
  obtain ⟨ν₁, rn₁, k1, k2⟩ := N₁ (p1bucI1 F) (I₁ 0 v) (p1buc5_I1_anti hF) (hI₁ F v hv)
  obtain ⟨ν₂, rn₂, k3, k4⟩ := N₂ (p1bucI2 F) (I₂ 0 v) (p1bvUf_anti (p1buc5_I2_anti hF))
    (hI₂ F v hv)
  refine ⟨_, ?_, (p1buc10_pcs hσ h1 z.2 (p1ccPrj C isCutoff_stdCutoff (q z) (X z)).2 F Q K R hA hB
    hC hD' k1 k2 k3 k4).cond Q⟩
  rw [← p1buc10_sum hA0 hB0 hC0 hD0]
  exact ((hO₁ _ _ ((rA.add rB).add rn₁)).add (hO₂ _ _ (rC.add rn₂))).add (hO₃ _ _ rD)

end Core

end GWMemoir
