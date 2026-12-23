import GWMemoir.P1Hn8

/-!
# The fibre maps near two nodes, for target maps depending on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), (4.18) (p. 116) and Theorem 1.12 (p. 9), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])` at the centres `y ↦ M_{c(y)}(u₀(y))`, at points with `a₁ = a₂ = 0`.

The changes of target are families `G_A`, `G_B`, `G_C` on the three spheres, equal to `g₁` near the
first and to `g₂` near the second node; `g₁` and `g₂` may differ.  The parts at the nodes are those
of `GWMemoir.p1buc11_neck` for `g₁` and `g₂`; the parts away from the nodes are those of
`GWMemoir.p1hn2_far1`, `GWMemoir.p1hn2_far2`.

* `P1hnSrad`: the base data at a point in the three charts; `p1hnSrad_of`: they hold below the
  radius of `GWMemoir.P1bucSrad`;
* `P1hnCcTr`: the data of the base map near a point with two nodes;
* **`p1hnCcTr_const`**: they exist for one map `g`, from `GWMemoir.P1ccAmb`;
* **`p1hn9_core`**: the fibre maps exist near the point, and fulfil the conditions `P1hnCond`.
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
local notation "mI" => Complex.I
local notation "kI" => (1 - Complex.I)

section Core

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) (As : SectionAtlas (E := E2) sphere3 ncMU)

/-- **The base data at a point**, for the sections in the three charts. -/
structure P1hnSrad (r : ℝ) (x : (ntEuSc C) 0) : Prop where
  pos : 0 < r
  r₁ : P1bwtRad (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) As (p1ccOA hσ 0 x) r
  r₂ : P1bwtRad (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (p1ccD2 C) As (p1ccOB h1 0 x) r
  r₃ : P1bwtRad (p1buc3_A3_std C) C.δ C.h0 C.hmono (p1bucD3 C) As (p1bucOC h1 0 x) r

/-- The base data hold at the points below the radius of `P1bucSrad`. -/
theorem p1hnSrad_of {r : ℝ} {x : (ntEuSc C) 0} (H : P1bucSrad hσ h1 As r x) :
    P1hnSrad hσ h1 As r x where
  pos := (norm_nonneg _).trans_lt H.l₁
  r₁ a ha har := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds H.l₁)] with y hy
    exact H.r₁ a ha har y hy
  r₂ a ha har := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds H.l₂)] with y hy
    exact H.r₂ a ha har y hy
  r₃ a ha har := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds H.l₃)] with y hy
    exact H.r₃ a ha har y hy

set_option hygiene false in
local notation "QQ" => (parDom (ℂ × ℂ) (ntEuSc C)) 0
set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

variable {Pg : Type} [NormedAddCommGroup Pg] [NormedSpace ℝ Pg] [FiniteDimensional ℝ Pg]

/-- **The data of the base map near a point with two nodes**: in the coordinates `z = ((a₁, a₂), x)`
of the source, the parameters `q(z)` of the domain maps, the section `x'(z)` of the target and the
parameter `λ(z)` of the changes of target. -/
structure P1hnCcTr (C : NTChart chain3 ntCentre3) (AB : ℂ × ℂ) (K1 K2 Dp Dm : ℂ × p1ccPar → ℂ)
    (M : ℝ) (Vw : Set p1ccPar) (L1 L2 Ep Em : ℂ × p1ccPar → ℂ) (M' : ℝ) (Vw' : Set p1ccPar)
    (N : Set (ℂ × p1ccPar)) (g₁ g₂ : HolAutS2) (GA GB GC : Pg → S2 → HolAutS2) (Λg : Set Pg)
    (W : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0)) (z₀ : (parDom (ℂ × ℂ) (ntEuSc C)) 0)
    (q : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → ℂ × p1ccPar)
    (x' : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (ntEuSc C) 0)
    (lf : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → Pg) : Prop where
  nd : P1ccNd AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N
  isOpen : IsOpen W
  mem : z₀ ∈ W
  q_smooth : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ScBanach.const (ℂ × p1ccPar)) W q
  smooth' : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ntEuSc C) W x'
  q_zero : q z₀ = ((0 : ℂ), ((0 : ℂ), AB))
  q_mem : ∀ z ∈ W, q z ∈ N
  zero₁ : ∀ z ∈ W, (q z).1 = 0 ↔ z.1.1 = 0
  zero₂ : ∀ z ∈ W, (q z).2.1 = 0 ↔ z.1.2 = 0
  cz₁ : ∀ z ∈ W, sdnl_cZ z.1.1 =
    Complex.exp (2 * Real.pi * (Dm (q z) - Dp (q z))) * sdnl_cZ (q z).1
  cz₂ : ∀ z ∈ W, sdnl_cZ z.1.2 = Complex.exp (2 * Real.pi *
    (Em (p1ccSw (q z)) - Ep (p1ccSw (q z)))) * sdnl_cZ (q z).2.1
  near₁ : P1hnNear g₁ GA GB Λg
  near₂ : P1hnNear g₂ (fun l y => GB l (gwIso_R y)) GC Λg
  lf_smooth : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ScBanach.const Pg) W lf
  lf_maps : MapsTo lf W Λg
  rel : ∀ z ∈ W, P1heCcRel stdCutoff (fun y => (GA (lf z) y).φ) (fun y => (GB (lf z) y).φ)
    (fun y => (GC (lf z) y).φ) (p1Mob (p1ttCf K1 K2 Dp (q z))) (p1Mob (p1ttCg K1 K2 Dm (q z)))
    (p1Mob (p1ttCg L1 L2 Em (p1ccSw (q z)))) (p1Mob (p1ttCf L1 L2 Ep (p1ccSw (q z)))) z.1
    ((q z).1, (q z).2.1) (p1ccUx z.2) (p1ccUx (x' z))

variable {As} {κ κ' : p1Conf3} {r r' : ℝ} {D : HolAutS2} {z₀ : (parDom (ℂ × ℂ) (ntEuSc C)) 0}
  {x₀' : (ntEuSc C) 0}
  {AB : ℂ × ℂ} {K1 K2 Dp Dm : ℂ × p1ccPar → ℂ} {M : ℝ} {Vw : Set p1ccPar}
  {L1 L2 Ep Em : ℂ × p1ccPar → ℂ} {M' : ℝ} {Vw' : Set p1ccPar} {N : Set (ℂ × p1ccPar)}
  {V : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0)} {w : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → ℂ × ℂ}
  {q : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → ℂ × p1ccPar}
  {X : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (ntEuSc C) 0}
  {W : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0)}

include h1 in
/-- **The data for one map `g`**, from the transition data of `GWMemoir.P1ccAmb`. -/
theorem p1hnCcTr_const (H : P1ccAmb C isCutoff_stdCutoff κ κ' r' D z₀ x₀' AB K1 K2 Dp Dm M Vw
      L1 L2 Ep Em M' Vw' N V w q X W) :
    P1hnCcTr (Pg := Pg) C AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N (p1bxTg κ κ') (p1bxTg κ κ')
      (fun _ _ => p1bxTg κ κ') (fun _ _ => p1bxTg κ κ') (fun _ _ => p1bxTg κ κ') univ W z₀ q
      (fun z => (p1ccPrj C isCutoff_stdCutoff (q z) (X z)).2) (fun _ => 0) := by
  have hWd : IsScDomain (parDom (ℂ × ℂ) (ntEuSc C)) W := (relOpen_of_isOpen H.isOpen).isScDomain
  have huq := isScDomain_univ (parDom (ℂ × ℂ) (ntEuSc C))
  exact
    { nd := H.loc.nd
      isOpen := H.isOpen
      mem := H.mem
      q_smooth := H.loc.q_smooth.of_subset hWd H.sub
      smooth' := IsScSmooth.comp hWd huq
        (((ScBanach.const (ℂ × ℂ)).prodSndOp (ntEuSc C)).isScSmooth huq) H.smooth (mapsTo_univ _ _)
      q_zero := H.loc.q_zero
      q_mem := fun z hz => H.loc.q_mem z (H.sub hz)
      zero₁ := fun z hz => (H.zero_iff hz).1
      zero₂ := fun z hz => (H.zero_iff hz).2
      cz₁ := fun z hz => H.loc.cz₁ z (H.sub hz)
      cz₂ := fun z hz => H.loc.cz₂ z (H.sub hz)
      near₁ := p1hnNear_const _
      near₂ := p1hnNear_const _
      lf_smooth := p1cc_sm_comp (contDiff_const (c := (0 : Pg))) H.isOpen
        (H.loc.q_smooth.of_subset hWd H.sub)
      lf_maps := fun _ _ => mem_univ _
      rel := fun z hz => p1he_ccRel_const.2 (H.rel h1 hz) }

variable {g₁ g₂ : HolAutS2} {GA GB GC : Pg → S2 → HolAutS2} {Λg : Set Pg}
  {x' : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (ntEuSc C) 0} {lf : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → Pg}
  (hAs : DiscsInCharts As)

include hσ h1 hAs in
set_option maxHeartbeats 12000000 in
-- the statement has seven parts, each along sc-smooth parameters
/-- **The fibre maps near two nodes**, for changes of target depending on the point. -/
theorem p1hn9_core (H : P1hnCcTr C AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N g₁ g₂ GA GB GC Λg W z₀
      q x' lf) (hz₀ : z₀.1 = 0)
    (hr : P1hnSrad hσ h1 As r z₀.2) (hr' : P1hnSrad hσ h1 As r (x' z₀)) (hsm : P1bucSm hσ h1 z₀.2) :
    ∃ (G : Set QQ) (T : QQ → (ntFib C) 0 →L[ℝ] (ntFib C) 0), IsOpen G ∧ z₀ ∈ G ∧ G ⊆ W ∧
      P1BvFib (V := ℂ × ℂ) (W := ntEuSc C) (X := ntFib C) (Y := ntFib C) G T ∧
      ∀ z ∈ G,
        P1bucGeo (p1bxMd (p1ttCf K1 K2 Dp (q z))) (p1bxMd (p1ttCg K1 K2 Dm (q z)))
          (p1bxMd (p1ttCg L1 L2 Em (p1ccSw (q z)))) (p1bxMd (p1ttCf L1 L2 Ep (p1ccSw (q z))))
          z.1 ((q z).1, (q z).2.1) ∧
        ∀ (F : Form E2 chain3.X) (v : (ntFib C) 0), IsAntiOff jStd chain3.X ntCentre3.fold F →
          repC F v.1 → ∃ F' : Form E2 chain3.X, repC F' (T z v).1 ∧
            P1hnCond (p1hnGP (q z).1 (GA (lf z)) (GB (lf z)))
              (p1hnGM (q z).1 (GA (lf z)) (GB (lf z)))
              (p1hnGP (q z).2.1 (fun y => GB (lf z) (gwIso_R y)) (GC (lf z)))
              (p1hnGM (q z).2.1 (fun y => GB (lf z) (gwIso_R y)) (GC (lf z))) (p1bxMd
                  (p1ttCf K1 K2 Dp (q z)))
              (p1bxMd (p1ttCg K1 K2 Dm (q z))) (p1bxMd (p1ttCg L1 L2 Em (p1ccSw (q z))))
              (p1bxMd (p1ttCf L1 L2 Ep (p1ccSw (q z)))) z.1
              ((q z).1, (q z).2.1) (p1byU (ntKEta C z.2))
              (p1byU (ntKEta C (x' z)))
              (p1bucL (ntKEta C z.2) F)
              (p1bucL (ntKEta C (x' z)) F') := by
  have hnd := H.nd
  have hW := H.isOpen
  have hWd : IsScDomain (parDom (ℂ × ℂ) (ntEuSc C)) W := (relOpen_of_isOpen hW).isScDomain
  have huq := isScDomain_univ (parDom (ℂ × ℂ) (ntEuSc C))
  have hqs : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ScBanach.const (ℂ × p1ccPar)) W q :=
    H.q_smooth
  have hq2s : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ScBanach.const (ℂ × p1ccPar)) W
      fun z => p1ccSw (q z) := p1cc_sm_comp p1ccSw_contDiff hW hqs
  have has : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ScBanach.const (ℂ × ℂ)) W
      fun z => z.1 := ((ScBanach.const (ℂ × ℂ)).prodFstOp (ntEuSc C)).isScSmooth hWd
  have hxs : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ntEuSc C) W
      fun z => z.2 := ((ScBanach.const (ℂ × ℂ)).prodSndOp (ntEuSc C)).isScSmooth hWd
  have hxs' := H.smooth'
  have ops : ∀ {Y : ScBanach} (T : ScOperator (ntEuSc C) Y) {f : QQ → (ntEuSc C) 0},
      IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ntEuSc C) W f →
      IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := Y) W fun z => T 0 (f z) :=
    fun {Y} T {f} hf => IsScSmooth.comp hWd (isScDomain_univ _) (T.isScSmooth
        (isScDomain_univ _)) hf
      (mapsTo_univ _ _)
  have hq0 := H.q_zero
  have hN₀ := H.q_mem z₀ H.mem
  -- the relations at the centre
  have hrel₀ := H.rel z₀ H.mem
  have gB : g₁.φ (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 z₀.2)) (Sum.inr (pt 2))) ∈ (φp).source := by
    have e := hrel₀.B (by rw [hz₀]; rfl) (by rw [hz₀]; rfl) (pt 2)
    rw [hnd.base_B hN₀ (by rw [hq0]), (H.near₁.near.self_of_nhds _ (H.lf_maps H.mem)).2] at e
    rw [(p1buc9_v1B hσ z₀.2 0 (w := pt 2) (by rw [p1nsHt_pt2]; norm_num)).1, p1buc9_U]
    refine Eq.subst (motive := fun p => p ∈ (φp).source) e ?_
    rw [← p1buc9_U]
    exact p1by_src_ghost _ (by decide) _
  have gC : g₂.φ (p1bxPre (p1ccEt2 C (p1ccPB h1 z₀.2)) (Sum.inr (pt 2))) ∈ (φp).source := by
    have e := hrel₀.C (by rw [hz₀]; rfl) (pt 2)
    rw [hnd.base_C hN₀ (by rw [hq0, sdnl_cZ_zero, zero_mul]),
      (H.near₂.near.self_of_nhds _ (H.lf_maps H.mem)).2] at e
    change g₂.φ (p1NPre p1NLoc (p1ccEt2 C (p1ccPB h1 z₀.2)) (Sum.inr (pt 2))) ∈ _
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
    (by rw [hz₀]; rfl) (fun z hz => (hG₀ hz).2.1) (fun z hz => H.zero₁ z (hGW hz))
    (fun z hz => H.cz₁ z (hGW hz))
    (x := fun z => p1ccOA hσ 0 z.2) ((ops (p1ccOA hσ) hxs).of_subset hGd hGW) hsm1
    g₁ gB
  have hPB : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := p1ccE2 C) W
      fun z => p1ccPB h1 z.2 := IsScSmooth.comp hWd (isScDomain_univ _)
    (p1ccPB_smooth h1 (isScDomain_univ _)) hxs (mapsTo_univ _ _)
  obtain ⟨S₂, hS₂, neck₂⟩ := p1buc11_neck (p1bucC2 C h1) (p1cc_s0A2 h1) (p1csA2_isStdNeck C)
    (p1ccD2 C) (p1cc_s0A2 h1) hnd.co2 hG₀o (P := fun z => p1ccSw (q z))
    (hq2s.of_subset hGd hGW) hz₀G (by rw [hq0]; rfl)
    (aS := fun z => z.1.2) (p1cc_sm_comp contDiff_snd hG₀o (has.of_subset hGd hGW))
    (by rw [hz₀]; rfl) (fun z hz => (hG₀ hz).2.2) (fun z hz => H.zero₂ z (hGW hz))
    (fun z hz => H.cz₂ z (hGW hz))
    (x := fun z => p1ccPB h1 z.2) (hPB.of_subset hGd hGW) hsm2 g₂ gC
  -- the height of the cut-offs
  obtain ⟨S₃, hS₃⟩ := p1buc12_exists_ht (c := 399 / 400 + 1 / 1600) (by norm_num)
  obtain ⟨S₄, hS₄, disc₁⟩ := p1bx9_exists_S (p1bvA0 (p1bucC1 C h1)) (p1bvA0_glue _) S₁
  obtain ⟨S₅, hS₅, disc₂⟩ := p1bx9_exists_S (p1bvA0 (p1bucC2 C h1)) (p1bvA0_glue _) S₂
  obtain ⟨S₆, hS₆⟩ := H.near₁.exists_ht
  obtain ⟨S₇, hS₇⟩ := H.near₂.exists_ht
  set S := max S₃ (max (max S₄ S₅) (max S₆ S₇)) with hS
  have m4 : S₄ ≤ S := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have m5 : S₅ ≤ S := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have m6 : S₆ ≤ S := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have m7 : S₇ ≤ S := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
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
  obtain ⟨WA, hGA, zA, sGA, -, TA, hTA, HTA⟩ := p1hn2_far1 (p1bucC1 C h1) hAs
    (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) (p1csA1_glueCharts C) (p1cc_s0A1 h1)
    (p1csA1_isStdNeck C) (p1ccD1 C) (p1csA1_glueCharts C) (p1cc_s0A1 h1)
    (p1cc_s0A1 h1) hr.pos hW H.mem (ops
        (p1ccOA hσ) hxs) xA' hr.r₁ hr'.r₁ H.near₁.isOpen H.near₁.main H.lf_smooth
        (H.lf_maps H.mem) h1Θ low o1
    (D := fun k => p1bxMd (p1ttCf K1 K2 Dp k))
    (fun k hk y => p1buc12_sm (cf k hk) y) (fun _ _ _ => rfl) (fun _ _ => p1bxMd_holo _) hqs m1
    (p1tt_cf_zero_at (by rw [hq0]))
  obtain ⟨WB, hGB, zB, sGB, -, TB, hTB, HTB⟩ := p1hn2_far2 (p1bucC1 C h1) hAs
    (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) (p1csA1_glueCharts C) (p1cc_s0A1 h1)
    (p1csA1_isStdNeck C) (p1ccD1 C) (p1csA1_glueCharts C) (p1cc_s0A1 h1)
    (p1cc_s0A1 h1) hr.pos hW H.mem (ops
        (p1ccOA hσ) hxs) xA' hr.r₁ hr'.r₁ H.near₁.isOpen H.near₁.ghost H.lf_smooth (H.lf_maps H.mem)
    (Ω := fun w => (1 - p1bxTh S w) * p1nsCut (-1 / 4) (1 / 4) w) (h1Θ.mul hϖ)
    (fun z => low' z _) o1
    (D := fun k => p1bxMd (p1ttCg K1 K2 Dm k))
    (fun k hk y => p1buc12_sm (cg k hk) y) (fun _ _ _ => rfl) (fun _ _ => p1bxMd_holo _) hqs m1
    (hnd.base_B hN₀ (by rw [hq0]) _)
  obtain ⟨WC, hGC, zC, sGC, -, TC, hTC, HTC⟩ := p1hn2_far2 (p1bucC2 C h1) hAs
    (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (p1ccD2 C) (p1csA2_glueCharts C) (p1cc_s0A2 h1)
    (p1csA2_isStdNeck C) (p1ccD2 C) (p1csA2_glueCharts C) (p1cc_s0A2 h1)
    (p1cc_s0A2 h1) hr.pos hW H.mem (ops
        (p1ccOB h1) hxs) xB' hr.r₂ hr'.r₂ H.near₁.isOpen H.near₂.ghost H.lf_smooth
        (H.lf_maps H.mem) h1Θ low o2
    (D := fun k => p1bxMd (p1ttCg L1 L2 Em k))
    (fun k hk y => p1buc12_sm (cg' k hk) y) (fun _ _ _ => rfl) (fun _ _ => p1bxMd_holo _) hq2s m2
    (hnd.base_C hN₀ (by rw [hq0, sdnl_cZ_zero, zero_mul]) _)
  obtain ⟨WD, hGD, zD, sGD, -, TD, hTD, HTD⟩ := p1hn2_far2 (p1bucC3 C h1) hAs
    (p1buc3_A3_std C) C.δ C.h0 C.hmono (p1bucD3 C) (p1buc3_A3_glue C) (p1buc3_A3_s0 C h1)
    (p1buc3_A3_std C) (p1bucD3 C) (p1buc3_A3_glue C) (p1buc3_A3_s0 C h1)
    (p1buc3_A3_s0 C h1) hr.pos hW H.mem (ops
        (p1bucOC h1) hxs) xC' hr.r₃ hr'.r₃ H.near₁.isOpen H.near₂.main H.lf_smooth (H.lf_maps H.mem)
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
  set G := ((G₁ ∩ G₂) ∩ (WA ∩ WB)) ∩ ((WC ∩ WD) ∩ G₃) with hGdef
  have hGo : IsOpen G := ((hG₁o.inter hG₂o).inter (hGA.inter hGB)).inter
      ((hGC.inter hGD).inter hG₃o)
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
  have hzN := H.q_mem z hzW
  obtain ⟨-, l₁', l₂'⟩ := hG₀ (hG₁ u₁)
  obtain ⟨n1, N₁⟩ := HTn₁ z u₁
  obtain ⟨n2, N₂⟩ := HTn₂ z u₂
  obtain ⟨v1, v2, v3⟩ := hG₃ u₃
  have Q := p1buc12_geo hnd hzN (a := z.1) n1 n2 l₁' l₂' (H.zero₁ z hzW) (H.zero₂ z hzW)
    (H.cz₁ z hzW) (H.cz₂ z hzW) v3.2
  have K := v2 z.1 v1 l₁' l₂'
  have R := p1hn8_toRl (GA := GA (lf z)) (GB := GB (lf z)) (GC := GC (lf z))
    (DA := p1bxMd (p1ttCf K1 K2 Dp (q z))) (DB := p1bxMd (p1ttCg K1 K2 Dm (q z)))
    (DC := p1bxMd (p1ttCg L1 L2 Em (p1ccSw (q z)))) (E := p1bxMd (p1ttCf L1 L2 Ep (p1ccSw (q z))))
        (H.rel z hzW) Q
    (fun w => by rw [← p1buc9_U]; exact p1by_src_ghost _ (by decide) w)
    (fun w => by rw [← p1buc9_U]; exact p1by_src_ghost _ (by decide) w)
  rw [← p1buc9_U, ← p1buc9_U] at R
  have Gc := p1hn8_gcp (GA := GA (lf z)) (GB := GB (lf z)) (GC := GC (lf z)) Q.lt₁' Q.lt₂'
  -- the families away from the nodes and near them
  have eA : ∀ y, p1bxTh S y ≠ 1 → p1hnGP (q z).1 (GA (lf z)) (GB (lf z)) y = GA (lf z) y :=
    fun y hy => p1hnGP_far (K.far₁ y hy).1
  have eB : ∀ y, p1bxTh S y ≠ 1 → p1hnGM (q z).1 (GA (lf z)) (GB (lf z)) y = GB (lf z) y :=
    fun y hy => p1hnGM_far l₁' ((K.far₁ y hy).2.imp_right fun h => by rw [h]; exact zero_ne_one)
  have eD : ∀ y, p1bxTh S y ≠ 1 → p1hnGP (q z).2.1 (fun y => GB (lf z) (gwIso_R y)) (GC (lf z)) y =
      GB (lf z) (gwIso_R y) := fun y hy => p1hnGP_far (K.far₂ y hy).1
  have eC : ∀ y, p1bxTh S y ≠ 1 → p1hnGM (q z).2.1 (fun y => GB (lf z) (gwIso_R y)) (GC (lf z)) y =
      GC (lf z) y := fun y hy =>
    p1hnGM_far l₂' ((K.far₂ y hy).2.imp_right fun h => by rw [h]; exact zero_ne_one)
  have hlz : lf z ∈ Λg := H.lf_maps hzW
  have th0 : ∀ y, p1bxTh S y ≠ 0 → p1nnHs S < p1nsHt y := fun y hy =>
    not_le.1 fun hc => hy (p1bxTh_zero hc)
  have th1 : ∀ {S' : ℝ}, S' ≤ S → ∀ y, p1nsHt y ≤ p1nnHs S' → p1bxTh S y ≠ 1 := fun hS' y hy => by
    rw [p1bxTh_zero (hy.trans (p1nnHs_mono' hS'))]; exact zero_ne_one
  have nA : ∀ y ∈ p1bxWp (q z).1, p1bxTh S y ≠ 0 →
      p1hnGP (q z).1 (GA (lf z)) (GB (lf z)) y = g₁ := fun y hy ht =>
    p1hnGP_near l₁' (S₀ := S₆) (fun y h => (hS₆ y h _ hlz).1) (fun y h => (hS₆ y h _ hlz).2)
      (fun h0 y h => ((K.far₁ y (th1 m6 y h)).2).resolve_left h0) hy
      ((p1nnHs_mono' m6).trans_lt (th0 y ht))
  have nB : ∀ y ∈ p1bxWm (q z).1, p1bxTh S y ≠ 0 →
      p1hnGM (q z).1 (GA (lf z)) (GB (lf z)) y = g₁ := fun y hy ht =>
    p1hnGM_near l₁' (S₀ := S₆) (fun y h => (hS₆ y h _ hlz).2) hy
      ((p1nnHs_mono' m6).trans_lt (th0 y ht))
  have nD : ∀ y ∈ p1bxWp (q z).2.1, p1bxTh S y ≠ 0 →
      p1hnGP (q z).2.1 (fun y => GB (lf z) (gwIso_R y)) (GC (lf z)) y = g₂ := fun y hy ht =>
    p1hnGP_near l₂' (S₀ := S₇) (fun y h => (hS₇ y h _ hlz).1) (fun y h => (hS₇ y h _ hlz).2)
      (fun h0 y h => ((K.far₂ y (th1 m7 y h)).2).resolve_left h0) hy
      ((p1nnHs_mono' m7).trans_lt (th0 y ht))
  have nC : ∀ y ∈ p1bxWm (q z).2.1, p1bxTh S y ≠ 0 →
      p1hnGM (q z).2.1 (fun y => GB (lf z) (gwIso_R y)) (GC (lf z)) y = g₂ := fun y hy ht =>
    p1hnGM_near l₂' (S₀ := S₇) (fun y h => (hS₇ y h _ hlz).2) hy
      ((p1nnHs_mono' m7).trans_lt (th0 y ht))
  have sm : ∀ {t : ℝ} {L L' : E2 →L[ℝ] E2}, (t ≠ 0 → L = L') → t • L = t • L' := fun
      {t L L'} h => by
    by_cases h0 : t = 0
    · rw [h0, zero_smul, zero_smul]
    · rw [h h0]
  refine ⟨Q, fun F v hF hv => ?_⟩
  have t1 : ∀ z : S2, 1 - p1bxTh S z ≠ 0 → p1bxTh S z ≠ 1 := fun z h h' => h (by rw [h', sub_self])
  obtain ⟨μA, rA, hA, -, hA0⟩ := HTA z uA (fun y hy => by
      rw [← eA y (t1 y hy)]; exact p1hn8_relA hσ Q K R y (t1 y hy))
    (p1bucI1 F) (I₁ 0 v) (p1buc5_I1_anti hF) (hI₁ F v hv)
  obtain ⟨μB, rB, hB, -, hB0⟩ := HTB z uB (fun y hy => by
    rw [← eB y (t1 y (left_ne_zero_of_mul hy))]
    exact p1hn8_relB hσ Q K R y
      (t1 y (left_ne_zero_of_mul hy)) (by
        by_contra hc
        exact right_ne_zero_of_mul hy (K.zero y (not_le.1 hc).le)))
    (p1bucI1 F) (I₁ 0 v) (p1buc5_I1_anti hF) (hI₁ F v hv)
  obtain ⟨μC, rC, hC, -, hC0⟩ := HTC z uC (fun y hy => by
      rw [← eC y (t1 y hy)]; exact p1hn8_relC h1 Q K R y (t1 y hy))
    (p1bucI2 F) (I₂ 0 v) (p1bvUf_anti (p1buc5_I2_anti hF)) (hI₂ F v hv)
  obtain ⟨μD, rD, hD', -, hD0⟩ := HTD z uD (fun y hy => by
    rw [← eD y (t1 y (left_ne_zero_of_mul hy))]
    exact p1hn8_relD h1 Q K R Gc y
      (t1 y (left_ne_zero_of_mul hy)) (by
        by_contra hc
        refine right_ne_zero_of_mul hy ?_
        have hr := p1bv_ht_R y
        rw [K.one (gwIso_R y) (by linarith [not_le.1 hc]), sub_self]))
    (p1bucI3 F) (I₃ 0 v) (p1bvUf_anti (p1buc5_I3_anti hF)) (hI₃ F v hv)
  obtain ⟨ν₁, rn₁, k1, k2⟩ := N₁ (p1bucI1 F) (I₁ 0 v) (p1buc5_I1_anti hF) (hI₁ F v hv)
  obtain ⟨ν₂, rn₂, k3, k4⟩ := N₂ (p1bucI2 F) (I₂ 0 v) (p1bvUf_anti (p1buc5_I2_anti hF))
    (hI₂ F v hv)
  refine ⟨_, ?_, (p1hn8_pcs (gA := p1hnGP (q z).1 (GA (lf z)) (GB (lf z)))
    (gB := p1hnGM (q z).1 (GA (lf z)) (GB (lf z)))
    (gE := p1hnGP (q z).2.1 (fun y => GB (lf z) (gwIso_R y)) (GC (lf z)))
    (gC := p1hnGM (q z).2.1 (fun y => GB (lf z) (gwIso_R y)) (GC (lf z)))
    hσ h1 z.2 (x' z) F Q K R
    (fun y => (hA y).trans (sm fun h => by rw [eA y (t1 y h)]; rfl))
    (fun y => (hB y).trans (sm fun h => by rw [eB y (t1 y (left_ne_zero_of_mul h))]; rfl))
    (fun y => (hC y).trans (sm fun h => by rw [eC y (t1 y h)]; rfl))
    (fun y => (hD' y).trans (sm fun h => by rw [eD y (t1 y (left_ne_zero_of_mul h))]; rfl))
    (fun y hy => (k1 y hy).trans (sm fun h =>
      congrArg (fun T => p1bxGaP T _ _ _ _ y) (nA y hy h).symm))
    (fun y hy => (k2 y hy).trans (sm fun h =>
      congrArg (fun T => p1bxGaM T _ _ _ _ y) (nB y hy h).symm))
    (fun y hy => (k3 y hy).trans (sm fun h =>
      congrArg (fun T => p1bxGaP T _ _ _ _ y) (nD y hy h).symm))
    (fun y hy => (k4 y hy).trans (sm fun h =>
      congrArg (fun T => p1bxGaM T _ _ _ _ y) (nC y hy h).symm))).cond Q Gc⟩
  rw [← p1buc10_sum hA0 hB0 hC0 hD0]
  exact ((hO₁ _ _ ((rA.add rB).add rn₁)).add (hO₂ _ _ (rC.add rn₂))).add (hO₃ _ _ rD)

end Core

end GWMemoir
