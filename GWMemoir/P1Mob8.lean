import GWMemoir.P1BunC4

/-!
# One covering family for every choice of radius bounds

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.9, 3.11,
Theorem 3.13 (p. 70) and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The covering families of `GWMemoir.p1bc_exists_cover`, `GWMemoir.p1bz_exists_cover`,
`GWMemoir.p1bw_exists_cover`, `GWMemoir.p1g19_exists_cover` and `GWMemoir.p1mob5_exists_cover`
differ only in the bounds by which the radii of the nodal charts are cut before the covering
argument (`GWMemoir.p1g2_C_cover`, `GWMemoir.p1prop7_N_cover`), which holds for every choice of
positive radii.  These bounds depend on the tree charts of the construction (the chart `CT` at
`D₁₂₃`, the chart `CN` of the ghost-bubble charts, the chain chart `CC₀`) and on the centres of
the charts, not on the radii.  Here the three tree charts are chosen once and for all:

* `p1mob8CT`, `p1mob8CN`, `p1mob8CC`: the charts of `GWMemoir.p1nb_D123`,
  `GWMemoir.p1gb10_chart`, `GWMemoir.p1corner_exists_chart`;
* `p1mob8Min3`: the minimum of three numbers;
* **`p1mob8_exists_cover`**: for all positive bounds `ρN s c`, `ρT c`, `ρC s c` (functions of the
  stratum `s` and the centre `c` of a chart) a family `D : P1GData2 nN nT nC` with the
  conclusions of `GWMemoir.p1bc_exists_cover` (`P1G2Cover D`, `εN < d(c₁, c₀)`, the field `ends`
  of `P1G2Proper`, the corner constraints at `σ = (A e₀, A e₁)`, the fits `P1GBNFit`, `P1GBTFit`,
  `P1GBCFit`), built on the chosen charts (`D.CT = p1mob8CT`, `D.CC₀ = p1mob8CC`,
  `NF.C = p1mob8CN`), with `rN s j ≤ ρN s (cN s j)`, `rT j ≤ ρT (cT j)` and
  `rC s j ≤ ρC s (κC s j)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The chosen tree charts -/

/-- **The chart at `D₁₂₃`** of the construction (`GWMemoir.p1nb_D123`). -/
def p1mob8CT : NTChart sphTree2 ntCentre2 := p1nb_D123.choose

/-- **The tree chart of the ghost-bubble charts** (`GWMemoir.p1gb10_chart`). -/
def p1mob8CN : NTChart sphTree2 ntCentre2 := p1gb10_chart.choose

/-- **The chain chart of the corner charts** (`GWMemoir.p1corner_exists_chart`). -/
def p1mob8CC : NTChart chain3 ntCentre3 := p1corner_exists_chart.choose

/-- The minimum of three numbers. -/
def p1mob8Min3 (f : Fin 3 → ℝ) : ℝ := min (f 0) (min (f 1) (f 2))

lemma p1mob8Min3_pos {f : Fin 3 → ℝ} (h : ∀ s, 0 < f s) : 0 < p1mob8Min3 f :=
  lt_min (h 0) (lt_min (h 1) (h 2))

lemma p1mob8Min3_le (f : Fin 3 → ℝ) (s : Fin 3) : p1mob8Min3 f ≤ f s := by
  fin_cases s
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-! ## 2. The covering family -/

/-- **A covering family on given tree charts for every choice of positive radius bounds**: for
positive bounds `ρN s c`, `ρT c`, `ρC s c` (functions of the stratum and of the centre of a
chart), a family `D : P1GData2 nN nT nC` with the conclusions of `GWMemoir.p1bc_exists_cover`,
built on the given tree charts `CT`, `CN`, `CC₀`, whose radii satisfy `rN s j ≤ ρN s (cN s j)`,
`rT j ≤ ρT (cT j)` and `rC s j ≤ ρC s (κC s j)`.  The construction is that of
`GWMemoir.p1bc_exists_cover`, with the radius of every chart cut by the bounds at its centre
(the minimum over the three strata) before the covering argument. -/
theorem p1mob8_cover_of (CT : NTChart sphTree2 ntCentre2) (hT1 : ∀ j, (ntA2 CT).s0 j = 1)
    (hLT : CT.L = p1NLoc) (hδT : CT.δ = nodeWeights) (esT : CT.s = 2) (hle : P1NBLe CT)
    (hE : P1TripObjE0 CT) (hEc : P1TripEc CT)
    (CC₀ : NTChart chain3 ntCentre3) (hC1 : ∀ j, CC₀.A.s0 j = 1) (hL : CC₀.L = p1NLoc)
    (hδC : CC₀.δ = nodeWeights) (e : CC₀.s = 2) (hσe : CC₀.σ = ntSig3 ∘ Fin.cast e)
    (HC : ∀ κ : p1Conf3, ∃ r, r ≤ ntIdxRad CC₀ ntNodeDiscs_centre3 ∧
      ∃ (_ : P1coRad CC₀ κ r), P1csgRad CC₀ r)
    (CN : NTChart sphTree2 ntCentre2) (hs0N : ∀ o, CN.A.s0 o = 1) (h1 : ∀ j, (ntA2 CN).s0 j = 1)
    (hLN : CN.L = p1NLoc) (hδN : CN.δ = nodeWeights)
    (hEuN : ntEu CN = p1NEu (p1nb_isStdNeck CN) CN.δ CN.h0 CN.hmono)
    (hmainN : ∀ {e : Fin sphTree2.k → (sectionSc CN.A CN.δ CN.h0 CN.hmono (ntPart_secDense CN)) 0},
      (∀ j, e j ∈ (sectionSc CN.A CN.δ CN.h0 CN.hmono (ntPart_secDense CN)).smooth) →
      NTFinMainOf CN ntNodeDiscs_centre2 (ntFillG CN ntNodeDiscs_centre2 e) 6 6 4)
    (nT : ℕ) (ρN : Fin 3 → p1Conf3 → ℝ) (hρN : ∀ s c, 0 < ρN s c)
    (ρT : p1Conf3 → ℝ) (hρT : ∀ c, 0 < ρT c) (ρC : Fin 3 → p1Conf3 → ℝ)
    (hρC : ∀ s c, 0 < ρC s c) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      D.CT = CT ∧ D.CC₀ = CC₀ ∧
      ∃ (NF : P1GBNFit D) (_ : P1GBTFit D) (_ : P1GBCFit D), NF.C = CN ∧
        (∀ s j, D.rN s j ≤ ρN s (D.cN s j)) ∧ (∀ j, D.rT j ≤ ρT (D.cT j)) ∧
        ∀ s j, D.rC s j ≤ ρC s (D.κC s j) := by
  obtain ⟨As, hAs, hcov⟩ := exists_atlas_openCores
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto As rfl
  have hs1T : ∀ j, 1 ≤ (ntA2 CT).s0 j := fun j => (hT1 j).ge
  -- the corner chart and the corner centres
  have hCC : p1gCC CC₀ CT = CC₀ := p1gCC_eq (hδC.trans hδT.symm)
  have hσC : P1gcSig (p1gCC CC₀ CT) := by rw [hCC]; exact p1gc_sig_of_eq e hσe
  have hC1' : ∀ j, (p1gCC CC₀ CT).A.s0 j = 1 := by rw [hCC]; exact hC1
  have hL' : (p1gCC CC₀ CT).L = p1NLoc := by rw [hCC]; exact hL
  have HC' : ∀ y : S2, ∃ r, ∃ (_ : P1coRad (p1gCC CC₀ CT) (p1g2CentreD y) r)
      (_ : P1csgRad (p1gCC CC₀ CT) r), r ≤ ntIdxRad (p1gCC CC₀ CT) ntNodeDiscs_centre3 :=
    fun y => by
    obtain ⟨r, hrI, hR, hD⟩ := HC (p1g2CentreD y)
    rw [hCC]
    exact ⟨r, hR, hD, hrI⟩
  choose rC₀ hRC₀ hDC₀ hrCI₀ using HC'
  set rC : S2 → ℝ := fun y => min (rC₀ y) (p1mob8Min3 fun s => ρC s (p1g2CentreD y))
    with hrCdef
  have hrC : ∀ y, 0 < rC y := fun y =>
    lt_min (hRC₀ y).pos (p1mob8Min3_pos fun s => hρC s _)
  have hRC : ∀ y, P1coRad (p1gCC CC₀ CT) (p1g2CentreD y) (rC y) := fun y =>
    (hRC₀ y).mono (hrC y) (min_le_left _ _)
  have hDC : ∀ y, P1csgRad (p1gCC CC₀ CT) (rC y) := fun y =>
    P1csgRad.mono' _ (hDC₀ y) (hrC y) (min_le_left _ _)
  have hrCI : ∀ y, rC y ≤ ntIdxRad (p1gCC CC₀ CT) ntNodeDiscs_centre3 := fun y =>
    (min_le_left _ _).trans (hrCI₀ y)
  have hrCM : ∀ y s, rC y ≤ ρC s (p1g2CentreD y) := fun y s =>
    (min_le_right _ _).trans (p1mob8Min3_le _ s)
  obtain ⟨tC, d₀, hd₀, Hcor⟩ := p1g2_C_cover (p1gCC CC₀ CT) hσC hC1' hL' isCutoff_stdCutoff
    rC hRC hDC
  have hε : (0 : ℝ) < d₀ / 4 := by positivity
  -- the charts at `D₁₂₃`
  obtain ⟨r₁, hR₁, hS₁⟩ := p1trip_exists_rad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
    (p1nb_dense CT) hs1T CT.hδ0 (CT.hδ 0) p1Std
  obtain ⟨ρ', hρ', hET⟩ := p1es_exists_tRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
    (p1nb_dense CT) hs1T p1Std hε
  set rT := min (min (min r₁ ρ') (ntIdxRad CT ntNodeDiscs_centre2)) (ρT p1Std) with hrTdef
  have hrT : 0 < rT := lt_min (lt_min (lt_min hR₁.pos hρ') (ntIdxRad_pos CT ntNodeDiscs_centre2))
    (hρT _)
  have hrT₁ : rT ≤ min r₁ ρ' := (min_le_left _ _).trans (min_le_left _ _)
  have hRT := hR₁.rad.mono hrT (hrT₁.trans (min_le_left _ _))
  have hST := p1es_sgSig_mono hS₁ (hrT₁.trans (min_le_left _ _) : rT ≤ r₁)
  have hET' := hET.mono (hrT₁.trans (min_le_right _ _) : rT ≤ ρ')
  -- the ghost-bubble charts
  have hA : IsStdNeck (ntA2 CN) := p1nb_isStdNeck CN
  have hG : GlueCharts (ntA2 CN) := p1nb_glueCharts CN
  have hσ : P1NSigDisc (ntA2 CN) := p1nb_sigDisc CN
  have hDN : P1NDense hA CT.δ CT.h0 CT.hmono := p1n_dense hA CT.δ CT.h0 CT.hmono hG CT.hδ CT.hδ0
  have hs1 : ∀ j, 1 ≤ (ntA2 CN).s0 j := fun j => (h1 j).ge
  have hs0 : ∀ j, 0 ≤ (ntA2 CN).s0 j := fun j => by rw [h1 j]; norm_num
  obtain ⟨r₂, hr₂, hS₂⟩ := p1np_exists_sigRad hA CT.δ CT.h0 CT.hmono hDN hs0
  have HN : ∀ q : P1g2K d₀, ∃ r, P1NFRad hA CT.δ CT.h0 CT.hmono hDN (p1prop7CK hd₀ q) r ∧
      P1NPSig hA CT.δ CT.h0 CT.hmono hDN r ∧
      P1esNRad hA CT.δ CT.h0 CT.hmono hDN (p1prop7CK hd₀ q) r (d₀ / 4) ∧
      r ≤ ntIdxRad CN ntNodeDiscs_centre2 ∧ ∀ s, r ≤ ρN s (p1prop7CK hd₀ q) := fun q => by
    obtain ⟨r₀, hR₀⟩ := p1nf_exists_rad hA CT.δ CT.h0 CT.hmono hDN hs1 CT.hδ0 (CT.hδ 0)
      (p1prop7CK hd₀ q)
    obtain ⟨ρ, hρ, hEN⟩ := p1es_exists_nRad hA CT.δ CT.h0 CT.hmono hDN hs0 (p1prop7CK hd₀ q) hε
    set m : ℝ := p1mob8Min3 fun s => ρN s (p1prop7CK hd₀ q) with hm
    have hm0 : 0 < m := p1mob8Min3_pos fun s => hρN s _
    set r := min (min (min r₀ (min r₂ ρ)) (ntIdxRad CN ntNodeDiscs_centre2)) m with hrdef
    have hr : 0 < r :=
      lt_min (lt_min (lt_min hR₀.pos (lt_min hr₂ hρ)) (ntIdxRad_pos CN ntNodeDiscs_centre2)) hm0
    have hr₁ : r ≤ min r₀ (min r₂ ρ) := (min_le_left _ _).trans (min_le_left _ _)
    exact ⟨r, hR₀.mono hr (hr₁.trans (min_le_left _ _)),
      hS₂.mono (hr₁.trans ((min_le_right _ _).trans (min_le_left _ _))),
      hEN.mono (hr₁.trans ((min_le_right _ _).trans (min_le_right _ _))),
      (min_le_left _ _).trans (min_le_right _ _),
      fun s => (min_le_right _ _).trans (p1mob8Min3_le _ s)⟩
  choose rN hRN hSN hEN hrI hrM using HN
  obtain ⟨tN, Hnod⟩ := p1prop7_N_cover hA CT.δ CT.h0 CT.hmono hDN hG hσ CT.hδ0 isCutoff_stdCutoff h1
    (CT.hδ 0) hd₀ rN hRN hSN
  have hmid : ∀ q : P1g2K d₀, d₀ / 4 < dist (p1Pt (p1prop7CK hd₀ q) 1) (p1Pt (p1prop7CK hd₀ q) 0) :=
    fun q => p1prop7CK_mid hd₀ q
  -- the indices
  set fC : Fin tC.card → S2 := fun j => (tC.equivFin.symm j).1 with hfC
  set fN : Fin tN.card → P1g2K d₀ := fun j => (tN.equivFin.symm j).1 with hfN
  have hdN : ∀ j, 2 * (d₀ / 4) + 2 * (d₀ / 4) ≤
      dist (p1Pt (p1prop7CK hd₀ (fN j)) 0) (p1Pt (p1prop7CK hd₀ (fN j)) 2) := fun j => by
    have := (fN j).2
    change d₀ ≤ dist (fN j).1.1 (fN j).1.2 at this
    change _ ≤ dist (fN j).1.1 (fN j).1.2
    linarith
  let D : P1GData2 tN.card nT tC.card := {
    As := As, hAs := hAs, hcov := hcov, GS := GS, δs := CT.δ, h0s := CT.h0,
    hmonos := CT.hmono, hδs := CT.hδ0, CT := CT, hle := hle, hE := hE, hEc := hEc,
    hT1 := hT1, A := ntA2 CN, hA := hA, hDN := hDN, hG := hG, hσ := hσ, h1 := h1,
    cN := fun _ j => p1prop7CK hd₀ (fN j), rN := fun _ j => rN (fN j),
    hRN := fun _ j => hRN (fN j), hSN := fun _ j => hSN (fN j),
    lT := fun _ => 1, ΛT := fun _ => (p1trcLam : Set ℂ),
    hΛT := fun _ => p1tu_lam_sub, κT := fun _ => -1, cT := fun _ => p1Std,
    rT := fun _ => rT, ρT := fun _ => 1, hRT := fun _ => hRT, hST := fun _ => hST,
    hΛo := fun _ => p1trcLam.isOpen, hκT := fun _ => p1trcLam_mem, hρT := fun _ => one_pos,
    CC₀ := CC₀, hC1 := hC1', hL := hL', κC := fun _ j => p1g2CentreD (fC j),
    rC := fun _ j => rC (fC j), hRC := fun _ j => hRC (fC j), hDC := fun _ j => hDC (fC j),
    εN := d₀ / 4, εT := d₀ / 4, hEN := fun _ j => hEN (fN j), hET := fun _ => hET',
    hdNN := fun _ j => hdN j, hdNT := fun _ j => hdN j }
  let F : P1GBNFit D :=
    { C := CN, hA := rfl, hδ := hδT.trans hδN.symm, hs0 := hs0N, hL := hLN, hE := hEuN,
      hrR := fun _ j => hrI (fN j), hmain := fun he => hmainN he }
  refine ⟨tN.card, tC.card, D, (p1g2_cover_iff D).2 fun p hp => ?_, fun _ j => hmid (fN j),
    p1prop7_ends D fun _ j => hmid (fN j), ⟨e, hσe⟩, rfl, rfl, F,
    ⟨hLT, esT, fun _ => (min_le_left _ _).trans (min_le_right _ _), fun _ => p1bc_lam_near⟩,
    ⟨e, fun _ j => hrCI (fC j)⟩, rfl, fun s j => hrM (fN j) s, fun _ => min_le_right _ _,
    fun s j => hrCM (fC j) s⟩
  obtain ⟨m, X, Y, rfl⟩ := p1g2_eq_cfg_of_not_conf hp
  by_cases hXY : dist X Y < d₀
  · -- a corner chart
    obtain ⟨y, hy, H⟩ := Hcor X Y hXY
    obtain ⟨j, hfj⟩ : ∃ j, fC j = y :=
      ⟨tC.equivFin ⟨y, hy⟩, by
        change (tC.equivFin.symm (tC.equivFin ⟨y, hy⟩)).1 = y
        rw [Equiv.symm_apply_apply]⟩
    subst hfj
    obtain ⟨z, hz⟩ := H m
    exact ⟨.C m j, by simp, z, p1g2_objEv_of hz⟩
  · -- a ghost-bubble chart
    obtain ⟨q, hq, H⟩ := Hnod X Y (not_lt.1 hXY)
    obtain ⟨j, hfj⟩ : ∃ j, fN j = q :=
      ⟨tN.equivFin ⟨q, hq⟩, by
        change (tN.equivFin.symm (tN.equivFin ⟨q, hq⟩)).1 = q
        rw [Equiv.symm_apply_apply]⟩
    subst hfj
    obtain ⟨s, hs⟩ := p1g2_main_surj m
    subst hs
    obtain ⟨z, hz⟩ := H s
    exact ⟨.N s j, by simp, z, p1g2_objEv_of hz⟩

/-- **A covering family for every choice of positive radius bounds**: for positive bounds
`ρN s c`, `ρT c`, `ρC s c` (functions of the stratum and of the centre of a chart), a family
`D : P1GData2 nN nT nC` with the conclusions of `GWMemoir.p1bc_exists_cover`, built on the tree
charts `p1mob8CT`, `p1mob8CN`, `p1mob8CC`, whose radii satisfy `rN s j ≤ ρN s (cN s j)`,
`rT j ≤ ρT (cT j)` and `rC s j ≤ ρC s (κC s j)` (`p1mob8_cover_of`). -/
theorem p1mob8_exists_cover (nT : ℕ) (ρN : Fin 3 → p1Conf3 → ℝ) (hρN : ∀ s c, 0 < ρN s c)
    (ρT : p1Conf3 → ℝ) (hρT : ∀ c, 0 < ρT c) (ρC : Fin 3 → p1Conf3 → ℝ)
    (hρC : ∀ s c, 0 < ρC s c) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      D.CT = p1mob8CT ∧ D.CC₀ = p1mob8CC ∧
      ∃ (NF : P1GBNFit D) (_ : P1GBTFit D) (_ : P1GBCFit D), NF.C = p1mob8CN ∧
        (∀ s j, D.rN s j ≤ ρN s (D.cN s j)) ∧ (∀ j, D.rT j ≤ ρT (D.cT j)) ∧
        ∀ s j, D.rC s j ≤ ρC s (D.κC s j) := by
  obtain ⟨hT1, -, hLT, -, hδT, ⟨esT, -⟩, hle, hiff, -, -⟩ := p1nb_D123.choose_spec
  obtain ⟨hC1, hL, -, -, hδC, ⟨e, hσe⟩, -, -, HC⟩ := p1corner_exists_chart.choose_spec
  obtain ⟨hs0N, h1, -, hLN, hδN, hEuN, -, hmainN⟩ := p1gb10_chart.choose_spec
  exact p1mob8_cover_of p1nb_D123.choose hT1 hLT hδT esT hle (fun v hv => ((hiff v).1 hv).2)
    (fun v hv hη => (hiff v).2 ⟨hv, hη⟩) p1corner_exists_chart.choose hC1 hL hδC e hσe
    (fun κ => by
      obtain ⟨r, hrI, hR, hD, -⟩ := HC κ isCutoff_stdCutoff
      exact ⟨r, hrI, hR, hD⟩)
    p1gb10_chart.choose hs0N h1 hLN hδN hEuN hmainN nT ρN hρN ρT hρT ρC hρC

/-- **The hypotheses of `p1mob8_exists_cover` are met**: constant positive bounds. -/
theorem p1mob8_bounds_hyps :
    (∀ (_ : Fin 3) (_ : p1Conf3), (0 : ℝ) < 1) ∧ (∀ _ : p1Conf3, (0 : ℝ) < 1) :=
  ⟨fun _ _ => one_pos, fun _ => one_pos⟩

end GWMemoir
