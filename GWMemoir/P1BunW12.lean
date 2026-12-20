import GWMemoir.P1BunW3
import GWMemoir.P1BunW7

/-!
# The frame of the zeros on the corner charts of a covering family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.9, 3.11,
Theorem 3.13 (p. 70), Section 4 and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The zeros of `p1bcCg` over `(a₁, a₂) ≠ 0` on the corner charts `C_{s,j}` use the regularity of
the components of `exp_c(η)` on `chain3` (`GWMemoir.p1bw7_exists_chain3`), which holds for `‖η‖`
below a radius of the chart; the covering family is built with the corner radii below it as well.

* `p1bw12R7 C`: the radius of `GWMemoir.p1bw7_exists_chain3`; `p1bw12Rad D`: the minimum of
  `p1bwCRad D` and `p1bw12R7 D.CC`;
* `P1BW12Glued CF In h322`: as `GWMemoir.P1BWCGlued`, with the continuity of `∂̄` of the object
  in the second clause (as in `GWMemoir.P1GBCZeros`); **`p1bw12_of_glued`**,
  **`p1bw12_zeros`**: `P1GBCZeros` from `rC s j ≤ p1bwCRad D` and `P1BW12Glued`;
  `p1bw12_glued_nil`;
* **`p1bw12_exists_cover`**: as `GWMemoir.p1bw_exists_cover`, with `rC s j ≤ p1bw12Rad D`;
* **`p1bw12Nodal`**, `p1bw12_chartCR`: `P1GBNodal` and `P1GBChartCR` on such a family from
  `P1BW12Glued`; **`p1bw12_exists_nodal`**: for every `nT` a covering family `D` with fits `NF`,
  `TF`, `CF` and `rC s j ≤ p1bw12Rad D` such that `P1BW12Glued CF In h322` gives `P1GBCZeros` and
  `P1GBNodal D In h322`; `p1bw12_exists_nodal_sat`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The radii -/

/-- **The radius of the regularity of the components** on a chart on `chain3`
(`GWMemoir.p1bw7_exists_chain3`). -/
def p1bw12R7 (C : NTChart chain3 ntCentre3) : ℝ := (p1bw7_exists_chain3 C).choose

lemma p1bw12R7_pos (C : NTChart chain3 ntCentre3) : 0 < p1bw12R7 C :=
  (p1bw7_exists_chain3 C).choose_spec.1

/-- **The regularity of the components below `p1bw12R7 C`**: `P1bw7Cmp 1` for `‖x‖ < r`, and
`P1bw7Cmp ∞` at the smooth points with `‖x‖ < r`. -/
lemma p1bw12R7_spec (C : NTChart chain3 ntCentre3) :
    (∀ x : (ntEuSc C) 0, ‖x‖ < p1bw12R7 C →
        P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C x))) ∧
      ∀ x : (ntEuSc C) 0, x ∈ (ntEuSc C).smooth → ‖x‖ < p1bw12R7 C →
        P1bw7Cmp ∞ (ntExp ntCentre3 C.L (ntKEta C x)) :=
  (p1bw7_exists_chain3 C).choose_spec.2

/-- **The corner radius**: the minimum of `p1bwCRad D` and `p1bw12R7 D.CC`. -/
def p1bw12Rad {nN nT nC : ℕ} (D : P1GData2 nN nT nC) : ℝ := min (p1bwCRad D) (p1bw12R7 D.CC)

lemma p1bw12Rad_pos {nN nT nC : ℕ} (D : P1GData2 nN nT nC) : 0 < p1bw12Rad D :=
  lt_min (p1bwRad_pos _ _ _) (p1bw12R7_pos _)

lemma p1bw12Rad_le_C {nN nT nC : ℕ} (D : P1GData2 nN nT nC) : p1bw12Rad D ≤ p1bwCRad D :=
  min_le_left _ _

lemma p1bw12Rad_le_7 {nN nT nC : ℕ} (D : P1GData2 nN nT nC) : p1bw12Rad D ≤ p1bw12R7 D.CC :=
  min_le_right _ _

/-! ## 2. The zeros over `(a₁, a₂) ≠ 0`, with the continuity of `∂̄` -/

section C

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **The zeros over `(a₁, a₂) ≠ 0`** on the corner charts, with the continuity of `∂̄`: a
holomorphic object is a zero of `p1bcCg`, and at a smooth point a zero of `p1bcCg` whose object
has a continuous `∂̄` has a holomorphic object. -/
def P1BW12Glued : Prop :=
  ∀ (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O), x.down.1.1 ≠ 0 →
    (((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0 →
        p1bcCg CF In h322 s j x = 0) ∧
      (x.down.1.2 ∈ (ntEuSc D.CC).smooth → p1bcCg CF In h322 s j x = 0 →
        IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).u
          (((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd) →
        ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0)

variable {CF In h322} in
/-- `P1BWCGlued` gives `P1BW12Glued`. -/
theorem p1bw12_of_glued (hgl : P1BWCGlued CF In h322) : P1BW12Glued CF In h322 :=
  fun s j x h0 => ⟨(hgl s j x h0).1, fun hs h _ => (hgl s j x h0).2 hs h⟩

variable {CF} in
/-- **The zeros on the corner charts**: for radii `rC s j ≤ p1bwCRad D` and under
`P1BW12Glued`, `P1GBCZeros` holds. -/
theorem p1bw12_zeros (hrC : ∀ s j, D.rC s j ≤ p1bwCRad D) (hgl : P1BW12Glued CF In h322) :
    P1GBCZeros CF In h322 := fun s j x => by
  have hr := (p1bwC_norm_lt In h322 s j x).trans_le (hrC s j)
  by_cases h0 : x.down.1.1 = 0
  · exact ⟨p1bwC_hz0_zero CF In h322 s j x h0 hr,
      fun h hc => p1bwC_hz1_zero CF In h322 s j x h0 hr h hc⟩
  · exact ⟨(hgl s j x h0).1, fun h hc =>
      (hgl s j x h0).2 (p1bwC_eta_smooth_of_zero CF In h322 s j x h) h hc⟩

end C

/-- **`P1BW12Glued` holds when there is no corner chart.** -/
theorem p1bw12_glued_nil {nN nT : ℕ} {D : P1GData2 nN nT 0} (CF : P1GBCFit D)
    (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) :
    P1BW12Glued CF In h322 :=
  fun _ j => j.elim0

/-! ## 3. A covering family with the corner radii below `p1bw12Rad` -/

/-- **A covering family fitting the constructions on all nodal charts, with the radii of the
zeros and of the regularity of the components**: as `GWMemoir.p1bw_exists_cover`, with
`rC s j ≤ p1bw12Rad D`. -/
theorem p1bw12_exists_cover (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      ∃ (NF : P1GBNFit D) (TF : P1GBTFit D) (_ : P1GBCFit D), (∀ s j, D.rN s j ≤ p1bzRadF NF) ∧
        (∀ j, D.rT j ≤ p1bwTRad TF) ∧ ∀ s j, D.rC s j ≤ p1bw12Rad D := by
  obtain ⟨As, hAs, hcov⟩ := exists_atlas_openCores
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto As rfl
  obtain ⟨CT, hT1, -, hLT, -, hδT, ⟨esT, -⟩, hle, hiff, -, -⟩ := p1nb_D123
  have hE : P1TripObjE0 CT := fun v hv => ((hiff v).1 hv).2
  have hEc : P1TripEc CT := fun v hv hη => (hiff v).2 ⟨hv, hη⟩
  have hs1T : ∀ j, 1 ≤ (ntA2 CT).s0 j := fun j => (hT1 j).ge
  -- the corner chart and the corner centres
  obtain ⟨CC₀, hC1, hL, -, -, hδC, ⟨e, hσe⟩, -, -, HC⟩ := p1corner_exists_chart
  have hCC : p1gCC CC₀ CT = CC₀ := p1gCC_eq (hδC.trans hδT.symm)
  have hσC : P1gcSig (p1gCC CC₀ CT) := by rw [hCC]; exact p1gc_sig_of_eq e hσe
  have hC1' : ∀ j, (p1gCC CC₀ CT).A.s0 j = 1 := by rw [hCC]; exact hC1
  have hL' : (p1gCC CC₀ CT).L = p1NLoc := by rw [hCC]; exact hL
  have hbC : NTCapBall (p1gCC CC₀ CT) (ntPtdRad (p1gCC CC₀ CT) ntNodeDiscs_centre3) :=
    ntCapBall_p1NLoc _ hL' _
  have HC' : ∀ y : S2, ∃ r, ∃ (_ : P1coRad (p1gCC CC₀ CT) (p1g2CentreD y) r)
      (_ : P1csgRad (p1gCC CC₀ CT) r), r ≤ ntIdxRad (p1gCC CC₀ CT) ntNodeDiscs_centre3 ∧
        r ≤ min (p1bwRad (p1gCC CC₀ CT) ntNodeDiscs_centre3 hbC)
          (p1bw12R7 (p1gCC CC₀ CT)) :=
    fun y => by
    obtain ⟨r, hrI, hR, hD, -⟩ := HC (p1g2CentreD y) isCutoff_stdCutoff
    rw [← hCC] at hrI hR hD
    have hr' : 0 < min r (min (p1bwRad (p1gCC CC₀ CT) ntNodeDiscs_centre3 hbC)
        (p1bw12R7 (p1gCC CC₀ CT))) :=
      lt_min hR.pos (lt_min (p1bwRad_pos _ _ _) (p1bw12R7_pos _))
    exact ⟨_, hR.mono hr' (min_le_left _ _), ⟨hr', fun x hx => hD.2 x (hx.trans_le
      (min_le_left _ _))⟩, (min_le_left _ _).trans hrI, min_le_right _ _⟩
  choose rC hRC hDC hrCI hrCZ using HC'
  obtain ⟨tC, d₀, hd₀, Hcor⟩ := p1g2_C_cover (p1gCC CC₀ CT) hσC hC1' hL' isCutoff_stdCutoff
    rC hRC hDC
  have hε : (0 : ℝ) < d₀ / 4 := by positivity
  -- the charts at `D₁₂₃`
  obtain ⟨r₁, hR₁, hS₁⟩ := p1trip_exists_rad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
    (p1nb_dense CT) hs1T CT.hδ0 (CT.hδ 0) p1Std
  obtain ⟨ρ', hρ', hET⟩ := p1es_exists_tRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
    (p1nb_dense CT) hs1T p1Std hε
  have hs0T : ∀ o, CT.A.s0 o = 1 := fun o => hT1 o
  set rT := min (min r₁ ρ') (min (ntIdxRad CT ntNodeDiscs_centre2) (p1bzRad CT hLT hs0T))
    with hrTdef
  have hrT : 0 < rT := lt_min (lt_min hR₁.pos hρ')
    (lt_min (ntIdxRad_pos CT ntNodeDiscs_centre2) (p1bzRad_pos CT hLT hs0T))
  have hRT := hR₁.rad.mono hrT ((min_le_left _ _).trans (min_le_left _ _))
  have hST := p1es_sgSig_mono hS₁ ((min_le_left _ _).trans (min_le_left _ _) : rT ≤ r₁)
  have hET' := hET.mono ((min_le_left _ _).trans (min_le_right _ _) : rT ≤ ρ')
  -- the ghost-bubble charts
  obtain ⟨CN, hs0N, h1, -, hLN, hδN, hEuN, -, hmainN⟩ := p1gb10_chart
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
      r ≤ ntIdxRad CN ntNodeDiscs_centre2 ∧ r ≤ p1bzRad CN hLN hs0N := fun q => by
    obtain ⟨r₀, hR₀⟩ := p1nf_exists_rad hA CT.δ CT.h0 CT.hmono hDN hs1 CT.hδ0 (CT.hδ 0)
      (p1prop7CK hd₀ q)
    obtain ⟨ρ, hρ, hEN⟩ := p1es_exists_nRad hA CT.δ CT.h0 CT.hmono hDN hs0 (p1prop7CK hd₀ q) hε
    have hr : 0 < min (min r₀ (min r₂ ρ)) (min (ntIdxRad CN ntNodeDiscs_centre2)
        (p1bzRad CN hLN hs0N)) :=
      lt_min (lt_min hR₀.pos (lt_min hr₂ hρ))
        (lt_min (ntIdxRad_pos CN ntNodeDiscs_centre2) (p1bzRad_pos CN hLN hs0N))
    exact ⟨_, hR₀.mono hr ((min_le_left _ _).trans (min_le_left _ _)),
      hS₂.mono ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      hEN.mono ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  choose rN hRN hSN hEN hrI hrZ using HN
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
  have TF : P1GBTFit D :=
    ⟨hLT, esT, fun _ => (min_le_right _ _).trans (min_le_left _ _), fun _ => p1bc_lam_near⟩
  refine ⟨tN.card, tC.card, D, (p1g2_cover_iff D).2 fun p hp => ?_, fun _ j => hmid (fN j),
    p1prop7_ends D fun _ j => hmid (fN j), ⟨e, hσe⟩, F, TF, ⟨e, fun _ j => hrCI (fC j)⟩,
    fun _ j => hrZ (fN j), fun _ => (min_le_right _ _).trans (min_le_right _ _),
    fun _ j => hrCZ (fC j)⟩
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



/-! ## 4. `P1GBNodal` on the covering family -/

section Nodal

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  {CF : P1GBCFit D} (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bwCRad D)

/-- **`P1GBNodal` on all nodal charts** for radii below the radii of the zeros, under
`P1BW12Glued`. -/
def p1bw12Nodal (hgl : P1BW12Glued CF In h322) : P1GBNodal D In h322 :=
  p1bcNodal TF CF In h322 NF (p1bz6_zeros In h322 hrN) (p1bwT_zeros In h322 hrT)
    (p1bw12_zeros In h322 hrC hgl)

/-- **`P1GBChartCR` on all charts** for the data of `p1bw12Nodal`. -/
theorem p1bw12_chartCR (hgl : P1BW12Glued CF In h322) :
    P1GBChartCR D In h322 (p1gbAllB (p1bw12Nodal In h322 hrN hrT hrC hgl))
      (p1gbAllG (p1bw12Nodal In h322 hrN hrT hrC hgl)) :=
  p1bc_chartCR TF CF In h322 NF (p1bz6_zeros In h322 hrN) (p1bwT_zeros In h322 hrT)
    (p1bw12_zeros In h322 hrC hgl)

end Nodal

/-- **`P1GBNodal` on a covering family from `P1BW12Glued`**: for every `nT` a family `D` with
the conclusions of `GWMemoir.p1gb11_exists_cover`, fits `NF`, `TF`, `CF` and corner radii
`rC s j ≤ p1bw12Rad D`, such that for every `In`, `h322` the zeros hold on `N_{s,j}` and `T_j`,
and `P1BW12Glued CF In h322` gives the zeros on `C_{s,j}` and `P1GBNodal D In h322`. -/
theorem p1bw12_exists_nodal (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      ∃ (NF : P1GBNFit D) (TF : P1GBTFit D) (CF : P1GBCFit D),
        (∀ s j, D.rC s j ≤ p1bw12Rad D) ∧
        ∀ (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)),
          P1GBNZeros NF In h322 ∧ P1GBTZeros TF In h322 ∧
            (P1BW12Glued CF In h322 →
              P1GBCZeros CF In h322 ∧ Nonempty (P1GBNodal D In h322)) := by
  obtain ⟨nN, nC, D, h1, h2, h3, h4, NF, TF, CF, hrN, hrT, hrC⟩ := p1bw12_exists_cover nT
  have hrC' : ∀ s j, D.rC s j ≤ p1bwCRad D := fun s j => (hrC s j).trans (p1bw12Rad_le_C D)
  exact ⟨nN, nC, D, h1, h2, h3, h4, NF, TF, CF, hrC, fun In h322 =>
    ⟨p1bz6_zeros In h322 hrN, p1bwT_zeros In h322 hrT, fun hgl =>
      ⟨p1bw12_zeros In h322 hrC' hgl, ⟨p1bw12Nodal In h322 hrN hrT hrC' hgl⟩⟩⟩⟩

/-- **The hypotheses of `p1bw12Nodal` hold together** on a family with the smooth chart alone
(`GWMemoir.p1bc_exists_fit`). -/
theorem p1bw12_exists_nodal_sat :
    ∃ (D : P1GData2 0 0 0) (NF : P1GBNFit D) (TF : P1GBTFit D) (CF : P1GBCFit D)
      (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)),
      (∀ s j, D.rN s j ≤ p1bzRadF NF) ∧ (∀ j, D.rT j ≤ p1bwTRad TF) ∧
        (∀ s j, D.rC s j ≤ p1bw12Rad D) ∧ P1BW12Glued CF In h322 := by
  obtain ⟨D, ⟨NF⟩, TF, CF⟩ := p1bc_exists_fit 0 0 0
  let In := p1g2_transIn_of_le D (Nat.zero_le _) (Nat.zero_le _)
  exact ⟨D, NF, TF, CF, In, p1g2_theorem_3_22_nil D In, fun _ j => j.elim0, fun j => j.elim0,
    fun _ j => j.elim0, p1bw12_glued_nil CF In _⟩

end GWMemoir
