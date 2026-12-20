import GWMemoir.P1BunW2

/-!
# The zeros of the Cauchy–Riemann section on all nodal charts of a covering family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.9, 3.11,
Theorem 3.13 (p. 70), Section 4 and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The construction of `GWMemoir.p1bc_exists_cover` (with `GWMemoir.p1gb11_exists_cover`), with the
radii of all nodal charts also below the radii of the zeros: `rN s j ≤ p1bzRad` of the fitting
tree chart (as in `GWMemoir.p1bz_exists_cover`), `rT j ≤ p1bzRad D.CT`, `rC s j ≤ p1bwRad D.CC`
(the corner radii given by `GWMemoir.p1corner_exists_chart` cut before the covering argument
`GWMemoir.p1g2_C_cover`, which holds for any radii with `P1coRad`, `P1csgRad`).

* **`p1bw_exists_cover`**: for every `nT` a family with the conclusions of
  `GWMemoir.p1gb11_exists_cover`, the fits `P1GBNFit`, `P1GBTFit`, `P1GBCFit` and the three
  radius bounds;
* **`p1bwNodal`**: `P1GBNodal` on such a family, from `P1BWCGlued` alone (the zeros on
  `N_{s,j}`: `GWMemoir.p1bz6_zeros`; on `T_j`: `GWMemoir.p1bwT_zeros`; on `C_{s,j}`:
  `GWMemoir.p1bwC_zeros`); `p1bw_chartCR`: `P1GBChartCR` on all charts for it;
* **`p1bw_exists_nodal`**: for every `nT` a covering family `D` with fits `NF`, `TF`, `CF` such
  that for every `In`, `h322`, `P1BWCGlued CF In h322` gives `P1GBNodal D In h322`;
* `p1bw_exists_nodal_sat`: on a family with the smooth chart alone the hypotheses hold together.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- **A covering family fitting the constructions on all nodal charts, with the radii of the
zeros**: as `GWMemoir.p1bc_exists_cover`, with `rN s j ≤ p1bzRadF NF`, `rT j ≤ p1bwTRad TF` and
`rC s j ≤ p1bwCRad D`. -/
theorem p1bw_exists_cover (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      ∃ (NF : P1GBNFit D) (TF : P1GBTFit D) (_ : P1GBCFit D), (∀ s j, D.rN s j ≤ p1bzRadF NF) ∧
        (∀ j, D.rT j ≤ p1bwTRad TF) ∧ ∀ s j, D.rC s j ≤ p1bwCRad D := by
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
        r ≤ p1bwRad (p1gCC CC₀ CT) ntNodeDiscs_centre3 hbC :=
    fun y => by
    obtain ⟨r, hrI, hR, hD, -⟩ := HC (p1g2CentreD y) isCutoff_stdCutoff
    rw [← hCC] at hrI hR hD
    have hr' : 0 < min r (p1bwRad (p1gCC CC₀ CT) ntNodeDiscs_centre3 hbC) :=
      lt_min hR.pos (p1bwRad_pos _ _ _)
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


section Nodal

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  {CF : P1GBCFit D} (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bwCRad D)

/-- **`P1GBNodal` on all nodal charts** for radii below the radii of the zeros, under
`P1BWCGlued`. -/
def p1bwNodal (hgl : P1BWCGlued CF In h322) : P1GBNodal D In h322 :=
  p1bcNodal TF CF In h322 NF (p1bz6_zeros In h322 hrN) (p1bwT_zeros In h322 hrT)
    (p1bwC_zeros In h322 hrC hgl)

/-- **`P1GBChartCR` on all charts** for the data of `p1bwNodal`. -/
theorem p1bw_chartCR (hgl : P1BWCGlued CF In h322) :
    P1GBChartCR D In h322 (p1gbAllB (p1bwNodal In h322 hrN hrT hrC hgl))
      (p1gbAllG (p1bwNodal In h322 hrN hrT hrC hgl)) :=
  p1bc_chartCR TF CF In h322 NF (p1bz6_zeros In h322 hrN) (p1bwT_zeros In h322 hrT)
    (p1bwC_zeros In h322 hrC hgl)

end Nodal

/-- **`P1GBNodal` on a covering family from `P1BWCGlued` alone**: for every `nT` a family `D`
with the conclusions of `GWMemoir.p1gb11_exists_cover` and fits `NF`, `TF`, `CF` such that for
every `In`, `h322` the zeros hold on `N_{s,j}` and `T_j`, and `P1BWCGlued CF In h322` gives the
zeros on `C_{s,j}` and `P1GBNodal D In h322`. -/
theorem p1bw_exists_nodal (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      ∃ (NF : P1GBNFit D) (TF : P1GBTFit D) (CF : P1GBCFit D),
        ∀ (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)),
          P1GBNZeros NF In h322 ∧ P1GBTZeros TF In h322 ∧
            (P1BWCGlued CF In h322 → P1GBCZeros CF In h322 ∧ Nonempty (P1GBNodal D In h322)) := by
  obtain ⟨nN, nC, D, h1, h2, h3, h4, NF, TF, CF, hrN, hrT, hrC⟩ := p1bw_exists_cover nT
  exact ⟨nN, nC, D, h1, h2, h3, h4, NF, TF, CF, fun In h322 =>
    ⟨p1bz6_zeros In h322 hrN, p1bwT_zeros In h322 hrT, fun hgl =>
      ⟨p1bwC_zeros In h322 hrC hgl, ⟨p1bwNodal In h322 hrN hrT hrC hgl⟩⟩⟩⟩

/-- **The hypotheses of `p1bwNodal` hold together** on a family with the smooth chart alone
(`GWMemoir.p1bc_exists_fit`). -/
theorem p1bw_exists_nodal_sat :
    ∃ (D : P1GData2 0 0 0) (NF : P1GBNFit D) (TF : P1GBTFit D) (CF : P1GBCFit D)
      (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)),
      (∀ s j, D.rN s j ≤ p1bzRadF NF) ∧ (∀ j, D.rT j ≤ p1bwTRad TF) ∧
        (∀ s j, D.rC s j ≤ p1bwCRad D) ∧ P1BWCGlued CF In h322 := by
  obtain ⟨D, ⟨NF⟩, TF, CF⟩ := p1bc_exists_fit 0 0 0
  let In := p1g2_transIn_of_le D (Nat.zero_le _) (Nat.zero_le _)
  exact ⟨D, NF, TF, CF, In, p1g2_theorem_3_22_nil D In, fun _ j => j.elim0, fun j => j.elim0,
    fun _ j => j.elim0, p1bwC_glued_nil CF In _⟩

end GWMemoir
