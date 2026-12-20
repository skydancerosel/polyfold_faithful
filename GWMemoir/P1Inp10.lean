import GWMemoir.P1Inp9
import GWMemoir.P1Mob8

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: a covering family whose ghost-bubble charts
reach the nodal zeros far from the diagonal

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.9, 3.11,
Theorem 3.13 (p. 70) and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The construction of `GWMemoir.p1mob8_cover_of` takes the centres `p1prop7CK q`, `q` in the
compact set `K = {(X, Y) | d₀ ≤ d(X, Y)}`, with radii `r(q)` chosen from `q` alone, and keeps the
finitely many centres of `GWMemoir.p1prop7_N_cover`.  The sets `p1inuU CN (p1prop7CK q) r(q)` are
neighbourhoods of `q` (`GWMemoir.p1inuU_mem_nhds`, since `p1prop7CK q` has the values `q.1`,
`q.2` at `e₀`, `e₂`), so finitely many of their interiors cover `K`; adding these centres to the
ghost-bubble charts gives a family with the same conclusions in which every pair at distance at
least `d₀ = 4 εN` is reached by `p1inuU` of a chart of every stratum.

## Main results

* **`p1inu_cover_of`**: `GWMemoir.p1mob8_cover_of` with the additional conclusion
  `P1InuFar D NF`;
* **`p1inu_exists_cover`**: the same on the tree charts `p1mob8CT`, `p1mob8CN`, `p1mob8CC`
  (`GWMemoir.p1mob8_exists_cover` with `P1InuFar D NF`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- **A covering family on given tree charts whose ghost-bubble charts reach the pairs far from
the diagonal**: the conclusions of `GWMemoir.p1mob8_cover_of` for positive radius bounds
`ρN s c`, `ρT c`, `ρC s c`, and `P1InuFar D NF`: every pair at distance at least `4 εN` lies in
`p1inuU NF.C c_{s,j} r_{s,j}` for some chart `N_{s,j}` of every stratum `s`.  The ghost-bubble
centres are those of `GWMemoir.p1prop7_N_cover` together with finitely many centres
`p1prop7CK q` whose sets `p1inuU` cover `{d₀ ≤ d(X, Y)}`. -/
theorem p1inu_cover_of (CT : NTChart sphTree2 ntCentre2) (hT1 : ∀ j, (ntA2 CT).s0 j = 1)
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
        (∀ s j, D.rC s j ≤ ρC s (D.κC s j)) ∧ P1InuFar D NF := by
  classical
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
  -- the ghost-bubble centres of the zeros far from the diagonal
  set K : Set (S2 × S2) := {q | d₀ ≤ dist q.1 q.2} with hK
  have hKc : IsCompact K :=
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
  set U : P1g2K d₀ → Set (S2 × S2) := fun q => interior (p1inuU CN (p1prop7CK hd₀ q) (rN q))
    with hU
  have hKU : K ⊆ ⋃ q, U q := fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, mem_interior_iff_mem_nhds.2
    (p1inuU_mem_nhds CN (p1prop7CK hd₀ ⟨q, hq⟩) (hRN ⟨q, hq⟩).pos)⟩
  obtain ⟨t', ht'⟩ := hKc.elim_finite_subcover U (fun _ => isOpen_interior) hKU
  set tN' : Finset (P1g2K d₀) := tN ∪ t' with htN'
  have hmid : ∀ q : P1g2K d₀, d₀ / 4 < dist (p1Pt (p1prop7CK hd₀ q) 1) (p1Pt (p1prop7CK hd₀ q) 0) :=
    fun q => p1prop7CK_mid hd₀ q
  -- the indices
  set fC : Fin tC.card → S2 := fun j => (tC.equivFin.symm j).1 with hfC
  set fN : Fin tN'.card → P1g2K d₀ := fun j => (tN'.equivFin.symm j).1 with hfN
  have hdN : ∀ j, 2 * (d₀ / 4) + 2 * (d₀ / 4) ≤
      dist (p1Pt (p1prop7CK hd₀ (fN j)) 0) (p1Pt (p1prop7CK hd₀ (fN j)) 2) := fun j => by
    have := (fN j).2
    change d₀ ≤ dist (fN j).1.1 (fN j).1.2 at this
    change _ ≤ dist (fN j).1.1 (fN j).1.2
    linarith
  let D : P1GData2 tN'.card nT tC.card := {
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
  refine ⟨tN'.card, tC.card, D, (p1g2_cover_iff D).2 fun p hp => ?_, fun _ j => hmid (fN j),
    p1prop7_ends D fun _ j => hmid (fN j), ⟨e, hσe⟩, rfl, rfl, F,
    ⟨hLT, esT, fun _ => (min_le_left _ _).trans (min_le_right _ _), fun _ => p1bc_lam_near⟩,
    ⟨e, fun _ j => hrCI (fC j)⟩, rfl, fun s j => hrM (fN j) s, fun _ => min_le_right _ _,
    ⟨fun s j => hrCM (fC j) s, ?_⟩⟩
  swap
  · -- the pairs far from the diagonal
    intro X Y hXY s
    have hXY' : (X, Y) ∈ K := by
      change 4 * (d₀ / 4) ≤ dist X Y at hXY
      change d₀ ≤ dist X Y
      linarith
    obtain ⟨q, hq, hUq⟩ := mem_iUnion₂.1 (ht' hXY')
    obtain ⟨j, hfj⟩ : ∃ j, fN j = q :=
      ⟨tN'.equivFin ⟨q, Finset.mem_union_right _ hq⟩, by
        change (tN'.equivFin.symm (tN'.equivFin ⟨q, Finset.mem_union_right _ hq⟩)).1 = q
        rw [Equiv.symm_apply_apply]⟩
    refine ⟨j, ?_⟩
    change (X, Y) ∈ p1inuU CN (p1prop7CK hd₀ (fN j)) (rN (fN j))
    rw [hfj]
    exact interior_subset hUq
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
      ⟨tN'.equivFin ⟨q, Finset.mem_union_left _ hq⟩, by
        change (tN'.equivFin.symm (tN'.equivFin ⟨q, Finset.mem_union_left _ hq⟩)).1 = q
        rw [Equiv.symm_apply_apply]⟩
    subst hfj
    obtain ⟨s, hs⟩ := p1g2_main_surj m
    subst hs
    obtain ⟨z, hz⟩ := H s
    exact ⟨.N s j, by simp, z, p1g2_objEv_of hz⟩

/-- **The covering family of `GWMemoir.p1mob8_exists_cover` with the zeros far from the
diagonal**: the family of `p1inu_cover_of` on the tree charts `p1mob8CT`, `p1mob8CN`, `p1mob8CC`,
with all the conclusions of `GWMemoir.p1mob8_exists_cover` and `P1InuFar D NF`. -/
theorem p1inu_exists_cover (nT : ℕ) (ρN : Fin 3 → p1Conf3 → ℝ) (hρN : ∀ s c, 0 < ρN s c)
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
        (∀ s j, D.rC s j ≤ ρC s (D.κC s j)) ∧ P1InuFar D NF := by
  obtain ⟨hT1, -, hLT, -, hδT, ⟨esT, -⟩, hle, hiff, -, -⟩ := p1nb_D123.choose_spec
  obtain ⟨hC1, hL, -, -, hδC, ⟨e, hσe⟩, -, -, HC⟩ := p1corner_exists_chart.choose_spec
  obtain ⟨hs0N, h1, -, hLN, hδN, hEuN, -, hmainN⟩ := p1gb10_chart.choose_spec
  exact p1inu_cover_of p1nb_D123.choose hT1 hLT hδT esT hle (fun v hv => ((hiff v).1 hv).2)
    (fun v hv hη => (hiff v).2 ⟨hv, hη⟩) p1corner_exists_chart.choose hC1 hL hδC e hσe
    (fun κ => by
      obtain ⟨r, hrI, hR, hD, -⟩ := HC κ isCutoff_stdCutoff
      exact ⟨r, hrI, hR, hD⟩)
    p1gb10_chart.choose hs0N h1 hLN hδN hEuN hmainN nT ρN hρN ρT hρT ρC hρC

end GWMemoir
