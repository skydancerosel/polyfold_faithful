import GWMemoir.P1Inp14
import GWMemoir.P1Inp17

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: a covering family whose corner charts reach
every node value

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.9, 3.11,
Theorem 3.13 (p. 70) and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The family of `GWMemoir.p1inu_cover2_of` with more corner charts: besides the corner centres of
`GWMemoir.p1g2_C_cover`, the centres `p1g2CentreD y` (node value `y`), `y` in a finite set whose
sets `p1invUC` cover `S²` (compactness of `S²`, `GWMemoir.p1invUC_mem_nhds`), with the same
radii.  On the tree charts `p1mob8CT`, `p1mob8CN`, `p1mob8CC` the chart on the chain is the same
for every family, so the region `K = p1invK D.CC` can be chosen before the family.

## Main results

* **`p1inv_cover3_of`**, **`p1inv_exists_cover3`**: the conclusions of `p1inu_cover2_of` and
  `P1InvCCov D`;
* **`p1inv_exists_cover`**: a family with `P1InuFar D NF`, `P1InuTCov D (p1invK D.CC)`,
  `P1InvCCov D` and `P1gcSig D.CC`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- **A covering family whose corner charts reach every node value**: the conclusions of
`GWMemoir.p1inu_cover2_of` and `P1InvCCov D`.  The corner centres are those of
`GWMemoir.p1g2_C_cover` together with the centres `p1g2CentreD y`, `y` in a finite set whose sets
`p1invUC` cover `S²`. -/
theorem p1inv_cover3_of (CT : NTChart sphTree2 ntCentre2) (hT1 : ∀ j, (ntA2 CT).s0 j = 1)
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
    {nK : ℕ} (R : P1InuKReg nK) (ρN : Fin 3 → p1Conf3 → ℝ) (hρN : ∀ s c, 0 < ρN s c)
    (ρT : p1Conf3 → ℝ) (hρT : ∀ c, 0 < ρT c) (ρC : Fin 3 → p1Conf3 → ℝ)
    (hρC : ∀ s c, 0 < ρC s c) :
    ∃ (nN nT nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      D.CT = CT ∧ D.CC₀ = CC₀ ∧
      ∃ (NF : P1GBNFit D) (_ : P1GBTFit D) (_ : P1GBCFit D), NF.C = CN ∧
        (∀ s j, D.rN s j ≤ ρN s (D.cN s j)) ∧ (∀ j, D.rT j ≤ ρT (D.cT j)) ∧
        (∀ s j, D.rC s j ≤ ρC s (D.κC s j)) ∧ P1InuFar D NF ∧
        P1InuTCov D (⋃ k, R.Λ k) ∧ P1InvCCov D := by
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
  -- finitely many corner centres whose sets `p1invUC` cover `S²`
  set UC : S2 → Set S2 := fun y => interior (p1invUC (p1gCC CC₀ CT) (p1g2CentreD y) (rC y))
    with hUCdef
  have hUC : ∀ y, y ∈ UC y := fun y => by
    have h := p1invUC_mem_nhds (p1gCC CC₀ CT) (p1g2CentreD y) (hrC y)
    rw [p1g2CentreD_pt2] at h
    exact mem_interior_iff_mem_nhds.2 h
  obtain ⟨tc, htc⟩ := isCompact_univ.elim_finite_subcover UC (fun _ => isOpen_interior)
    (fun y _ => mem_iUnion.2 ⟨y, hUC y⟩)
  set tC' : Finset S2 := tC ∪ tc with htC'
  have hε : (0 : ℝ) < d₀ / 4 := by positivity
  -- the charts at `D₁₂₃`: one radius at every centre `p1g2CentreD y`
  have HT : ∀ y : S2, ∃ r,
      P1NFRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) (p1g2CentreD y) r ∧
      P1NSGSig (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) p1nsgD r ∧
      P1esTRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) (p1g2CentreD y) r
        (d₀ / 4) ∧ r ≤ ntIdxRad CT ntNodeDiscs_centre2 ∧ r ≤ ρT (p1g2CentreD y) := fun y => by
    obtain ⟨r₁, hR₁, hS₁⟩ := p1trip_exists_rad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
      (p1nb_dense CT) hs1T CT.hδ0 (CT.hδ 0) (p1g2CentreD y)
    obtain ⟨ρ', hρ', hET⟩ := p1es_exists_tRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
      (p1nb_dense CT) hs1T (p1g2CentreD y) hε
    set rT := min (min (min r₁ ρ') (ntIdxRad CT ntNodeDiscs_centre2)) (ρT (p1g2CentreD y))
      with hrTdef
    have hrT : 0 < rT := lt_min (lt_min (lt_min hR₁.pos hρ')
      (ntIdxRad_pos CT ntNodeDiscs_centre2)) (hρT _)
    have hrT₁ : rT ≤ min r₁ ρ' := (min_le_left _ _).trans (min_le_left _ _)
    exact ⟨rT, hR₁.rad.mono hrT (hrT₁.trans (min_le_left _ _)),
      p1es_sgSig_mono hS₁ (hrT₁.trans (min_le_left _ _) : rT ≤ r₁),
      hET.mono (hrT₁.trans (min_le_right _ _) : rT ≤ ρ'),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  choose rTy hRTy hSTy hETy hrTI hrTM using HT
  -- finitely many centres whose sets `p1inuUT` cover `S²`
  set UT : S2 → Set S2 := fun y => interior (p1inuUT CT (p1g2CentreD y) (rTy y)) with hUTdef
  have hUT : ∀ y, y ∈ UT y := fun y => by
    have h := p1inuUT_mem_nhds CT (p1g2CentreD y) (hRTy y).pos
    rw [p1g2CentreD_pt2] at h
    exact mem_interior_iff_mem_nhds.2 h
  obtain ⟨tq, htq⟩ := isCompact_univ.elim_finite_subcover UT (fun _ => isOpen_interior)
    (fun y _ => mem_iUnion.2 ⟨y, hUT y⟩)
  set fT : Fin (nK * tq.card) → Fin nK × S2 := fun j =>
    ((finProdFinEquiv.symm j).1, (tq.equivFin.symm (finProdFinEquiv.symm j).2).1) with hfT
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
  set fC : Fin tC'.card → S2 := fun j => (tC'.equivFin.symm j).1 with hfC
  set fN : Fin tN'.card → P1g2K d₀ := fun j => (tN'.equivFin.symm j).1 with hfN
  have hdN : ∀ j, 2 * (d₀ / 4) + 2 * (d₀ / 4) ≤
      dist (p1Pt (p1prop7CK hd₀ (fN j)) 0) (p1Pt (p1prop7CK hd₀ (fN j)) 2) := fun j => by
    have := (fN j).2
    change d₀ ≤ dist (fN j).1.1 (fN j).1.2 at this
    change _ ≤ dist (fN j).1.1 (fN j).1.2
    linarith
  let D : P1GData2 tN'.card (nK * tq.card) tC'.card := {
    As := As, hAs := hAs, hcov := hcov, GS := GS, δs := CT.δ, h0s := CT.h0,
    hmonos := CT.hmono, hδs := CT.hδ0, CT := CT, hle := hle, hE := hE, hEc := hEc,
    hT1 := hT1, A := ntA2 CN, hA := hA, hDN := hDN, hG := hG, hσ := hσ, h1 := h1,
    cN := fun _ j => p1prop7CK hd₀ (fN j), rN := fun _ j => rN (fN j),
    hRN := fun _ j => hRN (fN j), hSN := fun _ j => hSN (fN j),
    lT := fun j => R.l (fT j).1, ΛT := fun j => R.Λ (fT j).1,
    hΛT := fun j => R.hΛ (fT j).1, κT := fun j => R.κ (fT j).1,
    cT := fun j => p1g2CentreD (fT j).2, rT := fun j => rTy (fT j).2, ρT := fun _ => 1,
    hRT := fun j => hRTy (fT j).2, hST := fun j => hSTy (fT j).2,
    hΛo := fun j => R.ho (fT j).1, hκT := fun j => R.hκ (fT j).1, hρT := fun _ => one_pos,
    CC₀ := CC₀, hC1 := hC1', hL := hL', κC := fun _ j => p1g2CentreD (fC j),
    rC := fun _ j => rC (fC j), hRC := fun _ j => hRC (fC j), hDC := fun _ j => hDC (fC j),
    εN := d₀ / 4, εT := d₀ / 4, hEN := fun _ j => hEN (fN j), hET := fun j => hETy (fT j).2,
    hdNN := fun _ j => hdN j, hdNT := fun _ j => hdN j }
  let F : P1GBNFit D :=
    { C := CN, hA := rfl, hδ := hδT.trans hδN.symm, hs0 := hs0N, hL := hLN, hE := hEuN,
      hrR := fun _ j => hrI (fN j), hmain := fun he => hmainN he }
  refine ⟨tN'.card, nK * tq.card, tC'.card, D, (p1g2_cover_iff D).2 fun p hp => ?_,
    fun _ j => hmid (fN j),
    p1prop7_ends D fun _ j => hmid (fN j), ⟨e, hσe⟩, rfl, rfl, F,
    ⟨hLT, esT, fun j => hrTI (fT j).2, fun j => R.h1 (fT j).1⟩,
    ⟨e, fun _ j => hrCI (fC j)⟩, rfl, fun s j => hrM (fN j) s, fun j => hrTM (fT j).2,
    ⟨fun s j => hrCM (fC j) s, ?_, ?_, ?_⟩⟩
  rotate_left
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
  · -- the node values and the cross-ratios of the regions
    intro q κ hκ
    obtain ⟨k, hk⟩ := mem_iUnion.1 hκ
    obtain ⟨y, hy, hq⟩ := mem_iUnion₂.1 (htq (mem_univ q))
    have hfj : fT (finProdFinEquiv (k, tq.equivFin ⟨y, hy⟩)) = (k, y) := by
      simp only [hfT, Equiv.symm_apply_apply]
    refine ⟨finProdFinEquiv (k, tq.equivFin ⟨y, hy⟩), ?_⟩
    change κ ∈ R.Λ (fT (finProdFinEquiv (k, tq.equivFin ⟨y, hy⟩))).1 ∧
      q ∈ p1inuUT CT (p1g2CentreD (fT (finProdFinEquiv (k, tq.equivFin ⟨y, hy⟩))).2)
        (rTy (fT (finProdFinEquiv (k, tq.equivFin ⟨y, hy⟩))).2)
    rw [hfj]
    exact ⟨hk, interior_subset hq⟩
  · -- the node values reached by the corner charts
    intro s q
    obtain ⟨y, hy, hq⟩ := mem_iUnion₂.1 (htc (mem_univ q))
    obtain ⟨j, hfj⟩ : ∃ j, fC j = y :=
      ⟨tC'.equivFin ⟨y, Finset.mem_union_right _ hy⟩, by
        change (tC'.equivFin.symm (tC'.equivFin ⟨y, Finset.mem_union_right _ hy⟩)).1 = y
        rw [Equiv.symm_apply_apply]⟩
    refine ⟨j, ?_⟩
    change q ∈ p1invUC (p1gCC CC₀ CT) (p1g2CentreD (fC j)) (rC (fC j))
    rw [hfj]
    exact interior_subset hq
  obtain ⟨m, X, Y, rfl⟩ := p1g2_eq_cfg_of_not_conf hp
  by_cases hXY : dist X Y < d₀
  · -- a corner chart
    obtain ⟨y, hy, H⟩ := Hcor X Y hXY
    obtain ⟨j, hfj⟩ : ∃ j, fC j = y :=
      ⟨tC'.equivFin ⟨y, Finset.mem_union_left _ hy⟩, by
        change (tC'.equivFin.symm (tC'.equivFin ⟨y, Finset.mem_union_left _ hy⟩)).1 = y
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

/-- **`p1inv_cover3_of` on the tree charts `p1mob8CT`, `p1mob8CN`, `p1mob8CC`.** -/
theorem p1inv_exists_cover3 {nK : ℕ} (R : P1InuKReg nK) (ρN : Fin 3 → p1Conf3 → ℝ)
    (hρN : ∀ s c, 0 < ρN s c) (ρT : p1Conf3 → ℝ) (hρT : ∀ c, 0 < ρT c)
    (ρC : Fin 3 → p1Conf3 → ℝ) (hρC : ∀ s c, 0 < ρC s c) :
    ∃ (nN nT nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      D.CT = p1mob8CT ∧ D.CC₀ = p1mob8CC ∧
      ∃ (NF : P1GBNFit D) (_ : P1GBTFit D) (_ : P1GBCFit D), NF.C = p1mob8CN ∧
        (∀ s j, D.rN s j ≤ ρN s (D.cN s j)) ∧ (∀ j, D.rT j ≤ ρT (D.cT j)) ∧
        (∀ s j, D.rC s j ≤ ρC s (D.κC s j)) ∧ P1InuFar D NF ∧
        P1InuTCov D (⋃ k, R.Λ k) ∧ P1InvCCov D := by
  obtain ⟨hT1, -, hLT, -, hδT, ⟨esT, -⟩, hle, hiff, -, -⟩ := p1nb_D123.choose_spec
  obtain ⟨hC1, hL, -, -, hδC, ⟨e, hσe⟩, -, -, HC⟩ := p1corner_exists_chart.choose_spec
  obtain ⟨hs0N, h1, -, hLN, hδN, hEuN, -, hmainN⟩ := p1gb10_chart.choose_spec
  exact p1inv_cover3_of p1nb_D123.choose hT1 hLT hδT esT hle (fun v hv => ((hiff v).1 hv).2)
    (fun v hv hη => (hiff v).2 ⟨hv, hη⟩) p1corner_exists_chart.choose hC1 hL hδC e hσe
    (fun κ => by
      obtain ⟨r, hrI, hR, hD, -⟩ := HC κ isCutoff_stdCutoff
      exact ⟨r, hrI, hR, hD⟩)
    p1gb10_chart.choose hs0N h1 hLN hδN hEuN hmainN R ρN hρN ρT hρT ρC hρC

/-- **The chart on the chain of the families on the tree charts `p1mob8CT`, `p1mob8CC`.** -/
abbrev p1invCC : NTChart chain3 ntCentre3 := p1gCC p1mob8CC p1mob8CT

/-- **A covering family whose charts at `D₁₂₃` reach every node value and every cross-ratio of
`p1invK D.CC` and whose corner charts reach every node value**, with the zeros far from the
diagonal reached by the ghost-bubble charts (`P1InuFar D NF`) and the stabilization points of the
chart on the chain at `e₀`, `e₁` (`P1gcSig D.CC`). -/
theorem p1inv_exists_cover (ρN : Fin 3 → p1Conf3 → ℝ)
    (hρN : ∀ s c, 0 < ρN s c) (ρT : p1Conf3 → ℝ) (hρT : ∀ c, 0 < ρT c)
    (ρC : Fin 3 → p1Conf3 → ℝ) (hρC : ∀ s c, 0 < ρC s c) :
    ∃ (nN nT nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      D.CT = p1mob8CT ∧ D.CC₀ = p1mob8CC ∧
      ∃ (NF : P1GBNFit D) (_ : P1GBTFit D) (_ : P1GBCFit D), NF.C = p1mob8CN ∧
        (∀ s j, D.rN s j ≤ ρN s (D.cN s j)) ∧ (∀ j, D.rT j ≤ ρT (D.cT j)) ∧
        (∀ s j, D.rC s j ≤ ρC s (D.κC s j)) ∧ P1InuFar D NF ∧
        P1InuTCov D (p1invK D.CC) ∧ P1InvCCov D ∧ P1gcSig D.CC := by
  obtain ⟨h0, h1⟩ := p1invK_ne p1invCC
  obtain ⟨nK, R, hKR⟩ := p1inu_exists_kReg (p1invK_compact p1invCC) h0 h1
  obtain ⟨nN, nT, nC, D, h1', h2, h3, ⟨e, hσe⟩, h5, h6, NF, TF, CF, h7, h8, h9, h10, h11, h12,
    h13⟩ := p1inv_exists_cover3 R ρN hρN ρT hρT ρC hρC
  have hCC : D.CC = p1invCC := by
    change p1gCC D.CC₀ D.CT = _
    rw [h5, h6]
  refine ⟨nN, nT, nC, D, h1', h2, h3, ⟨e, hσe⟩, h5, h6, NF, TF, CF, h7, h8, h9, h10, h11,
    fun q κ hκ => h12 q κ (hKR (by rw [← hCC]; exact hκ)), h13, ?_⟩
  exact p1gc_sig_of_eq (C := D.CC) e hσe

end GWMemoir
