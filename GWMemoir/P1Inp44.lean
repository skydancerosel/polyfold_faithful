import GWMemoir.P1Fin2
import GWMemoir.P1Inp43

/-!
# A covering family whose corner charts reach the pairs of values near the small diagonal

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.9, 3.11,
Theorem 3.13 (p. 70) and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The covering families of `GWMemoir.P1Fin1` with one more condition: for sets `W κ r ⊆ S² × S²`
which are neighbourhoods of `(κ₂, κ₂)`, the corner charts of the family reach every pair `(x, y)`
with `d(x, y) < 4 ε_N` through `W`.  With `W = p1ijWC` this is `P1IjNear D`
(`GWMemoir.P1Inp43`).

## Main results

* **`p1ij_cover_of`**, `p1ij_exists_cover2`, `p1ij_exists_cover_K`: the covering families with
  the sets `W`;
* **`p1ij_exists_fam`**: a family `F : P1FinFam` with `P1IjNear F.D`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- **A covering family as in `p1fin_cover_of` whose corner charts reach the pairs of values
below the distance `4 εN`**: for sets `W κ r ⊆ S² × S²` which are neighbourhoods of `(κ₂, κ₂)` for
`r > 0`, the corner centres contain finitely many centres `p1g2CentreD y` whose sets `W` cover the
diagonal, and `4 εN` is at most a distance below which the pairs lie in their union. -/
theorem p1ij_cover_of (CT : NTChart sphTree2 ntCentre2) (hT1 : ∀ j, (ntA2 CT).s0 j = 1)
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
    (hρC : ∀ s c, 0 < ρC s c) (dC : p1Conf3 → ℝ) (hdC : ∀ c, 0 < dC c)
    (W : p1Conf3 → ℝ → Set (S2 × S2)) (hW : ∀ c r, 0 < r → W c r ∈ 𝓝 (p1Pt c 2, p1Pt c 2)) :
    ∃ (nN nT nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      D.CT = CT ∧ D.CC₀ = CC₀ ∧
      ∃ (NF : P1GBNFit D) (_ : P1GBTFit D) (_ : P1GBCFit D), NF.C = CN ∧
        (∀ s j, D.rN s j ≤ ρN s (D.cN s j)) ∧ (∀ j, D.rT j ≤ ρT (D.cT j)) ∧
        (∀ s j, D.rC s j ≤ ρC s (D.κC s j)) ∧ P1InuFar D NF ∧
        P1InuTCov D (⋃ k, R.Λ k) ∧ P1InvCCov D ∧
        (∀ s j, 4 * D.εN ≤ dC (D.κC s j)) ∧
        ∀ (s : Fin 3) (X Y : S2), dist X Y < 4 * D.εN →
          ∃ j, (X, Y) ∈ W (D.κC s j) (D.rC s j) := by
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
  obtain ⟨tC, d₃, hd₃, Hcor₀⟩ := p1g2_C_cover (p1gCC CC₀ CT) hσC hC1' hL' isCutoff_stdCutoff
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
  -- finitely many corner centres whose sets `W` cover the diagonal
  set UW : S2 → Set (S2 × S2) := fun y => interior (W (p1g2CentreD y) (rC y)) with hUWdef
  have hUW : ∀ y, (y, y) ∈ UW y := fun y => by
    have h := hW (p1g2CentreD y) (rC y) (hrC y)
    rw [p1g2CentreD_pt2] at h
    exact mem_interior_iff_mem_nhds.2 h
  have hKd : IsCompact {q : S2 × S2 | q.1 = q.2} :=
    (isClosed_eq continuous_fst continuous_snd).isCompact
  obtain ⟨tw, htw⟩ := hKd.elim_finite_subcover UW (fun _ => isOpen_interior) (by
    rintro ⟨x, y⟩ hxy
    change x = y at hxy
    subst hxy
    exact mem_iUnion.2 ⟨x, hUW x⟩)
  obtain ⟨d₂, hd₂, Hw₀⟩ := hKd.exists_thickening_subset_open
    (isOpen_biUnion fun y (_ : y ∈ tw) => (isOpen_interior : IsOpen (UW y))) htw
  have Hw : ∀ X Y : S2, dist X Y < d₂ → ∃ y ∈ tw, (X, Y) ∈ W (p1g2CentreD y) (rC y) :=
    fun X Y hXY => by
    have hm : (X, Y) ∈ thickening d₂ {q : S2 × S2 | q.1 = q.2} := by
      refine mem_thickening_iff.2 ⟨(X, X), rfl, ?_⟩
      rw [Prod.dist_eq, dist_self, dist_comm Y X]
      exact max_lt hd₂ hXY
    obtain ⟨y, hy, hq⟩ := mem_iUnion₂.1 (Hw₀ hm)
    exact ⟨y, hy, interior_subset hq⟩
  set d₀ : ℝ := min d₃ d₂ with hd₀def
  have hd₀ : 0 < d₀ := lt_min hd₃ hd₂
  have Hcor := fun X Y (h : dist X Y < d₀) => Hcor₀ X Y (h.trans_le (min_le_left _ _))
  set tC' : Finset S2 := tC ∪ (tc ∪ tw) with htC'
  -- the distance below which the corner charts are used, below `dC` at the corner centres
  set d₁ : ℝ := (insert d₀ (tC'.image fun y => dC (p1g2CentreD y))).min'
    (Finset.insert_nonempty _ _) with hd₁def
  have hd₁ : 0 < d₁ := by
    rcases Finset.mem_insert.1 (Finset.min'_mem _ (Finset.insert_nonempty d₀
      (tC'.image fun y => dC (p1g2CentreD y)))) with h | h
    · rw [hd₁def, h]; exact hd₀
    · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 h
      rw [hd₁def, ← hy]; exact hdC _
  have hd₁₀ : d₁ ≤ d₀ := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hd₁C : ∀ y ∈ tC', d₁ ≤ dC (p1g2CentreD y) := fun y hy =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy))
  clear_value d₁
  have hε : (0 : ℝ) < d₁ / 4 := by positivity
  -- the charts at `D₁₂₃`: one radius at every centre `p1g2CentreD y`
  have HT : ∀ y : S2, ∃ r,
      P1NFRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) (p1g2CentreD y) r ∧
      P1NSGSig (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) p1nsgD r ∧
      P1esTRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) (p1g2CentreD y) r
        (d₁ / 4) ∧ r ≤ ntIdxRad CT ntNodeDiscs_centre2 ∧ r ≤ ρT (p1g2CentreD y) := fun y => by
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
  have HN : ∀ q : P1g2K d₁, ∃ r, P1NFRad hA CT.δ CT.h0 CT.hmono hDN (p1prop7CK hd₁ q) r ∧
      P1NPSig hA CT.δ CT.h0 CT.hmono hDN r ∧
      P1esNRad hA CT.δ CT.h0 CT.hmono hDN (p1prop7CK hd₁ q) r (d₁ / 4) ∧
      r ≤ ntIdxRad CN ntNodeDiscs_centre2 ∧ ∀ s, r ≤ ρN s (p1prop7CK hd₁ q) := fun q => by
    obtain ⟨r₀, hR₀⟩ := p1nf_exists_rad hA CT.δ CT.h0 CT.hmono hDN hs1 CT.hδ0 (CT.hδ 0)
      (p1prop7CK hd₁ q)
    obtain ⟨ρ, hρ, hEN⟩ := p1es_exists_nRad hA CT.δ CT.h0 CT.hmono hDN hs0 (p1prop7CK hd₁ q) hε
    set m : ℝ := p1mob8Min3 fun s => ρN s (p1prop7CK hd₁ q) with hm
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
    (CT.hδ 0) hd₁ rN hRN hSN
  -- the ghost-bubble centres of the zeros far from the diagonal
  set K : Set (S2 × S2) := {q | d₁ ≤ dist q.1 q.2} with hK
  have hKc : IsCompact K :=
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
  set U : P1g2K d₁ → Set (S2 × S2) := fun q => interior (p1inuU CN (p1prop7CK hd₁ q) (rN q))
    with hU
  have hKU : K ⊆ ⋃ q, U q := fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, mem_interior_iff_mem_nhds.2
    (p1inuU_mem_nhds CN (p1prop7CK hd₁ ⟨q, hq⟩) (hRN ⟨q, hq⟩).pos)⟩
  obtain ⟨t', ht'⟩ := hKc.elim_finite_subcover U (fun _ => isOpen_interior) hKU
  set tN' : Finset (P1g2K d₁) := tN ∪ t' with htN'
  have hmid : ∀ q : P1g2K d₁, d₁ / 4 < dist (p1Pt (p1prop7CK hd₁ q) 1) (p1Pt (p1prop7CK hd₁ q) 0) :=
    fun q => p1prop7CK_mid hd₁ q
  -- the indices
  set fC : Fin tC'.card → S2 := fun j => (tC'.equivFin.symm j).1 with hfC
  set fN : Fin tN'.card → P1g2K d₁ := fun j => (tN'.equivFin.symm j).1 with hfN
  have hdN : ∀ j, 2 * (d₁ / 4) + 2 * (d₁ / 4) ≤
      dist (p1Pt (p1prop7CK hd₁ (fN j)) 0) (p1Pt (p1prop7CK hd₁ (fN j)) 2) := fun j => by
    have := (fN j).2
    change d₁ ≤ dist (fN j).1.1 (fN j).1.2 at this
    change _ ≤ dist (fN j).1.1 (fN j).1.2
    linarith
  let D : P1GData2 tN'.card (nK * tq.card) tC'.card := {
    As := As, hAs := hAs, hcov := hcov, GS := GS, δs := CT.δ, h0s := CT.h0,
    hmonos := CT.hmono, hδs := CT.hδ0, CT := CT, hle := hle, hE := hE, hEc := hEc,
    hT1 := hT1, A := ntA2 CN, hA := hA, hDN := hDN, hG := hG, hσ := hσ, h1 := h1,
    cN := fun _ j => p1prop7CK hd₁ (fN j), rN := fun _ j => rN (fN j),
    hRN := fun _ j => hRN (fN j), hSN := fun _ j => hSN (fN j),
    lT := fun j => R.l (fT j).1, ΛT := fun j => R.Λ (fT j).1,
    hΛT := fun j => R.hΛ (fT j).1, κT := fun j => R.κ (fT j).1,
    cT := fun j => p1g2CentreD (fT j).2, rT := fun j => rTy (fT j).2, ρT := fun _ => 1,
    hRT := fun j => hRTy (fT j).2, hST := fun j => hSTy (fT j).2,
    hΛo := fun j => R.ho (fT j).1, hκT := fun j => R.hκ (fT j).1, hρT := fun _ => one_pos,
    CC₀ := CC₀, hC1 := hC1', hL := hL', κC := fun _ j => p1g2CentreD (fC j),
    rC := fun _ j => rC (fC j), hRC := fun _ j => hRC (fC j), hDC := fun _ j => hDC (fC j),
    εN := d₁ / 4, εT := d₁ / 4, hEN := fun _ j => hEN (fN j), hET := fun j => hETy (fT j).2,
    hdNN := fun _ j => hdN j, hdNT := fun _ j => hdN j }
  let F : P1GBNFit D :=
    { C := CN, hA := rfl, hδ := hδT.trans hδN.symm, hs0 := hs0N, hL := hLN, hE := hEuN,
      hrR := fun _ j => hrI (fN j), hmain := fun he => hmainN he }
  refine ⟨tN'.card, nK * tq.card, tC'.card, D, (p1g2_cover_iff D).2 fun p hp => ?_,
    fun _ j => hmid (fN j),
    p1prop7_ends D fun _ j => hmid (fN j), ⟨e, hσe⟩, rfl, rfl, F,
    ⟨hLT, esT, fun j => hrTI (fT j).2, fun j => R.h1 (fT j).1⟩,
    ⟨e, fun _ j => hrCI (fC j)⟩, rfl, fun s j => hrM (fN j) s, fun j => hrTM (fT j).2,
    ⟨fun s j => hrCM (fC j) s, ?_, ?_, ?_, fun s j => ?_, ?_⟩⟩
  rotate_left
  · -- the pairs far from the diagonal
    intro X Y hXY s
    have hXY' : (X, Y) ∈ K := by
      change 4 * (d₁ / 4) ≤ dist X Y at hXY
      change d₁ ≤ dist X Y
      linarith
    obtain ⟨q, hq, hUq⟩ := mem_iUnion₂.1 (ht' hXY')
    obtain ⟨j, hfj⟩ : ∃ j, fN j = q :=
      ⟨tN'.equivFin ⟨q, Finset.mem_union_right _ hq⟩, by
        change (tN'.equivFin.symm (tN'.equivFin ⟨q, Finset.mem_union_right _ hq⟩)).1 = q
        rw [Equiv.symm_apply_apply]⟩
    refine ⟨j, ?_⟩
    change (X, Y) ∈ p1inuU CN (p1prop7CK hd₁ (fN j)) (rN (fN j))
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
      ⟨tC'.equivFin ⟨y, Finset.mem_union_right _ (Finset.mem_union_left _ hy)⟩, by
        change (tC'.equivFin.symm (tC'.equivFin
          ⟨y, Finset.mem_union_right _ (Finset.mem_union_left _ hy)⟩)).1 = y
        rw [Equiv.symm_apply_apply]⟩
    refine ⟨j, ?_⟩
    change q ∈ p1invUC (p1gCC CC₀ CT) (p1g2CentreD (fC j)) (rC (fC j))
    rw [hfj]
    exact interior_subset hq
  · -- the corner centres
    change 4 * (d₁ / 4) ≤ dC (p1g2CentreD (fC j))
    have := hd₁C (fC j) (tC'.equivFin.symm j).2
    linarith
  · -- the pairs of values near the diagonal
    intro s X Y hXY
    have hXY' : dist X Y < d₂ := by
      change dist X Y < 4 * (d₁ / 4) at hXY
      have h2 : d₀ ≤ d₂ := min_le_right _ _
      linarith
    obtain ⟨y, hy, hq⟩ := Hw X Y hXY'
    obtain ⟨j, hfj⟩ : ∃ j, fC j = y :=
      ⟨tC'.equivFin ⟨y, Finset.mem_union_right _ (Finset.mem_union_right _ hy)⟩, by
        change (tC'.equivFin.symm (tC'.equivFin
          ⟨y, Finset.mem_union_right _ (Finset.mem_union_right _ hy)⟩)).1 = y
        rw [Equiv.symm_apply_apply]⟩
    refine ⟨j, ?_⟩
    change (X, Y) ∈ W (p1g2CentreD (fC j)) (rC (fC j))
    rw [hfj]
    exact hq
  obtain ⟨m, X, Y, rfl⟩ := p1g2_eq_cfg_of_not_conf hp
  by_cases hXY : dist X Y < d₁
  · -- a corner chart
    obtain ⟨y, hy, H⟩ := Hcor X Y (hXY.trans_le hd₁₀)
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

/-- **`p1ij_cover_of` on the tree charts `p1mob8CT`, `p1mob8CN`, `p1mob8CC`.** -/
theorem p1ij_exists_cover2 {nK : ℕ} (R : P1InuKReg nK) (ρN : Fin 3 → p1Conf3 → ℝ)
    (hρN : ∀ s c, 0 < ρN s c) (ρT : p1Conf3 → ℝ) (hρT : ∀ c, 0 < ρT c)
    (ρC : Fin 3 → p1Conf3 → ℝ) (hρC : ∀ s c, 0 < ρC s c) (dC : p1Conf3 → ℝ)
    (hdC : ∀ c, 0 < dC c)
    (W : p1Conf3 → ℝ → Set (S2 × S2)) (hW : ∀ c r, 0 < r → W c r ∈ 𝓝 (p1Pt c 2, p1Pt c 2)) :
    ∃ (nN nT nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      D.CT = p1mob8CT ∧ D.CC₀ = p1mob8CC ∧
      ∃ (NF : P1GBNFit D) (_ : P1GBTFit D) (_ : P1GBCFit D), NF.C = p1mob8CN ∧
        (∀ s j, D.rN s j ≤ ρN s (D.cN s j)) ∧ (∀ j, D.rT j ≤ ρT (D.cT j)) ∧
        (∀ s j, D.rC s j ≤ ρC s (D.κC s j)) ∧ P1InuFar D NF ∧
        P1InuTCov D (⋃ k, R.Λ k) ∧ P1InvCCov D ∧
        (∀ s j, 4 * D.εN ≤ dC (D.κC s j)) ∧
        ∀ (s : Fin 3) (X Y : S2), dist X Y < 4 * D.εN →
          ∃ j, (X, Y) ∈ W (D.κC s j) (D.rC s j) := by
  obtain ⟨hT1, -, hLT, -, hδT, ⟨esT, -⟩, hle, hiff, -, -⟩ := p1nb_D123.choose_spec
  obtain ⟨hC1, hL, -, -, hδC, ⟨e, hσe⟩, -, -, HC⟩ := p1corner_exists_chart.choose_spec
  obtain ⟨hs0N, h1, -, hLN, hδN, hEuN, -, hmainN⟩ := p1gb10_chart.choose_spec
  exact p1ij_cover_of p1nb_D123.choose hT1 hLT hδT esT hle (fun v hv => ((hiff v).1 hv).2)
    (fun v hv hη => (hiff v).2 ⟨hv, hη⟩) p1corner_exists_chart.choose hC1 hL hδC e hσe
    (fun κ => by
      obtain ⟨r, hrI, hR, hD, -⟩ := HC κ isCutoff_stdCutoff
      exact ⟨r, hrI, hR, hD⟩)
    p1gb10_chart.choose hs0N h1 hLN hδN hEuN hmainN R ρN hρN ρT hρT ρC hρC dC hdC W hW

/-- **A covering family whose charts at `D₁₂₃` reach every node value and every cross-ratio of a
compact set `K` off `{0, 1}`, whose corner charts reach every node value, with
`4 εN ≤ dC(κ_{s,j})`** (`p1inu_exists_kReg`, `p1ij_exists_cover2`). -/
theorem p1ij_exists_cover_K {K : Set ℂ} (hK : IsCompact K) (h0 : (0 : ℂ) ∉ K)
    (h1 : (1 : ℂ) ∉ K) (ρN : Fin 3 → p1Conf3 → ℝ)
    (hρN : ∀ s c, 0 < ρN s c) (ρT : p1Conf3 → ℝ) (hρT : ∀ c, 0 < ρT c)
    (ρC : Fin 3 → p1Conf3 → ℝ) (hρC : ∀ s c, 0 < ρC s c) (dC : p1Conf3 → ℝ)
    (hdC : ∀ c, 0 < dC c)
    (W : p1Conf3 → ℝ → Set (S2 × S2)) (hW : ∀ c r, 0 < r → W c r ∈ 𝓝 (p1Pt c 2, p1Pt c 2)) :
    ∃ (nN nT nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      D.CT = p1mob8CT ∧ D.CC₀ = p1mob8CC ∧
      ∃ (NF : P1GBNFit D) (_ : P1GBTFit D) (_ : P1GBCFit D), NF.C = p1mob8CN ∧
        (∀ s j, D.rN s j ≤ ρN s (D.cN s j)) ∧ (∀ j, D.rT j ≤ ρT (D.cT j)) ∧
        (∀ s j, D.rC s j ≤ ρC s (D.κC s j)) ∧ P1InuFar D NF ∧ P1InuTCov D K ∧
        P1InvCCov D ∧ (∀ s j, 4 * D.εN ≤ dC (D.κC s j)) ∧
        ∀ (s : Fin 3) (X Y : S2), dist X Y < 4 * D.εN →
          ∃ j, (X, Y) ∈ W (D.κC s j) (D.rC s j) := by
  obtain ⟨nK, R, hKR⟩ := p1inu_exists_kReg hK h0 h1
  obtain ⟨nN, nT, nC, D, h1', h2, h3, h4, h5, h6, NF, TF, CF, h7, h8, h9, h10, h11, h12, h13,
    h14⟩ := p1ij_exists_cover2 R ρN hρN ρT hρT ρC hρC dC hdC W hW
  exact ⟨nN, nT, nC, D, h1', h2, h3, h4, h5, h6, NF, TF, CF, h7, h8, h9, h10, h11,
    fun q κ hκ => h12 q κ (hKR hκ), h13, h14⟩

/-- The stabilization points of the chart `p1invCC` on the chain lie at `e₀`, `e₁`. -/
lemma p1ij_sig_CC : P1gcSig p1invCC := by
  obtain ⟨-, -, -, -, -, ⟨e, hσe⟩, -, -, -⟩ := p1corner_exists_chart.choose_spec
  exact p1gc_sig_of_eq (C := p1invCC) e hσe

/-- **`p1fin_exists_cover` with `P1IjNear D`**: the same conditions on a family whose corner
charts reach the pairs of values at distance `< 4 ε_N`. -/
theorem p1ij_exists_cover :
    ∃ (nN nT nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      D.CT = p1mob8CT ∧ D.CC₀ = p1mob8CC ∧
      ∃ (NF : P1GBNFit D) (TF : P1GBTFit D) (_ : P1GBCFit D),
        (∀ s j, D.rN s j ≤ p1bzRadF NF) ∧ (∀ j, D.rT j ≤ p1bwTRad TF) ∧
        (∀ s j, D.rC s j ≤ p1bw12Rad D) ∧ P1Mob4Rad D ∧
        P1Ori5Rad NF ∧ (∀ s j, D.rC s j ≤ p1oricNear D.CC ntNodeDiscs_centre3) ∧
        P1InuFar D NF ∧
        (∀ s j, D.rC s j ≤ p1orieR10 D.CC) ∧ (∀ s j, D.rC s j ≤ p1orieR01 D.CC (D.κC s j)) ∧
        (∀ s j, 4 * D.εN ≤ p1orieD10 D.CC (D.κC s j)) ∧
        P1InuTCov D (p1orieK (p1oricNear D.CC ntNodeDiscs_centre3)) ∧
        P1InuTCov D (p1invK D.CC) ∧ P1InvCCov D ∧ (∀ i, P1g10CChartsOne D i) ∧ P1IjNear D := by
  have hσC : P1gcSig p1invCC := p1ij_sig_CC
  obtain ⟨gN, hgN, gT, hgT, gC, hgC, HG⟩ := p1g59_exists_radii
  obtain ⟨nN, nT, nC, D, hc1, h2, -, h4, hCT, hCC, NF, TF, CF, hNC, hrN0, hrT0, hrCe0, hF, hTC,
    hCCov, hdC, hWn⟩ := p1ij_exists_cover_K p1finK_compact p1finK_zero p1finK_one
      (fun s c => min (p1ori5RhoN s c) gN) (fun s c => lt_min (p1ori5RhoN_pos s c) hgN)
      (fun c => min (p1ori5RhoT c) gT) (fun c => lt_min (p1ori5RhoT_pos c) hgT)
      (fun s c => min (p1orieRhoC s c) gC) (fun s c => lt_min (p1orieRhoC_pos s c) hgC)
      (p1orieD10 (p1gCC p1mob8CC p1mob8CT)) (p1orieD10_pos _)
      (p1ijWC p1invCC) (fun c _ hr => p1ijWC_mem_nhds p1invCC c hσC hr)
  have hrN : ∀ s j, D.rN s j ≤ p1ori5RhoN s (D.cN s j) :=
    fun s j => (hrN0 s j).trans (min_le_left _ _)
  have hrT : ∀ j, D.rT j ≤ p1ori5RhoT (D.cT j) := fun j => (hrT0 j).trans (min_le_left _ _)
  have hrCe : ∀ s j, D.rC s j ≤ p1orieRhoC s (D.κC s j) :=
    fun s j => (hrCe0 s j).trans (min_le_left _ _)
  have hG := HG D h4 hCT hCC NF hNC (fun s j => (hrN0 s j).trans (min_le_right _ _))
    (fun j => (hrT0 j).trans (min_le_right _ _)) (fun s j => (hrCe0 s j).trans (min_le_right _ _))
  have hrC : ∀ s j, D.rC s j ≤ p1oricRhoC s (D.κC s j) :=
    fun s j => (hrCe s j).trans (min_le_left _ _)
  have hrC5 : ∀ s j, D.rC s j ≤ p1ori5RhoC s (D.κC s j) :=
    fun s j => (hrC s j).trans (min_le_left _ _)
  have hrN9 : ∀ s j, D.rN s j ≤ p1mob9RhoN s (D.cN s j) :=
    fun s j => (hrN s j).trans (min_le_left _ _)
  have hrT9 : ∀ j, D.rT j ≤ p1mob9RhoT (D.cT j) := fun j => (hrT j).trans (min_le_left _ _)
  have hrC9 : ∀ s j, D.rC s j ≤ p1mob9RhoC s (D.κC s j) :=
    fun s j => (hrC5 s j).trans (min_le_left _ _)
  have eCC := p1mob9_CC_eq hCT hCC
  have eCC' : D.CC = p1invCC := by
    change p1gCC D.CC₀ D.CT = _
    rw [hCT, hCC]
  refine ⟨nN, nT, nC, D, hc1, h2, h4, hCT, hCC, NF, TF, CF, p1mob9_rN_bz NF hNC hrN9,
    p1mob9_rT_bw TF hCT hrT9, fun s j => le_min (p1mob9_rC_bw hCT hCC hrC9 s j) ?_,
    ⟨p1mob9_rN_nf NF hCT hNC hrN9, p1mob9_rT_nf hCT hrT9, p1mob9_rC_nf hCT hCC hrC9⟩,
    ⟨fun s j => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩,
      fun s j => ⟨?_, ?_⟩⟩, fun s j => ?_, hF,
    fun s j => ?_, fun s j => ?_, fun s j => ?_, fun q κ hκ => hTC q κ (Or.inr ?_),
    fun q κ hκ => hTC q κ (Or.inl ?_), hCCov, hG, fun m X Y hXY => ?_⟩
  · refine ((hrC s j).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq ?_
    rw [eCC]
  · exact ((hrN s j).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq
      (p1ori5_smN_congr (p1mob9_A_eq NF hNC).symm hCT.symm _ _ _ _)
  · refine ((hrN s j).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq ?_
    rw [hNC]
  · exact ((hrT j).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq
      (p1ori5_smT_congr hCT.symm)
  · refine ((hrT j).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq ?_
    rw [hCT]
  · refine ((hrC5 s j).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq ?_
    rw [eCC]
  · refine ((hrC5 s j).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq ?_
    rw [eCC]
  · refine ((hrC s j).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq ?_
    rw [eCC]
  · refine ((hrCe s j).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq ?_
    rw [eCC]
  · refine ((hrCe s j).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq ?_
    rw [eCC]
  · refine (hdC s j).trans_eq ?_
    rw [eCC]
  · rw [eCC] at hκ
    exact hκ
  · rw [eCC'] at hκ
    exact hκ
  · obtain ⟨j, hj⟩ := hWn m X Y hXY
    refine ⟨j, ?_⟩
    rw [eCC']
    exact hj

/-- **A family `F : P1FinFam` with `P1IjNear F.D`.** -/
theorem p1ij_exists_fam : ∃ F : P1FinFam, P1IjNear F.D := by
  obtain ⟨nN, nT, nC, D, hc, hmid, hσ, -, -, NF, TF, CF, hrN, hrT, hrC, h4, h5, hn, hF, h10,
    h01, hd, hE, hV, hCC, hG, hW⟩ := p1ij_exists_cover
  exact ⟨⟨nN, nT, nC, D, hc, hmid, hσ, NF, TF, CF, hrN, hrT, hrC, h4, h5, hn, hF, h10, h01, hd,
    hE, hV, hCC, hG⟩, hW⟩

end GWMemoir
