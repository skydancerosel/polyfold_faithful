import GWMemoir.P1BunG10
import GWMemoir.P1Glob2Fin

/-!
# A covering family `P1GData2` whose ghost-bubble charts are built on the atlas of a tree chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.9, 3.11,
Theorem 3.13 (p. 70) and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The covering family of `GWMemoir.p1g2fin_exists_cover` builds its ghost-bubble charts `N_{s,j}`
on an atlas of `twoSpheres` of `p1n_exists_atlas`.  The same construction runs on the atlas
`ntA2 CN` of the tree chart `CN` of `GWMemoir.p1gb10_chart` (necks `s₀ = 1`, the standard neck
charts, `GlueCharts`, the stabilization point `e₁` in a disc: `p1nb_isStdNeck`,
`p1nb_glueCharts`, `p1nb_sigDisc`), with the weights `nodeWeights` of the chart `CT` at `D₁₂₃`
(those of `CN`) and the radii of the ghost-bubble charts also below `ntIdxRad CN`:

* **`p1gb11_exists_cover`**: for every `nT` a family `D : P1GData2 nN nT nC` with the
  conclusions of `GWMemoir.p1g2fin_exists_cover` (`P1G2Cover D`, `εN < d(c₁, c₀)`, the field
  `ends`, the corner constraints at `σ = (A e₀, A e₁)`) and `P1GBNFit D`, so that the data of
  `GWMemoir.P1BunG10` (`p1gb10B`, `p1gb10g`, `p1gb10_h47`, `p1gb10_hch`) exist on all its charts
  `N_{s,j}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- **A covering family with ghost-bubble charts on the atlas of a tree chart**: for every `nT`
there are `nN`, `nC` and `D : P1GData2 nN nT nC` with `P1G2Cover D`, `εN < d(c₁, c₀)` at every
ghost-bubble centre, the field `ends` of `P1G2Proper`, `D.CC₀.σ = (A e₀, A e₁)`, and a tree chart
fitting its ghost-bubble charts (`P1GBNFit D`: `D.A = ntA2 C`, `D.CT.δ = C.δ`, `E_c = E_{u₀}`,
`rN s j ≤ ntIdxRad C`, step 7 with the index `6`). -/
theorem p1gb11_exists_cover (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧ Nonempty (P1GBNFit D) := by
  obtain ⟨As, hAs, hcov⟩ := exists_atlas_openCores
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto As rfl
  obtain ⟨CT, hT1, -, -, -, hδT, -, hle, hiff, -, -⟩ := p1nb_D123
  have hE : P1TripObjE0 CT := fun v hv => ((hiff v).1 hv).2
  have hEc : P1TripEc CT := fun v hv hη => (hiff v).2 ⟨hv, hη⟩
  have hs1T : ∀ j, 1 ≤ (ntA2 CT).s0 j := fun j => (hT1 j).ge
  -- the corner chart and the corner centres
  obtain ⟨CC₀, hC1, hL, -, -, hδC, ⟨e, hσe⟩, -, -, HC⟩ := p1corner_exists_chart
  have hCC : p1gCC CC₀ CT = CC₀ := p1gCC_eq (hδC.trans hδT.symm)
  have hσC : P1gcSig (p1gCC CC₀ CT) := by rw [hCC]; exact p1gc_sig_of_eq e hσe
  have hC1' : ∀ j, (p1gCC CC₀ CT).A.s0 j = 1 := by rw [hCC]; exact hC1
  have hL' : (p1gCC CC₀ CT).L = p1NLoc := by rw [hCC]; exact hL
  have HC' : ∀ y : S2, ∃ r, ∃ (_ : P1coRad (p1gCC CC₀ CT) (p1g2CentreD y) r),
      P1csgRad (p1gCC CC₀ CT) r := fun y => by
    obtain ⟨r, -, hR, hD, -⟩ := HC (p1g2CentreD y) isCutoff_stdCutoff
    rw [hCC]
    exact ⟨r, hR, hD⟩
  choose rC hRC hDC using HC'
  obtain ⟨tC, d₀, hd₀, Hcor⟩ := p1g2_C_cover (p1gCC CC₀ CT) hσC hC1' hL' isCutoff_stdCutoff
    rC hRC hDC
  have hε : (0 : ℝ) < d₀ / 4 := by positivity
  -- the charts at `D₁₂₃`
  obtain ⟨r₁, hR₁, hS₁⟩ := p1trip_exists_rad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
    (p1nb_dense CT) hs1T CT.hδ0 (CT.hδ 0) p1Std
  obtain ⟨ρ', hρ', hET⟩ := p1es_exists_tRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
    (p1nb_dense CT) hs1T p1Std hε
  have hrT : 0 < min r₁ ρ' := lt_min hR₁.pos hρ'
  have hRT := hR₁.rad.mono hrT (min_le_left _ _)
  have hST := p1es_sgSig_mono hS₁ (min_le_left r₁ ρ')
  have hET' := hET.mono (min_le_right r₁ ρ')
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
      r ≤ ntIdxRad CN ntNodeDiscs_centre2 := fun q => by
    obtain ⟨r₀, hR₀⟩ := p1nf_exists_rad hA CT.δ CT.h0 CT.hmono hDN hs1 CT.hδ0 (CT.hδ 0)
      (p1prop7CK hd₀ q)
    obtain ⟨ρ, hρ, hEN⟩ := p1es_exists_nRad hA CT.δ CT.h0 CT.hmono hDN hs0 (p1prop7CK hd₀ q) hε
    have hr : 0 < min (min r₀ (min r₂ ρ)) (ntIdxRad CN ntNodeDiscs_centre2) :=
      lt_min (lt_min hR₀.pos (lt_min hr₂ hρ)) (ntIdxRad_pos CN ntNodeDiscs_centre2)
    exact ⟨_, hR₀.mono hr ((min_le_left _ _).trans (min_le_left _ _)),
      hS₂.mono ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      hEN.mono ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
      min_le_right _ _⟩
  choose rN hRN hSN hEN hrI using HN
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
    rT := fun _ => min r₁ ρ', ρT := fun _ => 1, hRT := fun _ => hRT, hST := fun _ => hST,
    hΛo := fun _ => p1trcLam.isOpen, hκT := fun _ => p1trcLam_mem, hρT := fun _ => one_pos,
    CC₀ := CC₀, hC1 := hC1', hL := hL', κC := fun _ j => p1g2CentreD (fC j),
    rC := fun _ j => rC (fC j), hRC := fun _ j => hRC (fC j), hDC := fun _ j => hDC (fC j),
    εN := d₀ / 4, εT := d₀ / 4, hEN := fun _ j => hEN (fN j), hET := fun _ => hET',
    hdNN := fun _ j => hdN j, hdNT := fun _ j => hdN j }
  have F : P1GBNFit D :=
    { C := CN, hA := rfl, hδ := hδT.trans hδN.symm, hs0 := hs0N, hL := hLN, hE := hEuN,
      hrR := fun _ j => hrI (fN j), hmain := fun he => hmainN he }
  refine ⟨tN.card, tC.card, D, (p1g2_cover_iff D).2 fun p hp => ?_, fun _ j => hmid (fN j),
    p1prop7_ends D fun _ j => hmid (fN j), ⟨e, hσe⟩, ⟨F⟩⟩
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

end GWMemoir
