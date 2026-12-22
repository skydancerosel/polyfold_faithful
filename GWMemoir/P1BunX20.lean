import GWMemoir.P1BunX19
import GWMemoir.P1BunV10

/-!
# The bundle transitions between two ghost-bubble charts at the nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, Theorem 2.57
(pp. 57–58), Proposition 2.4 and Lemma 3.17 (pp. 72–74), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* **`p1bx20_exists_rb`**: one radius `rb > 0` with `P1byLiftFib NF rb` for all families on the
  chosen tree charts;
* **`p1bx_small_NN`**: on families with small sizes, at the points of `N_{s,j}` with `a = 0` the
  pull-back of `(0,1)`-forms to `N_{s,j'}` is an sc-smooth local fibre map (the field `NN` of
  `GWMemoir.P1bvgHalvesZ`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- **One radius for all families on the chosen tree charts.** -/
theorem p1bx20_exists_rb : ∃ rb > 0, ∀ {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (NF : P1GBNFit D),
    D.CT = p1mob8CT → NF.C = p1mob8CN → rb ≤ p1bzRadF NF ∧ P1byLiftFib NF rb := by
  have hδ : p1mob8CT.δ = nodeWeights := p1nb_D123.choose_spec.2.2.2.2.1
  have hs1 : ∀ j, (ntA2 p1mob8CN).s0 j = 1 := p1gb10_chart.choose_spec.2.1
  have hδ2 : ∀ m, p1mob8CT.δ m < 2 * Real.pi := by rw [hδ]; exact nodeWeights_spec.2.2
  obtain ⟨F₀, hF₀⟩ := p1fa_exists_fit p1faOne
  have hG : GlueCharts (ntA2 p1mob8CN) := (p1mob9_A_eq F₀.NF hF₀.CN) ▸ F₀.D.hG
  have hσ : P1NSigDisc (ntA2 p1mob8CN) := (p1mob9_A_eq F₀.NF hF₀.CN) ▸ F₀.D.hσ
  have e : p1mob8CT.δ = p1mob8CN.δ := by
    rw [← hF₀.CT, ← hF₀.CN]; exact F₀.NF.hδ
  have h0 : ∀ o, p1mob8CN.A.s0 o = 1 := hF₀.CN ▸ F₀.NF.hs0
  obtain ⟨r, hr, H⟩ := p1bx19_exists p1mob8CN h0 F₀.D.hAs p1mob9_hA e p1mob8CT.h0
    p1mob8CT.hmono hδ2 p1mob9_hDN hG hσ hs1
  refine ⟨min r (p1bzRad p1mob8CN p1mob9_hLN p1mob9_hs0N), lt_min hr (p1bzRad_pos _ _ _),
    fun D NF hCT hNC => ?_⟩
  have hle : min r (p1bzRad p1mob8CN p1mob9_hLN p1mob9_hs0N) ≤ p1bzRadF NF :=
    (min_le_right _ _).trans_eq (p1mob9_bzRad_congr hNC.symm _ _ _ _)
  refine ⟨hle, p1bx_liftFib_of_pre hle (p1bx_liftPre_of_rad NF ?_)⟩
  have key : ∀ {C : NTChart sphTree2 ntCentre2}
      {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
      {CT : NTChart sphTree2 ntCentre2} (hA : IsStdNeck A) (hD : P1NDense hA CT.δ CT.h0 CT.hmono)
      (hG : GlueCharts A) (hσ : P1NSigDisc A), C = p1mob8CN → A = ntA2 p1mob8CN → CT = p1mob8CT →
      P1bxLiftRad C hA hD hG hσ (min r (p1bzRad p1mob8CN p1mob9_hLN p1mob9_hs0N)) := by
    rintro _ _ _ hA hD hG hσ rfl rfl rfl _ _ _ _ _ _ _ _ _ _ _ _ L hx hx'
    exact H L (hx.trans_le (min_le_left _ _)) (hx'.trans_le (min_le_left _ _))
  exact @key _ _ _ D.hA D.hDN D.hG D.hσ hNC (p1mob9_A_eq NF hNC) hCT

/-- **The pull-back of forms between two ghost-bubble charts at the points over `a = 0`**, on
families with small sizes. -/
theorem p1bx_small_NN : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)) (s : Fin 3) (j j' : Fin F.nN)
    (x : (p1gbΨ F.D In h322 (.N s j)).O), x.down.1.1 = 0 → x ∈ p1bz8V F.D (.N s j) (.N s j') →
    P1byHalf (p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F.NF.C))
      (p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F.NF.C)) (p1bz8Tau F.D (.N s j) (.N s j'))
      (p1bz8V F.D (.N s j) (.N s j'))
      (fun y y' t => P1Bz7Real.Geo (p1byReal F.CF In h322 F.hrN F.hrT F.hrC) (i := .N s j)
        (j := .N s j') y y' t) x := by
  obtain ⟨rb, hrb, H⟩ := p1bx20_exists_rb
  obtain ⟨R, hR0, hR⟩ := p1by_exists_rhoN hrb
  exact ⟨{ p1faOne with N := fun _ c => R c, hN := fun _ c => hR0 c }, fun F hF In h322 s j j' x
    ha hx => p1by_half_NN_zero (H F.D F.NF hF.CT hF.CN).2 (hR F.D F.NF hF.CT hF.CN) hF.rN F.hrN
      s j j' x hx ha⟩

end GWMemoir
