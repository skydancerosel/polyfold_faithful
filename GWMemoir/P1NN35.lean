import GWMemoir.P1NN32

/-!
# Two ghost-bubble charts of one stratum: the readings over `a = 0` for a formula section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 and
Theorem 3.13 (the transitions between charts of the same type), for the ghost-bubble charts
`N_s(c)`, `N_s(c')` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The readings of the transition over `a = 0` (`GWMemoir.p1nn_far_rep_tau`,
`GWMemoir.p1nn_far_rep_tau_small`, `GWMemoir.p1nn_restNeck_tau_small`,
`GWMemoir.p1nn_ghost_read_small`) are stated for the section `η_{x'}` of a point `x'` of `E_{u₀}`
given by the formula `η_{x'}(y) = ex_{u₀ y}⁻¹(M_{c'}⁻¹ u_x(D y))`.  Their proofs use only this
formula.  Here they are restated for an arbitrary section `η'` given by the formula, so that they
apply to the formula section `η̃_x` at every `x` near a base point, whether or not `(0, x)` lies in
the overlap of the two charts (`p1nn_far_rep_tau_gen`, `p1nn_far_rep_tau_small_gen`,
`p1nn_restNeck_tau_small_gen`, `p1nn_ghost_read_small_gen`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck.Trans257 (lift257_η)

local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

section Tau

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

variable {Y : ScBanach} {d : ℕ} {G : (Fin d → ℝ) × E2 → E2} (hG : ContDiff ℝ ∞ G)
  {g : Y 0 → (ScBanach.const E2) 0} {wf : Y 0 → (ScBanach.const (Fin d → ℝ)) 0}
  {z : S2} {κ₀ : E2} {ρ : ℝ} {Λ dd : ℂ × E2 → ℂ} (hd : ContDiff ℝ ∞ dd)
  (hΛ : ContDiff ℝ ∞ Λ) (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8) (hF : P1NNFam1 z κ₀ ρ Λ dd)
  (hδ : ∀ n, δ n < 2 * Real.pi)

include hA hd hΛ hΛb hF in
/-- **The far neck block for a formula section**: `GWMemoir.p1nn_far_rep_tau` with `η_{x'}`
replaced by any section `η'` given by the formula of the transition. -/
theorem p1nn_far_rep_tau_gen (s : Fin 3) {c c' : p1Conf3} {j : Fin A.nn}
    (hj : A.node j = Sum.inl (pt 2)) (hs : A.s0 j = 1)
    {x : (p1NEuSc hA δ h0 hmono hD) 0} {η' : Section E2 twoSpheres}
    (yb : (Y.prod (p1mcNB δ h0 hmono)) 0)
    (hyb : g yb.1 ∈ ball κ₀ ρ)
    (hq0 : (extChartAt 𝓘(ℝ, E2) z).symm (g yb.1) ≠ pt 0)
    (hq2 : (extChartAt 𝓘(ℝ, E2) z).symm (g yb.1) ≠ pt 2)
    (hτ : ∀ y, η' y = p1NLocInv (p1NFold y)
      (p1MobInv c' (p1nnU0 c x
        ((p1nnDom s ((extChartAt 𝓘(ℝ, E2) z).symm (g yb.1)) hq0 hq2).φ y))))
    (hyb2 : yb.2 = p1nnOldB δ h0 hmono j x.1)
    (hfar : ∀ xx : ℝ × ℝ, 3 / 2 ≤ xx.1 →
      P1NNReadAt G (wf yb.1) (p1MobInv c' ∘ p1Mob c)
        (p1nnDom s ((extChartAt 𝓘(ℝ, E2) z).symm (g yb.1)) hq0 hq2).φ
        (p1NEta hA δ h0 hmono hD x) (twoSpheres.polar holChartInl (xx.1 + 1, xx.2)))
    (hnode : P1NNReadAt G (wf yb.1) (p1MobInv c' ∘ p1Mob c)
        (p1nnDom s ((extChartAt 𝓘(ℝ, E2) z).symm (g yb.1)) hq0 hq2).φ
        (p1NEta hA δ h0 hmono hD x) (Sum.inl (pt 2))) (k : Fin p1mcN) :
    (p1nnFar δ h0 hmono hG (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) wf g
        (p1nnBg hA δ h0 hmono hδ j) yb k).1 = neckConst (p1NAtlas A hA) j k η' ∧
    ∀ᵐ x₁ ∂cyl, 3 / 2 ≤ x₁.1 →
      (H.val (p1nnFar δ h0 hmono hG (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) wf g
          (p1nnBg hA δ h0 hmono hδ j) yb k).2 : ℝ × ℝ → ℝ) x₁ =
        neckRep (p1NAtlas A hA) j k η' x₁ := by
  set q := (extChartAt 𝓘(ℝ, E2) z).symm (g yb.1) with hqdef
  have hv := (p1NEta_spec hA δ h0 hmono hD x).2.2.1
  have hT : ∀ y, η' y = p1NLocInv (p1NFold y) ((p1MobInv c' ∘ p1Mob c)
      (p1NLoc.ex ⟨p1NFold ((p1nnDom s q hq0 hq2).φ y),
        p1NEta hA δ h0 hmono hD x ((p1nnDom s q hq0 hq2).φ y)⟩)) := fun y => hτ y
  have hR : P1NNFarRead G (wf yb.1) (p1nnDom s q hq0 hq2).φ (p1NEta hA δ h0 hmono hD x) η' :=
    p1nn_farRead_of hT hfar (by rw [p1nnDom_inl, p1nnMu_e2]) hnode
  set B : Set (ℂ × E2) := {p | p.2 ∈ ball κ₀ ρ} with hBdef
  have hBo : IsOpen B := isOpen_ball.preimage continuous_snd
  have hBs : ∀ p ∈ B, ‖Λ p - 1‖ ≤ lift257_η / 2 := fun p hp => (hF p hp).2.1
  have hyB : ((0 : ℂ), g yb.1) ∈ B := hyb
  obtain ⟨hDm, hdd⟩ := p1nn_far_dom_family s hΛb hF hyb hq0 hq2
  refine ⟨p1nn_far_const_rep hA δ h0 hmono hG hj hv yb hyb2 hR _ k, ?_⟩
  exact p1nn_far_rep hA δ h0 hmono hG hBo hd hΛ hΛb hBs hδ hj hs hv yb hyB
    (hdd.trans (by norm_num)) hDm hyb2 hR k

end Tau

section Small

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

include hA in
/-- **The far neck block for a formula section, small sections**:
`GWMemoir.p1nn_far_rep_tau_small` for any section `η'` given by the formula. -/
theorem p1nn_far_rep_tau_small_gen (s : Fin 3) {j : Fin A.nn} (hj : A.node j = Sum.inl (pt 2))
    (hs : A.s0 j = 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ (x : (p1NEuSc hA δ h0 hmono hD) 0) (η' : Section E2 twoSpheres),
      ‖x‖ < r →
      ∀ {c c' : p1Conf3}
        (hg : ∀ v : E2, ‖v‖ < 1 → (p1MobInv c' ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source)
        {Y : ScBanach} {d : ℕ} {g : Y 0 → (ScBanach.const E2) 0}
        {wf : Y 0 → (ScBanach.const (Fin d → ℝ)) 0} {z : S2} {κ₀ : E2} {ρ : ℝ}
        {Λ dd : ℂ × E2 → ℂ} (_hd : ContDiff ℝ ∞ dd) (_hΛ : ContDiff ℝ ∞ Λ)
        (_hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8) (_hF : P1NNFam1 z κ₀ ρ Λ dd)
        (hδ : ∀ n, δ n < 2 * Real.pi)
        (yb : (Y.prod (p1mcNB δ h0 hmono)) 0) (_hyb : g yb.1 ∈ ball κ₀ ρ)
        (hq0 : (extChartAt 𝓘(ℝ, E2) z).symm (g yb.1) ≠ pt 0)
        (hq2 : (extChartAt 𝓘(ℝ, E2) z).symm (g yb.1) ≠ pt 2)
        (_hτ : ∀ y, η' y = p1NLocInv (p1NFold y)
          (p1MobInv c' (p1nnU0 c x
            ((p1nnDom s ((extChartAt 𝓘(ℝ, E2) z).symm (g yb.1)) hq0 hq2).φ y))))
        (_hyb2 : yb.2 = p1nnOldB δ h0 hmono j x.1) (k : Fin p1mcN),
      (p1nnFar δ h0 hmono (contDiff_p1nnGExt (p1nn_contMDiff_mobG c c') hg d)
          (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) wf g (p1nnBg hA δ h0 hmono hδ j) yb k).1 =
        neckConst (p1NAtlas A hA) j k η' ∧
      ∀ᵐ x₁ ∂cyl, 3 / 2 ≤ x₁.1 →
        (H.val (p1nnFar δ h0 hmono (contDiff_p1nnGExt (p1nn_contMDiff_mobG c c') hg d)
            (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) wf g
            (p1nnBg hA δ h0 hmono hδ j) yb k).2 : ℝ × ℝ → ℝ) x₁ =
          neckRep (p1NAtlas A hA) j k η' x₁ := by
  obtain ⟨r, hr, hR⟩ := p1nn_readAt_small hA δ h0 hmono hD hj hs
  refine ⟨r, hr, fun x η' hx c c' hg Y d g wf z κ₀ ρ Λ dd hd hΛ hΛb hF hδ yb hyb hq0 hq2 hτ
    hyb2 k => ?_⟩
  obtain ⟨hDm, hnode⟩ := p1nn_far_dom_shift s hΛb hF hyb hq0 hq2
  obtain ⟨hfar, hn⟩ := hR x hx hg (wf yb.1) hDm hnode
  exact p1nn_far_rep_tau_gen hA δ h0 hmono hD (contDiff_p1nnGExt (p1nn_contMDiff_mobG c c') hg d)
    hd hΛ hΛb hF hδ s hj hs yb hyb hq0 hq2 hτ hyb2 hfar hn k

include hA in
/-- **The neck block of the rest for a formula section, small sections**:
`GWMemoir.p1nn_restNeck_tau_small` for any section `η'` given by the formula. -/
theorem p1nn_restNeck_tau_small_gen (sp : Fin 3) (hs : ∀ j, A.s0 j = 1) {j : Fin A.nn}
    (hj : A.node j = Sum.inl (pt 2)) :
    ∃ r : ℝ, 0 < r ∧ ∀ (x : (p1NEuSc hA δ h0 hmono hD) 0) (η' : Section E2 twoSpheres),
      ‖x‖ < r →
      ∀ {c c' : p1Conf3}
        (hg : ∀ v : E2, ‖v‖ < 1 → (p1MobInv c' ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source)
        {Y : ScBanach} {d : ℕ} {g : Y 0 → (ScBanach.const E2) 0}
        {wf : Y 0 → (ScBanach.const (Fin d → ℝ)) 0} {z : S2} {κ₀ : E2} {ρ : ℝ}
        {Λ dd : ℂ × E2 → ℂ} (_hd : ContDiff ℝ ∞ dd) (_hΛ : ContDiff ℝ ∞ Λ)
        (_hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8) (_hF : P1NNFam1 z κ₀ ρ Λ dd)
        (hδ : ∀ n, δ n < 2 * Real.pi)
        (yb : (Y.prod (p1mcNB δ h0 hmono)) 0) (_hyb : g yb.1 ∈ ball κ₀ ρ)
        (hq0 : (extChartAt 𝓘(ℝ, E2) z).symm (g yb.1) ≠ pt 0)
        (hq2 : (extChartAt 𝓘(ℝ, E2) z).symm (g yb.1) ≠ pt 2)
        (_hτ : ∀ y, η' y = p1NLocInv (p1NFold y)
          (p1MobInv c' (p1nnU0 c x
            ((p1nnDom sp ((extChartAt 𝓘(ℝ, E2) z).symm (g yb.1)) hq0 hq2).φ y))))
        (_hyb2 : yb.2 = p1nnOldB δ h0 hmono j x.1) (k : Fin p1mcN),
      (p1nnNPi δ h0 hmono 0 (p1nnFar δ h0 hmono
          (contDiff_p1nnGExt (p1nn_contMDiff_mobG c c') hg d)
          (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) wf g (p1nnBg hA δ h0 hmono hδ j) yb) k).1 =
        neckConst (p1nsCst E2 A) j k (p1nnRest p1nnChiN η') ∧
      (H.val (p1nnNPi δ h0 hmono 0 (p1nnFar δ h0 hmono
          (contDiff_p1nnGExt (p1nn_contMDiff_mobG c c') hg d)
          (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) wf g (p1nnBg hA δ h0 hmono hδ j) yb) k).2 :
            ℝ × ℝ → ℝ) =ᵐ[cyl]
        neckRep (p1nsCst E2 A) j k (p1nnRest p1nnChiN η') := by
  obtain ⟨r, hr, hR⟩ := p1nn_far_rep_tau_small_gen hA δ h0 hmono hD sp hj (hs j)
  refine ⟨r, hr, fun x η' hx c c' hg Y d g wf z κ₀ ρ Λ dd hd hΛ hΛb hF hδ yb hyb hq0 hq2 hτ
    hyb2 k => ?_⟩
  obtain ⟨h1, h2⟩ := hR x η' hx hg hd hΛ hΛb hF hδ yb hyb hq0 hq2 hτ hyb2 k
  exact p1nn_restNeck_rep δ h0 hmono hA hs _ hj _ k h1 h2

include hA in
/-- **The ghost sphere for a formula section, small sections**:
`GWMemoir.p1nn_ghost_read_small` for any section `η'` given by the formula. -/
theorem p1nn_ghost_read_small_gen :
    ∃ r : ℝ, 0 < r ∧ ∀ (x : (p1NEuSc hA δ h0 hmono hD) 0) (η' : Section E2 twoSpheres),
      ‖x‖ < r →
      ∀ {c c' : p1Conf3},
        (∀ v : E2, ‖v‖ < 1 → (p1MobInv c' ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source) →
        ∀ {Dm : S22 → S22}, (∀ y, Dm (Sum.inr y) = Sum.inr y) →
        (∀ y, η' y = p1NLocInv (p1NFold y) (p1MobInv c' (p1nnU0 c x (Dm y)))) →
        ∀ (d : ℕ) (w : Fin d → ℝ) (y : S2),
          η' (Sum.inr y) =
            p1nnGExt (p1MobInv c' ∘ p1Mob c) d (w, p1NEta hA δ h0 hmono hD x (Sum.inr y)) ∧
          ‖p1NEta hA δ h0 hmono hD x (Sum.inr y)‖ ≤ 1 / 2 := by
  obtain ⟨K, hK, hb⟩ := p1nn_eta_ghost_bound hA δ h0 hmono hD
  refine ⟨1 / (2 * (K + 1)), by positivity, fun x η' hx c c' hg Dm hDm hτ d w y => ?_⟩
  have hx0 := norm_nonneg x
  have hbd : ‖p1NEta hA δ h0 hmono hD x (Sum.inr y)‖ ≤ 1 / 2 := by
    have h1 : K * ‖x‖ ≤ K * (1 / (2 * (K + 1))) := mul_le_mul_of_nonneg_left hx.le hK
    have h2 : K * (1 / (2 * (K + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith [hb x y]
  exact ⟨p1nn_ghost_read_of hg w (hDm y) (hτ (Sum.inr y)) hbd, hbd⟩

end Small

end GWMemoir
