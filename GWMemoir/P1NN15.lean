import GWMemoir.P1NN14

/-!
# Two ghost-bubble charts of one stratum: the far neck block of the transition over `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type) and Appendix 5.1, Theorem 5.1, for the ghost-bubble
charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Over `a = 0` the transition between `N_s(c)` and `N_s(c')` sends `x ∈ E_{u₀}` to `x'` with
`η'(y) = ex_{u₀ y}⁻¹(M_{c'}⁻¹ u_x(D_q y))`, `q = Q(x) = ψ_z⁻¹(κ₀ + G(x))`
(`GWMemoir.p1nn_tau_zero_q0`, `GWMemoir.p1nn_q0_fun`).  This file puts together, for the neck at
the node `inl e₂` of the main sphere (`s₀ = 1`):

* `p1nn_fam1_exists`, `p1nn_fam1_witness`: the family `P1NNFam1` at the shift `S = 1`;
* `p1nn_far_dom_family`: with the neck family of `GWMemoir.p1nn_neck_family` for the shift
  `S = 1` and a chart point `w` near `κ₀`, `D_q` (`q = ψ_z⁻¹ w`) is the lift `ψ_{(0, w)}` in the
  polar coordinates of the neck (`GWMemoir.p1nn_dom_polar`), and `‖d(0, w)‖ ≤ 1/8`;
* `p1nn_far_hT_tau`: the formula of the transition is the formula
  `η'(y) = ex_{u₀ y}⁻¹(g(ex_{u₀(D y)} η(D y)))` of `GWMemoir.p1nn_farRead_of` with
  `g = M_{c'}⁻¹ ∘ M_c`;
* **`p1nn_far_rep_tau`**: hence, where the readings of `GWMemoir.P1NNReadAt` hold (the points in
  the disc `|φ| < 1` of the chart at `e₂`, `G = φ ∘ g ∘ φ⁻¹` at the relevant points), the far neck
  map `GWMemoir.p1nnFar` at the old neck block of `x` gives the neck block of `x'` on the far part
  `s ≥ 3/2` of the neck: the constant, and the remainder almost everywhere.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck.Trans257 (lift257_η)

/-! ## 1. The domain map in the family at the shift `S = 1` -/

section Dom

variable {z : S2} {κ₀ : E2} {ρ : ℝ} {Λ dd : ℂ × E2 → ℂ}

/-- The data of `p1nn_neck_family` for the shift `S = 1`, near `κ₀`. -/
def P1NNFam1 (z : S2) (κ₀ : E2) (ρ : ℝ) (Λ dd : ℂ × E2 → ℂ) : Prop :=
  ∀ p : ℂ × E2, p.2 ∈ ball κ₀ ρ → p.2 ∈ p1nnChU z ∧ ‖Λ p - 1‖ ≤ lift257_η / 2 ∧
    Λ p = 1 + (p1nnChLam z p.2 - 1) * p1nnE (1 - 1) ∧ dd p = p1nnD (p1nnChLam z p.2)

/-- **The family exists** (`p1nn_neck_family` with `S = 1`) when `|λ(κ₀) − 1| < η/2`. -/
theorem p1nn_fam1_exists (hκ : κ₀ ∈ p1nnChU z) (hsl : p1nnChLam z κ₀ ∈ Complex.slitPlane)
    (hS : ‖p1nnChLam z κ₀ - 1‖ * ‖p1nnE (1 - 1)‖ < lift257_η / 2) :
    ∃ (ρ : ℝ) (Λ dd : ℂ × E2 → ℂ), 0 < ρ ∧ ContDiff ℝ ∞ Λ ∧ ContDiff ℝ ∞ dd ∧
      (∀ p, ‖Λ p - 1‖ ≤ 1 / 8) ∧ P1NNFam1 z κ₀ ρ Λ dd :=
  p1nn_neck_family z hκ hsl 1 hS

/-- **Witness**: a family `P1NNFam1` exists at the chart point of `e₁` in the chart at `e₁`. -/
theorem p1nn_fam1_witness :
    ∃ (ρ : ℝ) (Λ dd : ℂ × E2 → ℂ), 0 < ρ ∧ ContDiff ℝ ∞ Λ ∧ ContDiff ℝ ∞ dd ∧
      (∀ p, ‖Λ p - 1‖ ≤ 1 / 8) ∧
      P1NNFam1 (pt 1) (extChartAt 𝓘(ℝ, E2) (pt 1 : S2) (pt 1)) ρ Λ dd := by
  obtain ⟨h1, h2, h3⟩ := p1nn_neck_family_witness 1
  exact p1nn_fam1_exists h1 h2 h3

/-- The point `ψ_z⁻¹ w` of a chart point `w ∈ p1nnChU z` is not `e₀`, `e₂`, `−e₂`. -/
lemma p1nn_chU_ne {w : E2} (hw : w ∈ p1nnChU z) :
    (extChartAt 𝓘(ℝ, E2) z).symm w ≠ -pt 2 ∧ (extChartAt 𝓘(ℝ, E2) z).symm w ≠ pt 0 ∧
      (extChartAt 𝓘(ℝ, E2) z).symm w ≠ pt 2 := hw.2

/-- **`D_q` in the polar coordinates at the shift `S = 1`**: for `w ∈ ball κ₀ ρ` and
`q = ψ_z⁻¹ w`, `D_q(σ(s + 1, t)) = σ(ψ_{(0,w)}(s, t) + (1, 0))` for `s ≥ −1/2`, and
`‖d(0, w)‖ ≤ 1/8`. -/
theorem p1nn_far_dom_family (s : Fin 3) (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8)
    (hF : P1NNFam1 z κ₀ ρ Λ dd) {w : E2} (hw : w ∈ ball κ₀ ρ)
    (hq0 : (extChartAt 𝓘(ℝ, E2) z).symm w ≠ pt 0) (hq2 : (extChartAt 𝓘(ℝ, E2) z).symm w ≠ pt 2) :
    (∀ x : ℝ × ℝ, -1 / 2 ≤ x.1 →
      (p1nnDom s ((extChartAt 𝓘(ℝ, E2) z).symm w) hq0 hq2).φ
          (twoSpheres.polar holChartInl (x.1 + 1, x.2)) =
        twoSpheres.polar holChartInl
          ((Neck.Trans257.lift257_Ψ dd (p1nnRc Λ) (((0 : ℂ), w), x)).1 + 1,
            (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ) (((0 : ℂ), w), x)).2)) ∧
      ‖dd ((0 : ℂ), w)‖ ≤ 1 / 8 := by
  obtain ⟨hU, -, hΛ1, hd1⟩ := hF ((0 : ℂ), w) hw
  have hE : p1nnE ((1 : ℂ) - 1) = 1 := by simp [p1nnE]
  have hE0 : p1nnE 0 = 1 := by simp [p1nnE]
  refine ⟨fun x hx => ?_, ?_⟩
  · have h := p1nn_dom_polar (W := E2) s hΛb (dd := dd) (hq0 := hq0) (hq2 := hq2)
      (p1nn_chU_ne hU).1 1 (p := ((0 : ℂ), w)) (by
        rw [hΛ1]; push_cast; rfl) hd1 hx
    exact_mod_cast h
  · rw [hd1]
    refine p1nn_norm_D_le ?_
    have := hΛb ((0 : ℂ), w)
    rw [hΛ1] at this
    simpa [hE, hE0] using this

end Dom

/-! ## 2. The formula of the transition -/

section Tau

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **The formula of the transition is the formula of `p1nn_farRead_of`**, with
`g = M_{c'}⁻¹ ∘ M_c`. -/
theorem p1nn_far_hT_tau {c c' : p1Conf3} {Dm : S22 → S22}
    {x x' : (p1NEuSc hA δ h0 hmono hD) 0}
    (hτ : ∀ y, p1NEta hA δ h0 hmono hD x' y =
      p1NLocInv (p1NFold y) (p1MobInv c' (p1nnU0 c x (Dm y)))) :
    ∀ y, p1NEta hA δ h0 hmono hD x' y = p1NLocInv (p1NFold y)
      ((p1MobInv c' ∘ p1Mob c) (p1NLoc.ex ⟨p1NFold (Dm y), p1NEta hA δ h0 hmono hD x (Dm y)⟩)) :=
  fun y => hτ y

/-! ## 3. The far neck block of the transition -/

variable {Y : ScBanach} {d : ℕ} {G : (Fin d → ℝ) × E2 → E2} (hG : ContDiff ℝ ∞ G)
  {g : Y 0 → (ScBanach.const E2) 0} {wf : Y 0 → (ScBanach.const (Fin d → ℝ)) 0}
  {z : S2} {κ₀ : E2} {ρ : ℝ} {Λ dd : ℂ × E2 → ℂ} (hd : ContDiff ℝ ∞ dd)
  (hΛ : ContDiff ℝ ∞ Λ) (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8) (hF : P1NNFam1 z κ₀ ρ Λ dd)
  (hδ : ∀ n, δ n < 2 * Real.pi)

include hA hd hΛ hΛb hF in
/-- **The far neck block of the transition over `a = 0`**: for `x`, `x'` related by the formula
of the transition with `D = D_q`, `q = ψ_z⁻¹(g y)`, `g y ∈ ball κ₀ ρ`, the old neck block of `x`
at the node `inl e₂` (`s₀ = 1`), the background `p1nnBg`, and the readings `P1NNReadAt` for
`g = M_{c'}⁻¹ ∘ M_c` on the far neck and at the node, the far neck map gives the neck block of
`x'` on `s ≥ 3/2`: the constant, and the remainder almost everywhere. -/
theorem p1nn_far_rep_tau (s : Fin 3) {c c' : p1Conf3} {j : Fin A.nn}
    (hj : A.node j = Sum.inl (pt 2)) (hs : A.s0 j = 1)
    {x x' : (p1NEuSc hA δ h0 hmono hD) 0} (yb : (Y.prod (p1mcNB δ h0 hmono)) 0)
    (hyb : g yb.1 ∈ ball κ₀ ρ)
    (hq0 : (extChartAt 𝓘(ℝ, E2) z).symm (g yb.1) ≠ pt 0)
    (hq2 : (extChartAt 𝓘(ℝ, E2) z).symm (g yb.1) ≠ pt 2)
    (hτ : ∀ y, p1NEta hA δ h0 hmono hD x' y = p1NLocInv (p1NFold y)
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
        (p1nnBg hA δ h0 hmono hδ j) yb k).1 =
      neckConst (p1NAtlas A hA) j k (p1NEta hA δ h0 hmono hD x') ∧
    ∀ᵐ x₁ ∂cyl, 3 / 2 ≤ x₁.1 →
      (H.val (p1nnFar δ h0 hmono hG (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) wf g
          (p1nnBg hA δ h0 hmono hδ j) yb k).2 : ℝ × ℝ → ℝ) x₁ =
        neckRep (p1NAtlas A hA) j k (p1NEta hA δ h0 hmono hD x') x₁ := by
  set q := (extChartAt 𝓘(ℝ, E2) z).symm (g yb.1) with hqdef
  have hv := (p1NEta_spec hA δ h0 hmono hD x).2.2.1
  have hR : P1NNFarRead G (wf yb.1) (p1nnDom s q hq0 hq2).φ (p1NEta hA δ h0 hmono hD x)
      (p1NEta hA δ h0 hmono hD x') :=
    p1nn_farRead_of (p1nn_far_hT_tau hA δ h0 hmono hD hτ) hfar
      (by rw [p1nnDom_inl, p1nnMu_e2]) hnode
  -- the set `B` of parameters
  set B : Set (ℂ × E2) := {p | p.2 ∈ ball κ₀ ρ} with hBdef
  have hBo : IsOpen B := isOpen_ball.preimage continuous_snd
  have hBs : ∀ p ∈ B, ‖Λ p - 1‖ ≤ lift257_η / 2 := fun p hp => (hF p hp).2.1
  have hyB : ((0 : ℂ), g yb.1) ∈ B := hyb
  obtain ⟨hDm, hdd⟩ := p1nn_far_dom_family s hΛb hF hyb hq0 hq2
  refine ⟨p1nn_far_const_rep hA δ h0 hmono hG hj hv yb hyb2 hR _ k, ?_⟩
  exact p1nn_far_rep hA δ h0 hmono hG hBo hd hΛ hΛb hBs hδ hj hs hv yb hyB
    (hdd.trans (by norm_num)) hDm hyb2 hR k

end Tau

end GWMemoir
