import GWMemoir.P1BunW4
import GWMemoir.P1BunW5
import GWMemoir.P1BunW8
import GWMemoir.P1BunW9
import GWMemoir.P1BunW12

/-!
# The zeros of the Cauchy–Riemann section on the corner charts `C_{s,j}`: the glued maps of
type `11`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116),
Propositions 4.7, 4.23 (pp. 102–118) and Theorem 1.12 (p. 9: the section `∂̄_J` vanishes exactly
at the holomorphic objects), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the corner charts of the family
`P1GData2`, over gluing parameters `a₁, a₂ ≠ 0`.

On a tree chart `C` on the chain `chain3` with local addition `p1NLoc` and necks `s₀ = 1`, at a
point `(a, x)` of the domain of the patching with `a_j ≠ 0` and `|a_j| < 1/2` at both nodes, let
`u = exp_c(η_x)` and `G = p1cgGl11 u β a₁ a₂ : S² → S²` the glued map of type `11`.  The
filled section `f′(a, x)` vanishes iff `G` is holomorphic:

* the disc points and the neck points `s ≤ 3` lie in the far set of the thresholds
  `2 e^{-π R(a_j)}` (`GWMemoir.p1bw9_disc_far`, `GWMemoir.p1bw9_neck_far`), on which the pieces
  of a holomorphic `G` are holomorphic (`GWMemoir.p1bw8_pieces_of_dbar`); the Cauchy–Riemann
  equations of the neck readings are `NTGlHolMid` at both nodes (`GWMemoir.p1bw5_glHolMid0_iff`,
  `GWMemoir.p1bw5_glHolMid1_iff`, with the `C^∞` readings given by elliptic regularity);
* conversely the zeros of `f′` give `∂̄ u = 0` on the small discs and on the necks for `s < 3`
  (`GWMemoir.p1bw4_fillG_zero_dbarO`), hence on the far set of the thresholds `2 e^{-6π}`
  (`GWMemoir.p1bw9_cover_glued`), which with the Cauchy–Riemann equations of the neck readings
  gives the pieces (`GWMemoir.p1bw8_pieces_of_near`) and `∂̄ G = 0`.

## Statements

* `p1bw10_far_dbar`, `p1bw10_near_A`, `p1bw10_near_B`, `p1bw10_near_C`: the far set of `chain3`
  and the pieces of the components;
* **`p1bw10_fillG_zero_of_dbar`**: `∂̄ G = 0` gives `f′(a, x) = 0`, under `NTZeroHypO` and the
  `C¹` regularity `P1bw7Cmp 1 u`;
* **`p1bw10_dbar_of_fillG_zero`**: `f′(a, x) = 0` gives `∂̄ G = 0`, under `NTZeroHypO`,
  `P1bw7Cmp 1 u` and `P1bw7Cmp ∞ u`;
* `p1bw10_obj_zero_of_dbar`, `p1bw10_obj_dbar_of_zero`: the same for the object `p1CObj11`;
* **`p1bw10_glued11`**: on the corner chart `C_{s,j}` with `rC s j ≤ p1bw12Rad D`, over
  `a₁, a₂ ≠ 0`, a holomorphic object is a zero of `p1bcCg`, and at a smooth point a zero of
  `p1bcCg` has a holomorphic object;
* `p1bw10_sat`: the hypotheses of the chart statements other than the vanishing hold together.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength isCutoff_stdCutoff)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The far set and the pieces -/

lemma p1bw10_four_div (R : ℝ) :
    4 / (2 * Real.exp (-Real.pi * R)) = 2 * Real.exp (Real.pi * R) := by
  rw [neg_mul, Real.exp_neg]
  have := Real.exp_pos (Real.pi * R)
  field_simp
  ring

lemma p1bw10_exp_mul : Real.exp (-6 * Real.pi) * Real.exp (6 * Real.pi) = 1 := by
  rw [← Real.exp_add]; simp

/-- **On the far set, `∂̄ u` vanishes** when it vanishes on the far regions of the three
components (with the region of `u_B` written as `‖φ z‖ < 4 / ρ₂`). -/
theorem p1bw10_far_dbar {u : chain3.X.S → S2} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 < ρ₂)
    (hA : ∀ z : S2, (z = -pt 2 ∨ ρ₁ < ‖φp z‖) → sphere3.dbar jStd (p1cgCmp u 0) z = 0)
    (hB : ∀ z : S2, z ≠ -pt 2 → ρ₁ < ‖φp z‖ → ‖φp z‖ < 4 / ρ₂ →
      sphere3.dbar jStd (p1cgCmp u 1) z = 0)
    (hC : ∀ z : S2, (z = -pt 2 ∨ ρ₂ < ‖φp z‖) → sphere3.dbar jStd (p1cgCmp u 2) z = 0)
    (y : chain3.X.S) (hy : P1bw9Far ρ₁ ρ₂ y) : chain3.X.dbar jStd u y = 0 := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
  rw [ntFi_dbar_comp]
  rcases p1bw9_fin3 v with rfl | rfl | rfl
  · exact hA z ((p1bw9_far0 z).1 hy)
  · obtain ⟨h1, h2⟩ := (p1bw9_far1 z).1 hy
    obtain ⟨e1, e2, e3⟩ := p1bw8_B_of_far hρ₁ hρ₂ h1 h2
    exact hB z e1 e2 e3
  · exact hC z ((p1bw9_far2 z).1 hy)

section Near

variable {u : chain3.X.S → S2}
  (hP : ∀ y, P1bw9Far (2 * Real.exp (-6 * Real.pi)) (2 * Real.exp (-6 * Real.pi)) y →
    chain3.X.dbar jStd u y = 0)
include hP

/-- The main component on the far set of the thresholds `2 e^{-6π}`. -/
theorem p1bw10_near_A (z : S2) (hz : z = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp z‖) :
    sphere3.dbar jStd (p1cgCmp u 0) z = 0 := by
  have h := hP _ ((p1bw9_far0 z).2 hz)
  rw [ntFi_dbar_comp] at h
  exact h

/-- The ghost `C` on the far set of the thresholds `2 e^{-6π}`. -/
theorem p1bw10_near_C (z : S2) (hz : z = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp z‖) :
    sphere3.dbar jStd (p1cgCmp u 2) z = 0 := by
  have h := hP _ ((p1bw9_far2 z).2 hz)
  rw [ntFi_dbar_comp] at h
  exact h

/-- The ghost `B` on `2 e^{-6π} < ‖φ z‖ < 2 e^{6π}`: there `‖φ(r z)‖ = 4 / ‖φ z‖ > 2 e^{-6π}`. -/
theorem p1bw10_near_B (z : S2) (hz : z ≠ -pt 2) (h1 : 2 * Real.exp (-6 * Real.pi) < ‖φp z‖)
    (h2 : ‖φp z‖ < 2 * Real.exp (6 * Real.pi)) :
    sphere3.dbar jStd (p1cgCmp u 1) z = 0 := by
  have hE := Real.exp_pos (-6 * Real.pi)
  have hE' := Real.exp_pos (6 * Real.pi)
  have hpos : 0 < ‖φp z‖ := by linarith
  have hz2 : z ≠ pt 2 := by
    rintro rfl; rw [p1ng_phi_pt2, norm_zero] at hpos; exact lt_irrefl _ hpos
  have hr : 2 * Real.exp (-6 * Real.pi) < ‖φp (rotS ntFlip z)‖ := by
    rw [p1bw8_phi_flip hz hz2, lt_div_iff₀ hpos]
    have := p1bw10_exp_mul
    nlinarith
  have h := hP _ ((p1bw9_far1 z).2 ⟨h1, hr⟩)
  rw [ntFi_dbar_comp] at h
  exact h

end Near

/-! ## 2. The zeros of the filled section over `a₁, a₂ ≠ 0` -/

section Chart

variable {C : NTChart chain3 ntCentre3} {hcap : NTNodeDiscs ntCentre3}

lemma p1bw10_strip_open (R : ℝ) : IsOpen {x : ℝ × ℝ | x.1 ∈ Ioo 1 (R - 1)} :=
  isOpen_Ioo.preimage continuous_fst

/-- **A holomorphic glued map of type `11` is a zero of the filled section**: on a chart on
`chain3` with local addition `p1NLoc` and necks `s₀ = 1`, under `NTCapBall`, at `(a, x)` in the
domain of the patching on `O`, with `a_j ≠ 0`, `|a_j| < 1/2` at both nodes, under `NTZeroHypO`
and `P1bw7Cmp 1 u`, `u = exp_c(η_x)`: `∂̄ (p1cgGl11 u β a₁ a₂) = 0` gives `f′(a, x) = 0`. -/
theorem p1bw10_fillG_zero_of_dbar (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1)
    (hb : NTCapBall C (ntPtdRad C hcap)) {p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0}
    (hp : p ∈ ppDom (Fin chain3.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap})
    (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
    (haj : ∀ j, p.1 j ≠ 0) (ha : ∀ j, ‖p.1 j‖ < 1 / 2) (H : NTZeroHypO C hcap p.2)
    (Hc : P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C p.2)))
    (h : sphere3.dbar jStd (p1cgGl11 (ntExp ntCentre3 C.L (ntKEta C p.2)) Neck.stdCutoff
      (p.1 p1ccrMG) (p.1 p1ccrGG)) = 0) :
    ntFillG C hcap (fun _ => ntcE C) p = 0 := by
  set u := ntExp ntCentre3 C.L (ntKEta C p.2) with hu
  have hR : ∀ j, 2 * ntSpSig C + 6 < glLength (p.1 j) := fun j =>
    p1bw9_len C (haj j) ((norm_le_pi_norm p.1 j).trans_lt hpa)
  have hRb := fun j => p1bw9_len_bounds C (hR j)
  have hρ := fun j => p1bw9_rho C (hR j)
  have hv : P1bw8Val u := by rw [hu, hL]; exact p1bw8_val_loc _
  obtain ⟨hP, hs1, hs2⟩ := p1bw8_pieces_of_dbar u isCutoff_stdCutoff (haj p1ccrMG)
    (ha p1ccrMG) (by linarith [(hRb p1ccrMG).2.1]) (by linarith [(hRb p1ccrGG).2.1]) Hc hv h
  have hfar : ∀ y, P1bw9Far (2 * Real.exp (-Real.pi * glLength (p.1 p1ccrMG)))
      (2 * Real.exp (-Real.pi * glLength (p.1 p1ccrGG))) y → chain3.X.dbar jStd u y = 0 :=
    p1bw10_far_dbar (hρ _).1 (by positivity) hP.hA
      (fun z h1 h2 h3 => hP.hB z h1 h2 (by rwa [p1bw10_four_div] at h3)) hP.hC
  have hM : ∀ j, p.1 j ≠ 0 → p1bw4GlHolMidJ C (fun _ => ntcE C) p 1 j := by
    intro j _
    rcases p1bw9_fin2 j with rfl | rfl
    · exact (p1bw5_glHolMid0_iff C hL hs0 (haj _) (ha _) (by linarith [(hRb p1ccrMG).2.1])
        (fun y hy => hs1.contDiffAt ((p1bw10_strip_open _).mem_nhds hy))).2 hP.F₁
    · exact (p1bw5_glHolMid1_iff C hL hs0 (haj _) (ha _) (by linarith [(hRb p1ccrGG).2.1])
        (fun y hy => hs2.contDiffAt ((p1bw10_strip_open _).mem_nhds hy))).2 hP.F₂
  refine p1bw4_fillG_eq_zero_of_dbarO hb _ hp hpa hO H (s₁ := 1) (σ := 3) le_rfl ?_ ?_ ?_
    (ntDeNear_ntcE C (ntCentreUp_three C) 1) ?_ ?_ (fun j hj => absurd hj (haj j)) hM
  · intro j _; linarith [(hRb j).2.2]
  · intro o; rw [hs0]; norm_num
  · intro j _ j'; rw [hs0]; linarith [(hRb j).2.2]
  · intro i q hq
    exact hfar _ (p1bw9_disc_far C (hρ _).2.1 (hρ _).2.1 i (show q ∈ closedDisc from hq.le))
  · intro o q hq1 hq3
    exact hfar _ (p1bw9_neck_far C (hρ _).2.2 (hρ _).2.2 o hq1.le hq3)

/-- **A zero of the filled section has a holomorphic glued map of type `11`**: in the setting
of `p1bw10_fillG_zero_of_dbar`, under `P1bw7Cmp 1 u` and `P1bw7Cmp ∞ u` (the smooth points),
`f′(a, x) = 0` gives `∂̄ (p1cgGl11 u β a₁ a₂) = 0`. -/
theorem p1bw10_dbar_of_fillG_zero (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1)
    (hb : NTCapBall C (ntPtdRad C hcap)) {p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0}
    (hp : p ∈ ppDom (Fin chain3.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap})
    (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
    (haj : ∀ j, p.1 j ≠ 0) (ha : ∀ j, ‖p.1 j‖ < 1 / 2) (H : NTZeroHypO C hcap p.2)
    (Hc : P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C p.2)))
    (Hs : P1bw7Cmp ∞ (ntExp ntCentre3 C.L (ntKEta C p.2)))
    (h0 : ntFillG C hcap (fun _ => ntcE C) p = 0) :
    sphere3.dbar jStd (p1cgGl11 (ntExp ntCentre3 C.L (ntKEta C p.2)) Neck.stdCutoff
      (p.1 p1ccrMG) (p.1 p1ccrGG)) = 0 := by
  set u := ntExp ntCentre3 C.L (ntKEta C p.2) with hu
  have hR : ∀ j, 2 * ntSpSig C + 6 < glLength (p.1 j) := fun j =>
    p1bw9_len C (haj j) ((norm_le_pi_norm p.1 j).trans_lt hpa)
  have hRb := fun j => p1bw9_len_bounds C (hR j)
  have hv : P1bw8Val u := by rw [hu, hL]; exact p1bw8_val_loc _
  obtain ⟨hd, hn, -, hM⟩ := p1bw4_fillG_zero_dbarO hb _ hp hpa hO H (s₁ := 1) (σ := 3) le_rfl
    (fun j _ => by linarith [(hRb j).2.2]) (fun o => by rw [hs0]; norm_num)
    (fun j _ j' => by rw [hs0]; linarith [(hRb j).2.2])
    (ntDeNear_ntcE C (ntCentreUp_three C) 1) h0
  have hP := p1bw9_cover_glued C (P := fun y => chain3.X.dbar jStd u y = 0) hd hn
  have HsL : P1bw7Cmp ∞ (ntExp ntCentre3 p1NLoc (ntKEta C p.2)) := by rw [← hL]; exact Hs
  have hF : ∀ y : ℝ × ℝ, 1 < y.1 →
      ContDiffAt ℝ ∞ (p1bw6F Neck.stdCutoff (p.1 p1ccrMG) (p1cgW1 u)) y ∧
        ContDiffAt ℝ ∞ (p1bw6F Neck.stdCutoff (p.1 p1ccrGG) (p1cgW2 u)) y := fun y hy => by
    have h1 := (p1bw5_contDiffAt_F (a := p.1 p1ccrMG) HsL hy).1
    have h2 := (p1bw5_contDiffAt_F (a := p.1 p1ccrGG) HsL hy).2
    rw [← hL] at h1 h2
    exact ⟨h1, h2⟩
  have hF₁ := (p1bw5_glHolMid0_iff C hL hs0 (haj _) (ha _) (by linarith [(hRb p1ccrMG).2.1])
    (fun y hy => (hF y hy.1).1)).1 (hM _ (haj _))
  have hF₂ := (p1bw5_glHolMid1_iff C hL hs0 (haj _) (ha _) (by linarith [(hRb p1ccrGG).2.1])
    (fun y hy => (hF y hy.1).2)).1 (hM _ (haj _))
  have hpc := p1bw8_pieces_of_near u isCutoff_stdCutoff (haj p1ccrMG) (ha p1ccrMG) Hc hv
    (by linarith [(hRb p1ccrMG).2.1]) (by linarith [(hRb p1ccrGG).2.1])
    (p1bw10_near_A hP) (p1bw10_near_B hP) (p1bw10_near_C hP) hF₁ hF₂
  exact p1bw8_dbar_of_pieces u isCutoff_stdCutoff (haj p1ccrMG) (ha p1ccrMG)
    (by linarith [(hRb p1ccrMG).2.1]) (by linarith [(hRb p1ccrGG).2.1]) Hc hv hpc

/-- **A holomorphic object of type `11` is a zero of the filled section** (`M_κ` is a
holomorphic automorphism, `GWMemoir.p1bw8_dbar_mob`). -/
theorem p1bw10_obj_zero_of_dbar (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1)
    (hb : NTCapBall C (ntPtdRad C hcap)) {p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0}
    (hp : p ∈ ppDom (Fin chain3.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap})
    (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
    (haj : ∀ j, p.1 j ≠ 0) (ha : ∀ j, ‖p.1 j‖ < 1 / 2) (H : NTZeroHypO C hcap p.2)
    (Hc : P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C p.2)))
    (hA : P1CornerAdm C (ntKEta C p.2)) (κ : p1Conf3)
    (h : (p1CObj11 hA isCutoff_stdCutoff κ (haj p1ccrMG) (ha p1ccrMG) (haj p1ccrGG)
      (ha p1ccrGG)).dbar jStd = 0) :
    ntFillG C hcap (fun _ => ntcE C) p = 0 :=
  p1bw10_fillG_zero_of_dbar hL hs0 hb hp hpa hO haj ha H Hc
    ((p1bw8_dbar_mob hA isCutoff_stdCutoff κ _ _ _ _).1 h)

/-- **A zero of the filled section at a smooth point has a holomorphic object of type `11`.** -/
theorem p1bw10_obj_dbar_of_zero (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1)
    (hb : NTCapBall C (ntPtdRad C hcap)) {p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0}
    (hp : p ∈ ppDom (Fin chain3.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap})
    (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
    (haj : ∀ j, p.1 j ≠ 0) (ha : ∀ j, ‖p.1 j‖ < 1 / 2) (H : NTZeroHypO C hcap p.2)
    (Hc : P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C p.2)))
    (Hs : P1bw7Cmp ∞ (ntExp ntCentre3 C.L (ntKEta C p.2)))
    (hA : P1CornerAdm C (ntKEta C p.2)) (κ : p1Conf3)
    (h0 : ntFillG C hcap (fun _ => ntcE C) p = 0) :
    (p1CObj11 hA isCutoff_stdCutoff κ (haj p1ccrMG) (ha p1ccrMG) (haj p1ccrGG)
      (ha p1ccrGG)).dbar jStd = 0 :=
  (p1bw8_dbar_mob hA isCutoff_stdCutoff κ _ _ _ _).2
    (p1bw10_dbar_of_fillG_zero hL hs0 hb hp hpa hO haj ha H Hc Hs h0)

end Chart

/-! ## 3. The corner charts `C_{s,j}` over `a₁, a₂ ≠ 0` -/

section Corner

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **The zeros on `C_{s,j}` over `a₁, a₂ ≠ 0`**: for radii `rC s j ≤ p1bw12Rad D`, at a point
`((a₁, a₂), η)` of `C_{s,j}` with `a₁, a₂ ≠ 0`, a holomorphic object is a zero of `p1bcCg`, and
if `η` is a smooth point, a zero of `p1bcCg` has a holomorphic object. -/
theorem p1bw10_glued11 (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D) (s : Fin 3) (j : Fin nC)
    (x : (p1gbΨ D In h322 (.C s j)).O) (h₁ : x.down.1.1.1 ≠ 0) (h₂ : x.down.1.1.2 ≠ 0) :
    (((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0 →
        p1bcCg CF In h322 s j x = 0) ∧
      (x.down.1.2 ∈ (ntEuSc D.CC).smooth → p1bcCg CF In h322 s j x = 0 →
        ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0) := by
  obtain ⟨hpa, hO, hr, -⟩ := (p1cuO_mem_iff D.CC isCutoff_stdCutoff).1 x.down.2
  set p := p1bcCL D.CC 0 x.down.1 with hpdef
  have e1 : p.1 p1ccrMG = x.down.1.1.1 := rfl
  have e2 : p.1 p1ccrGG = x.down.1.1.2 := rfl
  have hpa' : ‖p.1‖ < ntSpA1 D.CC := by
    have : ‖p.1‖ = ‖x.down.1.1‖ := p1bcℓ_norm _
    rw [this]; exact hpa
  have hO' : ntProj D.CC isCutoff_stdCutoff p.1 p.2 = p.2 := hO
  have hp : p ∈ ppDom (Fin chain3.k → ℂ) (ntEuSc D.CC) (ntA0 D.CC)
      {x | ‖x‖ < ntPtdRad D.CC ntNodeDiscs_centre3} :=
    ⟨hpa'.trans_le (p1gb9_ntSpA1_le_ntA0 D.CC),
      (hr.trans_le (CF.hrC s j)).trans_le (ntIdxRad_le D.CC ntNodeDiscs_centre3)⟩
  have haj : ∀ j, p.1 j ≠ 0 := fun j => by
    rcases p1bw9_fin2 j with rfl | rfl
    · rw [e1]; exact h₁
    · rw [e2]; exact h₂
  have ha : ∀ j, ‖p.1 j‖ < 1 / 2 := fun j => by
    rcases p1bw9_fin2 j with rfl | rfl
    · rw [e1]; exact p1co_half₁ (p1cuPt x.down)
    · rw [e2]; exact p1co_half₂ (p1cuPt x.down)
  have hrC' : ‖x.down.1.2‖ < p1bwCRad D :=
    hr.trans_le ((hrC s j).trans (p1bw12Rad_le_C D))
  have hr7 : ‖x.down.1.2‖ < p1bw12R7 D.CC :=
    hr.trans_le ((hrC s j).trans (p1bw12Rad_le_7 D))
  have H : NTZeroHypO D.CC ntNodeDiscs_centre3 p.2 :=
    (p1bwRad_spec D.CC ntNodeDiscs_centre3 p1bcC_capBall hrC').1
  have Hc : P1bw7Cmp 1 (ntExp ntCentre3 D.CC.L (ntKEta D.CC p.2)) :=
    (p1bw12R7_spec D.CC).1 _ hr7
  have hobj : ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0 ↔
      sphere3.dbar jStd (p1cgGl11 (ntExp ntCentre3 D.CC.L (ntKEta D.CC p.2)) Neck.stdCutoff
        (p.1 p1ccrMG) (p.1 p1ccrGG)) = 0 := by
    rw [p1bwC_obj_dbar, p1CObj_of_11 _ _ _ h₁ h₂]
    exact p1bw8_dbar_mob _ _ _ _ _ _ _
  rw [p1bwC_g_iff CF In h322 s j x, hobj]
  refine ⟨fun h => p1bw10_fillG_zero_of_dbar D.hL D.hC1 p1bcC_capBall hp hpa' hO' haj ha H Hc h,
    fun hsm h0 => ?_⟩
  have Hs : P1bw7Cmp ∞ (ntExp ntCentre3 D.CC.L (ntKEta D.CC p.2)) :=
    (p1bw12R7_spec D.CC).2 _ hsm hr7
  exact p1bw10_dbar_of_fillG_zero D.hL D.hC1 p1bcC_capBall hp hpa' hO' haj ha H Hc Hs h0

end Corner

/-! ## 4. The hypotheses are satisfiable -/

/-- **The hypotheses of `p1bw10_fillG_zero_of_dbar` and `p1bw10_dbar_of_fillG_zero` other than
the vanishing hold together**: on a corner chart (`C.L = p1NLoc`, `s₀ = 1`), at a point `(a, 0)`
with `a_j = r > 0` at both nodes. -/
theorem p1bw10_sat :
    ∃ C : NTChart chain3 ntCentre3, C.L = p1NLoc ∧ (∀ o, C.A.s0 o = 1) ∧
      NTCapBall C (ntPtdRad C ntNodeDiscs_centre3) ∧
      ∃ p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0,
        p ∈ ppDom (Fin chain3.k → ℂ) (ntEuSc C) (ntA0 C)
          {x | ‖x‖ < ntPtdRad C ntNodeDiscs_centre3} ∧
        ‖p.1‖ < ntSpA1 C ∧ ntProj C isCutoff_stdCutoff p.1 p.2 = p.2 ∧
        (∀ j, p.1 j ≠ 0 ∧ ‖p.1 j‖ < 1 / 2) ∧ NTZeroHypO C ntNodeDiscs_centre3 p.2 ∧
        P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C p.2)) ∧
        P1bw7Cmp ∞ (ntExp ntCentre3 C.L (ntKEta C p.2)) := by
  obtain ⟨C, h1, hL, -⟩ := p1corner_exists_chart
  have hb : NTCapBall C (ntPtdRad C ntNodeDiscs_centre3) := ntCapBall_p1NLoc C hL _
  obtain ⟨r₇, hr₇, H1, H2⟩ := p1bw7_exists_chain3 C
  set r : ℝ := min (ntA0 C) (ntSpA1 C) / 2
  have hm : 0 < min (ntA0 C) (ntSpA1 C) := lt_min (ntA0_pos C) (ntSpA1_pos C)
  have hr : 0 < r := half_pos hm
  have hlt : r < min (ntA0 C) (ntSpA1 C) := half_lt_self hm
  set a : Fin chain3.k → ℂ := fun _ => (r : ℂ)
  have hn : ‖a‖ ≤ r := by
    refine (pi_norm_le_iff_of_nonneg hr.le).2 fun j => ?_
    simp only [a, Complex.norm_real, Real.norm_of_nonneg hr.le, le_refl]
  have h0 : ‖(0 : (ntEuSc C) 0)‖ < p1bwRad C ntNodeDiscs_centre3 hb := by
    rw [norm_zero]; exact p1bwRad_pos _ _ _
  have h07 : ‖(0 : (ntEuSc C) 0)‖ < r₇ := by rw [norm_zero]; exact hr₇
  refine ⟨C, hL, h1, hb, (a, 0), ⟨?_, ?_⟩, ?_, map_zero _, fun j => ⟨?_, ?_⟩,
    (p1bwRad_spec C ntNodeDiscs_centre3 hb h0).1, H1 0 h07,
    H2 0 (Submodule.zero_mem _) h07⟩
  · change ‖a‖ < ntA0 C
    exact hn.trans_lt (hlt.trans_le (min_le_left _ _))
  · change ‖(0 : (ntEuSc C) 0)‖ < ntPtdRad C ntNodeDiscs_centre3
    rw [norm_zero]; exact ntPtdRad_pos C _
  · change ‖a‖ < ntSpA1 C
    exact hn.trans_lt (hlt.trans_le (min_le_right _ _))
  · change ((r : ℝ) : ℂ) ≠ 0
    exact_mod_cast hr.ne'
  · change ‖((r : ℝ) : ℂ)‖ < 1 / 2
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (hlt.trans_le (min_le_right _ _)).trans_le (ntSpA1_le_half C)

end GWMemoir
