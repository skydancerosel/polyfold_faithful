import GWMemoir.P1BunW11
import GWMemoir.P1BunW5
import GWMemoir.P1BunW12

/-!
# The zeros of the Cauchy–Riemann section on the corner charts over the parameters of types `10`
# and `01`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116),
Propositions 4.7, 4.23 (pp. 102–118) and Theorem 1.12 (p. 9: the section `∂̄_J` vanishes exactly
at the holomorphic objects), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the corner charts over `a₁ ≠ 0 = a₂`
(type `10`) and `a₁ = 0 ≠ a₂` (type `01`).

On a chart `C : NTChart chain3 ntCentre3` with local addition `p1NLoc` and necks `s₀ = 1`, at a
point `p = (a, x)` of the retract `O` with `‖a‖ < ntSpA1 C`, under `NTZeroHypO`, with
`u = exp_{c.fold}(η_x)`:

* **`p1bw11_fillG_zero10`**: if `u` has `P1bw7Cmp 1` and the glued map `G₁₀` of type `10` is
  holomorphic off the nodal points, then `f′(a, x) = 0` (`GWMemoir.p1bw4_fillG_eq_zero_of_dbarO`
  with the far sets `GWMemoir.P1bw9Far` of thresholds `2 e^{-πR₁}` and `0`, and
  `GWMemoir.p1bw5_glHolMid0_iff` at the glued node);
* **`p1bw11_dbar10_of_fillG`**: if `u` has `P1bw7Cmp ∞` and `f′(a, x) = 0`, then `G₁₀` is
  holomorphic off the nodal points (`GWMemoir.p1bw4_fillG_zero_dbarO`,
  `GWMemoir.p1bw9_cover_mixed1`, `GWMemoir.p1bw11_dbar10_of_near`);
* `p1bw11_fillG_zero01`, `p1bw11_dbar01_of_fillG`: the same for type `01`.

On the corner charts `C_{s,j}` of a family `D` with radii `rC s j ≤ p1bw12Rad D`:

* **`p1bw11_glued10`**, **`p1bw11_glued01`**: at the points of types `10` and `01`, the two
  clauses of `GWMemoir.P1BW12Glued`: a holomorphic object is a zero of `p1bcCg`, and at a smooth
  point a zero of `p1bcCg` whose object has a continuous `∂̄` has a holomorphic object (the
  nodal points by `GWMemoir.p1bw11_obj10_dbar`, `GWMemoir.p1bw11_obj01_dbar`);
* `p1bw11_sat`: the hypotheses of the chart statements hold together at the centre of a corner
  chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist isCutoff_stdCutoff)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

lemma p1bw11_two_exp_lt_two : 2 * Real.exp (-6 * Real.pi) < 2 := by
  have : Real.exp (-6 * Real.pi) < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
  linarith

/-! ## 1. The chart statements -/

section Chart

variable (C : NTChart chain3 ntCentre3) (hcap : NTNodeDiscs ntCentre3) (hL : C.L = p1NLoc)
  (hs0 : ∀ o, C.A.s0 o = 1) (hb : NTCapBall C (ntPtdRad C hcap))
  {p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0}
  (hp : p ∈ ppDom (Fin chain3.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap})
  (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
  (H : NTZeroHypO C hcap p.2)

include hL in
lemma p1bw11_val : P1bw8Val (ntExp ntCentre3 C.L (ntKEta C p.2)) := by
  rw [hL]; exact p1bw8_val_loc _

include hs0 in
lemma p1bw11_sig1 : ∀ o, C.A.s0 o + 1 ≤ 3 := fun o => by rw [hs0]; norm_num

include hs0 in
lemma p1bw11_sig2 {a : ℂ} (h : 8 < glLength a) : ∀ j', (3 : ℝ) + 2 < glLength a / 2 + C.A.s0 j' :=
  fun j' => by rw [hs0]; linarith

include hb hp hpa hO H hL hs0

/-- **Type `10`: a holomorphic glued map gives a zero of `f′`.** -/
theorem p1bw11_fillG_zero10 (ha0 : p.1 p1ccrMG ≠ 0) (ha2 : p.1 p1ccrGG = 0)
    (ha : ‖p.1 p1ccrMG‖ < 1 / 2) (Hc : P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C p.2)))
    (hdb : ∀ y : S22, y ≠ Sum.inl (pt 2) → y ≠ Sum.inr (pt 2) →
      twoSpheres.dbar jStd (p1cgGl10 (ntExp ntCentre3 C.L (ntKEta C p.2)) Neck.stdCutoff
        (p.1 p1ccrMG)) y = 0) :
    ntFillG C hcap (fun _ => ntcE C) p = 0 := by
  have hv := p1bw11_val C hL (p := p)
  have hlen := p1bw9_len C ha0 ((norm_le_pi_norm p.1 p1ccrMG).trans_lt hpa)
  obtain ⟨-, hR6, hR8⟩ := p1bw9_len_bounds C hlen
  obtain ⟨-, hρf, hρ6⟩ := p1bw9_rho C hlen
  obtain ⟨hpc, hF⟩ := p1bw11_pieces10_of_dbar (hβ := isCutoff_stdCutoff) Hc hv (by linarith) hdb
  have hFar : ∀ y, P1bw9Far (2 * Real.exp (-Real.pi * glLength (p.1 p1ccrMG))) 0 y →
      chain3.X.dbar jStd (ntExp ntCentre3 C.L (ntKEta C p.2)) y = 0 := fun y hy =>
    p1bw11_far10 hpc hy
  have h2 := p1bw11_two_exp_lt_two
  refine p1bw4_fillG_eq_zero_of_dbarO hb _ hp hpa hO H (s₁ := 1) (σ := 3) le_rfl
    (fun j hj => ?_) (p1bw11_sig1 C hs0) (fun j hj => ?_) (ntDeNear_ntcE C (ntCentreUp_three C) 1)
    (fun i q hq => hFar _ (p1bw9_disc_far C hρf (by positivity) i (show q ∈ closedDisc from hq.le)))
    (fun o q hq hq3 => hFar _ (p1bw9_neck_far C hρ6 (by positivity) o hq.le hq3))
    (fun j hj o ho q hq => ?_) (fun j hj => ?_)
  · rcases p1bw9_fin2 j with rfl | rfl
    · linarith
    · exact absurd ha2 hj
  · rcases p1bw9_fin2 j with rfl | rfl
    · exact p1bw11_sig2 C hs0 hR8
    · exact absurd ha2 hj
  · rcases p1bw9_fin2 j with rfl | rfl
    · exact absurd hj ha0
    · exact hFar _ (p1bw9_neck_far1 C (by linarith) ho hq.le (by positivity))
  · rcases p1bw9_fin2 j with rfl | rfl
    · refine (p1bw5_glHolMid0_iff C hL hs0 ha0 ha (by linarith) fun y hy =>
        hF.contDiffAt ((isOpen_Ioo.preimage continuous_fst).mem_nhds hy)).2 hpc.F₁
    · exact absurd ha2 hj

/-- **Type `10`: at `P1bw7Cmp ∞`, a zero of `f′` has a glued map holomorphic off the nodal
points.** -/
theorem p1bw11_dbar10_of_fillG (ha0 : p.1 p1ccrMG ≠ 0) (ha2 : p.1 p1ccrGG = 0)
    (ha : ‖p.1 p1ccrMG‖ < 1 / 2) (Hc : P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C p.2)))
    (Hs : P1bw7Cmp ∞ (ntExp ntCentre3 C.L (ntKEta C p.2)))
    (h0 : ntFillG C hcap (fun _ => ntcE C) p = 0) :
    ∀ y : S22, y ≠ Sum.inl (pt 2) → y ≠ Sum.inr (pt 2) →
      twoSpheres.dbar jStd (p1cgGl10 (ntExp ntCentre3 C.L (ntKEta C p.2)) Neck.stdCutoff
        (p.1 p1ccrMG)) y = 0 := by
  have hv := p1bw11_val C hL (p := p)
  have hlen := p1bw9_len C ha0 ((norm_le_pi_norm p.1 p1ccrMG).trans_lt hpa)
  obtain ⟨-, hR6, hR8⟩ := p1bw9_len_bounds C hlen
  obtain ⟨hd, hn, hu, hM⟩ := p1bw4_fillG_zero_dbarO hb _ hp hpa hO H (s₁ := 1) (σ := 3) le_rfl
    (fun j hj => by
      rcases p1bw9_fin2 j with rfl | rfl
      · linarith
      · exact absurd ha2 hj)
    (p1bw11_sig1 C hs0)
    (fun j hj => by
      rcases p1bw9_fin2 j with rfl | rfl
      · exact p1bw11_sig2 C hs0 hR8
      · exact absurd ha2 hj)
    (ntDeNear_ntcE C (ntCentreUp_three C) 1) h0
  have hP := p1bw9_cover_mixed1 C
    (P := fun y => chain3.X.dbar jStd (ntExp ntCentre3 C.L (ntKEta C p.2)) y = 0) hd
    (fun o q hq hq3 => hn o q hq hq3) (fun o ho q hq => hu p1ccrGG ha2 o ho q hq)
  obtain ⟨hA6, hB6, hC⟩ := p1bw11_near10 hP
  have Hs' : P1bw7Cmp ∞ (ntExp ntCentre3 p1NLoc (ntKEta C p.2)) := hL ▸ Hs
  have hF₁ := (p1bw5_glHolMid0_iff C hL hs0 ha0 ha (by linarith) fun y hy => by
    rw [hL]; exact (p1bw5_contDiffAt_F Hs' hy.1).1).1 (hM p1ccrMG ha0)
  exact p1bw11_dbar10_of_near (hβ := isCutoff_stdCutoff) Hc hv (by linarith) hA6 hB6 hC hF₁

/-- **Type `01`: a holomorphic glued map gives a zero of `f′`.** -/
theorem p1bw11_fillG_zero01 (ha1 : p.1 p1ccrMG = 0) (ha0 : p.1 p1ccrGG ≠ 0)
    (ha : ‖p.1 p1ccrGG‖ < 1 / 2) (Hc : P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C p.2)))
    (hdb : ∀ y : S22, y ≠ Sum.inl (pt 2) → y ≠ Sum.inr (pt 2) →
      twoSpheres.dbar jStd (p1cgGl01 (ntExp ntCentre3 C.L (ntKEta C p.2)) Neck.stdCutoff
        (p.1 p1ccrGG)) y = 0) :
    ntFillG C hcap (fun _ => ntcE C) p = 0 := by
  have hv := p1bw11_val C hL (p := p)
  have hlen := p1bw9_len C ha0 ((norm_le_pi_norm p.1 p1ccrGG).trans_lt hpa)
  obtain ⟨-, hR6, hR8⟩ := p1bw9_len_bounds C hlen
  obtain ⟨-, hρf, hρ6⟩ := p1bw9_rho C hlen
  obtain ⟨hpc, hF⟩ := p1bw11_pieces01_of_dbar (hβ := isCutoff_stdCutoff) Hc hv (by linarith) hdb
  have hFar : ∀ y, P1bw9Far 0 (2 * Real.exp (-Real.pi * glLength (p.1 p1ccrGG))) y →
      chain3.X.dbar jStd (ntExp ntCentre3 C.L (ntKEta C p.2)) y = 0 := fun y hy =>
    p1bw11_far01 hpc hy
  have h2 := p1bw11_two_exp_lt_two
  refine p1bw4_fillG_eq_zero_of_dbarO hb _ hp hpa hO H (s₁ := 1) (σ := 3) le_rfl
    (fun j hj => ?_) (p1bw11_sig1 C hs0) (fun j hj => ?_) (ntDeNear_ntcE C (ntCentreUp_three C) 1)
    (fun i q hq => hFar _ (p1bw9_disc_far C (by positivity) hρf i (show q ∈ closedDisc from hq.le)))
    (fun o q hq hq3 => hFar _ (p1bw9_neck_far C (by positivity) hρ6 o hq.le hq3))
    (fun j hj o ho q hq => ?_) (fun j hj => ?_)
  · rcases p1bw9_fin2 j with rfl | rfl
    · exact absurd ha1 hj
    · linarith
  · rcases p1bw9_fin2 j with rfl | rfl
    · exact absurd ha1 hj
    · exact p1bw11_sig2 C hs0 hR8
  · rcases p1bw9_fin2 j with rfl | rfl
    · exact hFar _ (p1bw9_neck_far0 C (by linarith) ho hq.le (by positivity))
    · exact absurd hj ha0
  · rcases p1bw9_fin2 j with rfl | rfl
    · exact absurd ha1 hj
    · refine (p1bw5_glHolMid1_iff C hL hs0 ha0 ha (by linarith) fun y hy =>
        hF.contDiffAt ((isOpen_Ioo.preimage continuous_fst).mem_nhds hy)).2 hpc.F₂

/-- **Type `01`: at `P1bw7Cmp ∞`, a zero of `f′` has a glued map holomorphic off the nodal
points.** -/
theorem p1bw11_dbar01_of_fillG (ha1 : p.1 p1ccrMG = 0) (ha0 : p.1 p1ccrGG ≠ 0)
    (ha : ‖p.1 p1ccrGG‖ < 1 / 2) (Hc : P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C p.2)))
    (Hs : P1bw7Cmp ∞ (ntExp ntCentre3 C.L (ntKEta C p.2)))
    (h0 : ntFillG C hcap (fun _ => ntcE C) p = 0) :
    ∀ y : S22, y ≠ Sum.inl (pt 2) → y ≠ Sum.inr (pt 2) →
      twoSpheres.dbar jStd (p1cgGl01 (ntExp ntCentre3 C.L (ntKEta C p.2)) Neck.stdCutoff
        (p.1 p1ccrGG)) y = 0 := by
  have hv := p1bw11_val C hL (p := p)
  have hlen := p1bw9_len C ha0 ((norm_le_pi_norm p.1 p1ccrGG).trans_lt hpa)
  obtain ⟨-, hR6, hR8⟩ := p1bw9_len_bounds C hlen
  obtain ⟨hd, hn, hu, hM⟩ := p1bw4_fillG_zero_dbarO hb _ hp hpa hO H (s₁ := 1) (σ := 3) le_rfl
    (fun j hj => by
      rcases p1bw9_fin2 j with rfl | rfl
      · exact absurd ha1 hj
      · linarith)
    (p1bw11_sig1 C hs0)
    (fun j hj => by
      rcases p1bw9_fin2 j with rfl | rfl
      · exact absurd ha1 hj
      · exact p1bw11_sig2 C hs0 hR8)
    (ntDeNear_ntcE C (ntCentreUp_three C) 1) h0
  have hP := p1bw9_cover_mixed0 C
    (P := fun y => chain3.X.dbar jStd (ntExp ntCentre3 C.L (ntKEta C p.2)) y = 0) hd
    (fun o ho q hq => hu p1ccrMG ha1 o ho q hq) (fun o q hq hq3 => hn o q hq hq3)
  obtain ⟨hA, hB6, hC6⟩ := p1bw11_near01 hP
  have Hs' : P1bw7Cmp ∞ (ntExp ntCentre3 p1NLoc (ntKEta C p.2)) := hL ▸ Hs
  have hF₂ := (p1bw5_glHolMid1_iff C hL hs0 ha0 ha (by linarith) fun y hy => by
    rw [hL]; exact (p1bw5_contDiffAt_F Hs' hy.1).2).1 (hM p1ccrGG ha0)
  exact p1bw11_dbar01_of_near (hβ := isCutoff_stdCutoff) Hc hv (by linarith) hA hB6 hC6 hF₂

end Chart

/-! ## 2. The corner charts `C_{s,j}` -/

section Corner

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

include CF in
/-- **The data of the chart statements at a point of `C_{s,j}`.** -/
theorem p1bw11_data (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O) :
    p1bcCL D.CC 0 x.down.1 ∈ ppDom (Fin chain3.k → ℂ) (ntEuSc D.CC) (ntA0 D.CC)
        {x | ‖x‖ < ntPtdRad D.CC ntNodeDiscs_centre3} ∧
      ‖(p1bcCL D.CC 0 x.down.1).1‖ < ntSpA1 D.CC ∧
      ntProj D.CC isCutoff_stdCutoff (p1bcCL D.CC 0 x.down.1).1 (p1bcCL D.CC 0 x.down.1).2 =
        (p1bcCL D.CC 0 x.down.1).2 := by
  obtain ⟨h1, hP, hr, -⟩ := (p1cuO_mem_iff D.CC isCutoff_stdCutoff).1 x.down.2
  have hn : ‖(p1bcCL D.CC 0 x.down.1).1‖ = ‖x.down.1.1‖ := p1bcℓ_norm x.down.1.1
  refine ⟨⟨?_, ?_⟩, by rw [hn]; exact h1, hP⟩
  · change ‖(p1bcCL D.CC 0 x.down.1).1‖ < ntA0 D.CC
    rw [hn]; exact h1.trans_le (p1gb9_ntSpA1_le_ntA0 D.CC)
  · change ‖x.down.1.2‖ < ntPtdRad D.CC ntNodeDiscs_centre3
    exact hr.trans_le ((CF.hrC s j).trans (ntIdxRad_le D.CC ntNodeDiscs_centre3))

include hrC

omit CF in
/-- **The regularity at a point of `C_{s,j}`** for `rC s j ≤ p1bw12Rad D`. -/
theorem p1bw11_reg (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O) :
    NTZeroHypO D.CC ntNodeDiscs_centre3 x.down.1.2 ∧
      P1bw7Cmp 1 (ntExp ntCentre3 D.CC.L (ntKEta D.CC x.down.1.2)) ∧
      (x.down.1.2 ∈ (ntEuSc D.CC).smooth →
        P1bw7Cmp ∞ (ntExp ntCentre3 D.CC.L (ntKEta D.CC x.down.1.2))) := by
  have hr := p1bwC_norm_lt In h322 s j x
  have hrc : ‖x.down.1.2‖ < p1bwCRad D := hr.trans_le ((hrC s j).trans (p1bw12Rad_le_C D))
  have hr7 : ‖x.down.1.2‖ < p1bw12R7 D.CC := hr.trans_le ((hrC s j).trans (p1bw12Rad_le_7 D))
  exact ⟨(p1bwRad_spec D.CC ntNodeDiscs_centre3 p1bcC_capBall hrc).1,
    (p1bw12R7_spec D.CC).1 _ hr7, fun hs => (p1bw12R7_spec D.CC).2 _ hs hr7⟩

/-- **The points of type `10` of `C_{s,j}`**: the two clauses of `P1BW12Glued`. -/
theorem p1bw11_glued10 (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O)
    (h₁ : x.down.1.1.1 ≠ 0) (h₂ : x.down.1.1.2 = 0) :
    (((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0 →
        p1bcCg CF In h322 s j x = 0) ∧
      (x.down.1.2 ∈ (ntEuSc D.CC).smooth → p1bcCg CF In h322 s j x = 0 →
        IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).u
          (((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd) →
        ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0) := by
  obtain ⟨hp, hpa, hO⟩ := p1bw11_data CF In h322 s j x
  obtain ⟨H, Hc, Hs⟩ := p1bw11_reg In h322 hrC s j x
  have ha := p1co_half₁ (p1cuPt x.down)
  let q := p1cuPt x.down
  refine ⟨fun h => ?_, fun hsm h hc => ?_⟩
  · rw [p1bwC_obj_dbar, p1CObj_of_10 _ _ _ h₁ h₂] at h
    rw [p1bwC_g_iff]
    refine p1bw11_fillG_zero10 D.CC ntNodeDiscs_centre3 D.hL D.hC1 p1bcC_capBall hp hpa hO H
      h₁ h₂ ha Hc fun y h1 h2 => ?_
    exact (p1bw11_obj10_iff _ isCutoff_stdCutoff _ h₁ ha y).1 (congrFun h y)
  · have h0 := (p1bwC_g_iff CF In h322 s j x).1 h
    have hc' : IsContForm (X := (p1CObj (D.hRC s j) isCutoff_stdCutoff q).dom)
        (p1CObj (D.hRC s j) isCutoff_stdCutoff q).u
        ((p1CObj (D.hRC s j) isCutoff_stdCutoff q).dbar jStd) := hc
    have e := p1CObj_of_10 (D.hRC s j) isCutoff_stdCutoff q h₁ h₂
    rw [e] at hc'
    refine (p1bwC_obj_dbar In h322 s j x).2 ?_
    rw [e]
    have hnn : ∀ y : S22, y ≠ Sum.inl (pt 2) → y ≠ Sum.inr (pt 2) →
        twoSpheres.dbar jStd (p1cgGl10 (ntExp ntCentre3 D.CC.L
          (ntKEta D.CC (p1bcCL D.CC 0 x.down.1).2))
          Neck.stdCutoff ((p1bcCL D.CC 0 x.down.1).1 p1ccrMG)) y = 0 :=
      p1bw11_dbar10_of_fillG D.CC ntNodeDiscs_centre3 D.hL D.hC1 p1bcC_capBall
        (p := p1bcCL D.CC 0 x.down.1) hp hpa hO H
        h₁ h₂ ha Hc (Hs hsm) h0
    exact p1bw11_obj10_dbar _ isCutoff_stdCutoff _ h₁ ha hnn hc'

/-- **The points of type `01` of `C_{s,j}`**: the two clauses of `P1BW12Glued`. -/
theorem p1bw11_glued01 (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O)
    (h₁ : x.down.1.1.1 = 0) (h₂ : x.down.1.1.2 ≠ 0) :
    (((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0 →
        p1bcCg CF In h322 s j x = 0) ∧
      (x.down.1.2 ∈ (ntEuSc D.CC).smooth → p1bcCg CF In h322 s j x = 0 →
        IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).u
          (((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd) →
        ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0) := by
  obtain ⟨hp, hpa, hO⟩ := p1bw11_data CF In h322 s j x
  obtain ⟨H, Hc, Hs⟩ := p1bw11_reg In h322 hrC s j x
  have ha := p1co_half₂ (p1cuPt x.down)
  let q := p1cuPt x.down
  refine ⟨fun h => ?_, fun hsm h hc => ?_⟩
  · rw [p1bwC_obj_dbar, p1CObj_of_01 _ _ _ h₁ h₂] at h
    rw [p1bwC_g_iff]
    refine p1bw11_fillG_zero01 D.CC ntNodeDiscs_centre3 D.hL D.hC1 p1bcC_capBall hp hpa hO H
      h₁ h₂ ha Hc fun y h1 h2 => ?_
    exact (p1bw11_obj01_iff _ isCutoff_stdCutoff _ h₂ ha y).1 (congrFun h y)
  · have h0 := (p1bwC_g_iff CF In h322 s j x).1 h
    have hc' : IsContForm (X := (p1CObj (D.hRC s j) isCutoff_stdCutoff q).dom)
        (p1CObj (D.hRC s j) isCutoff_stdCutoff q).u
        ((p1CObj (D.hRC s j) isCutoff_stdCutoff q).dbar jStd) := hc
    have e := p1CObj_of_01 (D.hRC s j) isCutoff_stdCutoff q h₁ h₂
    rw [e] at hc'
    refine (p1bwC_obj_dbar In h322 s j x).2 ?_
    rw [e]
    have hnn : ∀ y : S22, y ≠ Sum.inl (pt 2) → y ≠ Sum.inr (pt 2) →
        twoSpheres.dbar jStd (p1cgGl01 (ntExp ntCentre3 D.CC.L
          (ntKEta D.CC (p1bcCL D.CC 0 x.down.1).2))
          Neck.stdCutoff ((p1bcCL D.CC 0 x.down.1).1 p1ccrGG)) y = 0 :=
      p1bw11_dbar01_of_fillG D.CC ntNodeDiscs_centre3 D.hL D.hC1 p1bcC_capBall
        (p := p1bcCL D.CC 0 x.down.1) hp hpa hO H
        h₁ h₂ ha Hc (Hs hsm) h0
    exact p1bw11_obj01_dbar _ isCutoff_stdCutoff _ h₂ ha hnn hc'

end Corner

/-! ## 3. Satisfiability -/

/-- **The hypotheses of the chart statements hold together** at the points `((t, 0), 0)` (type
`10`) and `((0, t), 0)` (type `01`) of a corner chart, `t > 0` small. -/
theorem p1bw11_sat :
    ∃ (C : NTChart chain3 ntCentre3), C.L = p1NLoc ∧ (∀ o, C.A.s0 o = 1) ∧
      NTCapBall C (ntPtdRad C ntNodeDiscs_centre3) ∧
      ∀ b : Bool, ∃ p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0,
        p ∈ ppDom (Fin chain3.k → ℂ) (ntEuSc C) (ntA0 C)
          {x | ‖x‖ < ntPtdRad C ntNodeDiscs_centre3} ∧
        ‖p.1‖ < ntSpA1 C ∧ ntProj C isCutoff_stdCutoff p.1 p.2 = p.2 ∧
        NTZeroHypO C ntNodeDiscs_centre3 p.2 ∧ p.2 ∈ (ntEuSc C).smooth ∧
        P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C p.2)) ∧
        P1bw7Cmp ∞ (ntExp ntCentre3 C.L (ntKEta C p.2)) ∧
        (if b then p.1 p1ccrMG ≠ 0 ∧ p.1 p1ccrGG = 0 ∧ ‖p.1 p1ccrMG‖ < 1 / 2
          else p.1 p1ccrMG = 0 ∧ p.1 p1ccrGG ≠ 0 ∧ ‖p.1 p1ccrGG‖ < 1 / 2) := by
  obtain ⟨C, h1, hL, -⟩ := p1corner_exists_chart
  have hb : NTCapBall C (ntPtdRad C ntNodeDiscs_centre3) := ntCapBall_p1NLoc C hL _
  obtain ⟨r, hr, hH⟩ := ntZeroHypO_exists C ntNodeDiscs_centre3 hb
  obtain ⟨r', hr', hc1, hcs⟩ := p1bw7_exists_chain3 C
  have hP := ntPtdRad_pos C ntNodeDiscs_centre3
  have H0 : NTZeroHypO C ntNodeDiscs_centre3 0 := hH 0 (by simpa using hr) (by simpa using hP)
  have Hc : P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C 0)) := hc1 0 (by simpa using hr')
  have Hs : P1bw7Cmp ∞ (ntExp ntCentre3 C.L (ntKEta C 0)) :=
    hcs 0 (Submodule.zero_mem _) (by simpa using hr')
  set t : ℝ := min (min (ntA0 C) (ntSpA1 C)) (1 / 2) / 2 with ht
  have hm : 0 < min (min (ntA0 C) (ntSpA1 C)) (1 / 2) :=
    lt_min (lt_min (ntA0_pos C) (ntSpA1_pos C)) (by norm_num)
  have ht0 : 0 < t := by positivity
  have htA : t < ntA0 C := by
    have := min_le_left (min (ntA0 C) (ntSpA1 C)) (1 / 2)
    have := min_le_left (ntA0 C) (ntSpA1 C)
    linarith
  have htS : t < ntSpA1 C := by
    have := min_le_left (min (ntA0 C) (ntSpA1 C)) (1 / 2)
    have := min_le_right (ntA0 C) (ntSpA1 C)
    linarith
  have htH : t < 1 / 2 := by
    have := min_le_right (min (ntA0 C) (ntSpA1 C)) (1 / 2)
    linarith
  have htn : ‖((t : ℝ) : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have htc : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
  have key : ∀ a : ℂ × ℂ, ‖a‖ = t →
      ((p1ccrPar a, 0) : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0) ∈
          ppDom (Fin chain3.k → ℂ) (ntEuSc C) (ntA0 C)
            {x | ‖x‖ < ntPtdRad C ntNodeDiscs_centre3} ∧
        ‖p1ccrPar a‖ < ntSpA1 C ∧
        ntProj C isCutoff_stdCutoff (p1ccrPar a) (0 : (ntEuSc C) 0) = 0 := fun a ha => by
    have hn : ‖p1ccrPar a‖ = t := (p1ccrPar.norm_map a).trans ha
    refine ⟨⟨?_, ?_⟩, by rw [hn]; exact htS, map_zero _⟩
    · change ‖p1ccrPar a‖ < ntA0 C
      rw [hn]; exact htA
    · change ‖(0 : (ntEuSc C) 0)‖ < ntPtdRad C ntNodeDiscs_centre3
      simpa using hP
  refine ⟨C, hL, h1, hb, fun b => ?_⟩
  cases b
  · obtain ⟨k1, k2, k3⟩ := key (0, ((t : ℝ) : ℂ)) (by simp [ht0.le])
    refine ⟨(p1ccrPar (0, ((t : ℝ) : ℂ)), 0), k1, k2, k3, H0, Submodule.zero_mem _, Hc, Hs, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    refine ⟨rfl, htc, ?_⟩
    change ‖((t : ℝ) : ℂ)‖ < 1 / 2
    rw [htn]; exact htH
  · obtain ⟨k1, k2, k3⟩ := key (((t : ℝ) : ℂ), 0) (by simp [ht0.le])
    refine ⟨(p1ccrPar (((t : ℝ) : ℂ), 0), 0), k1, k2, k3, H0, Submodule.zero_mem _, Hc, Hs, ?_⟩
    simp only [if_true]
    refine ⟨htc, rfl, ?_⟩
    change ‖((t : ℝ) : ℂ)‖ < 1 / 2
    rw [htn]; exact htH

end GWMemoir
