import GWMemoir.P1BunY6

/-!
# The sections of the corner charts are the filled section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §4.3 (the equations (4.17)–(4.18), pp. 83–84), (4.18) (p. 116) and Theorem 1.12
(p. 9), for the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Let `(a, x)` be a point of the retract of a chart on `chain3`, `u = exp_c(η_x)`, and `G` the glued
map over `a`.  The gluings `B` of `P1BunY6` send `∂̄ G` to the form represented by the filled
section `f′(a, x)`:

* **`p1by_sec10`**, **`p1by_sec01`**, **`p1by_sec11`**: `B (∂̄G)` represents `f′(a, x)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff stdCutoff glLength glTwist βa)

local notation "NN" => Fin (Module.finrank ℝ E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. `∂̄` and the pull-backs -/

section Pull

/-- `∂̄(w ∘ N) = N^* ∂̄w` for `N` holomorphic. -/
lemma p1by_dbar_pull (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (hN : ∀ y, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y).comp (jStdMap y) =
      (jStdMap (N y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y)) (w : S2 → S2) :
    sphere3.dbar jStd (w ∘ N) = zwPull N (sphere3.dbar jStd w) := by
  refine funext fun y : S2 => ?_
  by_cases hw : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) w (N y)
  · exact nb_dbar_comp_holo N hN rfl hw
  · have h0 := p1bw8_dbar_of_not hw
    refine ((p1bw8_dbar_comp_iff N hN (w := w) rfl y).2 h0).trans ?_
    change _ = (sphere3.dbar jStd w (N y)).comp _
    rw [h0]
    exact (ContinuousLinearMap.zero_comp _).symm

lemma p1by_L_dbar (G : twoSpheres.S → S2) :
    p1byL (twoSpheres.dbar jStd G) = sphere3.dbar jStd fun z => G (Sum.inl z) :=
  funext fun z => p1nc_dbar_inl G z

lemma p1by_R_dbar (G : twoSpheres.S → S2) :
    p1byR (twoSpheres.dbar jStd G) = sphere3.dbar jStd fun z => G (Sum.inr z) :=
  funext fun z => p1nc_dbar_inr G z

variable (η : Section E2 chain3.X)

/-- The section of the nodal chart on the component `v`. -/
lemma p1by_secF_cmp (v : Fin (chain3.k + 1)) (z : S2) :
    ntSecF ntCentre3 p1NLoc η (NTSph.comp chain3.k v z) =
      p1byLic η v (sphere3.dbar jStd (p1cgCmp (p1byU η) v)) z := by
  rw [p1by_secF, p1bw11_dbar_cmp]
  rfl

end Pull

/-! ## 2. The representation from the readings on the chain -/

section Chain

variable {C : NTChart chain3 ntCentre3} {hcap : NTNodeDiscs ntCentre3}
  {p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0} (hL : C.L = p1NLoc)
  (hs0 : ∀ o, C.A.s0 o = 1) (hb : NTCapBall C (ntPtdRad C hcap))
  (hp : p ∈ ppDom (Fin chain3.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap})
  (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)

lemma p1by_node_fold (o : Fin C.A.nn) : ntCentre3.fold (C.A.node o) = pt 2 :=
  ntCentre3.fold_nodal (C.A.node_nodal o)

include hs0 in
/-- The representative at a neck for `s ≥ 2`. -/
lemma p1by_neckRep_ge (o : Fin C.A.nn) (k : NN) (ξ : Form E2 chain3.X) {q : ℝ × ℝ}
    (hq : 2 ≤ q.1) : formNeckRep C.ntAtlas o k ξ q =
      crd k (tangentCoordChange 𝓘(ℝ, E2) (ntCentre3.fold (chain3.X.polar (C.A.hol o) q)) (pt 2 : S2)
        (ntCentre3.fold (chain3.X.polar (C.A.hol o) q)) (ξ (chain3.X.polar (C.A.hol o) q)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (chain3.X.polar (C.A.hol o)) q (1, 0)))) := by
  have h : Real.smoothTransition (q.1 - C.A.s0 o) = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [hs0]; linarith)
  change Real.smoothTransition (q.1 - C.A.s0 o) * crd k (tangentCoordChange 𝓘(ℝ, E2)
      (ntCentre3.fold (chain3.X.polar (C.A.hol o) q)) (ntCentre3.fold (C.A.node o))
      (ntCentre3.fold (chain3.X.polar (C.A.hol o) q)) (ξ (chain3.X.polar (C.A.hol o) q) _)) = _
  rw [h, one_mul, p1by_node_fold]
  rfl

/-- The same on a ghost, where the centre is `e₂`. -/
lemma p1by_tcc_ghost {v : Fin (chain3.k + 1)} (hv : v ≠ 0) {y : chain3.X.S} {z : S2}
    (hy : y = NTSph.comp chain3.k v z) (e : E2) :
    tangentCoordChange 𝓘(ℝ, E2) (ntCentre3.fold y) (pt 2 : S2) (ntCentre3.fold y) e = e := by
  rw [hy, p1ci_fold_ghost hv]
  exact p1by_tcc_self e

/-- The threshold of the far part of the node `j`: `2 e^{-πR(aⱼ)}`, and `0` for `aⱼ = 0`. -/
def p1byRh (a : ℂ) : ℝ := if a = 0 then 0 else 2 * Real.exp (-Real.pi * glLength a)

lemma p1byRh_nonneg (a : ℂ) : 0 ≤ p1byRh a := by
  unfold p1byRh; split_ifs
  · exact le_rfl
  · positivity

include hpa in
lemma p1byRh_lt (j : Fin chain3.k) : p1byRh (p.1 j) < 2 * Real.exp (-2 * Real.pi * ntSpFar C) ∧
    p1byRh (p.1 j) < 2 * Real.exp (-6 * Real.pi) := by
  unfold p1byRh
  split_ifs with h
  · exact ⟨by positivity, by positivity⟩
  · have hr := p1bw9_rho C (p1bw9_len C h ((norm_le_pi_norm p.1 j).trans_lt hpa))
    exact ⟨hr.2.1, hr.2.2⟩

lemma p1by_six_lt_two : 2 * Real.exp (-6 * Real.pi) < 2 := by
  have : Real.exp (-6 * Real.pi) < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
  linarith

/-- The pair of maps at the two nodes. -/
def p1byWW (W₁ W₂ : twoSpheres.S → S2) : Fin chain3.k → twoSpheres.S → S2 := fun j =>
  if j = p1ccrMG then W₁ else W₂

include hL hs0 hb hp hpa hO in
/-- **A form on the chain with the readings of the filled section represents it.** -/
theorem p1by_sec_chain (H : NTZeroHypO C hcap p.2) (hh : ∀ j, ‖p.1 j‖ < 1 / 2)
    (W₁ W₂ : twoSpheres.S → S2) (Ξ : Form E2 chain3.X)
    (hfar : ∀ y, P1bw9Far (p1byRh (p.1 p1ccrMG)) (p1byRh (p.1 p1ccrGG)) y →
      Ξ y = ntSecF ntCentre3 p1NLoc (ntKEta C p.2) y)
    (h0 : p.1 p1ccrMG ≠ 0 → P1byRd C p1ccrMG p.2 W₁ ∧ P1byNk (p.1 p1ccrMG) W₁ ∧
      (∀ (k : NN) (q : ℝ × ℝ), 2 < q.1 → crd k (tangentCoordChange 𝓘(ℝ, E2) (zyPS q) (pt 2 : S2)
          (zyPS q) (p1byPull0 Ξ (Sum.inl (zyPS q)) (zyDS q))) =
        Neck.F3 (βa stdCutoff (glLength (p.1 p1ccrMG)) (q.1 - 1)) *
          p1byDk (p.1 p1ccrMG) W₁ k (q.1 - 1, q.2)) ∧
      (∀ (k : NN) (q : ℝ × ℝ), 2 < q.1 → q.1 < glLength (p.1 p1ccrMG) →
        crd k (p1byPull0 Ξ (Sum.inr (zyPS q)) (zyDS q)) =
        -(Neck.F4 (βa stdCutoff (glLength (p.1 p1ccrMG)) (glLength (p.1 p1ccrMG) + 1 - q.1)) *
          p1byDk (p.1 p1ccrMG) W₁ k (glLength (p.1 p1ccrMG) + 1 - q.1,
            glTwist (p.1 p1ccrMG) - q.2))) ∧
      ∀ q : ℝ × ℝ, glLength (p.1 p1ccrMG) / 2 + 2 ≤ q.1 →
        p1byPull0 Ξ (Sum.inr (zyPS q)) = 0)
    (h1 : p.1 p1ccrGG ≠ 0 → P1byRd C p1ccrGG p.2 W₂ ∧ P1byNk (p.1 p1ccrGG) W₂ ∧
      (∀ (k : NN) (q : ℝ × ℝ), 2 < q.1 → crd k (p1byPull1 Ξ (Sum.inl (zyPS q)) (zyDS q)) =
        Neck.F3 (βa stdCutoff (glLength (p.1 p1ccrGG)) (q.1 - 1)) *
          p1byDk (p.1 p1ccrGG) W₂ k (q.1 - 1, q.2)) ∧
      (∀ (k : NN) (q : ℝ × ℝ), 2 < q.1 → q.1 < glLength (p.1 p1ccrGG) →
        crd k (p1byPull1 Ξ (Sum.inr (zyPS q)) (zyDS q)) =
        -(Neck.F4 (βa stdCutoff (glLength (p.1 p1ccrGG)) (glLength (p.1 p1ccrGG) + 1 - q.1)) *
          p1byDk (p.1 p1ccrGG) W₂ k (glLength (p.1 p1ccrGG) + 1 - q.1,
            glTwist (p.1 p1ccrGG) - q.2))) ∧
      ∀ q : ℝ × ℝ, glLength (p.1 p1ccrGG) / 2 + 2 ≤ q.1 →
        p1byPull1 Ξ (Sum.inr (zyPS q)) = 0) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) Ξ
      (ntFillG C hcap (fun _ => ntcE C) p).1 := by
  have e0 : p1byWW W₁ W₂ p1ccrMG = W₁ := if_pos rfl
  have e1 : p1byWW W₁ W₂ p1ccrGG = W₂ := if_neg (by decide)
  have hρ := fun j => p1byRh_lt hpa j
  refine p1by_sec_gen (ntCentreUp_three C) hs0 hb hp hpa hO H hh (p1byWW W₁ W₂) (fun j hj => ?_)
    (fun j hj => ?_) Ξ (fun i q hq => ?_) (fun j o ho q hq hq' => ?_) (fun j hj k q hq => ?_)
    (fun j hj k q hq hq' => ?_) fun j hj k q hq => ?_
  · rcases p1bw9_fin2 j with rfl | rfl
    · rw [e0]; exact (h0 hj).1
    · rw [e1]; exact (h1 hj).1
  · rcases p1bw9_fin2 j with rfl | rfl
    · rw [e0]; exact (h0 hj).2.1
    · rw [e1]; exact (h1 hj).2.1
  · rw [hL]; exact hfar _ (p1bw9_disc_far C (hρ _).1 (hρ _).1 i hq)
  · rw [hL]
    refine hfar _ ?_
    have hs : C.A.s0 o ≤ q.1 := by rw [hs0]; exact hq
    rcases hq' with h3 | h3
    · exact p1bw9_neck_far C (hρ _).2 (hρ _).2 o hs h3
    · have h6 := p1by_six_lt_two
      have hz : p1byRh (p.1 j) < 2 * Real.exp (-2 * Real.pi * q.1) := by
        rw [h3, p1byRh, if_pos rfl]; positivity
      rcases p1bw9_fin2 j with rfl | rfl
      · exact p1bw9_neck_far0 C (by linarith [(hρ p1ccrGG).2]) ho hs hz
      · exact p1bw9_neck_far1 C (by linarith [(hρ p1ccrMG).2]) ho hs hz
  · rw [p1by_neckRep_ge hs0 _ _ _ hq.le]
    rcases p1bw9_fin2 j with rfl | rfl
    · rw [e0, ← (h0 hj).2.2.1 k q hq, p1by_readX0, p1ci_polarX0, p1ci_fold_main]; rfl
    · rw [e1, ← (h1 hj).2.2.1 k q hq, p1by_readX1]
      exact congrArg (crd k) (p1by_tcc_ghost (v := 1) (by decide) (p1by_polarX1 C q) _)
  · rw [p1by_neckRep_ge hs0 _ _ _ hq.le]
    rcases p1bw9_fin2 j with rfl | rfl
    · rw [e0, ← (h0 hj).2.2.2.1 k q hq hq', p1by_readY0]
      exact congrArg (crd k) (p1by_tcc_ghost (v := 1) (by decide) (p1ci_polarY0 (C := C) q) _)
    · rw [e1, ← (h1 hj).2.2.2.1 k q hq hq', p1by_readY1]
      exact congrArg (crd k) (p1by_tcc_ghost (v := 2) (by decide) (p1ci_polarY1 (C := C) q) _)
  · have hR8 := p1by_len hpa hj
    rw [p1by_neckRep_ge hs0 _ _ _ (by linarith)]
    rcases p1bw9_fin2 j with rfl | rfl
    · rw [p1by_readY0, (h0 hj).2.2.2.2 q hq]
      exact (congrArg (crd k) (map_zero _)).trans (map_zero (crd k))
    · rw [p1by_readY1, (h1 hj).2.2.2.2 q hq]
      exact (congrArg (crd k) (map_zero _)).trans (map_zero (crd k))

end Chain

/-! ## 3. The pairs at the two nodes -/

section Pairs

variable (η : Section E2 chain3.X) {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ)

lemma p1by_PS_lt {q : ℝ × ℝ} (hq : 2 < q.1) : ‖φp (zyPS q)‖ < 1 := by
  have h : ‖φp (zyPS q)‖ = 2 * Real.exp (-2 * Real.pi * q.1) := by
    change ‖φp (nodeU_chart.symm (expPolar q))‖ = _
    rw [g3_norm_phi_symm, norm_expPolar]
  have h2 : Real.exp (-2 * Real.pi * q.1) < Real.exp (-1) :=
    Real.exp_lt_exp.2 (by nlinarith [Real.pi_gt_three])
  linarith [Real.exp_neg_one_lt_half]

lemma p1by_PS_ht {q : ℝ × ℝ} (hq : 2 < q.1) : 1 / 2 ≤ p1nsHt (zyPS q) := by
  have hc := p1bv_chi_PS (q := q) (by linarith)
  linarith [p1bu1Chi_ht (y := zyPS q) (by rw [hc]; exact one_ne_zero)]

variable {η} (Hc : P1bw7Cmp 1 (p1byU η))

include Hc in
/-- The regularity at the node `A ∼ B`. -/
lemma p1by_Nk0 (a : ℂ) : P1byNk a (p1cgW1 (p1byU η)) where
  ne x hx := by
    have h := p1by_PS_lt (q := (x.1 + 1, x.2)) (by simp; linarith)
    filter_upwards [(p1ng_isOpen_disc 1).mem_nhds
      (show _ ∈ {y : S2 | y ≠ -pt 2 ∧ ‖φp y‖ < 1} from ⟨zyPS_ne_neg _, h⟩)] with y hy
    exact (p1bw8_val_loc η).main y hy.1 hy.2
  c1 _ hx := p1bw8_g1 _ isCutoff_stdCutoff Hc (p1bw8_val_loc η) hx

include Hc in
/-- The regularity at the node `B ∼ C`, type `01`. -/
lemma p1by_Nk1 (a : ℂ) : P1byNk a (p1cgW2 (p1byU η)) where
  ne _ _ := Eventually.of_forall fun _ => (p1bw8_val_loc η).gB _
  c1 x _ := p1bw8_g2 _ isCutoff_stdCutoff Hc (p1bw8_val_loc η) x

lemma p1by_nr_open {x : ℝ × ℝ} (hx : 1 < x.1) :
    ∀ᶠ w in 𝓝 (expPolar (x.1 + 1, x.2)), w ≠ 0 ∧ ‖w‖ ≤ 1 := by
  have h1 : ‖expPolar (x.1 + 1, x.2)‖ < 1 := by linarith [p1bw8_w_lt hx]
  filter_upwards [isOpen_ne.mem_nhds (expPolar_ne_zero (x.1 + 1, x.2)),
    (isOpen_lt continuous_norm continuous_const).mem_nhds h1] with w h2 h3
  exact ⟨h2, h3.le⟩

include Hc ha₁ in
/-- The regularity at the node `B ∼ C`, type `11`. -/
lemma p1by_Nk2 (a : ℂ) : P1byNk a (p1cgGl10 (p1byU η) stdCutoff a₁) where
  ne x hx := by
    have h := p1by_PS_lt (q := (x.1 + 1, x.2)) (by simp; linarith)
    filter_upwards [(p1ng_isOpen_disc 1).mem_nhds
      (show _ ∈ {y : S2 | y ≠ -pt 2 ∧ ‖φp y‖ < 1} from ⟨zyPS_ne_neg _, h⟩)] with y hy
    rw [p1by_G10_nr ha₁ ⟨hy.1, by rw [g3_norm_chi hy.1]; linarith [hy.2]⟩]
    exact (p1bw8_val_loc η).gB _
  c1 x hx := by
    refine (p1bw8_g2 (p1byU η) isCutoff_stdCutoff Hc (p1bw8_val_loc η) (a₂ := a) x).congr_of_eventuallyEq
      ?_
    filter_upwards [p1by_nr_open hx] with w hw
    have h : P1byNr (nodeU_chart.symm w) :=
      ⟨nodeSa_chi_symm_ne w, by rw [nodeSa_chi_chi_symm]; exact hw.2⟩
    rw [p1bw6_g_eq _ _ _ hw.1, p1bw6_g_eq _ _ _ hw.1, p1by_G10_nr ha₁ h]
    rfl

variable {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1)
  (x : (ntEuSc C) 0)

include hL hs0 in
lemma p1by_Rd0 : P1byRd C p1ccrMG x (p1cgW1 (p1byU (ntKEta C x))) where
  X q hq := by
    have h := p1bw5_zetaX0 C x hL hs0 q hq
    rwa [hL] at h
  Y q hq := by
    have h := p1bw5_zetaY0 C x hL hs0 q hq
    rwa [hL] at h

include hL hs0 in
lemma p1by_Rd1 : P1byRd C p1ccrGG x (p1cgW2 (p1byU (ntKEta C x))) where
  X q hq := by
    have h := p1bw5_zetaX1 C x hL hs0 q hq
    rwa [hL] at h
  Y q hq := by
    have h := p1bw5_zetaY1 C x hL hs0 q hq
    rwa [hL] at h

include hL hs0 ha₁ in
lemma p1by_Rd2 : P1byRd C p1ccrGG x (p1cgGl10 (p1byU (ntKEta C x)) stdCutoff a₁) where
  X q hq := by
    rw [(p1by_Rd1 hL hs0 x).X q hq]
    exact congrArg φp (p1by_G10_nr ha₁ (p1by_nr_PS (q := q) (by linarith))).symm
  Y q hq := (p1by_Rd1 hL hs0 x).Y q hq

end Pairs

/-! ## 4. The three sections -/

section Sec

variable {η : Section E2 chain3.X} (hη : ∀ y, IsUnit (p1byLg η y)) {a₁ a₂ : ℂ}
  (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ)

/-- `B₀ (∂̄ ⊕_{a₁}(u_A, u_B))`. -/
abbrev p1byS0 : Form E2 twoSpheres := p1byS ha₁ (p1byFr0 hη)

/-- `B₁ (∂̄ ⊕_{a₂}(u_B ∘ r, u_C))`. -/
abbrev p1byS1 : Form E2 twoSpheres := p1byS ha₂ (p1byFr1 hη)

/-- `B₂ (∂̄ ⊕_{a₂}(G₁₀, u_C))`. -/
abbrev p1byS11 (η : Section E2 chain3.X) : Form E2 twoSpheres :=
  p1byS ha₂ (p1byFr2 (η := η) ha₁)

/-- `∂̄G₁₀ = M_{c₁}^* ∂̄(⊕_{a₁}(u_A, u_B))` on the first sphere. -/
lemma p1by_dbar10 : p1byL (twoSpheres.dbar jStd (p1cgGl10 (p1byU η) stdCutoff a₁)) =
    zwPull (p1byS2 a₁) (sphere3.dbar jStd (p1NGl stdCutoff a₁ (p1cgW1 (p1byU η)))) := by
  rw [p1by_L_dbar]
  exact p1by_dbar_pull (p1byS2 a₁) (sdlJ_scale_holo _) (p1NGl stdCutoff a₁ (p1cgW1 (p1byU η)))

lemma p1by_B10_dbar : p1byB10 hη ha₁ (twoSpheres.dbar jStd (p1cgGl10 (p1byU η) stdCutoff a₁)) =
    p1byMk (p1byL (p1byS0 hη ha₁)) (p1byR (p1byS0 hη ha₁))
      (p1byLic η 2 (sphere3.dbar jStd (p1cgCmp (p1byU η) 2))) := by
  rw [p1byB10, p1by_dbar10, p1bu1_pull_symm_pull, p1by_R_dbar]
  rfl

lemma p1by_B01_dbar : p1byB01 hη ha₂ (twoSpheres.dbar jStd (p1cgGl01 (p1byU η) stdCutoff a₂)) =
    p1byMk (p1byLic η 0 (sphere3.dbar jStd (p1cgCmp (p1byU η) 0)))
      (p1byRot (p1byL (p1byS1 hη ha₂))) (p1byR (p1byS1 hη ha₂)) := by
  have e : p1byR (twoSpheres.dbar jStd (p1cgGl01 (p1byU η) stdCutoff a₂)) =
      p1byRot (sphere3.dbar jStd (p1NGl stdCutoff a₂ (p1cgW2 (p1byU η)))) := by
    rw [p1by_R_dbar]
    exact p1by_dbar_pull gwIso_R gwIso_R_holo (p1NGl stdCutoff a₂ (p1cgW2 (p1byU η)))
  rw [p1byB01, e, p1byRot_rot, p1by_L_dbar]
  rfl

/-- The main component of the section off the glued region. -/
lemma p1by_S0_A {z : S2} (hz : z = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a₁) < ‖φp z‖) :
    p1byS0 hη ha₁ (Sum.inl z) = p1byLic η 0 (sphere3.dbar jStd (p1cgCmp (p1byU η) 0)) z :=
  p1byS_inl_far ha₁ _ hz

variable (Hc : P1bw7Cmp 1 (p1byU η))

include Hc in
/-- The component on `B` off the glued region of the node `A ∼ B`. -/
lemma p1by_S0_B {z : S2} (h1 : 2 * Real.exp (-Real.pi * glLength a₁) < ‖φp z‖) (h2 : z ≠ pt 2)
    (h3 : z ≠ -pt 2) :
    p1byS0 hη ha₁ (Sum.inr z) = p1byLic η 1 (sphere3.dbar jStd (p1cgCmp (p1byU η) 1)) z := by
  have h := p1byS_inr_far ha₁ (p1byFr0 hη) (w := z) (Or.inr h1) (fun y => (p1bw8_val_loc η).gB y)
    ((Hc.cmp1 z h2 h3).mdifferentiableAt one_ne_zero)
  refine h.trans ?_
  change _ = (p1byLi η (NTSph.comp chain3.k 1 z)).comp _
  rw [p1by_Li_ghost η (by decide)]
  rfl

/-- The component on `B` off the glued region of the node `B ∼ C`. -/
lemma p1by_S1_B {z : S2} (h : 2 * Real.exp (-Real.pi * glLength a₂) < ‖φp (rotS ntFlip z)‖) :
    p1byRot (p1byL (p1byS1 hη ha₂)) z =
      p1byLic η 1 (sphere3.dbar jStd (p1cgCmp (p1byU η) 1)) z := by
  have h1 : p1byS1 hη ha₂ (Sum.inl (gwIso_R z)) =
      (p1byLi η (NTSph.comp chain3.k 1 (rotS ntFlip (gwIso_R z)))).comp
        (p1byRot (sphere3.dbar jStd (p1cgCmp (p1byU η) 1)) (gwIso_R z)) := by
    refine (p1byS_inl_far ha₂ (p1byFr1 hη) (Or.inr (by rw [p1cg_R_eq_flip]; exact h))).trans ?_
    have e : (fun z : S2 => p1cgW2 (p1byU η) (Sum.inl z)) = p1cgCmp (p1byU η) 1 ∘ gwIso_R :=
      funext fun z => by rw [comp_apply, p1cg_R_eq_flip]; rfl
    exact congrArg (fun L : E2 →L[ℝ] E2 =>
      (p1byLi η (NTSph.comp chain3.k 1 (rotS ntFlip (gwIso_R z)))).comp L)
      ((congrArg (fun w : S2 → S2 => sphere3.dbar jStd w (gwIso_R z)) e).trans
        (congrFun (p1by_dbar_pull gwIso_R gwIso_R_holo (p1cgCmp (p1byU η) 1)) (gwIso_R z)))
  have e2 : rotS ntFlip (gwIso_R z) = z := by rw [p1cg_R_eq_flip, p1cg_flip_flip]
  rw [e2] at h1
  refine ContinuousLinearMap.ext fun v => ?_
  refine (congrArg (fun L : E2 →L[ℝ] E2 => L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z v)) h1).trans ?_
  exact congrArg (p1byLi η (NTSph.comp chain3.k 1 z)) (congrArg (fun L : E2 →L[ℝ] E2 => L v)
    (congrFun (p1byRot_rot (sphere3.dbar jStd (p1cgCmp (p1byU η) 1))) z))

include Hc in
/-- The component on `C` off the glued region, for a pair with second map `u_C`. -/
lemma p1by_S_C {W : twoSpheres.S → S2} {M Mi : S2 → E2 →L[ℝ] E2} (hF : P1byFr W M Mi)
    (hW : ∀ y : S2, W (Sum.inr y) = p1cgCmp (p1byU η) 2 y) {z : S2}
    (h : z = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a₂) < ‖φp z‖) :
    p1byS ha₂ hF (Sum.inr z) = p1byLic η 2 (sphere3.dbar jStd (p1cgCmp (p1byU η) 2)) z := by
  have e : (fun y : S2 => W (Sum.inr y)) = p1cgCmp (p1byU η) 2 := funext hW
  have h' := p1byS_inr_far ha₂ hF (w := z) h (fun y => by rw [hW]; exact (p1bw8_val_loc η).gC y)
    (by rw [e]; exact (Hc.cmp2 z (p1bv_ne_pt2 h)).mdifferentiableAt one_ne_zero)
  refine h'.trans ?_
  change _ = (p1byLi η (NTSph.comp chain3.k 2 z)).comp _
  rw [p1by_Li_ghost η (by decide), hW]
  exact congrArg (fun w : S2 → S2 => (tangentCoordChange 𝓘(ℝ, E2) (p1cgCmp (p1byU η) 2 z)
    (pt 2 : S2) (p1cgCmp (p1byU η) 2 z)).comp (sphere3.dbar jStd w z)) e

variable {C : NTChart chain3 ntCentre3} {hcap : NTNodeDiscs ntCentre3}
  {p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0} (hL : C.L = p1NLoc)
  (hs0 : ∀ o, C.A.s0 o = 1) (hb : NTCapBall C (ntPtdRad C hcap))
  (hp : p ∈ ppDom (Fin chain3.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap})
  (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)

/-- `z ≠ ± e₂` on the far part of `B`. -/
lemma p1by_ne_of_far {ρ₁ ρ₂ : ℝ} (h1 : 0 ≤ ρ₁) (h2 : 0 ≤ ρ₂) {z : S2} (h : ρ₁ < ‖φp z‖)
    (h' : ρ₂ < ‖φp (rotS ntFlip z)‖) : z ≠ pt 2 ∧ z ≠ -pt 2 := by
  have h0 : ‖φp (pt 2 : S2)‖ = 0 := by rw [p1ng_phi_pt2, norm_zero]
  constructor
  · rintro rfl; rw [h0] at h; linarith
  · rintro rfl; rw [ntFlip_rotS_neg_pt2, h0] at h'; linarith

include hL in
lemma p1by_unit (H : NTZeroHypO C hcap p.2) (y : chain3.X.S) :
    IsUnit (p1byLg (ntKEta C p.2) y) := by
  have h := H.unit y
  rwa [hL] at h

include hL in
lemma p1by_Hc (Hc : P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C p.2))) :
    P1bw7Cmp 1 (p1byU (ntKEta C p.2)) := by rwa [hL] at Hc

/-- The readings at the node `A ∼ B`. -/
lemma p1by_read_S0 (hη : ∀ y, IsUnit (p1byLg η y)) (ha₁ : a₁ ∈ t4kΛ) (Hc : P1bw7Cmp 1 (p1byU η))
    {Ξ : Form E2 chain3.X}
    (hA : ∀ z : S2, p1byPull0 Ξ (Sum.inl z) = p1byS0 hη ha₁ (Sum.inl z))
    (hB : ∀ q : ℝ × ℝ, 0 ≤ q.1 →
      p1byPull0 Ξ (Sum.inr (zyPS q)) = p1byS0 hη ha₁ (Sum.inr (zyPS q)))
    (hR : 0 ≤ glLength a₁) :
    (∀ (k : NN) (q : ℝ × ℝ), 2 < q.1 → crd k (tangentCoordChange 𝓘(ℝ, E2) (zyPS q) (pt 2 : S2)
        (zyPS q) (p1byPull0 Ξ (Sum.inl (zyPS q)) (zyDS q))) =
      Neck.F3 (βa stdCutoff (glLength a₁) (q.1 - 1)) *
        p1byDk a₁ (p1cgW1 (p1byU η)) k (q.1 - 1, q.2)) ∧
    (∀ (k : NN) (q : ℝ × ℝ), 2 < q.1 → q.1 < glLength a₁ →
      crd k (p1byPull0 Ξ (Sum.inr (zyPS q)) (zyDS q)) =
      -(Neck.F4 (βa stdCutoff (glLength a₁) (glLength a₁ + 1 - q.1)) *
        p1byDk a₁ (p1cgW1 (p1byU η)) k (glLength a₁ + 1 - q.1, glTwist a₁ - q.2))) ∧
    ∀ q : ℝ × ℝ, glLength a₁ / 2 + 2 ≤ q.1 → p1byPull0 Ξ (Sum.inr (zyPS q)) = 0 := by
  refine ⟨fun k q hq => ?_, fun k q hq hq' => ?_, fun q hq => ?_⟩
  · rw [hA, ← p1byS_inl_neck (p1by_Nk0 Hc a₁) ha₁ (p1byFr0 hη) k hq]
    have h := p1by_Lg_main η (p1by_PS_ht hq)
    exact congrArg (fun L : E2 →L[ℝ] E2 => crd k (L (p1byS0 hη ha₁ (Sum.inl (zyPS q)) (zyDS q))))
      h.symm
  · rw [hB q (by linarith)]
    exact p1byS_inr_neck (p1by_Nk0 Hc a₁) ha₁ (p1byFr0 hη) k hq'
  · rw [hB q (by linarith)]
    exact p1byS_inr_zero ha₁ (p1byFr0 hη) hq

include hL hs0 hb hp hpa hO in
/-- **Type `10`: `B (∂̄G₁₀)` represents `f′((a₁, 0), x)`.** -/
theorem p1by_sec10 (H : NTZeroHypO C hcap p.2) (hh : ∀ j, ‖p.1 j‖ < 1 / 2)
    (Hc : P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C p.2))) (ha : p.1 p1ccrMG ∈ t4kΛ)
    (h2 : p.1 p1ccrGG = 0) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (p1byB10 (p1by_unit hL H) ha (twoSpheres.dbar jStd
        (p1cgGl10 (p1byU (ntKEta C p.2)) stdCutoff (p.1 p1ccrMG))))
      (ntFillG C hcap (fun _ => ntcE C) p).1 := by
  have Hc := p1by_Hc hL Hc
  have hη := p1by_unit hL H
  rw [p1by_B10_dbar]
  refine p1by_sec_chain hL hs0 hb hp hpa hO H hh (p1cgW1 (p1byU (ntKEta C p.2)))
    (p1cgW2 (p1byU (ntKEta C p.2))) _ (fun y hy => ?_) (fun h0 => ⟨p1by_Rd0 hL hs0 _,
      p1by_Nk0 Hc _, p1by_read_S0 hη ha Hc (fun _ => rfl) (fun _ _ => rfl)
        (by linarith [p1by_len hpa h0])⟩) fun h => absurd h2 h
  have hr : p1byRh (p.1 p1ccrMG) = 2 * Real.exp (-Real.pi * glLength (p.1 p1ccrMG)) :=
    if_neg ha.1
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
  rw [p1by_secF_cmp]
  rcases p1bw9_fin3 v with rfl | rfl | rfl
  · have h := (p1bw9_far0 z).1 hy
    rw [hr] at h
    exact p1by_S0_A hη ha h
  · have h := (p1bw9_far1 z).1 hy
    obtain ⟨e1, e2⟩ := p1by_ne_of_far (p1byRh_nonneg _) (p1byRh_nonneg _) h.1 h.2
    rw [hr] at h
    exact p1by_S0_B hη ha Hc h.1 e1 e2
  · rfl

include hL hs0 hb hp hpa hO in
/-- **Type `01`: `B (∂̄G₀₁)` represents `f′((0, a₂), x)`.** -/
theorem p1by_sec01 (H : NTZeroHypO C hcap p.2) (hh : ∀ j, ‖p.1 j‖ < 1 / 2)
    (Hc : P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C p.2))) (h1 : p.1 p1ccrMG = 0)
    (ha : p.1 p1ccrGG ∈ t4kΛ) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (p1byB01 (p1by_unit hL H) ha (twoSpheres.dbar jStd
        (p1cgGl01 (p1byU (ntKEta C p.2)) stdCutoff (p.1 p1ccrGG))))
      (ntFillG C hcap (fun _ => ntcE C) p).1 := by
  have Hc := p1by_Hc hL Hc
  have hη := p1by_unit hL H
  rw [p1by_B01_dbar]
  have hN := p1by_Nk1 Hc (p.1 p1ccrGG)
  refine p1by_sec_chain hL hs0 hb hp hpa hO H hh (p1cgW1 (p1byU (ntKEta C p.2)))
    (p1cgW2 (p1byU (ntKEta C p.2))) _ (fun y hy => ?_) (fun h => absurd h1 h) fun h0 =>
      ⟨p1by_Rd1 hL hs0 _, hN, fun k q hq => ?_, fun k q hq hq' => ?_, fun q hq => ?_⟩
  · have hr : p1byRh (p.1 p1ccrGG) = 2 * Real.exp (-Real.pi * glLength (p.1 p1ccrGG)) :=
      if_neg ha.1
    obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
    rw [p1by_secF_cmp]
    rcases p1bw9_fin3 v with rfl | rfl | rfl
    · rfl
    · have h := (p1bw9_far1 z).1 hy
      rw [hr] at h
      exact p1by_S1_B hη ha h.2
    · have h := (p1bw9_far2 z).1 hy
      rw [hr] at h
      exact p1by_S_C ha Hc (p1byFr1 hη) (fun _ => rfl) h
  · rw [p1by_pull1_mk, ← p1byS_inl_neck hN ha (p1byFr1 hη) k hq]
    have h : (tangentCoordChange 𝓘(ℝ, E2) (p1cgCmp (p1byU (ntKEta C p.2)) 1
        (rotS ntFlip (zyPS q))) (pt 2 : S2) (p1cgCmp (p1byU (ntKEta C p.2)) 1
        (rotS ntFlip (zyPS q)))).comp (p1byLg (ntKEta C p.2)
          (NTSph.comp chain3.k 1 (rotS ntFlip (zyPS q)))) = ContinuousLinearMap.id ℝ E2 := by
      rw [← p1by_Li_ghost _ (by decide)]; exact p1byLi_Lg hη _
    exact congrArg (fun L : E2 →L[ℝ] E2 => crd k (L (p1byS1 hη ha (Sum.inl (zyPS q)) (zyDS q))))
      h.symm
  · rw [p1by_pull1_mk]
    exact p1byS_inr_neck hN ha (p1byFr1 hη) k hq'
  · rw [p1by_pull1_mk]
    exact p1byS_inr_zero ha (p1byFr1 hη) hq

/-- The first component of `B₂ (∂̄G₁₁)` off the glued region of the second node is that of
`M_{c₁}^* ∂̄(⊕_{a₁}(u_A, u_B))`. -/
lemma p1by_S11_L {y : S2} (h : y = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a₂) < ‖φp y‖) :
    p1byL (p1byS11 ha₁ ha₂ η) y = zwPull (p1byS2 a₁)
      (sphere3.dbar jStd (p1NGl stdCutoff a₁ (p1cgW1 (p1byU η)))) y := by
  refine (p1byS_inl_far ha₂ (p1byFr2 (η := η) ha₁) h).trans ?_
  rw [ContinuousLinearMap.id_comp]
  exact congrFun (p1by_dbar_pull (p1byS2 a₁) (sdlJ_scale_holo _)
    (p1NGl stdCutoff a₁ (p1cgW1 (p1byU η)))) y

lemma p1by_two_exp_le {R : ℝ} (hR : 0 ≤ R) : 2 * Real.exp (-Real.pi * R) ≤ 2 := by
  have : Real.exp (-Real.pi * R) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  linarith

/-- Off the unit disc a point is off the glued region. -/
lemma p1by_far_of_not_nr {a : ℂ} (hR : 0 ≤ glLength a) {y : S2} (h : ¬ P1byNr y) :
    y = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp y‖ := by
  by_cases hy : y = -pt 2
  · exact Or.inl hy
  · right
    have h1 : ¬ ‖nodeU_chart y‖ ≤ 1 := fun hc => h ⟨hy, hc⟩
    rw [g3_norm_chi hy] at h1
    linarith [p1by_two_exp_le hR]

/-- The first component of `B₁₁ (∂̄G₁₁)`. -/
lemma p1by_Z11_A (hR₂ : 0 ≤ glLength a₂) (z : S2) :
    p1byPull0 (p1byZ11 hη ha₁ (p1byS11 ha₁ ha₂ η)) (Sum.inl z) = p1byS0 hη ha₁ (Sum.inl z) := by
  refine (p1by_B_S_inl ha₁ (p1byT0 hη ha₁)
    (fun y hy => p1by_S11_L ha₁ ha₂ (p1by_far_of_not_nr hR₂ hy)) z).trans ?_
  exact congrArg (fun ξ => (p1byT0 hη ha₁).B ξ (Sum.inl z)) (p1bu1_pull_symm_pull (p1byS2 a₁)
    (sphere3.dbar jStd (p1NGl stdCutoff a₁ (p1cgW1 (p1byU η)))))

/-- The second component of `B₁₁ (∂̄G₁₁)` off the glued region of the second node. -/
lemma p1by_Z11_B {w : S2} (h : gwIso_R w = -pt 2 ∨
      2 * Real.exp (-Real.pi * glLength a₂) < ‖φp (gwIso_R w)‖) :
    p1byPull0 (p1byZ11 hη ha₁ (p1byS11 ha₁ ha₂ η)) (Sum.inr w) = p1byS0 hη ha₁ (Sum.inr w) := by
  refine (p1by_B_S_inr ha₁ (p1byT0 hη ha₁) _ w).trans ?_
  have e : p1byRot (p1byL (p1byS11 ha₁ ha₂ η)) w = p1byRot (zwPull (p1byS2 a₁)
      (sphere3.dbar jStd (p1NGl stdCutoff a₁ (p1cgW1 (p1byU η))))) w :=
    congrArg (fun L : E2 →L[ℝ] E2 => L.comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R w))
      (p1by_S11_L ha₁ ha₂ h)
  rw [e, ← p1by_B_S_inr ha₁ (p1byT0 hη ha₁), p1bu1_pull_symm_pull]
  rfl

/-- The reading of `B₁₁ (∂̄G₁₁)` at the second node. -/
lemma p1by_Z11_X1 {y : S2} (hy : P1byNr y) :
    p1byPull1 (p1byZ11 hη ha₁ (p1byS11 ha₁ ha₂ η)) (Sum.inl y) =
      ((p1byT2 ha₁ ha₂ η).Γ y).comp (p1byS11 ha₁ ha₂ η (Sum.inl y)) := by
  set μ := p1byL (p1byS11 ha₁ ha₂ η) with hμ
  have hw : P1byNr (gwIso_R (gwIso_R y)) := by rw [gwIso_R_R]; exact hy
  have h1 : p1byCmp 1 (p1byZ11 hη ha₁ (p1byS11 ha₁ ha₂ η)) (gwIso_R y) =
      ((p1byT0 hη ha₁).Ki (t4kI a₁ (gwIso_R y))).comp (p1byRot μ (gwIso_R y)) :=
    p1by_B_S_inr' ha₁ (p1byT0 hη ha₁) μ hw
  have hI : t4kI a₁ (gwIso_R y) = p1byS2 a₁ y := by
    have h := p1by_S_symm_I ha₁ (gwIso_R y)
    rw [gwIso_R_R] at h
    have h' := congrArg (p1byS2 a₁) h
    rwa [Diffeomorph.apply_symm_apply] at h'
  rw [hI] at h1
  refine ContinuousLinearMap.ext fun v => ?_
  refine (congrArg (fun L : E2 →L[ℝ] E2 => L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R y v)) h1).trans ?_
  exact congrArg ((p1byT0 hη ha₁).Ki (p1byS2 a₁ y)) (congrArg (fun L : E2 →L[ℝ] E2 => L v)
    (congrFun (p1byRot_rot μ) y))

include hL hs0 hb hp hpa hO in
/-- **Type `11`: `B (∂̄G₁₁)` represents `f′((a₁, a₂), x)`.** -/
theorem p1by_sec11 (H : NTZeroHypO C hcap p.2) (hh : ∀ j, ‖p.1 j‖ < 1 / 2)
    (Hc : P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C p.2))) (ha₁ : p.1 p1ccrMG ∈ t4kΛ)
    (ha₂ : p.1 p1ccrGG ∈ t4kΛ) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (p1byB11 (p1by_unit hL H) ha₁ ha₂ (sphere3.dbar jStd
        (p1cgGl11 (p1byU (ntKEta C p.2)) stdCutoff (p.1 p1ccrMG) (p.1 p1ccrGG))))
      (ntFillG C hcap (fun _ => ntcE C) p).1 := by
  have Hc := p1by_Hc hL Hc
  have hη := p1by_unit hL H
  have hR₂ : 0 ≤ glLength (p.1 p1ccrGG) := by linarith [p1by_len hpa ha₂.1]
  have hR₁ : 0 ≤ glLength (p.1 p1ccrMG) := by linarith [p1by_len hpa ha₁.1]
  change IsFormRep (p1byZ11 hη ha₁ (p1byS11 ha₁ ha₂ (ntKEta C p.2))) _
  have hN := p1by_Nk2 ha₁ Hc (p.1 p1ccrGG)
  have hF := p1byFr2 (η := ntKEta C p.2) ha₁
  refine p1by_sec_chain hL hs0 hb hp hpa hO H hh (p1cgW1 (p1byU (ntKEta C p.2)))
    (p1cgGl10 (p1byU (ntKEta C p.2)) stdCutoff (p.1 p1ccrMG)) _ (fun y hy => ?_)
      (fun h0 => ⟨p1by_Rd0 hL hs0 _, p1by_Nk0 Hc _, p1by_read_S0 hη ha₁ Hc
        (p1by_Z11_A hη ha₁ ha₂ hR₂) (fun q hq => p1by_Z11_B hη ha₁ ha₂ ?_) hR₁⟩) fun h0 =>
      ⟨p1by_Rd2 ha₁ hL hs0 _, hN, fun k q hq => ?_, fun k q hq hq' => ?_, fun q hq => ?_⟩
  · have hr1 : p1byRh (p.1 p1ccrMG) = 2 * Real.exp (-Real.pi * glLength (p.1 p1ccrMG)) :=
      if_neg ha₁.1
    have hr2 : p1byRh (p.1 p1ccrGG) = 2 * Real.exp (-Real.pi * glLength (p.1 p1ccrGG)) :=
      if_neg ha₂.1
    obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
    rw [p1by_secF_cmp]
    rcases p1bw9_fin3 v with rfl | rfl | rfl
    · have h := (p1bw9_far0 z).1 hy
      rw [hr1] at h
      exact (p1by_Z11_A hη ha₁ ha₂ hR₂ z).trans (p1by_S0_A hη ha₁ h)
    · have h := (p1bw9_far1 z).1 hy
      obtain ⟨e1, e2⟩ := p1by_ne_of_far (p1byRh_nonneg _) (p1byRh_nonneg _) h.1 h.2
      rw [hr1, hr2] at h
      exact (p1by_Z11_B hη ha₁ ha₂ (Or.inr (by rw [p1cg_R_eq_flip]; exact h.2))).trans
        (p1by_S0_B hη ha₁ Hc h.1 e1 e2)
    · have h := (p1bw9_far2 z).1 hy
      rw [hr2] at h
      exact p1by_S_C ha₂ Hc hF (fun _ => rfl) h
  · have hR8 := p1by_len hpa ha₂.1
    right
    have h2 := p1bw9_two_le_phi_flip_polar (q := q) hq
    rw [p1cg_R_eq_flip]
    refine lt_of_lt_of_le ?_ h2
    have : Real.exp (-Real.pi * glLength (p.1 p1ccrGG)) < 1 :=
      Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
    linarith
  · rw [p1by_Z11_X1 hη ha₁ ha₂ (p1by_nr_PS (by linarith))]
    exact p1byS_inl_neck hN ha₂ hF k hq
  · exact p1byS_inr_neck hN ha₂ hF k hq'
  · exact p1byS_inr_zero ha₂ hF hq

end Sec

end GWMemoir
