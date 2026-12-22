import GWMemoir.P1BunU3

/-!
# The forms of a corner chart on the charts at its nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52) and §5.1 (pp. 135–147).

Operators between the fibre of a corner chart and the fibres of its three charts on two spheres.
With `θ` the cut-off which is `1` at height `≥ -1/2` and `κ = θ ∘ r`:

* **`p1buc4_in1`**: `F ↦ (F_A, θ F_B)`; **`p1buc4_out1`**: `μ ↦ (μ₁, θ μ₂, 0)`;
* **`p1buc4_in2`**: `F ↦ U (r^*(κ F_B), F_C)`; **`p1buc4_out2`**: `μ ↦ (0, κ r^*(χΓ μ₁), μ₂)`;
* **`p1buc4_in3`**: `F ↦ U (F_C, r^*(κ F_B))`; **`p1buc4_out3`**: `μ ↦ (0, κ r^*μ₂, χΓ μ₁)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "NN" => Fin (Module.finrank ℝ E2)

/-! ## 1. The readings along the fold -/

section Tw

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- `ξ` with values read in the chart at `q`. -/
def p1bucTw (c : NTCentre T) (q : S2) (ξ : Form E2 T.X) : Form E2 T.X := fun x =>
  (tangentCoordChange 𝓘(ℝ, E2) (c.fold x) q (c.fold x)).comp (ξ x)

lemma p1buc4_disc (i : Fin C.A.nd) (d : Fin 2) (k : NN) (ξ : Form E2 T.X) :
    formDiscRep C.ntAtlas i d k ξ =
      formDiscRep C.A i d k (p1bucTw c (c.fold (C.A.center i)) ξ) := funext fun p =>
  congrArg (fun r : E2 => discCut p * crd k r)
    (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := (pt 2 : S2)) (z := (pt 2 : S2))
      (mem_extChartAt_source _)).symm

lemma p1buc4_neck (j : Fin C.A.nn) (k : NN) (ξ : Form E2 T.X) :
    formNeckRep C.ntAtlas j k ξ =
      formNeckRep C.A j k (p1bucTw c (c.fold (C.A.node j)) ξ) := funext fun p =>
  congrArg (fun r : E2 => Real.smoothTransition (p.1 - C.A.s0 j) * crd k r)
    (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := (pt 2 : S2)) (z := (pt 2 : S2))
      (mem_extChartAt_source _)).symm

end Tw

section Rd

variable (C : NTChart sphTree2 ntCentre2)

lemma p1buc4_cst_disc (i : Fin C.A.nd) (d : Fin 2) (k : NN) (ξ : Form E2 twoSpheres) :
    formDiscRep C.A i d k (ξ : Form E2 sphTree2.X) = formDiscRep (p1bvA0 C) i d k ξ :=
  funext fun p => by
    refine congrArg (fun r : E2 => discCut p * crd k r) ?_
    refine (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := (pt 2 : S2)) (z := (pt 2 : S2))
      (mem_extChartAt_source _)).trans ?_
    exact (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := (0 : E2)) (z := (0 : E2))
      (mem_extChartAt_source _)).symm

lemma p1buc4_cst_neck (j : Fin C.A.nn) (k : NN) (ξ : Form E2 twoSpheres) :
    formNeckRep C.A j k (ξ : Form E2 sphTree2.X) = formNeckRep (p1bvA0 C) j k ξ :=
  funext fun p => by
    refine congrArg (fun r : E2 => Real.smoothTransition (p.1 - C.A.s0 j) * crd k r) ?_
    refine (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := (pt 2 : S2)) (z := (pt 2 : S2))
      (mem_extChartAt_source _)).trans ?_
    exact (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := (0 : E2)) (z := (0 : E2))
      (mem_extChartAt_source _)).symm

lemma p1buc4_Tw_ghost (ξ : Form E2 chain3.X) {v : Fin (chain3.k + 1)} (hv : v ≠ 0) :
    p1byCmp v (p1bucTw ntCentre3 (pt 2) ξ) = p1byCmp v ξ := by
  refine funext fun z : S2 => ?_
  change (tangentCoordChange 𝓘(ℝ, E2) (ntCentre3.fold (NTSph.comp chain3.k v z)) (pt 2 : S2)
    (ntCentre3.fold (NTSph.comp chain3.k v z))).comp (p1byCmp v ξ z) = _
  rw [p1ci_fold_ghost hv]
  exact ContinuousLinearMap.ext fun w => p1by_tcc_self _

lemma p1buc4_Tw_main (ξ : Form E2 chain3.X) (q z : S2) :
    p1byCmp 0 (p1bucTw ntCentre3 q ξ) z =
      (tangentCoordChange 𝓘(ℝ, E2) z q z).comp (p1byCmp 0 ξ z) := by
  change (tangentCoordChange 𝓘(ℝ, E2) (ntCentre3.fold (NTSph.comp chain3.k 0 z)) q
    (ntCentre3.fold (NTSph.comp chain3.k 0 z))).comp (p1byCmp 0 ξ z) = _
  rw [p1ci_fold_main]

lemma p1buc4_Tw_inr (ξ : Form E2 twoSpheres) :
    p1byR (p1bucTw ntCentre2 (pt 2) (ξ : Form E2 sphTree2.X) : Form E2 twoSpheres) = p1byR ξ := by
  refine funext fun z : S2 => ?_
  change (tangentCoordChange 𝓘(ℝ, E2) (ntCentre2.fold (Sum.inr z : sphTree2.X.S)) (pt 2 : S2)
    (ntCentre2.fold (Sum.inr z : sphTree2.X.S))).comp (ξ (Sum.inr z)) = _
  rw [ntg4_fold_inr]
  exact ContinuousLinearMap.ext fun w => p1by_tcc_self _

lemma p1buc4_Tw_inl (ξ : Form E2 twoSpheres) (q z : S2) :
    p1byL (p1bucTw ntCentre2 q (ξ : Form E2 sphTree2.X) : Form E2 twoSpheres) z =
      (tangentCoordChange 𝓘(ℝ, E2) z q z).comp (p1byL ξ z) := by
  change (tangentCoordChange 𝓘(ℝ, E2) (ntCentre2.fold (Sum.inl z : sphTree2.X.S)) q
    (ntCentre2.fold (Sum.inl z : sphTree2.X.S))).comp (ξ (Sum.inl z)) = _
  rw [ntg4_fold_inl]

end Rd

/-! ## 2. The first node -/

section One

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1)

set_option hygiene false in
local notation "C₁" => p1bucC1 C h1
set_option hygiene false in
local notation "B3" => fibreBlocks C.ntAtlas C.δ C.h0 C.hmono
set_option hygiene false in
local notation "B1" => fibreBlocks (C₁).ntAtlas C.δ C.h0 C.hmono

lemma p1buc4_rd1 (i : Fin (C.A.nd + 1)) (d : Fin 2) (k : NN) (μ : Form E2 twoSpheres) :
    formDiscRep (C₁).ntAtlas i d k (μ : Form E2 sphTree2.X) = formDiscRep (p1csA1E C) i d k
      (p1bucTw ntCentre2 (ntCentre2.fold (p1csA1Ctr C i)) (μ : Form E2 sphTree2.X) :
        Form E2 twoSpheres) :=
  (p1buc4_disc (C₁) i d k μ).trans (p1buc4_cst_disc (C₁) i d k _)

lemma p1buc4_rd1N (j : Fin 2) (k : NN) (μ : Form E2 twoSpheres) :
    formNeckRep (C₁).ntAtlas j k (μ : Form E2 sphTree2.X) = formNeckRep (p1csA1E C) j k
      (p1bucTw ntCentre2 (ntCentre2.fold (p1csNd j)) (μ : Form E2 sphTree2.X) :
        Form E2 twoSpheres) :=
  (p1buc4_neck (C₁) j k μ).trans (p1buc4_cst_neck (C₁) j k _)

lemma p1buc4_d10 {i : Fin C.A.nd} {z : S2} (hc : NTSph.comp chain3.k 0 z = C.A.center i)
    (d : Fin 2) (k : NN) (μ : Form E2 twoSpheres) (ξ : Form E2 chain3.X)
    (h : p1byL μ = p1byCmp 0 ξ) (p : ℝ × ℝ) :
    formDiscRep (C₁).ntAtlas i.succ d k (μ : Form E2 sphTree2.X) p =
      formDiscRep C.ntAtlas i d k ξ p := by
  have e : ntCentre2.fold (p1csA1Ctr C i.succ) = z :=
    (congrArg ntCentre2.fold ((p1csA1Ctr_succ C hc).trans (p1csC1_zero z))).trans (ntg4_fold_inl z)
  refine (congrFun (p1buc4_rd1 C h1 i.succ d k μ) p).trans
    ((p1bvA1_rep_inl C hc d k _ p).trans ?_)
  rw [p1buc4_disc, p1bv_discRep_chain C.A hc, ← hc, p1ci_fold_main, e]
  refine congrArg (fun ζ => p1bvsD z (C.A.ε i) d k ζ p) (funext fun y : S2 => ?_)
  rw [p1buc4_Tw_main, p1buc4_Tw_inl, h]

lemma p1buc4_dgh {i : Fin C.A.nd} {v : Fin (chain3.k + 1)} (hv : v ≠ 0) {z : S2}
    (hc : NTSph.comp chain3.k v z = C.A.center i) (d : Fin 2) (k : NN) (ξ : Form E2 chain3.X)
    (p : ℝ × ℝ) : formDiscRep C.ntAtlas i d k ξ p =
      p1bvsD z (C.A.ε i) d k (p1byCmp v ξ) p := by
  rw [p1buc4_disc, p1bv_discRep_chain C.A hc, ← hc, p1ci_fold_ghost hv, p1buc4_Tw_ghost ξ hv]

lemma p1buc4_d11 {i : Fin C.A.nd} {z : S2} (hc : NTSph.comp chain3.k 1 z = C.A.center i)
    (d : Fin 2) (k : NN) (μ : Form E2 twoSpheres) (p : ℝ × ℝ) :
    formDiscRep (C₁).ntAtlas i.succ d k (μ : Form E2 sphTree2.X) p =
      p1bvsD z (C.A.ε i) d k (p1byR μ) p := by
  have e : ntCentre2.fold (p1csA1Ctr C i.succ) = pt 2 :=
    (congrArg ntCentre2.fold ((p1csA1Ctr_succ C hc).trans (p1csC1_one z))).trans (ntg4_fold_inr z)
  refine (congrFun (p1buc4_rd1 C h1 i.succ d k μ) p).trans
    ((p1bvA1_rep_inr C hc d k _ p).trans ?_)
  rw [e, p1buc4_Tw_inr]

lemma p1buc4_d12 {i : Fin C.A.nd} {z : S2} (hc : NTSph.comp chain3.k 2 z = C.A.center i)
    (d : Fin 2) (k : NN) (μ : Form E2 twoSpheres) (p : ℝ × ℝ) :
    formDiscRep (C₁).ntAtlas i.succ d k (μ : Form E2 sphTree2.X) p =
      p1bvsD (-pt 2) (1 / 4) d k (p1byR μ) p := by
  have e : ntCentre2.fold (p1csA1Ctr C i.succ) = pt 2 :=
    (congrArg ntCentre2.fold ((p1csA1Ctr_succ C hc).trans (p1csC1_two z))).trans (ntg4_fold_inr _)
  refine (congrFun (p1buc4_rd1 C h1 i.succ d k μ) p).trans
    ((p1bvA1_rep_two C hc d k _ p).trans ?_)
  rw [e, p1buc4_Tw_inr]

lemma p1buc4_d1z (d : Fin 2) (k : NN) (μ : Form E2 twoSpheres) (p : ℝ × ℝ) :
    formDiscRep (C₁).ntAtlas (0 : Fin (C.A.nd + 1)) d k (μ : Form E2 sphTree2.X) p =
      p1bvsD (-pt 2) (1 / 4) d k (p1byR μ) p := by
  have e : ntCentre2.fold (p1csA1Ctr C 0) = pt 2 := ntg4_fold_inr _
  refine (congrFun (p1buc4_rd1 C h1 0 d k μ) p).trans ((p1bvA1_rep_zero C d k _ p).trans ?_)
  rw [e, p1buc4_Tw_inr]

lemma p1buc4_n10 (k : NN) (μ : Form E2 twoSpheres) (ξ : Form E2 chain3.X)
    (h : p1byL μ = p1byCmp 0 ξ) (q : ℝ × ℝ) :
    formNeckRep (C₁).ntAtlas (0 : Fin 2) k (μ : Form E2 sphTree2.X) q =
      formNeckRep C.ntAtlas (p1csJA C) k ξ q := by
  have e : ntCentre2.fold (p1csNd 0) = pt 2 := ntg4_fold_inl _
  refine (congrFun (p1buc4_rd1N C h1 0 k μ) q).trans ((p1bvA1_neck0 C k _ q).trans ?_)
  rw [p1buc4_neck, p1bv_neckRep_JA, p1csJA_node, p1ci_fold_main, e]
  refine congrArg (fun ζ => p1bvsN (C.A.s0 (p1csJA C)) k ζ q) (funext fun y : S2 => ?_)
  rw [p1buc4_Tw_main, p1buc4_Tw_inl, h]

lemma p1buc4_n11 (k : NN) (μ : Form E2 twoSpheres) (q : ℝ × ℝ) :
    formNeckRep (C₁).ntAtlas (1 : Fin 2) k (μ : Form E2 sphTree2.X) q =
      p1bvsN (C.A.s0 (p1csJB C)) k (p1byR μ) q := by
  have e : ntCentre2.fold (p1csNd 1) = pt 2 := ntg4_fold_inr _
  refine (congrFun (p1buc4_rd1N C h1 1 k μ) q).trans ((p1bvA1_neck1 C k _ q).trans ?_)
  rw [e, p1buc4_Tw_inr]

lemma p1buc4_nB (k : NN) (ξ : Form E2 chain3.X) (q : ℝ × ℝ) :
    formNeckRep C.ntAtlas (p1csJB C) k ξ q = p1bvsN (C.A.s0 (p1csJB C)) k (p1byCmp 1 ξ) q := by
  rw [p1buc4_neck, p1bv_neckRep_JB, p1csJB_node, p1ci_fold_ghost (by decide),
    p1buc4_Tw_ghost ξ (by decide)]

lemma p1buc4_nB' (k : NN) (ξ : Form E2 chain3.X) (q : ℝ × ℝ) :
    formNeckRep C.ntAtlas (p1csJB' C) k ξ q =
      p1bvsN (C.A.s0 (p1csJB' C)) k (p1byRot (p1byCmp 1 ξ)) q := by
  rw [p1buc4_neck, p1bv_neckRep_JB', p1csJB'_node, p1ci_fold_ghost (by decide),
    p1buc4_Tw_ghost ξ (by decide)]

lemma p1buc4_nC (k : NN) (ξ : Form E2 chain3.X) (q : ℝ × ℝ) :
    formNeckRep C.ntAtlas (p1csJC C) k ξ q = p1bvsN (C.A.s0 (p1csJC C)) k (p1byCmp 2 ξ) q := by
  rw [p1buc4_neck, p1bv_neckRep_JC, p1csJC_node, p1ci_fold_ghost (by decide),
    p1buc4_Tw_ghost ξ (by decide)]

theorem p1buc4_R1 : ∃ T : ScOperator (B3) (B1),
    ∀ (F : Form E2 chain3.X) (x : (B3) 0), IsFormRep (A := C.ntAtlas) F x →
      IsFormRep (A := (C₁).ntAtlas) (p1bvR1 F : Form E2 sphTree2.X) (T 0 x) := by
  refine p1bv_exists_formTr C.δ C.h0 C.hmono (A := C.ntAtlas) (A' := (C₁).ntAtlas)
    (Ψ := fun F : Form E2 chain3.X => (p1bvR1 F : Form E2 sphTree2.X)) (fun i => ?_) (fun j => ?_)
  · change Fin (C.A.nd + 1) at i
    induction i using Fin.cases with
    | zero => exact Or.inl fun F d k p => (p1buc4_d1z C h1 d k _ p).trans (p1bvR1_extra d k _ p)
    | succ i =>
      obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
      rcases p1cec_fin3 v with rfl | rfl | rfl
      · refine p1bvDisc_id (A := C.ntAtlas) i (G := fun _ => 1) contDiff_const fun F d k p => ?_
        rw [one_mul]
        exact p1buc4_d10 C h1 hc d k _ F rfl p
      · refine p1bvDisc_id (A := C.ntAtlas) i
          (p1bv_cd_dp (contMDiff_p1nsCut (-9 / 10) (-1 / 2)) z (C.A.ε i)) fun F d k p => ?_
        refine (p1buc4_d11 C h1 hc d k _ p).trans ?_
        rw [p1buc4_dgh C (by decide) hc]
        exact p1bvsD_mul z _ d k p1csTh1 _ p
      · exact Or.inl fun F d k p => (p1buc4_d12 C h1 hc d k _ p).trans (p1bvR1_extra d k _ p)
  · change Fin 2 at j
    fin_cases j
    · exact Or.inr ⟨p1csJA C, fun F k q => p1buc4_n10 C h1 k _ F rfl q⟩
    · refine Or.inr ⟨p1csJB C, fun F k q => (p1buc4_n11 C h1 k _ q).trans ?_⟩
      rw [p1buc4_nB]
      refine (p1bvsN_mul (C.hs0 _) k (c := 1) (fun y hy => ?_) _ q).trans (one_mul _)
      exact p1csTh1_one (by linarith)

theorem p1buc4_S1 : ∃ T : ScOperator (B1) (B3),
    ∀ (μ : Form E2 twoSpheres) (x : (B1) 0),
      IsFormRep (A := (C₁).ntAtlas) (μ : Form E2 sphTree2.X) x →
      IsFormRep (A := C.ntAtlas) (p1bvS1 μ) (T 0 x) := by
  refine p1bv_exists_formTr C.δ C.h0 C.hmono (A := (C₁).ntAtlas) (A' := C.ntAtlas)
    (Ψ := fun μ : Form E2 sphTree2.X => p1bvS1 (μ : Form E2 twoSpheres)) (fun i => ?_)
    (fun j => ?_)
  · obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · refine p1bvDisc_id (A := (C₁).ntAtlas) (Fin.succ i : Fin (C.A.nd + 1)) (G := fun _ => 1)
        contDiff_const fun F d k p => ?_
      rw [one_mul]
      exact (p1buc4_d10 C h1 hc d k F (p1bvS1 F) rfl p).symm
    · refine p1bvDisc_id (A := (C₁).ntAtlas) (Fin.succ i : Fin (C.A.nd + 1))
        (p1bv_cd_dp (contMDiff_p1nsCut (-9 / 10) (-1 / 2)) z (C.A.ε i)) fun F d k p => ?_
      refine (p1buc4_dgh C (by decide) hc d k _ p).trans ?_
      rw [show formDiscRep (C₁).ntAtlas (Fin.succ i : Fin (C.A.nd + 1)) d k F p = _ from
        p1buc4_d11 C h1 hc d k F p]
      exact p1bvsD_mul z _ d k p1csTh1 _ p
    · exact Or.inl fun F d k p => (p1buc4_dgh C (by decide) hc d k _ p).trans
        (p1bvsD_zero z _ d k p)
  · rcases p1bv_neck_cases C j with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨(0 : Fin 2), fun F k q => (p1buc4_n10 C h1 k F (p1bvS1 F) rfl q).symm⟩
    · refine Or.inr ⟨(1 : Fin 2), fun F k q => (p1buc4_nB C k _ q).trans ?_⟩
      refine Eq.trans ?_ (p1buc4_n11 C h1 k F q).symm
      refine (p1bvsN_mul (C.hs0 _) k (c := 1) (fun y hy => ?_) _ q).trans (one_mul _)
      exact p1csTh1_one (by linarith)
    · refine Or.inl fun F k q => (p1buc4_nB' C k _ q).trans ?_
      change p1bvsN _ k (p1byRot (zwM p1csTh1 (p1byR F))) q = _
      rw [p1bv_rot_mul]
      refine (p1bvsN_mul (C.hs0 _) k (c := 0) (fun y hy => ?_) _ q).trans (zero_mul _)
      exact p1csTh1_zero (by rw [p1bv_ht_R]; linarith)
    · exact Or.inl fun F k q => (p1buc4_nC C k _ q).trans (p1bvsN_zero _ k q)

end One

end GWMemoir
