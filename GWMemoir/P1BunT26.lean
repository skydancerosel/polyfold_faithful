import GWMemoir.P1BunT25

/-!
# `B (∂̄ G)` represents the filled section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.49 (pp. 79–80)
and (4.18) (p. 116).

* `p1bv_fillG_sub_far`: `f′(a, x) - ntN x` is carried by `s > 3` on the necks;
* `p1bv_row_X`, `p1bv_row_Y`: the rows of `f′(a, x)` at the two necks for `s > 2`, in the
  coordinates of the necks;
* **`p1bvF_isFormRep`**: for `(a, x)` on the retract, `a ≠ 0`, under `NTZeroHypO`, the form
  `F_{a,η} = B (∂̄ G)`, `η = η_x`, represents `f′(a, x)`.  With `p1bvF_sec`, the filled section
  satisfies the equations `P1Bu1Sec` of the section of the node chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist isCutoff_stdCutoff stdCutoff Van βa)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "NN" => Fin (Module.finrank ℝ E2)

section Rep

variable {C : NTChart sphTree2 ntCentre2} {hcap : NTNodeDiscs ntCentre2}
  {p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0}
  (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1) (hb : NTCapBall C (ntPtdRad C hcap))
  (hp : p ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap})
  (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
  (ha0 : p.1 p1nbJ ≠ 0) (H : NTZeroHypO C hcap p.2)

local notation "vl" => valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
set_option quotPrecheck false in
local notation "Fl" => ntFillG C hcap (fun _ => ntcE C) p
set_option quotPrecheck false in
local notation "RR" => glLength (p.1 p1nbJ)

include hs0 hp hpa ha0 in
/-- **`f′(a, x) - ntN x` is carried by the far part `s > 3` of the necks.** -/
lemma p1bv_fillG_sub_far : ntIsFar 3 (((Fl).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) -
    ((ntN C hcap p.2).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0)) := by
  have hR8 := p1bv_len hpa ha0
  have hσ : ∀ j, p.1 j ≠ 0 → ∀ j', (3 : ℝ) + 2 < glLength (p.1 j) / 2 + C.A.s0 j' :=
    fun j _ j' => by rw [p1nb_fin_eq j, hs0]; linarith
  have hj : ∀ j, ‖p.1 j‖ < (ntFiMod C j).r := fun j =>
    ((norm_le_pi_norm p.1 j).trans_lt hp.1).trans_le (ntA0_le C j)
  have e : ((Fl).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) -
      ((ntN C hcap p.2).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) =
      ((ntGl C (fun _ => ntcE C) p).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) +
        -((ntEAnti C (fun _ => ntcE C) p.1).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) := by
    change (((ntN C hcap p.2).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) +
      ((ntGl C (fun _ => ntcE C) p).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) -
      ((ntEAnti C (fun _ => ntcE C) p.1).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0)) - _ = _
    abel
  rw [e]
  refine ntbg_isFar_add ?_ (ntbg_isFar_neg ?_)
  · unfold ntGl
    rw [ntbg_val_sum]
    exact ntbg_isFar_sum _ fun j _ => ntGlJ_isFar C _ j (hj j) (hσ j)
  · unfold ntEAnti
    rw [ntbg_val_sum]
    exact ntbg_isFar_sum _ fun j _ => ntEAntiJ_isFar C _ j (hj j) (hσ j)

include hL hs0 hb hp hpa hO ha0 H in
/-- **The row of `f′(a, x)` at the first neck**, `s > 2`: `F₃(β_a(s - 1)) D_k(s - 1, t)`. -/
theorem p1bv_row_X (ha : ‖p.1 p1nbJ‖ < 1 / 2) (k : NN) :
    ∀ᵐ q ∂cyl, 2 < q.1 → vl (((Fl).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2
        (ntNodeX C.A p1nbJ, k)) q =
      Neck.F3 (βa stdCutoff RR (q.1 - 1)) *
        p1bvDk (p.1 p1nbJ) (ntKEta C p.2) k (q.1 - 1, q.2) := by
  have hR8 := p1bv_len hpa ha0
  set f := ((Fl).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 (ntNodeX C.A p1nbJ, k)
  have hq := (Neck.measurePreserving_shT 1 0).quasiMeasurePreserving
  have e : f = Neck.shH 1 0 (p1bvP C Fl k) := by
    have h := Neck.shH_shH' (hδ := Neck.δ_nonneg C.δ C.h0 C.hmono 0) (m := 2 + 0) 1 0 f
    rw [neg_zero] at h
    rw [← h]
    change _ = Neck.shH 1 0 (Neck.shH (-C.A.s0 (ntNodeX C.A p1nbJ)) 0 f)
    rw [hs0]
  filter_upwards [Neck.val_shH 1 0 (p1bvP C Fl k), Neck.ae_snd_mem,
    hq.ae (p1bv_rows_mid hL hs0 hb hp hpa hO ha0 H ha k),
    hq.ae (p1bv_rows_far hb hp hpa hO ha0 k)] with q h1 h2 h3 h4 hq2
  have e1 : Neck.shT 1 0 q = (q.1 - 1, q.2) :=
    Prod.ext rfl (Neck.rot_of_mem h2)
  rw [e, h1, e1]
  rw [e1] at h3 h4
  by_cases hq3 : q.1 - 1 < RR - 1
  · exact (h3 ⟨by simp only; linarith, hq3⟩).1
  · have h5 := h4.1 (by simp only; linarith)
    rw [h5, Neck.βa_zero isCutoff_stdCutoff (by linarith)]
    simp [Neck.F3]

include hL hs0 hb hp hpa hO ha0 H in
/-- **The row of `f′(a, x)` at the second neck**, `s > 2`: `-F₄(β_a(R + 1 - s)) D_k(R + 1 - s,
ϑ - t)` for `s < R`, and `0` for `s ≥ R/2 + 2`. -/
theorem p1bv_row_Y (ha : ‖p.1 p1nbJ‖ < 1 / 2) (k : NN) :
    ∀ᵐ q ∂cyl, (2 < q.1 → q.1 < RR →
      vl (((Fl).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 (ntNodeY C.A p1nbJ, k)) q =
      -(Neck.F4 (βa stdCutoff RR (RR + 1 - q.1)) *
        p1bvDk (p.1 p1nbJ) (ntKEta C p.2) k (RR + 1 - q.1, glTwist (p.1 p1nbJ) - q.2))) ∧
      (RR / 2 + 2 ≤ q.1 →
        vl (((Fl).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 (ntNodeY C.A p1nbJ, k)) q = 0) := by
  have hR8 := p1bv_len hpa ha0
  have hη := p1bv_reg C hcap hL H
  set ϑ := glTwist (p.1 p1nbJ)
  set f := ((Fl).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 (ntNodeY C.A p1nbJ, k)
  have hq := (Neck.measurePreserving_rfT (RR + 1) ϑ).quasiMeasurePreserving
  have e : f = -(Neck.reflH (RR + 1) ϑ (p1bvN C (p.1 p1nbJ) Fl k)) := by
    change f = -(Neck.reflH (RR + 1) ϑ (-(Neck.reflH (RR + C.A.s0 (ntNodeY C.A p1nbJ)) ϑ f)))
    rw [hs0, map_neg, neg_neg]
    exact (Neck.reflH_reflH _ _ _).symm
  have e' : vl f = -(vl (Neck.reflH (RR + 1) ϑ (p1bvN C (p.1 p1nbJ) Fl k))) := by
    rw [e, map_neg]
  rw [e']
  filter_upwards [Neck.val_reflH (RR + 1) ϑ (p1bvN C (p.1 p1nbJ) Fl k),
    hq.ae (p1bv_rows_mid hL hs0 hb hp hpa hO ha0 H ha k),
    hq.ae (p1bv_rows_far hb hp hpa hO ha0 k),
    Lp.coeFn_neg (vl (Neck.reflH (RR + 1) ϑ (p1bvN C (p.1 p1nbJ) Fl k)))] with q h1 h3 h4 h5
  obtain ⟨m, hm⟩ := Neck.rot_int' ϑ q.2
  have e1 : Neck.rfT (RR + 1) ϑ q = (RR + 1 - q.1, ϑ - q.2 + m) := Prod.ext rfl hm
  rw [h5, Pi.neg_apply, h1, e1]
  rw [e1] at h3 h4
  constructor
  · intro hq1 hq2
    have h6 := (h3 ⟨by simp only; linarith, by simp only; linarith⟩).2
    rw [h6, p1bv_Dk_per hη (by linarith)]
  · intro hq1
    rw [h4.2 (by simp only; linarith), neg_zero]

/-- A point with `‖φ‖ > 2 e^{-πR}` is not `e₂`. -/
lemma p1bv_ne_pt2 {r : ℝ} {w : S2} (h : w = -pt 2 ∨ 2 * Real.exp r < ‖φp w‖) : w ≠ pt 2 := by
  rintro rfl
  rcases h with h | h
  · exact pt_ne_neg 2 h
  · rw [p1ng_norm_phi nodeSa_pt2_ne_neg, (nodeSa_chi_eq_zero_iff nodeSa_pt2_ne_neg).2 rfl,
      norm_zero, mul_zero] at h
    linarith [Real.exp_pos r]

include hL hs0 hb hp hpa hO H in
/-- **`B (∂̄ G)` represents the filled section** at every point `(a, x)` of the retract with
`a ≠ 0`, under `NTZeroHypO`. -/
theorem p1bvF_isFormRep (ha : p.1 p1nbJ ∈ t4kΛ) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (p1bvF ha (ntKEta C p.2) (p1bu1_hU _) : Form E2 twoSpheres) (Fl).1 := by
  have ha0 := ha.1
  have hR8 := p1bv_len hpa ha0
  have hη := p1bv_reg C hcap hL H
  have hG : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1bu1G (p.1 p1nbJ) (ntKEta C p.2)) z :=
    p1bz5_gl_mdifferentiableAt isCutoff_stdCutoff hη.regD (by linarith)
  have hfar := p1bv_fillG_sub_far (hcap := hcap) hs0 hp hpa ha0
  have hr := H.rep
  rw [hL] at hr
  set f : (fibreBlocks C.A C.δ C.h0 C.hmono) 0 := (Fl).1
  set n : (fibreBlocks C.A C.δ C.h0 C.hmono) 0 := ((ntN C hcap p.2).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0)
  set ξ₀ : Form E2 twoSpheres := ntSecF ntCentre2 p1NLoc (ntKEta C p.2)
  set F : Form E2 twoSpheres := p1bvF ha (ntKEta C p.2) (p1bu1_hU _)
  have hinl : ∀ z : S2, (z = -pt 2 ∨ 2 * Real.exp (-Real.pi * RR) < ‖φp z‖) →
      F (Sum.inl z) = ξ₀ (Sum.inl z) := fun z hz => p1bvF_inl_far ha _ hz
  have hinr : ∀ z : S2, (z = -pt 2 ∨ 2 * Real.exp (-Real.pi * RR) < ‖φp z‖) →
      F (Sum.inr z) = ξ₀ (Sum.inr z) := fun z hz =>
    p1bvF_inr_far ha _ hG hz hη (p1bv_ne_pt2 hz)
  have hPS : ∀ q : ℝ × ℝ, q.1 ≤ 3 → 2 * Real.exp (-Real.pi * RR) < ‖φp (zyPS q)‖ := fun q hq => by
    change _ < ‖φp (nodeU_chart.symm (expPolar q))‖
    rw [g3t_norm_phi_polar]
    have : Real.exp (-Real.pi * RR) < Real.exp (-2 * Real.pi * q.1) :=
      Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
    linarith
  refine ⟨fun i d k => ?_, fun (o : Fin C.A.nn) k => ?_⟩
  · -- the discs
    have e1 : f.1 (i, d, k) = n.1 (i, d, k) := by
      have h : f.1 - n.1 = 0 := hfar.1
      rw [sub_eq_zero] at h
      rw [h]
    have e2 : formDiscRep C.ntAtlas i d k F = formDiscRep C.ntAtlas i d k ξ₀ := funext fun q => by
      by_cases hq : q ∈ closedDisc
      · have hR := p1bz_len C ha0 ((norm_le_pi_norm p.1 p1nbJ).trans_lt hpa)
        have hd := p1bz_disc_far C (R := RR) (by linarith [p1bz_far_lt_sig C, ntSpSig_one C]) i hq
        have key : F (sphTree2.X.discPt (C.A.center i) (C.A.ε i) q) =
            ξ₀ (sphTree2.X.discPt (C.A.center i) (C.A.ε i) q) := by
          generalize sphTree2.X.discPt (C.A.center i) (C.A.ε i) q = y at hd ⊢
          change S2 ⊕ S2 at y
          rcases y with z | z
          · exact hinl z (hd z (Or.inl rfl))
          · exact hinr z (hd z (Or.inr rfl))
        change discCut q * crd k (formAt ntCentre2.fold (C.A.center i) F
            (sphTree2.X.discPt (C.A.center i) (C.A.ε i) q) (EuclideanSpace.single d 1)) =
          discCut q * crd k (formAt ntCentre2.fold (C.A.center i) ξ₀
            (sphTree2.X.discPt (C.A.center i) (C.A.ε i) q) (EuclideanSpace.single d 1))
        unfold formAt
        rw [key]
      · have h0 : discCut q = 0 := Real.smoothTransition.zero_of_nonpos (by
          simp only [closedDisc, mem_ofPred_eq, not_le] at hq; linarith)
        change discCut q * _ = discCut q * _
        rw [h0, zero_mul, zero_mul]
    rw [e2]
    change (vl (f.1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [e1]
    exact hr.1 i d k
  · -- the necks
    have hnear : ∀ᵐ q ∂cyl, q.1 ≤ 3 → vl (f.2 (o, k)) q =
        formNeckRep C.ntAtlas o k ξ₀ q := by
      have h1 : Van (Iic 3) (vl (f.2 (o, k)) - vl (n.2 (o, k))) := by
        exact (congrArg (Van (Iic 3)) (map_sub vl (f.2 (o, k)) (n.2 (o, k)))).mp (hfar.2 (o, k))
      filter_upwards [h1, Lp.coeFn_sub (vl (f.2 (o, k))) (vl (n.2 (o, k))), hr.2 o k]
        with q e1 e2 e3 hq
      have e4 := e1 hq
      rw [e2, Pi.sub_apply, sub_eq_zero] at e4
      exact e4.trans e3
    change (vl (f.2 (o, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    obtain ⟨j, hj⟩ := ntg1_neck_node C o
    rw [p1nb_fin_eq j] at hj
    rcases hj with rfl | rfl
    · filter_upwards [hnear, p1bv_row_X hL hs0 hb hp hpa hO ha0 H ha.2 k] with q h1 h2
      by_cases hq : q.1 ≤ 3
      · rw [h1 hq]
        refine (p1bv_neckRep_inl C (g3t_nodeX C) ξ₀ k q).trans
          (Eq.trans ?_ (p1bv_neckRep_inl C (g3t_nodeX C) F k q).symm)
        rw [hinl _ (Or.inr (hPS q hq))]
      · refine (h2 (by linarith)).trans ?_
        exact (p1bv_neckRep_X ha _ C hs0 hG hη (g3t_nodeX C) k (by linarith)).symm
    · filter_upwards [hnear, p1bv_row_Y hL hs0 hb hp hpa hO ha0 H ha.2 k] with q h1 h2
      by_cases hq : q.1 ≤ 3
      · rw [h1 hq]
        refine (p1bv_neckRep_inr C (g3t_nodeY C) ξ₀ k q).trans
          (Eq.trans ?_ (p1bv_neckRep_inr C (g3t_nodeY C) F k q).symm)
        rw [hinr _ (Or.inr (hPS q hq))]
      · by_cases hq3 : q.1 < RR
        · refine (h2.1 (by linarith) hq3).trans ?_
          exact (p1bv_neckRep_Y ha _ C hs0 hG hη (g3t_nodeY C) k (by linarith) hq3).symm
        · refine (h2.2 (by linarith)).trans ?_
          exact (p1bv_neckRep_Y_zero ha _ C hG (g3t_nodeY C) k (by linarith)).symm

end Rep

end GWMemoir
