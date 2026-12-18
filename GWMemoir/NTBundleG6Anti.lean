import GWMemoir.NTBundleG6Neck

/-!
# The anti-gluing part of the section `ζ` vanishes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the anti-gluing
`⊖_a` of (2.4)–(2.5), pp. 45–51; the splicing `π_a`), (4.18) and Propositions 4.7, 4.23, for
Theorem 1.12 on `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

On a chart on `sphTree2` with necks `s₀ = 1` and the cut-off `β = Neck.stdCutoff` of the
splicing:

* `g6_blk_inl`, `g6_blk_inr`: the neck blocks of `g6W` are `(0, g6Gm)` at the nodal point of the
  main sphere and `(0, g6Gg)` at the nodal point of the ghost sphere;
* `g6_anti_pt`: `(β_a(s) - 1) g6Gm(s, t) + β_a(s) g6Gg(R - s, ϑ - t) = 0` (the weights of
  `GWMemoir.NTBundleG6Cut`, `g6_anti_id`);
* `g6_integral_antiperiodic`: `∫₀¹ f = 0` for `f(t + 1/2) = -f(t)`; the averages of both neck
  readings vanish;
* **`g6_anti`**: `⊖_a(P_{j,k} x) = 0` at the point `x = g6X` over `a`;
* **`g6_proj`**: `π_a x = x`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist isCutoff_stdCutoff)

local notation "NN" => Fin (Module.finrank ℝ E2)

/-- **The average of an antiperiodic function vanishes.** -/
lemma g6_integral_antiperiodic {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ t, f (t + 1 / 2) = -f t) : ∫ t in Ioc (0 : ℝ) 1, f t = 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2) (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
  have e : ∫ t in (1 / 2 : ℝ)..1, f t = ∫ t in (0 : ℝ)..(1 / 2), f (t + 1 / 2) := by
    rw [intervalIntegral.integral_comp_add_right]; norm_num
  rw [e]
  simp_rw [h]
  rw [intervalIntegral.integral_neg]
  ring

variable {β : ℝ → ℝ}

/-- **The pointwise anti-gluing identity of the neck readings.** -/
lemma g6_anti_pt (hβ : IsCutoff β) (a : ℂ) (hR : 4 ≤ glLength a) (k : NN) (s t : ℝ) :
    (Neck.βa β (glLength a) s - 1) * g6Gm β (glLength a) k (s, t) +
      Neck.βa β (glLength a) s *
        g6Gg β (glLength a) (nodeSa_c a) k (glLength a - s, glTwist a - t) = 0 := by
  set R := glLength a
  have hw : nodeSa_c a / expPolar (R - s + 1, glTwist a - t) = expPolar (s + 1, t) := by
    rw [t4m_c_div]
    congr 1
    exact Prod.ext (by simp only; ring) (by simp only; ring)
  simp only [g6Gm, g6Gg, g6HQ, g6HP]
  rw [hw, g6_b_expPolar]
  set b := Neck.βa β R s with hb
  set g := crd (E := E2) k (g6g (expPolar (s + 1, t)))
  simp only [LinearMap.map_smul, smul_eq_mul]
  by_cases h1 : s ≤ 1
  · have : b = 1 := hβ.one_of_le _ (by linarith)
    rw [this, g6P_one]; ring
  by_cases h2 : R - 1 ≤ s
  · have : b = 0 := hβ.zero_of_ge (by linarith)
    rw [this, g6Q_zero]; ring
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  have e := g6_anti_id b
  linear_combination g * e

variable (C : NTChart sphTree2 ntCentre2) (hβ : IsCutoff β)

/-- The neck blocks of `g6W` at the nodal point of the main sphere. -/
lemma g6_blk_inl (hs0 : ∀ o, C.A.s0 o = 1) {R : ℝ} (hR : 4 ≤ R) {c : ℂ} (hc : c ≠ 0)
    {o : Fin C.A.nn} (ho : C.A.node o = Sum.inl (pt 2)) (k : NN) :
    (g6W C hβ R hc).2 (o, k) =
      (0, toH (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) (isTest_g6Gm hβ hR k)) := by
  have hr := (g6W_isRep C hβ R hc).2 o k
  refine Prod.ext ?_ ?_
  · refine hr.1.trans ?_
    change crd k (g6Zeta β R c (C.A.node o)) = 0
    rw [g6Zeta_nodal R c (C.node_nodal o), map_zero]
  · apply valCLM_injective
    apply Lp.ext
    filter_upwards [hr.2, val_toH (m := 3 + 0) (hδ := Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (isTest_g6Gm hβ hR k)] with x h1 h2
    refine h1.trans ?_
    rw [neckRep_g6_inl C hs0 ho]
    exact h2.symm

/-- The neck blocks of `g6W` at the nodal point of the ghost sphere. -/
lemma g6_blk_inr (hs0 : ∀ o, C.A.s0 o = 1) (a : ℂ) {o : Fin C.A.nn}
    (ho : C.A.node o = Sum.inr (pt 2)) (k : NN) :
    (g6W C hβ (glLength a) (nodeSa_c_ne_zero a)).2 (o, k) =
      (0, toH (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) (isTest_g6Gg hβ a k)) := by
  have hr := (g6W_isRep C hβ (glLength a) (nodeSa_c_ne_zero a)).2 o k
  refine Prod.ext ?_ ?_
  · refine hr.1.trans ?_
    change crd k (g6Zeta β (glLength a) (nodeSa_c a) (C.A.node o)) = 0
    rw [g6Zeta_nodal _ _ (C.node_nodal o), map_zero]
  · apply valCLM_injective
    apply Lp.ext
    filter_upwards [hr.2, val_toH (m := 3 + 0) (hδ := Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (isTest_g6Gg hβ a k)] with x h1 h2
    refine h1.trans ?_
    rw [neckRep_g6_inr C hs0 ho]
    exact h2.symm

/-- **The anti-gluing part of the node pair of `x` vanishes.** -/
theorem g6_anti (hs0 : ∀ o, C.A.s0 o = 1) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (hR4 : 4 ≤ glLength a) (j : Fin sphTree2.k) (k : NN) :
    saAntiL C.δ C.h0 C.hmono isCutoff_stdCutoff ha0 ha
      (ntPairE C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j) 0 k
        (g6W C isCutoff_stdCutoff (glLength a) (nodeSa_c_ne_zero a))) = 0 := by
  set R := glLength a with hRdef
  set hd := Neck.δ_nonneg C.δ C.h0 C.hmono 0
  set u := toH (3 + 0) hd (isTest_g6Gm isCutoff_stdCutoff hR4 k) with hu
  set v := toH (3 + 0) hd (isTest_g6Gg isCutoff_stdCutoff a k) with hv
  have hj := p1nb_fin_eq j
  subst hj
  have hP : ntPairE C.δ C.h0 C.hmono (ntNodeX C.A p1nbJ) (ntNodeY C.A p1nbJ) 0 k
      (g6W C isCutoff_stdCutoff R (nodeSa_c_ne_zero a)) =
      (0, Neck.qPo 3 C.δ C.h0 C.hmono 0 u,
        Neck.qNo 3 C.δ C.h0 C.hmono 0 (Neck.reflH 0 0 v)) := by
    change (((g6W C isCutoff_stdCutoff R (nodeSa_c_ne_zero a)).2 (ntNodeX C.A p1nbJ, k)).1,
      Neck.qPo 3 C.δ C.h0 C.hmono 0
        ((g6W C isCutoff_stdCutoff R (nodeSa_c_ne_zero a)).2 (ntNodeX C.A p1nbJ, k)).2,
      Neck.qNo 3 C.δ C.h0 C.hmono 0 (Neck.reflH 0 0
        ((g6W C isCutoff_stdCutoff R (nodeSa_c_ne_zero a)).2 (ntNodeY C.A p1nbJ, k)).2)) = _
    rw [g6_blk_inl C isCutoff_stdCutoff hs0 hR4 (nodeSa_c_ne_zero a) (g3t_nodeX C) k,
      g6_blk_inr C isCutoff_stdCutoff hs0 a (g3t_nodeY C) k]
  rw [hP]
  refine Prod.ext ?_ ?_
  · -- the averages
    change (1 / 2 : ℝ) • Neck.trH (Neck.hm3 0) (R / 2) u +
      (1 / 2 : ℝ) • Neck.trH (Neck.hm3 0) (-(R / 2)) (Neck.reflH 0 0 v) = 0
    rw [hu, hv, Neck.reflH_toH_csub, Neck.trH_toH, Neck.trH_toH]
    have h1 : ∫ t in Ioc (0 : ℝ) 1, g6Gm Neck.stdCutoff R k (R / 2, t) = 0 :=
      g6_integral_antiperiodic
        ((isTest_g6Gm isCutoff_stdCutoff hR4 k).smooth.continuous.comp
          (continuous_const.prodMk continuous_id))
        fun t => g6Gm_half R k (R / 2) t
    have h2 : ∫ t in Ioc (0 : ℝ) 1, g6Gg Neck.stdCutoff R (nodeSa_c a) k
        (((0 : ℝ), (0 : ℝ)) - (-(R / 2), t)) = 0 := by
      refine g6_integral_antiperiodic
        ((isTest_g6Gg isCutoff_stdCutoff a k).smooth.continuous.comp
          (continuous_const.sub (continuous_const.prodMk continuous_id))) fun t => ?_
      simp only [Prod.mk_sub_mk]
      have e := g6Gg_half (β := Neck.stdCutoff) R (nodeSa_c a) k (0 - -(R / 2)) (0 - (t + 1 / 2))
      rw [show (0 : ℝ) - (t + 1 / 2) + 1 / 2 = 0 - t by ring] at e
      linarith
    rw [h1, h2, smul_zero, add_zero]
  · -- the cylinder part
    change Neck.mulHL _ (Neck.m5 isCutoff_stdCutoff R (3 + 0)) u +
      Neck.mulHL _ (Neck.m1 isCutoff_stdCutoff R (3 + 0))
        (Neck.shH R (glTwist a) (Neck.reflH 0 0 v)) = 0
    rw [hv, Neck.reflH_toH_csub, Neck.shH_toH]
    apply Neck.eq_zero_of_van_univ
    filter_upwards [Neck.val_mulHL_add (Neck.m5 isCutoff_stdCutoff R (3 + 0))
      (Neck.m1 isCutoff_stdCutoff R (3 + 0)) u (toH (3 + 0) hd
        (((isTest_g6Gg isCutoff_stdCutoff a k).csub (0, 0)).add_const (-R, -glTwist a))),
      Neck.val_toH (m := 3 + 0) (hδ := hd) (isTest_g6Gm isCutoff_stdCutoff hR4 k),
      Neck.val_toH (m := 3 + 0) (hδ := hd)
        (((isTest_g6Gg isCutoff_stdCutoff a k).csub (0, 0)).add_const (-R, -glTwist a))]
      with x h1 h2 h3 _
    rw [h1, h2, h3]
    obtain ⟨s, t⟩ := x
    have e := g6_anti_pt isCutoff_stdCutoff a hR4 k s t
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk] at e ⊢
    rw [show (0 : ℝ) - (s + -R) = R - s by ring, show (0 : ℝ) - (t + -glTwist a) = glTwist a - t
      by ring]
    exact e

/-- **The splicing leaves `x` unchanged**: `π_a x = x` for `x = g6X` over `a`, `0 < ‖a‖ < a₁`. -/
theorem g6_proj (hs0 : ∀ o, C.A.s0 o = 1) {a : ℂ} (ha0 : a ≠ 0) (hR4 : 4 ≤ glLength a)
    (hR : G6Far C (glLength a)) (h : ‖(fun _ : Fin sphTree2.k => a)‖ < ntSpA1 C) :
    ntProj C isCutoff_stdCutoff (fun _ => a)
      (g6X C isCutoff_stdCutoff hR (nodeSa_c_ne_zero a)) =
      g6X C isCutoff_stdCutoff hR (nodeSa_c_ne_zero a) :=
  ntProj_of_anti C isCutoff_stdCutoff h _ fun j _ k => by
    rw [ntSpPair_apply]
    exact g6_anti C hs0 ha0 _ hR4 j k

end GWMemoir
