import GWMemoir.NTBundleG6Blk

/-!
# The neck readings of the section `ζ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the gluing and
anti-gluing (2.2)–(2.5), pp. 45–51), (4.18) and Propositions 4.7, 4.23, for Theorem 1.12 on
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

On a chart on `sphTree2` with necks `s₀ = 1`, the neck representatives of `ζ = g6Zeta β R c`
(`GWMemoir.NTBundleG6Sec`) are

* `g6Gm β R k (s, t) = β₀(s) e_k*(Q(b) φ(χ⁻¹ w))`, `w = e^{-2π(s+1+it)}`, at the nodal point of
  the main sphere (`neckRep_g6_inl`);
* `g6Gg β R c k (s, t) = β₀(s) e_k*(P(b') φ(χ⁻¹(c/w)))` at the nodal point of the ghost sphere
  (`neckRep_g6_inr`).

* `g6Gm_eq`: for `R ≥ 4`, `g6Gm β R k = e^{-πR} g6G0 β k(· - R/2)`, `g6G0` independent of `R`;
* `g6Gg_eq_ntTail`: at `c = c(a)`, `R = R(a)`, `g6Gg` is the neck tail
  `ntTail (g6F β) (R/2) (c e^{2π}) (e_k* ∘ φ ∘ χ⁻¹)` of `GWMemoir.P1CptNeck`;
* `g6Gm_half`, `g6Gg_half`: both change sign under `t ↦ t + 1/2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist)

local notation "NN" => Fin (Module.finrank ℝ E2)

variable {β : ℝ → ℝ}

lemma g6_b_expPolar (R s t : ℝ) : nodeSec_b β R (expPolar (s + 1, t)) = Neck.βa β R s := by
  rw [← saU_ep, nodeSec_b_ep]

lemma g6_expPolar_half (s t : ℝ) : expPolar (s, t + 1 / 2) = -expPolar (s, t) := by
  simp only [expPolar]
  have h : -2 * Real.pi * ((s : ℂ) + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I) =
      -2 * Real.pi * ((s : ℂ) + (t : ℂ) * Complex.I) + (-(Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, show -(Real.pi : ℂ) * Complex.I = -(Real.pi * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

lemma g6_expPolar_shift (R s t : ℝ) :
    expPolar (s + 1, t) = ((Real.exp (-Real.pi * R) : ℝ) : ℂ) * expPolar (s - R / 2 + 1, t) := by
  simp only [expPolar]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ## 1. The readings -/

variable (β) in
/-- The main neck reading `β₀(s) e_k*(Q(b(w)) φ(χ⁻¹ w))`, `w = e^{-2π(s+1+it)}`. -/
def g6Gm (R : ℝ) (k : NN) (x : ℝ × ℝ) : ℝ :=
  Real.smoothTransition x.1 * crd k (g6HQ β R (expPolar (x.1 + 1, x.2)))

variable (β) in
/-- The ghost neck reading `β₀(s) e_k*(P(b(c/w)) φ(χ⁻¹(c/w)))`. -/
def g6Gg (R : ℝ) (c : ℂ) (k : NN) (x : ℝ × ℝ) : ℝ :=
  Real.smoothTransition x.1 * crd k (g6HP β R (c / expPolar (x.1 + 1, x.2)))

variable (β) in
/-- The profile `Q(β(s)) e_k*(φ(χ⁻¹ e^{-2π(s+1+it)}))` of the main neck reading. -/
def g6G0 (k : NN) (x : ℝ × ℝ) : ℝ :=
  g6Q (β x.1) * crd k (g6g (expPolar (x.1 + 1, x.2)))

lemma g6_contDiff_crd (k : NN) : ContDiff ℝ ∞ fun v : E2 => crd (E := E2) k v :=
  (LinearMap.toContinuousLinearMap (crd (E := E2) k)).contDiff

lemma contDiff_expPolar1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => expPolar (x.1 + 1, x.2) := by
  have h : (fun x : ℝ × ℝ => expPolar (x.1 + 1, x.2)) = fun x : ℝ × ℝ =>
      Complex.exp (-2 * Real.pi * (((x.1 + 1 : ℝ) : ℂ) + (x.2 : ℂ) * Complex.I)) := rfl
  rw [h]
  refine Complex.contDiff_exp.comp (contDiff_const.mul ?_)
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_fst.add contDiff_const)).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)

lemma isTest_g6G0 (hβ : IsCutoff β) (k : NN) : IsTest (g6G0 β k) where
  smooth := ((contDiff_g6Q.comp hβ.smooth).comp contDiff_fst).mul
    ((g6_contDiff_crd k).comp (contDiff_g6g.comp contDiff_expPolar1))
  periodic s t := by simp only [g6G0, expPolar_add_one]
  bddSupp := ⟨1, fun s t hs => by
    rcases lt_abs.1 hs with h | h
    · simp [g6G0, hβ.zero_of_ge h.le, g6Q_zero]
    · simp [g6G0, hβ.one_of_le s (by linarith), g6Q_one]⟩

/-- **The main neck reading is a shifted, scaled profile** for `R ≥ 4`. -/
lemma g6Gm_eq (hβ : IsCutoff β) {R : ℝ} (hR : 4 ≤ R) (k : NN) :
    g6Gm β R k = fun x => Real.exp (-Real.pi * R) * g6G0 β k (x + (-(R / 2), -0)) := by
  funext x
  obtain ⟨s, t⟩ := x
  simp only [g6Gm, g6G0, Prod.mk_add_mk, neg_zero, add_zero, g6HQ, g6_b_expPolar, Neck.βa]
  rw [g6_expPolar_shift R s t, g6g_smul, map_smul, smul_eq_mul, ← sub_eq_add_neg]
  by_cases h1 : s - R / 2 ∈ Ioo (-1 : ℝ) 1
  · rw [Real.smoothTransition.one_of_one_le (by linarith [h1.1])]
    simp only [LinearMap.map_smul, smul_eq_mul]
    ring
  · have hq : g6Q (β (s - R / 2)) = 0 := by
      rcases not_and_or.1 h1 with h | h
      · rw [hβ.one_of_le _ (not_lt.1 h), g6Q_one]
      · rw [hβ.zero_of_ge (not_lt.1 h), g6Q_zero]
    rw [hq]; simp

lemma isTest_g6Gm (hβ : IsCutoff β) {R : ℝ} (hR : 4 ≤ R) (k : NN) : IsTest (g6Gm β R k) := by
  rw [g6Gm_eq hβ hR k]
  exact ((isTest_g6G0 hβ k).add_const (-(R / 2), -0)).const_mul _

/-- **The ghost neck reading is a neck tail** at `c = c(a)`, `R = R(a)`. -/
lemma g6Gg_eq_ntTail (hβ : IsCutoff β) (a : ℂ) (k : NN) :
    g6Gg β (glLength a) (nodeSa_c a) k = ntTail (g6F β) (glLength a / 2)
      (nodeSa_c a * (Real.exp (2 * Real.pi) : ℂ)) (fun w => crd k (g6g w)) := by
  funext x
  obtain ⟨s, t⟩ := x
  have hw : nodeSa_c a / expPolar (s + 1, t) =
      ntE (nodeSa_c a * (Real.exp (2 * Real.pi) : ℂ)) (s, t) := by
    rw [ntE, expPolar, div_eq_mul_inv, ← Complex.exp_neg, Complex.ofReal_exp,
      mul_assoc (nodeSa_c a), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hb : g6P (nodeSec_b β (glLength a) (nodeSa_c a / expPolar (s + 1, t))) =
      g6F β (s - glLength a / 2) := by
    rw [t4m_c_div, show glLength a + 2 - (s + 1) = (glLength a - s) + 1 by ring, g6_b_expPolar,
      g6P_βa_sub hβ]
  simp only [g6Gg, ntTail, ntTailCut, g6HP]
  rw [hb, ← hw, g6g_zero, map_zero, sub_zero, map_smul, smul_eq_mul]
  ring

lemma isTest_g6Gg (hβ : IsCutoff β) (a : ℂ) (k : NN) :
    IsTest (g6Gg β (glLength a) (nodeSa_c a) k) := by
  rw [g6Gg_eq_ntTail hβ a k]
  exact ntTail_isTest (isCutoff_g6F hβ) ((g6_contDiff_crd k).comp contDiff_g6g) _ _

lemma g6Gm_half (R : ℝ) (k : NN) (s t : ℝ) : g6Gm β R k (s, t + 1 / 2) = -g6Gm β R k (s, t) := by
  simp only [g6Gm]
  rw [g6_expPolar_half, g6HQ_neg, map_neg]
  ring

lemma g6Gg_half (R : ℝ) (c : ℂ) (k : NN) (s t : ℝ) :
    g6Gg β R c k (s, t + 1 / 2) = -g6Gg β R c k (s, t) := by
  simp only [g6Gg]
  rw [g6_expPolar_half, div_neg, g6HP_neg, map_neg]
  ring

/-! ## 2. The neck representatives of `ζ` -/

variable (C : NTChart sphTree2 ntCentre2)

lemma neckRep_g6_inl (hs0 : ∀ o, C.A.s0 o = 1) {o : Fin C.A.nn}
    (ho : C.A.node o = Sum.inl (pt 2)) (R : ℝ) (c : ℂ) (k : NN) :
    neckRep C.A o k (g6Zeta β R c) = g6Gm β R k := by
  funext x
  rw [neckRep_const]
  simp only [vPolar]
  rw [hs0, g3t_polar_inl C ho, ho, g6Zeta_inl, g6Zeta_inl, g6Kp_chi, g6Kp_pt2, map_zero,
    sub_zero]
  rfl

lemma neckRep_g6_inr (hs0 : ∀ o, C.A.s0 o = 1) {o : Fin C.A.nn}
    (ho : C.A.node o = Sum.inr (pt 2)) (R : ℝ) (c : ℂ) (k : NN) :
    neckRep C.A o k (g6Zeta β R c) = g6Gg β R c k := by
  funext x
  rw [neckRep_const]
  simp only [vPolar]
  rw [hs0, g3t_polar_inr C ho, ho]
  erw [g6Zeta_inr, g6Zeta_inr]
  rw [g6Km_chi R c (expPolar_ne_zero _), g6Km_pt2, map_zero, sub_zero]
  rfl

end GWMemoir
