import GWMemoir.P1Frm2
import GWMemoir.ParamIntegralContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory
open Polyfold

/-!
# The Poincaré lemma with compact supports on `ℝ²` in degree `2`

For the integral of `2`-forms on `S²` (Theorem 1.12 of HWZ, *Applications of Polyfold Theory I*,
Memoirs AMS 248, no. 1179, p. 9, for `Q = ℙ¹`): a smooth `f : ℝ² → ℝ` of compact support with
`∫ f = 0` is `∂₁P + ∂₂Q` with `P`, `Q` smooth of compact support.  With `g(x) = ∫ f(x, t) dt` and a
bump `φ` of integral `1`, `P(x, y) = φ(y) ∫_{-∞}^x g` and `Q(x, y) = ∫_{-∞}^y (f(x, t) − g(x) φ(t)) dt`.

* `p1fm_prim_contDiff`: primitives with a parameter are smooth;
* `p1fm_poincare_prod` (on `ℝ × ℝ`), **`p1fm_poincare`** (on `ℝ²`).
-/

noncomputable section

namespace GWMemoir

/-! ## 1. Primitives in one variable, with a parameter -/

/-- The primitive `∫_a^y h(x, t) dt` is smooth in `(x, y)`. -/
theorem p1fm_prim_contDiff {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (a : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => ∫ t in a..p.2, h (p.1, t)) := by
  have e : (fun p : ℝ × ℝ => ∫ t in a..p.2, h (p.1, t)) =
      fun p : ℝ × ℝ => (p.2 - a) * ∫ s in (0 : ℝ)..1, h (p.1, a + s * (p.2 - a)) := by
    funext p
    have h1 := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun t => h (p.1, t)) (p.2 - a) a
    simp only [mul_zero, add_zero, mul_one, smul_eq_mul, add_sub_cancel] at h1
    rw [← h1]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [mul_comm]
  rw [e]
  refine (contDiff_snd.sub contDiff_const).mul ?_
  exact paramInt_contDiff (F := fun q : (ℝ × ℝ) × ℝ => h (q.1.1, a + q.2 * (q.1.2 - a)))
    (hh.comp (by fun_prop))

lemma p1fm_prim_hasDerivAt {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (a x y : ℝ) :
    HasDerivAt (fun y => ∫ t in a..y, h (x, t)) (h (x, y)) y := by
  have hc : Continuous fun t => h (x, t) := hh.continuous.comp (by fun_prop)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-! ## 2. The compactly supported Poincaré lemma in degree `2` on `ℝ × ℝ` -/

/-- **A smooth `F` of compact support on `ℝ × ℝ` with `∬ F = 0` is `∂ₓP + ∂ᵧQ`** with `P`, `Q`
smooth of compact support. -/
theorem p1fm_poincare_prod {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {R : ℝ} (hR : 0 < R)
    (hs : ∀ x y, F (x, y) ≠ 0 → |x| < R ∧ |y| < R)
    (h0 : ∫ x in -R..R, ∫ y in -R..R, F (x, y) = 0) :
    ∃ P Q : ℝ × ℝ → ℝ, ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ Q ∧
      (∀ x y, (R ≤ |x| ∨ R ≤ |y|) → P (x, y) = 0 ∧ Q (x, y) = 0) ∧
      ∀ x y, F (x, y) = deriv (fun x => P (x, y)) x + deriv (fun y => Q (x, y)) y := by
  have hs0 : ∀ x y, (R ≤ |x| ∨ R ≤ |y|) → F (x, y) = 0 := fun x y h => by
    by_contra hne
    have := hs x y hne
    rcases h with h | h <;> linarith
  let φb : ContDiffBump (0 : ℝ) := ⟨R / 2, R, by linarith, by linarith⟩
  set φ : ℝ → ℝ := φb.normed volume with hφ
  have hφc : ContDiff ℝ ∞ φ := φb.contDiff_normed
  have hφs : ∀ t, R ≤ |t| → φ t = 0 := fun t ht => by
    have : t ∉ support φ := by
      rw [φb.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
      exact not_lt.2 ht
    exact notMem_support.1 this
  have hφ1 : ∫ t in -R..R, φ t = 1 := by
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero, φb.integral_normed]
    intro t ht
    refine hφs t ?_
    by_contra hlt
    exact ht ⟨(abs_lt.1 (not_le.1 hlt)).1, (abs_lt.1 (not_le.1 hlt)).2.le⟩
  -- the integral over `y`
  set g : ℝ → ℝ := fun x => ∫ t in -R..R, F (x, t) with hg
  have hgc : ContDiff ℝ ∞ g :=
    (p1fm_prim_contDiff hF (-R)).comp (contDiff_id.prodMk contDiff_const)
  have hgs : ∀ x, R ≤ |x| → g x = 0 := fun x hx => by
    simp only [hg]
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t _ => hs0 x t (Or.inl hx)]
    simp
  set K : ℝ × ℝ → ℝ := fun p => F p - g p.1 * φ p.2 with hK
  have hKc : ContDiff ℝ ∞ K :=
    hF.sub ((hgc.comp contDiff_fst).mul (hφc.comp contDiff_snd))
  set G : ℝ → ℝ := fun x => ∫ s in -R..x, g s with hG
  have hGc : ContDiff ℝ ∞ G :=
    (p1fm_prim_contDiff (h := fun p : ℝ × ℝ => g p.2) (hgc.comp contDiff_snd) (-R)).comp
      (contDiff_id.prodMk contDiff_id)
  have hGd : ∀ x, HasDerivAt G (g x) x := fun x =>
    p1fm_prim_hasDerivAt (h := fun p : ℝ × ℝ => g p.2) (hgc.comp contDiff_snd) (-R) 0 x
  -- vanishing of primitives off the interval
  have hoff : ∀ {k : ℝ → ℝ}, Continuous k → (∀ t, R ≤ |t| → k t = 0) → ∫ t in -R..R, k t = 0 →
      ∀ y, R ≤ |y| → ∫ t in -R..y, k t = 0 := by
    intro k hk hk0 hkI y hy
    rcases le_abs'.1 hy with h | h
    · rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun t ht => ?_)]
      · simp
      · rw [uIcc_of_ge h] at ht
        exact hk0 t (le_abs'.2 (Or.inl ht.2))
    · rw [← intervalIntegral.integral_add_adjacent_intervals (b := R)
        (hk.intervalIntegrable _ _) (hk.intervalIntegrable _ _), hkI, zero_add,
        intervalIntegral.integral_congr (g := fun _ => 0) (fun t ht => ?_)]
      · simp
      · rw [uIcc_of_le h] at ht
        exact hk0 t (le_abs'.2 (Or.inr ht.1))
  refine ⟨fun p => φ p.2 * G p.1, fun p => ∫ t in -R..p.2, K (p.1, t),
    (hφc.comp contDiff_snd).mul (hGc.comp contDiff_fst), p1fm_prim_contDiff hKc (-R), ?_, ?_⟩
  · intro x y hxy
    have hKx : R ≤ |x| → ∀ t, K (x, t) = 0 := fun hx t => by
      simp only [hK]; rw [hs0 x t (Or.inl hx), hgs x hx]; ring
    constructor
    · rcases hxy with h | h
      · have : G x = 0 := hoff hgc.continuous hgs h0 x h
        simp only [this, mul_zero]
      · simp only [hφs y h, zero_mul]
    · rcases hxy with h | h
      · simp only
        rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t _ => hKx h t]
        simp
      · refine hoff (k := fun t => K (x, t)) (hKc.continuous.comp (by fun_prop)) (fun t ht => ?_)
          ?_ y h
        · simp only [hK]; rw [hs0 x t (Or.inr ht), hφs t ht]; ring
        · simp only [hK]
          have hF1 : Continuous fun t => F (x, t) := hF.continuous.comp (by fun_prop)
          have hF2 : Continuous fun t => g x * φ t := continuous_const.mul hφc.continuous
          rw [intervalIntegral.integral_sub (hF1.intervalIntegrable _ _)
            (hF2.intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, hφ1, mul_one]
          exact sub_self _
  · intro x y
    have h1 : deriv (fun x => φ y * G x) x = φ y * g x := ((hGd x).const_mul (φ y)).deriv
    have h2 : deriv (fun y => ∫ t in -R..y, K (x, t)) y = K (x, y) :=
      (p1fm_prim_hasDerivAt hKc (-R) x y).deriv
    simp only
    rw [h1, h2]
    simp only [hK]
    ring

/-! ## 3. The same on `ℝ²` -/

/-- The coordinates `ℝ² ≃ ℝ × ℝ`. -/
def p1fmXY : E2 ≃L[ℝ] ℝ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

lemma p1fmXY_apply (v : E2) : p1fmXY v = (v 0, v 1) := rfl

lemma p1fm_measurePreserving_XY : MeasurePreserving p1fmXY volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

lemma p1fm_integral_XY (F : ℝ × ℝ → ℝ) : ∫ v, F (p1fmXY v) = ∫ p, F p :=
  p1fm_measurePreserving_XY.integral_comp p1fmXY.toHomeomorph.measurableEmbedding F

lemma p1fm_repr2 (v : E2) (a : Fin 2) : p1Basis2.repr v a = v a := by
  simp [p1Basis2]

/-- **The Poincaré lemma with compact supports on `ℝ²`, top degree**: a smooth `f` of compact
support with `∫ f = 0` is the divergence of a smooth vector field of compact support. -/
theorem p1fm_poincare {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (h0 : ∫ y, f y = 0) :
    ∃ X : E2 → E2, ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      ∀ y, f y = ∑ a, p1Basis2.repr (fderiv ℝ X y (p1Basis2 a)) a := by
  set F : ℝ × ℝ → ℝ := fun p => f (p1fmXY.symm p) with hFdef
  have hF : ContDiff ℝ ∞ F := hf.comp p1fmXY.symm.contDiff
  have hfF : ∀ v, f v = F (p1fmXY v) := fun v => by simp [hFdef]
  obtain ⟨R, hR, hsR⟩ : ∃ R > 0, ∀ v, f v ≠ 0 → ‖v‖ < R := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball (0 : E2)
    refine ⟨max R 1, by positivity, fun v hv => ?_⟩
    have := hR (subset_tsupport _ hv)
    rw [mem_ball_zero_iff] at this
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hs : ∀ x y, F (x, y) ≠ 0 → |x| < R ∧ |y| < R := fun x y hxy => by
    have h := hsR _ hxy
    set v := p1fmXY.symm (x, y) with hv
    have hv' : p1fmXY v = (x, y) := by simp [hv]
    rw [p1fmXY_apply] at hv'
    have h1 : v 0 = x := congrArg Prod.fst hv'
    have h2 : v 1 = y := congrArg Prod.snd hv'
    have h3 := PiLp.norm_apply_le v 0
    have h4 := PiLp.norm_apply_le v 1
    rw [h1, Real.norm_eq_abs] at h3
    rw [h2, Real.norm_eq_abs] at h4
    exact ⟨h3.trans_lt h, h4.trans_lt h⟩
  have hs0 : ∀ x y, (R ≤ |x| ∨ R ≤ |y|) → F (x, y) = 0 := fun x y h => by
    by_contra hne
    have := hs x y hne
    rcases h with h | h <;> linarith
  have hmemI : ∀ {t}, t ∉ Ioc (-R) R → R ≤ |t| := fun {t} ht => by
    by_contra hlt
    exact ht ⟨(abs_lt.1 (not_le.1 hlt)).1, (abs_lt.1 (not_le.1 hlt)).2.le⟩
  have hFc : HasCompactSupport F := hc.comp_homeomorph p1fmXY.symm.toHomeomorph
  have hI : ∫ x in -R..R, ∫ y in -R..R, F (x, y) = 0 := by
    have h1 : ∫ p, F p = 0 := by
      rw [← p1fm_integral_XY]
      simpa only [← hfF] using h0
    rw [Measure.volume_eq_prod, integral_prod _ (hF.continuous.integrable_of_hasCompactSupport hFc)]
      at h1
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [← h1]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [intervalIntegral.integral_of_le (by linarith),
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      exact fun y hy => hs0 x y (Or.inr (hmemI hy))
    · intro x hx
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t _ => hs0 x t (Or.inl (hmemI hx))]
      simp
  obtain ⟨P, Q, hP, hQ, hPQ, hdiv⟩ := p1fm_poincare_prod hF hR hs hI
  have hW : ContDiff ℝ ∞ fun p : ℝ × ℝ => p1fmXY.symm (P p, Q p) :=
    p1fmXY.symm.contDiff.comp (hP.prodMk hQ)
  refine ⟨fun v => p1fmXY.symm (P (p1fmXY v), Q (p1fmXY v)), hW.comp p1fmXY.contDiff, ?_, ?_⟩
  · have h1 : HasCompactSupport fun p : ℝ × ℝ => p1fmXY.symm (P p, Q p) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) R) fun p hp => ?_
      have h2 : R ≤ |p.1| ∨ R ≤ |p.2| := by
        by_contra hcon
        push Not at hcon
        refine hp ?_
        rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le hcon.1.le hcon.2.le
      obtain ⟨h3, h4⟩ := hPQ p.1 p.2 h2
      change p1fmXY.symm (P (p.1, p.2), Q (p.1, p.2)) = 0
      rw [h3, h4]
      exact map_zero p1fmXY.symm
    exact h1.comp_homeomorph p1fmXY.toHomeomorph
  · intro v
    set X : E2 → E2 := fun v => p1fmXY.symm (P (p1fmXY v), Q (p1fmXY v)) with hX
    have hXd : DifferentiableAt ℝ X v :=
      ((hW.comp p1fmXY.contDiff).differentiable (by simp)) v
    have hline : ∀ a b : Fin 2, (fderiv ℝ X v (p1Basis2 a)) b =
        deriv (fun t : ℝ => (X (v + t • p1Basis2 a)) b) 0 := fun a b => by
      have h1 : HasDerivAt (fun t : ℝ => X (v + t • p1Basis2 a)) (fderiv ℝ X v (p1Basis2 a)) 0 := by
        have := hXd.hasFDerivAt.hasLineDerivAt (p1Basis2 a)
        exact this
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) b).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
      exact h2.deriv.symm
    have hX0 : ∀ w, X w 0 = P (w 0, w 1) := fun w => rfl
    have hX1 : ∀ w, X w 1 = Q (w 0, w 1) := fun w => rfl
    rw [Fin.sum_univ_two, p1fm_repr2, p1fm_repr2, hline, hline]
    simp only [hX0, hX1, p1Basis2_apply]
    rw [hfF, p1fmXY_apply, hdiv]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, if_true, mul_one,
      zero_ne_one, one_ne_zero, if_false, mul_zero, add_zero]
    rw [deriv_comp_const_add (f := fun x => P (x, v 1)),
      deriv_comp_const_add (f := fun y => Q (v 0, y)), add_zero, add_zero]

end GWMemoir
