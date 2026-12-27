import SFT.Building.NodeRegularity
import SFT.Building.ConvergesMaps
import SFT.Building.TransversalPoints
import SFT.Building.SphereSurface

/-!
# Holomorphic maps are smooth at the nodal points

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Section 4 and 7: the maps are smooth across the nodal points on each side.  Fish–Hofer, *Lectures on
Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Definition 3.1, ask for the class `(3, δ₀)` there.  For holomorphic maps the two conditions agree, by removal of singularities.

* `exists_fderiv_le_of_end`: in the coordinate `z = e^{-2π(s+it)}` the class `(4, d)` gives `|∇F(z)| ≤ C |z|^{-1/4}`, for `d ≥ 3π/2`.
* **`contMDiffAt_of_classNear`**: a map of class `(3, d)`, `d > 0`, at `x`, which is `J̃`-holomorphic near `x` off `x`, is smooth at `x`.
* `cylHol_of_punctured`: the equation then holds at `x` as well.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module Metric
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT

/-! ## 1. The gradient -/

theorem exists_fderiv_le_real {d : ℝ} (hd : 3 * Real.pi / 2 ≤ d) {F : ℂ → ℝ} {c : ℝ} {r : ℝ} (hr : 0 < r) (hF : ContDiffOn ℝ ∞ F (ball 0 r \ {0})) (h : P1WiEnd 4 d fun p => F (expPolar p) - c) :
    ∃ C r' : ℝ, 0 ≤ C ∧ 0 < r' ∧ ∀ z ∈ ball (0 : ℂ) r' \ {0}, ‖fderiv ℝ F z‖ ≤ C * ‖z‖ ^ (-(1 / 4) : ℝ) := by
  have hπ := Real.pi_pos
  obtain ⟨K, s₁, hK⟩ := end_hasFDerivAt (by norm_num) h
  set K' := max K 0 with hK'
  have hop : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_puncturedBall r
  have hdiff : ∀ z ∈ ball (0 : ℂ) r \ {0}, DifferentiableAt ℝ F z := fun z hz => (hF.contDiffAt (hop.mem_nhds hz)).differentiableAt (by simp)
  set r' : ℝ := min r (min 1 (Real.exp (-2 * Real.pi * s₁))) with hr'
  have hr'0 : 0 < r' := lt_min hr (lt_min one_pos (Real.exp_pos _))
  -- the estimate off the ray `t = 0`
  have key : ∀ p : ℝ × ℝ, p ∈ openStrip → ‖expPolar p‖ < r' → ‖fderiv ℝ F (expPolar p)‖ ≤ 2 * K' * ‖expPolar p‖ ^ (-(1 / 4) : ℝ) := fun p hp hpr => by
    have hz0 : expPolar p ≠ 0 := expPolar_ne_zero p
    have hzp : 0 < ‖expPolar p‖ := norm_pos_iff.2 hz0
    have hn : ‖expPolar p‖ = Real.exp (-2 * Real.pi * p.1) := GWMemoir.norm_expPolar p
    have h1 : ‖expPolar p‖ < 1 := hpr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hp0 : 0 < p.1 := by
      rw [hn, Real.exp_lt_one_iff] at h1; nlinarith
    have hps : s₁ < p.1 := by
      have h2 := hpr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [hn, Real.exp_lt_exp] at h2; nlinarith
    obtain ⟨x, y, h3, hx, hy⟩ := hK p hp hps
    have h4 : HasFDerivAt (fun p => F (expPolar p) - c) ((fderiv ℝ F (expPolar p)).comp (expPolar p • areaPLin)) p :=
      (((hdiff _ ⟨mem_ball_zero_iff.2 (hpr.trans_le (min_le_left _ _)), hz0⟩).hasFDerivAt).comp p (areaP_hasFDerivAt_expPolar p)).sub_const c
    have h5 := h3.unique h4
    have h6 : Real.exp (-(d * |p.1|)) ≤ ‖expPolar p‖ * ‖expPolar p‖ ^ (-(1 / 4) : ℝ) := by
      rw [hn, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp, abs_of_pos hp0]
      nlinarith
    have hKx : |x| ≤ K' * (‖expPolar p‖ * ‖expPolar p‖ ^ (-(1 / 4) : ℝ)) := hx.trans (mul_le_mul (le_max_left _ _) h6 (Real.exp_pos _).le (le_max_right _ _))
    have hKy : |y| ≤ K' * (‖expPolar p‖ * ‖expPolar p‖ ^ (-(1 / 4) : ℝ)) := hy.trans (mul_le_mul (le_max_left _ _) h6 (Real.exp_pos _).le (le_max_right _ _))
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) (by positivity)) fun w => ?_
    -- the vector `w` in the coordinates `(s, t)`
    set η : ℂ := w / expPolar p with hη
    set v : ℝ × ℝ := (-η.re / (2 * Real.pi), -η.im / (2 * Real.pi)) with hv
    have h7 : expPolar p * areaPLin v = w := by
      have e1 : areaPLin v = η := by
        rw [areaPLin_apply]
        have h2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have h3 : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast h2
        rw [hv]
        push_cast
        have h4 := Complex.re_add_im η
        calc -2 * (Real.pi : ℂ) * (-(η.re : ℂ) / (2 * Real.pi) + -(η.im : ℂ) / (2 * Real.pi) * Complex.I) = η.re + η.im * Complex.I := by field_simp; ring
          _ = η := h4
      rw [e1, hη]; field_simp
    have h8 := congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T v) h5
    have h8 : x * v.1 + y * v.2 = fderiv ℝ F (expPolar p) w := by
      rw [← h7]; exact h8
    have hηn : ‖η‖ = ‖w‖ / ‖expPolar p‖ := norm_div _ _
    have h2π : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hv1 : |v.1| ≤ ‖η‖ := by
      rw [hv]; simp only
      rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact (div_le_self (abs_nonneg _) h2π).trans (Complex.abs_re_le_norm _)
    have hv2 : |v.2| ≤ ‖η‖ := by
      rw [hv]; simp only
      rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact (div_le_self (abs_nonneg _) h2π).trans (Complex.abs_im_le_norm _)
    rw [← h8, Real.norm_eq_abs]
    set Z := ‖expPolar p‖ ^ (-(1 / 4) : ℝ) with hZ
    calc |x * v.1 + y * v.2| ≤ |x| * |v.1| + |y| * |v.2| := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ K' * (‖expPolar p‖ * Z) * ‖η‖ + K' * (‖expPolar p‖ * Z) * ‖η‖ := add_le_add (mul_le_mul hKx hv1 (abs_nonneg _) ((abs_nonneg _).trans hKx)) (mul_le_mul hKy hv2 (abs_nonneg _) ((abs_nonneg _).trans hKy))
      _ = 2 * K' * Z * ‖w‖ := by rw [hηn]; field_simp; ring
  refine ⟨2 * K', r', mul_nonneg zero_le_two (le_max_right _ _), hr'0, fun z hz => ?_⟩
  -- all points, by continuity
  obtain ⟨p, hp, hpt⟩ : ∃ p : ℝ × ℝ, expPolar p = z ∧ p.2 ∈ Ico (0 : ℝ) 1 := by
    obtain ⟨p, hp⟩ := exists_expPolar hz.2
    refine ⟨(p.1, Int.fract p.2), ?_, Int.fract_nonneg _, Int.fract_lt_one _⟩
    rw [← hp, Int.fract, sub_eq_add_neg, ← Int.cast_neg]
    exact expPolar_add_int _ _ _
  have h9 : Tendsto (fun τ : ℝ => expPolar (p.1, τ)) (𝓝[>] p.2) (𝓝 z) := by
    rw [← hp]
    exact ((GWMemoir.contDiff_expPolar.continuous.comp (by fun_prop : Continuous fun τ : ℝ => (p.1, τ))).tendsto p.2).mono_left nhdsWithin_le_nhds
  have hzr : z ∈ ball (0 : ℂ) r \ {0} := ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩
  have h10 : ContinuousAt (fun z => ‖fderiv ℝ F z‖) z := ((hF.continuousOn_fderiv_of_isOpen hop (by simp)).continuousAt (hop.mem_nhds hzr)).norm
  have h11 : ContinuousAt (fun z : ℂ => 2 * K' * ‖z‖ ^ (-(1 / 4) : ℝ)) z := continuousAt_const.mul (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.2 hz.2)))
  refine le_of_tendsto_of_tendsto (h10.tendsto.comp h9) (h11.tendsto.comp h9) ?_
  filter_upwards [Ioo_mem_nhdsGT hpt.2, h9.eventually ((isOpen_ball (x := (0 : ℂ)) (ε := r')).mem_nhds hz.1)] with τ hτ hτ'
  exact key (p.1, τ) ⟨mem_univ _, hpt.1.trans_lt hτ.1, hτ.2⟩ (mem_ball_zero_iff.1 hτ')

/-- **The gradient in the coordinate `z = e^{-2π(s+it)}`.** -/
theorem exists_fderiv_le_of_end {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {d : ℝ} (hd : 3 * Real.pi / 2 ≤ d) {F : ℂ → V} {c : V} {r : ℝ} (hr : 0 < r)
    (hF : ContDiffOn ℝ ∞ F (ball 0 r \ {0})) (h : P1WiEnd 4 d fun p => F (expPolar p) - c) :
    ∃ C r' : ℝ, 0 ≤ C ∧ 0 < r' ∧ ∀ z ∈ ball (0 : ℂ) r' \ {0}, ‖fderiv ℝ F z‖ ≤ C * ‖z‖ ^ (-(1 / 4) : ℝ) := by
  let b := Module.finBasis ℝ V
  let co : Fin (finrank ℝ V) → V →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have hop : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_puncturedBall r
  have h1 : ∀ i, ∃ C r' : ℝ, 0 ≤ C ∧ 0 < r' ∧ ∀ z ∈ ball (0 : ℂ) r' \ {0}, ‖fderiv ℝ (fun z => co i (F z)) z‖ ≤ C * ‖z‖ ^ (-(1 / 4) : ℝ) := fun i =>
    exists_fderiv_le_real hd (c := co i c) hr ((co i).contDiff.comp_contDiffOn hF) ((P1WiEnd.clm h (co i)).congr (s₁ := 0) fun p _ => map_sub _ _ _)
  choose C r' hC hr' hCr using h1
  obtain ⟨r₀, hr₀, hr₀'⟩ : ∃ r₀, 0 < r₀ ∧ ∀ i, r₀ ≤ r' i := by
    rcases isEmpty_or_nonempty (Fin (finrank ℝ V)) with he | he
    · exact ⟨1, one_pos, fun i => he.elim i⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty r', (Finset.lt_inf'_iff _).2 fun i _ => hr' i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  refine ⟨∑ i, C i * ‖b i‖, min r r₀, Finset.sum_nonneg fun i _ => mul_nonneg (hC i) (norm_nonneg _), lt_min hr hr₀, fun z hz => ?_⟩
  have hzd : DifferentiableAt ℝ F z := (hF.contDiffAt (hop.mem_nhds ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩)).differentiableAt (by simp)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hC i) (norm_nonneg _)) (by positivity)) fun w => ?_
  have e : fderiv ℝ F z w = ∑ i, co i (fderiv ℝ F z w) • b i := (b.sum_repr _).symm
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 := hCr i z ⟨ball_subset_ball ((min_le_right _ _).trans (hr₀' i)) hz.1, hz.2⟩
  have h3 : co i (fderiv ℝ F z w) = fderiv ℝ (fun z => co i (F z)) z w := by
    have h4 : HasFDerivAt (fun z => co i (F z)) ((co i).comp (fderiv ℝ F z)) z := (co i).hasFDerivAt.comp z hzd.hasFDerivAt
    rw [h4.fderiv]; rfl
  rw [norm_smul, h3]
  refine (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (norm_nonneg _)).trans (le_of_eq (by ring))

/-! ## 2. Smoothness -/

/-- **Local curves with `|∇f| ≤ C |z|^{-1/4}` extend smoothly.** -/
theorem contDiffAt_of_isLocalCurve {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Jc : V → V →L[ℝ] V} {W : Set V} (hW : IsOpen W) (hs : ContDiffOn ℝ ∞ Jc W)
    (hsq : ∀ y ∈ W, ∀ v, Jc y (Jc y v) = -v) {f : ℂ → V} {r C : ℝ} (hr : 0 < r) (hf : IsLocalCurve Jc (ball 0 r \ {0}) f) (hc : ContinuousAt f 0) (h0 : f 0 ∈ W) (hC : 0 ≤ C)
    (hb : ∀ z ∈ ball (0 : ℂ) r \ {0}, ‖fderiv ℝ f z‖ ≤ C * ‖z‖ ^ (-(1 / 4) : ℝ)) : ContDiffAt ℝ ∞ f 0 := by
  obtain ⟨R, hR, -, hdom⟩ := exists_frameDomain hW hs hsq h0
  have hhalf : closedBall (f 0) (R / 2) ⊆ ball (f 0) R := closedBall_subset_ball (by linarith)
  obtain ⟨ρ, hρ, hρR⟩ := Metric.continuousAt_iff.1 hc (R / 2) (half_pos hR)
  set r₁ := min (min r 1) ρ with hr₁
  have hr₁0 : 0 < r₁ := lt_min (lt_min hr one_pos) hρ
  have hO₁ := isOpen_puncturedBall r₁
  have hsub : ball (0 : ℂ) r₁ \ {0} ⊆ ball 0 r \ {0} := fun z hz => ⟨ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz.1, hz.2⟩
  have hloc := hf.mono hsub
  have hmK : MapsTo f (ball 0 r₁ \ {0}) (closedBall (f 0) (R / 2)) := fun z hz => (hρR (lt_of_lt_of_le hz.1 (min_le_right _ _))).le
  obtain ⟨M, hM0, hM⟩ := exists_bound_on_compact (isCompact_closedBall (f 0) (R / 2)) (hdom.contDiffOn_inverse.continuousOn.mono hhalf)
  obtain ⟨B, hB0, hB⟩ := exists_frameQuad_bound hdom (isCompact_closedBall _ _) hhalf
  set v := frameVec Jc (f 0) f with hv
  have hvb : ∀ z ∈ ball (0 : ℂ) r₁ \ {0}, ‖v z‖ ≤ M * C * ‖z‖ ^ (-(1 / 4) : ℝ) := fun z hz => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul (hM _ (hmK hz)) ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (norm_nonneg _) hM0
    rw [norm_one, mul_one]; exact hb z (hsub hz)
  have hpow : ∀ z ∈ ball (0 : ℂ) r₁ \ {0}, (‖z‖ ^ (-(1 / 4) : ℝ)) ^ 2 = ‖z‖ ^ (-(1 / 2) : ℝ) ∧ ‖z‖ ^ (-(1 / 4) : ℝ) ≤ ‖z‖ ^ (-(1 / 2) : ℝ) := fun z hz => by
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz.2
    have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 hz.1).le.trans ((min_le_left _ _).trans (min_le_right _ _))
    refine ⟨?_, Real.rpow_le_rpow_of_exponent_ge hz0 hz1 (by norm_num)⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le]; norm_num
  set A := M * C + B * (M * C) ^ 2 with hA
  have hMC : 0 ≤ M * C := mul_nonneg hM0 hC
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨B', -, hB'⟩ := exists_bound_of_singular hdom.sq₀ (f := v) (r' := r₁ / 2) (r := r₁) (A := A) (a := 1 / 2) (by linarith) (by norm_num) (by norm_num) hA0
    ((hloc.contDiffOn_frameVec hdom hO₁ fun z hz => hhalf (hmK hz)).of_le (by simp))
    (fun z hz => by
      refine (hvb z hz).trans (mul_le_mul ?_ (hpow z hz).2 (by positivity) hA0)
      rw [hA]; linarith [show 0 ≤ B * (M * C) ^ 2 by positivity])
    (fun z hz => by
      rw [hloc.dbar_frameVec hdom hO₁ (fun z hz => hhalf (hmK hz)) hz, norm_smul]
      have h1 := hB _ (hmK hz) (v z)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hvb z hz) 2
      rw [mul_pow, (hpow z hz).1] at h2
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hB0)
      have h4 : 0 ≤ ‖z‖ ^ (-(1 / 2) : ℝ) := by positivity
      refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (h3.trans ?_)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ h4
      rw [hA]; linarith)
  have hsub2 : ball (0 : ℂ) (r₁ / 2) \ {0} ⊆ ball 0 r₁ \ {0} := fun z hz => ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  obtain ⟨y, -, hy, hsm⟩ := exists_curve_extension hdom (isCompact_closedBall _ _) hhalf (half_pos hr₁0) (hloc.mono hsub2) (hmK.mono_left hsub2) hB'
  have hy0 : y = f 0 := tendsto_nhds_unique hy (hc.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hy0, Function.update_eq_self] at hsm
  exact hsm.contDiffAt (ball_mem_nhds 0 (half_pos hr₁0))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **Smoothness at a nodal point.** A map of class `(3, d)` at `x`, `0 < d < 2π`, which is `J̃`-holomorphic near `x` off `x`, is smooth at `x`. -/
theorem contMDiffAt_of_classNear [T2Space Q] {X : NodedSurface} {x : X.S} {a : X.S → ℝ} {u : X.S → Q} {d : ℝ} (hd : 0 < d) (hd2 : d < 2 * Real.pi) (hh : ∀ᶠ y in 𝓝[≠] x, CylHol J.Jtilde X.j a u y)
    (hca : ContinuousAt a x) (hcu : ContinuousAt u x) (ha : X.IsClassNear (F := ℝ) 3 d a x) (hu : X.IsClassNear (F := E) 3 d u x) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ a x ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u x := by
  have hne : Nonempty X.S := ⟨x⟩
  have hπ := Real.pi_pos
  set d' : ℝ := max d (3 * Real.pi / 2) with hd'
  have hd'0 : 0 ≤ d' := hd.le.trans (le_max_left _ _)
  have hcont : ∀ᶠ y in 𝓝 x, ContinuousAt a y ∧ ContinuousAt u y := by
    filter_upwards [eventually_nhdsWithin_iff.1 hh] with y hy
    by_cases h : y = x
    · subst h; exact ⟨hca, hcu⟩
    · exact ⟨(hy h).smooth_a.continuousAt, (hy h).smooth_u.continuousAt⟩
  have hsm : ∀ᶠ y in 𝓝[≠] x, ∀ᶠ z in 𝓝 y, CylHol J.Jtilde X.j a u z := by
    filter_upwards [eventually_eventually_nhdsWithin.2 hh, self_mem_nhdsWithin] with y hy hy'
    rwa [(isOpen_compl_singleton (x := x)).nhdsWithin_eq hy'] at hy
  -- the weight `3π/2` and one more derivative
  obtain ⟨ha4, hu4⟩ := hasNodeRegularity J X x {x} a u 3 d d' le_rfl hd (le_max_left _ _) (max_lt hd2 (by linarith)) rfl self_mem_nhdsWithin hcont
    (hsm.mono fun y hy => ⟨isHlocNear_of_contMDiffAt le_rfl (hy.mono fun z hz => hz.smooth_a), isHlocNear_of_contMDiffAt le_rfl (hy.mono fun z hz => hz.smooth_u)⟩)
    (fun φ hφ c f _ => by
      obtain ⟨s, hs⟩ := hφ.exists_polar_mem hh
      refine (EndSystem.EndBundle.end_zero (E := ℝ) hd'0).congr (s₁ := s) fun p hp => ?_
      have h0 : crForm {x} J.Jtilde a u (X.polar φ p) = 0 := by
        by_cases h : X.polar φ p ∈ ({x} : Set X.S)
        · exact crForm_of_mem h
        · rw [crForm, if_neg h]
          ext1 v
          have h1 := (hs p hp).2.holo v
          have h2 := J.toCylJ.sq (u (X.polar φ p)) (tmapM (E := E) a u (X.polar φ p) v)
          change (1 / 2 : ℝ) • (tmapM (E := E) a u (X.polar φ p) v + J.Jtilde (u (X.polar φ p)) (tmapM (E := E) a u (X.polar φ p) (X.j.J (X.polar φ p) v))) = 0
          rw [h1]
          have h3 : J.Jtilde (u (X.polar φ p)) (J.Jtilde (u (X.polar φ p)) (tmapM (E := E) a u (X.polar φ p) v)) = -tmapM (E := E) a u (X.polar φ p) v := h2
          rw [h3, add_neg_cancel, smul_zero]
      rw [h0]
      exact (map_zero _).symm)
    ⟨ha, hu⟩
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  have hx : φ.symm 0 = x := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
  have ht0 : (0 : ℂ) ∈ φ.target := hφ.2.1 ▸ φ.map_source hφ.1
  have ht : ContinuousAt φ.symm 0 := φ.continuousAt_symm ht0
  set F : ℂ → ℝ × E := fun z => (a (φ.symm z), extChartAt 𝓘(ℝ, E) (u x) (u (φ.symm z))) with hF
  have hsrc : ∀ᶠ y in 𝓝 x, u y ∈ (chartAt E (u x)).source := hcu.eventually ((chartAt E (u x)).open_source.mem_nhds (mem_chart_source E (u x)))
  -- the class of `F`
  have hcl : P1WiEnd 4 d' fun p => F (expPolar p) - F 0 := by
    have h1 : EndClass 4 d' (fun p => a (X.polar φ p)) (a x) := ha4.read hd'0 (hcont.mono fun _ h => h.1) hφ
    have h2 : X.IsClassNear (F := E) 4 d' (fun y => extChartAt 𝓘(ℝ, E) (u x) (u y)) x := by
      obtain ⟨φ, s₀, h1, -, h3⟩ := hu4
      exact ⟨φ, s₀, h1, fun p _ => by simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, mem_univ], fun ℓ => by
        simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using h3 ℓ⟩
    have hc : ∀ᶠ y in 𝓝 x, ContinuousAt (fun y => extChartAt 𝓘(ℝ, E) (u x) (u y)) y := by
      filter_upwards [hcont, hsrc] with y hy hy'
      exact ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E) (u x)) (continuousAt_extChartAt' (by rwa [extChartAt_source])) hy.2
    have h3 := h2.read hd'0 hc hφ
    refine ((P1WiEnd.clm h1 (ContinuousLinearMap.inl ℝ ℝ E)).add (P1WiEnd.clm h3 (ContinuousLinearMap.inr ℝ ℝ E))).congr (s₁ := 0) fun p _ => ?_
    rw [hF]; simp only [hx]
    refine Prod.ext ?_ ?_
    · change _ + (0 : ℝ) = _; rw [add_zero]; rfl
    · change (0 : E) + _ = _; rw [zero_add]; rfl
  -- the punctured disc
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ φ.target ∧ (z ≠ 0 → CylHol J.Jtilde X.j a u (φ.symm z)) ∧ u (φ.symm z) ∈ (chartAt E (u x)).source := by
    have h1 := ht.tendsto.eventually (show ∀ᶠ y in 𝓝 (φ.symm 0), (y ≠ x → CylHol J.Jtilde X.j a u y) ∧ u y ∈ (chartAt E (u x)).source by
      rw [hx]; exact (eventually_nhdsWithin_iff.1 hh).and hsrc)
    filter_upwards [φ.open_target.mem_nhds ht0, h1] with z hz hz'
    refine ⟨hz, fun h0 => hz'.1 fun h => h0 ?_, hz'.2⟩
    rw [← φ.right_inv hz, h, hφ.2.1]
  obtain ⟨r, hr, hrz⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hφ' : HolChart X.j φ := ⟨hφ.holChart.smooth, hφ.holChart.smooth_symm, hφ.holChart.holo⟩
  have hloc : IsLocalCurve (fun w : ℝ × E => cylChart J.Jtilde (u x) w.2) (ball 0 r \ {0}) F :=
    CylHol.isLocalCurve hφ' (fun z hz => (hrz z hz.1).1) (fun z hz => (hrz z hz.1).2.1 hz.2) fun z hz => (hrz z hz.1).2.2
  obtain ⟨C, r', hC, hr', hb⟩ := exists_fderiv_le_of_end (le_max_right _ _) hr hloc.smooth hcl
  have hW : IsOpen ((univ : Set ℝ) ×ˢ (extChartAt 𝓘(ℝ, E) (u x)).target) := isOpen_univ.prod (isOpen_extChartAt_target _)
  have hF0 : ContinuousAt F 0 := by
    have h1 : ContinuousAt (fun z => a (φ.symm z)) 0 := ContinuousAt.comp (g := a) (by rw [hx]; exact hca) ht
    have h2 : ContinuousAt (fun z => u (φ.symm z)) 0 := ContinuousAt.comp (g := u) (by rw [hx]; exact hcu) ht
    exact h1.prodMk (ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E) (u x)) (by rw [hx]; exact continuousAt_extChartAt _) h2)
  have key : ContDiffAt ℝ ∞ F 0 := contDiffAt_of_isLocalCurve hW ((J.toCylJ.smooth (u x)).comp contDiffOn_snd fun w hw => hw.2) (fun w hw v => cylChart_sq J.toCylJ.sq hw.2 v) (lt_min hr hr')
    (hloc.mono fun z hz => ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩) hF0 ⟨mem_univ _, by rw [hF]; simp only [hx]; exact mem_extChartAt_target _⟩ hC
    fun z hz => hb z ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
  -- back to the surface
  have hφx : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ φ x := hφ.smooth x hφ.1
  have k1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × E) ∞ (fun y => F (φ y)) x := (contMDiffAt_iff_contDiffAt.2 (by rw [hφ.2.1]; exact key)).comp x hφx
  have hφs : ∀ᶠ y in 𝓝 x, y ∈ φ.source := φ.open_source.mem_nhds hφ.1
  constructor
  · refine ((contDiff_fst.contMDiff.contMDiffAt).comp x k1).congr_of_eventuallyEq (hφs.mono fun y hy => ?_)
    change a y = a (φ.symm (φ y)); rw [φ.left_inv hy]
  · have k2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun y => (F (φ y)).2) x := (contDiff_snd.contMDiff.contMDiffAt).comp x k1
    have hFx : (F (φ x)).2 = extChartAt 𝓘(ℝ, E) (u x) (u x) := by rw [hφ.2.1, hF]; simp only [hx]
    have k3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) (u x)).symm (F (φ x)).2 := by
      rw [hFx]; exact (contMDiffOn_extChartAt_symm (u x)).contMDiffAt (extChartAt_target_mem_nhds _)
    refine (k3.comp x k2).congr_of_eventuallyEq ?_
    filter_upwards [hφs, hsrc] with y hy hy'
    change u y = (extChartAt 𝓘(ℝ, E) (u x)).symm (extChartAt 𝓘(ℝ, E) (u x) (u (φ.symm (φ y))))
    rw [φ.left_inv hy, (extChartAt 𝓘(ℝ, E) (u x)).left_inv (by rwa [extChartAt_source])]

/-- **The equation holds at the centre**, by continuity. -/
theorem cylHol_of_punctured [T2Space Q] [CompactSpace Q] {X : NodedSurface} {x : X.S} {a : X.S → ℝ} {u : X.S → Q} (hh : ∀ᶠ y in 𝓝[≠] x, CylHol J.Jtilde X.j a u y) (ha : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ a x)
    (hu : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u x) : CylHol J.Jtilde X.j a u x := by
  have hne : Nonempty X.S := ⟨x⟩
  obtain ⟨N, Φ, hΦ⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  obtain ⟨A, hA, hAJ⟩ := exists_contDiff_extension_cyl hΦ (A := J.Jtilde) J.toCylJ.smooth
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  have hφ' : HolChart X.j φ := ⟨hφ.holChart.smooth, hφ.holChart.smooth_symm, hφ.holChart.holo⟩
  have hx : φ.symm 0 = x := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
  have ht0 : (0 : ℂ) ∈ φ.target := hφ.2.1 ▸ φ.map_source hφ.1
  have ht : ContinuousAt φ.symm 0 := φ.continuousAt_symm ht0
  let T : X.S → E2 →L[ℝ] Tgt N := fun y => (idProd (dEmb E Φ (u y))).comp (tmapM (E := E) a u y)
  have hT : ∀ y v, T y v = ((tmapM (E := E) a u y v).1, dEmb E Φ (u y) (tmapM (E := E) a u y v).2) := fun y v => idProd_apply _ _
  set g : ℂ → Tgt N := fun z => (a (φ.symm z), Φ (u (φ.symm z))) with hg
  have key : ∀ z ∈ φ.target, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ a (φ.symm z) → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u (φ.symm z) → ContDiffAt ℝ ∞ g z ∧ ∀ w, fderiv ℝ g z w = T (φ.symm z) (dci φ (φ.symm z) w) := fun z hz ha hu => by
    have h0 := hφ'.smooth_symm z hz
    have hdc : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z (dci φ (φ.symm z)) := by
      rw [dci, φ.right_inv hz]
      exact (h0.mdifferentiableAt (by simp)).hasMFDerivAt
    have h1 := ha.comp z h0
    have h2 := (hΦ.contMDiff.contMDiffAt.comp (φ.symm z) hu).comp z h0
    refine ⟨(contMDiffAt_iff_contDiffAt.1 h1).prodMk (contMDiffAt_iff_contDiffAt.1 h2), fun w => ?_⟩
    have h3 := ((ha.mdifferentiableAt (by simp)).hasMFDerivAt.comp z hdc).hasFDerivAt
    have h4 := (((hΦ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp (φ.symm z) (hu.mdifferentiableAt (by simp)).hasMFDerivAt).comp z hdc).hasFDerivAt
    have h5 := h3.prodMk h4
    have h6 : fderiv ℝ g z = _ := h5.fderiv
    rw [h6, hT]; rfl
  have h0 := key 0 ht0 (by rw [hx]; exact ha) (by rw [hx]; exact hu)
  -- the equation as a closed condition
  have hcl : ∀ w : ℂ, fderiv ℝ g 0 (Complex.I * w) = A (g 0).2 (fderiv ℝ g 0 w) := fun w => by
    have hc : ContinuousAt (fderiv ℝ g) 0 := h0.1.continuousAt_fderiv (by simp)
    have h1 : Tendsto (fun z => fderiv ℝ g z (Complex.I * w)) (𝓝[≠] 0) (𝓝 (fderiv ℝ g 0 (Complex.I * w))) := (hc.clm_apply continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun z => A (g z).2 (fderiv ℝ g z w)) (𝓝[≠] 0) (𝓝 (A (g 0).2 (fderiv ℝ g 0 w))) :=
      ((ContinuousAt.comp (f := fun z => (g z).2) (g := A) hA.continuous.continuousAt h0.1.continuousAt.snd).clm_apply (hc.clm_apply continuousAt_const)).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), φ.symm z ≠ x → CylHol J.Jtilde X.j a u (φ.symm z) := ht.tendsto.eventually (by rw [hx]; exact eventually_nhdsWithin_iff.1 hh)
    filter_upwards [nhdsWithin_le_nhds (φ.open_target.mem_nhds ht0), h3.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz' hz0
    have h4 := hz' fun h => hz0 (by rw [mem_singleton_iff, ← φ.right_inv hz, h, hφ.2.1])
    have h5 := (key z hz h4.smooth_a h4.smooth_u).2
    rw [h5, h5, hφ'.dci_I (φ.map_target hz)]
    rw [hT, hT, h4.holo]
    exact (hAJ _ _ _).symm
  refine ⟨ha, hu, fun v => ?_⟩
  have h6 := hcl (dc φ x v)
  have h7 : ∀ w, fderiv ℝ g 0 w = T x (dci φ x w) := fun w => by rw [h0.2, hx]
  rw [h7, h7, hφ'.dci_I hφ.1, SmoothChart.dci_dc hφ'.smoothChart hφ.1] at h6
  have h8 : A (g 0).2 (T x v) = ((J.Jtilde (u x) (tmapM (E := E) a u x v)).1, dEmb E Φ (u x) (J.Jtilde (u x) (tmapM (E := E) a u x v)).2) := by
    have e : (g 0).2 = Φ (u x) := by rw [hg]; simp only [hx]
    rw [e, hT]; exact hAJ _ _ _
  rw [h8, hT] at h6
  obtain ⟨h9, h10⟩ := Prod.ext_iff.1 h6
  exact Prod.ext h9 (hΦ.injective_mfderiv _ h10)

end SFT
