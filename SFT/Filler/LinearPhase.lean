import SFT.Filler.PhaseLoops
import SFT.Filler.ScImplicit

/-!
# The linear phase condition

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Definition 3.43, with a linear condition for the phase.  `γ₀` is an embedded smooth loop in
`ℝᴺ`, `k ≠ 0`.  The phase of a loop `w = γ₀(k · + m) + e`, `e` small, is here the number `m + d` with

  `∮ ⟨w(t) - γ₀(kt + m + d), γ₀'(kt + m + d)⟩ dt = 0`.

* `phL μ d e = ρ(d) ∮ ⟨e(t), γ₀'(kt + μ + d)⟩ dt`; `contDiff_phL`: it is smooth in `(μ, d, e)`, `e ∈ C⁰(S¹, ℝᴺ)`.
* **`phL_eq_iff`**: for `|d| < η` the condition above is `phL m d e = d`; so `d` is the fixed point of a contraction.
* `PhaseRadius ε`: a radius for which all estimates hold; **`exists_phaseRadius`**.
* **`linPhase μ e`**: the solution `d`; `linPhase_spec`, `linPhase_unique`; **`linPhase_congr`**: `m + d ∈ S¹` depends only on `w`.
* **`isScSmooth_linPhase`**: `linPhase` of sc-smooth `μ`, `e` is sc-smooth.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff RealInnerProductSpace NNReal
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT.Filler

variable {N : ℕ}

/-! ## 1. The pairing of two loops -/

section Pair

/-- `∮ ⟨e, f⟩ dt`. -/
def pairE (f e : C(S1, RN N)) : ℝ := ∫ t : ℝ in (0 : ℝ)..1, ⟪e (t : S1), f (t : S1)⟫

lemma continuous_inner_loop (f e : C(S1, RN N)) : Continuous fun t : ℝ => ⟪e (t : S1), f (t : S1)⟫ :=
  (e.continuous.comp continuous_coeCircle).inner (f.continuous.comp continuous_coeCircle)

lemma pairE_add_left (f f' e : C(S1, RN N)) : pairE (f + f') e = pairE f e + pairE f' e := by
  rw [pairE, pairE, pairE, ← intervalIntegral.integral_add ((continuous_inner_loop f e).intervalIntegrable _ _)
    ((continuous_inner_loop f' e).intervalIntegrable _ _)]
  simp only [ContinuousMap.add_apply, inner_add_right]

lemma pairE_add_right (f e e' : C(S1, RN N)) : pairE f (e + e') = pairE f e + pairE f e' := by
  rw [pairE, pairE, pairE, ← intervalIntegral.integral_add ((continuous_inner_loop f e).intervalIntegrable _ _)
    ((continuous_inner_loop f e').intervalIntegrable _ _)]
  simp only [ContinuousMap.add_apply, inner_add_left]

lemma pairE_smul_left (c : ℝ) (f e : C(S1, RN N)) : pairE (c • f) e = c * pairE f e := by
  rw [pairE, pairE, ← intervalIntegral.integral_const_mul]
  simp only [ContinuousMap.smul_apply, real_inner_smul_right]

lemma pairE_smul_right (c : ℝ) (f e : C(S1, RN N)) : pairE f (c • e) = c * pairE f e := by
  rw [pairE, pairE, ← intervalIntegral.integral_const_mul]
  simp only [ContinuousMap.smul_apply, real_inner_smul_left]

lemma abs_pairE_le (f e : C(S1, RN N)) : |pairE f e| ≤ ‖f‖ * ‖e‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := ‖f‖ * ‖e‖)
    (f := fun t : ℝ => ⟪e (t : S1), f (t : S1)⟫) fun t _ => (norm_inner_le_norm _ _).trans (by
      rw [mul_comm]; exact mul_le_mul (f.norm_coe_le_norm _) (e.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h
  exact h

lemma isBoundedBilinearMap_pairE : IsBoundedBilinearMap ℝ fun p : C(S1, RN N) × C(S1, RN N) => pairE p.1 p.2 where
  add_left := pairE_add_left
  smul_left := pairE_smul_left
  add_right := pairE_add_right
  smul_right c f e := pairE_smul_right c f e
  bound := ⟨1, one_pos, fun f e => by rw [Real.norm_eq_abs, one_mul]; exact abs_pairE_le f e⟩

end Pair

/-! ## 2. The function `phL` -/

section Phase

variable {γ : C(S1, RN N)} (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (B : PhaseNorm γ) (k : ℤ)

/-- `γ₀'` as a loop. -/
def velLoop : C(S1, RN N) :=
  ⟨(show Function.Periodic (loopVel γ) 1 from loopVel_add_one γ).lift, continuous_of_comp_coeCircle (by
    simpa only [Function.Periodic.lift_coe] using (contDiff_loopVel hγ).continuous)⟩

@[simp] lemma velLoop_coe (u : ℝ) : velLoop hγ (u : S1) = loopVel γ u :=
  (show Function.Periodic (loopVel γ) 1 from loopVel_add_one γ).lift_coe u

/-- `ρ(d) γ₀'(k · + μ + d)`. -/
def phG (w : ℝ × ℝ) : C(S1, RN N) := B.ρ w.2 • coveredLoop (velLoop hγ) k ((w.1 + w.2 : ℝ) : S1)

lemma contDiff_phG : ContDiff ℝ ∞ (phG hγ B k) :=
  (B.smooth.comp contDiff_snd).smul ((contDiff_coveredLoop (γ := velLoop hγ) (by
    simpa only [velLoop_coe] using contDiff_loopVel hγ) k).comp (contDiff_fst.add contDiff_snd))

/-- **`phL μ d e = ρ(d) ∮ ⟨e(t), γ₀'(kt + μ + d)⟩ dt`.** -/
def phL (μ d : ℝ) (e : C(S1, RN N)) : ℝ := pairE (phG hγ B k (μ, d)) e

/-- `phL` is smooth. -/
theorem contDiff_phL : ContDiff ℝ ∞ fun w : (ℝ × ℝ) × C(S1, RN N) => phL hγ B k w.1.1 w.1.2 w.2 :=
  isBoundedBilinearMap_pairE.contDiff.comp (((contDiff_phG hγ B k).comp contDiff_fst).prodMk contDiff_snd)

lemma phL_eq (μ d : ℝ) (e : C(S1, RN N)) :
    phL hγ B k μ d e = B.ρ d * pairE (coveredLoop (velLoop hγ) k ((μ + d : ℝ) : S1)) e := pairE_smul_left _ _ _

lemma phL_zero (μ d : ℝ) : phL hγ B k μ d 0 = 0 := by simp [phL, pairE]

lemma phL_congr {μ μ' : ℝ} (h : (μ' : S1) = (μ : S1)) (d : ℝ) (e : C(S1, RN N)) : phL hγ B k μ' d e = phL hγ B k μ d e := by
  rw [phL_eq, phL_eq, AddCircle.coe_add, AddCircle.coe_add, h]

/-- `phL` for a rotated loop. -/
lemma phL_rot {μ μ' : ℝ} {θ : S1} (h : (μ' : S1) = (μ : S1) + k • θ) {e e' : C(S1, RN N)} (he : ∀ t, e' t = e (t + θ)) (d : ℝ) :
    phL hγ B k μ' d e' = phL hγ B k μ d e := by
  rw [phL_eq, phL_eq]
  congr 1
  refine Eq.trans (intervalIntegral.integral_congr fun t _ => ?_)
    (integral_circle_shift (fun u => ⟪e u, coveredLoop (velLoop hγ) k ((μ + d : ℝ) : S1) u⟫) θ)
  simp only [he, coveredLoop_apply]
  congr 2
  rw [AddCircle.coe_add, AddCircle.coe_add, h, smul_add]; abel

/-- `∮ ⟨γ₀(kt + μ) - γ₀(kt + μ + d), γ₀'(kt + μ + d)⟩ dt = -d · velG(d)`. -/
lemma pairE_loops {k : ℤ} (hk : k ≠ 0) (μ d : ℝ) : pairE (coveredLoop (velLoop hγ) k ((μ + d : ℝ) : S1))
    (coveredLoop γ k (μ : S1) - coveredLoop γ k ((μ + d : ℝ) : S1)) = -d * velG γ d := by
  have h1 : ∫ t in Ioc (0 : ℝ) 1, ⟪velAverage γ (k * t + μ) d, loopVel γ (k * t + μ + d)⟫ = velG γ d := by
    rw [velG, intervalIntegral.integral_of_le zero_le_one]
    exact integral_covered (f := fun u => ⟪velAverage γ u d, loopVel γ (u + d)⟫)
      ((((contDiff_velAverage hγ).continuous.comp (Continuous.prodMk_left d))).inner
        ((contDiff_loopVel hγ).continuous.comp (continuous_id.add continuous_const)))
      (fun u => by simp only [velAverage_add_one, add_right_comm u 1 d, loopVel_add_one]) hk _
  rw [pairE, intervalIntegral.integral_of_le zero_le_one, ← h1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  have e1 : (coveredLoop γ k (μ : S1) - coveredLoop γ k ((μ + d : ℝ) : S1)) (t : S1) = -(d • velAverage γ (k * t + μ) d) := by
    rw [ContinuousMap.sub_apply, coveredLoop_apply, coveredLoop_apply, ← loop_shift_sub hγ, neg_sub]
  have e2 : coveredLoop (velLoop hγ) k ((μ + d : ℝ) : S1) (t : S1) = loopVel γ (k * t + μ + d) := by
    rw [coveredLoop_apply, ← coe_mul_add, velLoop_coe, add_assoc]
  rw [e1, e2, inner_neg_left, real_inner_smul_left, neg_mul]

/-- **The fixed point equation is the linear condition.** -/
theorem phL_eq_iff {k : ℤ} (hk : k ≠ 0) {μ d : ℝ} (hd : |d| < B.η) (e : C(S1, RN N)) : phL hγ B k μ d e = d ↔
    pairE (coveredLoop (velLoop hγ) k ((μ + d : ℝ) : S1))
      (coveredLoop γ k (μ : S1) - coveredLoop γ k ((μ + d : ℝ) : S1) + e) = 0 := by
  have h := B.eq d hd
  have h0 : B.ρ d ≠ 0 := fun h' => by rw [h', zero_mul] at h; exact zero_ne_one h
  rw [phL_eq, pairE_add_right, pairE_loops hγ hk]
  constructor
  · intro h1
    refine (mul_right_inj' h0).1 ?_
    rw [mul_add, h1, mul_zero]
    linear_combination -d * h
  · intro h1
    have h2 := congrArg (B.ρ d * ·) h1
    simp only [mul_add, mul_zero] at h2
    linear_combination h2 + d * h

/-! ## 3. The estimates -/

/-- **A radius for the linear condition.** -/
structure PhaseRadius (ε : ℝ) : Prop where
  pos : 0 < ε
  lip : ∀ (μ : ℝ) (e : C(S1, RN N)), ‖e‖ < ε / 2 → ∀ d d', |d| ≤ B.η → |d'| ≤ B.η →
    |phL hγ B k μ d e - phL hγ B k μ d' e| ≤ 1 / 2 * |d - d'|
  bound : ∀ (μ : ℝ) (e : C(S1, RN N)), ‖e‖ < ε / 2 → ∀ d, |d| ≤ B.η → |phL hγ B k μ d e| < B.η / 2
  close : ∀ μ μ' : ℝ, ‖coveredLoop γ k (μ : S1) - coveredLoop γ k (μ' : S1)‖ < ε → ∃ (n : ℤ) (s : ℝ), μ' = μ + s + n ∧ |s| < B.η / 2

variable {hγ B k} in
theorem PhaseRadius.mono {ε ε' : ℝ} (h : PhaseRadius hγ B k ε) (h0 : 0 < ε') (h1 : ε' ≤ ε) : PhaseRadius hγ B k ε' where
  pos := h0
  lip μ e he := h.lip μ e (he.trans_le (by linarith))
  bound μ e he := h.bound μ e (he.trans_le (by linarith))
  close μ μ' he := h.close μ μ' (he.trans_le h1)

/-- `|phL μ d e| ≤ C |e|` and `|phL μ d e - phL μ d' e| ≤ C |e| |d - d'|`. -/
theorem exists_phL_bound : ∃ C, 0 < C ∧ ∀ (μ : ℝ) (e : C(S1, RN N)) (d d' : ℝ), |d| ≤ B.η → |d'| ≤ B.η →
    |phL hγ B k μ d e - phL hγ B k μ d' e| ≤ C * ‖e‖ * |d - d'| ∧ |phL hγ B k μ d e| ≤ C * ‖e‖ := by
  set K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-B.η) B.η with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKv : Convex ℝ K := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨L, hL⟩ := ((contDiff_phG hγ B k).contDiffOn (s := K)).exists_lipschitzOnWith (by simp) hKv hKc
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (contDiff_phG hγ B k).continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) ⟨⟨le_rfl, zero_le_one⟩, by constructor <;> linarith [B.η_pos]⟩)
  refine ⟨L + M + 1, by positivity, fun μ e d d' hd hd' => ?_⟩
  have hf : ((Int.fract μ : ℝ) : S1) = (μ : S1) := by
    rw [Int.fract, AddCircle.coe_sub, sub_eq_self]
    exact (AddCircle.coe_eq_zero_iff 1).2 ⟨⌊μ⌋, by simp⟩
  rw [← phL_congr hγ B k hf d, ← phL_congr hγ B k hf d']
  have m1 : (Int.fract μ, d) ∈ K := ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hd⟩
  have m2 : (Int.fract μ, d') ∈ K := ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hd'⟩
  constructor
  · have e1 : phL hγ B k (Int.fract μ) d e - phL hγ B k (Int.fract μ) d' e =
        pairE (phG hγ B k (Int.fract μ, d) + (-1 : ℝ) • phG hγ B k (Int.fract μ, d')) e := by
      rw [pairE_add_left, pairE_smul_left, phL, phL]; ring
    have e2 : dist (Int.fract μ, d) (Int.fract μ, d') = |d - d'| := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_eq_right (abs_nonneg _)
    rw [e1, neg_one_smul, ← sub_eq_add_neg]
    refine (abs_pairE_le _ _).trans ?_
    rw [← dist_eq_norm]
    have h3 := hL.dist_le_mul _ m1 _ m2
    rw [e2] at h3
    calc _ ≤ (L * |d - d'|) * ‖e‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ = L * ‖e‖ * |d - d'| := by ring
      _ ≤ _ := by gcongr; linarith
  · refine (abs_pairE_le _ _).trans (mul_le_mul_of_nonneg_right ((hM _ m1).trans ?_) (norm_nonneg _))
    have := L.2; linarith [NNReal.coe_nonneg L]

/-- Points of the loop which are close have close parameters. -/
lemma exists_close (hi : Function.Injective γ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ c, 0 < c ∧ ∀ u v : S1, ‖γ u - γ v‖ < c → ‖v - u‖ < σ := by
  have hK : IsCompact {p : S1 × S1 | σ ≤ ‖p.2 - p.1‖} :=
    (isClosed_le continuous_const (by fun_prop)).isCompact
  rcases eq_empty_or_nonempty {p : S1 × S1 | σ ≤ ‖p.2 - p.1‖} with h | h
  · refine ⟨1, one_pos, fun u v _ => ?_⟩
    by_contra h'
    exact (h ▸ (not_lt.1 h' : (u, v) ∈ {p : S1 × S1 | σ ≤ ‖p.2 - p.1‖}) : (u, v) ∈ (∅ : Set (S1 × S1)))
  · obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn h (f := fun p : S1 × S1 => ‖γ p.1 - γ p.2‖) (by fun_prop)
    refine ⟨‖γ p.1 - γ p.2‖, norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_), fun u v huv => ?_⟩
    · have hp' : σ ≤ ‖p.2 - p.1‖ := hp
      rw [hi e, sub_self, norm_zero] at hp'; linarith
    · by_contra h'
      have h2 : ‖γ p.1 - γ p.2‖ ≤ ‖γ u - γ v‖ := isMinOn_iff.1 hmin (u, v) (not_lt.1 h')
      exact absurd h2 (not_le.2 huv)

/-- **There is a radius**, below any given one. -/
theorem exists_phaseRadius (hi : Function.Injective γ) {ε₀ : ℝ} (h0 : 0 < ε₀) : ∃ ε, ε ≤ ε₀ ∧ PhaseRadius hγ B k ε := by
  obtain ⟨C, hC, h⟩ := exists_phL_bound hγ B k
  have hη := B.η_pos
  obtain ⟨c, hc, hcl⟩ := exists_close hi (half_pos hη)
  set ε := min ε₀ (min c (min (1 / C) (B.η / C))) with hε
  have h1 : ε ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : ε ≤ 1 / C := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : ε ≤ B.η / C := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ hC] at h2 h3
  have h4 : 0 < ε := lt_min h0 (lt_min hc (lt_min (by positivity) (by positivity)))
  refine ⟨ε, min_le_left _ _, h4, fun μ e he d d' hd hd' => ?_, fun μ e he d hd => ?_, fun μ μ' hm => ?_⟩
  · refine (h μ e d d' hd hd').1.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    nlinarith
  · refine (h μ e d d hd hd).2.trans_lt ?_
    nlinarith
  · have h5 : ‖γ (μ : S1) - γ (μ' : S1)‖ < c := by
      have := ((coveredLoop γ k (μ : S1) - coveredLoop γ k (μ' : S1)).norm_coe_le_norm 0).trans_lt (hm.trans_le h1)
      simpa using this
    have h6 := hcl _ _ h5
    rw [← AddCircle.coe_sub, AddCircle.norm_eq] at h6
    refine ⟨round (μ' - μ), μ' - μ - round (μ' - μ), by ring, ?_⟩
    simpa using h6

lemma continuous_phL (μ : ℝ) (e : C(S1, RN N)) : Continuous fun d : ℝ => phL hγ B k μ d e := by
  have h1 : Continuous fun d : ℝ => phG hγ B k (μ, d) := (contDiff_phG hγ B k).continuous.comp (Continuous.prodMk_right μ)
  have h2 : Continuous fun f : C(S1, RN N) => pairE f e := (isBoundedBilinearMap_pairE.isBoundedLinearMap_left e).continuous
  exact h2.comp h1

attribute [local irreducible] phL

/-! ## 4. The phase -/

/-- **The phase shift** `d` of the linear condition. -/
def linPhase (μ : ℝ) (e : C(S1, RN N)) : ℝ :=
  open Classical in if h : ∃ d, |d| < B.η ∧ phL hγ B k μ d e = d then h.choose else 0

variable {hγ B k} {ε : ℝ} (hε : PhaseRadius hγ B k ε)

include hε in
theorem linPhase_unique {μ : ℝ} {e : C(S1, RN N)} (he : ‖e‖ < ε / 2) {d : ℝ} (hd : |d| < B.η) (h : phL hγ B k μ d e = d) :
    linPhase hγ B k μ e = d := by
  have hx : ∃ d, |d| < B.η ∧ phL hγ B k μ d e = d := ⟨d, hd, h⟩
  rw [linPhase, dif_pos hx]
  obtain ⟨h1, h2⟩ := hx.choose_spec
  have h3 := hε.lip μ e he _ _ h1.le hd.le
  rw [h2, h] at h3
  exact sub_eq_zero.1 (abs_eq_zero.1 (by linarith [abs_nonneg (hx.choose - d)]))

include hε in
/-- **Existence**: `|d| < η/2` and `phL μ d e = d`. -/
theorem linPhase_spec {μ : ℝ} {e : C(S1, RN N)} (he : ‖e‖ < ε / 2) :
    |linPhase hγ B k μ e| < B.η / 2 ∧ phL hγ B k μ (linPhase hγ B k μ e) e = linPhase hγ B k μ e := by
  have hη := B.η_pos
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ d, F d = phL hγ B k μ d e := ⟨_, fun _ => rfl⟩
  have hc : Continuous fun d => d - F d := by
    refine continuous_id.sub ?_
    rw [show F = fun d => phL hγ B k μ d e from funext hF]
    exact continuous_phL hγ B k μ e
  have b1 := abs_lt.1 (hε.bound μ e he (-B.η) (by rw [abs_neg, abs_of_pos hη]))
  have b2 := abs_lt.1 (hε.bound μ e he B.η (by rw [abs_of_pos hη]))
  rw [← hF] at b1 b2
  obtain ⟨d, hd, h⟩ := intermediate_value_Icc (by linarith : -B.η ≤ B.η) hc.continuousOn
    (show (0 : ℝ) ∈ Icc (-B.η - F (-B.η)) (B.η - F B.η) from ⟨by linarith, by linarith⟩)
  have h0 : F d = d := by simp only at h; linarith
  have h1 : phL hγ B k μ d e = d := (hF d).symm.trans h0
  have h2 : |d| < B.η / 2 := by have := hε.bound μ e he d (abs_le.2 hd); rwa [h1] at this
  rw [linPhase_unique hε he (h2.trans (half_lt_self hη)) h1]
  exact ⟨h2, h1⟩

include hε in
@[simp] lemma linPhase_zero (μ : ℝ) : linPhase hγ B k μ 0 = 0 :=
  linPhase_unique hε (by rw [norm_zero]; exact half_pos hε.pos) (by rw [abs_zero]; exact B.η_pos) (phL_zero hγ B k μ 0)

lemma linPhase_rot {μ μ' : ℝ} {θ : S1} (h : (μ' : S1) = (μ : S1) + k • θ) {e e' : C(S1, RN N)} (he : ∀ t, e' t = e (t + θ)) :
    linPhase hγ B k μ' e' = linPhase hγ B k μ e := by
  have h1 : (fun d => phL hγ B k μ' d e') = fun d => phL hγ B k μ d e := funext fun d => phL_rot hγ B k h he d
  have key : ∀ F G : ℝ → ℝ, F = G → (open Classical in if h : ∃ d, |d| < B.η ∧ F d = d then h.choose else 0) =
      (open Classical in if h : ∃ d, |d| < B.η ∧ G d = d then h.choose else 0) := by rintro F _ rfl; rfl
  exact key _ _ h1

include hε in
/-- **The phase depends only on the loop** `γ₀(k · + μ) + e`. -/
theorem linPhase_congr (hk : k ≠ 0) {μ μ' : ℝ} {e e' : C(S1, RN N)} (he : ‖e‖ < ε / 2) (he' : ‖e'‖ < ε / 2)
    (h : coveredLoop γ k (μ : S1) + e = coveredLoop γ k (μ' : S1) + e') :
    ((μ' + linPhase hγ B k μ' e' : ℝ) : S1) = ((μ + linPhase hγ B k μ e : ℝ) : S1) := by
  have h1 : coveredLoop γ k (μ : S1) - coveredLoop γ k (μ' : S1) = e' - e := by rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
  obtain ⟨n, s, hs, hs'⟩ := hε.close μ μ' (by rw [h1]; exact (norm_sub_le _ _).trans_lt (by linarith))
  obtain ⟨b1, b2⟩ := linPhase_spec hε (μ := μ') he'
  set d' := linPhase hγ B k μ' e' with hd'
  have hη := B.η_pos
  have hn : ((n : ℝ) : S1) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨n, by simp⟩
  have e1 : ((μ' + d' : ℝ) : S1) = ((μ + (s + d') : ℝ) : S1) := by
    rw [hs, show μ + s + n + d' = μ + (s + d') + n by ring]
    exact (AddCircle.coe_add 1 _ _).trans ((congrArg _ hn).trans (add_zero _))
  have b3 : |s + d'| < B.η := (abs_add_le _ _).trans_lt (by linarith)
  have b4 : phL hγ B k μ (s + d') e = s + d' := by
    refine (phL_eq_iff hγ B hk b3 e).2 ?_
    have b5 := (phL_eq_iff hγ B hk (b1.trans (half_lt_self hη)) e').1 b2
    rw [← e1, sub_add_eq_add_sub, h, ← sub_add_eq_add_sub]
    exact b5
  rw [linPhase_unique hε he b3 b4, e1]

/-! ## 5. Sc-smoothness -/

variable {ι : Type} [Fintype ι]

include hε in
/-- **`linPhase` of sc-smooth data is sc-smooth.** -/
theorem isScSmooth_linPhase {E : ScBanach} {U : Set (E 0)} (hU : IsOpen U) {μ : E 0 → ℝ} {x : E 0 → (vecSc ι loopSc) 0}
    (T : (ι → ℝ) →L[ℝ] RN N) (hμ : IsScSmooth (E := E) (F := ScBanach.const ℝ) U μ)
    (hx : IsScSmooth (E := E) (F := vecSc ι loopSc) U x)
    (hs : ∀ y ∈ U, ‖T.compLeftContinuous ℝ S1 (loopBundle ι (x y))‖ < ε / 2) :
    IsScSmooth (E := E) (F := ScBanach.const ℝ) U
      fun y => linPhase hγ B k (μ y) (T.compLeftContinuous ℝ S1 (loopBundle ι (x y))) := by
  have hη := B.η_pos
  refine isScSmooth_fixedPoint (η := B.η)
    (Λ := fun z : E 0 × ℝ => phL hγ B k (μ z.1) z.2 (T.compLeftContinuous ℝ S1 (loopBundle ι (x z.1))))
    ⟨fun y hy t t' ht ht' => hε.lip _ _ (hs y hy) _ _ ht.le ht'.le, fun y hy => (linPhase_spec hε (hs y hy)).1.trans (half_lt_self hη),
      fun y hy => (linPhase_spec hε (hs y hy)).2⟩ hU ?_
  have hD : IsScDomain (exSc E) (exDom U B.η) := Orbit.isScDomain_of_isOpen (isOpen_exDom hU)
  have hUd : IsScDomain E U := Orbit.isScDomain_of_isOpen hU
  have p1 : IsScSmooth (E := exSc E) (F := E) (exDom U B.η) (fun z => z.1) := (fstSc _ _).isScSmooth hD
  have p2 : IsScSmooth (E := exSc E) (F := ScBanach.const ℝ) (exDom U B.η) (fun z => z.2) := (sndSc _ _).isScSmooth hD
  have q1 : IsScSmooth (E := exSc E) (F := ScBanach.const ℝ) (exDom U B.η) (fun z => μ z.1) := IsScSmooth.comp hD hUd hμ p1 fun _ h => h.1
  have q2 : IsScSmooth (E := exSc E) (F := vecSc ι loopSc) (exDom U B.η) (fun z => x z.1) := IsScSmooth.comp hD hUd hx p1 fun _ h => h.1
  have q3 : IsScSmooth (E := exSc E) (F := ScBanach.const (ℝ × ℝ)) (exDom U B.η) (fun z => (μ z.1, z.2)) :=
    IsScSmooth.comp hD (isScDomain_univ _) (ScOperator.isScSmooth
      (⟨fun _ => ContinuousLinearMap.id ℝ (ℝ × ℝ), fun _ _ => rfl⟩ : ScOperator ((ScBanach.const ℝ).prod (ScBanach.const ℝ))
        (ScBanach.const (ℝ × ℝ))) (isScDomain_univ _)) (q1.scPair hD p2) fun _ _ => mem_univ _
  exact isScSmooth_loop_functional (W := ℝ × ℝ) (V := ℝ) isOpen_univ
    (G := fun w : (ℝ × ℝ) × C(UnitAddCircle, ι → ℝ) => phL hγ B k w.1.1 w.1.2 (T.compLeftContinuous ℝ S1 w.2))
    ((contDiff_phL hγ B k).comp (contDiff_fst.prodMk ((T.compLeftContinuous ℝ S1).contDiff.comp contDiff_snd))).contDiffOn
    hD q3 q2 fun _ _ => mem_univ _

end Phase

end SFT.Filler
