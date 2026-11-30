import Mathlib

/-!
# A saturated identity on the line

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.1, Theorem 5.1
(p. 137), used for the shear family behind the splicing estimate at the self-node
(Theorem 3.13, pp. 69–70).

The lift `C_b` of the transition map is the linear shear `(s, t) ↦ (s L_b/L₀, t + s (ϑ_b - ϑ₀)/L₀)`
of the cylinder.  Its displacement `|s| |L_b/L₀ - 1|` is unbounded, so it is not a map of the kind
of Theorem 5.1.  Only a band `|s| ≤ S` matters, and there the shear is replaced by the same formula
with `s` replaced by `T(s)`, where `T` is the identity on `[-S, S]` and is bounded on the line.

* `gwIsoQ_sat S`: `T(s) = ∫₀ˢ φ_S`, with `φ_S` a smooth bump equal to `1` on `[-|S|-1, |S|+1]`
  and to `0` off `(-|S|-2, |S|+2)`;
* `gwIsoQ_sat_eq_self`: `T(s) = s` for `|s| ≤ S`;
* `gwIsoQ_deriv_sat`, `gwIsoQ_sat_deriv_nonneg`, `gwIsoQ_sat_deriv_le_one`,
  `gwIsoQ_sat_deriv_zero`: `T' = φ_S ∈ [0, 1]`, and `T' = 0` for `|s| ≥ |S| + 2`;
* `gwIsoQ_sat_abs_le`: `|T(s)| ≤ |S| + 2`;
* `gwIsoQ_sat_iteratedFDeriv_bdd`, `gwIsoQ_sat_iteratedDeriv_bdd`: every derivative of `T` is
  bounded on the line;
* **`gwIsoQ_exists_sat`**: the bundle.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace GWMemoir

/-! ## 1. The slope -/

/-- The bump `φ_S`: `1` on `[-|S|-1, |S|+1]`, `0` off `(-|S|-2, |S|+2)`. -/
def gwIsoQ_satBump (S : ℝ) : ContDiffBump (0 : ℝ) :=
  ⟨|S| + 1, |S| + 2, by positivity, by linarith⟩

/-- The slope `φ_S` of the saturated identity, as a function. -/
def gwIsoQ_satD (S : ℝ) (s : ℝ) : ℝ := gwIsoQ_satBump S s

lemma gwIsoQ_contDiff_satD (S : ℝ) : ContDiff ℝ ∞ (gwIsoQ_satD S) :=
  (gwIsoQ_satBump S).contDiff

lemma gwIsoQ_continuous_satD (S : ℝ) : Continuous (gwIsoQ_satD S) :=
  (gwIsoQ_contDiff_satD S).continuous

lemma gwIsoQ_satD_nonneg (S s : ℝ) : 0 ≤ gwIsoQ_satD S s := (gwIsoQ_satBump S).nonneg

lemma gwIsoQ_satD_le_one (S s : ℝ) : gwIsoQ_satD S s ≤ 1 := (gwIsoQ_satBump S).le_one

lemma gwIsoQ_satD_one {S s : ℝ} (hs : |s| ≤ |S| + 1) : gwIsoQ_satD S s = 1 :=
  (gwIsoQ_satBump S).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hs)

lemma gwIsoQ_satD_zero {S s : ℝ} (hs : |S| + 2 ≤ |s|) : gwIsoQ_satD S s = 0 :=
  (gwIsoQ_satBump S).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hs)

lemma gwIsoQ_hasCompactSupport_satD (S : ℝ) : HasCompactSupport (gwIsoQ_satD S) :=
  (gwIsoQ_satBump S).hasCompactSupport

/-! ## 2. The saturated identity -/

/-- **The saturated identity** `T(s) = ∫₀ˢ φ_S`. -/
def gwIsoQ_sat (S : ℝ) (s : ℝ) : ℝ := ∫ x in (0 : ℝ)..s, gwIsoQ_satD S x

lemma gwIsoQ_hasDerivAt_sat (S s : ℝ) : HasDerivAt (gwIsoQ_sat S) (gwIsoQ_satD S s) s :=
  ((gwIsoQ_continuous_satD S).integral_hasStrictDerivAt 0 s).hasDerivAt

lemma gwIsoQ_differentiable_sat (S : ℝ) : Differentiable ℝ (gwIsoQ_sat S) :=
  fun s => (gwIsoQ_hasDerivAt_sat S s).differentiableAt

lemma gwIsoQ_deriv_sat (S : ℝ) : deriv (gwIsoQ_sat S) = gwIsoQ_satD S :=
  funext fun s => (gwIsoQ_hasDerivAt_sat S s).deriv

lemma gwIsoQ_contDiff_sat (S : ℝ) : ContDiff ℝ ∞ (gwIsoQ_sat S) :=
  contDiff_infty_iff_deriv.2
    ⟨gwIsoQ_differentiable_sat S, by rw [gwIsoQ_deriv_sat]; exact gwIsoQ_contDiff_satD S⟩

lemma gwIsoQ_sat_deriv_nonneg (S s : ℝ) : 0 ≤ deriv (gwIsoQ_sat S) s := by
  rw [gwIsoQ_deriv_sat]; exact gwIsoQ_satD_nonneg S s

lemma gwIsoQ_sat_deriv_le_one (S s : ℝ) : deriv (gwIsoQ_sat S) s ≤ 1 := by
  rw [gwIsoQ_deriv_sat]; exact gwIsoQ_satD_le_one S s

lemma gwIsoQ_sat_deriv_zero {S s : ℝ} (hs : |S| + 2 ≤ |s|) : deriv (gwIsoQ_sat S) s = 0 := by
  rw [gwIsoQ_deriv_sat]; exact gwIsoQ_satD_zero hs

lemma gwIsoQ_sat_zero (S : ℝ) : gwIsoQ_sat S 0 = 0 := intervalIntegral.integral_same

/-- `T(s) = s` on `[-S, S]`. -/
theorem gwIsoQ_sat_eq_self {S s : ℝ} (hs : |s| ≤ S) : gwIsoQ_sat S s = s := by
  have h : EqOn (gwIsoQ_satD S) (fun _ => (1 : ℝ)) (uIcc 0 s) := by
    intro x hx
    have h1 : |x - 0| ≤ |s - 0| := abs_sub_left_of_mem_uIcc hx
    rw [sub_zero, sub_zero] at h1
    exact gwIsoQ_satD_one (by linarith [le_abs_self S])
  rw [gwIsoQ_sat, intervalIntegral.integral_congr h, integral_one, sub_zero]

/-- `|T(s) - T(t)| ≤ |s - t|`. -/
lemma gwIsoQ_sat_lip (S s t : ℝ) : |gwIsoQ_sat S s - gwIsoQ_sat S t| ≤ |s - t| := by
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (gwIsoQ_differentiable_sat S) x)
    (fun x _ => (show ‖deriv (gwIsoQ_sat S) x‖ ≤ 1 by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [gwIsoQ_sat_deriv_nonneg S x], gwIsoQ_sat_deriv_le_one S x⟩))
    (mem_univ t) (mem_univ s)
  simpa [Real.norm_eq_abs] using this

/-- `T` is constant on `|s| ≥ |S| + 2` on each side. -/
lemma gwIsoQ_sat_const_right {S s : ℝ} (hs : |S| + 2 ≤ s) :
    gwIsoQ_sat S s = gwIsoQ_sat S (|S| + 2) := by
  have := (convex_Ici (|S| + 2)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (gwIsoQ_differentiable_sat S) x)
    (fun x hx => (show ‖deriv (gwIsoQ_sat S) x‖ ≤ 0 by
      rw [gwIsoQ_sat_deriv_zero (by rw [mem_Ici] at hx; exact hx.trans (le_abs_self x)),
        norm_zero]))
    (mem_Ici.2 le_rfl) (mem_Ici.2 hs)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  exact this

lemma gwIsoQ_sat_const_left {S s : ℝ} (hs : s ≤ -(|S| + 2)) :
    gwIsoQ_sat S s = gwIsoQ_sat S (-(|S| + 2)) := by
  have := (convex_Iic (-(|S| + 2))).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (gwIsoQ_differentiable_sat S) x)
    (fun x hx => (show ‖deriv (gwIsoQ_sat S) x‖ ≤ 0 by
      rw [gwIsoQ_sat_deriv_zero (by
        rw [mem_Iic] at hx; exact (show |S| + 2 ≤ -x by linarith).trans (neg_le_abs x)),
        norm_zero]))
    (mem_Iic.2 le_rfl) (mem_Iic.2 hs)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  exact this

/-- `|T(s)| ≤ |S| + 2`. -/
theorem gwIsoQ_sat_abs_le (S s : ℝ) : |gwIsoQ_sat S s| ≤ |S| + 2 := by
  have h0 : ∀ x, |x| ≤ |S| + 2 → |gwIsoQ_sat S x| ≤ |S| + 2 := fun x hx => by
    have := gwIsoQ_sat_lip S x 0
    rw [gwIsoQ_sat_zero, sub_zero, sub_zero] at this
    exact this.trans hx
  rcases le_or_gt (|s|) (|S| + 2) with h | h
  · exact h0 s h
  · rcases le_or_gt 0 s with hs | hs
    · rw [abs_of_nonneg hs] at h
      rw [gwIsoQ_sat_const_right h.le]
      exact h0 _ (by rw [abs_of_nonneg (by positivity)])
    · rw [abs_of_neg hs] at h
      rw [gwIsoQ_sat_const_left (by linarith)]
      exact h0 _ (by rw [abs_neg, abs_of_nonneg (by positivity)])

/-! ## 3. Bounded derivatives -/

lemma gwIsoQ_satD_iteratedFDeriv_bdd (S : ℝ) (n : ℕ) :
    ∃ C, ∀ y, ‖iteratedFDeriv ℝ n (gwIsoQ_satD S) y‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((gwIsoQ_contDiff_satD S).continuous_iteratedFDeriv
    (by exact_mod_cast le_top)).norm.bddAbove_range_of_hasCompactSupport
    ((gwIsoQ_hasCompactSupport_satD S).iteratedFDeriv n).norm
  exact ⟨C, fun y => hC ⟨y, rfl⟩⟩

/-- **Every derivative of `T` is bounded on the line** (in the form used by `c51_Bdd.ofGlobal`). -/
theorem gwIsoQ_sat_iteratedFDeriv_bdd (S : ℝ) (n : ℕ) :
    ∃ C, ∀ y, ‖iteratedFDeriv ℝ n (gwIsoQ_sat S) y‖ ≤ C := by
  cases n with
  | zero =>
    exact ⟨|S| + 2, fun y => by
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact gwIsoQ_sat_abs_le S y⟩
  | succ n =>
    obtain ⟨C, hC⟩ := gwIsoQ_satD_iteratedFDeriv_bdd S n
    refine ⟨C, fun y => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', gwIsoQ_deriv_sat,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC y

theorem gwIsoQ_sat_iteratedDeriv_bdd (S : ℝ) (n : ℕ) :
    ∃ C, ∀ s, ‖iteratedDeriv n (gwIsoQ_sat S) s‖ ≤ C := by
  obtain ⟨C, hC⟩ := gwIsoQ_sat_iteratedFDeriv_bdd S n
  exact ⟨C, fun s => by rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC s⟩

/-! ## 4. The bundle -/

/-- **A saturated identity**: a smooth `T : ℝ → ℝ` with `T(s) = s` on `[-S, S]`, `0 ≤ T' ≤ 1`,
every derivative bounded, and `T` bounded. -/
theorem gwIsoQ_exists_sat (S : ℝ) :
    ∃ T : ℝ → ℝ, ContDiff ℝ ∞ T ∧ (∀ s, |s| ≤ S → T s = s) ∧
      (∀ s, 0 ≤ deriv T s ∧ deriv T s ≤ 1) ∧
      (∀ k : ℕ, ∃ C, ∀ s, ‖iteratedDeriv k T s‖ ≤ C) ∧ ∃ M, ∀ s, |T s| ≤ M :=
  ⟨gwIsoQ_sat S, gwIsoQ_contDiff_sat S, fun _ hs => gwIsoQ_sat_eq_self hs,
    fun s => ⟨gwIsoQ_sat_deriv_nonneg S s, gwIsoQ_sat_deriv_le_one S s⟩,
    gwIsoQ_sat_iteratedDeriv_bdd S, ⟨|S| + 2, gwIsoQ_sat_abs_le S⟩⟩

end GWMemoir
