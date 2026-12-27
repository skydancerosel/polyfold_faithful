import SFT.Building.ConstantDecay
import SFT.Building.InteriorRegularity

/-!
# Holomorphic cylinders with small image in `Q` have small oscillation

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2, Step 3, Case C1 for points.  The structure `J̃` on `ℝ × Q` does not depend on `a`.  If the map `u` of a holomorphic
cylinder `(a, u)` of any length has values in a small ball about a point of `Q`, then the oscillation of `(a, u)` is small, away from the ends.

The structures are written as `w ↦ K(w₂)` on `ℝ × E`, `K(y)² = -1`, with `(K(y)(1, 0))₂ ≠ 0`: the vector `J̃ ∂_a = R` is not zero.

* `exists_control`: `|w| ≤ C (|w₂| + |(K w)₂|)` near a point.
* **`exists_small_gradient`**: if `u` has values in a small ball on a disc of radius 1, the gradient of `(a, u)` at the centre is small.  The proof is by rescaling at a point of large gradient.
* **`exists_neck_osc`**: the oscillation of `(a, u)` on a cylinder.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : E → ℝ × E →L[ℝ] ℝ × E} {T : Set E} {y : E}

/-! ## 1. The component in `ℝ` -/

/-- **The `Q`-components of `w` and `K w` control `w`.** -/
theorem exists_control (hT : IsOpen T) (hy : y ∈ T) (hK : ContDiffOn ℝ ∞ K T) (h0 : (K y (1, 0)).2 ≠ 0) :
    ∃ r C, 0 < r ∧ 0 < C ∧ closedBall y r ⊆ T ∧ ∀ e ∈ closedBall y r, ∀ w : ℝ × E, ‖w‖ ≤ C * (‖w.2‖ + ‖(K e w).2‖) := by
  obtain ⟨r₁, hr₁, hrT⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hT.mem_nhds hy)
  have hc : ContinuousAt (fun e => ‖(K e (1, 0)).2‖) y := (((hK.contDiffAt (hT.mem_nhds hy)).continuousAt.clm_apply continuousAt_const).snd).norm
  set m := ‖(K y (1, 0)).2‖ / 2 with hm
  have hm0 : 0 < m := half_pos (norm_pos_iff.2 h0)
  obtain ⟨r₂, hr₂, hr2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hc.eventually (lt_mem_nhds (show m < ‖(K y (1, 0)).2‖ by rw [hm]; linarith)))
  obtain ⟨M, hM0, hM⟩ := exists_bound_on_compact (isCompact_closedBall y r₁) (hK.continuousOn.mono hrT)
  refine ⟨min r₁ r₂, (1 + M) / m + 1, lt_min hr₁ hr₂, by positivity, (closedBall_subset_closedBall (min_le_left _ _)).trans hrT, fun e he w => ?_⟩
  have h1 : m < ‖(K e (1, 0)).2‖ := hr2 (closedBall_subset_closedBall (min_le_right _ _) he)
  have h2 : ‖K e‖ ≤ M := hM e (closedBall_subset_closedBall (min_le_left _ _) he)
  have e1 : w.1 • (K e (1, 0)).2 = (K e w).2 - (K e (0, w.2)).2 := by
    have : w = w.1 • ((1 : ℝ), (0 : E)) + (0, w.2) := by ext <;> simp
    conv_rhs => rw [this, map_add, map_smul]
    simp
  have h3 : ‖(K e (0, w.2)).2‖ ≤ M * ‖w.2‖ := by
    refine (norm_snd_le _).trans (((K e).le_opNorm _).trans ?_)
    rw [show ‖((0 : ℝ), w.2)‖ = ‖w.2‖ by rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have h4 : |w.1| * m ≤ ‖(K e w).2‖ + M * ‖w.2‖ := by
    calc |w.1| * m ≤ |w.1| * ‖(K e (1, 0)).2‖ := mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
      _ = ‖(K e w).2 - (K e (0, w.2)).2‖ := by rw [← e1, norm_smul, Real.norm_eq_abs]
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
  have h5 : |w.1| ≤ (1 + M) / m * (‖w.2‖ + ‖(K e w).2‖) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
    nlinarith [norm_nonneg w.2, norm_nonneg (K e w).2]
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs]; nlinarith [norm_nonneg w.2, norm_nonneg (K e w).2]
  · have : 0 ≤ (1 + M) / m * (‖w.2‖ + ‖(K e w).2‖) := by positivity
    nlinarith [norm_nonneg (K e w).2]

/-- Translation in `ℝ`. -/
theorem isLocalCurve_sub {O : Set ℂ} (hO : IsOpen O) {f : ℂ → ℝ × E} (h : IsLocalCurve (fun w : ℝ × E => K w.2) O f) (c : ℝ) : IsLocalCurve (fun w : ℝ × E => K w.2) O fun z => f z - (c, 0) := by
  refine ⟨h.smooth.sub contDiffOn_const, fun z hz => ?_⟩
  rw [fderiv_sub_const, h.holo z hz]; simp

/-- The norm of a linear map on `ℂ`. -/
theorem norm_le_one_add_I {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : ℂ →L[ℝ] V) : ‖L‖ ≤ ‖L 1‖ + ‖L Complex.I‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have e : L w = w.re • L 1 + w.im • L Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; apply Complex.ext <;> simp
  rw [e, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm w) (norm_nonneg _)
  · rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm w) (norm_nonneg _)

/-! ## 2. The gradient -/

variable (hT : IsOpen T) (hy : y ∈ T) (hK : ContDiffOn ℝ ∞ K T) (hsq : ∀ e ∈ T, ∀ v, K e (K e v) = -v) (h0 : (K y (1, 0)).2 ≠ 0)
include hT hy hK hsq h0

/-- **Small gradients.** -/
theorem exists_small_gradient {η : ℝ} (hη : 0 < η) : ∃ r, 0 < r ∧ ∀ (f : ℂ → ℝ × E) (c : ℂ), IsLocalCurve (fun w : ℝ × E => K w.2) (ball c 1) f → (∀ z ∈ ball c 1, ‖(f z).2 - y‖ ≤ r) → ‖fderiv ℝ f c‖ ≤ η := by
  obtain ⟨r₀, C, hr₀, hC, hrT, hctl⟩ := exists_control hT hy hK h0
  have hW : IsOpen ((univ : Set ℝ) ×ˢ T) := isOpen_univ.prod hT
  obtain ⟨R, hR, -, hdom⟩ := exists_frameDomain (Jc := fun w : ℝ × E => K w.2) hW (hK.comp contDiffOn_snd fun w hw => hw.2) (fun w hw v => hsq _ hw.2 v) (y₀ := ((0 : ℝ), y)) ⟨mem_univ _, hy⟩
  have hhalf : closedBall ((0 : ℝ), y) (R / 2) ⊆ ball ((0 : ℝ), y) R := closedBall_subset_ball (by linarith)
  obtain ⟨Mi, hMi, hMi'⟩ := exists_bound_on_compact (isCompact_closedBall ((0 : ℝ), y) (R / 2)) (hdom.contDiffOn_inverse.continuousOn.mono hhalf)
  set ρ := min (η / 4) (R / 4) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
  obtain ⟨C₂, hC₂, hC2⟩ := exists_curve_iteratedFDeriv_bound_of_le hdom (isCompact_closedBall _ _) hhalf (Mi * 2) 2 (r' := ρ / 2) (r := ρ) (by linarith)
  set h := min (ρ / 4) (1 / (16 * C * (C₂ + 1))) with hh
  have hh0 : 0 < h := lt_min (by positivity) (by positivity)
  have hhC : 4 * C * (C₂ * h) ≤ 1 / 4 := by
    have h1 : h ≤ 1 / (16 * C * (C₂ + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_pos hC hh0]
  refine ⟨min (min r₀ (R / 2)) (h / (32 * C)), lt_min (lt_min hr₀ (by positivity)) (by positivity), fun f c hf hu => ?_⟩
  set r := min (min r₀ (R / 2)) (h / (32 * C)) with hr
  have hrC : 8 * C * r ≤ h / 4 := by
    have h1 : r ≤ h / (32 * C) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  by_contra hcon
  push Not at hcon
  -- a point of large gradient
  have hsub : closedBall c (1 / 2) ⊆ ball c 1 := closedBall_subset_ball (by norm_num)
  have hdc : ContinuousOn (fderiv ℝ f) (ball c 1) := hf.smooth.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_closedBall c (1 / 2)).exists_isMaxOn ⟨c, mem_closedBall_self (by norm_num)⟩
    (f := fun z => (1 / 2 - ‖z - c‖) * ‖fderiv ℝ f z‖) ((by fun_prop : Continuous fun z : ℂ => 1 / 2 - ‖z - c‖).continuousOn.mul (hdc.mono hsub).norm)
  set d := 1 / 2 - ‖z₀ - c‖ with hd
  set M := ‖fderiv ℝ f z₀‖ with hM
  have hdM : η / 2 < d * M := by
    have h1 : (1 / 2 - ‖c - c‖) * ‖fderiv ℝ f c‖ ≤ d * M := hmax (mem_closedBall_self (by norm_num))
    rw [sub_self, norm_zero, sub_zero] at h1; linarith
  have hd0' : 0 ≤ d := by rw [hd]; have := mem_closedBall_iff_norm.1 hz₀; linarith
  have hM0' : 0 ≤ M := norm_nonneg _
  have hd0 : 0 < d := lt_of_le_of_ne hd0' fun h => by rw [← h, zero_mul] at hdM; linarith
  have hM0 : 0 < M := lt_of_le_of_ne hM0' fun h => by rw [← h, mul_zero] at hdM; linarith
  have hball : ∀ z, ‖z - z₀‖ < d / 2 → z ∈ ball c 1 ∧ ‖fderiv ℝ f z‖ ≤ 2 * M := fun z hz => by
    have h1 : ‖z - c‖ ≤ ‖z - z₀‖ + ‖z₀ - c‖ := by have := norm_add_le (z - z₀) (z₀ - c); rwa [sub_add_sub_cancel] at this
    have h2 : d / 2 ≤ 1 / 2 - ‖z - c‖ := by linarith
    have h3 : z ∈ closedBall c (1 / 2) := mem_closedBall_iff_norm.2 (by linarith)
    refine ⟨hsub h3, ?_⟩
    have h4 : (1 / 2 - ‖z - c‖) * ‖fderiv ℝ f z‖ ≤ d * M := hmax h3
    have h5 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (fderiv ℝ f z))
    nlinarith
  -- rescaling
  have hmap : MapsTo (fun w : ℂ => z₀ + M⁻¹ • w) (ball 0 ρ) (ball c 1) := fun w hw => (hball _ (by
    rw [add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hM0.le, inv_mul_lt_iff₀ hM0]
    have h1 := mem_ball_zero_iff.1 hw
    have h2 : ρ ≤ η / 4 := min_le_left _ _
    nlinarith)).1
  have hmap' : ∀ w ∈ ball (0 : ℂ) ρ, ‖fderiv ℝ f (z₀ + M⁻¹ • w)‖ ≤ 2 * M := fun w hw => (hball _ (by
    rw [add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hM0.le, inv_mul_lt_iff₀ hM0]
    have h1 := mem_ball_zero_iff.1 hw
    have h2 : ρ ≤ η / 4 := min_le_left _ _
    nlinarith)).2
  set g : ℂ → ℝ × E := fun w => f (z₀ + M⁻¹ • w) - ((f z₀).1, 0) with hg
  have hgc : IsLocalCurve (fun w : ℝ × E => K w.2) (ball 0 ρ) g := isLocalCurve_sub isOpen_ball (IsLocalCurve.rescale isOpen_ball hf hmap) _
  have hgd : ∀ w ∈ ball (0 : ℂ) ρ, HasFDerivAt g (M⁻¹ • fderiv ℝ f (z₀ + M⁻¹ • w)) w := fun w hw =>
    (fderiv_rescale ((hf.smooth.contDiffAt (isOpen_ball.mem_nhds (hmap hw))).differentiableAt (by simp))).sub_const _
  have hg2 : ∀ w ∈ ball (0 : ℂ) ρ, ‖fderiv ℝ g w‖ ≤ 2 := fun w hw => by
    rw [(hgd w hw).fderiv, norm_smul, norm_inv, Real.norm_of_nonneg hM0.le, inv_mul_le_iff₀ hM0]
    linarith [hmap' w hw]
  have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ0
  have hg1 : ‖fderiv ℝ g 0‖ = 1 := by
    rw [(hgd 0 hz0).fderiv, smul_zero, add_zero, norm_smul, norm_inv, Real.norm_of_nonneg hM0.le]
    exact inv_mul_cancel₀ hM0.ne'
  have hgu : ∀ w ∈ ball (0 : ℂ) ρ, ‖(g w).2 - y‖ ≤ r := fun w hw => by
    have := hu _ (hmap hw); simpa [hg] using this
  have hgz : (g 0).1 = 0 := by simp [hg]
  have hcv : Convex ℝ (ball (0 : ℂ) ρ) := convex_ball 0 ρ
  have hgm : MapsTo g (ball 0 ρ) (closedBall ((0 : ℝ), y) (R / 2)) := fun w hw => by
    rw [mem_closedBall_iff_norm, Prod.norm_def]
    refine max_le ?_ ((hgu w hw).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have h1 := hcv.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun w hw => (hgd w hw).differentiableAt.hasFDerivAt.hasFDerivWithinAt) hg2 hz0 hw
    have h2 := (norm_fst_le (g w - g 0)).trans h1
    have h3 := mem_ball_zero_iff.1 hw
    have h4 : ρ ≤ R / 4 := min_le_right _ _
    change ‖(g w).1 - 0‖ ≤ _
    rw [Prod.fst_sub, hgz] at h2
    rw [sub_zero w] at h2
    linarith
  -- the second derivatives
  have h2nd := hC2 g 0 hgc hgm fun w hw => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hMi' _ (hgm hw)) ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (norm_nonneg _) hMi)
    rw [norm_one, mul_one]; exact hg2 w hw
  have hhρ : h ≤ ρ / 4 := min_le_left _ _
  have hsub2 : closedBall (0 : ℂ) h ⊆ ball 0 (ρ / 2) := closedBall_subset_ball (by linarith)
  have hsub3 : closedBall (0 : ℂ) h ⊆ ball 0 ρ := closedBall_subset_ball (by linarith)
  have hd1 : ∀ w ∈ closedBall (0 : ℂ) h, ‖fderiv ℝ g w - fderiv ℝ g 0‖ ≤ C₂ * h := fun w hw => by
    have h1 := (convex_closedBall (0 : ℂ) h).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fderiv ℝ g) (f' := fderiv ℝ (fderiv ℝ g)) (C := C₂)
      (fun w hw => (((hgc.smooth.contDiffAt (isOpen_ball.mem_nhds (hsub3 hw))).fderiv_right (m := 1) (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
      (fun w hw => by
        have h1 := h2nd w (hsub2 hw)
        rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h1) (mem_closedBall_self hh0.le) hw
    rw [sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) hC₂)
  have hv : ∀ v : ℂ, ‖v‖ = 1 → ‖(fderiv ℝ g 0 v).2‖ ≤ 2 * r / h + C₂ * h := fun v hv => by
    have hhv : ‖h • v‖ = h := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hh0.le]
    have hvm : h • v ∈ closedBall (0 : ℂ) h := mem_closedBall_zero_iff.2 hhv.le
    have h1 := (convex_closedBall (0 : ℂ) h).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := g) (f' := fderiv ℝ g) (φ := fderiv ℝ g 0)
      (fun w hw => (hgd w (hsub3 hw)).differentiableAt.hasFDerivAt.hasFDerivWithinAt) hd1 (mem_closedBall_self hh0.le) hvm
    rw [sub_zero, hhv, map_smul] at h1
    have h2 := (norm_snd_le _).trans h1
    have h3 : ‖(g (h • v)).2 - (g 0).2‖ ≤ 2 * r := by
      have h4 := hgu _ (hsub3 hvm)
      have h5 := hgu 0 hz0
      calc _ = ‖((g (h • v)).2 - y) - ((g 0).2 - y)‖ := by congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
    have h6 : h * ‖(fderiv ℝ g 0 v).2‖ ≤ 2 * r + C₂ * h * h := by
      calc h * ‖(fderiv ℝ g 0 v).2‖ = ‖h • (fderiv ℝ g 0 v).2‖ := by rw [norm_smul, Real.norm_of_nonneg hh0.le]
        _ = ‖((g (h • v)).2 - (g 0).2) - ((g (h • v)).2 - (g 0).2 - h • (fderiv ℝ g 0 v).2)‖ := by congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h3 h2)
    rw [div_add' _ _ _ hh0.ne', le_div_iff₀ hh0]; linarith
  have hy0 : (g 0).2 ∈ closedBall y r₀ := mem_closedBall_iff_norm.2 ((hgu 0 hz0).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hyT : (g 0).2 ∈ T := hrT hy0
  set D := fderiv ℝ g 0 with hD
  have e1 : D Complex.I = K (g 0).2 (D 1) := hgc.holo 0 hz0
  have e2 : K (g 0).2 (D Complex.I) = -D 1 := by rw [e1, hsq _ hyT]
  have b1 := hv 1 norm_one
  have b2 := hv Complex.I Complex.norm_I
  have c1 : ‖D 1‖ ≤ C * (2 * (2 * r / h + C₂ * h)) := by
    refine (hctl _ hy0 (D 1)).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [← e1]; linarith
  have c2 : ‖D Complex.I‖ ≤ C * (2 * (2 * r / h + C₂ * h)) := by
    refine (hctl _ hy0 (D Complex.I)).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [e2, Prod.snd_neg, norm_neg]; linarith
  have c3 := norm_le_one_add_I D
  rw [hg1] at c3
  have c4 : 8 * C * r / h ≤ 1 / 4 := by rw [div_le_iff₀ hh0]; linarith
  have c5 : C * (2 * (2 * r / h + C₂ * h)) + C * (2 * (2 * r / h + C₂ * h)) = 8 * C * r / h + 4 * C * (C₂ * h) := by field_simp; ring
  linarith

/-! ## 3. The oscillation on a cylinder -/

/-- **The oscillation of a cylinder with small image in `Q`** is small, away from the ends, for every length. -/
theorem exists_neck_osc {η : ℝ} (hη : 0 < η) : ∃ r, 0 < r ∧ ∀ (f : ℂ → ℝ × E) (s₁ s₂ : ℝ), IsLocalCurve (fun w : ℝ × E => K w.2) {z : ℂ | s₁ < z.re ∧ z.re < s₂} f → (∀ z, f (z + Complex.I) = f z) →
    (∀ z : ℂ, s₁ < z.re → z.re < s₂ → ‖(f z).2 - y‖ ≤ r) → ∀ z w : ℂ, s₁ + 1 ≤ z.re → z.re + 1 ≤ s₂ → s₁ + 1 ≤ w.re → w.re + 1 ≤ s₂ → ‖f z - f w‖ ≤ η := by
  have hW : IsOpen ((univ : Set ℝ) ×ˢ T) := isOpen_univ.prod hT
  obtain ⟨r₁, L₀, C, hr₁, hL₀, hC, hdec⟩ := exists_const_decay (Jc := fun w : ℝ × E => K w.2) (y₀ := ((0 : ℝ), y)) hW ⟨mem_univ _, hy⟩ (hK.comp contDiffOn_snd fun w hw => hw.2) (fun w hw v => hsq _ hw.2 v)
    (μ := 2) (by norm_num) (by linarith [Real.pi_gt_three])
  set ε := min (η / 4) (r₁ / 2) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  set C₁ := C 0 + Real.exp (2 * L₀) with hC₁
  have hC₁0 : 0 < C₁ := add_pos_of_nonneg_of_pos (hC 0) (Real.exp_pos _)
  set κ := ε / 4 with hκ
  have hκ0 : 0 < κ := by positivity
  set η' := min (min 1 ε) (κ ^ 2 / C₁) with hη'
  have hη'0 : 0 < η' := lt_min (lt_min one_pos hε0) (by positivity)
  have hη'1 : η' ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hη'ε : η' ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hη'κ : η' * C₁ ≤ κ ^ 2 := (le_div_iff₀ hC₁0).1 (min_le_right _ _)
  obtain ⟨r₂, hr₂, hgr⟩ := exists_small_gradient hT hy hK hsq h0 hη'0
  refine ⟨min r₂ (min (η / 8) r₁), lt_min hr₂ (lt_min (by positivity) hr₁), fun f s₁ s₂ hf hper hu => ?_⟩
  set O : Set ℂ := {z : ℂ | s₁ < z.re ∧ z.re < s₂} with hO
  have hOo : IsOpen O := isOpen_strip s₁ s₂
  have hdiff : ∀ z ∈ O, DifferentiableAt ℝ f z := fun z hz => (hf.smooth.contDiffAt (hOo.mem_nhds hz)).differentiableAt (by simp)
  have hg : ∀ z : ℂ, s₁ + 1 ≤ z.re → z.re + 1 ≤ s₂ → ‖fderiv ℝ f z‖ ≤ η' := fun z h1 h2 => by
    have hsub : ball z 1 ⊆ O := fun w hw => by
      have h3 := (Complex.abs_re_le_norm (w - z)).trans_lt (mem_ball_iff_norm.1 hw)
      rw [Complex.sub_re, abs_lt] at h3
      exact ⟨by linarith, by linarith⟩
    exact hgr f z ⟨hf.smooth.mono hsub, fun w hw => hf.holo w (hsub hw)⟩ fun w hw => (hu w (hsub hw).1 (hsub hw).2).trans (min_le_left _ _)
  -- the direction of the angle
  have hang : ∀ z : ℂ, s₁ + 1 ≤ z.re → z.re + 1 ≤ s₂ → ‖f z - f (z.re : ℂ)‖ ≤ η' := fun z h1 h2 => by
    have hp : ∀ (m : ℤ) (z : ℂ), f (z + m * Complex.I) = f z := fun m z => by
      have h3 : Function.Periodic f Complex.I := hper
      simpa using h3.int_mul m z
    set z' : ℂ := z + (-⌊z.im⌋ : ℤ) * Complex.I with hz'
    have e1 : f z = f z' := (hp _ _).symm
    have hre : z'.re = z.re := by simp [hz']
    have him : z'.im = Int.fract z.im := by simp [hz', Int.fract, sub_eq_add_neg]
    have hcv : Convex ℝ {w : ℂ | w.re = z.re} := by
      have : {w : ℂ | w.re = z.re} = Complex.reLm ⁻¹' {z.re} := by ext; simp
      rw [this]; exact (convex_singleton _).linear_preimage _
    have h4 := hcv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := f) (C := η')
      (fun w hw => (hdiff w ⟨by rw [show w.re = z.re from hw]; linarith, by rw [show w.re = z.re from hw]; linarith⟩).hasFDerivAt.hasFDerivWithinAt)
      (fun w hw => hg w (by rw [show w.re = z.re from hw]; exact h1) (by rw [show w.re = z.re from hw]; exact h2)) (show ((z.re : ℂ)) ∈ {w : ℂ | w.re = z.re} by simp) (show z' ∈ {w : ℂ | w.re = z.re} from hre)
    rw [e1]
    refine h4.trans (mul_le_of_le_one_right hη'0.le ?_)
    have e2 : z' - (z.re : ℂ) = (Int.fract z.im : ℝ) * Complex.I := by apply Complex.ext <;> simp [hre, him]
    rw [e2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  set A : ℝ → ℝ := fun t => (f (t : ℂ)).1 with hA
  have hAd : ∀ t : ℝ, s₁ + 1 ≤ t → t + 1 ≤ s₂ → HasDerivAt A (fderiv ℝ f (t : ℂ) 1).1 t := fun t h1 h2 => by
    have h3 := (hdiff (t : ℂ) ⟨by simp; linarith, by simp; linarith⟩).hasFDerivAt.comp_hasDerivAt t (Complex.ofRealCLM.hasDerivAt (x := t))
    exact (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t (show HasDerivAt (fun t : ℝ => f (t : ℂ)) (fderiv ℝ f (t : ℂ) 1) t by simpa [Function.comp_def] using h3)
  -- the first component on a segment
  have key : ∀ p q : ℝ, s₁ + 1 ≤ p → p ≤ q → q + 1 ≤ s₂ → |A q - A p| ≤ ε := fun p q hp hpq hq => by
    by_contra hcon
    push Not at hcon
    have hAc : ContinuousOn A (Icc p q) := fun t ht => (hAd t (hp.trans ht.1) (by linarith [ht.2])).continuousAt.continuousWithinAt
    have hcl : IsCompact (Icc p q ∩ (fun t => |A t - A p|) ⁻¹' Ici ε) :=
      isCompact_Icc.of_isClosed_subset ((hAc.sub continuousOn_const).abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨t', ⟨ht', hεt⟩, hleast⟩ := hcl.exists_isLeast ⟨q, ⟨hpq, le_rfl⟩, hcon.le⟩
    have hεt : ε ≤ |A t' - A p| := hεt
    have hbef : ∀ t, p ≤ t → t < t' → |A t - A p| < ε := fun t h1 h2 => by
      by_contra h3
      push Not at h3
      exact absurd (hleast ⟨⟨h1, h2.le.trans ht'.2⟩, h3⟩) (not_le.2 h2)
    -- the decay on `(p, t')`
    have hsub : {z : ℂ | p < z.re ∧ z.re < t'} ⊆ O := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2, ht'.2]⟩
    have hd := hdec (fun z => f z - (A p, 0)) p t' (isLocalCurve_sub (isOpen_strip p t') ⟨hf.smooth.mono hsub, fun w hw => hf.holo w (hsub hw)⟩ _) (fun z => by rw [hper]) fun z h1 h2 => by
      rw [mem_closedBall_iff_norm, Prod.norm_def]
      refine max_le ?_ ?_
      · have h3 := (norm_fst_le _).trans (hang z (by linarith) (by linarith [ht'.2]))
        have h4 := hbef z.re h1.le h2
        have h5 : ε ≤ r₁ / 2 := min_le_right _ _
        rw [Real.norm_eq_abs, Prod.fst_sub] at h3
        change ‖(f z).1 - A p - 0‖ ≤ r₁
        rw [sub_zero, Real.norm_eq_abs, show (f z).1 - A p = ((f z).1 - (f (z.re : ℂ)).1) + (A z.re - A p) by simp only [hA]; ring]
        exact (abs_add_le _ _).trans (by linarith)
      · change ‖(f z).2 - 0 - y‖ ≤ r₁
        rw [sub_zero]
        exact (hu z (by linarith) (by linarith [ht'.2])).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hbd : ∀ t ∈ Ico p t', ‖(fderiv ℝ f (t : ℂ) 1).1‖ ≤ κ * (Real.exp (t - t') + Real.exp (p - t)) := fun t ht => by
      set G := ‖fderiv ℝ f (t : ℂ)‖ with hG
      have g0 : 0 ≤ G := norm_nonneg _
      have g1 : G ≤ η' := hg _ (by simp; linarith [ht.1]) (by simp; linarith [ht.2, ht'.2])
      set d := min (t - p) (t' - t) with hd'
      have g2 : G ≤ C₁ * Real.exp (-(2 * d)) := by
        by_cases hL : L₀ ≤ d
        · have h3 := hd (t : ℂ) (by simp; linarith [hL.trans (min_le_left _ _)]) (by simp; linarith [hL.trans (min_le_right _ _)]) 0
          rw [zero_add, norm_iteratedFDeriv_one, fderiv_sub_const, Complex.ofReal_re] at h3
          exact h3.trans (mul_le_mul_of_nonneg_right (by rw [hC₁]; linarith [Real.exp_pos (2 * L₀)]) (Real.exp_pos _).le)
        · push Not at hL
          have h3 : 1 ≤ Real.exp (2 * L₀) * Real.exp (-(2 * d)) := by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
          have h4 := mul_nonneg (hC 0) (Real.exp_pos (-(2 * d))).le
          rw [hC₁, add_mul]; linarith
      have g3 : G ≤ κ * Real.exp (-d) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        calc G ^ 2 = G * G := sq G
          _ ≤ η' * (C₁ * Real.exp (-(2 * d))) := mul_le_mul g1 g2 g0 hη'0.le
          _ = (η' * C₁) * Real.exp (-(2 * d)) := by ring
          _ ≤ κ ^ 2 * Real.exp (-(2 * d)) := mul_le_mul_of_nonneg_right hη'κ (Real.exp_pos _).le
          _ = (κ * Real.exp (-d)) ^ 2 := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      have g4 : Real.exp (-d) ≤ Real.exp (t - t') + Real.exp (p - t) := by
        rcases min_choice (t - p) (t' - t) with h | h
        · rw [hd', h, neg_sub]; linarith [Real.exp_pos (t - t')]
        · rw [hd', h, neg_sub]; linarith [Real.exp_pos (p - t)]
      have g5 : ‖(fderiv ℝ f (t : ℂ) 1).1‖ ≤ G := (norm_fst_le _).trans (((fderiv ℝ f (t : ℂ)).le_opNorm 1).trans (by rw [norm_one, mul_one]))
      exact g5.trans (g3.trans (mul_le_mul_of_nonneg_left g4 hκ0.le))
    have hB : ∀ t : ℝ, HasDerivAt (fun t => κ * (Real.exp (t - t') - Real.exp (p - t)) + κ * (1 - Real.exp (p - t'))) (κ * (Real.exp (t - t') + Real.exp (p - t))) t := fun t => by
      have h1 := ((hasDerivAt_id t).sub_const t').exp
      have h2 := ((hasDerivAt_id t).const_sub p).exp
      refine (((h1.sub h2).const_mul κ).add_const _).congr_deriv ?_
      simp only [id]; ring
    have hfin := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t => A t - A p) (a := p) (b := t') ((hAc.mono (Icc_subset_Icc_right ht'.2)).sub continuousOn_const)
      (fun t ht => ((hAd t (hp.trans ht.1) (by linarith [ht.2, ht'.2])).sub_const (A p)).hasDerivWithinAt)
      (show ‖A p - A p‖ ≤ κ * (Real.exp (p - t') - Real.exp (p - p)) + κ * (1 - Real.exp (p - t')) by rw [sub_self, sub_self, norm_zero, Real.exp_zero]; exact le_of_eq (by ring)) hB hbd (right_mem_Icc.2 ht'.1)
    rw [Real.norm_eq_abs, sub_self, Real.exp_zero] at hfin
    have := mul_pos hκ0 (Real.exp_pos (p - t'))
    linarith
  intro z w hz1 hz2 hw1 hw2
  have hkey : |A z.re - A w.re| ≤ ε := by
    rcases le_total z.re w.re with h | h
    · rw [abs_sub_comm]; exact key _ _ hz1 h hw2
    · exact key _ _ hw1 h hz2
  have hε4 : ε ≤ η / 4 := min_le_left _ _
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · have h1 := (norm_fst_le _).trans (hang z hz1 hz2)
    have h2 := (norm_fst_le _).trans (hang w hw1 hw2)
    rw [Prod.fst_sub, Real.norm_eq_abs] at h1 h2 ⊢
    rw [show (f z).1 - (f w).1 = ((f z).1 - (f (z.re : ℂ)).1) + (A z.re - A w.re) - ((f w).1 - (f (w.re : ℂ)).1) by simp only [hA]; ring]
    refine (abs_sub _ _).trans ?_
    have := abs_add_le ((f z).1 - (f (z.re : ℂ)).1) (A z.re - A w.re)
    linarith
  · have h1 := (hu z (by linarith) (by linarith)).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := (hu w (by linarith) (by linarith)).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [Prod.snd_sub, show (f z).2 - (f w).2 = ((f z).2 - y) - ((f w).2 - y) by abel]
    exact (norm_sub_le _ _).trans (by linarith)

end SFT
