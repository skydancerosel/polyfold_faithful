import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-!
# Holomorphic functions on the two sides of a neck

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

Let `z w = c`. A holomorphic vector field on the neck is `H₁(z) ∂_z` in one coordinate; after the field of a twist `ℓ z ∂_z` is subtracted, it is `H₂(w) ∂_w` with `H₂(w) = -ℓ w - (w² / c) H₁(c / w)` in the other one.

* `cauchyDiff`: Cauchy's integral over the circle of radius `r`, minus its value at `0`; **`eq_cauchyDiff_sub`**: on a ring a holomorphic function is the difference of two of them.
* **`neck_split`**: if `|H₁|, |H₂| ≤ M` on the circle of radius `7/8` and `|c| ≤ 1/64`, then `H₁`, `H₂` differ on the ring `1/2 ≤ |z| < 7/8` by at most `15 |c| M` from holomorphic functions on the disc which vanish at `0`. The number `ℓ` does not enter the bound.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Complex
open scoped Real

noncomputable section

namespace SFT

/-- Cauchy's integral over the circle `|ζ| = r`, minus its value at `0`. -/
def cauchyDiff (r : ℝ) (h : ℂ → ℂ) (z : ℂ) : ℂ := (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, r), ((ζ - z)⁻¹ - ζ⁻¹) • h ζ

theorem cauchyDiff_zero (r : ℝ) (h : ℂ → ℂ) : cauchyDiff r h 0 = 0 := by
  simp [cauchyDiff, circleIntegral]

theorem norm_cauchyDiff_le {r M d : ℝ} (hr : 0 < r) {h : ℂ → ℂ} (hM : ∀ ζ : ℂ, ‖ζ‖ = r → ‖h ζ‖ ≤ M) {z : ℂ} (hd0 : 0 < d) (hd : ∀ ζ : ℂ, ‖ζ‖ = r → d ≤ ‖ζ - z‖) :
    ‖cauchyDiff r h z‖ ≤ ‖z‖ / d * M := by
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (C := ‖z‖ / (d * r) * M) hr.le fun ζ hζ => ?_).trans_eq (by field_simp)
  have h1 : ‖ζ‖ = r := by simpa using hζ
  have h2 : ζ ≠ 0 := norm_pos_iff.1 (h1 ▸ hr)
  have h3 : ζ - z ≠ 0 := norm_pos_iff.1 (hd0.trans_le (hd ζ h1))
  have h4 : (ζ - z)⁻¹ - ζ⁻¹ = z / ((ζ - z) * ζ) := by
    rw [inv_sub_inv h3 h2]; congr 1; ring
  rw [norm_smul, h4, norm_div, norm_mul, h1]
  have h5 : ‖z‖ / (‖ζ - z‖ * r) ≤ ‖z‖ / (d * r) := div_le_div_of_nonneg_left (norm_nonneg z) (by positivity) (mul_le_mul_of_nonneg_right (hd ζ h1) hr.le)
  exact mul_le_mul h5 (hM ζ h1) (norm_nonneg _) (by positivity)

private theorem continuousOn_kernel {r : ℝ} {z : ℂ} (hz : ‖z‖ ≠ r) : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere 0 r) :=
  (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ e => hz (by rw [← sub_eq_zero.1 (show ζ - z = 0 from e)]; simpa using hζ)

private theorem continuousOn_inv_sphere {r : ℝ} (hr : 0 < r) : ContinuousOn (fun ζ : ℂ => ζ⁻¹) (sphere 0 r) :=
  continuousOn_id.inv₀ fun ζ hζ e => hr.ne' (by rw [← show ‖ζ‖ = r by simpa using hζ, show ζ = 0 from e, norm_zero])

theorem cauchyDiff_eq {r : ℝ} (hr : 0 < r) {h : ℂ → ℂ} (hc : ContinuousOn h (sphere 0 r)) {z : ℂ} (hz : ‖z‖ ≠ r) :
    cauchyDiff r h z = (2 * π * I : ℂ)⁻¹ • (∮ ζ in C(0, r), (ζ - z)⁻¹ • h ζ) - (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, r), ζ⁻¹ • h ζ := by
  rw [cauchyDiff, ← smul_sub, ← circleIntegral.integral_sub (f := fun ζ => (ζ - z)⁻¹ • h ζ) (g := fun ζ => ζ⁻¹ • h ζ) (((continuousOn_kernel hz).smul hc).circleIntegrable hr.le) (((continuousOn_inv_sphere hr).smul hc).circleIntegrable hr.le)]
  simp only [sub_smul]

/-- It is holomorphic on the disc. -/
theorem differentiableOn_cauchyDiff {r : ℝ} (hr : 0 < r) {h : ℂ → ℂ} (hc : ContinuousOn h (sphere 0 r)) : DifferentiableOn ℂ (cauchyDiff r h) (ball 0 r) := by
  lift r to NNReal using hr.le
  have h1 := (hasFPowerSeriesOn_cauchy_integral (hc.circleIntegrable hr.le) (NNReal.coe_pos.1 hr)).differentiableOn
  have h2 : DifferentiableOn ℂ (fun z => (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, r), (ζ - z)⁻¹ • h ζ) (ball 0 r) := h1.mono fun z hz => by
    simpa [edist_nndist, ← NNReal.coe_lt_coe] using hz
  refine (h2.sub_const ((2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, r), ζ⁻¹ • h ζ)).congr fun z hz => cauchyDiff_eq hr hc (ne_of_lt (by simpa using hz))

/-- **A holomorphic function on a ring** is the difference of the two integrals over its circles. -/
theorem eq_cauchyDiff_sub {ρ R : ℝ} (hρ : 0 < ρ) {h : ℂ → ℂ} (hh : ∀ ζ : ℂ, ρ ≤ ‖ζ‖ → ‖ζ‖ ≤ R → DifferentiableAt ℂ h ζ) {z : ℂ} (h1 : ρ < ‖z‖) (h2 : ‖z‖ < R) : h z = cauchyDiff R h z - cauchyDiff ρ h z := by
  have hR : 0 < R := hρ.trans (h1.trans h2)
  have hle : ρ ≤ R := (h1.trans h2).le
  have hsR : ∀ ζ ∈ sphere (0 : ℂ) R, DifferentiableAt ℂ h ζ := fun ζ hζ => by
    have e : ‖ζ‖ = R := by simpa using hζ
    exact hh ζ (e ▸ hle) e.le
  have hsρ : ∀ ζ ∈ sphere (0 : ℂ) ρ, DifferentiableAt ℂ h ζ := fun ζ hζ => by
    have e : ‖ζ‖ = ρ := by simpa using hζ
    exact hh ζ e.ge (e ▸ hle)
  have hcR : ContinuousOn h (sphere 0 R) := fun ζ hζ => (hsR ζ hζ).continuousAt.continuousWithinAt
  have hcρ : ContinuousOn h (sphere 0 ρ) := fun ζ hζ => (hsρ ζ hζ).continuousAt.continuousWithinAt
  have hmem : ∀ ζ ∈ closedBall (0 : ℂ) R \ ball 0 ρ, ρ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R := fun ζ hζ => ⟨not_lt.1 fun h => hζ.2 (by simpa using h), by simpa using hζ.1⟩
  have hmem' : ∀ ζ ∈ ball (0 : ℂ) R \ closedBall 0 ρ, ρ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R := fun ζ hζ => ⟨le_of_lt (not_le.1 fun h => hζ.2 (by simpa using h)), le_of_lt (by simpa using hζ.1)⟩
  -- the integrals of `h / ζ`
  have B : (∮ ζ in C(0, R), ζ⁻¹ • h ζ) = ∮ ζ in C(0, ρ), ζ⁻¹ • h ζ := by
    have hne : ∀ ζ : ℂ, ρ ≤ ‖ζ‖ → ζ ≠ 0 := fun ζ h => norm_pos_iff.1 (hρ.trans_le h)
    have hd : ∀ ζ : ℂ, ρ ≤ ‖ζ‖ → ‖ζ‖ ≤ R → DifferentiableAt ℂ (fun ζ => ζ⁻¹ • h ζ) ζ := fun ζ h3 h4 => (differentiableAt_inv (hne ζ h3)).smul (hh ζ h3 h4)
    exact circleIntegral_eq_of_differentiable_on_annulus_off_countable hρ hle countable_empty
      (fun ζ hζ => (hd ζ (hmem ζ hζ).1 (hmem ζ hζ).2).continuousAt.continuousWithinAt) fun ζ hζ => hd ζ (hmem' ζ hζ.1).1 (hmem' ζ hζ.1).2
  -- the integrals of `(h ζ - h z) / (ζ - z)`
  have A : (∮ ζ in C(0, R), dslope h z ζ) = ∮ ζ in C(0, ρ), dslope h z ζ := by
    refine circleIntegral_eq_of_differentiable_on_annulus_off_countable hρ hle (countable_singleton z) (fun ζ hζ => ?_) fun ζ hζ => ?_
    · by_cases e : ζ = z
      · subst e; exact (continuousAt_dslope_same.2 (hh ζ h1.le h2.le)).continuousWithinAt
      · exact ((continuousAt_dslope_of_ne e).2 (hh ζ (hmem ζ hζ).1 (hmem ζ hζ).2).continuousAt).continuousWithinAt
    · exact (differentiableAt_dslope_of_ne hζ.2).2 (hh ζ (hmem' ζ hζ.1).1 (hmem' ζ hζ.1).2)
  have key : ∀ r : ℝ, 0 < r → ‖z‖ ≠ r → ContinuousOn h (sphere 0 r) → (∮ ζ in C(0, r), dslope h z ζ) = (∮ ζ in C(0, r), (ζ - z)⁻¹ • h ζ) - (∮ ζ in C(0, r), (ζ - z)⁻¹) * h z := fun r hr hz hc => by
    rw [← smul_eq_mul, ← circleIntegral.integral_smul_const, ← circleIntegral.integral_sub (f := fun ζ => (ζ - z)⁻¹ • h ζ) (g := fun ζ => (ζ - z)⁻¹ • h z) (((continuousOn_kernel hz).smul hc).circleIntegrable hr.le) (((continuousOn_kernel hz).smul continuousOn_const).circleIntegrable hr.le)]
    refine circleIntegral.integral_congr hr.le fun ζ hζ => ?_
    have e : ζ ≠ z := fun e => hz (by rw [← e]; simpa using hζ)
    rw [dslope_of_ne _ e, slope_def_module, ← smul_sub]
  have c1 : (∮ ζ in C(0, R), (ζ - z)⁻¹) = 2 * π * I := circleIntegral.integral_sub_inv_of_mem_ball (by simpa using h2)
  have c2 : (∮ ζ in C(0, ρ), (ζ - z)⁻¹) = 0 := by
    have hd : ∀ ζ ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℂ (fun ζ => (ζ - z)⁻¹) ζ := fun ζ hζ =>
      (differentiableAt_id.sub_const z).inv fun e => by
        have e1 : ζ = z := sub_eq_zero.1 e
        have e2 : ‖ζ‖ ≤ ρ := by simpa using hζ
        rw [e1] at e2; exact absurd h1 (not_lt.2 e2)
    exact circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.le countable_empty (fun ζ hζ => (hd ζ hζ).continuousAt.continuousWithinAt) fun ζ hζ => hd ζ (ball_subset_closedBall hζ.1)
  rw [key R hR h2.ne hcR, key ρ hρ h1.ne' hcρ, c1, c2, zero_mul, sub_zero] at A
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [cauchyDiff_eq hR hcR h2.ne, cauchyDiff_eq hρ hcρ h1.ne', B, ← A]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- The bound for the part of `H₁` which is not holomorphic at `0`, in terms of `ℓ`. -/
private theorem split_aux {c ℓ : ℂ} {M : ℝ} (hc0 : c ≠ 0) (hc : ‖c‖ ≤ 1 / 64) {H₁ H₂ : ℂ → ℂ} (h₁ : ∀ z : ℂ, ‖c‖ < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ H₁ z)
    (hr : ∀ z : ℂ, ‖c‖ < ‖z‖ → ‖z‖ < 1 → H₁ z = -(ℓ * z) - z ^ 2 / c * H₂ (c / z)) (hM₁ : ∀ z : ℂ, ‖z‖ = 7 / 8 → ‖H₁ z‖ ≤ M) (hM₂ : ∀ z : ℂ, ‖z‖ = 7 / 8 → ‖H₂ z‖ ≤ M) {z : ℂ} (h1 : 8 / 7 * ‖c‖ < ‖z‖) (h2 : ‖z‖ < 7 / 8) :
    ‖cauchyDiff (7 / 8) H₁ z‖ ≤ ‖z‖ / (7 / 8 - ‖z‖) * M ∧ ‖H₁ z - cauchyDiff (7 / 8) H₁ z‖ ≤ ‖z‖ / (‖z‖ - 8 / 7 * ‖c‖) * (8 / 7 * ‖c‖ * (‖ℓ‖ + 8 / 7 * M)) := by
  have c0 : 0 < ‖c‖ := norm_pos_iff.2 hc0
  refine ⟨norm_cauchyDiff_le (by norm_num) hM₁ (by linarith) fun ζ hζ => ?_, ?_⟩
  · have := norm_sub_norm_le ζ z; linarith
  have hρ : (0 : ℝ) < 8 / 7 * ‖c‖ := by positivity
  have e := eq_cauchyDiff_sub (R := 7 / 8) hρ (fun ζ h3 h4 => h₁ ζ (by linarith) (by linarith)) h1 h2
  rw [show H₁ z - cauchyDiff (7 / 8) H₁ z = -cauchyDiff (8 / 7 * ‖c‖) H₁ z by linear_combination e, norm_neg]
  refine norm_cauchyDiff_le hρ (fun ζ hζ => ?_) (by linarith) fun ζ hζ => ?_
  · -- on the small circle `|c / ζ| = 7/8`
    have h3 : ‖c / ζ‖ = 7 / 8 := by rw [norm_div, hζ]; field_simp
    have h4 := hM₂ _ h3
    rw [hr ζ (by rw [hζ]; linarith) (by rw [hζ]; linarith)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, norm_div, norm_pow, hζ]
    have h5 : (8 / 7 * ‖c‖) ^ 2 / ‖c‖ = 8 / 7 * ‖c‖ * (8 / 7) := by field_simp
    rw [h5]
    have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 8 / 7 * ‖c‖ * (8 / 7) by positivity)
    linarith
  · have := norm_sub_norm_le z ζ
    rw [norm_sub_rev] at this; linarith

/-- **The two sides of a neck.** Let `H₁`, `H₂` be holomorphic on the ring `|c| < |z| < 1`, with `H₂(w) = -ℓ w - (w² / c) H₁(c / w)`, and `|H₁|, |H₂| ≤ M` on the circle `|z| = 7/8`. Then `G_i = cauchyDiff (7/8) H_i`, which is holomorphic for `|z| < 7/8` and zero at `0`, satisfies `|H_i - G_i| ≤ 15 |c| M` for `1/2 ≤ |z|`. -/
theorem neck_split {c ℓ : ℂ} {M : ℝ} (hc0 : c ≠ 0) (hc : ‖c‖ ≤ 1 / 64) {H₁ H₂ : ℂ → ℂ} (h₁ : ∀ z : ℂ, ‖c‖ < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ H₁ z) (h₂ : ∀ z : ℂ, ‖c‖ < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ H₂ z)
    (hr : ∀ w : ℂ, ‖c‖ < ‖w‖ → ‖w‖ < 1 → H₂ w = -(ℓ * w) - w ^ 2 / c * H₁ (c / w)) (hM₁ : ∀ z : ℂ, ‖z‖ = 7 / 8 → ‖H₁ z‖ ≤ M) (hM₂ : ∀ z : ℂ, ‖z‖ = 7 / 8 → ‖H₂ z‖ ≤ M) :
    (∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ < 7 / 8 → ‖H₁ z - cauchyDiff (7 / 8) H₁ z‖ ≤ 15 * ‖c‖ * M) ∧ ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ < 7 / 8 → ‖H₂ z - cauchyDiff (7 / 8) H₂ z‖ ≤ 15 * ‖c‖ * M := by
  have c0 : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM₁ (7 / 8 : ℝ) (by rw [norm_real]; norm_num))
  -- the relation is symmetric
  have hr' : ∀ z : ℂ, ‖c‖ < ‖z‖ → ‖z‖ < 1 → H₁ z = -(ℓ * z) - z ^ 2 / c * H₂ (c / z) := fun z h3 h4 => by
    have z0 : z ≠ 0 := norm_pos_iff.1 (c0.trans h3)
    rw [hr (c / z) (by rw [norm_div, lt_div_iff₀ (c0.trans h3)]; nlinarith) (by rw [norm_div, div_lt_one (c0.trans h3)]; exact h3), div_div_cancel₀ hc0]
    field_simp
    ring
  -- the bound of `ℓ`, on the circle `|z|² = |c|`
  have hL : ‖ℓ‖ ≤ 5 * M := by
    set s := Real.sqrt ‖c‖ with hs
    have s0 : 0 < s := Real.sqrt_pos.2 c0
    have ss : s * s = ‖c‖ := Real.mul_self_sqrt c0.le
    have s1 : s ≤ 1 / 8 := by nlinarith
    have n1 : ‖(s : ℂ)‖ = s := by rw [norm_real, Real.norm_of_nonneg s0.le]
    have sC : (s : ℂ) ≠ 0 := norm_pos_iff.1 (n1.symm ▸ s0)
    have n2 : ‖c / (s : ℂ)‖ = s := by rw [norm_div, n1, ← ss, mul_div_assoc, div_self s0.ne', mul_one]
    have k1 : 8 / 7 * ‖c‖ < s := by nlinarith
    have k2 : ‖c‖ < s := by linarith
    -- both quotients `H_i / z` are bounded there
    have key : ∀ {H H' : ℂ → ℂ} {z : ℂ}, ‖z‖ = s → (∀ z : ℂ, ‖c‖ < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ H z) → (∀ z : ℂ, ‖c‖ < ‖z‖ → ‖z‖ < 1 → H z = -(ℓ * z) - z ^ 2 / c * H' (c / z)) → (∀ z : ℂ, ‖z‖ = 7 / 8 → ‖H z‖ ≤ M) → (∀ z : ℂ, ‖z‖ = 7 / 8 → ‖H' z‖ ≤ M) →
        ‖H z‖ ≤ s * (4 / 3 * M + 1 / 6 * (‖ℓ‖ + 8 / 7 * M)) := fun {H H' z} hz hH hrH hm hm' => by
      obtain ⟨b1, b2⟩ := split_aux (z := z) hc0 hc hH hrH hm hm' (by rw [hz]; exact k1) (by rw [hz]; linarith)
      rw [hz] at b1 b2
      have b3 : s / (7 / 8 - s) ≤ s * (4 / 3) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have b4 : s / (s - 8 / 7 * ‖c‖) * (8 / 7 * ‖c‖) ≤ s * (1 / 6) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith), ← ss]; nlinarith [mul_pos s0 s0]
      have b5 : 0 ≤ ‖ℓ‖ + 8 / 7 * M := by positivity
      calc ‖H z‖ = ‖cauchyDiff (7 / 8) H z + (H z - cauchyDiff (7 / 8) H z)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ s * (4 / 3) * M + s * (1 / 6) * (‖ℓ‖ + 8 / 7 * M) := add_le_add (b1.trans (mul_le_mul_of_nonneg_right b3 hM0)) (b2.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right b4 b5))
        _ = _ := by ring
    have a1 := key n1 h₁ hr' hM₁ hM₂
    have a2 := key n2 h₂ hr hM₂ hM₁
    have e := hr' (s : ℂ) (by rw [n1]; exact k2) (by rw [n1]; linarith)
    have e' : ℓ * (s : ℂ) = -H₁ s - (s : ℂ) ^ 2 / c * H₂ (c / s) := by linear_combination e
    have a3 : ‖ℓ‖ * s ≤ ‖H₁ s‖ + ‖H₂ (c / s)‖ := by
      calc ‖ℓ‖ * s = ‖ℓ * (s : ℂ)‖ := by rw [norm_mul, n1]
        _ ≤ ‖-H₁ s‖ + ‖(s : ℂ) ^ 2 / c * H₂ (c / s)‖ := by rw [e']; exact norm_sub_le _ _
        _ = _ := by rw [norm_neg, norm_mul, norm_div, norm_pow, n1, ← ss, sq, div_self (mul_pos s0 s0).ne', one_mul]
    have a4 : ‖ℓ‖ * s ≤ (2 * (4 / 3 * M + 1 / 6 * (‖ℓ‖ + 8 / 7 * M))) * s := by linarith
    have a5 := le_of_mul_le_mul_right a4 s0
    linarith
  have fin : ∀ {H H' : ℂ → ℂ}, (∀ z : ℂ, ‖c‖ < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ H z) → (∀ z : ℂ, ‖c‖ < ‖z‖ → ‖z‖ < 1 → H z = -(ℓ * z) - z ^ 2 / c * H' (c / z)) → (∀ z : ℂ, ‖z‖ = 7 / 8 → ‖H z‖ ≤ M) → (∀ z : ℂ, ‖z‖ = 7 / 8 → ‖H' z‖ ≤ M) →
      ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ < 7 / 8 → ‖H z - cauchyDiff (7 / 8) H z‖ ≤ 15 * ‖c‖ * M := fun {H H'} hH hrH hm hm' z h3 h4 => by
    refine (split_aux hc0 hc hH hrH hm hm' (by linarith) h4).2.trans ?_
    have b1 : ‖z‖ / (‖z‖ - 8 / 7 * ‖c‖) ≤ 28 / 27 := by rw [div_le_iff₀ (by linarith)]; linarith
    have b2 : 8 / 7 * ‖c‖ * (‖ℓ‖ + 8 / 7 * M) ≤ 8 / 7 * ‖c‖ * (43 / 7 * M) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine (mul_le_mul b1 b2 (by positivity) (by norm_num)).trans ?_
    have b3 : 0 ≤ ‖c‖ * M := by positivity
    linarith
  exact ⟨fin h₁ hr' hM₁ hM₂, fin h₂ hr hM₂ hM₁⟩

end SFT
