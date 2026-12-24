import Mathlib

/-!
# Holomorphic embeddings of long cylinders

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 2.59 and
Remark 2.60 (pp. 58–59), Appendix 5.2; the behaviour of holomorphic embeddings of the necks
`[0, R] × S¹` as `R → ∞`.

A map of cylinders is given by a lift `f : ℂ → ℂ`, `z = s + i t`, with `f(z + i) = f(z) + i`
(degree one), and it is injective if `f` is injective modulo `i ℤ` (`InjModI`).  The function
`f(z) - z` is `i`-periodic and holomorphic.

## Main results

* `annulus_estimate`: the Laurent splitting on an annulus: a holomorphic function differs from its
  zeroth Laurent coefficient by the oscillations on the two boundary circles, with the weights of
  the geometric series.
* **`cylinder_estimate`**: for `h` holomorphic and `i`-periodic on `s₀ ≤ Re z ≤ s₁` there is a
  constant `c` with
  `‖h(z) - c‖ ≤ m₀ / (e^{2π(s - s₀)} - 1) + m₁ / (e^{2π(s₁ - s)} - 1)`,
  `m₀`, `m₁` bounds of `h` up to constants on the two boundary circles.
* **`norm_deriv_le_of_injModI`**: `‖f'(z)‖ ≤ 128 / r` for a holomorphic `f`, injective modulo `i ℤ` on
  the disc of radius `r ≤ 1/2` about `z` (a covering argument: the image cannot contain a disc of
  radius `> 1/2`).
* **`exists_const_norm_sub_le`**: there are constants `C_j`, independent of `R` and `f`, such that
  every holomorphic embedding `f` of `(0, R) × S¹` of degree one satisfies, for some `c ∈ ℂ`,
  `‖∂^j (f(z) - z - c)‖ ≤ C_j (e^{-2π s} + e^{-2π (R - s)})` for `1 ≤ s ≤ R - 1`.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped Real

noncomputable section

namespace GWMemoir.General

/-! ## 1. The Laurent splitting on an annulus -/

/-- **The Laurent splitting.** -/
theorem annulus_estimate {r R : ℝ} (hr : 0 < r) (hrR : r < R) {H : ℂ → ℂ}
    (hc : ContinuousOn H (closedBall 0 R \ ball 0 r))
    (hd : ∀ z ∈ ball (0 : ℂ) R \ closedBall 0 r, DifferentiableAt ℂ H z) :
    ∃ c : ℂ, ∀ (a b : ℂ) (m n : ℝ), (∀ z ∈ sphere (0 : ℂ) R, ‖H z - a‖ ≤ m) →
      (∀ z ∈ sphere (0 : ℂ) r, ‖H z - b‖ ≤ n) → ∀ w : ℂ, r < ‖w‖ → ‖w‖ < R →
        ‖H w - c‖ ≤ m * (‖w‖ / (R - ‖w‖)) + n * (r / (‖w‖ - r)) := by
  have hR : 0 < R := hr.trans hrR
  have h2pi : (2 * (π : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  have hsR : sphere (0 : ℂ) R ⊆ closedBall 0 R \ ball 0 r := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
    exact ⟨hz.le, by rw [hz]; exact hrR.le⟩
  have hsr : sphere (0 : ℂ) r ⊆ closedBall 0 R \ ball 0 r := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
    exact ⟨by rw [hz]; exact hrR.le, hz.ge⟩
  have hne0 : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 r, z ≠ 0 := fun z hz h0 => by
    apply hz.2; rw [h0]; exact mem_ball_self hr
  -- the zeroth coefficient, on both circles
  have hJ : (∮ z in C(0, R), H z * z⁻¹) = ∮ z in C(0, r), H z * z⁻¹ := by
    refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hrR.le
      countable_empty (hc.mul (continuousOn_inv₀.mono fun z hz => hne0 z hz)) ?_
    rintro z ⟨hz, -⟩
    have hz0 : z ≠ 0 := by
      rintro rfl; exact hz.2 (mem_closedBall_self hr.le)
    exact (hd z hz).mul (differentiableAt_inv hz0)
  refine ⟨(2 * π * Complex.I)⁻¹ * ∮ z in C(0, R), H z * z⁻¹, fun a b m n hm hn w hw1 hw2 => ?_⟩
  set J := ∮ z in C(0, R), H z * z⁻¹ with hJdef
  have hwA : w ∈ ball (0 : ℂ) R \ closedBall 0 r := by
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_le]; exact ⟨hw2, hw1⟩
  have hwR : ∀ z ∈ sphere (0 : ℂ) R, z ≠ w := fun z hz h0 => by
    rw [mem_sphere_zero_iff_norm] at hz; rw [h0] at hz; linarith
  have hwr : ∀ z ∈ sphere (0 : ℂ) r, z ≠ w := fun z hz h0 => by
    rw [mem_sphere_zero_iff_norm] at hz; rw [h0] at hz; linarith
  -- the Cauchy formula on the annulus
  have hI : (∮ z in C(0, R), dslope H w z) = ∮ z in C(0, r), dslope H w z := by
    have hopen : IsOpen (ball (0 : ℂ) R \ closedBall 0 r) := isOpen_ball.sdiff isClosed_closedBall
    refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hrR.le
      (countable_singleton w) ?_ ?_
    · refine (continuousOn_dslope ?_).2 ⟨hc, hd w hwA⟩
      exact mem_of_superset (hopen.mem_nhds hwA)
        (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall)
    · rintro z ⟨hz, hzw⟩
      exact (differentiableAt_dslope_of_ne hzw).2 (hd z hz)
  -- continuity on the circles
  have cR : ContinuousOn H (sphere 0 R) := hc.mono hsR
  have cr : ContinuousOn H (sphere 0 r) := hc.mono hsr
  have iR : ContinuousOn (fun z : ℂ => (z - w)⁻¹) (sphere 0 R) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => sub_ne_zero.2 (hwR z hz)
  have ir : ContinuousOn (fun z : ℂ => (z - w)⁻¹) (sphere 0 r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => sub_ne_zero.2 (hwr z hz)
  have jR : ContinuousOn (fun z : ℂ => z⁻¹) (sphere 0 R) :=
    continuousOn_inv₀.mono fun z hz => hne0 z (hsR hz)
  have v1 : (∮ z in C(0, R), (z - w)⁻¹) = 2 * π * Complex.I :=
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.2 hw2)
  have v2 : (∮ z in C(0, R), (z : ℂ)⁻¹) = 2 * π * Complex.I := by
    have := circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hR : (0 : ℂ) ∈ ball 0 R)
    simpa using this
  have v3 : (∮ z in C(0, r), (z - w)⁻¹) = 0 := by
    have hz : ∀ z ∈ closedBall (0 : ℂ) r, z - w ≠ 0 := fun z hz h0 => by
      rw [mem_closedBall_zero_iff] at hz; rw [sub_eq_zero.1 h0] at hz; linarith
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      ((continuousOn_id.sub continuousOn_const).inv₀ hz) ?_
    rintro z ⟨h1, -⟩
    exact (differentiableAt_id.sub_const w).inv (hz z (ball_subset_closedBall h1))
  -- the outer integral
  have e1 : (∮ z in C(0, R), (H z - a) * ((z - w)⁻¹ - z⁻¹)) =
      (∮ z in C(0, R), dslope H w z) + 2 * π * Complex.I * H w - J := by
    have h1 : ∀ z ∈ sphere (0 : ℂ) R, (H z - a) * ((z - w)⁻¹ - z⁻¹) =
        (dslope H w z + (H w - a) * (z - w)⁻¹) - (H z * z⁻¹ - a * z⁻¹) := fun z hz => by
      rw [dslope_of_ne H (hwR z hz), slope_def_field]
      have : z - w ≠ 0 := sub_ne_zero.2 (hwR z hz)
      have : z ≠ 0 := hne0 z (hsR hz)
      field_simp; ring
    have cd : ContinuousOn (dslope H w) (sphere 0 R) := by
      refine ContinuousOn.congr (f := fun z => (z - w)⁻¹ * (H z - H w))
        (iR.mul (cR.sub continuousOn_const)) fun z hz => ?_
      rw [dslope_of_ne H (hwR z hz), slope_def_field, div_eq_inv_mul]
    rw [circleIntegral.integral_congr hR.le h1, circleIntegral.integral_sub,
      circleIntegral.integral_add, circleIntegral.integral_const_mul, circleIntegral.integral_sub,
      circleIntegral.integral_const_mul, v1, v2, ← hJdef]
    · ring
    · exact (cR.mul jR).circleIntegrable hR.le
    · exact (continuousOn_const.mul jR).circleIntegrable hR.le
    · exact cd.circleIntegrable hR.le
    · exact (continuousOn_const.mul iR).circleIntegrable hR.le
    · exact (cd.add (continuousOn_const.mul iR)).circleIntegrable hR.le
    · exact ((cR.mul jR).sub (continuousOn_const.mul jR)).circleIntegrable hR.le
  have e2 : (∮ z in C(0, r), (H z - b) * (z - w)⁻¹) = ∮ z in C(0, r), dslope H w z := by
    have h1 : ∀ z ∈ sphere (0 : ℂ) r, (H z - b) * (z - w)⁻¹ =
        dslope H w z + (H w - b) * (z - w)⁻¹ := fun z hz => by
      rw [dslope_of_ne H (hwr z hz), slope_def_field]
      have : z - w ≠ 0 := sub_ne_zero.2 (hwr z hz)
      field_simp; ring
    have cd : ContinuousOn (dslope H w) (sphere 0 r) := by
      refine ContinuousOn.congr (f := fun z => (z - w)⁻¹ * (H z - H w))
        (ir.mul (cr.sub continuousOn_const)) fun z hz => ?_
      rw [dslope_of_ne H (hwr z hz), slope_def_field, div_eq_inv_mul]
    rw [circleIntegral.integral_congr hr.le h1, circleIntegral.integral_add,
      circleIntegral.integral_const_mul, v3, mul_zero, add_zero]
    · exact cd.circleIntegrable hr.le
    · exact (continuousOn_const.mul ir).circleIntegrable hr.le
  have key : H w - (2 * π * Complex.I)⁻¹ * J = (2 * π * Complex.I)⁻¹ *
      ((∮ z in C(0, R), (H z - a) * ((z - w)⁻¹ - z⁻¹)) -
        ∮ z in C(0, r), (H z - b) * (z - w)⁻¹) := by
    rw [e1, e2, hI]; field_simp; ring
  have hw0 : 0 < ‖w‖ := hr.trans hw1
  have b1 : ‖∮ z in C(0, R), (H z - a) * ((z - w)⁻¹ - z⁻¹)‖ ≤
      2 * π * R * (m * (‖w‖ / (R * (R - ‖w‖)))) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hR.le fun z hz => ?_
    have hz' : ‖z‖ = R := mem_sphere_zero_iff_norm.1 hz
    have hz0 : z ≠ 0 := hne0 z (hsR hz)
    have hzw : z - w ≠ 0 := sub_ne_zero.2 (hwR z hz)
    have h1 : (z - w)⁻¹ - z⁻¹ = w * (z * (z - w))⁻¹ := by field_simp; ring
    have h2 : R - ‖w‖ ≤ ‖z - w‖ := by rw [← hz']; exact norm_sub_norm_le z w
    rw [h1, norm_mul, norm_mul, norm_inv, norm_mul, hz', ← div_eq_mul_inv]
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm z hz)
    have h3 : 0 < R - ‖w‖ := by linarith
    gcongr
    exact hm z hz
  have b2 : ‖∮ z in C(0, r), (H z - b) * (z - w)⁻¹‖ ≤ 2 * π * r * (n * (‖w‖ - r)⁻¹) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun z hz => ?_
    have hz' : ‖z‖ = r := mem_sphere_zero_iff_norm.1 hz
    have h2 : ‖w‖ - r ≤ ‖z - w‖ := by
      rw [← hz', norm_sub_rev]; exact norm_sub_norm_le w z
    rw [norm_mul, norm_inv]
    have hn0 : 0 ≤ n := (norm_nonneg _).trans (hn z hz)
    have h3 : 0 < ‖w‖ - r := by linarith
    gcongr
    exact hn z hz
  rw [key, norm_mul, norm_inv]
  have e2pi : ‖(2 * (π : ℂ) * Complex.I)‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    simp
  rw [e2pi]
  have h3 : 0 < R - ‖w‖ := by linarith
  have h4 : 0 < ‖w‖ - r := by linarith
  calc _ ≤ (2 * π)⁻¹ * (2 * π * R * (m * (‖w‖ / (R * (R - ‖w‖)))) +
        2 * π * r * (n * (‖w‖ - r)⁻¹)) := by
        have := Real.pi_pos
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add b1 b2)
    _ = _ := by
        have := Real.pi_pos
        field_simp

/-! ## 2. Periodic holomorphic functions on cylinders -/

/-- **The estimate on a cylinder.** -/
theorem cylinder_estimate {s₀ s₁ : ℝ} (hs : s₀ < s₁) {h : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hsub : ∀ z : ℂ, s₀ ≤ z.re → z.re ≤ s₁ → z ∈ Ω) (hh : DifferentiableOn ℂ h Ω)
    (hper : ∀ z : ℂ, s₀ ≤ z.re → z.re ≤ s₁ → h (z + Complex.I) = h z) :
    ∃ c : ℂ, ∀ (a b : ℂ) (m n : ℝ), (∀ z : ℂ, z.re = s₀ → ‖h z - a‖ ≤ m) →
      (∀ z : ℂ, z.re = s₁ → ‖h z - b‖ ≤ n) → ∀ z : ℂ, s₀ < z.re → z.re < s₁ →
        ‖h z - c‖ ≤ m / (Real.exp (2 * π * (z.re - s₀)) - 1) +
          n / (Real.exp (2 * π * (s₁ - z.re)) - 1) := by
  classical
  -- the periodic function `ζ ↦ h(-iζ)`, `Im ζ = Re z`, cut off outside the strip
  set f : ℂ → ℂ := fun ζ => if s₀ ≤ ζ.im ∧ ζ.im ≤ s₁ then h (-Complex.I * ζ) else 0 with hf
  have hfper : Function.Periodic f ((1 : ℝ) : ℂ) := by
    intro ζ
    have him : (ζ + ((1 : ℝ) : ℂ)).im = ζ.im := by simp
    simp only [hf, him]
    split_ifs with hc
    · have hre : (-Complex.I * (ζ + ((1 : ℝ) : ℂ))).re = ζ.im := by simp
      have := hper (-Complex.I * (ζ + ((1 : ℝ) : ℂ))) (by rw [hre]; exact hc.1)
        (by rw [hre]; exact hc.2)
      rw [← this]
      congr 1
      push_cast; ring
    · rfl
  set H := Function.Periodic.cuspFunction 1 f with hH
  have hHq : ∀ ζ, H (Function.Periodic.qParam 1 ζ) = f ζ :=
    Function.Periodic.eq_cuspFunction one_ne_zero hfper
  have hq : ∀ ζ : ℂ, ‖Function.Periodic.qParam 1 ζ‖ = Real.exp (-2 * π * ζ.im) := fun ζ => by
    rw [Function.Periodic.norm_qParam, div_one]
  -- every `w ≠ 0` is a value of `q`
  have hsurj : ∀ w : ℂ, w ≠ 0 → ∃ ζ, Function.Periodic.qParam 1 ζ = w := fun w hw =>
    ⟨Function.Periodic.invQParam 1 w, Function.Periodic.qParam_right_inv one_ne_zero hw⟩
  set r := Real.exp (-2 * π * s₁) with hr
  set R := Real.exp (-2 * π * s₀) with hR
  have hr0 : 0 < r := Real.exp_pos _
  have hrR : r < R := Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have him_le : ∀ {ζ : ℂ} {s : ℝ}, ‖Function.Periodic.qParam 1 ζ‖ ≤ Real.exp (-2 * π * s) ↔
      s ≤ ζ.im := fun {ζ s} => by
    rw [hq, Real.exp_le_exp]
    constructor
    · intro h1; nlinarith [Real.pi_pos]
    · intro h1; nlinarith [Real.pi_pos]
  have him_ge : ∀ {ζ : ℂ} {s : ℝ}, Real.exp (-2 * π * s) ≤ ‖Function.Periodic.qParam 1 ζ‖ ↔
      ζ.im ≤ s := fun {ζ s} => by
    rw [hq, Real.exp_le_exp]
    constructor
    · intro h1; nlinarith [Real.pi_pos]
    · intro h1; nlinarith [Real.pi_pos]
  -- differentiability inside, continuity up to the boundary
  have hdiff : ∀ ζ : ℂ, s₀ < ζ.im → ζ.im < s₁ → DifferentiableAt ℂ f ζ := fun ζ h1 h2 => by
    have hz : -Complex.I * ζ ∈ Ω := hsub _ (by simpa using h1.le) (by simpa using h2.le)
    have h3 : DifferentiableAt ℂ (fun ζ => h (-Complex.I * ζ)) ζ :=
      (hh.differentiableAt (hΩ.mem_nhds hz)).comp ζ (differentiableAt_id.const_mul _)
    refine h3.congr_of_eventuallyEq ?_
    have ho : IsOpen {ζ : ℂ | s₀ < ζ.im ∧ ζ.im < s₁} :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)
    filter_upwards [ho.mem_nhds ⟨h1, h2⟩] with y hy
    simp only [hf, if_pos (show s₀ ≤ y.im ∧ y.im ≤ s₁ from ⟨hy.1.le, hy.2.le⟩)]
  -- a function holomorphic near the closed annulus with the same values there
  have hloc : ∀ w ∈ closedBall (0 : ℂ) R \ ball 0 r, ContinuousWithinAt H
      (closedBall (0 : ℂ) R \ ball 0 r) w := by
    intro w hw
    have hw0 : w ≠ 0 := fun h0 => hw.2 (by rw [h0]; exact mem_ball_self hr0)
    obtain ⟨ζ, rfl⟩ := hsurj w hw0
    have hw1 : ‖Function.Periodic.qParam 1 ζ‖ ≤ R := mem_closedBall_zero_iff.1 hw.1
    have hw2 : r ≤ ‖Function.Periodic.qParam 1 ζ‖ := by
      have := hw.2; rwa [mem_ball_zero_iff, not_lt] at this
    have h1 := him_le.1 hw1
    have h2 := him_ge.1 hw2
    have hz : -Complex.I * ζ ∈ Ω := hsub _ (by simpa using h1) (by simpa using h2)
    -- the local inverse of `q`
    have hqd : HasStrictDerivAt (Function.Periodic.qParam 1)
        (Function.Periodic.qParam 1 ζ * (2 * π * Complex.I)) ζ := by
      have h3 : HasStrictDerivAt (fun ζ : ℂ => Complex.exp (2 * π * Complex.I * ζ))
          (Complex.exp (2 * π * Complex.I * ζ) * (2 * π * Complex.I)) ζ := by
        have := ((hasStrictDerivAt_id ζ).const_mul (2 * π * Complex.I)).cexp
        simpa using this
      have e : (Function.Periodic.qParam 1) =
          fun ζ : ℂ => Complex.exp (2 * π * Complex.I * ζ) := by
        funext ζ; simp [Function.Periodic.qParam]
      rw [e]; exact h3
    have hne : Function.Periodic.qParam 1 ζ * (2 * π * Complex.I) ≠ 0 :=
      mul_ne_zero hw0 Complex.two_pi_I_ne_zero
    set g := hqd.localInverse _ _ _ hne with hg
    have hgc : ContinuousAt g (Function.Periodic.qParam 1 ζ) :=
      (hqd.to_localInverse hne).hasDerivAt.continuousAt
    have hg0 : g (Function.Periodic.qParam 1 ζ) = ζ :=
      (hqd.hasStrictFDerivAt_equiv hne).localInverse_apply_image
    have hgr : ∀ᶠ w in 𝓝 (Function.Periodic.qParam 1 ζ), Function.Periodic.qParam 1 (g w) = w :=
      (hqd.hasStrictFDerivAt_equiv hne).eventually_right_inverse
    have hcont : ContinuousAt (fun w => h (-Complex.I * g w)) (Function.Periodic.qParam 1 ζ) := by
      have h4 : ContinuousAt h (-Complex.I * g (Function.Periodic.qParam 1 ζ)) := by
        rw [hg0]; exact (hh.differentiableAt (hΩ.mem_nhds hz)).continuousAt
      have h5 : ContinuousAt (fun w => -Complex.I * g w) (Function.Periodic.qParam 1 ζ) :=
        ContinuousAt.mul continuousAt_const hgc
      exact ContinuousAt.comp (f := fun w => -Complex.I * g w) h4 h5
    refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hgr] with w hw' hgw
      have hw1' : ‖w‖ ≤ R := mem_closedBall_zero_iff.1 hw'.1
      have hw2' : r ≤ ‖w‖ := by have := hw'.2; rwa [mem_ball_zero_iff, not_lt] at this
      rw [← hgw] at hw1' hw2'
      conv_lhs => rw [← hgw]
      rw [hHq]
      simp only [hf, if_pos (show s₀ ≤ (g w).im ∧ (g w).im ≤ s₁ from
        ⟨him_le.1 hw1', him_ge.1 hw2'⟩)]
    · rw [hHq, hg0]
      simp only [hf, if_pos (show s₀ ≤ ζ.im ∧ ζ.im ≤ s₁ from ⟨h1, h2⟩)]
  obtain ⟨c, hc⟩ := annulus_estimate hr0 hrR (H := H) hloc (by
    intro w hw
    have hw0 : w ≠ 0 := fun h0 => hw.2 (by rw [h0]; exact mem_closedBall_self hr0.le)
    obtain ⟨ζ, rfl⟩ := hsurj w hw0
    refine Function.Periodic.differentiableAt_cuspFunction one_ne_zero hfper (hdiff ζ ?_ ?_)
    · have h1 := mem_ball_zero_iff.1 hw.1
      by_contra h2
      exact absurd (him_ge.2 (not_lt.1 h2)) (not_le.2 h1)
    · have h1 : r < ‖Function.Periodic.qParam 1 ζ‖ := by
        have := hw.2; rwa [mem_closedBall_zero_iff, not_le] at this
      by_contra h2
      exact absurd (him_le.2 (not_lt.1 h2)) (not_le.2 h1))
  have hval : ∀ z : ℂ, s₀ ≤ z.re → z.re ≤ s₁ →
      H (Function.Periodic.qParam 1 (Complex.I * z)) = h z := fun z h1 h2 => by
    rw [hHq]
    have : (Complex.I * z).im = z.re := by simp
    simp only [hf, this, if_pos (show s₀ ≤ z.re ∧ z.re ≤ s₁ from ⟨h1, h2⟩)]
    congr 1
    rw [← mul_assoc]; simp
  refine ⟨c, fun a b m n hm hn z hz1 hz2 => ?_⟩
  have hsph : ∀ s, (s = s₀ ∨ s = s₁) → ∀ w ∈ sphere (0 : ℂ) (Real.exp (-2 * π * s)),
      ∃ z : ℂ, z.re = s ∧ H w = h z := by
    intro s hss w hw
    have hw1 : ‖w‖ = Real.exp (-2 * π * s) := mem_sphere_zero_iff_norm.1 hw
    have hw0 : w ≠ 0 := by
      rintro rfl; rw [norm_zero] at hw1; exact (Real.exp_pos _).ne hw1
    obtain ⟨ζ, rfl⟩ := hsurj w hw0
    have him : ζ.im = s := le_antisymm (him_ge.1 hw1.ge) (him_le.1 hw1.le)
    have hre : (-Complex.I * ζ).re = ζ.im := by simp
    refine ⟨-Complex.I * ζ, by rw [hre, him], ?_⟩
    have := hval (-Complex.I * ζ) (by rw [hre, him]; rcases hss with rfl | rfl <;> linarith)
      (by rw [hre, him]; rcases hss with rfl | rfl <;> linarith)
    rw [← this]; congr 2
    rw [← mul_assoc]; simp
  have h1 := hc a b m n
    (fun w hw => by obtain ⟨z, hz, e⟩ := hsph s₀ (Or.inl rfl) w hw; rw [e]; exact hm z hz)
    (fun w hw => by obtain ⟨z, hz, e⟩ := hsph s₁ (Or.inr rfl) w hw; rw [e]; exact hn z hz)
    (Function.Periodic.qParam 1 (Complex.I * z))
  have hnorm : ‖Function.Periodic.qParam 1 (Complex.I * z)‖ = Real.exp (-2 * π * z.re) := by
    rw [hq]; congr 2; simp
  rw [hnorm, hval z hz1.le hz2.le] at h1
  have h2 := h1 (Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos]))
    (Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos]))
  refine h2.trans (le_of_eq ?_)
  have hE := Real.exp_pos (-2 * π * z.re)
  have x1 : R = Real.exp (-2 * π * z.re) * Real.exp (2 * π * (z.re - s₀)) := by
    rw [hR, ← Real.exp_add]; congr 1; ring
  have x2 : Real.exp (-2 * π * z.re) = r * Real.exp (2 * π * (s₁ - z.re)) := by
    rw [hr, ← Real.exp_add]; congr 1; ring
  have y1 : 1 < Real.exp (2 * π * (z.re - s₀)) :=
    Real.one_lt_exp_iff.2 (mul_pos (by positivity) (by linarith))
  have y2 : 1 < Real.exp (2 * π * (s₁ - z.re)) :=
    Real.one_lt_exp_iff.2 (mul_pos (by positivity) (by linarith))
  congr 1
  · rw [x1, div_eq_mul_inv m]
    congr 1
    have : Real.exp (2 * π * (z.re - s₀)) - 1 ≠ 0 := by linarith
    field_simp
  · rw [x2, div_eq_mul_inv n]
    congr 1
    have : Real.exp (2 * π * (s₁ - z.re)) - 1 ≠ 0 := by linarith
    field_simp

/-! ## 3. Embeddings: the bound of the derivative -/

/-- `f` is injective on `S` modulo `i ℤ`. -/
def InjModI (S : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ k : ℤ, f x = f y + k * Complex.I → ∃ k' : ℤ, x = y + k' * Complex.I

lemma InjModI.mono {S T : Set ℂ} {f : ℂ → ℂ} (h : InjModI T f) (hST : S ⊆ T) : InjModI S f :=
  fun x hx y hy k e => h x (hST hx) y (hST hy) k e

/-- **The bound of the derivative of an embedding into the cylinder.** -/
theorem norm_deriv_le_of_injModI {f : ℂ → ℂ} {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hf : DifferentiableOn ℂ f (ball z₀ ρ)) (hinj : InjModI (ball z₀ ρ) f) :
    ‖deriv f z₀‖ ≤ 128 / ρ := by
  set r := ρ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hsub : closedBall z₀ r ⊆ ball z₀ ρ := closedBall_subset_ball (by rw [hr]; linarith)
  have hfd : DifferentiableOn ℂ (deriv f) (ball z₀ ρ) := hf.deriv isOpen_ball
  by_cases h0 : deriv f z₀ = 0
  · rw [h0, norm_zero]; positivity
  -- the maximum of `(r - |z - z₀|) |f'(z)|`
  obtain ⟨a, haB, ha⟩ := (isCompact_closedBall z₀ r).exists_isMaxOn ⟨z₀, mem_closedBall_self hr0.le⟩
    (f := fun z => (r - dist z z₀) * ‖deriv f z‖)
    ((continuousOn_const.sub (continuous_id.dist continuous_const).continuousOn).mul
      (hfd.continuousOn.mono hsub).norm)
  have hmax : ∀ z ∈ closedBall z₀ r,
      (r - dist z z₀) * ‖deriv f z‖ ≤ (r - dist a z₀) * ‖deriv f a‖ := fun z hz => ha hz
  set d := r - dist a z₀ with hd
  set L := ‖deriv f a‖ with hL
  have hz₀ : r * ‖deriv f z₀‖ ≤ d * L := by
    have := hmax z₀ (mem_closedBall_self hr0.le); simpa using this
  have hdL : 0 < d * L := lt_of_lt_of_le (mul_pos hr0 (norm_pos_iff.2 h0)) hz₀
  have hL0 : 0 < L := by
    rcases (norm_nonneg (deriv f a)).lt_or_eq with h | h
    · exact h
    · rw [hL, ← h, mul_zero] at hdL; exact absurd hdL (lt_irrefl _)
  have hd0 : 0 < d := pos_of_mul_pos_left hdL hL0.le
  have hdr : d ≤ r := by rw [hd]; linarith [dist_nonneg (x := a) (y := z₀)]
  -- in the ball of radius `d/2` about `a` the derivative is at most `2 L`
  have hin : ∀ z ∈ ball a (d / 2), z ∈ closedBall z₀ r ∧ ‖deriv f z‖ ≤ 2 * L := fun z hz => by
    have h1 : dist z z₀ ≤ dist z a + dist a z₀ := dist_triangle _ _ _
    have h2 : dist z a < d / 2 := hz
    have h3 : z ∈ closedBall z₀ r := by rw [mem_closedBall]; linarith
    refine ⟨h3, ?_⟩
    have h4 := hmax z h3
    have h5 : d / 2 ≤ r - dist z z₀ := by linarith
    have h6 : d / 2 * ‖deriv f z‖ ≤ d * L :=
      (mul_le_mul_of_nonneg_right h5 (norm_nonneg _)).trans h4
    by_contra h7
    rw [not_le] at h7
    nlinarith
  set t := d / 16 with ht
  have ht0 : 0 < t := by positivity
  have hball : ball a (d / 2) ⊆ ball z₀ ρ := fun z hz => hsub (hin z hz).1
  have hdd : ∀ y ∈ closedBall a t, ‖deriv (deriv f) y‖ ≤ 8 * L / d := fun y hy => by
    have hy' : dist y a ≤ t := hy
    have hcb : closedBall y (d / 4) ⊆ ball a (d / 2) := fun z hz => by
      have hz' : dist z y ≤ d / 4 := hz
      rw [mem_ball]
      calc dist z a ≤ dist z y + dist y a := dist_triangle _ _ _
        _ < d / 2 := by rw [ht] at hy'; linarith
    have h1 : DiffContOnCl ℂ (deriv f) (ball y (d / 4)) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ (by positivity)]
      exact hfd.mono (hcb.trans hball)
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) h1
      fun z hz => (hin z (hcb (sphere_subset_closedBall hz))).2).trans (le_of_eq ?_)
    field_simp; norm_num
  have hda : ∀ z ∈ closedBall a t, z ∈ ball z₀ ρ := fun z hz =>
    hball (closedBall_subset_ball (by rw [ht]; linarith) hz)
  have hd1 : ∀ z ∈ closedBall a t, ‖deriv f z - deriv f a‖ ≤ L / 2 := fun z hz => by
    have h1 := (convex_closedBall a t).norm_image_sub_le_of_norm_deriv_le (f := deriv f)
      (fun y hy => hfd.differentiableAt (isOpen_ball.mem_nhds (hda y hy))) hdd
      (mem_closedBall_self ht0.le) hz
    refine h1.trans ?_
    have h2 : ‖z - a‖ ≤ t := by rw [← dist_eq_norm]; exact hz
    calc 8 * L / d * ‖z - a‖ ≤ 8 * L / d * t := by gcongr
      _ = L / 2 := by rw [ht]; field_simp; norm_num
  have hsph : ∀ z ∈ sphere a t, d * L / 32 ≤ ‖f z - f a‖ := fun z hz => by
    have hg : ∀ y ∈ closedBall a t, HasDerivAt (fun y => f y - deriv f a * y)
        (deriv f y - deriv f a) y := fun y hy => by
      have h1 := (hf.differentiableAt (isOpen_ball.mem_nhds (hda y hy))).hasDerivAt
      have h2 := h1.fun_sub ((hasDerivAt_id' y).const_mul (deriv f a))
      rwa [mul_one] at h2
    have h1 := (convex_closedBall a t).norm_image_sub_le_of_norm_deriv_le
      (f := fun y => f y - deriv f a * y) (fun y hy => (hg y hy).differentiableAt)
      (fun y hy => by rw [(hg y hy).deriv]; exact hd1 y hy)
      (mem_closedBall_self ht0.le) (sphere_subset_closedBall hz)
    have h2 : ‖z - a‖ = t := by rw [← dist_eq_norm]; exact hz
    rw [h2] at h1
    have h3 : f z - f a = deriv f a * (z - a) +
        ((f z - deriv f a * z) - (f a - deriv f a * a)) := by ring
    have h4 : ‖deriv f a * (z - a)‖ = L * t := by rw [norm_mul, h2]
    have h5 : L * t - L / 2 * t ≤ ‖f z - f a‖ := by
      rw [h3, ← h4]
      have := norm_sub_le (deriv f a * (z - a) +
        ((f z - deriv f a * z) - (f a - deriv f a * a)))
        ((f z - deriv f a * z) - (f a - deriv f a * a))
      rw [add_sub_cancel_right] at this
      linarith
    refine le_trans (le_of_eq ?_) h5
    rw [ht]; ring
  -- the image contains a ball of radius `d L / 64`
  have hda' : HasDerivAt f (deriv f a) a :=
    (hf.differentiableAt (isOpen_ball.mem_nhds (hda a (mem_closedBall_self ht0.le)))).hasDerivAt
  have hfreq : ∃ᶠ z in 𝓝 a, f z ≠ f a := by
    have h1 : ∀ᶠ z in 𝓝[≠] a, f z ≠ f a := hda'.eventually_ne (norm_pos_iff.1 hL0)
    exact (h1.frequently).filter_mono nhdsWithin_le_nhds
  have hdc : DiffContOnCl ℂ f (ball a t) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ ht0.ne']
    exact hf.mono hda
  have himg := hdc.ball_subset_image_closedBall ht0 hsph hfreq
  have hle : d * L ≤ 64 := by
    by_contra hlt
    rw [not_le] at hlt
    have hmem : f a + Complex.I ∈ ball (f a) (d * L / 32 / 2) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_I]; linarith
    obtain ⟨z, hz, hfz⟩ := himg hmem
    obtain ⟨k, hk⟩ := hinj z (hda z hz) a (hda a (mem_closedBall_self ht0.le)) 1
      (by rw [hfz]; push_cast; ring)
    have h1 : ‖z - a‖ ≤ t := by rw [← dist_eq_norm]; exact hz
    have h2 : ‖z - a‖ = |(k : ℝ)| := by
      rw [hk, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast]
    have h3 : |(k : ℝ)| < 1 := by rw [← h2]; rw [ht] at h1; linarith
    have h4 : k = 0 := by
      have : |k| < 1 := by exact_mod_cast h3
      exact Int.abs_lt_one_iff.1 this
    rw [hk, h4] at hfz
    simp at hfz
  have := hz₀.trans hle
  rw [le_div_iff₀ hρ]
  rw [hr] at this
  linarith

/-! ## 4. Embeddings of long cylinders -/

/-- The strip `0 < Re z < R`, a lift of the cylinder `(0, R) × S¹`. -/
def neckStrip (R : ℝ) : Set ℂ := {z | 0 < z.re ∧ z.re < R}

lemma isOpen_neckStrip (R : ℝ) : IsOpen (neckStrip R) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

/-- **A holomorphic embedding of degree one of `(0, R) × S¹` into `ℝ × S¹`**, given by a lift. -/
structure NeckEmbedding (R : ℝ) (f : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ f (neckStrip R)
  per : ∀ z ∈ neckStrip R, f (z + Complex.I) = f z + Complex.I
  inj : InjModI (neckStrip R) f

lemma ball_subset_neckStrip {R r : ℝ} {z : ℂ} (h1 : r ≤ z.re) (h2 : z.re ≤ R - r) :
    ball z r ⊆ neckStrip R := fun y hy => by
  have h3 : |y.re - z.re| < r := by
    refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hy)
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  rw [abs_lt] at h3
  exact ⟨by linarith, by linarith⟩

namespace NeckEmbedding

variable {R : ℝ} {f : ℂ → ℂ}

lemma norm_deriv_le (h : NeckEmbedding R f) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2) {z : ℂ}
    (h1 : r ≤ z.re) (h2 : z.re ≤ R - r) : ‖deriv f z‖ ≤ 128 / r :=
  norm_deriv_le_of_injModI hr hr1 (h.holo.mono (ball_subset_neckStrip h1 h2))
    (h.inj.mono (ball_subset_neckStrip h1 h2))

/-- **Interior bounds of all derivatives**, independent of `R` and `f`. -/
lemma norm_iterate_deriv_le (h : NeckEmbedding R f) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2)
    (j : ℕ) {z : ℂ} (h1 : 2 * r ≤ z.re) (h2 : z.re ≤ R - 2 * r) :
    ‖deriv^[j + 1] f z‖ ≤ j.factorial * (128 / r) / r ^ j := by
  rw [Function.iterate_succ_apply, ← iteratedDeriv_eq_iterate]
  have hcb : ∀ y ∈ closedBall z r, r ≤ y.re ∧ y.re ≤ R - r := fun y hy => by
    have h3 : |y.re - z.re| ≤ r := by
      refine le_trans ?_ (mem_closedBall_iff_norm.1 hy)
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    rw [abs_le] at h3
    exact ⟨by linarith, by linarith⟩
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr ?_ fun y hy => ?_
  · refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hr.ne']
    exact (h.holo.deriv (isOpen_neckStrip R)).mono fun y hy =>
      ⟨by linarith [(hcb y hy).1], by linarith [(hcb y hy).2]⟩
  · have := hcb y (sphere_subset_closedBall hy)
    exact h.norm_deriv_le hr hr1 this.1 this.2

/-- `f` and `z ↦ z` differ by a function of bounded oscillation on the circles. -/
lemma osc_le (h : NeckEmbedding R f) {s : ℝ} (h1 : 1 / 2 ≤ s) (h2 : s ≤ R - 1 / 2) :
    ∀ z : ℂ, z.re = s → ‖(f z - z) - (f s - s)‖ ≤ 257 := by
  have hp : ∀ z ∈ neckStrip R, ∀ k : ℤ, f (z + k * Complex.I) - (z + k * Complex.I) = f z - z := by
    have hn : ∀ n : ℕ, ∀ z ∈ neckStrip R,
        f (z + n * Complex.I) - (z + n * Complex.I) = f z - z := fun n => by
      induction n with
      | zero => intro z _; simp
      | succ n ih =>
        intro z hz
        have hz' : z + n * Complex.I ∈ neckStrip R := by simpa [neckStrip] using hz
        have e : z + ((n + 1 : ℕ) : ℂ) * Complex.I = (z + n * Complex.I) + Complex.I := by
          push_cast; ring
        rw [e, h.per _ hz', ← ih z hz]; ring
    intro z hz k
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact_mod_cast hn n z hz
    · have hz' : z + ((-(n : ℤ) : ℤ) : ℂ) * Complex.I ∈ neckStrip R := by
        simpa [neckStrip] using hz
      have := hn n _ hz'
      rw [← this]
      have e : z + ((-(n : ℤ) : ℤ) : ℂ) * Complex.I + n * Complex.I = z := by push_cast; ring
      rw [e]
  intro z hz
  set k := ⌊z.im⌋ with hk
  set y : ℂ := z + ((-k : ℤ) : ℂ) * Complex.I with hy
  have hyre : y.re = s := by simp [hy, hz]
  have hyim : y.im = Int.fract z.im := by
    simp only [hy, Int.fract, ← hk]; simp; ring
  have hzR : z ∈ neckStrip R := ⟨by rw [hz]; linarith, by rw [hz]; linarith⟩
  rw [← hp z hzR (-k), ← hy]
  -- the segment from `s` to `y`
  set S : Set ℂ := {w | w.re = s} with hS
  have hconv : Convex ℝ S := (convex_hyperplane (𝕜 := ℝ) (f := fun w : ℂ => w.re)
    ⟨fun a b => rfl, fun a b => by simp⟩ s)
  have hd : ∀ w ∈ S, HasDerivAt (fun w => f w - w) (deriv f w - 1) w := fun w hw => by
    have hw' : w.re = s := hw
    have hwR : w ∈ neckStrip R := ⟨by rw [hw']; linarith, by rw [hw']; linarith⟩
    exact ((h.holo.differentiableAt ((isOpen_neckStrip R).mem_nhds hwR)).hasDerivAt).sub
      (hasDerivAt_id w)
  have h3 := hconv.norm_image_sub_le_of_norm_deriv_le (f := fun w => f w - w) (C := 257)
    (fun w hw => (hd w hw).differentiableAt) (fun w hw => by
      have hw' : w.re = s := hw
      rw [(hd w hw).deriv]
      have := h.norm_deriv_le (r := 1 / 2) (by norm_num) le_rfl (z := w) (by rw [hw']; exact h1)
        (by rw [hw']; exact h2)
      calc ‖deriv f w - 1‖ ≤ ‖deriv f w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 128 / (1 / 2) + 1 := by rw [norm_one]; linarith
        _ = 257 := by norm_num) (x := (s : ℂ)) (y := y) (by simp [hS]) hyre
  refine h3.trans ?_
  have h4 : ‖y - s‖ ≤ 1 := by
    have e : y - s = ((Int.fract z.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [hyre]
      · simp [hyim]
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  linarith

end NeckEmbedding

/-- `1 / (e^x - 1) ≤ 2 e^{-x}` for `x ≥ 1`. -/
lemma one_div_exp_sub_one_le {x : ℝ} (hx : 1 ≤ x) : 1 / (Real.exp x - 1) ≤ 2 * Real.exp (-x) := by
  have h1 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, div_le_iff₀ (by linarith)]
  have h2 := Real.exp_pos x
  field_simp
  linarith

/-- The constants of `exists_const_norm_sub_le`. -/
def neckConst (j : ℕ) : ℝ := j.factorial * (514 * Real.exp (3 * π / 2)) * 4 ^ j

lemma neckConst_nonneg (j : ℕ) : 0 ≤ neckConst j := by unfold neckConst; positivity

/-- **Holomorphic embeddings of long cylinders are exponentially close to translations and
rotations in the middle of the cylinder**, with constants independent of the length. -/
theorem exists_const_norm_sub_le {R : ℝ} (hR : 2 ≤ R) {f : ℂ → ℂ} (h : NeckEmbedding R f) :
    ∃ c : ℂ, ∀ (j : ℕ) (z : ℂ), 1 ≤ z.re → z.re ≤ R - 1 →
      ‖deriv^[j] (fun z => f z - z - c) z‖ ≤
        neckConst j * (Real.exp (-(2 * π * z.re)) + Real.exp (-(2 * π * (R - z.re)))) := by
  have hpi := Real.pi_gt_three
  have hin : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ R - 1 / 2 → z ∈ neckStrip R := fun z h1 h2 =>
    ⟨by linarith, by linarith⟩
  have hhol : DifferentiableOn ℂ (fun z => f z - z) (neckStrip R) := h.holo.sub differentiableOn_id
  obtain ⟨c, hc⟩ := cylinder_estimate (s₀ := 1 / 2) (s₁ := R - 1 / 2) (by linarith)
    (h := fun z => f z - z) (isOpen_neckStrip R) hin hhol fun z h1 h2 => by
      rw [h.per z (hin z h1 h2)]; ring
  have hc' := hc _ _ 257 257 (h.osc_le le_rfl (by linarith)) (h.osc_le (by linarith) le_rfl)
  refine ⟨c, fun j z h1 h2 => ?_⟩
  have hbd : ∀ y : ℂ, 3 / 4 ≤ y.re → y.re ≤ R - 3 / 4 → ‖f y - y - c‖ ≤
      514 * Real.exp π * (Real.exp (-(2 * π * y.re)) + Real.exp (-(2 * π * (R - y.re)))) :=
    fun y h3 h4 => by
      refine (hc' y (by linarith) (by linarith)).trans ?_
      have e1 := one_div_exp_sub_one_le (x := 2 * π * (y.re - 1 / 2)) (by nlinarith)
      have e2 := one_div_exp_sub_one_le (x := 2 * π * (R - 1 / 2 - y.re)) (by nlinarith)
      have e3 : Real.exp (-(2 * π * (y.re - 1 / 2))) = Real.exp π * Real.exp (-(2 * π * y.re)) := by
        rw [← Real.exp_add]; congr 1; ring
      have e4 : Real.exp (-(2 * π * (R - 1 / 2 - y.re))) =
          Real.exp π * Real.exp (-(2 * π * (R - y.re))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e3] at e1
      rw [e4] at e2
      rw [div_eq_mul_one_div, div_eq_mul_one_div (257 : ℝ) (Real.exp (2 * π * (R - 1 / 2 - y.re)) - 1)]
      linarith
  rw [← iteratedDeriv_eq_iterate]
  have hcb : ∀ y ∈ closedBall z (1 / 4), |y.re - z.re| ≤ 1 / 4 := fun y hy => by
    refine le_trans ?_ (mem_closedBall_iff_norm.1 hy)
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  set E := Real.exp (-(2 * π * z.re)) + Real.exp (-(2 * π * (R - z.re))) with hE
  have h5 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1 / 4)
    (C := 514 * Real.exp (3 * π / 2) * E) (f := fun z => f z - z - c) j (by norm_num) (by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ (by norm_num)]
      refine (hhol.sub_const c).mono fun y hy => ?_
      have := abs_le.1 (hcb y hy)
      exact ⟨by linarith, by linarith⟩) fun y hy => by
        have h6 := abs_le.1 (hcb y (sphere_subset_closedBall hy))
        refine (hbd y (by linarith) (by linarith)).trans ?_
        have e1 : Real.exp (-(2 * π * y.re)) ≤ Real.exp (π / 2) * Real.exp (-(2 * π * z.re)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
        have e2 : Real.exp (-(2 * π * (R - y.re))) ≤
            Real.exp (π / 2) * Real.exp (-(2 * π * (R - z.re))) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
        have e3 : Real.exp (3 * π / 2) = Real.exp π * Real.exp (π / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e3, hE]
        have := Real.exp_pos π
        calc _ ≤ 514 * Real.exp π * (Real.exp (π / 2) * Real.exp (-(2 * π * z.re)) +
              Real.exp (π / 2) * Real.exp (-(2 * π * (R - z.re)))) := by gcongr
          _ = _ := by ring
  refine h5.trans (le_of_eq ?_)
  rw [neckConst, one_div, inv_pow, div_inv_eq_mul]
  ring

end GWMemoir.General
