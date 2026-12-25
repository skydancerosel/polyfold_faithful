import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import GWMemoir.General.HolomorphicCompactness

/-!
# The ratio of the parameters of two necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Theorem 3.2, Section 10.1, the convergence of the angles; HWZ, Memoirs AMS 248, no. 1179, Appendix 5.2.

`{w w̃ = c_n}` and `{w w̃ = c'_n}` are necks with parameters `c_n → 0`, and `h_n`, `k_n` are the two expressions of holomorphic maps between them in the coordinates `w` and `w̃`. If they
converge on a circle to the germs of holomorphic maps `h₀`, `k₀` with `h₀(0) = k₀(0) = 0`, then `c'_n / c_n → h₀'(0) k₀'(0)`. The proof compares the mean values of `h_n(w) / w` on the
two boundary circles of the neck.
-/

set_option autoImplicit false

open Set Filter Topology Metric Function Real

noncomputable section

namespace SFT

variable {ι : Type} {𝒰 : Ultrafilter ι}

/-- Rotations do not change mean values. -/
theorem circleAverage_rot (F : ℂ → ℂ) (η : ℝ) : circleAverage (fun z => F (Complex.exp (η * Complex.I) * z)) 0 1 = circleAverage F 0 1 := by
  symm
  rw [circleAverage_eq_integral_add (f := F) η, circleAverage_def]
  congr 2
  funext θ
  congr 1
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The substitution `w ↦ c / w`** in a mean value. -/
theorem circleAverage_neck (F : ℂ → ℂ) {c : ℂ} (hc : c ≠ 0) {r : ℝ} (hr : 0 < r) : circleAverage F 0 (‖c‖ / r) = circleAverage (fun w => F (c / w)) 0 r := by
  rw [circleAverage_eq_circleAverage_zero_one, circleAverage_eq_circleAverage_zero_one (R := r), ← circleAverage_rot _ c.arg,
    ← circleAverage_zero_one_congr_inv]
  refine circleAverage_congr_sphere fun z hz => ?_
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [add_zero]
  congr 1
  have h1 := Complex.norm_mul_exp_arg_mul_I c
  push_cast
  rw [show (‖c‖ : ℂ) / r * (Complex.exp (c.arg * Complex.I) * z⁻¹) = (‖c‖ * Complex.exp (c.arg * Complex.I)) / r * z⁻¹ by ring, h1]
  field_simp

/-- **Mean values converge** if the functions converge along convergent sequences. -/
theorem tendsto_circleAverage {F : ι → ℂ → ℂ} {F₀ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hc : ∀ᶠ n in 𝒰, ContinuousOn (F n) (sphere 0 r)) (hc₀ : ContinuousOn F₀ (sphere 0 r))
    (h : ∀ z ∈ sphere (0 : ℂ) r, ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) → (∀ᶠ n in 𝒰, ζ n ∈ sphere (0 : ℂ) r) → Tendsto (fun n => F n (ζ n)) 𝒰 (𝓝 (F₀ z))) :
    Tendsto (fun n => circleAverage (F n) 0 r) 𝒰 (𝓝 (circleAverage F₀ 0 r)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 : ∀ᶠ n in 𝒰, ∀ w ∈ sphere (0 : ℂ) r, ‖F n w - F₀ w‖ ≤ ε / 2 := by
    refine GWMemoir.General.eventually_forall_of_seq fun ζ hζ => ?_
    obtain ⟨z, hz, hz'⟩ := GWMemoir.General.exists_tendsto_of_mem_compact (isCompact_sphere (0 : ℂ) r) hζ
    have h2 : Tendsto (fun n => F₀ (ζ n)) 𝒰 (𝓝 (F₀ z)) := (hc₀ z hz).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hz', hζ⟩)
    have h3 := ((h z hz ζ hz' hζ).sub h2).norm
    rw [sub_self, norm_zero] at h3
    exact (h3.eventually (gt_mem_nhds (half_pos hε))).mono fun n h => h.le
  filter_upwards [h1, hc] with n k1 k2
  have hr' : |r| = r := abs_of_pos hr
  rw [dist_eq_norm, ← circleAverage_sub (ContinuousOn.circleIntegrable hr.le k2) (ContinuousOn.circleIntegrable hr.le hc₀), circleAverage_def, norm_smul]
  have h4 : ‖∫ θ in (0 : ℝ)..2 * π, (F n - F₀) (circleMap 0 r θ)‖ ≤ ε / 2 * |2 * π - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => k1 _ (circleMap_mem_sphere 0 hr.le θ)
  rw [sub_zero, abs_of_pos (by positivity)] at h4
  rw [norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  calc (2 * π)⁻¹ * _ ≤ (2 * π)⁻¹ * (ε / 2 * (2 * π)) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- The mean value of `h(w) / w` is the derivative at `0`. -/
theorem circleAverage_div {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hd : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ h z) (h0 : h 0 = 0) :
    circleAverage (fun w => h w / w) 0 r = deriv h 0 := by
  have h1 : ContinuousOn (dslope h 0) (closedBall 0 r) := (continuousOn_dslope (closedBall_mem_nhds 0 hr)).2
    ⟨fun z hz => (hd z hz).continuousAt.continuousWithinAt, hd 0 (mem_closedBall_self hr.le)⟩
  have h2 := circleAverage_of_differentiable_on_off_countable (f := dslope h 0) (R := r) (c := 0) (countable_singleton (0 : ℂ)) (by rwa [abs_of_pos hr]) fun z hz => by
    rw [abs_of_pos hr] at hz
    exact (differentiableAt_dslope_of_ne hz.2).2 (hd z (ball_subset_closedBall hz.1))
  rw [dslope_same] at h2
  rw [← h2]
  refine circleAverage_congr_sphere fun z hz => ?_
  rw [abs_of_pos hr] at hz
  have hz0 : z ≠ 0 := fun h => by rw [h, mem_sphere_iff_norm, sub_zero, norm_zero] at hz; exact hr.ne hz
  simp only [dslope_of_ne _ hz0, slope_def_field, h0, sub_zero]

/-- The mean value of `w / k(w)` is `1 / k'(0)`. -/
theorem circleAverage_div_inv {k : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hd : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ k z) (h0 : k 0 = 0)
    (hz : ∀ z ∈ closedBall (0 : ℂ) r, k z = 0 → z = 0) (hk : deriv k 0 ≠ 0) : circleAverage (fun w => w / k w) 0 r = (deriv k 0)⁻¹ := by
  have h1 : ContinuousOn (dslope k 0) (closedBall 0 r) := (continuousOn_dslope (closedBall_mem_nhds 0 hr)).2
    ⟨fun z hz => (hd z hz).continuousAt.continuousWithinAt, hd 0 (mem_closedBall_self hr.le)⟩
  have h3 : ∀ z ∈ closedBall (0 : ℂ) r, dslope k 0 z ≠ 0 := fun z hz' h => by
    by_cases hz0 : z = 0
    · rw [hz0, dslope_same] at h; exact hk h
    · rw [dslope_of_ne _ hz0, slope_def_field, h0, sub_zero, sub_zero, div_eq_zero_iff] at h
      exact hz0 (h.elim (hz z hz') id)
  have h2 := circleAverage_of_differentiable_on_off_countable (f := fun z => (dslope k 0 z)⁻¹) (R := r) (c := 0) (countable_singleton (0 : ℂ))
    (by rw [abs_of_pos hr]; exact h1.inv₀ h3) fun z hz => by
      rw [abs_of_pos hr] at hz
      exact ((differentiableAt_dslope_of_ne hz.2).2 (hd z (ball_subset_closedBall hz.1))).fun_inv (h3 z (ball_subset_closedBall hz.1))
  rw [dslope_same] at h2
  rw [← h2]
  refine circleAverage_congr_sphere fun z hz => ?_
  rw [abs_of_pos hr] at hz
  have hz0 : z ≠ 0 := fun h => by rw [h, mem_sphere_iff_norm, sub_zero, norm_zero] at hz; exact hr.ne hz
  simp only [dslope_of_ne _ hz0, slope_def_field, h0, sub_zero, inv_div]

/-- **The mean values of `h_n(w) / w` converge to `h₀'(0)`.** -/
theorem tendsto_average_div {h : ι → ℂ → ℂ} {h₀ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hc : ∀ᶠ n in 𝒰, ContinuousOn (h n) (sphere 0 r))
    (hl : ∀ z ∈ sphere (0 : ℂ) r, ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) → Tendsto (fun n => h n (ζ n)) 𝒰 (𝓝 (h₀ z)))
    (hd : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ h₀ z) (h0 : h₀ 0 = 0) :
    Tendsto (fun n => circleAverage (fun w => h n w / w) 0 r) 𝒰 (𝓝 (deriv h₀ 0)) := by
  have hne : ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 := fun z hz h => by rw [h, mem_sphere_iff_norm, sub_zero, norm_zero] at hz; exact hr.ne hz
  rw [← circleAverage_div hr hd h0]
  refine tendsto_circleAverage hr (hc.mono fun n h => h.div continuousOn_id hne) (ContinuousOn.div (fun z hz => (hd z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt)
    continuousOn_id hne) fun z hz ζ hζ _ => (hl z hz ζ hζ).div hζ (hne z hz)

/-- **The ratio of the parameters of two necks**: `h_n(w) k_n(w̃) = c'_n` for `w w̃ = c_n ≠ 0`. -/
theorem tendsto_neck_ratio {c c' : ι → ℂ} {h k : ι → ℂ → ℂ} {h₀ k₀ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hc0 : ∀ᶠ n in 𝒰, c n ≠ 0) (hc : Tendsto c 𝒰 (𝓝 0))
    (hd : ∀ᶠ n in 𝒰, ∀ w, ‖c n‖ / r ≤ ‖w‖ → ‖w‖ ≤ r → DifferentiableAt ℂ (h n) w) (hkc : ∀ᶠ n in 𝒰, ContinuousOn (k n) (sphere 0 r))
    (hhk : ∀ᶠ n in 𝒰, ∀ w ∈ sphere (0 : ℂ) r, h n (c n / w) * k n w = c' n)
    (hl : ∀ z ∈ sphere (0 : ℂ) r, ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) → Tendsto (fun n => h n (ζ n)) 𝒰 (𝓝 (h₀ z)))
    (hkl : ∀ z ∈ sphere (0 : ℂ) r, ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) → Tendsto (fun n => k n (ζ n)) 𝒰 (𝓝 (k₀ z)))
    (hd₀ : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ h₀ z) (h0 : h₀ 0 = 0) (kd₀ : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ k₀ z) (k0 : k₀ 0 = 0)
    (kz : ∀ z ∈ closedBall (0 : ℂ) r, k₀ z = 0 → z = 0) (kd : deriv k₀ 0 ≠ 0) :
    Tendsto (fun n => c' n / c n) 𝒰 (𝓝 (deriv h₀ 0 * deriv k₀ 0)) := by
  have hne : ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 := fun z hz h => by rw [h, mem_sphere_iff_norm, sub_zero, norm_zero] at hz; exact hr.ne hz
  have hc1 : ∀ᶠ n in 𝒰, ‖c n‖ < r ^ 2 := by
    have := hc.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  have hsub : ∀ {n}, ‖c n‖ < r ^ 2 → ‖c n‖ / r ≤ r := fun {n} h => by rw [div_le_iff₀ hr]; nlinarith
  have hk0 : ∀ᶠ n in 𝒰, ∀ w ∈ sphere (0 : ℂ) r, k n w ≠ 0 := GWMemoir.General.eventually_forall_of_seq fun ζ hζ => by
    obtain ⟨z, hz, hz'⟩ := GWMemoir.General.exists_tendsto_of_mem_compact (isCompact_sphere (0 : ℂ) r) hζ
    exact (hkl z hz ζ hz').eventually_ne fun h => hne z hz (kz z (sphere_subset_closedBall hz) h)
  -- the two mean values
  have h1 := tendsto_average_div hr (by
    filter_upwards [hd, hc1] with n a b w hw
    rw [mem_sphere_zero_iff_norm] at hw
    exact (a w (by rw [hw]; exact hsub b) hw.le).continuousAt.continuousWithinAt) hl hd₀ h0
  have h2 : Tendsto (fun n => circleAverage (fun w => w / k n w) 0 r) 𝒰 (𝓝 (deriv k₀ 0)⁻¹) := by
    rw [← circleAverage_div_inv hr kd₀ k0 kz kd]
    refine tendsto_circleAverage hr ?_ (continuousOn_id.div (fun z hz => (kd₀ z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt)
      fun z hz h => hne z hz (kz z (sphere_subset_closedBall hz) h)) fun z hz ζ hζ _ => hζ.div (hkl z hz ζ hζ) fun h => hne z hz (kz z (sphere_subset_closedBall hz) h)
    filter_upwards [hkc, hk0] with n a b using continuousOn_id.div a b
  have h3 : ∀ᶠ n in 𝒰, circleAverage (fun w => h n w / w) 0 r = c' n / c n * circleAverage (fun w => w / k n w) 0 r := by
    filter_upwards [hc0, hd, hc1, hhk, hk0] with n a b d e f
    have hpos : 0 < ‖c n‖ / r := div_pos (norm_pos_iff.2 a) hr
    have hmem : ∀ {w : ℂ}, ‖c n‖ / r ≤ ‖w‖ → w ≠ 0 := fun h h0 => by rw [h0, norm_zero] at h; exact absurd hpos (not_lt.2 h)
    have g1 : circleAverage (fun w => h n w / w) 0 r = circleAverage (fun w => h n w / w) 0 (‖c n‖ / r) := by
      rw [circleAverage_eq_circleIntegral hr.ne', circleAverage_eq_circleIntegral hpos.ne']
      congr 1
      refine Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable hpos (hsub d) countable_empty (fun w hw => ?_) fun w hw => ?_
      · have h4 : ‖c n‖ / r ≤ ‖w‖ := by simpa using hw.2
        exact ((b w h4 (mem_closedBall_zero_iff.1 hw.1)).continuousAt.div continuousAt_id (hmem h4)).continuousWithinAt
      · have h4 : ‖c n‖ / r ≤ ‖w‖ := by
          have := hw.1.2; rw [mem_closedBall_zero_iff, not_le] at this; exact this.le
        exact (b w h4 (mem_ball_zero_iff.1 hw.1.1).le).div differentiableAt_id (hmem h4)
    rw [g1, circleAverage_neck _ a hr, ← smul_eq_mul, ← circleAverage_fun_smul]
    refine circleAverage_congr_sphere fun w hw => ?_
    rw [abs_of_pos hr] at hw
    have h5 := e w hw
    have h6 := f w hw
    have h7 := hne w hw
    simp only [smul_eq_mul]
    rw [← h5]
    field_simp
  have h4 := h1.div h2 (inv_ne_zero kd)
  rw [div_inv_eq_mul] at h4
  refine h4.congr' ?_
  filter_upwards [h3, h2.eventually_ne (inv_ne_zero kd)] with n a b
  rw [Pi.div_apply, a, mul_div_cancel_right₀ _ b]

end SFT
