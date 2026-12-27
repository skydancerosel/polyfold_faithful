import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Analytic.Constructions

/-!
# The linearization of a contracting germ

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15 (holomorphic coordinates at the punctures); used for the comparison of two coordinates with the same asymptotic marker.

* **`exists_linearization`** (Koenigs): let `h` be holomorphic near `0`, `h(0) = 0`, `h'(0) = l`, `0 < |l| < 1`. Then there is a holomorphic `k` near `0` with `k(0) = 0`, `k'(0) = 1` and `k(h(z)) = l k(z)`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set Filter Topology Metric

noncomputable section

namespace SFT.Orientation

/-- **The linearization of a contracting germ** (Koenigs). -/
theorem exists_linearization {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0) {l : ℂ} (hd : deriv h 0 = l) (hl0 : l ≠ 0) (hl : ‖l‖ < 1) :
    ∃ k : ℂ → ℂ, AnalyticAt ℂ k 0 ∧ k 0 = 0 ∧ deriv k 0 = 1 ∧ ∀ᶠ z in 𝓝 0, k (h z) = l * k z := by
  have hl' : 0 < ‖l‖ := norm_pos_iff.2 hl0
  -- a rate `μ` with `|l| < μ < 1`, `μ² < |l|`
  obtain ⟨μ, h1, h2⟩ : ∃ μ : ℝ, ‖l‖ < μ ∧ μ < Real.sqrt ‖l‖ := exists_between (Real.lt_sqrt_of_sq_lt (by nlinarith))
  have hμ0 : 0 < μ := hl'.trans h1
  have hμ2 : μ ^ 2 < ‖l‖ := by rw [← Real.lt_sqrt hμ0.le]; exact h2
  have hμ1 : μ < 1 := by nlinarith
  let q : ℂ → ℂ := dslope h 0
  have hq0 : q 0 = l := by rw [← hd]; exact dslope_same h 0
  have hhq : ∀ z, h z = z * q z := fun z => by
    have := sub_smul_dslope h 0 z
    rw [h0, sub_zero, sub_zero, smul_eq_mul] at this; exact this.symm
  have hqa : DifferentiableAt ℂ q 0 := by
    obtain ⟨p, hp⟩ := hh
    exact (hp.has_fpower_series_dslope_fslope).differentiableAt
  obtain ⟨C, hC⟩ := (hqa.hasDerivAt.isBigO_sub).bound
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have e1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖q z‖ < μ := hqa.continuousAt.norm.eventually_lt continuousAt_const (by rw [hq0]; exact h1)
  have e2 : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ h z := hh.eventually_analyticAt.mono fun z hz => hz.differentiableAt
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and hC))
  have b1 : ∀ z ∈ ball (0 : ℂ) r, ‖h z‖ ≤ μ * ‖z‖ := fun z hz => by
    rw [hhq, norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hB z hz).1.le (norm_nonneg _)
  have b2 : ∀ z ∈ ball (0 : ℂ) r, ‖h z - l * z‖ ≤ max C 0 * ‖z‖ ^ 2 := fun z hz => by
    have e : h z - l * z = z * (q z - q 0) := by rw [hhq, hq0]; ring
    have h3 := (hB z hz).2.2
    rw [sub_zero] at h3
    rw [e, norm_mul]
    calc ‖z‖ * ‖q z - q 0‖ ≤ ‖z‖ * (max C 0 * ‖z‖) := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) (norm_nonneg _)
      _ = max C 0 * ‖z‖ ^ 2 := by ring
  have b3 : ∀ z ∈ ball (0 : ℂ) r, h z ∈ ball (0 : ℂ) r := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    exact (b1 z (mem_ball_zero_iff.2 hz)).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hμ1.le).trans_lt hz)
  have b4 : ∀ (n : ℕ), ∀ z ∈ ball (0 : ℂ) r, h^[n] z ∈ ball (0 : ℂ) r ∧ ‖h^[n] z‖ ≤ μ ^ n * ‖z‖ ∧ DifferentiableAt ℂ h^[n] z := fun n => by
    induction n with
    | zero => exact fun z hz => ⟨hz, by simp, differentiableAt_id⟩
    | succ n ih =>
      intro z hz
      obtain ⟨i1, i2, i3⟩ := ih z hz
      rw [Function.iterate_succ']
      refine ⟨b3 _ i1, (b1 _ i1).trans ?_, (hB _ i1).2.1.comp z i3⟩
      calc μ * ‖h^[n] z‖ ≤ μ * (μ ^ n * ‖z‖) := mul_le_mul_of_nonneg_left i2 hμ0.le
        _ = μ ^ (n + 1) * ‖z‖ := by ring
  let f : ℕ → ℂ → ℂ := fun n z => (l ^ (n + 1))⁻¹ * (h (h^[n] z) - l * h^[n] z)
  have b5 : ∀ n, ∀ z ∈ ball (0 : ℂ) r, ‖f n z‖ ≤ (μ ^ 2 / ‖l‖) ^ n * (max C 0 / ‖l‖) * ‖z‖ ^ 2 := fun n z hz => by
    obtain ⟨i1, i2, -⟩ := b4 n z hz
    have h3 : ‖h^[n] z‖ ^ 2 ≤ (μ ^ n * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) i2 2
    calc ‖f n z‖ = (‖l‖ ^ (n + 1))⁻¹ * ‖h (h^[n] z) - l * h^[n] z‖ := by rw [norm_mul, norm_inv, norm_pow]
      _ ≤ (‖l‖ ^ (n + 1))⁻¹ * (max C 0 * (μ ^ n * ‖z‖) ^ 2) := mul_le_mul_of_nonneg_left ((b2 _ i1).trans (mul_le_mul_of_nonneg_left h3 hC0)) (by positivity)
      _ = (μ ^ 2 / ‖l‖) ^ n * (max C 0 / ‖l‖) * ‖z‖ ^ 2 := by rw [div_pow, ← pow_mul]; field_simp; ring
  have hρ : μ ^ 2 / ‖l‖ < 1 := (div_lt_one hl').2 hμ2
  have hS : Summable fun n : ℕ => (μ ^ 2 / ‖l‖) ^ n * (max C 0 / ‖l‖) := (summable_geometric_of_lt_one (by positivity) hρ).mul_right _
  have hS' : ∀ z : ℂ, Summable fun n : ℕ => (μ ^ 2 / ‖l‖) ^ n * (max C 0 / ‖l‖) * ‖z‖ ^ 2 := fun z => hS.mul_right _
  have sf : ∀ z ∈ ball (0 : ℂ) r, Summable fun n => f n z := fun z hz => Summable.of_norm_bounded (hS' z) fun n => b5 n z hz
  let g : ℂ → ℂ := fun z => ∑' n, f n z
  have dg : DifferentiableOn ℂ g (ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun n : ℕ => (μ ^ 2 / ‖l‖) ^ n * (max C 0 / ‖l‖) * r ^ 2) (hS.mul_right _) (fun n z hz => ?_) isOpen_ball fun n z hz => (b5 n z hz).trans ?_
    · obtain ⟨i1, -, i3⟩ := b4 n z hz
      exact ((((hB _ i1).2.1.comp z i3).sub (i3.const_mul l)).const_mul _).differentiableWithinAt
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz).le 2) (by positivity)
  have bg : ∀ z ∈ ball (0 : ℂ) r, ‖g z‖ ≤ (∑' n : ℕ, (μ ^ 2 / ‖l‖) ^ n * (max C 0 / ‖l‖)) * ‖z‖ ^ 2 := fun z hz => by
    rw [← tsum_mul_right]; exact tsum_of_norm_bounded (hS' z).hasSum fun n => b5 n z hz
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have g0 : g 0 = 0 := norm_le_zero_iff.1 (by simpa using bg 0 h00)
  have dg0 : HasDerivAt g 0 0 := by
    refine hasDerivAt_iff_isLittleO.2 ?_
    simp only [g0, sub_zero, smul_zero]
    have hb : g =O[𝓝 0] fun z => ‖z‖ ^ 2 := Asymptotics.IsBigO.of_bound (∑' n : ℕ, (μ ^ 2 / ‖l‖) ^ n * (max C 0 / ‖l‖)) (by
      filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
      simpa using bg z hz)
    refine hb.trans_isLittleO ?_
    have := (Asymptotics.isLittleO_norm_pow_id (E' := ℂ) (n := 2) one_lt_two)
    exact this
  refine ⟨fun z => z + g z, ((differentiableOn_id.add dg).analyticOnNhd isOpen_ball 0 h00), by simp [g0], ?_, ?_⟩
  · exact ((hasDerivAt_id (0 : ℂ)).add dg0).deriv.trans (add_zero 1)
  · filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
    have h3 : l * g z = (h z - l * z) + g (h z) := by
      change l * ∑' n, f n z = _
      rw [← tsum_mul_left, ((sf z hz).mul_left l).tsum_eq_zero_add]
      congr 1
      · simp only [f, Function.iterate_zero, id, zero_add, pow_one]; field_simp
      · refine tsum_congr fun n => ?_
        simp only [f, Function.iterate_succ, Function.comp_apply]
        rw [pow_succ l (n + 1)]; field_simp
    rw [mul_add, h3]; ring

end SFT.Orientation
