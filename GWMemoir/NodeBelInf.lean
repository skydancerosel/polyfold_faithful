import GWMemoir.NodeBelHomeo

/-!
# ψ_μ at ∞

The chart of S² at ∞ is w = 1/z. For g continuous with support in the disc of radius R > 0,
the Cauchy transform read at ∞, w ↦ (Cg)(1/w) = ∫ w/(π(1 − wa)) g(a) dA(a), is holomorphic on
|w| < 1/(2R) (`nodeBel_hasDerivAt_invInt`, differentiation under the integral sign).

* **`nodeBel_psi_infty_partial`**: for s > 2, m > s + 2 and μ supported in the disc of radius R
  with ‖μ‖_{C^m} small, ψ_μ is holomorphic on |z| > 2 max(R, 1), and there are r > 0 and Ψ
  holomorphic (hence smooth) on the disc of radius r with Ψ(0) = 0, Ψ'(0) = 1 and
  Ψ(w) = 1/ψ_μ(1/w) for 0 < |w| < r. So ψ_μ, extended by ∞ ↦ ∞, is holomorphic near ∞ with
  derivative 1 there in the chart 1/z.
* `nodeBel_psi_infty_witness`: the hypotheses are met with s = 3, m = 6 and nonzero μ.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Complex Function Metric
open scoped FourierTransform SchwartzMap Real NNReal ContDiff Convolution

noncomputable section

namespace GWMemoir

variable {s : ℝ≥0}

/-- The w-derivative of the kernel w/(π(1 − wa)) of the Cauchy transform at ∞. -/
def nodeBel_invD (w a : ℂ) : ℂ := ((π : ℂ) * (1 - w * a) ^ 2)⁻¹

lemma nodeBel_pi_ne : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'

lemma nodeBel_norm_pi : ‖(π : ℂ)‖ = π := by simp [abs_of_pos Real.pi_pos]

lemma nodeBel_hasDerivAt_invKer {w a : ℂ} (h : 1 - w * a ≠ 0) :
    HasDerivAt (fun x => invKer x a) (nodeBel_invD w a) w := by
  have h1 : HasDerivAt (fun x : ℂ => (π : ℂ) * (1 - x * a)) ((π : ℂ) * -(1 * a)) w :=
    (((hasDerivAt_id' w).mul_const a).const_sub 1).const_mul _
  have hne : (π : ℂ) * (1 - w * a) ≠ 0 := mul_ne_zero nodeBel_pi_ne h
  have := (hasDerivAt_id' w).div h1 hne
  have e : (fun x => invKer x a) = fun x => x / ((π : ℂ) * (1 - x * a)) :=
    funext fun x => by rw [invKer, div_eq_mul_inv]
  rw [e]
  refine this.congr_deriv ?_
  unfold nodeBel_invD
  field_simp
  ring

lemma nodeBel_half_le {R : ℝ} (hR : 0 < R) {x a : ℂ} (hx : ‖x‖ < 1 / (2 * R)) (ha : ‖a‖ ≤ R) :
    1 / 2 ≤ ‖1 - x * a‖ := by
  have h1 : ‖x * a‖ < 1 / 2 := by
    rw [norm_mul]
    calc ‖x‖ * ‖a‖ ≤ ‖x‖ * R := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
      _ < 1 / (2 * R) * R := mul_lt_mul_of_pos_right hx hR
      _ = 1 / 2 := by field_simp
  have h2 := norm_sub_norm_le (1 : ℂ) (x * a)
  rw [norm_one] at h2
  linarith

lemma nodeBel_norm_invKer_le {R : ℝ} (hR : 0 < R) {x a : ℂ} (hx : ‖x‖ < 1 / (2 * R))
    (ha : ‖a‖ ≤ R) : ‖invKer x a‖ ≤ ‖x‖ * (2 / π) := by
  have h := nodeBel_half_le hR hx ha
  rw [invKer, norm_mul, norm_inv, norm_mul, nodeBel_norm_pi]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [show (2 / π) = (π * (1 / 2))⁻¹ by field_simp]
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left h Real.pi_pos.le)

lemma nodeBel_norm_invD_le {R : ℝ} (hR : 0 < R) {x a : ℂ} (hx : ‖x‖ < 1 / (2 * R))
    (ha : ‖a‖ ≤ R) : ‖nodeBel_invD x a‖ ≤ 4 / π := by
  have h := nodeBel_half_le hR hx ha
  rw [nodeBel_invD, norm_inv, norm_mul, norm_pow, nodeBel_norm_pi]
  rw [show (4 / π) = (π * (1 / 2) ^ 2)⁻¹ by field_simp; norm_num]
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) h 2) Real.pi_pos.le)

lemma nodeBel_mem_of_ne {g : ℂ → ℂ} {R : ℝ} (hgR : support g ⊆ closedBall 0 R) {a : ℂ}
    (h : g a ≠ 0) : ‖a‖ ≤ R := by simpa using hgR h

/-- **The Cauchy transform read at ∞ is holomorphic near 0.** For g continuous with support in
the disc of radius R > 0, w ↦ ∫ w/(π(1 − wa)) g(a) dA(a) has a complex derivative at every w
with ‖w‖ < 1/(2R). -/
lemma nodeBel_hasDerivAt_invInt {g : ℂ → ℂ} (hg : Continuous g) {R : ℝ} (hR : 0 < R)
    (hgR : support g ⊆ closedBall 0 R) {w : ℂ} (hw : ‖w‖ < 1 / (2 * R)) :
    HasDerivAt (fun x => ∫ a, invKer x a * g a) (∫ a, nodeBel_invD w a * g a) w := by
  have hgc : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall 0 R)
    fun x hx => by_contra fun h => hx (hgR h)
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have hsn : ball (0 : ℂ) (1 / (2 * R)) ∈ nhds w := isOpen_ball.mem_nhds (by simpa using hw)
  have hmeas : ∀ x, AEStronglyMeasurable (fun a => invKer x a * g a) volume := fun x => by
    refine Measurable.aestronglyMeasurable ?_
    unfold invKer
    exact (measurable_const.mul (measurable_const.mul
      (measurable_const.sub (measurable_const.mul measurable_id))).inv).mul hg.measurable
  have hmeas' : AEStronglyMeasurable (fun a => nodeBel_invD w a * g a) volume := by
    refine Measurable.aestronglyMeasurable ?_
    unfold nodeBel_invD
    exact (measurable_const.mul ((measurable_const.sub
      (measurable_const.mul measurable_id)).pow_const 2)).inv.mul hg.measurable
  have hint : Integrable (fun a => invKer w a * g a) := by
    refine (hgi.norm.const_mul (‖w‖ * (2 / π))).mono' (hmeas w) (ae_of_all _ fun a => ?_)
    by_cases h0 : g a = 0
    · simp [h0]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (nodeBel_norm_invKer_le hR hw (nodeBel_mem_of_ne hgR h0)) (norm_nonneg _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun a => 4 / π * ‖g a‖)
    (F' := fun x a => nodeBel_invD x a * g a)
    hsn (Filter.Eventually.of_forall hmeas) hint hmeas' (ae_of_all _ fun a x hx => ?_)
    (hgi.norm.const_mul _) (ae_of_all _ fun a x hx => ?_)).2
  · by_cases h0 : g a = 0
    · simp [h0]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (nodeBel_norm_invD_le hR (by simpa using hx) (nodeBel_mem_of_ne hgR h0)) (norm_nonneg _)
  · by_cases h0 : g a = 0
    · simp only [h0, mul_zero]; exact hasDerivAt_const x 0
    have h := nodeBel_half_le hR (by simpa using hx) (nodeBel_mem_of_ne hgR h0)
    have hne : 1 - x * a ≠ 0 := fun e => by rw [e, norm_zero] at h; norm_num at h
    exact (nodeBel_hasDerivAt_invKer hne).mul_const (g a)

lemma nodeBel_invInt_eq {g : ℂ → ℂ} {w : ℂ} (hw : w ≠ 0) :
    ∫ a, invKer w a * g a = cauchyT nodeBel_Jc g w⁻¹ := by
  rw [← cauchyTInv_of_ne (J₀ := nodeBel_Jc) hw, cauchyTInv_eq_integral]
  simp only [nodeBel_cmulL_Jc]

lemma nodeBel_invInt_zero (g : ℂ → ℂ) : ∫ a, invKer 0 a * g a = 0 := by simp [invKer]

/-- **ψ_μ at ∞.** For s > 2, m > s + 2 and μ supported in the disc of radius R with ‖μ‖_{C^m}
small, there are r > 0 and Ψ holomorphic on the disc of radius r with Ψ(0) = 0, Ψ'(0) = 1 and
Ψ(w) = 1/ψ_μ(1/w) for 0 < |w| < r: ψ_μ read in the chart 1/z at ∞. Moreover ψ_μ is holomorphic
on |z| > 2 max(R, 1). -/
theorem nodeBel_psi_infty_partial (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m) (R : ℝ) :
    ∃ δ > 0, ∀ μ : 𝓢(ℂ, ℂ), tsupport μ ⊆ closedBall 0 R → nodeBel_Cm m μ < δ →
      DifferentiableOn ℂ (nodeBel_psi s μ) {z | 2 * max R 1 < ‖z‖} ∧
      ∃ r > 0, ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ (ball 0 r) ∧
        ContDiffOn ℝ ∞ Ψ (ball 0 r) ∧ Ψ 0 = 0 ∧ HasDerivAt Ψ 1 0 ∧
        ∀ w ∈ ball (0 : ℂ) r, w ≠ 0 →
          nodeBel_psi s μ w⁻¹ ≠ 0 ∧ Ψ w = (nodeBel_psi s μ w⁻¹)⁻¹ := by
  obtain ⟨δ, hδ, H⟩ := nodeBel_psi_homeo_partial hs hm R
  refine ⟨δ, hδ, fun μ hμR hμ => ?_⟩
  obtain ⟨hq, -⟩ := H μ hμR hμ
  have hK : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1 := by linarith
  obtain ⟨hC, -, hsupp, -⟩ :=
    nodeBel_psi_partial hs (nodeBel_hasCompactSupport_of_tsupport hμR) hK
  set g := nodeBel_rep s (nodeBel_hsol s μ)
  set R₁ := max R 1
  have hR₁ : 0 < R₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hgR : support g ⊆ closedBall 0 R₁ :=
    (hsupp.trans hμR).trans (closedBall_subset_closedBall (le_max_left _ _))
  have hg : Continuous g := hC.continuous
  set G : ℂ → ℂ := fun x => ∫ a, invKer x a * g a
  have hGd : ∀ w, ‖w‖ < 1 / (2 * R₁) → DifferentiableAt ℂ G w := fun w hw =>
    (nodeBel_hasDerivAt_invInt hg hR₁ hgR hw).differentiableAt
  have hr0 : (0 : ℝ) < 1 / (2 * R₁) := by positivity
  have hG0 : G 0 = 0 := nodeBel_invInt_zero g
  have hGeq : ∀ w, w ≠ 0 → G w = cauchyT nodeBel_Jc g w⁻¹ := fun w hw => nodeBel_invInt_eq hw
  set D : ℂ → ℂ := fun w => 1 + w * G w
  have hDd : ∀ w, ‖w‖ < 1 / (2 * R₁) → DifferentiableAt ℂ D w := fun w hw =>
    (differentiableAt_const _).add (differentiableAt_id.mul (hGd w hw))
  have hD0 : D 0 = 1 := by simp [D]
  have hDc : ContinuousAt D 0 := (hDd 0 (by simpa using hr0)).continuousAt
  obtain ⟨r₁, hr₁, hD⟩ := Metric.eventually_nhds_iff_ball.1
    (hDc.eventually_ne (by rw [hD0]; exact one_ne_zero))
  set r := min r₁ (1 / (2 * R₁))
  have hr : 0 < r := lt_min hr₁ hr0
  have hrb : ∀ w ∈ ball (0 : ℂ) r, D w ≠ 0 ∧ ‖w‖ < 1 / (2 * R₁) := fun w hw =>
    ⟨hD w (ball_subset_ball (min_le_left _ _) hw),
      by simpa using ball_subset_ball (min_le_right _ _) hw⟩
  have hpsi : ∀ w, w ≠ 0 → nodeBel_psi s μ w⁻¹ = D w / w := fun w hw => by
    change w⁻¹ + cauchyT nodeBel_Jc g w⁻¹ = (1 + w * G w) / w
    rw [hGeq w hw]; field_simp
  set Ψ : ℂ → ℂ := fun w => w / D w
  have hΨd : DifferentiableOn ℂ Ψ (ball 0 r) := fun w hw =>
    (differentiableAt_id.div (hDd w (hrb w hw).2) (hrb w hw).1).differentiableWithinAt
  have hcz : ∀ z : ℂ, 2 * R₁ < ‖z‖ → ‖z⁻¹‖ < 1 / (2 * R₁) := fun z hz => by
    rw [norm_inv, one_div]
    exact inv_strictAnti₀ (by positivity) hz
  refine ⟨fun z hz => ?_, r, hr, Ψ, hΨd, (hΨd.contDiffOn isOpen_ball).restrict_scalars ℝ,
    by simp [Ψ], ?_, fun w hw hw0 => ?_⟩
  · have hz : 2 * R₁ < ‖z‖ := hz
    have hz0 : z ≠ 0 := fun e => by rw [e, norm_zero] at hz; linarith
    have h1 : DifferentiableAt ℂ (fun z => z + G z⁻¹) z :=
      differentiableAt_id.add ((hGd _ (hcz z hz)).comp z (differentiableAt_inv hz0))
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    have ho : IsOpen {z : ℂ | 2 * R₁ < ‖z‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [ho.mem_nhds hz] with y hy
    have hy0 : y ≠ 0 := fun e => by
      have hy' : 2 * R₁ < ‖y‖ := hy
      rw [e, norm_zero] at hy'; linarith
    change y + cauchyT nodeBel_Jc g y = y + G y⁻¹
    rw [hGeq _ (inv_ne_zero hy0), inv_inv]
  · have h1 := (hasDerivAt_id' (0 : ℂ)).div
      (hDd 0 (by simpa using hr0)).hasDerivAt (by rw [hD0]; exact one_ne_zero)
    refine h1.congr_deriv ?_
    rw [hD0]; simp
  · obtain ⟨hDw, -⟩ := hrb w hw
    rw [hpsi w hw0]
    exact ⟨div_ne_zero hDw hw0, by rw [inv_div]⟩

/-- **Witness**: there is a nonzero μ ∈ C_c^∞, supported in the disc of radius 2, for which
ψ_μ (with s = 3) is holomorphic near ∞ in the chart 1/z, with Ψ(0) = 0 and Ψ'(0) = 1. -/
lemma nodeBel_psi_infty_witness :
    ∃ μ : 𝓢(ℂ, ℂ), μ ≠ 0 ∧ tsupport μ ⊆ closedBall 0 2 ∧
      ∃ r > 0, ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ (ball 0 r) ∧ Ψ 0 = 0 ∧ HasDerivAt Ψ 1 0 ∧
        ∀ w ∈ ball (0 : ℂ) r, w ≠ 0 → Ψ w = (nodeBel_psi 3 μ w⁻¹)⁻¹ := by
  obtain ⟨δ, hδ, H⟩ := nodeBel_psi_infty_partial (s := 3) (m := 6) (by norm_num) (by norm_num) 2
  obtain ⟨μ, hμ0, hμR, hμ⟩ := nodeBel_small_nbhd_witness_partial 6 le_rfl hδ
  obtain ⟨-, r, hr, Ψ, hd, -, h0, h1, hw⟩ := H μ hμR hμ
  exact ⟨μ, hμ0, hμR, r, hr, Ψ, hd, h0, h1, fun w hw' hw0 => (hw w hw' hw0).2⟩

end GWMemoir
