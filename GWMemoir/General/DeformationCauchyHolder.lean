import GWMemoir.NodeKSH1
import GWMemoir.NodeBelCT

/-!
# Hölder estimates for the Cauchy transform

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, p. 15: "the analysis can be based on Hölder or Sobolev spaces".  The two estimates
for the Cauchy transform `Tg(z) = ∫ (1/(π t)) g(z - t) dA(t)` on which the finiteness of `H¹(α)` and
the existence of good deformations are based.

The kernel is written as a superposition `1/(π t) = ∫₀^∞ s⁻² K(t/s) ds` of rescalings of one smooth
function `K` with support in the unit disc.  Hence `Tg = ∫₀^∞ (s⁻² K(·/s)) * g ds`, and the
derivative of `Tg` is the same integral with the kernels `s⁻³ (∂_v K)(t/s)`, which have mean value
zero.

* `holderKer`: the function `K`; `integral_holderKer`: the superposition.
* **`exists_cauchyT_holder`**: `|Tg| ≤ C sup |g|`, `|Tg(z) - Tg(w)| ≤ C sup |g| |z - w|^{1/2}`.
* **`exists_fderiv_cauchyT_holder`**: `D(Tg)` is bounded and Hölder continuous with exponent `1/2` by
  the corresponding norm of `g`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff Real
open Set Filter MeasureTheory Metric

noncomputable section

namespace GWMemoir.General

/-! ## 1. The kernel -/

/-- The radial profile: `1` for `|t|² ≤ 1/2`, `0` for `|t| ≥ 1`. -/
def holderProfile (t : ℂ) : ℝ := Real.smoothTransition (2 - 2 * ‖t‖ ^ 2)

lemma contDiff_holderProfile : ContDiff ℝ ∞ holderProfile :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

lemma holderProfile_eq_zero {t : ℂ} (ht : 1 ≤ ‖t‖) : holderProfile t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg t])

lemma holderProfile_nonneg (t : ℂ) : 0 ≤ holderProfile t := Real.smoothTransition.nonneg _

lemma holderProfile_le_one (t : ℂ) : holderProfile t ≤ 1 := Real.smoothTransition.le_one _

lemma holderProfile_congr {t t' : ℂ} (h : ‖t‖ = ‖t'‖) : holderProfile t = holderProfile t' := by
  rw [holderProfile, holderProfile, h]

/-- The function `u⁻³ q(1/u)` whose integral normalizes the kernel. -/
def holderWeight (u : ℝ) : ℝ := (u ^ 3)⁻¹ * holderProfile ((u⁻¹ : ℝ) : ℂ)

lemma holderWeight_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ holderWeight u :=
  mul_nonneg (by positivity) (holderProfile_nonneg _)

lemma holderWeight_eq_zero {u : ℝ} (hu : 0 < u) (h1 : u ≤ 1) : holderWeight u = 0 := by
  rw [holderWeight, holderProfile_eq_zero, mul_zero]
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (one_le_inv₀ hu).2 h1

lemma continuousOn_holderWeight : ContinuousOn holderWeight (Ioi 0) := by
  refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun u hu => by
    have : (0 : ℝ) < u := hu
    positivity) ?_
  exact contDiff_holderProfile.continuous.comp_continuousOn
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_inv₀.mono fun u hu => ne_of_gt hu))

lemma holderWeight_le {u : ℝ} (hu : 0 < u) : holderWeight u ≤ u ^ (-3 : ℝ) := by
  have h1 : u ^ (-3 : ℝ) = (u ^ 3)⁻¹ := by
    rw [Real.rpow_neg hu.le]; norm_cast
  rw [h1, holderWeight]
  exact mul_le_of_le_one_right (by positivity) (holderProfile_le_one _)

lemma integrableOn_holderWeight : IntegrableOn holderWeight (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ => u ^ (-3 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have h2 : IntegrableOn holderWeight (Ioi 1) := by
    refine h1.mono' ((continuousOn_holderWeight.mono (Ioi_subset_Ioi zero_le_one)
      ).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu : (0 : ℝ) < u := one_pos.trans hu
    rw [Real.norm_of_nonneg (holderWeight_nonneg hu)]
    exact holderWeight_le hu
  have h3 : IntegrableOn holderWeight (Ioc 0 1) :=
    integrableOn_zero.congr_fun (fun u hu => (holderWeight_eq_zero hu.1 hu.2).symm)
      measurableSet_Ioc
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ))]
  exact h3.union h2

/-- The normalizing constant. -/
def holderMass : ℝ := ∫ u in Ioi (0 : ℝ), holderWeight u

lemma holderMass_pos : 0 < holderMass := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ integrableOn_holderWeight).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using holderWeight_nonneg hu
  · refine lt_of_lt_of_le ?_ (measure_mono (show Ioo (2 : ℝ) 3 ⊆ _ from fun u hu => ?_))
    · rw [Real.volume_Ioo]; norm_num
    · have hu0 : (0 : ℝ) < u := by linarith [hu.1]
      refine ⟨?_, hu0⟩
      rw [Function.mem_support, holderWeight]
      refine mul_ne_zero (by positivity) (ne_of_gt ?_)
      refine Real.smoothTransition.pos_of_pos ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 : u⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le two_pos hu.1.le
      have h2 : 0 < u⁻¹ := by positivity
      nlinarith

/-- **The kernel `K(t) = c \bar t q(t)`.** -/
def holderKer (t : ℂ) : ℂ :=
  (((π * holderMass)⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) t * (holderProfile t : ℂ))

lemma contDiff_holderKer : ContDiff ℝ ∞ holderKer :=
  contDiff_const.mul (Complex.conjCLE.contDiff.mul
    (Complex.ofRealCLM.contDiff.comp contDiff_holderProfile))

lemma holderKer_eq_zero {t : ℂ} (ht : 1 ≤ ‖t‖) : holderKer t = 0 := by
  rw [holderKer, holderProfile_eq_zero ht]; simp

lemma hasCompactSupport_holderKer : HasCompactSupport holderKer :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 1) fun t ht => by
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact ht (holderKer_eq_zero (not_le.1 h).le)

/-- The rescaled kernel `s⁻² K(t/s)`. -/
def scaledKer (s : ℝ) (t : ℂ) : ℂ := (((s ^ 2)⁻¹ : ℝ) : ℂ) * holderKer (((s⁻¹ : ℝ) : ℂ) * t)

lemma scaledKer_eq {s : ℝ} (hs : 0 < s) {t : ℂ} (ht : t ≠ 0) :
    scaledKer s t = (((π * holderMass)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) t *
      (((‖t‖ ^ 3)⁻¹ * holderWeight (‖t‖⁻¹ * s) : ℝ) : ℂ) := by
  have ht' : (0 : ℝ) < ‖t‖ := norm_pos_iff.2 ht
  have h1 : holderProfile (((s⁻¹ : ℝ) : ℂ) * t) =
      holderProfile (((‖t‖⁻¹ * s)⁻¹ : ℝ) : ℂ) := holderProfile_congr (by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    field_simp)
  rw [scaledKer, holderKer, holderWeight, h1, map_mul, Complex.conj_ofReal]
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have ht'' : (‖t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht'.ne'
  push_cast
  field_simp

lemma integrableOn_scaledKer {t : ℂ} (ht : t ≠ 0) :
    IntegrableOn (fun s => scaledKer s t) (Ioi 0) := by
  have ht' : (0 : ℝ) < ‖t‖⁻¹ := inv_pos.2 (norm_pos_iff.2 ht)
  have h1 : IntegrableOn (fun s : ℝ => holderWeight (‖t‖⁻¹ * s)) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff holderWeight 0 ht').2
      (by rw [mul_zero]; exact integrableOn_holderWeight)
    exact this
  have h2 : IntegrableOn (fun s : ℝ => (((π * holderMass)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) t *
      (((‖t‖ ^ 3)⁻¹ * holderWeight (‖t‖⁻¹ * s) : ℝ) : ℂ)) (Ioi 0) :=
    ((h1.const_mul _).ofReal (𝕜 := ℂ)).const_mul _
  exact h2.congr_fun (fun s hs => (scaledKer_eq hs ht).symm) measurableSet_Ioi

lemma integral_weight_scaled {t : ℂ} (ht : t ≠ 0) :
    ∫ s in Ioi (0 : ℝ), holderWeight (‖t‖⁻¹ * s) = ‖t‖ * holderMass := by
  have ht' : (0 : ℝ) < ‖t‖⁻¹ := inv_pos.2 (norm_pos_iff.2 ht)
  rw [integral_comp_mul_left_Ioi holderWeight 0 ht', mul_zero, inv_inv, smul_eq_mul, holderMass]

/-- **The superposition** `∫₀^∞ s⁻² K(t/s) ds = 1/(π t)`. -/
lemma integral_scaledKer {t : ℂ} (ht : t ≠ 0) :
    ∫ s in Ioi (0 : ℝ), scaledKer s t = cauchyKer t := by
  have ht' : (0 : ℝ) < ‖t‖ := norm_pos_iff.2 ht
  rw [setIntegral_congr_fun measurableSet_Ioi fun s hs => scaledKer_eq hs ht]
  rw [integral_const_mul, integral_complex_ofReal, integral_const_mul, integral_weight_scaled ht,
    cauchyKer]
  have h1 : (starRingEnd ℂ) t * t = ((‖t‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hm : (holderMass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 holderMass_pos.ne'
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have ht'' : (‖t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht'.ne'
  push_cast at h1 ⊢
  field_simp
  linear_combination h1

lemma integral_norm_scaledKer {t : ℂ} (ht : t ≠ 0) :
    ∫ s in Ioi (0 : ℝ), ‖scaledKer s t‖ = ‖cauchyKer t‖ := by
  have ht' : (0 : ℝ) < ‖t‖ := norm_pos_iff.2 ht
  have hm := holderMass_pos
  have h1 : ∀ s ∈ Ioi (0 : ℝ), ‖scaledKer s t‖ =
      ((π * holderMass)⁻¹ * ‖t‖ * (‖t‖ ^ 3)⁻¹) * holderWeight (‖t‖⁻¹ * s) := fun s hs => by
    have hs : (0 : ℝ) < s := hs
    rw [scaledKer_eq hs ht, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      RCLike.norm_conj, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg
        (mul_nonneg (by positivity) (holderWeight_nonneg (by positivity)))]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul, integral_weight_scaled ht,
    cauchyKer, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  field_simp

lemma scaledKer_eq_zero {s : ℝ} (hs : 0 < s) {t : ℂ} (ht : s ≤ ‖t‖) : scaledKer s t = 0 := by
  rw [scaledKer, holderKer_eq_zero, mul_zero]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  exact (one_le_div hs).2 ht

lemma measurable_scaledKer : Measurable fun p : ℝ × ℂ => scaledKer p.1 p.2 := by
  unfold scaledKer
  refine Measurable.mul (Complex.measurable_ofReal.comp
    ((measurable_fst.pow_const 2).inv)) ?_
  exact contDiff_holderKer.continuous.measurable.comp
    ((Complex.measurable_ofReal.comp measurable_fst.inv).mul measurable_snd)


/-- The bounds for `K`: `K`, `DK` are bounded and Lipschitz continuous. -/
lemma exists_holderKer_bound : ∃ L : ℝ, 0 < L ∧ (∀ t, ‖holderKer t‖ ≤ L) ∧
    (∀ t t', ‖holderKer t - holderKer t'‖ ≤ L * ‖t - t'‖) ∧
    (∀ t, ‖fderiv ℝ holderKer t‖ ≤ L) ∧
    (∀ t t', ‖fderiv ℝ holderKer t - fderiv ℝ holderKer t'‖ ≤ L * ‖t - t'‖) := by
  have h0 := contDiff_holderKer
  have h1 : ContDiff ℝ ∞ (fderiv ℝ holderKer) := h0.fderiv_right (by simp)
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ holderKer)) := h1.fderiv_right (by simp)
  have c1 := hasCompactSupport_holderKer.fderiv (𝕜 := ℝ)
  have c2 := c1.fderiv (𝕜 := ℝ)
  obtain ⟨A, hA⟩ := hasCompactSupport_holderKer.exists_bound_of_continuous h0.continuous
  obtain ⟨B, hB⟩ := c1.exists_bound_of_continuous h1.continuous
  obtain ⟨C, hC⟩ := c2.exists_bound_of_continuous h2.continuous
  have hA0 := (norm_nonneg _).trans (hA 0)
  have hB0 := (norm_nonneg _).trans (hB 0)
  have hC0 := (norm_nonneg _).trans (hC 0)
  refine ⟨A + B + C + 1, by positivity, fun t => (hA t).trans (by linarith), fun t t' => ?_,
    fun t => (hB t).trans (by linarith), fun t t' => ?_⟩
  · refine (Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ => (h0.differentiable (by simp)) x) (fun x _ => hB x) convex_univ (mem_univ t')
      (mem_univ t)).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · refine (Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ => (h1.differentiable (by simp)) x) (fun x _ => hC x) convex_univ (mem_univ t')
      (mem_univ t)).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

lemma norm_scaledKer_le {L : ℝ} (hL : ∀ t, ‖holderKer t‖ ≤ L) (s : ℝ) (t : ℂ) :
    ‖scaledKer s t‖ ≤ (s ^ 2)⁻¹ * L := by
  rw [scaledKer, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hL _) (by positivity)

lemma norm_scaledKer_sub_le {L : ℝ} (hL : ∀ t t', ‖holderKer t - holderKer t'‖ ≤ L * ‖t - t'‖)
    {s : ℝ} (hs : 0 < s) (t t' : ℂ) :
    ‖scaledKer s t - scaledKer s t'‖ ≤ (s ^ 3)⁻¹ * (L * ‖t - t'‖) := by
  rw [scaledKer, scaledKer, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hL _ _) (by positivity)).trans (le_of_eq ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  field_simp

lemma contDiff_scaledKer (s : ℝ) : ContDiff ℝ ∞ (scaledKer s) :=
  contDiff_const.mul (contDiff_holderKer.comp (contDiff_const.mul contDiff_id))

/-! ## 2. The Cauchy transform as a superposition -/

/-- An integral over a disc. -/
lemma norm_integral_le_ball {h : ℂ → ℂ} {c : ℂ} {r B : ℝ} (hr : 0 ≤ r)
    (h0 : ∀ t, r < ‖t - c‖ → h t = 0) (hB : ∀ t, ‖h t‖ ≤ B) :
    ‖∫ t, h t‖ ≤ B * (π * r ^ 2) := by
  have h1 : ∫ t in closedBall c r, h t = ∫ t, h t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => h0 t (by
      rwa [mem_closedBall, not_le, dist_eq_norm] at ht)
  rw [← h1]
  refine (norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun t _ => hB t).trans
    (le_of_eq ?_)
  rw [Measure.real, Complex.volume_closedBall]
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr, mul_comm]

variable {g : ℂ → ℂ}

/-- The part of `Tg` of the scale `s`. -/
def scalePart (g : ℂ → ℂ) (s : ℝ) (z : ℂ) : ℂ := ∫ t, scaledKer s t * g (z - t)

lemma cauchyT_J_apply (g : ℂ → ℂ) (z : ℂ) :
    cauchyT nodeKS_J g z = ∫ t, cauchyKer t * g (z - t) := by
  rw [cauchyT_apply]; simp only [nodeKS_cmulL]

lemma ae_ne_zero_complex : ∀ᵐ t : ℂ, t ≠ 0 := by
  rw [ae_iff]; simp

/-- **`Tg = ∫₀^∞ (s⁻² K(·/s)) * g ds`.** -/
theorem cauchyT_superposition (hg : Continuous g) (hc : HasCompactSupport g) (z : ℂ) :
    IntegrableOn (fun s => scalePart g s z) (Ioi 0) ∧
      cauchyT nodeKS_J g z = ∫ s in Ioi (0 : ℝ), scalePart g s z := by
  have hi : Integrable fun t => cauchyKer t * g (z - t) := by
    have := integrable_cauchy (J₀ := nodeKS_J) hg hc z
    simpa only [nodeKS_cmulL] using this
  have hm : AEStronglyMeasurable (fun p : ℝ × ℂ => scaledKer p.1 p.2 * g (z - p.2))
      ((volume.restrict (Ioi 0)).prod volume) :=
    (measurable_scaledKer.mul (hg.measurable.comp (measurable_const.sub measurable_snd))
      ).aestronglyMeasurable
  have hprod : Integrable (fun p : ℝ × ℂ => scaledKer p.1 p.2 * g (z - p.2))
      ((volume.restrict (Ioi 0)).prod volume) := by
    rw [integrable_prod_iff' hm]
    constructor
    · filter_upwards [ae_ne_zero_complex] with t ht
      exact (integrableOn_scaledKer ht).mul_const _
    · refine hi.norm.congr ?_
      filter_upwards [ae_ne_zero_complex] with t ht
      simp only [norm_mul]
      rw [integral_mul_const, integral_norm_scaledKer ht]
  refine ⟨hprod.integral_prod_left, ?_⟩
  rw [cauchyT_J_apply]
  unfold scalePart
  rw [integral_integral_swap (f := fun s t => scaledKer s t * g (z - t)) hprod]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_complex] with t ht
  rw [integral_mul_const, integral_scaledKer ht]

lemma scalePart_eq (g : ℂ → ℂ) (s : ℝ) (z : ℂ) :
    scalePart g s z = ∫ y, scaledKer s (z - y) * g y := by
  rw [scalePart, ← integral_sub_left_eq_self (fun t => scaledKer s t * g (z - t)) volume z]
  simp

/-! ## 3. The estimate for bounded functions -/

/-- `s^{-1/2}` for `s ≤ 1`, `s⁻²` for `s > 1`. -/
def scaleMajorant (s : ℝ) : ℝ := if s ≤ 1 then s ^ (-(1 / 2) : ℝ) else s ^ (-2 : ℝ)

lemma integrableOn_scaleMajorant : IntegrableOn scaleMajorant (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ))]
  refine IntegrableOn.union ?_ ?_
  · have h : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    exact h.congr_fun (fun s hs => (if_pos hs.2).symm) measurableSet_Ioc
  · exact (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) one_pos).congr_fun
      (fun s hs => (if_neg (not_le.2 hs)).symm) measurableSet_Ioi

lemma rpow_neg_half {s : ℝ} (hs : 0 < s) : s ^ (-(1 / 2) : ℝ) = (√s)⁻¹ := by
  rw [Real.rpow_neg hs.le, Real.sqrt_eq_rpow]

lemma rpow_neg_two {s : ℝ} (hs : 0 < s) : s ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by
  rw [Real.rpow_neg hs.le]; norm_cast

section Bounded

variable {L M : ℝ} (hL0 : 0 < L) (hL : ∀ t, ‖holderKer t‖ ≤ L)
  (hL' : ∀ t t', ‖holderKer t - holderKer t'‖ ≤ L * ‖t - t'‖)
  (hs2 : ∀ y, 2 < ‖y‖ → g y = 0) (hM0 : 0 ≤ M) (hM : ∀ y, ‖g y‖ ≤ M)

include hL0 hL hs2 hM0 hM in
lemma norm_scalePart_le {s : ℝ} (hs : 0 < s) (z : ℂ) :
    ‖scalePart g s z‖ ≤ 4 * π * L * M * scaleMajorant s := by
  have hb : ∀ y, ‖scaledKer s (z - y) * g y‖ ≤ (s ^ 2)⁻¹ * L * M := fun y => by
    rw [norm_mul]
    exact mul_le_mul (norm_scaledKer_le hL s _) (hM y) (norm_nonneg _) (by positivity)
  rw [scalePart_eq]
  by_cases h1 : s ≤ 1
  · refine (norm_integral_le_ball (c := z) hs.le (fun t ht => ?_) hb).trans ?_
    · rw [norm_sub_rev] at ht
      rw [scaledKer_eq_zero hs ht.le, zero_mul]
    · rw [scaleMajorant, if_pos h1, rpow_neg_half hs]
      have h2 : 1 ≤ (√s)⁻¹ := (one_le_inv₀ (Real.sqrt_pos.2 hs)).2 (Real.sqrt_le_one.2 h1)
      have h3 : (s ^ 2)⁻¹ * L * M * (π * s ^ 2) = π * L * M := by field_simp
      rw [h3]
      have h4 : 0 ≤ π * L * M := by positivity
      nlinarith
  · refine (norm_integral_le_ball (c := 0) two_pos.le (fun t ht => ?_) hb).trans (le_of_eq ?_)
    · rw [sub_zero] at ht
      rw [hs2 t ht, mul_zero]
    · rw [scaleMajorant, if_neg h1, rpow_neg_two hs]; ring

include hL0 hL hL' hs2 hM0 hM in
lemma norm_scalePart_sub_le (hg : Continuous g) {s : ℝ} (hs : 0 < s) (z w : ℂ) :
    ‖scalePart g s z - scalePart g s w‖ ≤ 8 * π * L * M * √‖z - w‖ * scaleMajorant s := by
  have hP : (0 : ℝ) ≤ π * L * M := by positivity
  set d := ‖z - w‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hsq : √d * √d = d := Real.mul_self_sqrt hd0
  have hcs : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) 2) fun t ht => by
      rw [mem_closedBall_zero_iff]; by_contra h; exact ht (hs2 t (not_le.1 h))
  have hint : ∀ z, Integrable fun y => scaledKer s (z - y) * g y := fun z =>
    (((contDiff_scaledKer s).continuous.comp (continuous_const.sub continuous_id)).mul hg
      ).integrable_of_hasCompactSupport hcs.mul_left
  have hsub : scalePart g s z - scalePart g s w =
      ∫ y, (scaledKer s (z - y) - scaledKer s (w - y)) * g y := by
    rw [scalePart_eq, scalePart_eq, ← integral_sub (hint z) (hint w)]
    simp only [sub_mul]
  have hb : ∀ y, ‖(scaledKer s (z - y) - scaledKer s (w - y)) * g y‖ ≤
      (s ^ 3)⁻¹ * (L * d) * M := fun y => by
    rw [norm_mul]
    refine mul_le_mul ((norm_scaledKer_sub_le hL' hs _ _).trans (le_of_eq ?_)) (hM y)
      (norm_nonneg _) (by positivity)
    rw [sub_sub_sub_cancel_right]
  have hcrude : ‖scalePart g s z - scalePart g s w‖ ≤ 8 * π * L * M * scaleMajorant s := by
    refine (norm_sub_le _ _).trans ?_
    have h1 := norm_scalePart_le hL0 hL hs2 hM0 hM hs z
    have h2 := norm_scalePart_le hL0 hL hs2 hM0 hM hs w
    linarith
  have hφ : 0 ≤ scaleMajorant s := by
    unfold scaleMajorant; split_ifs <;> positivity
  by_cases h1 : s ≤ 1
  · rw [scaleMajorant, if_pos h1, rpow_neg_half hs]
    have hq : 0 < √s := Real.sqrt_pos.2 hs
    have hqq : √s * √s = s := Real.mul_self_sqrt hs.le
    rcases le_or_gt s d with h2 | h2
    · have h3 : ∀ z, ‖scalePart g s z‖ ≤ π * L * M := fun z => by
        rw [scalePart_eq]
        refine (norm_integral_le_ball (c := z) (B := (s ^ 2)⁻¹ * L * M) hs.le (fun t ht => ?_)
          fun y => ?_).trans (le_of_eq (by field_simp))
        · rw [norm_sub_rev] at ht
          rw [scaledKer_eq_zero hs ht.le, zero_mul]
        · rw [norm_mul]
          exact mul_le_mul (norm_scaledKer_le hL s _) (hM y) (norm_nonneg _) (by positivity)
      have h4 : 1 ≤ √d * (√s)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hq]; exact Real.sqrt_le_sqrt h2
      calc _ ≤ π * L * M + π * L * M := (norm_sub_le _ _).trans (add_le_add (h3 z) (h3 w))
        _ ≤ 8 * (π * L * M) * (√d * (√s)⁻¹) := by nlinarith
        _ = _ := by ring
    · rw [hsub]
      refine (norm_integral_le_ball (c := z) (r := 2 * s) (by positivity) (fun t ht => ?_)
        hb).trans ?_
      · rw [norm_sub_rev] at ht
        rw [scaledKer_eq_zero hs (by linarith), scaledKer_eq_zero hs, sub_self, zero_mul]
        have h5 : ‖z - t‖ ≤ d + ‖w - t‖ := by
          rw [hd, show z - t = (z - w) + (w - t) by ring]; exact norm_add_le _ _
        linarith
      · have h5 : (s ^ 3)⁻¹ * (L * d) * M * (π * (2 * s) ^ 2) = 4 * (π * L * M) * (d / s) := by
          field_simp; ring
        have h6 : d / s ≤ √d * (√s)⁻¹ := by
          have h7 : d / s = (√d * (√s)⁻¹) * (√d * (√s)⁻¹) := by
            field_simp; rw [sq, sq, hqq, hsq]; field_simp
          have h8 : √d * (√s)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one hq]; exact Real.sqrt_le_sqrt h2.le
          rw [h7]
          exact mul_le_of_le_one_left (by positivity) h8
        rw [h5]
        calc _ ≤ 4 * (π * L * M) * (√d * (√s)⁻¹) := mul_le_mul_of_nonneg_left h6 (by positivity)
          _ ≤ 8 * (π * L * M) * (√d * (√s)⁻¹) := by
            have : 0 ≤ (π * L * M) * (√d * (√s)⁻¹) := by positivity
            linarith
          _ = _ := by ring
  · have h1' := (not_le.1 h1)
    rcases le_or_gt 1 d with h2 | h2
    · have h3 : 1 ≤ √d := Real.one_le_sqrt.2 h2
      refine hcrude.trans ?_
      have : 0 ≤ 8 * π * L * M := by positivity
      nlinarith [mul_nonneg this hφ]
    · rw [hsub]
      refine (norm_integral_le_ball (c := 0) (r := 2) two_pos.le (fun t ht => ?_) hb).trans ?_
      · rw [sub_zero] at ht
        rw [hs2 t ht, mul_zero]
      · rw [scaleMajorant, if_neg h1, rpow_neg_two hs]
        have h3 : (s ^ 3)⁻¹ ≤ (s ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ h1'.le (by norm_num))
        have h4 : d ≤ √d := by
          have : √d ≤ 1 := Real.sqrt_le_one.2 h2.le
          nlinarith [Real.sqrt_nonneg d]
        calc (s ^ 3)⁻¹ * (L * d) * M * (π * 2 ^ 2) = 4 * (π * L * M) * (d * (s ^ 3)⁻¹) := by ring
          _ ≤ 4 * (π * L * M) * (√d * (s ^ 2)⁻¹) := mul_le_mul_of_nonneg_left
            (mul_le_mul h4 h3 (by positivity) (by positivity)) (by positivity)
          _ ≤ 8 * (π * L * M) * (√d * (s ^ 2)⁻¹) := by
            have : 0 ≤ (π * L * M) * (√d * (s ^ 2)⁻¹) := by positivity
            linarith
          _ = _ := by ring

end Bounded

/-- **The Cauchy transform of a bounded function** with support in the disc of radius `2`:
`|Tg| ≤ C sup |g|` and `|Tg(z) - Tg(w)| ≤ C sup |g| |z - w|^{1/2}`. -/
theorem exists_cauchyT_holder : ∃ C : ℝ, 0 < C ∧ ∀ g : ℂ → ℂ, Continuous g →
    (∀ y, 2 < ‖y‖ → g y = 0) → ∀ M : ℝ, (∀ y, ‖g y‖ ≤ M) →
    (∀ z, ‖cauchyT nodeKS_J g z‖ ≤ C * M) ∧
      ∀ z w, ‖cauchyT nodeKS_J g z - cauchyT nodeKS_J g w‖ ≤ C * M * √‖z - w‖ := by
  obtain ⟨L, hL0, hL, hL', -, -⟩ := exists_holderKer_bound
  set I := ∫ s in Ioi (0 : ℝ), scaleMajorant s with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun s hs => by
    have : (0 : ℝ) < s := hs
    unfold scaleMajorant; split_ifs <;> positivity
  refine ⟨8 * π * L * I + 1, by positivity, fun g hg hs2 M hM => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hcs : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) 2) fun t ht => by
      rw [mem_closedBall_zero_iff]; by_contra h; exact ht (hs2 t (not_le.1 h))
  constructor
  · intro z
    rw [(cauchyT_superposition hg hcs z).2]
    refine (norm_integral_le_of_norm_le (integrableOn_scaleMajorant.const_mul (4 * π * L * M))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using
        norm_scalePart_le hL0 hL hs2 hM0 hM hs z)).trans ?_
    rw [integral_const_mul]
    have : 0 ≤ π * L * M * I := by positivity
    nlinarith
  · intro z w
    rw [(cauchyT_superposition hg hcs z).2, (cauchyT_superposition hg hcs w).2,
      ← integral_sub (cauchyT_superposition hg hcs z).1 (cauchyT_superposition hg hcs w).1]
    refine (norm_integral_le_of_norm_le (integrableOn_scaleMajorant.const_mul
      (8 * π * L * M * √‖z - w‖))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using
        norm_scalePart_sub_le hL0 hL hL' hs2 hM0 hM hg hs z w)).trans ?_
    rw [integral_const_mul]
    have : 0 ≤ M * √‖z - w‖ := by positivity
    nlinarith

/-! ## 4. The estimate for the derivative -/

lemma fderiv_scaledKer (s : ℝ) (t v : ℂ) : fderiv ℝ (scaledKer s) t v =
    (((s ^ 2)⁻¹ : ℝ) : ℂ) * fderiv ℝ holderKer (((s⁻¹ : ℝ) : ℂ) * t) (((s⁻¹ : ℝ) : ℂ) * v) := by
  have h1 : HasFDerivAt (fun t : ℂ => ((s⁻¹ : ℝ) : ℂ) * t)
      (((s⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ) t := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) t).const_mul (((s⁻¹ : ℝ) : ℂ))
  have h2 := ((contDiff_holderKer.differentiable (by simp) _).hasFDerivAt.comp t h1).const_mul
    (((s ^ 2)⁻¹ : ℝ) : ℂ)
  have h3 : fderiv ℝ (scaledKer s) t = _ := h2.fderiv
  rw [h3]
  simp

lemma norm_fderiv_scaledKer_le {L : ℝ} (hL : ∀ t, ‖fderiv ℝ holderKer t‖ ≤ L) {s : ℝ}
    (hs : 0 < s) (t v : ℂ) : ‖fderiv ℝ (scaledKer s) t v‖ ≤ (s ^ 3)⁻¹ * (L * ‖v‖) := by
  rw [fderiv_scaledKer, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _))) (by positivity)).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  field_simp

lemma norm_fderiv_scaledKer_sub_le {L : ℝ}
    (hL : ∀ t t', ‖fderiv ℝ holderKer t - fderiv ℝ holderKer t'‖ ≤ L * ‖t - t'‖) {s : ℝ}
    (hs : 0 < s) (t t' v : ℂ) :
    ‖fderiv ℝ (scaledKer s) t v - fderiv ℝ (scaledKer s) t' v‖ ≤
      (s ^ 4)⁻¹ * (L * ‖t - t'‖ * ‖v‖) := by
  rw [fderiv_scaledKer, fderiv_scaledKer, ← mul_sub, ← sub_apply, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hL _ _) (norm_nonneg _))) (by positivity)).trans (le_of_eq ?_)
  rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  field_simp

lemma fderiv_scaledKer_eq_zero {s : ℝ} (hs : 0 < s) {t : ℂ} (ht : s < ‖t‖) (v : ℂ) :
    fderiv ℝ (scaledKer s) t v = 0 := by
  have h : scaledKer s =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds ht)] with x hx
    exact scaledKer_eq_zero hs (le_of_lt hx)
  rw [h.fderiv_eq]; simp

lemma hasCompactSupport_scaledKer {s : ℝ} (hs : 0 < s) : HasCompactSupport (scaledKer s) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) s) fun t ht => by
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact ht (scaledKer_eq_zero hs (not_le.1 h).le)

lemma continuous_fderiv_scaledKer (s : ℝ) (v : ℂ) :
    Continuous fun t => fderiv ℝ (scaledKer s) t v :=
  ((contDiff_scaledKer s).continuous_fderiv (by simp)).clm_apply continuous_const

/-- The derivative of the part of the scale `s`, by integration by parts. -/
lemma scalePart_fderiv (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {s : ℝ} (hs : 0 < s)
    (z v : ℂ) : scalePart (fun x => fderiv ℝ g x v) s z =
      ∫ t, fderiv ℝ (scaledKer s) t v * g (z - t) := by
  have h1 : ∀ t, HasFDerivAt (fun t => g (z - t)) (-(fderiv ℝ g (z - t))) t := fun t => by
    have h2 := ((hg.differentiable (by simp) (z - t)).hasFDerivAt).comp t
      ((hasFDerivAt_id (𝕜 := ℝ) t).const_sub z)
    exact h2.congr_fderiv (by ext w; simp)
  have hgc : Continuous fun t => g (z - t) := hg.continuous.comp (continuous_const.sub continuous_id)
  have hdc : Continuous fun t => fderiv ℝ (fun t => g (z - t)) t v := by
    simp only [(h1 _).fderiv]
    exact (((hg.continuous_fderiv (by simp)).comp
      (continuous_const.sub continuous_id)).clm_apply continuous_const).neg
  have hk := hasCompactSupport_scaledKer hs
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := scaledKer s) (g := fun t => g (z - t)) (v := v)
    (((continuous_fderiv_scaledKer s v).mul hgc).integrable_of_hasCompactSupport
      (((hk.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L v) rfl).mul_right))
    (((contDiff_scaledKer s).continuous.mul hdc).integrable_of_hasCompactSupport hk.mul_right)
    (((contDiff_scaledKer s).continuous.mul hgc).integrable_of_hasCompactSupport hk.mul_right)
    (fun x _ => (contDiff_scaledKer s).differentiable (by simp) x)
    (fun x _ => (h1 x).differentiableAt)
  rw [← neg_eq_iff_eq_neg] at key
  rw [← key, scalePart, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [(h1 t).fderiv]
  simp

lemma integral_fderiv_scaledKer {s : ℝ} (hs : 0 < s) (v : ℂ) :
    ∫ t, fderiv ℝ (scaledKer s) t v = 0 :=
  nodeBel_integral_fderiv_eq_zero ((contDiff_scaledKer s).of_le (by simp))
    (hasCompactSupport_scaledKer hs) v

lemma integrable_fderiv_scaledKer {s : ℝ} (hs : 0 < s) (v : ℂ) :
    Integrable fun t => fderiv ℝ (scaledKer s) t v :=
  (continuous_fderiv_scaledKer s v).integrable_of_hasCompactSupport
    (((hasCompactSupport_scaledKer hs).fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : ℂ →L[ℝ] ℂ => L v) rfl)

section Smooth

variable {L M : ℝ} (hL0 : 0 < L) (hL : ∀ t, ‖fderiv ℝ holderKer t‖ ≤ L)
  (hL' : ∀ t t', ‖fderiv ℝ holderKer t - fderiv ℝ holderKer t'‖ ≤ L * ‖t - t'‖)
  (hs2 : ∀ y, 2 < ‖y‖ → g y = 0) (hM0 : 0 ≤ M) (hM : ∀ y, ‖g y‖ ≤ M)
  (hH : ∀ y y', ‖g y - g y'‖ ≤ M * √‖y - y'‖) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)

include hL0 hL hM0 hH hg hc in
lemma norm_scalePart_fderiv_le_small {s : ℝ} (hs : 0 < s) (z v : ℂ) :
    ‖scalePart (fun x => fderiv ℝ g x v) s z‖ ≤ π * L * M * ‖v‖ * (√s)⁻¹ := by
  have hq : 0 < √s := Real.sqrt_pos.2 hs
  have h1 : scalePart (fun x => fderiv ℝ g x v) s z =
      ∫ t, fderiv ℝ (scaledKer s) t v * (g (z - t) - g z) := by
    simp only [mul_sub]
    rw [scalePart_fderiv hg hc hs, integral_sub, integral_mul_const, integral_fderiv_scaledKer hs,
      zero_mul, sub_zero]
    · exact ((continuous_fderiv_scaledKer s v).mul
        (hg.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ((((hasCompactSupport_scaledKer hs).fderiv (𝕜 := ℝ)).comp_left
          (g := fun L : ℂ →L[ℝ] ℂ => L v) rfl).mul_right)
    · exact (integrable_fderiv_scaledKer hs v).mul_const _
  rw [h1]
  refine (norm_integral_le_ball (c := 0) (B := (s ^ 3)⁻¹ * (L * ‖v‖) * (M * √s)) hs.le
    (fun t ht => ?_) fun t => ?_).trans (le_of_eq ?_)
  · rw [sub_zero] at ht
    rw [fderiv_scaledKer_eq_zero hs ht, zero_mul]
  · by_cases ht : s < ‖t‖
    · rw [fderiv_scaledKer_eq_zero hs ht, zero_mul, norm_zero]; positivity
    · rw [norm_mul]
      refine mul_le_mul (norm_fderiv_scaledKer_le hL hs t v) ((hH _ _).trans ?_) (norm_nonneg _)
        (by positivity)
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hM0
      simpa using not_lt.1 ht
  · have h2 : √s * √s = s := Real.mul_self_sqrt hs.le
    field_simp
    rw [sq, h2]; ring

include hL0 hL hs2 hM0 hM hH hg hc in
lemma norm_scalePart_fderiv_le {s : ℝ} (hs : 0 < s) (z v : ℂ) :
    ‖scalePart (fun x => fderiv ℝ g x v) s z‖ ≤ 4 * π * L * M * ‖v‖ * scaleMajorant s := by
  have hP : 0 ≤ π * L * M * ‖v‖ := by positivity
  by_cases h1 : s ≤ 1
  · rw [scaleMajorant, if_pos h1, rpow_neg_half hs]
    refine (norm_scalePart_fderiv_le_small hL0 hL hM0 hH hg hc hs z v).trans ?_
    have : 0 ≤ π * L * M * ‖v‖ * (√s)⁻¹ := by positivity
    linarith
  · have h1' := not_le.1 h1
    rw [scaleMajorant, if_neg h1, rpow_neg_two hs, scalePart_fderiv hg hc hs]
    refine (norm_integral_le_ball (c := z) (r := 2) (B := (s ^ 3)⁻¹ * (L * ‖v‖) * M) two_pos.le
      (fun t ht => ?_) fun t => ?_).trans ?_
    · rw [norm_sub_rev] at ht
      rw [hs2 _ ht, mul_zero]
    · rw [norm_mul]
      exact mul_le_mul (norm_fderiv_scaledKer_le hL hs t v) (hM _) (norm_nonneg _) (by positivity)
    · have h3 : (s ^ 3)⁻¹ ≤ (s ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ h1'.le (by norm_num))
      calc _ = 4 * (π * L * M * ‖v‖) * (s ^ 3)⁻¹ := by ring
        _ ≤ 4 * (π * L * M * ‖v‖) * (s ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring

include hL0 hL' hM0 hH hg hc in
lemma norm_scalePart_fderiv_sub_le {s : ℝ} (hs : 0 < s) (z w v : ℂ) (hd : ‖z - w‖ ≤ s) :
    ‖scalePart (fun x => fderiv ℝ g x v) s z - scalePart (fun x => fderiv ℝ g x v) s w‖ ≤
      8 * π * L * M * ‖v‖ * (‖z - w‖ * s ^ (-(3 / 2) : ℝ)) := by
  have hq : 0 < √s := Real.sqrt_pos.2 hs
  have hrp : s ^ (-(3 / 2) : ℝ) = (s * √s)⁻¹ := by
    rw [Real.rpow_neg hs.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hform : ∀ z, scalePart (fun x => fderiv ℝ g x v) s z =
      ∫ y, fderiv ℝ (scaledKer s) (z - y) v * g y := fun z => by
    rw [scalePart_fderiv hg hc hs,
      ← integral_sub_left_eq_self (fun t => fderiv ℝ (scaledKer s) t v * g (z - t)) volume z]
    simp
  have hci : ∀ z, Continuous fun y => fderiv ℝ (scaledKer s) (z - y) v := fun z =>
    (continuous_fderiv_scaledKer s v).comp (continuous_const.sub continuous_id)
  have hint : ∀ z, Integrable fun y => fderiv ℝ (scaledKer s) (z - y) v * g y := fun z =>
    ((hci z).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hint' : ∀ z, Integrable fun y => fderiv ℝ (scaledKer s) (z - y) v := fun z =>
    (integrable_fderiv_scaledKer hs v).comp_sub_left z
  have hz0 : ∀ z, ∫ y, fderiv ℝ (scaledKer s) (z - y) v = 0 := fun z => by
    rw [integral_sub_left_eq_self (fun t => fderiv ℝ (scaledKer s) t v) volume z,
      integral_fderiv_scaledKer hs]
  have h1 : scalePart (fun x => fderiv ℝ g x v) s z - scalePart (fun x => fderiv ℝ g x v) s w =
      ∫ y, (fderiv ℝ (scaledKer s) (z - y) v - fderiv ℝ (scaledKer s) (w - y) v) *
        (g y - g z) := by
    have e : ∀ y, (fderiv ℝ (scaledKer s) (z - y) v - fderiv ℝ (scaledKer s) (w - y) v) *
        (g y - g z) = (fderiv ℝ (scaledKer s) (z - y) v * g y -
          fderiv ℝ (scaledKer s) (w - y) v * g y) - (fderiv ℝ (scaledKer s) (z - y) v -
          fderiv ℝ (scaledKer s) (w - y) v) * g z := fun y => by ring
    have i3 : Integrable fun y => fderiv ℝ (scaledKer s) (z - y) v * g y -
        fderiv ℝ (scaledKer s) (w - y) v * g y := (hint z).sub (hint w)
    have i4 : Integrable fun y => (fderiv ℝ (scaledKer s) (z - y) v -
        fderiv ℝ (scaledKer s) (w - y) v) * g z := ((hint' z).sub (hint' w)).mul_const _
    simp only [e]
    rw [integral_sub i3 i4,
      integral_mul_const, integral_sub (hint' z) (hint' w), hz0, hz0, sub_zero, zero_mul, sub_zero,
      integral_sub (hint z) (hint w), hform, hform]
  rw [h1]
  refine (norm_integral_le_ball (c := z) (r := 2 * s)
    (B := (s ^ 4)⁻¹ * (L * ‖z - w‖ * ‖v‖) * (M * (2 * √s))) (by positivity)
    (fun y hy => ?_) fun y => ?_).trans (le_of_eq ?_)
  · rw [norm_sub_rev] at hy
    have h5 : ‖z - y‖ ≤ ‖z - w‖ + ‖w - y‖ := by
      rw [show z - y = (z - w) + (w - y) by ring]; exact norm_add_le _ _
    rw [fderiv_scaledKer_eq_zero hs (by linarith), fderiv_scaledKer_eq_zero hs (by linarith),
      sub_self, zero_mul]
  · by_cases hy : 2 * s < ‖z - y‖
    · have h5 : ‖z - y‖ ≤ ‖z - w‖ + ‖w - y‖ := by
        rw [show z - y = (z - w) + (w - y) by ring]; exact norm_add_le _ _
      rw [fderiv_scaledKer_eq_zero hs (by linarith), fderiv_scaledKer_eq_zero hs (by linarith),
        sub_self, zero_mul, norm_zero]
      positivity
    · rw [norm_mul]
      refine mul_le_mul ((norm_fderiv_scaledKer_sub_le hL' hs _ _ v).trans (le_of_eq ?_))
        ((hH _ _).trans (mul_le_mul_of_nonneg_left ?_ hM0)) (norm_nonneg _) (by positivity)
      · rw [sub_sub_sub_cancel_right]
      · rw [norm_sub_rev, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hs.le]
        linarith [not_lt.1 hy]
  · have h2 : √s * √s = s := Real.mul_self_sqrt hs.le
    rw [hrp]
    field_simp
    rw [sq (√s), h2]; ring

end Smooth

/-- `s^{-1/2}` for `s ≤ d`, `d s^{-3/2}` for `s > d`. -/
def splitMajorant (d s : ℝ) : ℝ :=
  if s ≤ d then s ^ (-(1 / 2) : ℝ) else d * s ^ (-(3 / 2) : ℝ)

lemma splitMajorant_integral {d : ℝ} (hd : 0 < d) :
    IntegrableOn (splitMajorant d) (Ioi 0) ∧ ∫ s in Ioi (0 : ℝ), splitMajorant d s = 4 * √d := by
  have h1 : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) (Ioc 0 d) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : IntegrableOn (fun s : ℝ => d * s ^ (-(3 / 2) : ℝ)) (Ioi d) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hd).const_mul d
  have e1 : EqOn (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) (splitMajorant d) (Ioc 0 d) :=
    fun s hs => (if_pos hs.2).symm
  have e2 : EqOn (fun s : ℝ => d * s ^ (-(3 / 2) : ℝ)) (splitMajorant d) (Ioi d) :=
    fun s hs => (if_neg (not_le.2 hs)).symm
  have i1 := h1.congr_fun e1 measurableSet_Ioc
  have i2 := h2.congr_fun e2 measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi hd.le]
  refine ⟨i1.union i2, ?_⟩
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2,
    ← setIntegral_congr_fun measurableSet_Ioc e1, ← setIntegral_congr_fun measurableSet_Ioi e2,
    ← intervalIntegral.integral_of_le hd.le, integral_rpow (Or.inl (by norm_num)),
    integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hd]
  have h3 : √d * √d = d := Real.mul_self_sqrt hd.le
  have hq : 0 < √d := Real.sqrt_pos.2 hd
  norm_num
  rw [Real.rpow_neg hd.le, ← Real.sqrt_eq_rpow]
  field_simp
  rw [sq, h3]; ring

/-- **The derivative of the Cauchy transform** of a smooth function with support in the disc of
radius `2`: `sup |D(Tg)|` and the Hölder constant of `D(Tg)` with exponent `1/2` are bounded by those
of `g`. -/
theorem exists_fderiv_cauchyT_holder : ∃ C : ℝ, 0 < C ∧ ∀ g : ℂ → ℂ, ContDiff ℝ ∞ g →
    (∀ y, 2 < ‖y‖ → g y = 0) → ∀ M : ℝ, (∀ y, ‖g y‖ ≤ M) →
    (∀ y y', ‖g y - g y'‖ ≤ M * √‖y - y'‖) →
    (∀ z, ‖fderiv ℝ (cauchyT nodeKS_J g) z‖ ≤ C * M) ∧
      ∀ z w, ‖fderiv ℝ (cauchyT nodeKS_J g) z - fderiv ℝ (cauchyT nodeKS_J g) w‖ ≤
        C * M * √‖z - w‖ := by
  obtain ⟨L, hL0, -, -, hL, hL'⟩ := exists_holderKer_bound
  set I := ∫ s in Ioi (0 : ℝ), scaleMajorant s with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun s hs => by
    have : (0 : ℝ) < s := hs
    unfold scaleMajorant; split_ifs <;> positivity
  refine ⟨4 * π * L * I + 32 * π * L, by positivity, fun g hg hs2 M hM hH => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hcs : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) 2) fun t ht => by
      rw [mem_closedBall_zero_iff]; by_contra h; exact ht (hs2 t (not_le.1 h))
  have hdc : ∀ v : ℂ, Continuous fun x => fderiv ℝ g x v := fun v =>
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdcs : ∀ v : ℂ, HasCompactSupport fun x => fderiv ℝ g x v := fun v =>
    (hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L v) rfl
  have hrep : ∀ z v, fderiv ℝ (cauchyT nodeKS_J g) z v =
      ∫ s in Ioi (0 : ℝ), scalePart (fun x => fderiv ℝ g x v) s z := fun z v => by
    rw [← (cauchyT_superposition (hdc v) (hdcs v) z).2,
      fderiv_cauchyT_apply (hg.of_le (by simp)) hcs]
    rfl
  constructor
  · intro z
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [hrep]
    refine (norm_integral_le_of_norm_le (integrableOn_scaleMajorant.const_mul
      (4 * π * L * M * ‖v‖)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using
          norm_scalePart_fderiv_le hL0 hL hs2 hM0 hM hH hg hcs hs z v)).trans ?_
    rw [integral_const_mul]
    have : 0 ≤ π * L * M * ‖v‖ := by positivity
    nlinarith
  · intro z w
    rcases eq_or_ne z w with rfl | hzw
    · simp
    have hd : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hP : 0 ≤ π * L * M * ‖v‖ := by positivity
    rw [sub_apply, hrep, hrep, ← integral_sub (cauchyT_superposition (hdc v) (hdcs v) z).1
      (cauchyT_superposition (hdc v) (hdcs v) w).1]
    refine (norm_integral_le_of_norm_le ((splitMajorant_integral hd).1.const_mul
      (8 * π * L * M * ‖v‖)) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs : 0 < s := hs
      rw [splitMajorant]
      split_ifs with h1
      · refine (norm_sub_le _ _).trans ?_
        have e1 := norm_scalePart_fderiv_le_small hL0 hL hM0 hH hg hcs hs z v
        have e2 := norm_scalePart_fderiv_le_small hL0 hL hM0 hH hg hcs hs w v
        rw [rpow_neg_half hs]
        have e3 : 0 ≤ π * L * M * ‖v‖ * (√s)⁻¹ := by positivity
        linarith
      · exact norm_scalePart_fderiv_sub_le hL0 hL' hM0 hH hg hcs hs z w v (not_le.1 h1).le
    · rw [integral_const_mul, (splitMajorant_integral hd).2]
      have e4 : 0 ≤ M * ‖v‖ * √‖z - w‖ := by positivity
      have e5 : 0 ≤ 4 * π * L * I * (M * ‖v‖ * √‖z - w‖) := by positivity
      linarith

end GWMemoir.General
