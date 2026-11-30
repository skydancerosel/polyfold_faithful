import GWMemoir.NodeBelPsi

/-!
# Estimates for the Cauchy transform of compactly supported data

C is the convolution with 1/(πz) of `CauchyTransform`, on functions ℂ → ℂ.

* `nodeBel_norm_cauchyT_le`: if g has support in the closed disc of radius R and |g| ≤ M,
  then |Cg| ≤ M·K_R on all of ℂ, with K_R = ∫_{|t| ≤ 1} |1/(πt)| + |B_R|/π.
* `nodeBel_cauchyT_decay`: if moreover g is continuous and ∫ g = 0, then
  |Cg(z)| ≤ 2R/(π|z|²)·∫|g| for |z| ≥ 2R.
* `nodeBel_delF_cauchyT`, `nodeBel_dbarF_cauchyT`: for compactly supported C¹ h,
  ∂(Ch) = C(∂h) and ∂̄(Ch) = h.
* `nodeBel_memLp_delF_cauchyT`: ∂(Ch) is in L², since ∂h has mean zero.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Complex Function Metric
open scoped FourierTransform SchwartzMap Real NNReal

noncomputable section

namespace GWMemoir

lemma nodeBel_cmulL_Jc (c v : ℂ) : cmulL nodeBel_Jc c v = c * v := by
  rw [cmulL_apply, nodeBel_Jc_apply, Complex.real_smul, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im c]
  ring

lemma nodeBel_cauchyT_apply (g : ℂ → ℂ) (z : ℂ) :
    cauchyT nodeBel_Jc g z = ∫ t, cauchyKer t * g (z - t) := by
  rw [cauchyT_apply]; simp only [nodeBel_cmulL_Jc]

/-- The constant ∫_{|t| ≤ 1} |1/(πt)| dA(t). -/
def nodeBel_c0 : ℝ := ∫ t, (closedBall (0 : ℂ) 1).indicator (fun t => ‖cauchyKer t‖) t

/-- The constant of the sup bound for the Cauchy transform of data supported in a disc. -/
def nodeBel_KR (R : ℝ) : ℝ := nodeBel_c0 + π⁻¹ * volume.real (closedBall (0 : ℂ) R)

lemma nodeBel_integrable_c0 :
    Integrable ((closedBall (0 : ℂ) 1).indicator (fun t => ‖cauchyKer t‖)) :=
  (integrable_indicator_iff measurableSet_closedBall).2
    (locallyIntegrable_cauchyKer.integrableOn_isCompact (isCompact_closedBall 0 1)).norm

lemma nodeBel_norm_cauchyKer_le {t : ℂ} (ht : 1 ≤ ‖t‖) : ‖cauchyKer t‖ ≤ π⁻¹ := by
  rw [norm_cauchyKer, Real.rpow_neg_one]
  have : ‖t‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have hp : 0 < π⁻¹ := by positivity
  nlinarith

/-- **Sup bound for the Cauchy transform.** If g has support in the closed disc
of radius R and |g| ≤ M, then |Cg| ≤ M·K_R everywhere. -/
theorem nodeBel_norm_cauchyT_le {g : ℂ → ℂ} {R M : ℝ}
    (hR : support g ⊆ closedBall 0 R) (hM : ∀ x, ‖g x‖ ≤ M) (z : ℂ) :
    ‖cauchyT nodeBel_Jc g z‖ ≤ M * nodeBel_KR R := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [nodeBel_cauchyT_apply]
  set F : ℂ → ℝ := fun t => M * ((closedBall (0 : ℂ) 1).indicator (fun t => ‖cauchyKer t‖) t
    + π⁻¹ * (closedBall z R).indicator (fun _ => (1 : ℝ)) t)
  have hF : Integrable F := by
    refine (nodeBel_integrable_c0.add (Integrable.const_mul ?_ _)).const_mul _
    exact (integrableOn_const (measure_closedBall_lt_top).ne).integrable_indicator
      measurableSet_closedBall
  have hb : ∀ t, ‖cauchyKer t * g (z - t)‖ ≤ F t := by
    intro t
    rw [norm_mul]
    by_cases ht : ‖t‖ ≤ 1
    · have h1 : t ∈ closedBall (0 : ℂ) 1 := by simpa using ht
      have h2 : 0 ≤ π⁻¹ * (closedBall z R).indicator (fun _ => (1 : ℝ)) t :=
        mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) t)
      simp only [F, Set.indicator_of_mem h1]
      nlinarith [hM (z - t), norm_nonneg (cauchyKer t), norm_nonneg (g (z - t))]
    · have h1 : t ∉ closedBall (0 : ℂ) 1 := by simpa using ht
      have hk := nodeBel_norm_cauchyKer_le (le_of_lt (not_le.1 ht))
      by_cases hz : z - t ∈ support g
      · have h2 : t ∈ closedBall z R := by
          have := hR hz
          rw [mem_closedBall, dist_zero_right] at this
          rwa [mem_closedBall, dist_eq_norm, norm_sub_rev]
        simp only [F, Set.indicator_of_mem h2, Set.indicator_of_notMem h1, zero_add, mul_one]
        nlinarith [hM (z - t), norm_nonneg (cauchyKer t), norm_nonneg (g (z - t))]
      · rw [notMem_support.1 hz, norm_zero, mul_zero]
        have h2 : 0 ≤ π⁻¹ * (closedBall z R).indicator (fun _ => (1 : ℝ)) t :=
          mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) t)
        have h3 : 0 ≤ (closedBall (0 : ℂ) 1).indicator (fun t => ‖cauchyKer t‖) t :=
          Set.indicator_nonneg (fun _ _ => norm_nonneg _) t
        exact mul_nonneg hM0 (add_nonneg h3 h2)
  refine (norm_integral_le_of_norm_le hF (Filter.Eventually.of_forall hb)).trans (le_of_eq ?_)
  simp only [F]
  rw [integral_const_mul, integral_add nodeBel_integrable_c0, integral_const_mul,
    integral_indicator_const _ measurableSet_closedBall, Measure.real,
    Measure.addHaar_closedBall_center]
  · simp [nodeBel_KR, nodeBel_c0, Measure.real]
  · exact ((integrableOn_const (measure_closedBall_lt_top).ne).integrable_indicator
      measurableSet_closedBall).const_mul _


/-- **Decay of the Cauchy transform of mean-zero data**: if g is continuous with support in the
closed disc of radius R > 0 and ∫ g = 0, then |Cg(z)| ≤ 2R/(π|z|²)·∫|g| for |z| ≥ 2R. -/
theorem nodeBel_cauchyT_decay {g : ℂ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g)
    {R : ℝ} (hR0 : 0 < R) (hR : support g ⊆ closedBall 0 R) (h0 : ∫ x, g x = 0) {z : ℂ}
    (hz : 2 * R ≤ ‖z‖) :
    ‖cauchyT nodeBel_Jc g z‖ ≤ 2 * R / (π * ‖z‖ ^ 2) * ∫ x, ‖g x‖ := by
  have hz0 : 0 < ‖z‖ := by linarith
  have hzne : z ≠ 0 := norm_pos_iff.1 hz0
  have hi : Integrable fun t => cauchyKer t * g (z - t) := by
    have := integrable_cauchy (J₀ := nodeBel_Jc) hg hc z
    simpa only [nodeBel_cmulL_Jc] using this
  have hi' : Integrable fun x => cauchyKer (z - x) * g x := by
    have := hi.comp_sub_left z
    simpa only [sub_sub_cancel] using this
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hc
  have e1 : cauchyT nodeBel_Jc g z = ∫ x, (cauchyKer (z - x) - cauchyKer z) * g x := by
    rw [nodeBel_cauchyT_apply, ← integral_sub_left_eq_self _ volume z]
    simp only [sub_sub_cancel, sub_mul]
    rw [integral_sub hi' (hgi.const_mul _), integral_const_mul, h0, mul_zero, sub_zero]
  rw [e1, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hgi.norm).const_mul _)
    (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ support g
  · have hxR : ‖x‖ ≤ R := by simpa using hR hx
    have hzx : ‖z‖ / 2 ≤ ‖z - x‖ := by
      have := norm_sub_norm_le z x
      linarith
    have hzx0 : 0 < ‖z - x‖ := by linarith
    have hne : z - x ≠ 0 := norm_pos_iff.1 hzx0
    have e2 : cauchyKer (z - x) - cauchyKer z = x / (π * ((z - x) * z)) := by
      unfold cauchyKer
      have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
      ring
    rw [norm_mul, e2, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hp := Real.pi_pos
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ‖x‖ * ‖z‖ ≤ 2 * R * ‖z - x‖ := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ π * ‖z‖)
    nlinarith
  · rw [notMem_support.1 hx, mul_zero, norm_zero]
    simp

/-- The integral of a directional derivative of a compactly supported C¹ function vanishes. -/
lemma nodeBel_integral_fderiv_eq_zero {h : ℂ → ℂ} (hh : ContDiff ℝ 1 h)
    (hc : HasCompactSupport h) (v : ℂ) : ∫ x, fderiv ℝ h x v = 0 := by
  have hd : Continuous fun x => fderiv ℝ h x v :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcd : HasCompactSupport fun x => fderiv ℝ h x v :=
    (HasCompactSupport.fderiv (𝕜 := ℝ) hc).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L v) rfl
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : ℂ => (1 : ℂ)) (g := h) (v := v) (by simp)
    (by simpa using hd.integrable_of_hasCompactSupport hcd)
    (by simpa using hh.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _)
    (fun x _ => (hh.differentiable one_ne_zero).differentiableAt)
  simpa using this

/-! ## ∂ and ∂̄ of the Cauchy transform -/

/-- The operator ∂ = (∂ₓ − i∂_y)/2 on functions ℂ → ℂ. -/
def nodeBel_delF (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ F z 1 - I * fderiv ℝ F z I)

/-- The operator ∂̄ = (∂ₓ + i∂_y)/2 on functions ℂ → ℂ. -/
def nodeBel_dbarF (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ F z 1 + I * fderiv ℝ F z I)

lemma nodeBel_dbar_eq (F : ℂ → ℂ) (z : ℂ) : dbar nodeBel_Jc F z = nodeBel_dbarF F z := by
  rw [dbar, nodeBel_Jc_apply, nodeBel_dbarF, Complex.real_smul]
  push_cast; ring

variable {h : ℂ → ℂ}

lemma nodeBel_continuous_cauchyT {g : ℂ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Continuous (cauchyT nodeBel_Jc g) :=
  hc.continuous_convolution_right (cmulL nodeBel_Jc) locallyIntegrable_cauchyKer hg

lemma nodeBel_continuous_fderiv_apply (hh : ContDiff ℝ 1 h) (v : ℂ) :
    Continuous fun x => fderiv ℝ h x v :=
  (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma nodeBel_hasCompactSupport_fderiv_apply (hc : HasCompactSupport h) (v : ℂ) :
    HasCompactSupport fun x => fderiv ℝ h x v :=
  (HasCompactSupport.fderiv (𝕜 := ℝ) hc).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L v) rfl

lemma nodeBel_fderiv_cauchyT (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (z v : ℂ) :
    fderiv ℝ (cauchyT nodeBel_Jc h) z v = cauchyT nodeBel_Jc (fun x => fderiv ℝ h x v) z :=
  fderiv_cauchyT_apply hh hc z v

lemma nodeBel_integrable_cauchy {g : ℂ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g)
    (z : ℂ) : Integrable fun t => cauchyKer t * g (z - t) := by
  have := integrable_cauchy (J₀ := nodeBel_Jc) hg hc z
  simpa only [nodeBel_cmulL_Jc] using this

/-- ∂(Ch) = C(∂h) for compactly supported C¹ h. -/
lemma nodeBel_delF_cauchyT (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (z : ℂ) :
    nodeBel_delF (cauchyT nodeBel_Jc h) z = cauchyT nodeBel_Jc (nodeBel_delF h) z := by
  have i1 := nodeBel_integrable_cauchy (nodeBel_continuous_fderiv_apply hh 1)
    (nodeBel_hasCompactSupport_fderiv_apply hc 1) z
  have i2 := nodeBel_integrable_cauchy (nodeBel_continuous_fderiv_apply hh I)
    (nodeBel_hasCompactSupport_fderiv_apply hc I) z
  rw [nodeBel_delF, nodeBel_fderiv_cauchyT hh hc, nodeBel_fderiv_cauchyT hh hc,
    nodeBel_cauchyT_apply, nodeBel_cauchyT_apply, nodeBel_cauchyT_apply,
    ← integral_const_mul, ← integral_sub i1 (i2.const_mul _), ← integral_const_mul]
  congr 1; ext t; simp only [nodeBel_delF]; ring

/-- ∂̄(Ch) = h for compactly supported C¹ h (Pompeiu's formula). -/
lemma nodeBel_dbarF_cauchyT (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (z : ℂ) :
    nodeBel_dbarF (cauchyT nodeBel_Jc h) z = h z := by
  rw [← nodeBel_dbar_eq]; exact dbar_cauchyT nodeBel_Jc_sq hh hc z

lemma nodeBel_continuous_delF (hh : ContDiff ℝ 1 h) : Continuous (nodeBel_delF h) := by
  unfold nodeBel_delF
  exact continuous_const.mul ((nodeBel_continuous_fderiv_apply hh 1).sub
    (continuous_const.mul (nodeBel_continuous_fderiv_apply hh I)))

lemma nodeBel_support_delF : support (nodeBel_delF h) ⊆ tsupport h := by
  intro x hx
  refine support_fderiv_subset (𝕜 := ℝ) (f := h) ?_
  intro h0
  apply hx
  simp [nodeBel_delF, h0]

lemma nodeBel_hasCompactSupport_delF (hc : HasCompactSupport h) :
    HasCompactSupport (nodeBel_delF h) :=
  IsCompact.of_isClosed_subset hc (isClosed_tsupport _)
    (closure_minimal nodeBel_support_delF (isClosed_tsupport h))

lemma nodeBel_integral_delF (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) :
    ∫ x, nodeBel_delF h x = 0 := by
  have i1 := (nodeBel_continuous_fderiv_apply hh 1).integrable_of_hasCompactSupport
    (μ := volume) (nodeBel_hasCompactSupport_fderiv_apply hc 1)
  have i2 := (nodeBel_continuous_fderiv_apply hh I).integrable_of_hasCompactSupport
    (μ := volume) (nodeBel_hasCompactSupport_fderiv_apply hc I)
  simp only [nodeBel_delF]
  rw [integral_const_mul, integral_sub i1 (i2.const_mul _), integral_const_mul,
    nodeBel_integral_fderiv_eq_zero hh hc, nodeBel_integral_fderiv_eq_zero hh hc]
  ring

/-- A continuous function bounded by A and by D/|z|² for |z| ≥ 2R (R ≥ 1) is in L². -/
lemma nodeBel_memLp_of_decay {w : ℂ → ℂ} (hw : Continuous w) {A D R : ℝ} (hR : 1 ≤ R)
    (hA : ∀ z, ‖w z‖ ≤ A) (hD : ∀ z, 2 * R ≤ ‖z‖ → ‖w z‖ ≤ D / ‖z‖ ^ 2) :
    MemLp w 2 volume := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hm := (nodeBel_memLp_hn (s := 2) (n := 0) (by norm_num)).const_mul
    (A * (1 + 4 * R ^ 2) + 2 * |D|)
  refine hm.of_le hw.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  have hp := nodeBel_one_add_pos z
  have e : nodeBel_hn 2 0 z = (1 + ‖z‖ ^ 2)⁻¹ := by
    simp [nodeBel_hn, nodeBel_w, Real.rpow_neg_one]
  rw [e, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ hp]
  by_cases hz : 2 * R ≤ ‖z‖
  · have h1 := hD z hz
    have hz1 : 1 ≤ ‖z‖ := by linarith
    have hz2 : 0 < ‖z‖ ^ 2 := by positivity
    have h2 : ‖w z‖ * ‖z‖ ^ 2 ≤ |D| := by
      rw [le_div_iff₀ hz2] at h1; exact h1.trans (le_abs_self D)
    have h3 : 1 + ‖z‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := by nlinarith
    have h4 : 0 ≤ A * (1 + 4 * R ^ 2) := by positivity
    nlinarith [norm_nonneg (w z)]
  · have h1 : ‖z‖ ^ 2 ≤ 4 * R ^ 2 := by
      have : ‖z‖ < 2 * R := not_le.1 hz
      nlinarith [norm_nonneg z]
    have h2 := hA z
    have h3 : 0 ≤ 2 * |D| * 1 := by positivity
    nlinarith [norm_nonneg (w z), abs_nonneg D]

/-- **∂(Ch) is in L²** for compactly supported C¹ h. -/
theorem nodeBel_memLp_delF_cauchyT (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) :
    MemLp (nodeBel_delF (cauchyT nodeBel_Jc h)) 2 volume := by
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.subset_closedBall 0
  set R := max R₀ 1
  have hR : tsupport h ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall
    (le_max_left _ _))
  have hR1 : 1 ≤ R := le_max_right _ _
  set g := nodeBel_delF h
  have hg := nodeBel_continuous_delF hh
  have hgc := nodeBel_hasCompactSupport_delF hc
  have hgR : support g ⊆ closedBall 0 R := nodeBel_support_delF.trans hR
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hgc
  have e : nodeBel_delF (cauchyT nodeBel_Jc h) = cauchyT nodeBel_Jc g :=
    funext (nodeBel_delF_cauchyT hh hc)
  rw [e]
  exact nodeBel_memLp_of_decay (D := 2 * R / π * ∫ x, ‖g x‖)
    (nodeBel_continuous_cauchyT hg hgc) hR1 (nodeBel_norm_cauchyT_le hgR hM)
    (fun z hz => (nodeBel_cauchyT_decay hg hgc (by linarith) hgR
      (nodeBel_integral_delF hh hc) hz).trans (le_of_eq (by field_simp; rfl)))

end GWMemoir
