import GWMemoir.NodeBelL2

/-!
# The Sobolev spaces H^s(ℂ) in the Fourier-weighted model (partial result)

This file is the Sobolev stage of the Beltrami route (see `NodeBelL2`). For s ≥ 0 it builds
H^s(ℂ) = {f ∈ L² : (1 + |ξ|²)^{s/2} 𝓕f ∈ L²} with the norm ‖(1 + |ξ|²)^{s/2} 𝓕f‖_{L²}.

* `nodeBel_w t ξ = (1 + ‖ξ‖²)^t`, the Bessel weight, and Peetre's inequality
  `nodeBel_peetre`: w_t(ξ) ≤ 2^t w_t(η) w_t(ξ − η) for t ≥ 0.
* `nodeBel_H s`: the Hilbert space H^s, in the model G = w_{s/2}·𝓕f ∈ L²; `nodeBel_real s`
  sends G to f = 𝓕⁻¹(w_{-s/2} G) ∈ L², a continuous linear injection of norm ≤ 1.
* `nodeBel_mem_H_iff_partial`: f ∈ L² lies in the image exactly when w_{s/2}·𝓕f ∈ L², and
  `nodeBel_norm_H_partial`: the norm of G is ‖w_{s/2}·𝓕f‖_{L²}.
* `nodeBel_ofSchwartz`: Schwartz functions lie in every H^s.
* `nodeBel_real_B_partial`: the Beurling transform acts on H^s as the linear isometry
  equivalence `nodeBel_Msym` of the model.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Complex
open scoped ENNReal FourierTransform SchwartzMap Real NNReal

noncomputable section

namespace GWMemoir

/-! ## The Bessel weight -/

/-- The Bessel weight (1 + ‖ξ‖²)^t. -/
def nodeBel_w (t : ℝ) (ξ : ℂ) : ℝ := (1 + ‖ξ‖ ^ 2) ^ t

lemma nodeBel_one_add_pos (ξ : ℂ) : 0 < 1 + ‖ξ‖ ^ 2 := by positivity

lemma nodeBel_w_pos (t : ℝ) (ξ : ℂ) : 0 < nodeBel_w t ξ :=
  Real.rpow_pos_of_pos (nodeBel_one_add_pos ξ) t

lemma nodeBel_w_neg (t : ℝ) (ξ : ℂ) : nodeBel_w (-t) ξ = (nodeBel_w t ξ)⁻¹ :=
  Real.rpow_neg (nodeBel_one_add_pos ξ).le t

lemma nodeBel_w_mul_neg (t : ℝ) (ξ : ℂ) : nodeBel_w t ξ * nodeBel_w (-t) ξ = 1 := by
  rw [nodeBel_w_neg, mul_inv_cancel₀ (nodeBel_w_pos t ξ).ne']

lemma nodeBel_w_le_one {t : ℝ} (ht : t ≤ 0) (ξ : ℂ) : nodeBel_w t ξ ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) ht

lemma nodeBel_w_hasTemperateGrowth (t : ℝ) : (nodeBel_w t).HasTemperateGrowth :=
  Function.hasTemperateGrowth_one_add_norm_sq_rpow (H := ℂ) t

lemma nodeBel_continuous_w (t : ℝ) : Continuous (nodeBel_w t) :=
  (nodeBel_w_hasTemperateGrowth t).1.continuous

lemma nodeBel_peetre_base (ξ η : ℂ) :
    1 + ‖ξ‖ ^ 2 ≤ 2 * ((1 + ‖η‖ ^ 2) * (1 + ‖ξ - η‖ ^ 2)) := by
  have h : ‖ξ‖ ≤ ‖η‖ + ‖ξ - η‖ := by simpa using norm_add_le η (ξ - η)
  have h0 := norm_nonneg ξ
  have h1 := norm_nonneg η
  have h2 := norm_nonneg (ξ - η)
  have h3 : ‖ξ‖ ^ 2 ≤ (‖η‖ + ‖ξ - η‖) ^ 2 := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (‖η‖ - ‖ξ - η‖), mul_nonneg (sq_nonneg ‖η‖) (sq_nonneg ‖ξ - η‖)]

/-- **Peetre's inequality** for the Bessel weight. -/
lemma nodeBel_peetre {t : ℝ} (ht : 0 ≤ t) (ξ η : ℂ) :
    nodeBel_w t ξ ≤ 2 ^ t * (nodeBel_w t η * nodeBel_w t (ξ - η)) := by
  unfold nodeBel_w
  rw [← Real.mul_rpow (nodeBel_one_add_pos η).le (nodeBel_one_add_pos (ξ - η)).le,
    ← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow (nodeBel_one_add_pos ξ).le (nodeBel_peetre_base ξ η) ht

/-- The kernel weight w_t(ξ) w_t(η)⁻¹ w_t(ξ − η)⁻¹, bounded by 2^t. -/
def nodeBel_kw (t : ℝ) (ξ η : ℂ) : ℝ :=
  nodeBel_w t ξ * (nodeBel_w (-t) η * nodeBel_w (-t) (ξ - η))

lemma nodeBel_kw_nonneg (t : ℝ) (ξ η : ℂ) : 0 ≤ nodeBel_kw t ξ η := by
  unfold nodeBel_kw
  have := nodeBel_w_pos t ξ
  have := nodeBel_w_pos (-t) η
  have := nodeBel_w_pos (-t) (ξ - η)
  positivity

lemma nodeBel_kw_le {t : ℝ} (ht : 0 ≤ t) (ξ η : ℂ) : nodeBel_kw t ξ η ≤ 2 ^ t := by
  unfold nodeBel_kw
  rw [nodeBel_w_neg, nodeBel_w_neg, ← mul_inv]
  have hp : 0 < nodeBel_w t η * nodeBel_w t (ξ - η) :=
    mul_pos (nodeBel_w_pos t η) (nodeBel_w_pos t (ξ - η))
  rw [← div_eq_mul_inv, div_le_iff₀ hp]
  exact nodeBel_peetre ht ξ η

lemma nodeBel_continuous_kw (t : ℝ) :
    Continuous fun p : ℂ × ℂ => nodeBel_kw t p.1 p.2 := by
  unfold nodeBel_kw
  exact ((nodeBel_continuous_w t).comp continuous_fst).mul
    (((nodeBel_continuous_w (-t)).comp continuous_snd).mul
      ((nodeBel_continuous_w (-t)).comp (continuous_fst.sub continuous_snd)))

/-! ## The weight as an L^∞ multiplier -/

lemma nodeBel_norm_wc_le {t : ℝ} (ht : t ≤ 0) (ξ : ℂ) : ‖((nodeBel_w t ξ : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (nodeBel_w_pos t ξ).le]
  exact nodeBel_w_le_one ht ξ

/-- The weight w_t, t ≤ 0, as an element of L^∞. -/
def nodeBel_wL (t : ℝ) (ht : t ≤ 0) : nodeBel_Linf :=
  (memLp_top_of_bound
    (Complex.continuous_ofReal.comp (nodeBel_continuous_w t)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (nodeBel_norm_wc_le ht))).toLp _

lemma nodeBel_wL_ae {t : ℝ} (ht : t ≤ 0) :
    (nodeBel_wL t ht : ℂ → ℂ) =ᵐ[volume] fun ξ => ((nodeBel_w t ξ : ℝ) : ℂ) :=
  MemLp.coeFn_toLp _

lemma nodeBel_neg_half_nonpos (s : ℝ≥0) : -((s : ℝ) / 2) ≤ 0 :=
  neg_nonpos.2 (by positivity)

/-! ## The model of H^s -/

/-- **H^s(ℂ), s ≥ 0**, in the Fourier-weighted model: G ∈ L² stands for the function
f = 𝓕⁻¹(w_{-s/2} G), so that G = w_{s/2}·𝓕f and ‖G‖ is the H^s norm of f
(`nodeBel_mem_H_iff_partial`, `nodeBel_norm_H_partial`). It is a Hilbert space. -/
abbrev nodeBel_H (_s : ℝ≥0) : Type := nodeBel_L2

/-- The function f ∈ L² represented by an element of the model of H^s. -/
def nodeBel_real (s : ℝ≥0) : nodeBel_H s →L[ℂ] nodeBel_L2 :=
  ((Lp.fourierTransformₗᵢ ℂ ℂ).symm : nodeBel_L2 →L[ℂ] nodeBel_L2).comp
    (nodeBel_M (nodeBel_wL _ (nodeBel_neg_half_nonpos s)))

lemma nodeBel_real_apply (s : ℝ≥0) (G : nodeBel_H s) :
    nodeBel_real s G = 𝓕⁻ (nodeBel_M (nodeBel_wL _ (nodeBel_neg_half_nonpos s)) G) := rfl

lemma nodeBel_fourier_real (s : ℝ≥0) (G : nodeBel_H s) :
    𝓕 (nodeBel_real s G) = nodeBel_M (nodeBel_wL _ (nodeBel_neg_half_nonpos s)) G :=
  (Lp.fourierTransformₗᵢ ℂ ℂ).apply_symm_apply _

lemma nodeBel_M_wL_ae (s : ℝ≥0) (G : nodeBel_L2) :
    (nodeBel_M (nodeBel_wL _ (nodeBel_neg_half_nonpos s)) G : ℂ → ℂ) =ᵐ[volume]
      fun ξ => ((nodeBel_w (-((s : ℝ) / 2)) ξ : ℝ) : ℂ) * G ξ := by
  filter_upwards [nodeBel_M_ae (nodeBel_wL _ (nodeBel_neg_half_nonpos s)) G,
    nodeBel_wL_ae (nodeBel_neg_half_nonpos s)] with ξ h1 h2
  rw [h1, h2]

/-- H^s embeds in L² with norm at most 1. -/
lemma nodeBel_norm_real_le (s : ℝ≥0) (G : nodeBel_H s) : ‖nodeBel_real s G‖ ≤ ‖G‖ := by
  rw [nodeBel_real_apply]
  change ‖(Lp.fourierTransformₗᵢ ℂ ℂ).symm _‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top G) (eLpNorm_mono_ae ?_)
  filter_upwards [nodeBel_M_wL_ae s G] with ξ h
  rw [h, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (nodeBel_norm_wc_le (nodeBel_neg_half_nonpos s) ξ)

lemma nodeBel_wc_mul_neg (t : ℝ) (ξ : ℂ) :
    ((nodeBel_w t ξ : ℝ) : ℂ) * ((nodeBel_w (-t) ξ : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, nodeBel_w_mul_neg, Complex.ofReal_one]

/-- The weighted Fourier transform w_{s/2}·𝓕f of the function represented by G is G. -/
lemma nodeBel_weighted_real_ae (s : ℝ≥0) (G : nodeBel_H s) :
    (fun ξ => ((nodeBel_w ((s : ℝ) / 2) ξ : ℝ) : ℂ) * 𝓕 (nodeBel_real s G) ξ) =ᵐ[volume] G := by
  rw [nodeBel_fourier_real]
  filter_upwards [nodeBel_M_wL_ae s G] with ξ h
  rw [h, ← mul_assoc, nodeBel_wc_mul_neg, one_mul]

/-- **The H^s norm**: the norm of G is ‖w_{s/2}·𝓕f‖_{L²} for the function f it represents. -/
theorem nodeBel_norm_H_partial (s : ℝ≥0) (G : nodeBel_H s) :
    ‖G‖ = (eLpNorm (fun ξ => ((nodeBel_w ((s : ℝ) / 2) ξ : ℝ) : ℂ) *
      𝓕 (nodeBel_real s G) ξ) 2 volume).toReal := by
  rw [eLpNorm_congr_ae (nodeBel_weighted_real_ae s G), Lp.norm_def]

/-- **Membership in H^s**: f ∈ L² is represented by an element of the model exactly when
w_{s/2}·𝓕f ∈ L², and then by exactly one element. -/
theorem nodeBel_mem_H_iff_partial (s : ℝ≥0) (f : nodeBel_L2) :
    (∃ G : nodeBel_H s, nodeBel_real s G = f) ↔
      MemLp (fun ξ => ((nodeBel_w ((s : ℝ) / 2) ξ : ℝ) : ℂ) * 𝓕 f ξ) 2 volume := by
  constructor
  · rintro ⟨G, rfl⟩
    exact (Lp.memLp G).ae_eq (nodeBel_weighted_real_ae s G).symm
  · intro h
    refine ⟨h.toLp _, ?_⟩
    have e : nodeBel_M (nodeBel_wL _ (nodeBel_neg_half_nonpos s)) (h.toLp _) = 𝓕 f := by
      apply Lp.ext
      filter_upwards [nodeBel_M_wL_ae s (h.toLp _), h.coeFn_toLp] with ξ h1 h2
      rw [h1, h2, ← mul_assoc, mul_comm (((nodeBel_w _ ξ : ℝ) : ℂ)), nodeBel_wc_mul_neg,
        one_mul]
    rw [nodeBel_real_apply, e]
    exact (Lp.fourierTransformₗᵢ ℂ ℂ).symm_apply_apply f

theorem nodeBel_real_injective (s : ℝ≥0) : Function.Injective (nodeBel_real s) := by
  intro G G' h
  have h' := nodeBel_weighted_real_ae s G
  rw [h] at h'
  exact Lp.ext (h'.symm.trans (nodeBel_weighted_real_ae s G'))

/-! ## Schwartz functions lie in H^s -/

/-- The weighted Fourier transform w_{s/2}·𝓕f of a Schwartz function, a Schwartz function. -/
def nodeBel_wF (s : ℝ≥0) (f : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (nodeBel_w ((s : ℝ) / 2)) (𝓕 f)

lemma nodeBel_wF_apply (s : ℝ≥0) (f : 𝓢(ℂ, ℂ)) (ξ : ℂ) :
    nodeBel_wF s f ξ = ((nodeBel_w ((s : ℝ) / 2) ξ : ℝ) : ℂ) * 𝓕 f ξ := by
  rw [nodeBel_wF, SchwartzMap.smulLeftCLM_apply_apply (nodeBel_w_hasTemperateGrowth _),
    Complex.real_smul]

/-- A Schwartz function as an element of H^s. -/
def nodeBel_ofSchwartz (s : ℝ≥0) (f : 𝓢(ℂ, ℂ)) : nodeBel_H s := (nodeBel_wF s f).toLp 2

lemma nodeBel_real_ofSchwartz (s : ℝ≥0) (f : 𝓢(ℂ, ℂ)) :
    nodeBel_real s (nodeBel_ofSchwartz s f) = f.toLp 2 := by
  have e : nodeBel_M (nodeBel_wL _ (nodeBel_neg_half_nonpos s)) (nodeBel_ofSchwartz s f) =
      𝓕 (f.toLp 2) := by
    rw [SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    have h2' : (nodeBel_ofSchwartz s f : ℂ → ℂ) =ᵐ[volume] nodeBel_wF s f :=
      SchwartzMap.coeFn_toLp _ _ _
    filter_upwards [nodeBel_M_wL_ae s (nodeBel_ofSchwartz s f), h2',
      SchwartzMap.coeFn_toLp (𝓕 f) 2 volume] with ξ h1 h2 h3
    rw [h1, h2, h3, nodeBel_wF_apply, ← mul_assoc, mul_comm (((nodeBel_w _ ξ : ℝ) : ℂ)),
      nodeBel_wc_mul_neg, one_mul]
  rw [nodeBel_real_apply, e]
  exact (Lp.fourierTransformₗᵢ ℂ ℂ).symm_apply_apply _

/-! ## The Beurling transform on H^s -/

lemma nodeBel_Msym_M_comm (g : nodeBel_Linf) (G : nodeBel_L2) :
    nodeBel_Msym (nodeBel_M g G) = nodeBel_M g (nodeBel_Msym G) := by
  rw [nodeBel_Msym_apply, nodeBel_Msym_apply]
  apply Lp.ext
  filter_upwards [nodeBel_M_ae nodeBel_symL (nodeBel_M g G), nodeBel_M_ae g G,
    nodeBel_M_ae g (nodeBel_M nodeBel_symL G), nodeBel_M_ae nodeBel_symL G] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

/-- **The Beurling transform on H^s** is the linear isometry equivalence `nodeBel_Msym` of the
model: B maps the function represented by G to the one represented by `nodeBel_Msym G`. -/
theorem nodeBel_real_B_partial (s : ℝ≥0) (G : nodeBel_H s) :
    nodeBel_B (nodeBel_real s G) = nodeBel_real s (nodeBel_Msym G) := by
  rw [nodeBel_B_apply, nodeBel_fourier_real, nodeBel_Msym_M_comm]
  rfl

end GWMemoir
