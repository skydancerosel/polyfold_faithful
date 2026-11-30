import GWMemoir.NodeBelHs
import Mathlib.Analysis.Fourier.Convolution

/-!
# Multiplication on H^s(ℂ) through the Fourier side (partial result)

On the Fourier side, multiplication by μ is convolution with 𝓕μ. In the model of H^s
(`NodeBelHs`), with t = s/2 and K = w_t·𝓕μ, it becomes the weighted convolution
G ↦ w_t (w_t⁻¹K ⋆ w_t⁻¹G).

* `nodeBel_young`: Young's inequality ‖a ⋆ b‖₂ ≤ ‖a‖₁‖b‖₂, in lintegral form.
* `nodeBel_opB`: the weighted convolution, a continuous bilinear map L¹ × L² → L² of norm at
  most 2^t, by Peetre's inequality and Young's inequality.
* `nodeBel_MulH s`: multiplication on H^s by the multiplier with w_{s/2}·𝓕μ = K ∈ L¹, with
  ‖·‖ ≤ 2^{s/2}‖K‖ (`nodeBel_norm_MulH_le`).
* `nodeBel_MulH_schwartz_partial`: for Schwartz μ and f it maps f to μf. The proof uses
  𝓕(μf) = 𝓕μ ⋆ 𝓕f (`nodeBel_fourier_smul`).
-/

set_option linter.unusedSectionVars false

open MeasureTheory Complex Function
open scoped ENNReal FourierTransform SchwartzMap Real NNReal

noncomputable section

namespace GWMemoir

/-! ## Young's inequality L¹ ⋆ L² → L² -/

lemma nodeBel_half_mul (x y : ℝ≥0∞) :
    x ^ (1 / 2 : ℝ) * (x * y ^ 2) ^ (1 / 2 : ℝ) = x * y := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
    ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

lemma nodeBel_sq_half (x y : ℝ≥0∞) : (x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ)) ^ 2 = x * y := by
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (y ^ (1 / 2 : ℝ)),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

/-- Cauchy–Schwarz for the weight a: (∫ a b)² ≤ (∫ a)(∫ a b²). -/
lemma nodeBel_cs (a b : ℂ → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b) :
    (∫⁻ η, a η * b η) ^ 2 ≤ (∫⁻ η, a η) * ∫⁻ η, a η * b η ^ 2 := by
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := volume) ha.aemeasurable
    (ha.mul (hb.pow_const 2)).aemeasurable (p := 1 / 2) (q := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  have e : ∀ η, (a η) ^ (1 / 2 : ℝ) * (a η * b η ^ 2) ^ (1 / 2 : ℝ) = a η * b η :=
    fun η => nodeBel_half_mul _ _
  simp only [Pi.mul_apply, e] at h
  rw [← nodeBel_sq_half]
  exact pow_le_pow_left₀ zero_le h 2

/-- **Young's inequality** ‖a ⋆ b‖₂ ≤ ‖a‖₁ ‖b‖₂, in lintegral form. -/
lemma nodeBel_young (a b : ℂ → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b) :
    ∫⁻ ξ, (∫⁻ η, a η * b (ξ - η)) ^ 2 ≤ (∫⁻ η, a η) ^ 2 * ∫⁻ ξ, b ξ ^ 2 := by
  have hm : Measurable fun p : ℂ × ℂ => a p.2 * b (p.1 - p.2) ^ 2 :=
    (ha.comp measurable_snd).mul ((hb.comp (measurable_fst.sub measurable_snd)).pow_const 2)
  calc ∫⁻ ξ, (∫⁻ η, a η * b (ξ - η)) ^ 2
      ≤ ∫⁻ ξ, (∫⁻ η, a η) * ∫⁻ η, a η * b (ξ - η) ^ 2 :=
        lintegral_mono fun ξ => nodeBel_cs a (fun η => b (ξ - η)) ha
          (hb.comp (measurable_const.sub measurable_id))
    _ = (∫⁻ η, a η) * ∫⁻ ξ, ∫⁻ η, a η * b (ξ - η) ^ 2 :=
        lintegral_const_mul _ hm.lintegral_prod_right'
    _ = (∫⁻ η, a η) * ∫⁻ η, ∫⁻ ξ, a η * b (ξ - η) ^ 2 := by
        rw [lintegral_lintegral_swap hm.aemeasurable]
    _ = (∫⁻ η, a η) * ∫⁻ η, a η * ∫⁻ ξ, b ξ ^ 2 := by
        congr 1
        refine lintegral_congr fun η => ?_
        have hb' : Measurable fun ξ : ℂ => b (ξ - η) ^ 2 :=
          (hb.comp (measurable_id.sub measurable_const)).pow_const 2
        rw [lintegral_const_mul _ hb', lintegral_sub_right_eq_self (fun ξ => b ξ ^ 2) η]
    _ = (∫⁻ η, a η) ^ 2 * ∫⁻ ξ, b ξ ^ 2 := by
        rw [lintegral_mul_const _ ha, sq, mul_assoc]

lemma nodeBel_eLpNorm_two (f : ℂ → ℂ) :
    eLpNorm f 2 volume = (∫⁻ ξ, ‖f ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have e : ∀ x : ℝ≥0∞, x ^ (2 : ℝ≥0∞).toReal = x ^ 2 := fun x => by
    rw [← ENNReal.rpow_natCast]
    norm_num
  simp only [e]
  norm_num

lemma nodeBel_lintegral_sq_ne_top (G : nodeBel_L2) : ∫⁻ ξ, ‖G ξ‖ₑ ^ 2 ≠ ⊤ := by
  have h := Lp.eLpNorm_lt_top G
  rw [nodeBel_eLpNorm_two] at h
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
  exact lt_irrefl _ h

/-! ## The weighted convolution operator -/

/-- L¹(ℂ), with values in ℂ: the model of the multipliers. -/
abbrev nodeBel_L1 : Type := Lp (α := ℂ) ℂ 1 volume

lemma nodeBel_lintegral_L1_ne_top (K : nodeBel_L1) : ∫⁻ ξ, ‖K ξ‖ₑ ≠ ⊤ := by
  rw [← eLpNorm_one_eq_lintegral_enorm]
  exact Lp.eLpNorm_ne_top K

/-- The integrand of the weighted convolution w_t(ξ) (w_t⁻¹K ⋆ w_t⁻¹G)(ξ). -/
def nodeBel_ker (t : ℝ) (K : nodeBel_L1) (G : nodeBel_L2) (ξ η : ℂ) : ℂ :=
  ((nodeBel_kw t ξ η : ℝ) : ℂ) * (K η * G (ξ - η))

lemma nodeBel_sm_ker (t : ℝ) (K : nodeBel_L1) (G : nodeBel_L2) :
    StronglyMeasurable (uncurry (nodeBel_ker t K G)) :=
  ((Complex.continuous_ofReal.comp (nodeBel_continuous_kw t)).stronglyMeasurable).mul
    (((Lp.stronglyMeasurable K).comp_measurable measurable_snd).mul
      ((Lp.stronglyMeasurable G).comp_measurable (measurable_fst.sub measurable_snd)))

/-- The weighted convolution, as a function. -/
def nodeBel_opFun (t : ℝ) (K : nodeBel_L1) (G : nodeBel_L2) (ξ : ℂ) : ℂ :=
  ∫ η, nodeBel_ker t K G ξ η

lemma nodeBel_sm_opFun (t : ℝ) (K : nodeBel_L1) (G : nodeBel_L2) :
    StronglyMeasurable (nodeBel_opFun t K G) :=
  (nodeBel_sm_ker t K G).integral_prod_right

/-- The dominating convolution ‖K‖ ⋆ ‖G‖. -/
def nodeBel_Phi (K : nodeBel_L1) (G : nodeBel_L2) (ξ : ℂ) : ℝ≥0∞ :=
  ∫⁻ η, ‖K η‖ₑ * ‖G (ξ - η)‖ₑ

lemma nodeBel_measurable_Phi (K : nodeBel_L1) (G : nodeBel_L2) :
    Measurable (nodeBel_Phi K G) :=
  Measurable.lintegral_prod_right' (f := fun p : ℂ × ℂ => ‖K p.2‖ₑ * ‖G (p.1 - p.2)‖ₑ)
    (((Lp.stronglyMeasurable K).enorm.comp measurable_snd).mul
      ((Lp.stronglyMeasurable G).enorm.comp (measurable_fst.sub measurable_snd)))

lemma nodeBel_lintegral_Phi_le (K : nodeBel_L1) (G : nodeBel_L2) :
    ∫⁻ ξ, nodeBel_Phi K G ξ ^ 2 ≤ (∫⁻ η, ‖K η‖ₑ) ^ 2 * ∫⁻ ξ, ‖G ξ‖ₑ ^ 2 :=
  nodeBel_young _ _ (Lp.stronglyMeasurable K).enorm (Lp.stronglyMeasurable G).enorm

lemma nodeBel_Phi_ae_lt_top (K : nodeBel_L1) (G : nodeBel_L2) :
    ∀ᵐ ξ ∂(volume : Measure ℂ), nodeBel_Phi K G ξ < ⊤ := by
  have hfin : ∫⁻ ξ, nodeBel_Phi K G ξ ^ 2 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (nodeBel_lintegral_L1_ne_top K))
      (nodeBel_lintegral_sq_ne_top G)) (nodeBel_lintegral_Phi_le K G)
  filter_upwards [ae_lt_top ((nodeBel_measurable_Phi K G).pow_const 2) hfin] with ξ h
  exact lt_top_iff_ne_top.2 fun h' => by simp [h'] at h

lemma nodeBel_enorm_ker_le {t : ℝ} (ht : 0 ≤ t) (K : nodeBel_L1) (G : nodeBel_L2) (ξ η : ℂ) :
    ‖nodeBel_ker t K G ξ η‖ₑ ≤ ENNReal.ofReal (2 ^ t) * (‖K η‖ₑ * ‖G (ξ - η)‖ₑ) := by
  rw [nodeBel_ker, enorm_mul, enorm_mul]
  gcongr
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (nodeBel_kw_nonneg t ξ η)]
  exact ENNReal.ofReal_le_ofReal (nodeBel_kw_le ht ξ η)

lemma nodeBel_lintegral_ker_le {t : ℝ} (ht : 0 ≤ t) (K : nodeBel_L1) (G : nodeBel_L2) (ξ : ℂ) :
    ∫⁻ η, ‖nodeBel_ker t K G ξ η‖ₑ ≤ ENNReal.ofReal (2 ^ t) * nodeBel_Phi K G ξ :=
  (lintegral_mono fun η => nodeBel_enorm_ker_le ht K G ξ η).trans_eq
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

lemma nodeBel_enorm_opFun_le {t : ℝ} (ht : 0 ≤ t) (K : nodeBel_L1) (G : nodeBel_L2) (ξ : ℂ) :
    ‖nodeBel_opFun t K G ξ‖ₑ ≤ ENNReal.ofReal (2 ^ t) * nodeBel_Phi K G ξ :=
  (enorm_integral_le_lintegral_enorm _).trans (nodeBel_lintegral_ker_le ht K G ξ)

lemma nodeBel_integrable_ker {t : ℝ} (ht : 0 ≤ t) (K : nodeBel_L1) (G : nodeBel_L2) :
    ∀ᵐ ξ ∂(volume : Measure ℂ), Integrable (nodeBel_ker t K G ξ) := by
  filter_upwards [nodeBel_Phi_ae_lt_top K G] with ξ hξ
  refine ⟨((nodeBel_sm_ker t K G).comp_measurable measurable_prodMk_left).aestronglyMeasurable,
    ?_⟩
  change ∫⁻ η, ‖nodeBel_ker t K G ξ η‖ₑ < ⊤
  exact (nodeBel_lintegral_ker_le ht K G ξ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hξ)

/-- The L² bound ‖K ⋆_w G‖₂ ≤ 2^t ‖K‖₁ ‖G‖₂. -/
lemma nodeBel_eLpNorm_opFun_le {t : ℝ} (ht : 0 ≤ t) (K : nodeBel_L1) (G : nodeBel_L2) :
    eLpNorm (nodeBel_opFun t K G) 2 volume ≤
      ENNReal.ofReal (2 ^ t) * eLpNorm K 1 volume * eLpNorm G 2 volume := by
  rw [nodeBel_eLpNorm_two, nodeBel_eLpNorm_two, eLpNorm_one_eq_lintegral_enorm]
  set c := ENNReal.ofReal (2 ^ t)
  have h : ∫⁻ ξ, ‖nodeBel_opFun t K G ξ‖ₑ ^ 2 ≤
      (c * ∫⁻ η, ‖K η‖ₑ) ^ 2 * ∫⁻ ξ, ‖G ξ‖ₑ ^ 2 := by
    calc ∫⁻ ξ, ‖nodeBel_opFun t K G ξ‖ₑ ^ 2
        ≤ ∫⁻ ξ, c ^ 2 * nodeBel_Phi K G ξ ^ 2 := lintegral_mono fun ξ => by
          rw [← mul_pow]
          exact pow_le_pow_left₀ zero_le (nodeBel_enorm_opFun_le ht K G ξ) 2
      _ = c ^ 2 * ∫⁻ ξ, nodeBel_Phi K G ξ ^ 2 :=
          lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      _ ≤ c ^ 2 * ((∫⁻ η, ‖K η‖ₑ) ^ 2 * ∫⁻ ξ, ‖G ξ‖ₑ ^ 2) := by
          gcongr
          exact nodeBel_lintegral_Phi_le K G
      _ = (c * ∫⁻ η, ‖K η‖ₑ) ^ 2 * ∫⁻ ξ, ‖G ξ‖ₑ ^ 2 := by ring
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

lemma nodeBel_memLp_opFun {t : ℝ} (ht : 0 ≤ t) (K : nodeBel_L1) (G : nodeBel_L2) :
    MemLp (nodeBel_opFun t K G) 2 volume :=
  ⟨(nodeBel_sm_opFun t K G).aestronglyMeasurable,
    (nodeBel_eLpNorm_opFun_le ht K G).trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top K)) (Lp.eLpNorm_lt_top G))⟩

/-- The weighted convolution as an element of L². -/
def nodeBel_opL {t : ℝ} (ht : 0 ≤ t) (K : nodeBel_L1) (G : nodeBel_L2) : nodeBel_L2 :=
  (nodeBel_memLp_opFun ht K G).toLp _

lemma nodeBel_opL_ae {t : ℝ} (ht : 0 ≤ t) (K : nodeBel_L1) (G : nodeBel_L2) :
    (nodeBel_opL ht K G : ℂ → ℂ) =ᵐ[volume] nodeBel_opFun t K G :=
  MemLp.coeFn_toLp _

lemma nodeBel_norm_opL_le {t : ℝ} (ht : 0 ≤ t) (K : nodeBel_L1) (G : nodeBel_L2) :
    ‖nodeBel_opL ht K G‖ ≤ 2 ^ t * ‖K‖ * ‖G‖ := by
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (nodeBel_opL_ae ht K G)]
  refine (ENNReal.toReal_mono ?_ (nodeBel_eLpNorm_opFun_le ht K G)).trans_eq ?_
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top K))
      (Lp.eLpNorm_ne_top G)
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-! ## Bilinearity -/

lemma nodeBel_opFun_add_right {t : ℝ} (ht : 0 ≤ t) (K : nodeBel_L1) (G₁ G₂ : nodeBel_L2) :
    ∀ᵐ ξ ∂(volume : Measure ℂ),
      nodeBel_opFun t K (G₁ + G₂) ξ = nodeBel_opFun t K G₁ ξ + nodeBel_opFun t K G₂ ξ := by
  filter_upwards [nodeBel_integrable_ker ht K G₁, nodeBel_integrable_ker ht K G₂]
    with ξ h₁ h₂
  unfold nodeBel_opFun
  rw [← integral_add h₁ h₂]
  apply integral_congr_ae
  filter_upwards [(quasiMeasurePreserving_sub_left volume ξ).ae_eq (Lp.coeFn_add G₁ G₂)]
    with η hη
  have e : (G₁ + G₂ : nodeBel_L2) (ξ - η) = G₁ (ξ - η) + G₂ (ξ - η) := hη
  simp only [nodeBel_ker, e]
  ring

lemma nodeBel_opFun_smul_right (t : ℝ) (c : ℂ) (K : nodeBel_L1) (G : nodeBel_L2) (ξ : ℂ) :
    nodeBel_opFun t K (c • G) ξ = c * nodeBel_opFun t K G ξ := by
  unfold nodeBel_opFun
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(quasiMeasurePreserving_sub_left volume ξ).ae_eq (Lp.coeFn_smul c G)]
    with η hη
  have e : (c • G : nodeBel_L2) (ξ - η) = c * G (ξ - η) := hη
  simp only [nodeBel_ker, e]
  ring

lemma nodeBel_opFun_add_left {t : ℝ} (ht : 0 ≤ t) (K₁ K₂ : nodeBel_L1) (G : nodeBel_L2) :
    ∀ᵐ ξ ∂(volume : Measure ℂ),
      nodeBel_opFun t (K₁ + K₂) G ξ = nodeBel_opFun t K₁ G ξ + nodeBel_opFun t K₂ G ξ := by
  filter_upwards [nodeBel_integrable_ker ht K₁ G, nodeBel_integrable_ker ht K₂ G]
    with ξ h₁ h₂
  unfold nodeBel_opFun
  rw [← integral_add h₁ h₂]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add K₁ K₂] with η hη
  simp only [nodeBel_ker, hη, Pi.add_apply]
  ring

lemma nodeBel_opFun_smul_left (t : ℝ) (c : ℂ) (K : nodeBel_L1) (G : nodeBel_L2) (ξ : ℂ) :
    nodeBel_opFun t (c • K) G ξ = c * nodeBel_opFun t K G ξ := by
  unfold nodeBel_opFun
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c K] with η hη
  simp only [nodeBel_ker, hη, Pi.smul_apply, smul_eq_mul]
  ring

/-- The weighted convolution (K, G) ↦ w_t (w_t⁻¹K ⋆ w_t⁻¹G), a continuous bilinear map
L¹ × L² → L² of norm at most 2^t. -/
def nodeBel_opB {t : ℝ} (ht : 0 ≤ t) : nodeBel_L1 →L[ℂ] nodeBel_L2 →L[ℂ] nodeBel_L2 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (nodeBel_opL ht)
      (fun K₁ K₂ G => by
        apply Lp.ext
        filter_upwards [nodeBel_opL_ae ht (K₁ + K₂) G,
          Lp.coeFn_add (nodeBel_opL ht K₁ G) (nodeBel_opL ht K₂ G), nodeBel_opL_ae ht K₁ G,
          nodeBel_opL_ae ht K₂ G, nodeBel_opFun_add_left ht K₁ K₂ G] with ξ h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5])
      (fun c K G => by
        apply Lp.ext
        filter_upwards [nodeBel_opL_ae ht (c • K) G, Lp.coeFn_smul c (nodeBel_opL ht K G),
          nodeBel_opL_ae ht K G] with ξ h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, nodeBel_opFun_smul_left, smul_eq_mul])
      (fun K G₁ G₂ => by
        apply Lp.ext
        filter_upwards [nodeBel_opL_ae ht K (G₁ + G₂),
          Lp.coeFn_add (nodeBel_opL ht K G₁) (nodeBel_opL ht K G₂), nodeBel_opL_ae ht K G₁,
          nodeBel_opL_ae ht K G₂, nodeBel_opFun_add_right ht K G₁ G₂] with ξ h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5])
      (fun c K G => by
        apply Lp.ext
        filter_upwards [nodeBel_opL_ae ht K (c • G), Lp.coeFn_smul c (nodeBel_opL ht K G),
          nodeBel_opL_ae ht K G] with ξ h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, nodeBel_opFun_smul_right, smul_eq_mul]))
    (2 ^ t) (fun K G => nodeBel_norm_opL_le ht K G)

lemma nodeBel_opB_apply {t : ℝ} (ht : 0 ≤ t) (K : nodeBel_L1) (G : nodeBel_L2) :
    nodeBel_opB ht K G = nodeBel_opL ht K G := rfl

/-! ## Multiplication on H^s -/

lemma nodeBel_half_nonneg (s : ℝ≥0) : 0 ≤ (s : ℝ) / 2 := by positivity

/-- **Multiplication on H^s.** An element K of L¹ stands for the multiplier μ with
w_{s/2}·𝓕μ = K; multiplication by μ acts on the model of H^s as the weighted convolution
G ↦ w_{s/2} (w_{s/2}⁻¹K ⋆ w_{s/2}⁻¹G), continuous bilinear of norm at most 2^{s/2}
(`nodeBel_norm_MulH_le`). For Schwartz μ and f it is the product μf
(`nodeBel_MulH_schwartz_partial`). -/
def nodeBel_MulH (s : ℝ≥0) : nodeBel_L1 →L[ℂ] nodeBel_H s →L[ℂ] nodeBel_H s :=
  nodeBel_opB (nodeBel_half_nonneg s)

lemma nodeBel_norm_MulH_le (s : ℝ≥0) (K : nodeBel_L1) :
    ‖nodeBel_MulH s K‖ ≤ 2 ^ ((s : ℝ) / 2) * ‖K‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun G =>
    nodeBel_norm_opL_le (nodeBel_half_nonneg s) K G

/-- The model of a Schwartz multiplier μ: w_{s/2}·𝓕μ ∈ L¹. -/
def nodeBel_mulK (s : ℝ≥0) (μ : 𝓢(ℂ, ℂ)) : nodeBel_L1 := (nodeBel_wF s μ).toLp 1

/-- The pointwise product of two Schwartz functions. -/
def nodeBel_smul (μ f : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) μ f

lemma nodeBel_smul_apply (μ f : 𝓢(ℂ, ℂ)) (x : ℂ) : nodeBel_smul μ f x = μ x * f x := by
  simp [nodeBel_smul, SchwartzMap.pairing_apply_apply]

lemma nodeBel_FF (g : 𝓢(ℂ, ℂ)) (x : ℂ) : 𝓕 (𝓕 g) x = g (-x) := by
  have h := Real.fourierInv_eq_fourier_neg ((𝓕 g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) (-x)
  rw [neg_neg] at h
  rw [SchwartzMap.fourier_coe (𝓕 g), ← h, ← SchwartzMap.fourierInv_coe,
    FourierTransform.fourierInv_fourier_eq]

/-- The Fourier transform takes products to convolutions: 𝓕(μf) = 𝓕μ ⋆ 𝓕f. -/
lemma nodeBel_fourier_smul (μ f : 𝓢(ℂ, ℂ)) (ξ : ℂ) :
    𝓕 (nodeBel_smul μ f) ξ = ∫ η, 𝓕 μ η * 𝓕 f (ξ - η) := by
  set c := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 μ) (𝓕 f)
  have hc : 𝓕 c = 𝓕 (𝓕 (nodeBel_smul μ f)) := by
    ext x
    rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply, nodeBel_FF,
      nodeBel_FF, nodeBel_FF, nodeBel_smul_apply]
    rfl
  have hc' : c = 𝓕 (nodeBel_smul μ f) := by
    have := congrArg (fun g : 𝓢(ℂ, ℂ) => 𝓕⁻ g) hc
    simpa only [FourierTransform.fourierInv_fourier_eq] using this
  rw [← hc', SchwartzMap.convolution_apply, convolution_def]
  rfl

/-- **Multiplication by a Schwartz function on H^s**: for Schwartz μ and f, the operator
`nodeBel_MulH s (nodeBel_mulK s μ)` maps the element of H^s representing f to the one
representing μf. -/
theorem nodeBel_MulH_schwartz_partial (s : ℝ≥0) (μ f : 𝓢(ℂ, ℂ)) :
    nodeBel_MulH s (nodeBel_mulK s μ) (nodeBel_ofSchwartz s f) =
      nodeBel_ofSchwartz s (nodeBel_smul μ f) := by
  have hK : (nodeBel_mulK s μ : ℂ → ℂ) =ᵐ[volume] nodeBel_wF s μ :=
    SchwartzMap.coeFn_toLp _ _ _
  have hG : (nodeBel_ofSchwartz s f : ℂ → ℂ) =ᵐ[volume] nodeBel_wF s f :=
    SchwartzMap.coeFn_toLp _ _ _
  have hR : (nodeBel_ofSchwartz s (nodeBel_smul μ f) : ℂ → ℂ) =ᵐ[volume]
      nodeBel_wF s (nodeBel_smul μ f) := SchwartzMap.coeFn_toLp _ _ _
  apply Lp.ext
  filter_upwards [nodeBel_opL_ae (nodeBel_half_nonneg s) (nodeBel_mulK s μ)
    (nodeBel_ofSchwartz s f), hR] with ξ h1 h2
  change (nodeBel_opL (nodeBel_half_nonneg s) _ _ : ℂ → ℂ) ξ = _
  rw [h1, h2, nodeBel_wF_apply, nodeBel_fourier_smul, ← integral_const_mul]
  unfold nodeBel_opFun
  apply integral_congr_ae
  filter_upwards [hK, (quasiMeasurePreserving_sub_left volume ξ).ae_eq hG] with η e1 e2
  have e2' : (nodeBel_ofSchwartz s f : ℂ → ℂ) (ξ - η) = nodeBel_wF s f (ξ - η) := e2
  simp only [nodeBel_ker, e1, e2', nodeBel_wF_apply, nodeBel_kw]
  have a1 := nodeBel_wc_mul_neg ((s : ℝ) / 2) η
  have a2 := nodeBel_wc_mul_neg ((s : ℝ) / 2) (ξ - η)
  push_cast
  linear_combination
    (((nodeBel_w ((s : ℝ) / 2) ξ : ℝ) : ℂ) * 𝓕 μ η * 𝓕 f (ξ - η) *
      ((nodeBel_w ((s : ℝ) / 2) (ξ - η) : ℝ) : ℂ) *
      ((nodeBel_w (-((s : ℝ) / 2)) (ξ - η) : ℝ) : ℂ)) * a1 +
    (((nodeBel_w ((s : ℝ) / 2) ξ : ℝ) : ℂ) * 𝓕 μ η * 𝓕 f (ξ - η)) * a2

/-- The same in L²: the function represented by the image is the product μf. -/
theorem nodeBel_real_MulH_schwartz_partial (s : ℝ≥0) (μ f : 𝓢(ℂ, ℂ)) :
    nodeBel_real s (nodeBel_MulH s (nodeBel_mulK s μ) (nodeBel_ofSchwartz s f)) =
      (nodeBel_smul μ f).toLp 2 := by
  rw [nodeBel_MulH_schwartz_partial, nodeBel_real_ofSchwartz]

end GWMemoir
