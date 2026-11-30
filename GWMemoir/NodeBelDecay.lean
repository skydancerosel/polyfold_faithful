import GWMemoir.NodeBelRes
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Fourier decay and the C^m-neighbourhood of the smallness condition (partial result)

* `nodeBel_pow_fourier_le`: |ξ|^j |𝓕μ(ξ)| ≤ 2^j ‖μ‖_{W^{j,1}}, by integration by parts.
* `nodeBel_mulK_le_partial`: for μ ∈ C_c^∞ supported in the disc of radius R and m > s + 2,
  ‖(1 + |ξ|²)^{s/2} 𝓕μ‖_{L¹} ≤ `nodeBel_decC s m R` · ‖μ‖_{C^m}, where
  ‖μ‖_{C^m} = Σ_{i ≤ m} sup |Dⁱμ| (`nodeBel_Cm`).
* `nodeBel_small_nbhd_partial`: there is δ > 0 such that the smallness condition
  2^{s/2}‖(1 + |ξ|²)^{s/2} 𝓕μ‖_{L¹} < 1 of `NodeBelRes` holds on the open C^m-ball
  {‖μ‖_{C^m} < δ} of functions supported in the disc of radius R.
* `nodeBel_small_nbhd_witness_partial`: nonzero functions lie in that ball.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Complex Function Metric
open scoped FourierTransform SchwartzMap Real NNReal

noncomputable section

namespace GWMemoir

/-- The W^{m,1} norm Σ_{i ≤ m} ∫ ‖Dⁱμ‖. -/
def nodeBel_W1 (m : ℕ) (μ : 𝓢(ℂ, ℂ)) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), ∫ v, ‖iteratedFDeriv ℝ i μ v‖

/-- The C^m norm Σ_{i ≤ m} sup ‖Dⁱμ‖. -/
def nodeBel_Cm (m : ℕ) (μ : 𝓢(ℂ, ℂ)) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), SchwartzMap.seminorm ℝ 0 i μ

lemma nodeBel_W1_nonneg (m : ℕ) (μ : 𝓢(ℂ, ℂ)) : 0 ≤ nodeBel_W1 m μ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _

lemma nodeBel_Cm_nonneg (m : ℕ) (μ : 𝓢(ℂ, ℂ)) : 0 ≤ nodeBel_Cm m μ :=
  Finset.sum_nonneg fun _ _ => apply_nonneg _ _

lemma nodeBel_W1_mono (μ : 𝓢(ℂ, ℂ)) {j m : ℕ} (h : j ≤ m) :
    nodeBel_W1 j μ ≤ nodeBel_W1 m μ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun _ _ _ => integral_nonneg fun _ => norm_nonneg _

/-- Fourier decay by integration by parts: |ξ|^j |𝓕μ(ξ)| ≤ 2^j ‖μ‖_{W^{j,1}}. -/
lemma nodeBel_pow_fourier_le (μ : 𝓢(ℂ, ℂ)) (j : ℕ) (ξ : ℂ) :
    ‖ξ‖ ^ j * ‖𝓕 μ ξ‖ ≤ 2 ^ j * nodeBel_W1 j μ := by
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (f := (μ : ℂ → ℂ)) (K := 0) (N := j)
    (μ.smooth j) (fun k n _ _ => SchwartzMap.integrable_pow_mul_iteratedFDeriv volume μ k n)
    (k := 0) (n := j) le_rfl le_rfl ξ
  rw [SchwartzMap.fourier_coe]
  simpa [nodeBel_W1, Finset.range_one, Finset.singleton_product, Finset.sum_map] using h

lemma nodeBel_one_add_pow_le {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    (1 + a) ^ m ≤ 2 ^ m * (1 + a ^ m) := by
  rcases le_total a 1 with h | h
  · calc (1 + a) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ ≤ 2 ^ m * (1 + a ^ m) := le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (by positivity))
  · calc (1 + a) ^ m ≤ (2 * a) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = 2 ^ m * a ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (1 + a ^ m) := by gcongr; linarith

/-- (1 + |ξ|)^m |𝓕μ(ξ)| ≤ 2^{2m+1} ‖μ‖_{W^{m,1}}. -/
lemma nodeBel_decay (μ : 𝓢(ℂ, ℂ)) (m : ℕ) (ξ : ℂ) :
    (1 + ‖ξ‖) ^ m * ‖𝓕 μ ξ‖ ≤ 2 ^ (2 * m + 1) * nodeBel_W1 m μ := by
  have h0 := nodeBel_pow_fourier_le μ 0 ξ
  have hm := nodeBel_pow_fourier_le μ m ξ
  have hW := nodeBel_W1_mono μ (Nat.zero_le m)
  have hW0 := nodeBel_W1_nonneg m μ
  have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  simp only [pow_zero, one_mul] at h0
  calc (1 + ‖ξ‖) ^ m * ‖𝓕 μ ξ‖ ≤ 2 ^ m * (1 + ‖ξ‖ ^ m) * ‖𝓕 μ ξ‖ :=
        mul_le_mul_of_nonneg_right (nodeBel_one_add_pow_le (norm_nonneg ξ) m) (norm_nonneg _)
    _ = 2 ^ m * (‖𝓕 μ ξ‖ + ‖ξ‖ ^ m * ‖𝓕 μ ξ‖) := by ring
    _ ≤ 2 ^ m * (nodeBel_W1 m μ + 2 ^ m * nodeBel_W1 m μ) := by gcongr; linarith
    _ ≤ 2 ^ (2 * m + 1) * nodeBel_W1 m μ := by
        rw [pow_succ, pow_mul', sq]
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h2) (zero_le_one.trans h2)) hW0]

lemma nodeBel_w_le_one_add (s : ℝ≥0) (ξ : ℂ) :
    nodeBel_w ((s : ℝ) / 2) ξ ≤ (1 + ‖ξ‖) ^ (s : ℝ) := by
  unfold nodeBel_w
  have e : (1 + ‖ξ‖) ^ (s : ℝ) = ((1 + ‖ξ‖) ^ 2) ^ ((s : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [e]
  exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg ξ]) (by positivity)

/-- The integral ∫ (1 + |ξ|)^{-(m - s)}, finite for m > s + 2. -/
def nodeBel_decJ (s : ℝ≥0) (m : ℕ) : ℝ := ∫ ξ : ℂ, (1 + ‖ξ‖) ^ (-((m : ℝ) - s))

lemma nodeBel_integrable_decJ {s : ℝ≥0} {m : ℕ} (hm : (s : ℝ) + 2 < m) :
    Integrable (fun ξ : ℂ => (1 + ‖ξ‖) ^ (-((m : ℝ) - s))) :=
  integrable_one_add_norm (by rw [Complex.finrank_real_complex]; push_cast; linarith)

lemma nodeBel_norm_wF_le {s : ℝ≥0} (m : ℕ) (μ : 𝓢(ℂ, ℂ)) (ξ : ℂ) :
    ‖nodeBel_wF s μ ξ‖ ≤ (1 + ‖ξ‖) ^ (-((m : ℝ) - s)) * (2 ^ (2 * m + 1) * nodeBel_W1 m μ) := by
  have hp : 0 < 1 + ‖ξ‖ := by positivity
  rw [nodeBel_wF_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (nodeBel_w_pos _ ξ).le]
  have e : (1 + ‖ξ‖) ^ (s : ℝ) = (1 + ‖ξ‖) ^ (-((m : ℝ) - s)) * (1 + ‖ξ‖) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hp]
    congr 1
    ring
  calc nodeBel_w ((s : ℝ) / 2) ξ * ‖𝓕 μ ξ‖ ≤ (1 + ‖ξ‖) ^ (s : ℝ) * ‖𝓕 μ ξ‖ :=
        mul_le_mul_of_nonneg_right (nodeBel_w_le_one_add s ξ) (norm_nonneg _)
    _ = (1 + ‖ξ‖) ^ (-((m : ℝ) - s)) * ((1 + ‖ξ‖) ^ m * ‖𝓕 μ ξ‖) := by rw [e, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (nodeBel_decay μ m ξ) (by positivity)

lemma nodeBel_norm_mulK_eq (s : ℝ≥0) (μ : 𝓢(ℂ, ℂ)) :
    ‖nodeBel_mulK s μ‖ = ∫ ξ, ‖nodeBel_wF s μ ξ‖ := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [SchwartzMap.coeFn_toLp (nodeBel_wF s μ) 1 volume] with ξ h
  change ‖((nodeBel_wF s μ).toLp 1 : ℂ → ℂ) ξ‖ = _
  rw [h]

/-- ‖w_{s/2}·𝓕μ‖_{L¹} ≤ 2^{2m+1} J ‖μ‖_{W^{m,1}} for m > s + 2. -/
lemma nodeBel_mulK_le_W1 {s : ℝ≥0} {m : ℕ} (hm : (s : ℝ) + 2 < m) (μ : 𝓢(ℂ, ℂ)) :
    ‖nodeBel_mulK s μ‖ ≤ nodeBel_decJ s m * (2 ^ (2 * m + 1) * nodeBel_W1 m μ) := by
  rw [nodeBel_norm_mulK_eq, nodeBel_decJ, ← integral_mul_const]
  exact integral_mono (nodeBel_wF s μ).integrable.norm
    ((nodeBel_integrable_decJ hm).mul_const _) fun ξ => nodeBel_norm_wF_le m μ ξ

/-- On functions supported in the disc of radius R, ‖μ‖_{W^{m,1}} ≤ |B_R| ‖μ‖_{C^m}. -/
lemma nodeBel_W1_le_Cm {R : ℝ} (μ : 𝓢(ℂ, ℂ)) (hμ : tsupport μ ⊆ closedBall 0 R) (m : ℕ) :
    nodeBel_W1 m μ ≤ (volume : Measure ℂ).real (closedBall 0 R) * nodeBel_Cm m μ := by
  rw [nodeBel_W1, nodeBel_Cm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hle : ∀ v, ‖iteratedFDeriv ℝ i μ v‖ ≤
      (closedBall (0 : ℂ) R).indicator (fun _ => SchwartzMap.seminorm ℝ 0 i μ) v := by
    intro v
    by_cases hv : v ∈ closedBall (0 : ℂ) R
    · rw [Set.indicator_of_mem hv]
      exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ μ i v
    · rw [Set.indicator_of_notMem hv]
      have : v ∉ support (iteratedFDeriv ℝ i μ) := fun h =>
        hv (hμ (support_iteratedFDeriv_subset i h))
      rw [notMem_support.1 this, norm_zero]
  have hint : Integrable ((closedBall (0 : ℂ) R).indicator
      (fun _ => SchwartzMap.seminorm ℝ 0 i μ)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top).ne)
  calc ∫ v, ‖iteratedFDeriv ℝ i μ v‖ ≤ ∫ v, (closedBall (0 : ℂ) R).indicator
        (fun _ => SchwartzMap.seminorm ℝ 0 i μ) v :=
        integral_mono
          (by simpa using SchwartzMap.integrable_pow_mul_iteratedFDeriv volume μ 0 i) hint hle
    _ = _ := by rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]

/-- The constant of the Fourier decay bound. -/
def nodeBel_decC (s : ℝ≥0) (m : ℕ) (R : ℝ) : ℝ :=
  nodeBel_decJ s m * 2 ^ (2 * m + 1) * (volume : Measure ℂ).real (closedBall 0 R)

lemma nodeBel_decC_nonneg (s : ℝ≥0) (m : ℕ) (R : ℝ) : 0 ≤ nodeBel_decC s m R := by
  unfold nodeBel_decC nodeBel_decJ
  have : 0 ≤ ∫ ξ : ℂ, (1 + ‖ξ‖) ^ (-((m : ℝ) - s)) :=
    integral_nonneg fun ξ => by positivity
  positivity

/-- **Fourier decay bound**: for μ ∈ C_c^∞ supported in the disc of radius R and m > s + 2,
‖(1 + |ξ|²)^{s/2} 𝓕μ‖_{L¹} ≤ C ‖μ‖_{C^m}. -/
theorem nodeBel_mulK_le_partial {s : ℝ≥0} {m : ℕ} (hm : (s : ℝ) + 2 < m) {R : ℝ}
    (μ : 𝓢(ℂ, ℂ)) (hμ : tsupport μ ⊆ closedBall 0 R) :
    ‖nodeBel_mulK s μ‖ ≤ nodeBel_decC s m R * nodeBel_Cm m μ := by
  refine (nodeBel_mulK_le_W1 hm μ).trans ?_
  have hJ : 0 ≤ nodeBel_decJ s m := integral_nonneg fun ξ => by positivity
  have hW := nodeBel_W1_le_Cm μ hμ m
  calc nodeBel_decJ s m * (2 ^ (2 * m + 1) * nodeBel_W1 m μ)
      ≤ nodeBel_decJ s m * (2 ^ (2 * m + 1) *
          ((volume : Measure ℂ).real (closedBall 0 R) * nodeBel_Cm m μ)) := by gcongr
    _ = _ := by rw [nodeBel_decC]; ring

lemma nodeBel_continuous_Cm (m : ℕ) : Continuous (nodeBel_Cm m) :=
  continuous_finsetSum _ fun i _ =>
    (schwartz_withSeminorms ℝ ℂ ℂ).continuous_seminorm (0, i)

/-- **The smallness condition on a C^m-neighbourhood of 0**: for m > s + 2 and R, there is
δ > 0 such that every μ ∈ C_c^∞ supported in the disc of radius R with ‖μ‖_{C^m} < δ meets
2^{s/2}‖(1 + |ξ|²)^{s/2} 𝓕μ‖_{L¹} < 1; the set {‖μ‖_{C^m} < δ} is open in 𝓢(ℂ, ℂ). -/
theorem nodeBel_small_nbhd_partial {s : ℝ≥0} {m : ℕ} (hm : (s : ℝ) + 2 < m) (R : ℝ) :
    ∃ δ > 0, IsOpen {μ : 𝓢(ℂ, ℂ) | nodeBel_Cm m μ < δ} ∧
      ∀ μ : 𝓢(ℂ, ℂ), tsupport μ ⊆ closedBall 0 R → nodeBel_Cm m μ < δ →
        2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1 := by
  have h2 : 0 < (2 : ℝ) ^ ((s : ℝ) / 2) := by positivity
  have hC := nodeBel_decC_nonneg s m R
  refine ⟨(2 ^ ((s : ℝ) / 2) * (nodeBel_decC s m R + 1))⁻¹, by positivity,
    isOpen_lt (nodeBel_continuous_Cm m) continuous_const, fun μ hμ hδ => ?_⟩
  have hb := nodeBel_mulK_le_partial hm μ hμ
  have hc0 := nodeBel_Cm_nonneg m μ
  have hpos : 0 < 2 ^ ((s : ℝ) / 2) * (nodeBel_decC s m R + 1) := by positivity
  have hδ' := mul_lt_mul_of_pos_right hδ hpos
  rw [inv_mul_cancel₀ hpos.ne'] at hδ'
  calc 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖
      ≤ 2 ^ ((s : ℝ) / 2) * (nodeBel_decC s m R * nodeBel_Cm m μ) := by gcongr
    _ ≤ nodeBel_Cm m μ * (2 ^ ((s : ℝ) / 2) * (nodeBel_decC s m R + 1)) := by nlinarith
    _ < 1 := hδ'

lemma nodeBel_bump_tsupport : tsupport nodeBel_bump ⊆ closedBall 0 2 := by
  let φ : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  have e : (nodeBel_bump : ℂ → ℂ) = (fun x : ℝ => (x : ℂ)) ∘ φ := rfl
  rw [e]
  refine (tsupport_comp_subset Complex.ofReal_zero φ).trans ?_
  rw [φ.tsupport_eq]

/-- **Witness** for `nodeBel_small_nbhd_partial`: for R ≥ 2 and every δ > 0 there is a nonzero
μ ∈ C_c^∞ supported in the disc of radius R with ‖μ‖_{C^m} < δ. -/
theorem nodeBel_small_nbhd_witness_partial (m : ℕ) {R : ℝ} (hR : 2 ≤ R) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ μ : 𝓢(ℂ, ℂ), μ ≠ 0 ∧ tsupport μ ⊆ closedBall 0 R ∧ nodeBel_Cm m μ < δ := by
  set A := nodeBel_Cm m nodeBel_bump
  have hA := nodeBel_Cm_nonneg m nodeBel_bump
  set c : ℝ := δ / (A + 1)
  have hc : 0 < c := by positivity
  refine ⟨c • nodeBel_bump, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun g : 𝓢(ℂ, ℂ) => g 0) h
    simp only [smul_apply, nodeBel_bump_zero, zero_apply, Complex.real_smul, mul_one,
      Complex.ofReal_eq_zero] at this
    exact hc.ne' this
  · refine (tsupport_smul_subset_right (fun _ : ℂ => c) _).trans ?_
    exact nodeBel_bump_tsupport.trans (closedBall_subset_closedBall hR)
  · have e : nodeBel_Cm m (c • nodeBel_bump) = c * A := by
      simp only [nodeBel_Cm, map_smul_eq_mul, Real.norm_of_nonneg hc.le, Finset.mul_sum, A]
    rw [e]
    have : c * A = δ * (A / (A + 1)) := by simp only [c]; ring
    rw [this]
    have : A / (A + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    nlinarith

end GWMemoir
