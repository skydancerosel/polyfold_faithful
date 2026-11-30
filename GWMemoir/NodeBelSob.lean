import GWMemoir.NodeBelMul
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The Sobolev embedding H^s(ℂ) ⊂ C^m_b(ℂ) for s > m + 1 (partial result)

* `nodeBel_fourierInv_ae`: for g ∈ L² integrable, the L² inverse Fourier transform of g is a.e.
  the inverse Fourier integral of g. The proof pairs with test functions, through the tempered
  distribution form of the L² Fourier transform and Fubini.
* `nodeBel_sobolev_partial`: for s > m + 1 the function represented by G ∈ H^s has the C^m
  representative `nodeBel_rep s G` = 𝓕⁻¹((1 + |ξ|²)^{-s/2} G), and its derivatives of order
  n ≤ m are bounded by `nodeBel_sobC s n * ‖G‖`, with
  `nodeBel_sobC s n = (2π)^n ‖|ξ|^n (1 + |ξ|²)^{-s/2}‖_{L²}`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Complex Function
open scoped FourierTransform SchwartzMap Real NNReal ContDiff

noncomputable section

namespace GWMemoir

/-- A smooth compactly supported real function as a complex Schwartz function. -/
def nodeBel_testS {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    𝓢(ℂ, ℂ) :=
  (hs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hu)

lemma nodeBel_testS_apply {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    (x : ℂ) : nodeBel_testS hu hs x = (u x : ℂ) := rfl

lemma nodeBel_cont_L : Continuous fun p : ℂ × ℂ => (-innerₗ ℂ) p.1 p.2 := by
  simp only [LinearMap.neg_apply, innerₗ_apply_apply]
  exact (continuous_fst.inner continuous_snd).neg

lemma nodeBel_continuous_fourierInv {g : ℂ → ℂ} (hg : Integrable g) : Continuous (𝓕⁻ g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar nodeBel_cont_L hg

/-- **Fourier inversion on L¹ ∩ L²**: for g ∈ L² integrable, the L² inverse Fourier transform
of g is a.e. the inverse Fourier integral of g. -/
theorem nodeBel_fourierInv_ae (g : nodeBel_L2) (hg : Integrable (g : ℂ → ℂ)) :
    ((𝓕⁻ g : nodeBel_L2) : ℂ → ℂ) =ᵐ[volume] 𝓕⁻ (g : ℂ → ℂ) := by
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable one_le_two)
    (nodeBel_continuous_fourierInv hg).locallyIntegrable ?_
  intro u hu hs
  set U := nodeBel_testS hu hs
  have e1 : ∀ h : ℂ → ℂ, ∫ x, u x • h x = ∫ x, U x • h x := fun h => by
    congr 1
  rw [e1, e1, ← Lp.toTemperedDistribution_apply, ← Lp.fourierInv_toTemperedDistribution_eq,
    TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    SchwartzMap.fourierInv_coe]
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
    (e := 𝐞) (L := -innerₗ ℂ) Real.continuous_fourierChar nodeBel_cont_L U.integrable hg
  refine this.trans ?_
  congr 1
  funext x
  congr 1
  change _ = VectorFourier.fourierIntegral 𝐞 volume (-innerₗ ℂ) (g : ℂ → ℂ) x
  congr 1
  ext a b
  simp [real_inner_comm]

/-! ## The weights |ξ|^n (1 + |ξ|²)^{-s/2} -/

/-- The weight |v|^n (1 + |v|²)^{-s/2}. -/
def nodeBel_hn (s : ℝ≥0) (n : ℕ) (v : ℂ) : ℝ := ‖v‖ ^ n * nodeBel_w (-((s : ℝ) / 2)) v

lemma nodeBel_hn_nonneg (s : ℝ≥0) (n : ℕ) (v : ℂ) : 0 ≤ nodeBel_hn s n v :=
  mul_nonneg (by positivity) (nodeBel_w_pos _ v).le

lemma nodeBel_continuous_hn (s : ℝ≥0) (n : ℕ) : Continuous (nodeBel_hn s n) :=
  (continuous_norm.pow n).mul (nodeBel_continuous_w _)

lemma nodeBel_hn_sq_le (s : ℝ≥0) (n : ℕ) (v : ℂ) :
    nodeBel_hn s n v ^ 2 ≤ (1 + ‖v‖ ^ 2) ^ (-(2 * ((s : ℝ) - n)) / 2) := by
  have ha := nodeBel_one_add_pos v
  have e1 : nodeBel_hn s n v ^ 2 = (‖v‖ ^ 2) ^ n * (1 + ‖v‖ ^ 2) ^ (-(s : ℝ)) := by
    rw [nodeBel_hn, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, nodeBel_w,
      ← Real.rpow_mul_natCast ha.le]
    congr 2
    push_cast
    ring
  have e2 : (1 + ‖v‖ ^ 2) ^ (-(2 * ((s : ℝ) - n)) / 2) =
      (1 + ‖v‖ ^ 2) ^ (n : ℝ) * (1 + ‖v‖ ^ 2) ^ (-(s : ℝ)) := by
    rw [← Real.rpow_add ha]
    congr 1
    ring
  rw [e1, e2, Real.rpow_natCast]
  gcongr
  linarith

lemma nodeBel_integrable_hn_sq {s : ℝ≥0} {n : ℕ} (hs : (n : ℝ) + 1 < s) :
    Integrable (fun v => nodeBel_hn s n v ^ 2) := by
  have hi := integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume)
    (r := 2 * ((s : ℝ) - n))
    (by rw [Complex.finrank_real_complex]; push_cast; linarith)
  refine hi.mono' ((nodeBel_continuous_hn s n).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact nodeBel_hn_sq_le s n v

lemma nodeBel_memLp_hn {s : ℝ≥0} {n : ℕ} (hs : (n : ℝ) + 1 < s) :
    MemLp (nodeBel_hn s n) 2 volume :=
  (memLp_two_iff_integrable_sq (nodeBel_continuous_hn s n).aestronglyMeasurable).2
    (nodeBel_integrable_hn_sq hs)

/-- The Sobolev constant (2π)^n ‖|v|^n (1 + |v|²)^{-s/2}‖_{L²}. -/
def nodeBel_sobC (s : ℝ≥0) (n : ℕ) : ℝ :=
  (2 * π) ^ n * (∫ v, nodeBel_hn s n v ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

lemma nodeBel_norm_eq_integral (G : nodeBel_L2) :
    ‖G‖ = (∫ v, ‖G v‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [Lp.norm_def, (Lp.memLp G).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  norm_num

lemma nodeBel_integral_hn_le {s : ℝ≥0} {n : ℕ} (hs : (n : ℝ) + 1 < s) (G : nodeBel_L2) :
    ∫ v, nodeBel_hn s n v * ‖G v‖ ≤ (∫ v, nodeBel_hn s n v ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * ‖G‖ := by
  rw [nodeBel_norm_eq_integral]
  refine integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (nodeBel_hn_nonneg s n))
    (Filter.Eventually.of_forall fun v => norm_nonneg _) ?_ ?_
  · rw [ENNReal.ofReal_ofNat]
    exact nodeBel_memLp_hn hs
  · rw [ENNReal.ofReal_ofNat]
    exact (Lp.memLp G).norm

lemma nodeBel_integrable_hn_G {s : ℝ≥0} {n : ℕ} (hs : (n : ℝ) + 1 < s) (G : nodeBel_L2) :
    Integrable (fun v => nodeBel_hn s n v * ‖G v‖) :=
  (nodeBel_memLp_hn hs).integrable_mul (Lp.memLp G).norm

/-! ## The Sobolev embedding -/

/-- The Fourier transform w_{-s/2}·G of the function represented by G. -/
def nodeBel_phi (s : ℝ≥0) (G : nodeBel_H s) (ξ : ℂ) : ℂ :=
  ((nodeBel_w (-((s : ℝ) / 2)) ξ : ℝ) : ℂ) * G ξ

lemma nodeBel_norm_phi (s : ℝ≥0) (G : nodeBel_H s) (n : ℕ) (v : ℂ) :
    ‖v‖ ^ n * ‖nodeBel_phi s G v‖ = nodeBel_hn s n v * ‖G v‖ := by
  rw [nodeBel_phi, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (nodeBel_w_pos _ v).le, nodeBel_hn]
  ring

lemma nodeBel_sm_phi (s : ℝ≥0) (G : nodeBel_H s) : StronglyMeasurable (nodeBel_phi s G) :=
  ((Complex.continuous_ofReal.comp (nodeBel_continuous_w _)).stronglyMeasurable).mul
    (Lp.stronglyMeasurable G)

lemma nodeBel_integrable_phi {s : ℝ≥0} {n : ℕ} (hs : (n : ℝ) + 1 < s) (G : nodeBel_H s) :
    Integrable (fun v => ‖v‖ ^ n * ‖nodeBel_phi s G v‖) := by
  simp only [nodeBel_norm_phi]
  exact nodeBel_integrable_hn_G hs G

/-- The continuous representative 𝓕⁻¹(w_{-s/2}·G). -/
def nodeBel_rep (s : ℝ≥0) (G : nodeBel_H s) : ℂ → ℂ := 𝓕⁻ (nodeBel_phi s G)

lemma nodeBel_rep_eq (s : ℝ≥0) (G : nodeBel_H s) :
    nodeBel_rep s G = 𝓕 (fun v => nodeBel_phi s G (-v)) :=
  Real.fourierInv_eq_fourier_comp_neg _

lemma nodeBel_integrable_phi_neg {s : ℝ≥0} {n : ℕ} (hs : (n : ℝ) + 1 < s) (G : nodeBel_H s) :
    Integrable (fun v => ‖v‖ ^ n * ‖nodeBel_phi s G (-v)‖) := by
  have := (nodeBel_integrable_phi hs G).comp_neg
  simpa only [norm_neg] using this

/-- The function represented by G is a.e. its continuous representative (s > 1). -/
lemma nodeBel_real_ae_rep {s : ℝ≥0} (hs : 1 < (s : ℝ)) (G : nodeBel_H s) :
    (nodeBel_real s G : ℂ → ℂ) =ᵐ[volume] nodeBel_rep s G := by
  have hs0 : ((0 : ℕ) : ℝ) + 1 < s := by simpa using hs
  set g := nodeBel_M (nodeBel_wL _ (nodeBel_neg_half_nonpos s)) G
  have hg : (g : ℂ → ℂ) =ᵐ[volume] nodeBel_phi s G := nodeBel_M_wL_ae s G
  have hgi : Integrable (g : ℂ → ℂ) := by
    refine (Integrable.congr ?_ hg.symm)
    have := nodeBel_integrable_phi hs0 G
    simp only [pow_zero, one_mul] at this
    exact (integrable_norm_iff (nodeBel_sm_phi s G).aestronglyMeasurable).1 this
  refine (nodeBel_fourierInv_ae g hgi).trans (Filter.EventuallyEq.of_eq ?_)
  funext w
  rw [nodeBel_rep, Real.fourierInv_eq, Real.fourierInv_eq]
  exact integral_congr_ae (hg.mono fun v hv => by simp only [hv])

/-- **Sobolev embedding H^s(ℂ) ⊂ C^m_b(ℂ), s > m + 1**: the function represented by G ∈ H^s
has a C^m representative whose derivatives of order n ≤ m are bounded by
`nodeBel_sobC s n * ‖G‖`. -/
theorem nodeBel_sobolev_partial {s : ℝ≥0} {m : ℕ} (hs : (m : ℝ) + 1 < s)
    (G : nodeBel_H s) :
    ContDiff ℝ m (nodeBel_rep s G) ∧
      (nodeBel_real s G : ℂ → ℂ) =ᵐ[volume] nodeBel_rep s G ∧
      ∀ n ≤ m, ∀ x, ‖iteratedFDeriv ℝ n (nodeBel_rep s G) x‖ ≤ nodeBel_sobC s n * ‖G‖ := by
  have hsn : ∀ n : ℕ, n ≤ m → (n : ℝ) + 1 < s := fun n hn => by
    have : (n : ℝ) ≤ m := by exact_mod_cast hn
    linarith
  have hint : ∀ n : ℕ, (n : ℕ∞) ≤ (m : ℕ∞) →
      Integrable (fun v => ‖v‖ ^ n * ‖nodeBel_phi s G (-v)‖) := fun n hn =>
    nodeBel_integrable_phi_neg (hsn n (by exact_mod_cast hn)) G
  have hmeas : AEStronglyMeasurable (fun v => nodeBel_phi s G (-v)) :=
    ((nodeBel_sm_phi s G).comp_measurable measurable_neg).aestronglyMeasurable
  refine ⟨?_, nodeBel_real_ae_rep (by have := hsn 0 (Nat.zero_le m); simpa using this) G, ?_⟩
  · rw [nodeBel_rep_eq]
    exact Real.contDiff_fourier hint
  · intro n hn x
    rw [nodeBel_rep_eq, Real.iteratedFDeriv_fourier hint hmeas (by exact_mod_cast hn)]
    refine (VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ ℂ) _ x).trans ?_
    calc ∫ v, ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) (fun v => nodeBel_phi s G (-v)) v n‖
        ≤ ∫ v, (2 * π) ^ n * (‖v‖ ^ n * ‖nodeBel_phi s G (-v)‖) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => norm_nonneg _)
            ((hint n (by exact_mod_cast hn)).const_mul _) (Filter.Eventually.of_forall fun v => ?_)
          refine (VectorFourier.norm_fourierPowSMulRight_le _ _ v n).trans ?_
          change _ ≤ (2 * π) ^ n * (‖v‖ ^ n * ‖nodeBel_phi s G (-v)‖)
          have hL : 2 * π * ‖innerSL (E := ℂ) ℝ‖ ≤ 2 * π :=
            mul_le_of_le_one_right (by positivity) (norm_innerSL_le ℝ)
          have hp := pow_le_pow_left₀ (by positivity) hL n
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity))
            (norm_nonneg _)
      _ = (2 * π) ^ n * ∫ v, nodeBel_hn s n v * ‖G v‖ := by
          rw [integral_const_mul]
          congr 1
          have := integral_neg_eq_self (fun v => ‖v‖ ^ n * ‖nodeBel_phi s G v‖) volume
          simp only [norm_neg] at this
          rw [this]
          simp only [nodeBel_norm_phi]
      _ ≤ nodeBel_sobC s n * ‖G‖ := by
          rw [nodeBel_sobC, mul_assoc]
          gcongr
          exact nodeBel_integral_hn_le (hsn n hn) G

/-- The parameter condition s > m + 1 is met, for instance, by s = m + 2. -/
lemma nodeBel_sobolev_hyp_witness (m : ℕ) : (m : ℝ) + 1 < ((m + 2 : ℝ≥0) : ℝ) := by
  push_cast
  linarith

end GWMemoir
