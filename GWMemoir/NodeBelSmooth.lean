import GWMemoir.NodeBelDiff
import GWMemoir.NodeBelReg

/-!
# Smoothness of ψ_μ

For 2^{s/2}‖K_μ‖ < 1 the solution G = h_μ of G − K_μ ⋆ (Msym G) = μ̂_s in the model of H^s has
all moments: (1 + |ξ|)^n G ∈ L² for every n (`nodeBel_hsol_moment`). So h_μ lies in every
H^{s+2N}, with the same continuous representative (`nodeBel_lift_H`), and the Sobolev embedding
gives smoothness. Smallness is needed at the single order s.

* `nodeBel_wYoung`: for weights with ρ(ξ) ≤ P(η)ρ(ξ − η), the weighted convolution satisfies
  ‖ρ·(K ⋆_w H)‖₂ ≤ 2^t ‖PK‖₁ ‖ρH‖₂.
* `nodeBel_weighted_bound`: the a priori bound ‖ρG‖₂ ≤ ‖ρF‖₂/(1 − q) for bounded ρ and
  q = 2^t‖PK‖₁ < 1.
* **`nodeBel_hsol_moment`**: the moments of h_μ. The proof takes ρ = (1 + ε min(|ξ|, N))^n and
  P = (1 + ε|η|)^n with ε so small that q < 1, and lets N → ∞.
* **`nodeBel_rep_hsol_smooth`**: the representative h̃_μ is C^∞.
* **`nodeBel_psi_smooth_partial`**: for s > 2, m > s + 2 and μ small in C^m, ψ_μ is C^∞ with
  invertible derivative, and its inverse is C^∞; witness `nodeBel_psi_smooth_witness`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Complex Function Metric Filter Topology
open scoped FourierTransform SchwartzMap Real NNReal ENNReal ContDiff

noncomputable section

namespace GWMemoir

/-! ## A weighted Young inequality for the multiplication operator -/

lemma nodeBel_enorm_ofReal {r : ℝ} (hr : 0 ≤ r) : ‖((r : ℝ) : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

/-- If ρ(ξ) ≤ P(η)ρ(ξ − η), the weighted convolution satisfies
‖ρ·(K ⋆_w H)‖₂ ≤ 2^t ‖P K‖₁ ‖ρ H‖₂. -/
lemma nodeBel_wYoung {t : ℝ} (ht : 0 ≤ t) (K : nodeBel_L1) (H : nodeBel_L2) {ρ P : ℂ → ℝ}
    (hρ : Continuous ρ) (hP : Continuous P) (hρ0 : ∀ ξ, 0 ≤ ρ ξ) (hP0 : ∀ η, 0 ≤ P η)
    (hsub : ∀ ξ η, ρ ξ ≤ P η * ρ (ξ - η)) :
    eLpNorm (fun ξ => (ρ ξ : ℂ) * nodeBel_opFun t K H ξ) 2 volume ≤
      ENNReal.ofReal (2 ^ t) * (∫⁻ η, ENNReal.ofReal (P η) * ‖K η‖ₑ) *
        eLpNorm (fun ξ => (ρ ξ : ℂ) * H ξ) 2 volume := by
  rw [nodeBel_eLpNorm_two, nodeBel_eLpNorm_two]
  set c := ENNReal.ofReal (2 ^ t)
  set a : ℂ → ℝ≥0∞ := fun η => ENNReal.ofReal (P η) * ‖K η‖ₑ
  set b : ℂ → ℝ≥0∞ := fun ξ => ENNReal.ofReal (ρ ξ) * ‖H ξ‖ₑ
  have ha : Measurable a :=
    (ENNReal.measurable_ofReal.comp hP.measurable).mul (Lp.stronglyMeasurable K).enorm
  have hb : Measurable b :=
    (ENNReal.measurable_ofReal.comp hρ.measurable).mul (Lp.stronglyMeasurable H).enorm
  have hpt : ∀ ξ, ‖(ρ ξ : ℂ) * nodeBel_opFun t K H ξ‖ₑ ≤ c * ∫⁻ η, a η * b (ξ - η) := by
    intro ξ
    rw [enorm_mul, nodeBel_enorm_ofReal (hρ0 ξ)]
    calc ENNReal.ofReal (ρ ξ) * ‖nodeBel_opFun t K H ξ‖ₑ
        ≤ ENNReal.ofReal (ρ ξ) * (c * nodeBel_Phi K H ξ) := by
          gcongr; exact nodeBel_enorm_opFun_le ht K H ξ
      _ = c * ∫⁻ η, ENNReal.ofReal (ρ ξ) * (‖K η‖ₑ * ‖H (ξ - η)‖ₑ) := by
          rw [nodeBel_Phi, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
      _ ≤ c * ∫⁻ η, a η * b (ξ - η) := by
          refine mul_le_mul_of_nonneg_left (lintegral_mono fun η => ?_) zero_le
          have h1 : ENNReal.ofReal (ρ ξ) ≤ ENNReal.ofReal (P η) * ENNReal.ofReal (ρ (ξ - η)) := by
            rw [← ENNReal.ofReal_mul (hP0 η)]; exact ENNReal.ofReal_le_ofReal (hsub ξ η)
          calc ENNReal.ofReal (ρ ξ) * (‖K η‖ₑ * ‖H (ξ - η)‖ₑ)
              ≤ ENNReal.ofReal (P η) * ENNReal.ofReal (ρ (ξ - η)) * (‖K η‖ₑ * ‖H (ξ - η)‖ₑ) :=
                by gcongr
            _ = a η * b (ξ - η) := by simp only [a, b]; ring
  have hb2 : ∫⁻ ξ, b ξ ^ 2 = ∫⁻ ξ, ‖(ρ ξ : ℂ) * H ξ‖ₑ ^ 2 := by
    congr 1; funext ξ; rw [enorm_mul, nodeBel_enorm_ofReal (hρ0 ξ)]
  have h : ∫⁻ ξ, ‖(ρ ξ : ℂ) * nodeBel_opFun t K H ξ‖ₑ ^ 2 ≤
      (c * ∫⁻ η, a η) ^ 2 * ∫⁻ ξ, ‖(ρ ξ : ℂ) * H ξ‖ₑ ^ 2 := by
    calc ∫⁻ ξ, ‖(ρ ξ : ℂ) * nodeBel_opFun t K H ξ‖ₑ ^ 2
        ≤ ∫⁻ ξ, c ^ 2 * (∫⁻ η, a η * b (ξ - η)) ^ 2 := lintegral_mono fun ξ => by
          rw [← mul_pow]; exact pow_le_pow_left₀ zero_le (hpt ξ) 2
      _ = c ^ 2 * ∫⁻ ξ, (∫⁻ η, a η * b (ξ - η)) ^ 2 :=
          lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      _ ≤ c ^ 2 * ((∫⁻ η, a η) ^ 2 * ∫⁻ ξ, b ξ ^ 2) := by
          gcongr; exact nodeBel_young a b ha hb
      _ = (c * ∫⁻ η, a η) ^ 2 * ∫⁻ ξ, ‖(ρ ξ : ℂ) * H ξ‖ₑ ^ 2 := by rw [hb2]; ring
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

lemma nodeBel_norm_Msym_ae (f : nodeBel_L2) :
    ∀ᵐ ξ ∂(volume : Measure ℂ), ‖(nodeBel_Msym f : ℂ → ℂ) ξ‖ = ‖f ξ‖ := by
  filter_upwards [nodeBel_M_ae nodeBel_symL f, nodeBel_symL_ae, nodeBel_ae_ne_zero]
    with ξ h1 h2 h3
  rw [nodeBel_Msym_apply, h1, norm_mul, h2, nodeBel_norm_sym h3, one_mul]

lemma nodeBel_ennreal_le_div {x y q : ℝ≥0∞} (hx : x ≠ ⊤) (hq : q < 1) (h : x ≤ y + q * x) :
    x ≤ y / (1 - q) := by
  have h1 : x - q * x ≤ y := tsub_le_iff_right.2 h
  have h2 : (1 - q) * x = x - q * x := by
    rw [ENNReal.sub_mul fun _ _ => hx, one_mul]
  have hq0 : 1 - q ≠ 0 := (tsub_pos_iff_lt.2 hq).ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl hq0) (Or.inl (ENNReal.sub_ne_top ENNReal.one_ne_top)),
    mul_comm, h2]
  exact h1

/-- **A priori weighted bound.** If G = F + K ⋆_w (Msym G) in L², ρ is a bounded continuous
weight with ρ(ξ) ≤ P(η)ρ(ξ − η), and q = 2^t‖P K‖₁ < 1, then ‖ρG‖₂ ≤ ‖ρF‖₂/(1 − q). -/
lemma nodeBel_weighted_bound {t : ℝ} (ht : 0 ≤ t) {K : nodeBel_L1} {F G : nodeBel_L2}
    (hG : (G : ℂ → ℂ) =ᵐ[volume] fun ξ => F ξ + nodeBel_opFun t K (nodeBel_Msym G) ξ)
    {ρ P : ℂ → ℝ} (hρ : Continuous ρ) (hP : Continuous P) (hρ0 : ∀ ξ, 0 ≤ ρ ξ)
    (hP0 : ∀ η, 0 ≤ P η) (hsub : ∀ ξ η, ρ ξ ≤ P η * ρ (ξ - η)) {C : ℝ} (hC : ∀ ξ, ρ ξ ≤ C)
    (hq : ENNReal.ofReal (2 ^ t) * (∫⁻ η, ENNReal.ofReal (P η) * ‖K η‖ₑ) < 1) :
    eLpNorm (fun ξ => (ρ ξ : ℂ) * G ξ) 2 volume ≤
      eLpNorm (fun ξ => (ρ ξ : ℂ) * F ξ) 2 volume /
        (1 - ENNReal.ofReal (2 ^ t) * (∫⁻ η, ENNReal.ofReal (P η) * ‖K η‖ₑ)) := by
  set q := ENNReal.ofReal (2 ^ t) * (∫⁻ η, ENNReal.ofReal (P η) * ‖K η‖ₑ)
  have hcm : ∀ f : nodeBel_L2, AEStronglyMeasurable (fun ξ => (ρ ξ : ℂ) * f ξ) volume :=
    fun f => (Complex.continuous_ofReal.comp hρ).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  have hx : eLpNorm (fun ξ => (ρ ξ : ℂ) * G ξ) 2 volume ≠ ⊤ := by
    have hm : MemLp (fun ξ => (C : ℂ) * G ξ) 2 volume := (Lp.memLp G).const_mul _
    refine (hm.mono (hcm G) (ae_of_all _ fun ξ => ?_)).eLpNorm_ne_top
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hρ0 ξ)]
    exact mul_le_mul_of_nonneg_right ((hC ξ).trans (le_abs_self C)) (norm_nonneg _)
  refine nodeBel_ennreal_le_div hx hq ?_
  have e : (fun ξ => (ρ ξ : ℂ) * G ξ) =ᵐ[volume] fun ξ => (ρ ξ : ℂ) * F ξ +
      (ρ ξ : ℂ) * nodeBel_opFun t K (nodeBel_Msym G) ξ := by
    filter_upwards [hG] with ξ h; rw [h, mul_add]
  have hop : AEStronglyMeasurable
      (fun ξ => (ρ ξ : ℂ) * nodeBel_opFun t K (nodeBel_Msym G) ξ) volume :=
    (Complex.continuous_ofReal.comp hρ).aestronglyMeasurable.mul
      (nodeBel_sm_opFun t K _).aestronglyMeasurable
  calc eLpNorm (fun ξ => (ρ ξ : ℂ) * G ξ) 2 volume
      = eLpNorm (fun ξ => (ρ ξ : ℂ) * F ξ +
          (ρ ξ : ℂ) * nodeBel_opFun t K (nodeBel_Msym G) ξ) 2 volume := eLpNorm_congr_ae e
    _ ≤ _ := (eLpNorm_add_le (hcm F) hop (by norm_num)).trans (add_le_add le_rfl ?_)
  refine (nodeBel_wYoung ht K _ hρ hP hρ0 hP0 hsub).trans_eq ?_
  congr 1
  refine eLpNorm_congr_norm_ae ?_
  filter_upwards [nodeBel_norm_Msym_ae G] with ξ h
  rw [norm_mul, norm_mul, h]

/-! ## Moments of the solution -/

lemma nodeBel_one_add_pow_le_sq {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (1 + a) ^ n ≤ 2 ^ n * (1 + a ^ 2) ^ n := by
  rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) n

/-- The Schwartz map ξ ↦ (1 + |ξ|²)^n f(ξ). -/
def nodeBel_wn (n : ℕ) (f : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (nodeBel_w n) f

lemma nodeBel_wn_apply (n : ℕ) (f : 𝓢(ℂ, ℂ)) (ξ : ℂ) :
    nodeBel_wn n f ξ = (((1 + ‖ξ‖ ^ 2) ^ n : ℝ) : ℂ) * f ξ := by
  rw [nodeBel_wn, SchwartzMap.smulLeftCLM_apply_apply (nodeBel_w_hasTemperateGrowth _),
    Complex.real_smul, nodeBel_w, Real.rpow_natCast]

lemma nodeBel_pow_le_wn (n : ℕ) (f : 𝓢(ℂ, ℂ)) (ξ : ℂ) :
    (1 + ‖ξ‖) ^ n * ‖f ξ‖ ≤ 2 ^ n * ‖nodeBel_wn n f ξ‖ := by
  rw [nodeBel_wn_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (nodeBel_one_add_pow_le_sq (norm_nonneg ξ) n) (norm_nonneg _)

lemma nodeBel_moment_K (s : ℝ≥0) (μ : 𝓢(ℂ, ℂ)) (n : ℕ) :
    ∫⁻ η, ENNReal.ofReal ((1 + ‖η‖) ^ n) * ‖nodeBel_mulK s μ η‖ₑ < ⊤ := by
  have hK : (nodeBel_mulK s μ : ℂ → ℂ) =ᵐ[volume] nodeBel_wF s μ :=
    SchwartzMap.coeFn_toLp _ _ _
  set g := nodeBel_wn n (nodeBel_wF s μ)
  calc ∫⁻ η, ENNReal.ofReal ((1 + ‖η‖) ^ n) * ‖nodeBel_mulK s μ η‖ₑ
      = ∫⁻ η, ENNReal.ofReal ((1 + ‖η‖) ^ n) * ‖nodeBel_wF s μ η‖ₑ :=
        lintegral_congr_ae (by filter_upwards [hK] with η h; rw [h])
    _ ≤ ∫⁻ η, ENNReal.ofReal (2 ^ n) * ‖g η‖ₑ := lintegral_mono fun η => by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (nodeBel_pow_le_wn n _ η)
    _ = ENNReal.ofReal (2 ^ n) * ∫⁻ η, ‖g η‖ₑ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (SchwartzMap.integrable g).2

lemma nodeBel_moment_F (s : ℝ≥0) (μ : 𝓢(ℂ, ℂ)) (n : ℕ) :
    MemLp (fun ξ => (((1 + ‖ξ‖) ^ n : ℝ) : ℂ) * nodeBel_ofSchwartz s μ ξ) 2 volume := by
  have hF : (nodeBel_ofSchwartz s μ : ℂ → ℂ) =ᵐ[volume] nodeBel_wF s μ :=
    SchwartzMap.coeFn_toLp _ _ _
  have hm := ((nodeBel_wn n (nodeBel_wF s μ)).memLp 2 volume).const_mul ((2 : ℂ) ^ n)
  refine hm.mono ((Complex.continuous_ofReal.comp (by fun_prop :
    Continuous fun ξ : ℂ => (1 + ‖ξ‖) ^ n)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [hF] with ξ h
  rw [h, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow,
    Complex.norm_two]
  exact nodeBel_pow_le_wn n _ ξ

lemma nodeBel_min_sub (ξ η : ℂ) (N : ℝ) : min ‖ξ‖ N ≤ ‖η‖ + min ‖ξ - η‖ N := by
  have h : ‖ξ‖ ≤ ‖η‖ + ‖ξ - η‖ := by simpa using norm_add_le η (ξ - η)
  rcases le_total ‖ξ - η‖ N with h1 | h1
  · rw [min_eq_left h1]; exact (min_le_left _ _).trans h
  · rw [min_eq_right h1]; linarith [min_le_right ‖ξ‖ N, norm_nonneg η]

lemma nodeBel_rho_sub {ε : ℝ} (hε : 0 ≤ ε) (N : ℝ) (hN : 0 ≤ N) (n : ℕ) (ξ η : ℂ) :
    (1 + ε * min ‖ξ‖ N) ^ n ≤ (1 + ε * ‖η‖) ^ n * (1 + ε * min ‖ξ - η‖ N) ^ n := by
  rw [← mul_pow]
  have h0 : 0 ≤ min ‖ξ‖ N := le_min (norm_nonneg _) hN
  have h0' : 0 ≤ min ‖ξ - η‖ N := le_min (norm_nonneg _) hN
  refine pow_le_pow_left₀ (by positivity) ?_ n
  have := nodeBel_min_sub ξ η N
  nlinarith [mul_nonneg (mul_nonneg hε hε) (mul_nonneg (norm_nonneg η) h0'),
    mul_le_mul_of_nonneg_left this hε]

/-- **All moments of the solution.** For 2^{s/2}‖K_μ‖ < 1, the solution G = h_μ of
G − K_μ ⋆ (Msym G) = μ̂_s satisfies (1 + |ξ|)^n G ∈ L² for every n. -/
theorem nodeBel_hsol_moment {s : ℝ≥0} {μ : 𝓢(ℂ, ℂ)}
    (hK : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1) (n : ℕ) :
    MemLp (fun ξ => (((1 + ‖ξ‖) ^ n : ℝ) : ℂ) * nodeBel_hsol s μ ξ) 2 volume := by
  set t := (s : ℝ) / 2
  have ht : 0 ≤ t := nodeBel_half_nonneg s
  set K := nodeBel_mulK s μ
  set F := nodeBel_ofSchwartz s μ
  set G := nodeBel_hsol s μ
  have hspec : G = F + nodeBel_MulH s K (nodeBel_Msym G) :=
    sub_eq_iff_eq_add.1 (nodeBel_hsol_spec hK)
  have hG : (G : ℂ → ℂ) =ᵐ[volume] fun ξ => F ξ + nodeBel_opFun t K (nodeBel_Msym G) ξ := by
    have h0 : (G : ℂ → ℂ) =ᵐ[volume] ((F + nodeBel_MulH s K (nodeBel_Msym G) : nodeBel_L2) :
        ℂ → ℂ) := Filter.EventuallyEq.of_eq (l := ae volume)
          (congrArg (fun f : nodeBel_L2 => (f : ℂ → ℂ)) hspec)
    filter_upwards [h0, Lp.coeFn_add F (nodeBel_MulH s K (nodeBel_Msym G)),
      nodeBel_opL_ae ht K (nodeBel_Msym G)] with ξ h1 h2 h3
    rw [h1, h2, Pi.add_apply]
    congr 1
  set c := ENNReal.ofReal (2 ^ t)
  have hK1 : ∫⁻ η, ‖K η‖ₑ = ENNReal.ofReal ‖K‖ := by
    rw [← eLpNorm_one_eq_lintegral_enorm, Lp.norm_def, ENNReal.ofReal_toReal
      (Lp.eLpNorm_ne_top K)]
  have hq0 : c * ∫⁻ η, ‖K η‖ₑ < 1 := by
    rw [hK1, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_lt_one.2 hK
  -- choice of ε
  have hT : Tendsto (fun j : ℕ => ∫⁻ η, ENNReal.ofReal ((1 + 1 / ((j : ℝ) + 1) * ‖η‖) ^ n) *
      ‖K η‖ₑ) atTop (𝓝 (∫⁻ η, ‖K η‖ₑ)) := by
    refine tendsto_lintegral_of_dominated_convergence
      (fun η => ENNReal.ofReal ((1 + ‖η‖) ^ n) * ‖K η‖ₑ) (fun j => ?_) (fun j => ?_)
      (nodeBel_moment_K s μ n).ne (ae_of_all _ fun η => ?_)
    · exact (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (Lp.stronglyMeasurable K).enorm
    · refine ae_of_all _ fun η => mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ n)) zero_le
      have h1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [j.cast_nonneg (α := ℝ)]
      nlinarith [norm_nonneg η]
    · have h := ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖η‖).const_add 1).pow n
      rw [zero_mul, add_zero, one_pow] at h
      have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h) (b := ‖K η‖ₑ)
        (Or.inl (by simp))
      rwa [ENNReal.ofReal_one, one_mul] at h2
  obtain ⟨j, hj⟩ := ((ENNReal.Tendsto.const_mul hT (Or.inr ENNReal.ofReal_ne_top)).eventually
    (gt_mem_nhds hq0)).exists
  set ε : ℝ := 1 / ((j : ℝ) + 1)
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [j.cast_nonneg (α := ℝ)]
  set q := c * ∫⁻ η, ENNReal.ofReal ((1 + ε * ‖η‖) ^ n) * ‖K η‖ₑ
  have hq : q < 1 := hj
  set B := eLpNorm (fun ξ => (((1 + ‖ξ‖) ^ n : ℝ) : ℂ) * F ξ) 2 volume / (1 - q)
  have hB : B < ⊤ := ENNReal.div_lt_top (nodeBel_moment_F s μ n).eLpNorm_ne_top
    (tsub_pos_iff_lt.2 hq).ne'
  -- truncated weights
  set ρ : ℕ → ℂ → ℝ := fun N ξ => (1 + ε * min ‖ξ‖ N) ^ n
  have hρc : ∀ N, Continuous (ρ N) := fun N => by
    simp only [ρ]; exact (continuous_const.add (continuous_const.mul
      (continuous_norm.min continuous_const))).pow n
  have hbound : ∀ N : ℕ, eLpNorm (fun ξ => (ρ N ξ : ℂ) * G ξ) 2 volume ≤ B := by
    intro N
    refine (nodeBel_weighted_bound ht hG (hρc N) (by fun_prop) (fun ξ => by positivity)
      (fun η => by positivity) (fun ξ η => nodeBel_rho_sub hε.le N N.cast_nonneg n ξ η)
      (C := (1 + ε * N) ^ n) (fun ξ => pow_le_pow_left₀ (by positivity)
        (by nlinarith [min_le_right ‖ξ‖ (N : ℝ)]) n) hq).trans ?_
    refine ENNReal.div_le_div_right (eLpNorm_mono fun ξ => ?_) _
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ n) (norm_nonneg _)
    nlinarith [min_le_left ‖ξ‖ (N : ℝ), norm_nonneg ξ]
  have hlim : eLpNorm (fun ξ => (((1 + ε * ‖ξ‖) ^ n : ℝ) : ℂ) * G ξ) 2 volume ≤ B := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun N => ((Complex.continuous_ofReal.comp
      (hρc N)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable G))) _
      (ae_of_all _ fun ξ => ?_)).trans ?_
    · obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖ξ‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have : min ‖ξ‖ (N : ℝ) = ‖ξ‖ :=
        min_eq_left (hN₀.trans (by exact_mod_cast hN))
      change _ = (((1 + ε * min ‖ξ‖ (N : ℝ)) ^ n : ℝ) : ℂ) * G ξ
      rw [this]
    · exact Filter.liminf_le_of_frequently_le' (Frequently.of_forall hbound)
  have hm : MemLp (fun ξ => (((1 + ε * ‖ξ‖) ^ n : ℝ) : ℂ) * G ξ) 2 volume :=
    ⟨(Complex.continuous_ofReal.comp (by fun_prop :
      Continuous fun ξ : ℂ => (1 + ε * ‖ξ‖) ^ n)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable G), hlim.trans_lt hB⟩
  refine (hm.const_mul (((1 / ε) ^ n : ℝ) : ℂ)).mono ((Complex.continuous_ofReal.comp
    (by fun_prop : Continuous fun ξ : ℂ => (1 + ‖ξ‖) ^ n)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable G)) (ae_of_all _ fun ξ => ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), ← mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ n) (norm_nonneg _)
  rw [one_div, mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  have : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.2 hε1
  linarith

/-! ## Smoothness of ψ_μ -/

lemma nodeBel_w_nat (N : ℕ) (ξ : ℂ) : nodeBel_w N ξ = (1 + ‖ξ‖ ^ 2) ^ N := by
  rw [nodeBel_w, Real.rpow_natCast]

lemma nodeBel_wN_le (N : ℕ) (ξ : ℂ) : nodeBel_w N ξ ≤ (1 + ‖ξ‖) ^ (2 * N) := by
  rw [nodeBel_w_nat, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg ξ]) N

lemma nodeBel_fourierInv_congr {f g : ℂ → ℂ} (h : f =ᵐ[volume] g) : 𝓕⁻ f = 𝓕⁻ g := by
  funext w
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  exact integral_congr_ae (by filter_upwards [h] with v hv; rw [hv])

/-- An element G of the model of H^s with (1 + |ξ|)^{2N} G ∈ L² lies in H^{s+2N}, with the
same continuous representative. -/
lemma nodeBel_lift_H {s : ℝ≥0} (N : ℕ) (G : nodeBel_H s)
    (hG : MemLp (fun ξ => (((1 + ‖ξ‖) ^ (2 * N) : ℝ) : ℂ) * G ξ) 2 volume) :
    ∃ G' : nodeBel_H (s + 2 * N), nodeBel_rep (s + 2 * N) G' = nodeBel_rep s G := by
  have hm : MemLp (fun ξ => ((nodeBel_w N ξ : ℝ) : ℂ) * G ξ) 2 volume := by
    refine hG.mono ((Complex.continuous_ofReal.comp
      (nodeBel_continuous_w _)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable G))
      (ae_of_all _ fun ξ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (nodeBel_w_pos _ ξ).le, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (nodeBel_wN_le N ξ) (norm_nonneg _)
  refine ⟨hm.toLp _, nodeBel_fourierInv_congr ?_⟩
  filter_upwards [hm.coeFn_toLp] with ξ h
  rw [nodeBel_phi, nodeBel_phi, h, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  unfold nodeBel_w
  rw [← Real.rpow_add (nodeBel_one_add_pos ξ)]
  congr 1
  push_cast
  ring

/-- **The representative of the solution is smooth**: for 2^{s/2}‖K_μ‖ < 1, h̃_μ is C^∞. -/
theorem nodeBel_rep_hsol_smooth {s : ℝ≥0} {μ : 𝓢(ℂ, ℂ)}
    (hK : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1) :
    ContDiff ℝ ∞ (nodeBel_rep s (nodeBel_hsol s μ)) := by
  rw [contDiff_infty]
  intro k
  obtain ⟨G', hG'⟩ := nodeBel_lift_H (k + 1) _ (nodeBel_hsol_moment hK (2 * (k + 1)))
  rw [← hG']
  refine (nodeBel_sobolev_partial (m := k) ?_ G').1
  push_cast
  linarith [s.coe_nonneg]

/-- **ψ_μ is a diffeomorphism of ℂ.** For s > 2, m > s + 2 and μ supported in the disc of radius
R with ‖μ‖_{C^m} small, ψ_μ is C^∞ with invertible derivative everywhere, and the inverse of the
homeomorphism e = ψ_μ is C^∞. Smallness is needed at the single order s only. -/
theorem nodeBel_psi_smooth_partial {s : ℝ≥0} (hs : 2 < (s : ℝ)) {m : ℕ}
    (hm : (s : ℝ) + 2 < m) (R : ℝ) :
    ∃ δ > 0, ∀ μ : 𝓢(ℂ, ℂ), tsupport μ ⊆ closedBall 0 R → nodeBel_Cm m μ < δ →
      ContDiff ℝ ∞ (nodeBel_psi s μ) ∧
      ∃ e : ℂ ≃ₜ ℂ, ⇑e = nodeBel_psi s μ ∧ ContDiff ℝ ∞ e.symm ∧
        ∀ x, ∃ L : ℂ ≃L[ℝ] ℂ, (L : ℂ →L[ℝ] ℂ) = fderiv ℝ (nodeBel_psi s μ) x := by
  obtain ⟨δ₁, hδ₁, H₁⟩ := nodeBel_psi_reg_partial hs (k := 1) (by push_cast; linarith) hm R
  obtain ⟨δ₂, hδ₂, H₂⟩ := nodeBel_psi_homeo_partial hs hm R
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun μ hμR hμ => ?_⟩
  obtain ⟨hψ1, e, he, -, hinv, -⟩ := H₁ μ hμR (lt_of_lt_of_le hμ (min_le_left _ _))
  obtain ⟨hq, -⟩ := H₂ μ hμR (lt_of_lt_of_le hμ (min_le_right _ _))
  have hK : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1 := by linarith
  obtain ⟨-, -, -, hc, -⟩ :=
    nodeBel_psi_partial hs (nodeBel_hasCompactSupport_of_tsupport hμR) hK
  have hψ : ContDiff ℝ ∞ (nodeBel_psi s μ) :=
    contDiff_id.add (contDiff_cauchyT (J₀ := nodeBel_Jc) (nodeBel_rep_hsol_smooth hK) hc)
  choose L hL using hinv
  have hd : Differentiable ℝ (nodeBel_psi s μ) := hψ.differentiable (by simp)
  have hf : ∀ x, HasFDerivAt e (L x : ℂ →L[ℝ] ℂ) x := fun x => by
    rw [hL, he]; exact (hd x).hasFDerivAt
  exact ⟨hψ, e, he, e.contDiff_symm hf (by rw [he]; exact hψ), fun x => ⟨L x, hL x⟩⟩

/-- **Witness**: the hypotheses of `nodeBel_psi_smooth_partial` hold with s = 3, m = 6 and a
nonzero μ supported in the disc of radius 2 of arbitrarily small C^6 norm. -/
lemma nodeBel_psi_smooth_witness :
    ∃ μ : 𝓢(ℂ, ℂ), μ ≠ 0 ∧ tsupport μ ⊆ closedBall 0 2 ∧ ContDiff ℝ ∞ (nodeBel_psi 3 μ) ∧
      ∃ e : ℂ ≃ₜ ℂ, ⇑e = nodeBel_psi 3 μ ∧ ContDiff ℝ ∞ e.symm := by
  obtain ⟨δ, hδ, H⟩ := nodeBel_psi_smooth_partial (s := 3) (m := 6) (by norm_num)
    (by norm_num) 2
  obtain ⟨μ, hμ0, hμR, hμ⟩ := nodeBel_small_nbhd_witness_partial 6 le_rfl hδ
  obtain ⟨hψ, e, he, he', -⟩ := H μ hμR hμ
  exact ⟨μ, hμ0, hμR, hψ, e, he, he'⟩

end GWMemoir
