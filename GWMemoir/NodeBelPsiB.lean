import GWMemoir.NodeBelBeur
import GWMemoir.NodeBelDecay

/-!
# Sup bounds and continuous dependence of the normalized ψ on μ

For s > 2, m > s + 2 and μ supported in the closed disc of radius R, let h_μ ∈ H^s solve
h − μBh = μ, let h̃_μ be its C¹ representative, and let ψ_μ = z + C h̃_μ (`NodeBelPsi`).

* `nodeBel_rep_sub`: the representative G ↦ h̃ is linear.
* `nodeBel_norm_ofSchwartz_le_Cm`: ‖μ‖_{H^s} ≤ C(s, m, R)‖μ‖_{C^m}.
* `nodeBel_hsol_sub_le`: (1 − q_μ)‖h_μ − h_ν‖ ≤ ‖μ − ν‖_{H^s} + 2^{s/2}‖K_{μ−ν}‖‖h_ν‖, with
  q_μ = 2^{s/2}‖K_μ‖ the constant of the smallness condition.
* `nodeBel_psi_sub_le`: |C h̃_μ − C h̃_ν| ≤ S₀·K_R·‖h_μ − h_ν‖_{H^s} on all of ℂ.
* `nodeBel_psi_lip_partial`: there are δ > 0 and L such that for ‖μ‖_{C^m}, ‖ν‖_{C^m} < δ,
  |(ψ_μ − z) − (ψ_ν − z)| ≤ L‖μ − ν‖_{C^m} on all of ℂ.
* `nodeBel_psi_sup_partial`: |ψ_μ(z) − z| ≤ L‖μ‖_{C^m} on all of ℂ.
* `nodeBel_psi_continuous_partial`: μ ↦ ψ_μ − z is continuous from the Schwartz topology to
  uniform convergence on ℂ.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Complex Function Metric
open scoped FourierTransform SchwartzMap Real NNReal ContDiff

noncomputable section

namespace GWMemoir

variable {s : ℝ≥0}

/-! ## Linearity of the representative -/

lemma nodeBel_integrable_phi0 (hs : 1 < (s : ℝ)) (G : nodeBel_H s) :
    Integrable (nodeBel_phi s G) := by
  have hs0 : ((0 : ℕ) : ℝ) + 1 < s := by simpa using hs
  have := nodeBel_integrable_phi hs0 G
  simp only [pow_zero, one_mul] at this
  exact (integrable_norm_iff (nodeBel_sm_phi s G).aestronglyMeasurable).1 this

lemma nodeBel_integrable_e_smul {f : ℂ → ℂ} (hf : Integrable f) (x : ℂ) :
    Integrable fun v : ℂ => 𝐞 (inner ℝ v x) • f v := by
  have c : Continuous fun v : ℂ => 𝐞 (inner ℝ v x) :=
    Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
  rw [← integrable_norm_iff (c.aestronglyMeasurable.fun_smul hf.1)]
  simp_rw [Circle.norm_smul]
  exact hf.norm

lemma nodeBel_rep_sub (hs : 1 < (s : ℝ)) (G G' : nodeBel_H s) (x : ℂ) :
    nodeBel_rep s (G - G') x = nodeBel_rep s G x - nodeBel_rep s G' x := by
  simp only [nodeBel_rep, Real.fourierInv_eq]
  have hae : ∀ᵐ v ∂(volume : Measure ℂ), 𝐞 (inner ℝ v x) • nodeBel_phi s (G - G') v =
      𝐞 (inner ℝ v x) • nodeBel_phi s G v - 𝐞 (inner ℝ v x) • nodeBel_phi s G' v := by
    filter_upwards [Lp.coeFn_sub G G'] with v hv
    simp only [nodeBel_phi, hv, Pi.sub_apply, mul_sub, smul_sub]
  rw [integral_congr_ae hae, integral_sub
    (nodeBel_integrable_e_smul (nodeBel_integrable_phi0 hs G) x)
    (nodeBel_integrable_e_smul (nodeBel_integrable_phi0 hs G') x)]

lemma nodeBel_rep_zero : nodeBel_rep s 0 = 0 := by
  funext x
  simp only [nodeBel_rep, Real.fourierInv_eq, Pi.zero_apply]
  have hae : ∀ᵐ v ∂(volume : Measure ℂ), 𝐞 (inner ℝ v x) • nodeBel_phi s 0 v = 0 := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with v hv
    simp only [nodeBel_phi, hv, Pi.zero_apply, mul_zero, smul_zero]
  rw [integral_congr_ae hae, integral_zero]

/-! ## Linearity in μ -/

lemma nodeBel_wF_sub (μ ν : 𝓢(ℂ, ℂ)) : nodeBel_wF s (μ - ν) = nodeBel_wF s μ - nodeBel_wF s ν := by
  unfold nodeBel_wF
  have : 𝓕 (μ - ν) = 𝓕 μ - 𝓕 ν := map_sub (FourierTransform.fourierCLM ℂ 𝓢(ℂ, ℂ)) μ ν
  rw [this, map_sub]

lemma nodeBel_ofSchwartz_sub (μ ν : 𝓢(ℂ, ℂ)) :
    nodeBel_ofSchwartz s (μ - ν) = nodeBel_ofSchwartz s μ - nodeBel_ofSchwartz s ν := by
  unfold nodeBel_ofSchwartz
  rw [nodeBel_wF_sub]
  exact map_sub (SchwartzMap.toLpCLM ℂ ℂ 2 volume) _ _

lemma nodeBel_mulK_sub (μ ν : 𝓢(ℂ, ℂ)) :
    nodeBel_mulK s (μ - ν) = nodeBel_mulK s μ - nodeBel_mulK s ν := by
  unfold nodeBel_mulK
  rw [nodeBel_wF_sub]
  exact map_sub (SchwartzMap.toLpCLM ℂ ℂ 1 volume) _ _

lemma nodeBel_hsol_zero : nodeBel_hsol s 0 = 0 := by
  have h : nodeBel_ofSchwartz s 0 = 0 := by
    have := nodeBel_ofSchwartz_sub (s := s) 0 0
    rw [sub_self, sub_self] at this
    exact this
  rw [nodeBel_hsol, h, map_zero]

/-! ## The H^s norm of μ in terms of its C^m norm -/

/-- The weight (1 + |ξ|)^{−(m−s)}. -/
def nodeBel_Jm (s : ℝ≥0) (m : ℕ) (ξ : ℂ) : ℝ := (1 + ‖ξ‖) ^ (-((m : ℝ) - s))

/-- The L² norm of the weight (1 + |ξ|)^{−(m−s)}. -/
def nodeBel_decL (s : ℝ≥0) (m : ℕ) : ℝ := (eLpNorm (nodeBel_Jm s m) 2 volume).toReal

lemma nodeBel_memLp_Jm {m : ℕ} (hm : (s : ℝ) + 2 < m) : MemLp (nodeBel_Jm s m) 2 volume := by
  have hc : Continuous (nodeBel_Jm s m) := by
    unfold nodeBel_Jm
    exact (continuous_const.add continuous_norm).rpow_const fun ξ =>
      Or.inl (ne_of_gt (by simp only [Pi.add_apply]; have := norm_nonneg ξ; linarith))
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ?_
  have e : (fun ξ => nodeBel_Jm s m ξ ^ 2) = fun ξ : ℂ => (1 + ‖ξ‖) ^ (-(2 * ((m : ℝ) - s))) := by
    funext ξ
    rw [nodeBel_Jm, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  rw [e]
  exact integrable_one_add_norm (by rw [Complex.finrank_real_complex]; push_cast; linarith)

lemma nodeBel_norm_ofSchwartz_le {m : ℕ} (hm : (s : ℝ) + 2 < m) (μ : 𝓢(ℂ, ℂ)) :
    ‖nodeBel_ofSchwartz s μ‖ ≤ nodeBel_decL s m * (2 ^ (2 * m + 1) * nodeBel_W1 m μ) := by
  set c : ℝ := 2 ^ (2 * m + 1) * nodeBel_W1 m μ
  have hc : 0 ≤ c := mul_nonneg (by positivity) (nodeBel_W1_nonneg m μ)
  have h1 : eLpNorm (nodeBel_wF s μ) 2 volume ≤ eLpNorm (c • nodeBel_Jm s m) 2 volume := by
    refine eLpNorm_mono_ae_real (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    exact nodeBel_norm_wF_le (s := s) m μ ξ
  rw [eLpNorm_const_smul] at h1
  rw [nodeBel_ofSchwartz, SchwartzMap.norm_toLp]
  calc (eLpNorm (nodeBel_wF s μ) 2 volume).toReal
      ≤ (‖c‖ₑ * eLpNorm (nodeBel_Jm s m) 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top (nodeBel_memLp_Jm hm).2.ne) h1
    _ = nodeBel_decL s m * c := by
        rw [ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hc, mul_comm]; rfl

/-- The constant of the H^s bound of μ in terms of its C^m norm. -/
def nodeBel_ofC (s : ℝ≥0) (m : ℕ) (R : ℝ) : ℝ :=
  nodeBel_decL s m * 2 ^ (2 * m + 1) * (volume : Measure ℂ).real (closedBall 0 R)

lemma nodeBel_ofC_nonneg (s : ℝ≥0) (m : ℕ) (R : ℝ) : 0 ≤ nodeBel_ofC s m R :=
  mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (by positivity)) measureReal_nonneg

/-- ‖μ‖_{H^s} ≤ C‖μ‖_{C^m} for μ supported in a given disc and m > s + 2. -/
theorem nodeBel_norm_ofSchwartz_le_Cm {m : ℕ} (hm : (s : ℝ) + 2 < m) {R : ℝ}
    (μ : 𝓢(ℂ, ℂ)) (hμ : tsupport μ ⊆ closedBall 0 R) :
    ‖nodeBel_ofSchwartz s μ‖ ≤ nodeBel_ofC s m R * nodeBel_Cm m μ := by
  refine (nodeBel_norm_ofSchwartz_le hm μ).trans ?_
  have hW := nodeBel_W1_le_Cm μ hμ m
  have h0 : 0 ≤ nodeBel_decL s m * 2 ^ (2 * m + 1) :=
    mul_nonneg ENNReal.toReal_nonneg (by positivity)
  calc nodeBel_decL s m * (2 ^ (2 * m + 1) * nodeBel_W1 m μ)
      = (nodeBel_decL s m * 2 ^ (2 * m + 1)) * nodeBel_W1 m μ := by ring
    _ ≤ (nodeBel_decL s m * 2 ^ (2 * m + 1)) *
        ((volume : Measure ℂ).real (closedBall 0 R) * nodeBel_Cm m μ) :=
        mul_le_mul_of_nonneg_left hW h0
    _ = nodeBel_ofC s m R * nodeBel_Cm m μ := by unfold nodeBel_ofC; ring

/-! ## Bounds for the solution of the Beltrami equation -/

lemma nodeBel_norm_MulH_Msym (K : nodeBel_L1) (x : nodeBel_H s) :
    ‖nodeBel_MulH s K (nodeBel_Msym x)‖ ≤ 2 ^ ((s : ℝ) / 2) * ‖K‖ * ‖x‖ := by
  refine ((nodeBel_MulH s K).le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (nodeBel_norm_MulH_le s K) (norm_nonneg _)

/-- **Stability of the solution in μ**:
(1 − q_μ)‖h_μ − h_ν‖ ≤ ‖μ − ν‖_{H^s} + 2^{s/2}‖K_{μ−ν}‖·‖h_ν‖, with q_μ = 2^{s/2}‖K_μ‖. -/
theorem nodeBel_hsol_sub_le {μ ν : 𝓢(ℂ, ℂ)}
    (hμ : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1)
    (hν : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s ν‖ < 1) :
    (1 - 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖) * ‖nodeBel_hsol s μ - nodeBel_hsol s ν‖ ≤
      ‖nodeBel_ofSchwartz s (μ - ν)‖ +
        2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s (μ - ν)‖ * ‖nodeBel_hsol s ν‖ := by
  set a := nodeBel_hsol s μ
  set b := nodeBel_hsol s ν
  set Kμ := nodeBel_mulK s μ
  set Kν := nodeBel_mulK s ν
  have ea := nodeBel_RH_spec_partial hμ (nodeBel_ofSchwartz s μ)
  have eb := nodeBel_RH_spec_partial hν (nodeBel_ofSchwartz s ν)
  change a - nodeBel_MulH s Kμ (nodeBel_Msym a) = _ at ea
  change b - nodeBel_MulH s Kν (nodeBel_Msym b) = _ at eb
  have e : a - b = nodeBel_ofSchwartz s (μ - ν) + nodeBel_MulH s Kμ (nodeBel_Msym (a - b)) +
      nodeBel_MulH s (nodeBel_mulK s (μ - ν)) (nodeBel_Msym b) := by
    rw [nodeBel_ofSchwartz_sub, nodeBel_mulK_sub, map_sub, map_sub, map_sub, sub_apply,
      ← ea, ← eb]
    abel
  have h1 := nodeBel_norm_MulH_Msym (s := s) Kμ (a - b)
  have h2 := nodeBel_norm_MulH_Msym (s := s) (nodeBel_mulK s (μ - ν)) b
  have h3 : ‖a - b‖ ≤ ‖nodeBel_ofSchwartz s (μ - ν)‖ + 2 ^ ((s : ℝ) / 2) * ‖Kμ‖ * ‖a - b‖ +
      2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s (μ - ν)‖ * ‖b‖ := by
    nth_rewrite 1 [e]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add le_rfl h1)) h2)
  linarith

/-! ## Sup bounds and Lipschitz dependence of ψ − z -/

lemma nodeBel_KR_nonneg (R : ℝ) : 0 ≤ nodeBel_KR R := by
  unfold nodeBel_KR nodeBel_c0
  exact add_nonneg (integral_nonneg fun t => Set.indicator_nonneg (fun _ _ => norm_nonneg _) t)
    (mul_nonneg (by positivity) measureReal_nonneg)

lemma nodeBel_sobC_nonneg (s : ℝ≥0) (n : ℕ) : 0 ≤ nodeBel_sobC s n := by
  unfold nodeBel_sobC
  exact mul_nonneg (by positivity) (Real.rpow_nonneg (integral_nonneg fun v =>
    Real.rpow_nonneg (nodeBel_hn_nonneg s n v) _) _)

lemma nodeBel_norm_rep_le (hs : 1 < (s : ℝ)) (G : nodeBel_H s) (x : ℂ) :
    ‖nodeBel_rep s G x‖ ≤ nodeBel_sobC s 0 * ‖G‖ := by
  have hs0 : ((0 : ℕ) : ℝ) + 1 < s := by simpa using hs
  have := (nodeBel_sobolev_partial hs0 G).2.2 0 le_rfl x
  rwa [norm_iteratedFDeriv_zero] at this

lemma nodeBel_coe_sub (μ ν : 𝓢(ℂ, ℂ)) : ((μ - ν : 𝓢(ℂ, ℂ)) : ℂ → ℂ) = (μ : ℂ → ℂ) - ν :=
  funext fun x => sub_apply μ ν x

lemma nodeBel_tsupport_sub {R : ℝ} {μ ν : 𝓢(ℂ, ℂ)} (hμ : tsupport μ ⊆ closedBall 0 R)
    (hν : tsupport ν ⊆ closedBall 0 R) : tsupport (μ - ν : 𝓢(ℂ, ℂ)) ⊆ closedBall 0 R := by
  rw [nodeBel_coe_sub]
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  by_cases h : μ x = 0
  · have : ν x ≠ 0 := fun h' => hx (by simp [h, h'])
    exact hν (subset_tsupport _ this)
  · exact hμ (subset_tsupport _ h)

lemma nodeBel_hasCompactSupport_of_tsupport {R : ℝ} {μ : 𝓢(ℂ, ℂ)}
    (hμ : tsupport μ ⊆ closedBall 0 R) : HasCompactSupport μ :=
  IsCompact.of_isClosed_subset (isCompact_closedBall 0 R) (isClosed_tsupport _) hμ

/-- **Difference of two normalized solutions**: for μ, ν supported in the disc of radius R
with the smallness condition, |C h̃_μ − C h̃_ν| ≤ S₀·K_R·‖h_μ − h_ν‖_{H^s} on all of ℂ. -/
theorem nodeBel_psi_sub_le (hs : 2 < (s : ℝ)) {R : ℝ} {μ ν : 𝓢(ℂ, ℂ)}
    (hμR : tsupport μ ⊆ closedBall 0 R) (hνR : tsupport ν ⊆ closedBall 0 R)
    (hμ : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1)
    (hν : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s ν‖ < 1) (z : ℂ) :
    ‖cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hsol s μ)) z -
        cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hsol s ν)) z‖ ≤
      nodeBel_sobC s 0 * ‖nodeBel_hsol s μ - nodeBel_hsol s ν‖ * nodeBel_KR R := by
  obtain ⟨c1, -, s1, k1, -⟩ := nodeBel_psi_partial hs (nodeBel_hasCompactSupport_of_tsupport hμR) hμ
  obtain ⟨c2, -, s2, k2, -⟩ := nodeBel_psi_partial hs (nodeBel_hasCompactSupport_of_tsupport hνR) hν
  set r1 := nodeBel_rep s (nodeBel_hsol s μ)
  set r2 := nodeBel_rep s (nodeBel_hsol s ν)
  have hs1 : 1 < (s : ℝ) := by linarith
  have e : cauchyT nodeBel_Jc r1 z - cauchyT nodeBel_Jc r2 z =
      cauchyT nodeBel_Jc (fun x => r1 x - r2 x) z := by
    rw [nodeBel_cauchyT_apply, nodeBel_cauchyT_apply, nodeBel_cauchyT_apply,
      ← integral_sub (nodeBel_integrable_cauchy c1.continuous k1 z)
        (nodeBel_integrable_cauchy c2.continuous k2 z)]
    congr 1; ext t; ring
  rw [e]
  refine nodeBel_norm_cauchyT_le (fun x hx => ?_) (fun x => ?_) z
  · by_cases h : r1 x = 0
    · have : r2 x ≠ 0 := fun h' => hx (by simp [h, h'])
      exact hνR (s2 this)
    · exact hμR (s1 h)
  · change ‖nodeBel_rep s (nodeBel_hsol s μ) x - nodeBel_rep s (nodeBel_hsol s ν) x‖ ≤ _
    rw [← nodeBel_rep_sub hs1]
    exact nodeBel_norm_rep_le hs1 _ x

lemma nodeBel_mulK_zero : nodeBel_mulK s 0 = 0 := by
  have := nodeBel_mulK_sub (s := s) 0 0
  rw [sub_self, sub_self] at this
  exact this

lemma nodeBel_Cm_zero (m : ℕ) : nodeBel_Cm m 0 = 0 := by
  simp [nodeBel_Cm]

/-- **Sup bound and Lipschitz dependence of ψ − z on μ** (s > 2, m > s + 2, supports in a
given disc). There are δ > 0 and L ≥ 0 such that every μ supported in the disc of radius R
with ‖μ‖_{C^m} < δ meets the smallness condition with 2^{s/2}‖K_μ‖ ≤ 1/2, and for two such μ, ν
the normalized solutions satisfy |(ψ_μ − z) − (ψ_ν − z)| ≤ L‖μ − ν‖_{C^m} on all of ℂ. -/
theorem nodeBel_psi_lip_partial (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m) (R : ℝ) :
    ∃ δ > 0, ∃ L ≥ 0, ∀ μ ν : 𝓢(ℂ, ℂ), tsupport μ ⊆ closedBall 0 R →
      tsupport ν ⊆ closedBall 0 R → nodeBel_Cm m μ < δ → nodeBel_Cm m ν < δ →
      2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ ≤ 1 / 2 ∧
      ∀ z, ‖cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hsol s μ)) z -
          cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hsol s ν)) z‖ ≤
        L * nodeBel_Cm m (μ - ν) := by
  set A := 2 ^ ((s : ℝ) / 2) * nodeBel_decC s m R
  have hA : 0 ≤ A := mul_nonneg (by positivity) (nodeBel_decC_nonneg s m R)
  set δ := 1 / (2 * (A + 1))
  have hδ : 0 < δ := by positivity
  have hAδ : A * δ ≤ 1 / 2 := by
    rw [show A * δ = A / (2 * (A + 1)) by ring, div_le_iff₀ (by positivity)]; linarith
  set O := nodeBel_ofC s m R
  have hO := nodeBel_ofC_nonneg s m R
  set L₀ := 2 * (O + A * (2 * O * δ))
  have hL₀ : 0 ≤ L₀ := by positivity
  refine ⟨δ, hδ, nodeBel_sobC s 0 * nodeBel_KR R * L₀,
    mul_nonneg (mul_nonneg (nodeBel_sobC_nonneg s 0) (nodeBel_KR_nonneg R)) hL₀,
    fun μ ν hμR hνR hμ hν => ?_⟩
  have hq : ∀ ρ : 𝓢(ℂ, ℂ), tsupport ρ ⊆ closedBall 0 R →
      2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s ρ‖ ≤ A * nodeBel_Cm m ρ := fun ρ hρ => by
    have := nodeBel_mulK_le_partial hm ρ hρ
    calc 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s ρ‖
        ≤ 2 ^ ((s : ℝ) / 2) * (nodeBel_decC s m R * nodeBel_Cm m ρ) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = A * nodeBel_Cm m ρ := by ring
  have hqμ : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ ≤ 1 / 2 :=
    (hq μ hμR).trans ((mul_le_mul_of_nonneg_left hμ.le hA).trans hAδ)
  have hqν : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s ν‖ ≤ 1 / 2 :=
    (hq ν hνR).trans ((mul_le_mul_of_nonneg_left hν.le hA).trans hAδ)
  refine ⟨hqμ, fun z => ?_⟩
  have h0 : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s (0 : 𝓢(ℂ, ℂ))‖ < 1 := by
    rw [nodeBel_mulK_zero, norm_zero, mul_zero]; exact one_pos
  have hb := nodeBel_hsol_sub_le (s := s) (μ := ν) (ν := 0) (by linarith) h0
  rw [nodeBel_hsol_zero, sub_zero, sub_zero, norm_zero, mul_zero, add_zero] at hb
  have hbO := nodeBel_norm_ofSchwartz_le_Cm hm ν hνR
  have hbn : ‖nodeBel_hsol s ν‖ ≤ 2 * O * δ := by
    have h1 : ‖nodeBel_hsol s ν‖ ≤ 2 * ‖nodeBel_ofSchwartz s ν‖ := by
      nlinarith [norm_nonneg (nodeBel_hsol s ν)]
    have h2 : O * nodeBel_Cm m ν ≤ O * δ := mul_le_mul_of_nonneg_left hν.le hO
    linarith
  have hd := nodeBel_hsol_sub_le (s := s) (μ := μ) (ν := ν) (by linarith) (by linarith)
  have hR' := nodeBel_tsupport_sub hμR hνR
  have hd1 := nodeBel_norm_ofSchwartz_le_Cm hm (μ - ν) hR'
  have hd2 := hq (μ - ν) hR'
  have hC := nodeBel_Cm_nonneg m (μ - ν)
  have hab : ‖nodeBel_hsol s μ - nodeBel_hsol s ν‖ ≤ L₀ * nodeBel_Cm m (μ - ν) := by
    have h3 : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s (μ - ν)‖ * ‖nodeBel_hsol s ν‖ ≤
        A * nodeBel_Cm m (μ - ν) * (2 * O * δ) :=
      mul_le_mul hd2 hbn (norm_nonneg _) (mul_nonneg hA hC)
    have h4 : (1 / 2) * ‖nodeBel_hsol s μ - nodeBel_hsol s ν‖ ≤
        (1 - 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖) *
          ‖nodeBel_hsol s μ - nodeBel_hsol s ν‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have : L₀ * nodeBel_Cm m (μ - ν) =
        2 * (O * nodeBel_Cm m (μ - ν) + A * nodeBel_Cm m (μ - ν) * (2 * O * δ)) := by ring
    rw [this]
    linarith
  refine (nodeBel_psi_sub_le hs hμR hνR (by linarith) (by linarith) z).trans ?_
  calc nodeBel_sobC s 0 * ‖nodeBel_hsol s μ - nodeBel_hsol s ν‖ * nodeBel_KR R
      = nodeBel_sobC s 0 * nodeBel_KR R * ‖nodeBel_hsol s μ - nodeBel_hsol s ν‖ := by ring
    _ ≤ nodeBel_sobC s 0 * nodeBel_KR R * (L₀ * nodeBel_Cm m (μ - ν)) :=
        mul_le_mul_of_nonneg_left hab
          (mul_nonneg (nodeBel_sobC_nonneg s 0) (nodeBel_KR_nonneg R))
    _ = nodeBel_sobC s 0 * nodeBel_KR R * L₀ * nodeBel_Cm m (μ - ν) := by ring

lemma nodeBel_cauchyT_rep_hsol_zero (z : ℂ) :
    cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hsol s 0)) z = 0 := by
  rw [nodeBel_hsol_zero, nodeBel_rep_zero, nodeBel_cauchyT_apply]
  simp

lemma nodeBel_tsupport_zero (R : ℝ) : tsupport ((0 : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ⊆ closedBall 0 R := by
  have : ((0 : 𝓢(ℂ, ℂ)) : ℂ → ℂ) = 0 := rfl
  rw [this, tsupport_zero]
  exact Set.empty_subset _

/-- **Sup bound for ψ − z**: |ψ_μ(z) − z| ≤ L‖μ‖_{C^m} on all of ℂ, for μ supported in the disc
of radius R with ‖μ‖_{C^m} < δ. -/
theorem nodeBel_psi_sup_partial (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m) (R : ℝ) :
    ∃ δ > 0, ∃ L ≥ 0, ∀ μ : 𝓢(ℂ, ℂ), tsupport μ ⊆ closedBall 0 R → nodeBel_Cm m μ < δ →
      2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ ≤ 1 / 2 ∧
      ∀ z, ‖cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hsol s μ)) z‖ ≤ L * nodeBel_Cm m μ := by
  obtain ⟨δ, hδ, L, hL, H⟩ := nodeBel_psi_lip_partial hs hm R
  refine ⟨δ, hδ, L, hL, fun μ hμR hμ => ?_⟩
  obtain ⟨h1, h2⟩ := H μ 0 hμR (nodeBel_tsupport_zero R) hμ (by rw [nodeBel_Cm_zero]; exact hδ)
  refine ⟨h1, fun z => ?_⟩
  have := h2 z
  rwa [nodeBel_cauchyT_rep_hsol_zero, sub_zero, sub_zero] at this

/-- **Continuity of μ ↦ ψ_μ − z into bounded functions**, for the Schwartz topology on μ and
uniform convergence on ℂ, among μ supported in the disc of radius R. -/
theorem nodeBel_psi_continuous_partial (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) : ∃ δ > 0, ∀ μ₀ : 𝓢(ℂ, ℂ), tsupport μ₀ ⊆ closedBall 0 R → nodeBel_Cm m μ₀ < δ →
      ∀ ε > 0, ∀ᶠ μ : 𝓢(ℂ, ℂ) in nhds μ₀, tsupport μ ⊆ closedBall 0 R →
        ∀ z, ‖cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hsol s μ)) z -
          cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hsol s μ₀)) z‖ ≤ ε := by
  obtain ⟨δ, hδ, L, hL, H⟩ := nodeBel_psi_lip_partial hs hm R
  refine ⟨δ, hδ, fun μ₀ hμ₀R hμ₀ ε hε => ?_⟩
  have hc := nodeBel_continuous_Cm m
  have e1 : ∀ᶠ μ in nhds μ₀, nodeBel_Cm m μ < δ :=
    hc.continuousAt.eventually_lt continuousAt_const hμ₀
  have hg : Continuous fun μ : 𝓢(ℂ, ℂ) => nodeBel_Cm m (μ - μ₀) :=
    hc.comp (continuous_id.sub continuous_const)
  have e2 : ∀ᶠ μ in nhds μ₀, nodeBel_Cm m (μ - μ₀) < ε / (L + 1) := by
    refine hg.continuousAt.eventually_lt continuousAt_const ?_
    simp only [sub_self, nodeBel_Cm_zero]
    positivity
  filter_upwards [e1, e2] with μ h1 h2 hμR z
  refine ((H μ μ₀ hμR hμ₀R h1 hμ₀).2 z).trans ?_
  have hC := nodeBel_Cm_nonneg m (μ - μ₀)
  calc L * nodeBel_Cm m (μ - μ₀) ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left h2.le hL
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- The hypotheses of `nodeBel_psi_lip_partial` are met: s = 3, m = 6, and for R = 2 and every
δ > 0 there is a nonzero μ supported in the disc of radius 2 with ‖μ‖_{C^6} < δ. -/
lemma nodeBel_psi_lip_witness :
    2 < ((3 : ℝ≥0) : ℝ) ∧ ((3 : ℝ≥0) : ℝ) + 2 < ((6 : ℕ) : ℝ) ∧
      ∀ δ > 0, ∃ μ : 𝓢(ℂ, ℂ), μ ≠ 0 ∧ tsupport μ ⊆ closedBall 0 2 ∧ nodeBel_Cm 6 μ < δ :=
  ⟨by norm_num, by norm_num, fun _ hδ => nodeBel_small_nbhd_witness_partial 6 le_rfl hδ⟩

end GWMemoir
