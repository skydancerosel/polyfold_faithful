import GWMemoir.NodeBelHomeo

/-!
# C¹ dependence of the normalized ψ on μ

For s > 2, m > s + 2 and μ supported in a closed disc of radius R, let h_μ ∈ H^s solve
h − μBh = μ and let ψ_μ = z + C h̃_μ (`nodeBel_psi`).

* `nodeBel_hder s μ ν` = (1 − K_μB)⁻¹(ν + K_ν B h_μ) is the derivative of μ ↦ h_μ:
  `nodeBel_hder_remainder` gives ‖h_{μ+ν} − h_μ − h'_μ(ν)‖ ≤ C‖ν‖²_{C^m}, and
  `nodeBel_hder_sub_le` gives ‖h'_μ(ν) − h'_{μ'}(ν)‖ ≤ C‖μ − μ'‖_{C^m}‖ν‖_{C^m}.
* `nodeBel_psiD s μ ν` = C(h̃'_μ(ν)) is the derivative of μ ↦ ψ_μ − z.
  `nodeBel_psi_C1_partial` gives the quadratic remainder, the bound and the continuity of the
  derivative in sup norm on ℂ, all with respect to the C^m norm of μ.
* `nodeBel_psiD_zero`: at μ = 0 the derivative is ν ↦ Cν.
* `nodeBel_psiD_add`, `nodeBel_psiD_smul`: D_μ is ℂ-linear.
* `nodeBel_support_rep_sol`: the representative of a solution of x − μBx = ν + ρBy vanishes
  outside any closed set containing the supports of μ, ν and ρ.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Complex Function Metric
open scoped FourierTransform SchwartzMap Real NNReal ContDiff Convolution

noncomputable section

namespace GWMemoir

variable {s : ℝ≥0}

/-! ## Linearity -/

lemma nodeBel_wF_add (μ ν : 𝓢(ℂ, ℂ)) : nodeBel_wF s (μ + ν) = nodeBel_wF s μ + nodeBel_wF s ν := by
  unfold nodeBel_wF
  have : 𝓕 (μ + ν) = 𝓕 μ + 𝓕 ν := map_add (FourierTransform.fourierCLM ℂ 𝓢(ℂ, ℂ)) μ ν
  rw [this, map_add]

lemma nodeBel_wF_smul (c : ℂ) (μ : 𝓢(ℂ, ℂ)) : nodeBel_wF s (c • μ) = c • nodeBel_wF s μ := by
  have : 𝓕 (c • μ) = c • 𝓕 μ := map_smul (FourierTransform.fourierCLM ℂ 𝓢(ℂ, ℂ)) c μ
  ext ξ
  rw [nodeBel_wF_apply, smul_apply, nodeBel_wF_apply, this, smul_apply, smul_eq_mul,
    smul_eq_mul]
  ring

lemma nodeBel_ofSchwartz_add (μ ν : 𝓢(ℂ, ℂ)) :
    nodeBel_ofSchwartz s (μ + ν) = nodeBel_ofSchwartz s μ + nodeBel_ofSchwartz s ν := by
  unfold nodeBel_ofSchwartz
  rw [nodeBel_wF_add]
  exact map_add (SchwartzMap.toLpCLM ℂ ℂ 2 volume) _ _

lemma nodeBel_ofSchwartz_smul (c : ℂ) (μ : 𝓢(ℂ, ℂ)) :
    nodeBel_ofSchwartz s (c • μ) = c • nodeBel_ofSchwartz s μ := by
  unfold nodeBel_ofSchwartz
  rw [nodeBel_wF_smul]
  exact map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 volume) _ _

lemma nodeBel_mulK_add (μ ν : 𝓢(ℂ, ℂ)) :
    nodeBel_mulK s (μ + ν) = nodeBel_mulK s μ + nodeBel_mulK s ν := by
  unfold nodeBel_mulK
  rw [nodeBel_wF_add]
  exact map_add (SchwartzMap.toLpCLM ℂ ℂ 1 volume) _ _

lemma nodeBel_rep_add (hs : 1 < (s : ℝ)) (G G' : nodeBel_H s) (x : ℂ) :
    nodeBel_rep s (G + G') x = nodeBel_rep s G x + nodeBel_rep s G' x := by
  have := nodeBel_rep_sub hs (G + G') G' x
  rw [add_sub_cancel_right] at this
  rw [this]; ring

lemma nodeBel_rep_smul (c : ℂ) (G : nodeBel_H s) (x : ℂ) :
    nodeBel_rep s (c • G) x = c * nodeBel_rep s G x := by
  simp only [nodeBel_rep, Real.fourierInv_eq]
  have hae : ∀ᵐ v ∂(volume : Measure ℂ), 𝐞 (inner ℝ v x) • nodeBel_phi s (c • G) v =
      c * (𝐞 (inner ℝ v x) • nodeBel_phi s G v) := by
    filter_upwards [Lp.coeFn_smul c G] with v hv
    simp only [nodeBel_phi, hv, Pi.smul_apply, smul_eq_mul, Circle.smul_def]
    ring
  rw [integral_congr_ae hae, integral_const_mul]

lemma nodeBel_Cm_add (m : ℕ) (μ ν : 𝓢(ℂ, ℂ)) :
    nodeBel_Cm m (μ + ν) ≤ nodeBel_Cm m μ + nodeBel_Cm m ν := by
  unfold nodeBel_Cm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => map_add_le_add _ _ _

lemma nodeBel_tsupport_add {R : ℝ} {μ ν : 𝓢(ℂ, ℂ)} (hμ : tsupport μ ⊆ closedBall 0 R)
    (hν : tsupport ν ⊆ closedBall 0 R) : tsupport (μ + ν : 𝓢(ℂ, ℂ)) ⊆ closedBall 0 R := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  by_cases h : μ x = 0
  · have : ν x ≠ 0 := fun h' => hx (by simp [add_apply, h, h'])
    exact hν (subset_tsupport _ this)
  · exact hμ (subset_tsupport _ h)

lemma nodeBel_RH_zero (s : ℝ≥0) : nodeBel_RH s 0 = 1 := by
  rw [nodeBel_RH, map_zero, sub_zero, Ring.inverse_one]

/-- From x − M_K B x = y with 2^{s/2}‖K‖ ≤ 1/2, ‖x‖ ≤ 2‖y‖. -/
lemma nodeBel_norm_le_of_eq {K : nodeBel_L1} {x y : nodeBel_H s}
    (hq : 2 ^ ((s : ℝ) / 2) * ‖K‖ ≤ 1 / 2) (h : x - nodeBel_MulH s K (nodeBel_Msym x) = y) :
    ‖x‖ ≤ 2 * ‖y‖ := by
  have e : x = y + nodeBel_MulH s K (nodeBel_Msym x) := by rw [← h]; abel
  have h1 := nodeBel_norm_MulH_Msym (s := s) K x
  have h2 : ‖x‖ ≤ ‖y‖ + 2 ^ ((s : ℝ) / 2) * ‖K‖ * ‖x‖ := by
    nth_rewrite 1 [e]; exact (norm_add_le _ _).trans (add_le_add le_rfl h1)
  nlinarith [norm_nonneg x]

/-! ## Constants and H^s estimates for small μ supported in a disc -/

/-- The constant A with 2^{s/2}‖K_μ‖ ≤ A‖μ‖_{C^m}. -/
def nodeBel_Aq (s : ℝ≥0) (m : ℕ) (R : ℝ) : ℝ := 2 ^ ((s : ℝ) / 2) * nodeBel_decC s m R

/-- The size bound δ₀ on ‖μ‖_{C^m} used for the estimates of this file. -/
def nodeBel_d0 (s : ℝ≥0) (m : ℕ) (R : ℝ) : ℝ := 1 / (2 * (nodeBel_Aq s m R + 1))

/-- The Lipschitz constant of μ ↦ h_μ in H^s. -/
def nodeBel_L0 (s : ℝ≥0) (m : ℕ) (R : ℝ) : ℝ :=
  2 * (nodeBel_ofC s m R + nodeBel_Aq s m R * (2 * nodeBel_ofC s m R * nodeBel_d0 s m R))

lemma nodeBel_Aq_nonneg (s : ℝ≥0) (m : ℕ) (R : ℝ) : 0 ≤ nodeBel_Aq s m R :=
  mul_nonneg (by positivity) (nodeBel_decC_nonneg s m R)

lemma nodeBel_d0_pos (s : ℝ≥0) (m : ℕ) (R : ℝ) : 0 < nodeBel_d0 s m R := by
  have := nodeBel_Aq_nonneg s m R
  unfold nodeBel_d0; positivity

lemma nodeBel_Aq_d0 (s : ℝ≥0) (m : ℕ) (R : ℝ) : nodeBel_Aq s m R * nodeBel_d0 s m R ≤ 1 / 2 := by
  have := nodeBel_Aq_nonneg s m R
  unfold nodeBel_d0
  rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith

lemma nodeBel_L0_nonneg (s : ℝ≥0) (m : ℕ) (R : ℝ) : 0 ≤ nodeBel_L0 s m R := by
  have := nodeBel_Aq_nonneg s m R
  have := nodeBel_ofC_nonneg s m R
  have := (nodeBel_d0_pos s m R).le
  unfold nodeBel_L0; positivity

variable {m : ℕ} {R : ℝ}

lemma nodeBel_q_le (hm : (s : ℝ) + 2 < m) {ρ : 𝓢(ℂ, ℂ)} (hρ : tsupport ρ ⊆ closedBall 0 R) :
    2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s ρ‖ ≤ nodeBel_Aq s m R * nodeBel_Cm m ρ := by
  have := nodeBel_mulK_le_partial hm ρ hρ
  calc 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s ρ‖
      ≤ 2 ^ ((s : ℝ) / 2) * (nodeBel_decC s m R * nodeBel_Cm m ρ) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = nodeBel_Aq s m R * nodeBel_Cm m ρ := by unfold nodeBel_Aq; ring

lemma nodeBel_q_half (hm : (s : ℝ) + 2 < m) {ρ : 𝓢(ℂ, ℂ)} (hρ : tsupport ρ ⊆ closedBall 0 R)
    (hC : nodeBel_Cm m ρ ≤ nodeBel_d0 s m R) :
    2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s ρ‖ ≤ 1 / 2 :=
  (nodeBel_q_le hm hρ).trans ((mul_le_mul_of_nonneg_left hC (nodeBel_Aq_nonneg s m R)).trans
    (nodeBel_Aq_d0 s m R))

lemma nodeBel_q_lt (hm : (s : ℝ) + 2 < m) {ρ : 𝓢(ℂ, ℂ)} (hρ : tsupport ρ ⊆ closedBall 0 R)
    (hC : nodeBel_Cm m ρ ≤ nodeBel_d0 s m R) :
    2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s ρ‖ < 1 := by
  have := nodeBel_q_half hm hρ hC; linarith

lemma nodeBel_hsol_lip (hm : (s : ℝ) + 2 < m) {μ ν : 𝓢(ℂ, ℂ)}
    (hμR : tsupport μ ⊆ closedBall 0 R) (hνR : tsupport ν ⊆ closedBall 0 R)
    (hμ : nodeBel_Cm m μ ≤ nodeBel_d0 s m R) (hν : nodeBel_Cm m ν ≤ nodeBel_d0 s m R) :
    ‖nodeBel_hsol s μ - nodeBel_hsol s ν‖ ≤ nodeBel_L0 s m R * nodeBel_Cm m (μ - ν) := by
  have hd := nodeBel_hsol_sub_le (s := s) (nodeBel_q_lt hm hμR hμ) (nodeBel_q_lt hm hνR hν)
  have hqμ := nodeBel_q_half hm hμR hμ
  have hR' := nodeBel_tsupport_sub hμR hνR
  have hd1 := nodeBel_norm_ofSchwartz_le_Cm hm (μ - ν) hR'
  have hd2 := nodeBel_q_le hm hR'
  have hb := nodeBel_norm_hsol_le hm hνR (nodeBel_q_half hm hνR hν)
  have hO := nodeBel_ofC_nonneg s m R
  have hA := nodeBel_Aq_nonneg s m R
  have hC := nodeBel_Cm_nonneg m (μ - ν)
  have hbn : ‖nodeBel_hsol s ν‖ ≤ 2 * nodeBel_ofC s m R * nodeBel_d0 s m R :=
    hb.trans (mul_le_mul_of_nonneg_left hν (by positivity))
  have h3 : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s (μ - ν)‖ * ‖nodeBel_hsol s ν‖ ≤
      nodeBel_Aq s m R * nodeBel_Cm m (μ - ν) *
        (2 * nodeBel_ofC s m R * nodeBel_d0 s m R) :=
    mul_le_mul hd2 hbn (norm_nonneg _) (mul_nonneg hA hC)
  have h4 : (1 / 2) * ‖nodeBel_hsol s μ - nodeBel_hsol s ν‖ ≤
      (1 - 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖) * ‖nodeBel_hsol s μ - nodeBel_hsol s ν‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have e : nodeBel_L0 s m R * nodeBel_Cm m (μ - ν) =
      2 * (nodeBel_ofC s m R * nodeBel_Cm m (μ - ν) + nodeBel_Aq s m R *
        nodeBel_Cm m (μ - ν) * (2 * nodeBel_ofC s m R * nodeBel_d0 s m R)) := by
    unfold nodeBel_L0; ring
  rw [e]; linarith

/-! ## The derivative of μ ↦ h_μ -/

/-- The candidate derivative of μ ↦ h_μ at μ in the direction ν:
h' = (1 − K_μB)⁻¹(ν + K_ν B h_μ). -/
def nodeBel_hder (s : ℝ≥0) (μ ν : 𝓢(ℂ, ℂ)) : nodeBel_H s :=
  nodeBel_RH s (nodeBel_mulK s μ)
    (nodeBel_ofSchwartz s ν + nodeBel_MulH s (nodeBel_mulK s ν) (nodeBel_Msym (nodeBel_hsol s μ)))

lemma nodeBel_hder_spec {μ : 𝓢(ℂ, ℂ)} (hK : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1)
    (ν : 𝓢(ℂ, ℂ)) :
    nodeBel_hder s μ ν - nodeBel_MulH s (nodeBel_mulK s μ) (nodeBel_Msym (nodeBel_hder s μ ν)) =
      nodeBel_ofSchwartz s ν +
        nodeBel_MulH s (nodeBel_mulK s ν) (nodeBel_Msym (nodeBel_hsol s μ)) :=
  nodeBel_RH_spec_partial hK _

lemma nodeBel_hsol_spec {μ : 𝓢(ℂ, ℂ)} (hK : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1) :
    nodeBel_hsol s μ - nodeBel_MulH s (nodeBel_mulK s μ) (nodeBel_Msym (nodeBel_hsol s μ)) =
      nodeBel_ofSchwartz s μ :=
  nodeBel_RH_spec_partial hK _

lemma nodeBel_hder_zero (ν : 𝓢(ℂ, ℂ)) : nodeBel_hder s 0 ν = nodeBel_ofSchwartz s ν := by
  rw [nodeBel_hder, nodeBel_hsol_zero, map_zero, map_zero, add_zero, nodeBel_mulK_zero,
    nodeBel_RH_zero, one_apply_eq_self]

lemma nodeBel_hder_add (μ ν ν' : 𝓢(ℂ, ℂ)) :
    nodeBel_hder s μ (ν + ν') = nodeBel_hder s μ ν + nodeBel_hder s μ ν' := by
  simp only [nodeBel_hder, nodeBel_ofSchwartz_add, nodeBel_mulK_add, map_add, add_apply]
  abel

lemma nodeBel_hder_smul (c : ℂ) (μ ν : 𝓢(ℂ, ℂ)) :
    nodeBel_hder s μ (c • ν) = c • nodeBel_hder s μ ν := by
  simp only [nodeBel_hder, nodeBel_ofSchwartz_smul, nodeBel_mulK_smul, map_smul, smul_apply]
  rw [← smul_add, map_smul]

lemma nodeBel_hder_norm (hm : (s : ℝ) + 2 < m) {μ ν : 𝓢(ℂ, ℂ)}
    (hμR : tsupport μ ⊆ closedBall 0 R) (hνR : tsupport ν ⊆ closedBall 0 R)
    (hμ : nodeBel_Cm m μ ≤ nodeBel_d0 s m R) :
    ‖nodeBel_hder s μ ν‖ ≤ nodeBel_L0 s m R * nodeBel_Cm m ν := by
  have hqμ := nodeBel_q_half hm hμR hμ
  have h1 := nodeBel_norm_le_of_eq hqμ (nodeBel_hder_spec (by linarith) ν)
  have h2 := nodeBel_norm_MulH_Msym (s := s) (nodeBel_mulK s ν) (nodeBel_hsol s μ)
  have h3 := nodeBel_norm_ofSchwartz_le_Cm hm ν hνR
  have h4 := nodeBel_q_le hm hνR (s := s)
  have hb := (nodeBel_norm_hsol_le hm hμR hqμ).trans
    (mul_le_mul_of_nonneg_left hμ (by have := nodeBel_ofC_nonneg s m R; positivity))
  have hA := nodeBel_Aq_nonneg s m R
  have hC := nodeBel_Cm_nonneg m ν
  have h5 : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s ν‖ * ‖nodeBel_hsol s μ‖ ≤
      nodeBel_Aq s m R * nodeBel_Cm m ν * (2 * nodeBel_ofC s m R * nodeBel_d0 s m R) :=
    mul_le_mul h4 hb (norm_nonneg _) (mul_nonneg hA hC)
  have h6 := norm_add_le (nodeBel_ofSchwartz s ν)
    (nodeBel_MulH s (nodeBel_mulK s ν) (nodeBel_Msym (nodeBel_hsol s μ)))
  have e : nodeBel_L0 s m R * nodeBel_Cm m ν =
      2 * (nodeBel_ofC s m R * nodeBel_Cm m ν + nodeBel_Aq s m R *
        nodeBel_Cm m ν * (2 * nodeBel_ofC s m R * nodeBel_d0 s m R)) := by
    unfold nodeBel_L0; ring
  rw [e]; linarith

lemma nodeBel_norm_MulH_Msym_le (hm : (s : ℝ) + 2 < m) {ν : 𝓢(ℂ, ℂ)}
    (hνR : tsupport ν ⊆ closedBall 0 R) (x : nodeBel_H s) :
    ‖nodeBel_MulH s (nodeBel_mulK s ν) (nodeBel_Msym x)‖ ≤
      nodeBel_Aq s m R * nodeBel_Cm m ν * ‖x‖ :=
  (nodeBel_norm_MulH_Msym _ x).trans
    (mul_le_mul_of_nonneg_right (nodeBel_q_le hm hνR) (norm_nonneg _))

/-- **Quadratic remainder for μ ↦ h_μ**: ‖h_{μ+ν} − h_μ − h'_μ(ν)‖ ≤ 2A·L₀‖ν‖²_{C^m}. -/
theorem nodeBel_hder_remainder (hm : (s : ℝ) + 2 < m) {μ ν : 𝓢(ℂ, ℂ)}
    (hμR : tsupport μ ⊆ closedBall 0 R) (hνR : tsupport ν ⊆ closedBall 0 R)
    (hμ : nodeBel_Cm m μ ≤ nodeBel_d0 s m R) (hμν : nodeBel_Cm m (μ + ν) ≤ nodeBel_d0 s m R) :
    ‖nodeBel_hsol s (μ + ν) - nodeBel_hsol s μ - nodeBel_hder s μ ν‖ ≤
      2 * nodeBel_Aq s m R * nodeBel_L0 s m R * nodeBel_Cm m ν ^ 2 := by
  have hR2 := nodeBel_tsupport_add hμR hνR
  set a := nodeBel_hsol s (μ + ν)
  set b := nodeBel_hsol s μ
  set h' := nodeBel_hder s μ ν
  set T : nodeBel_H s → nodeBel_H s := fun x => nodeBel_MulH s (nodeBel_mulK s μ) (nodeBel_Msym x)
  set N : nodeBel_H s → nodeBel_H s := fun x => nodeBel_MulH s (nodeBel_mulK s ν) (nodeBel_Msym x)
  have ea : a - T a - N a = nodeBel_ofSchwartz s μ + nodeBel_ofSchwartz s ν := by
    have := nodeBel_hsol_spec (nodeBel_q_lt hm hR2 hμν)
    rw [nodeBel_mulK_add, map_add, add_apply, nodeBel_ofSchwartz_add] at this
    rw [← this]; simp only [T, N]; abel
  have eb : b - T b = nodeBel_ofSchwartz s μ := nodeBel_hsol_spec (nodeBel_q_lt hm hμR hμ)
  have eh : h' - T h' = nodeBel_ofSchwartz s ν + N b :=
    nodeBel_hder_spec (nodeBel_q_lt hm hμR hμ) ν
  have er : (a - b - h') - T (a - b - h') = N (a - b) := by
    have hT : T (a - b - h') = T a - T b - T h' := by simp only [T, map_sub]
    have hN : N (a - b) = N a - N b := by simp only [N, map_sub]
    rw [hT, hN]
    have : (a - b - h') - (T a - T b - T h') =
        (a - T a - N a) - (b - T b) - (h' - T h') + N a := by abel
    rw [this, ea, eb, eh]; abel
  have h1 := nodeBel_norm_le_of_eq (nodeBel_q_half hm hμR hμ) er
  have h2 := nodeBel_norm_MulH_Msym_le hm hνR (s := s) (a - b)
  have h3 := nodeBel_hsol_lip hm hR2 hμR hμν hμ (s := s)
  rw [add_sub_cancel_left] at h3
  have hA := nodeBel_Aq_nonneg s m R
  have hC := nodeBel_Cm_nonneg m ν
  have h4 : nodeBel_Aq s m R * nodeBel_Cm m ν * ‖a - b‖ ≤
      nodeBel_Aq s m R * nodeBel_Cm m ν * (nodeBel_L0 s m R * nodeBel_Cm m ν) :=
    mul_le_mul_of_nonneg_left h3 (mul_nonneg hA hC)
  have e : 2 * nodeBel_Aq s m R * nodeBel_L0 s m R * nodeBel_Cm m ν ^ 2 =
      2 * (nodeBel_Aq s m R * nodeBel_Cm m ν * (nodeBel_L0 s m R * nodeBel_Cm m ν)) := by ring
  rw [e]
  exact h1.trans (by simp only [N] at h2 ⊢; linarith)

/-- **Continuity of the derivative**: ‖h'_μ(ν) − h'_{μ'}(ν)‖ ≤ 4A·L₀‖μ − μ'‖_{C^m}‖ν‖_{C^m}. -/
theorem nodeBel_hder_sub_le (hm : (s : ℝ) + 2 < m) {μ μ' ν : 𝓢(ℂ, ℂ)}
    (hμR : tsupport μ ⊆ closedBall 0 R) (hμ'R : tsupport μ' ⊆ closedBall 0 R)
    (hνR : tsupport ν ⊆ closedBall 0 R)
    (hμ : nodeBel_Cm m μ ≤ nodeBel_d0 s m R) (hμ' : nodeBel_Cm m μ' ≤ nodeBel_d0 s m R) :
    ‖nodeBel_hder s μ ν - nodeBel_hder s μ' ν‖ ≤
      4 * nodeBel_Aq s m R * nodeBel_L0 s m R * nodeBel_Cm m (μ - μ') * nodeBel_Cm m ν := by
  set h1' := nodeBel_hder s μ ν
  set h2' := nodeBel_hder s μ' ν
  set T : nodeBel_L1 → nodeBel_H s → nodeBel_H s :=
    fun K x => nodeBel_MulH s K (nodeBel_Msym x)
  have e1 : h1' - T (nodeBel_mulK s μ) h1' =
      nodeBel_ofSchwartz s ν + T (nodeBel_mulK s ν) (nodeBel_hsol s μ) :=
    nodeBel_hder_spec (nodeBel_q_lt hm hμR hμ) ν
  have e2 : h2' - T (nodeBel_mulK s μ') h2' =
      nodeBel_ofSchwartz s ν + T (nodeBel_mulK s ν) (nodeBel_hsol s μ') :=
    nodeBel_hder_spec (nodeBel_q_lt hm hμ'R hμ') ν
  have ed : (h1' - h2') - T (nodeBel_mulK s μ) (h1' - h2') =
      T (nodeBel_mulK s (μ - μ')) h2' +
        T (nodeBel_mulK s ν) (nodeBel_hsol s μ - nodeBel_hsol s μ') := by
    have hT1 : T (nodeBel_mulK s μ) (h1' - h2') =
        T (nodeBel_mulK s μ) h1' - T (nodeBel_mulK s μ) h2' := by simp only [T, map_sub]
    have hT2 : T (nodeBel_mulK s (μ - μ')) h2' =
        T (nodeBel_mulK s μ) h2' - T (nodeBel_mulK s μ') h2' := by
      simp only [T, nodeBel_mulK_sub, map_sub, sub_apply]
    have hT3 : T (nodeBel_mulK s ν) (nodeBel_hsol s μ - nodeBel_hsol s μ') =
        T (nodeBel_mulK s ν) (nodeBel_hsol s μ) - T (nodeBel_mulK s ν) (nodeBel_hsol s μ') := by
      simp only [T, map_sub]
    rw [hT1, hT2, hT3]
    have : (h1' - h2') - (T (nodeBel_mulK s μ) h1' - T (nodeBel_mulK s μ) h2') =
        (h1' - T (nodeBel_mulK s μ) h1') - (h2' - T (nodeBel_mulK s μ') h2') +
          (T (nodeBel_mulK s μ) h2' - T (nodeBel_mulK s μ') h2') := by abel
    rw [this, e1, e2]; abel
  have hR' := nodeBel_tsupport_sub hμR hμ'R
  have k1 := nodeBel_norm_le_of_eq (nodeBel_q_half hm hμR hμ) ed
  have k2 := nodeBel_norm_MulH_Msym_le hm hR' (s := s) h2'
  have k3 := nodeBel_norm_MulH_Msym_le hm hνR (s := s)
    (nodeBel_hsol s μ - nodeBel_hsol s μ')
  have k4 := nodeBel_hder_norm hm hμ'R hνR hμ' (s := s)
  have k5 := nodeBel_hsol_lip hm hμR hμ'R hμ hμ' (s := s)
  have hA := nodeBel_Aq_nonneg s m R
  have hC1 := nodeBel_Cm_nonneg m (μ - μ')
  have hC2 := nodeBel_Cm_nonneg m ν
  have k6 : nodeBel_Aq s m R * nodeBel_Cm m (μ - μ') * ‖h2'‖ ≤
      nodeBel_Aq s m R * nodeBel_Cm m (μ - μ') * (nodeBel_L0 s m R * nodeBel_Cm m ν) :=
    mul_le_mul_of_nonneg_left k4 (mul_nonneg hA hC1)
  have k7 : nodeBel_Aq s m R * nodeBel_Cm m ν * ‖nodeBel_hsol s μ - nodeBel_hsol s μ'‖ ≤
      nodeBel_Aq s m R * nodeBel_Cm m ν * (nodeBel_L0 s m R * nodeBel_Cm m (μ - μ')) :=
    mul_le_mul_of_nonneg_left k5 (mul_nonneg hA hC2)
  have k8 := norm_add_le (T (nodeBel_mulK s (μ - μ')) h2')
    (T (nodeBel_mulK s ν) (nodeBel_hsol s μ - nodeBel_hsol s μ'))
  simp only [T] at k1 k8
  have e : 4 * nodeBel_Aq s m R * nodeBel_L0 s m R * nodeBel_Cm m (μ - μ') * nodeBel_Cm m ν =
      2 * (nodeBel_Aq s m R * nodeBel_Cm m (μ - μ') * (nodeBel_L0 s m R * nodeBel_Cm m ν) +
        nodeBel_Aq s m R * nodeBel_Cm m ν * (nodeBel_L0 s m R * nodeBel_Cm m (μ - μ'))) := by
    ring
  rw [e]; linarith

/-! ## Representatives -/

lemma nodeBel_continuous_rep (hs : 1 < (s : ℝ)) (G : nodeBel_H s) :
    Continuous (nodeBel_rep s G) := by
  have hs0 : ((0 : ℕ) : ℝ) + 1 < s := by simpa using hs
  exact (nodeBel_sobolev_partial hs0 G).1.continuous

/-- The representative of μ ∈ H^s is μ itself. -/
lemma nodeBel_rep_ofSchwartz (hs : 1 < (s : ℝ)) (ν : 𝓢(ℂ, ℂ)) :
    nodeBel_rep s (nodeBel_ofSchwartz s ν) = ν := by
  have h1 := nodeBel_real_ae_rep hs (nodeBel_ofSchwartz s ν)
  rw [nodeBel_real_ofSchwartz] at h1
  exact (Continuous.ae_eq_iff_eq volume (nodeBel_continuous_rep hs _) ν.continuous).1
    (h1.symm.trans (SchwartzMap.coeFn_toLp ν 2 volume))

/-- Support of the representative of a solution of x − μBx = ν + ρBy. -/
lemma nodeBel_support_rep_sol (hs : 1 < (s : ℝ)) {x y : nodeBel_H s} {μ ν ρ : 𝓢(ℂ, ℂ)}
    (h : x - nodeBel_MulH s (nodeBel_mulK s μ) (nodeBel_Msym x) =
      nodeBel_ofSchwartz s ν + nodeBel_MulH s (nodeBel_mulK s ρ) (nodeBel_Msym y))
    {F : Set ℂ} (hF : IsClosed F) (hμF : tsupport μ ⊆ F) (hνF : tsupport ν ⊆ F)
    (hρF : tsupport ρ ⊆ F) : support (nodeBel_rep s x) ⊆ F := by
  have e := congrArg (nodeBel_real s) h
  rw [map_sub, map_add, nodeBel_real_MulH_partial, nodeBel_real_MulH_partial,
    ← nodeBel_real_B_partial, ← nodeBel_real_B_partial, nodeBel_real_ofSchwartz] at e
  have h0 := Filter.EventuallyEq.of_eq (l := ae (volume : Measure ℂ))
    (congrArg (fun F : nodeBel_L2 => (F : ℂ → ℂ)) e)
  have hμ2 : (nodeBel_schwL μ : ℂ → ℂ) =ᵐ[volume] μ := SchwartzMap.coeFn_toLp _ _ _
  have hρ2 : (nodeBel_schwL ρ : ℂ → ℂ) =ᵐ[volume] ρ := SchwartzMap.coeFn_toLp _ _ _
  intro z hz
  by_contra hzF
  refine hz (nodeBel_eqOn_zero (nodeBel_continuous_rep hs x) hF.isOpen_compl ?_ z hzF)
  filter_upwards [h0, Lp.coeFn_sub (nodeBel_real s x)
      (nodeBel_M (nodeBel_schwL μ) (nodeBel_B (nodeBel_real s x))),
    Lp.coeFn_add (ν.toLp 2 volume) (nodeBel_M (nodeBel_schwL ρ) (nodeBel_B (nodeBel_real s y))),
    nodeBel_M_ae (nodeBel_schwL μ) (nodeBel_B (nodeBel_real s x)),
    nodeBel_M_ae (nodeBel_schwL ρ) (nodeBel_B (nodeBel_real s y)), hμ2, hρ2,
    SchwartzMap.coeFn_toLp ν 2 volume, nodeBel_real_ae_rep hs x]
    with w e0 e1 e2 e3 e4 e5 e6 e7 e8 hw
  have hμw : μ w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (hμF h)
  have hνw : ν w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (hνF h)
  have hρw : ρ w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (hρF h)
  rw [e1, e2, Pi.sub_apply, Pi.add_apply, e3, e4, e5, e6, e7, hμw, hνw, hρw] at e0
  rw [← e8]
  simpa using e0

lemma nodeBel_hasCompactSupport_of_support {f : ℂ → ℂ} (hf : support f ⊆ closedBall 0 R) :
    HasCompactSupport f :=
  IsCompact.of_isClosed_subset (isCompact_closedBall 0 R) (isClosed_tsupport f)
    (closure_minimal hf isClosed_closedBall)

lemma nodeBel_cauchyT_sub' {f g : ℂ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) (z : ℂ) :
    cauchyT nodeBel_Jc f z - cauchyT nodeBel_Jc g z =
      cauchyT nodeBel_Jc (fun x => f x - g x) z := by
  rw [nodeBel_cauchyT_apply, nodeBel_cauchyT_apply, nodeBel_cauchyT_apply,
    ← integral_sub (nodeBel_integrable_cauchy hf hfc z) (nodeBel_integrable_cauchy hg hgc z)]
  congr 1; ext t; ring

lemma nodeBel_cauchyT_add' {f g : ℂ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) (z : ℂ) :
    cauchyT nodeBel_Jc f z + cauchyT nodeBel_Jc g z =
      cauchyT nodeBel_Jc (fun x => f x + g x) z := by
  rw [nodeBel_cauchyT_apply, nodeBel_cauchyT_apply, nodeBel_cauchyT_apply,
    ← integral_add (nodeBel_integrable_cauchy hf hfc z) (nodeBel_integrable_cauchy hg hgc z)]
  congr 1; ext t; ring

lemma nodeBel_cauchyT_smul' (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    cauchyT nodeBel_Jc (fun x => c * f x) z = c * cauchyT nodeBel_Jc f z := by
  rw [nodeBel_cauchyT_apply, nodeBel_cauchyT_apply, ← integral_const_mul]
  congr 1; ext t; ring

/-! ## The derivative of μ ↦ ψ_μ − z -/

/-- The candidate derivative of μ ↦ ψ_μ − z at μ in the direction ν: C applied to the
representative of h'_μ(ν). -/
def nodeBel_psiD (s : ℝ≥0) (μ ν : 𝓢(ℂ, ℂ)) (z : ℂ) : ℂ :=
  cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hder s μ ν)) z

/-- **The derivative at μ = 0 is ν ↦ Cν.** -/
theorem nodeBel_psiD_zero (hs : 1 < (s : ℝ)) (ν : 𝓢(ℂ, ℂ)) :
    nodeBel_psiD s 0 ν = cauchyT nodeBel_Jc ν := by
  funext z
  rw [nodeBel_psiD, nodeBel_hder_zero, nodeBel_rep_ofSchwartz hs]

lemma nodeBel_support_rep_hder (hs : 1 < (s : ℝ)) (hm : (s : ℝ) + 2 < m) {μ ν : 𝓢(ℂ, ℂ)}
    (hμR : tsupport μ ⊆ closedBall 0 R) (hνR : tsupport ν ⊆ closedBall 0 R)
    (hμ : nodeBel_Cm m μ ≤ nodeBel_d0 s m R) :
    support (nodeBel_rep s (nodeBel_hder s μ ν)) ⊆ closedBall 0 R :=
  nodeBel_support_rep_sol hs (nodeBel_hder_spec (nodeBel_q_lt hm hμR hμ) ν)
    isClosed_closedBall hμR hνR hνR

lemma nodeBel_support_rep_hsol (hs : 1 < (s : ℝ)) (hm : (s : ℝ) + 2 < m) {μ : 𝓢(ℂ, ℂ)}
    (hμR : tsupport μ ⊆ closedBall 0 R) (hμ : nodeBel_Cm m μ ≤ nodeBel_d0 s m R) :
    support (nodeBel_rep s (nodeBel_hsol s μ)) ⊆ closedBall 0 R := by
  have e := nodeBel_hsol_spec (nodeBel_q_lt hm hμR hμ)
  have e' : nodeBel_hsol s μ - nodeBel_MulH s (nodeBel_mulK s μ)
      (nodeBel_Msym (nodeBel_hsol s μ)) = nodeBel_ofSchwartz s μ +
        nodeBel_MulH s (nodeBel_mulK s 0) (nodeBel_Msym (nodeBel_hsol s μ)) := by
    rw [nodeBel_mulK_zero, map_zero, zero_apply, add_zero, e]
  exact nodeBel_support_rep_sol hs e' isClosed_closedBall hμR hμR (nodeBel_tsupport_zero R)

/-- **ψ_μ − z is C¹ in μ for the C^m norm** (s > 2, m > s + 2, supports in a given disc).
There are δ > 0 and C such that, for μ, μ', ν supported in the disc with C^m norms below δ,
the map D_μ = `nodeBel_psiD s μ` satisfies
* |ψ_{μ+ν} − ψ_μ − D_μ ν| ≤ C‖ν‖²_{C^m} on ℂ (differentiability),
* |D_μ ν| ≤ C‖ν‖_{C^m} on ℂ (boundedness),
* |D_μ ν − D_{μ'} ν| ≤ C‖μ − μ'‖_{C^m}‖ν‖_{C^m} on ℂ (continuity of the derivative). -/
theorem nodeBel_psi_C1_partial (hs : 2 < (s : ℝ)) (hm : (s : ℝ) + 2 < m) (R : ℝ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ μ μ' ν : 𝓢(ℂ, ℂ), tsupport μ ⊆ closedBall 0 R →
      tsupport μ' ⊆ closedBall 0 R → tsupport ν ⊆ closedBall 0 R →
      nodeBel_Cm m μ < δ → nodeBel_Cm m μ' < δ → nodeBel_Cm m ν < δ →
      (∀ z, ‖nodeBel_psi s (μ + ν) z - nodeBel_psi s μ z - nodeBel_psiD s μ ν z‖ ≤
        C * nodeBel_Cm m ν ^ 2) ∧
      (∀ z, ‖nodeBel_psiD s μ ν z‖ ≤ C * nodeBel_Cm m ν) ∧
      (∀ z, ‖nodeBel_psiD s μ ν z - nodeBel_psiD s μ' ν z‖ ≤
        C * nodeBel_Cm m (μ - μ') * nodeBel_Cm m ν) := by
  have hs1 : 1 < (s : ℝ) := by linarith
  set A := nodeBel_Aq s m R
  set L0 := nodeBel_L0 s m R
  set S := nodeBel_sobC s 0 * nodeBel_KR R
  have hA := nodeBel_Aq_nonneg s m R
  have hL := nodeBel_L0_nonneg s m R
  have hS : 0 ≤ S := mul_nonneg (nodeBel_sobC_nonneg s 0) (nodeBel_KR_nonneg R)
  have hd := nodeBel_d0_pos s m R
  refine ⟨nodeBel_d0 s m R / 2, by positivity, S * L0 * (1 + 4 * A), by positivity,
    fun μ μ' ν hμR hμ'R hνR hμ hμ' hν => ?_⟩
  have hμ1 : nodeBel_Cm m μ ≤ nodeBel_d0 s m R := by linarith
  have hμ'1 : nodeBel_Cm m μ' ≤ nodeBel_d0 s m R := by linarith
  have hν1 : nodeBel_Cm m ν ≤ nodeBel_d0 s m R := by linarith
  have hμν : nodeBel_Cm m (μ + ν) ≤ nodeBel_d0 s m R := by
    have := nodeBel_Cm_add m μ ν; linarith
  have hR2 := nodeBel_tsupport_add hμR hνR
  have hCν := nodeBel_Cm_nonneg m ν
  have hCμ := nodeBel_Cm_nonneg m (μ - μ')
  -- the representatives involved
  have cont : ∀ G : nodeBel_H s, Continuous (nodeBel_rep s G) := nodeBel_continuous_rep hs1
  have sa := nodeBel_support_rep_hsol hs1 hm hR2 hμν
  have sb := nodeBel_support_rep_hsol hs1 hm hμR hμ1
  have sh := nodeBel_support_rep_hder hs1 hm hμR hνR hμ1
  have sh' := nodeBel_support_rep_hder hs1 hm hμ'R hνR hμ'1
  have ka := nodeBel_hasCompactSupport_of_support sa
  have kb := nodeBel_hasCompactSupport_of_support sb
  have kh := nodeBel_hasCompactSupport_of_support sh
  have kh' := nodeBel_hasCompactSupport_of_support sh'
  have hsupp3 : ∀ {f g k : ℂ → ℂ}, support f ⊆ closedBall 0 R → support g ⊆ closedBall 0 R →
      support k ⊆ closedBall 0 R → support (fun x => f x - g x - k x) ⊆ closedBall 0 R := by
    intro f g k hf hg hk x hx
    by_contra h
    exact hx (by simp [notMem_support.1 fun h' => h (hf h'), notMem_support.1 fun h' => h (hg h'),
      notMem_support.1 fun h' => h (hk h')])
  have hsupp2 : ∀ {f g : ℂ → ℂ}, support f ⊆ closedBall 0 R → support g ⊆ closedBall 0 R →
      support (fun x => f x - g x) ⊆ closedBall 0 R := by
    intro f g hf hg x hx
    by_contra h
    exact hx (by simp [notMem_support.1 fun h' => h (hf h'), notMem_support.1 fun h' => h (hg h')])
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩
  · -- the remainder
    have e : nodeBel_psi s (μ + ν) z - nodeBel_psi s μ z - nodeBel_psiD s μ ν z =
        cauchyT nodeBel_Jc (fun x => nodeBel_rep s (nodeBel_hsol s (μ + ν)) x -
          nodeBel_rep s (nodeBel_hsol s μ) x - nodeBel_rep s (nodeBel_hder s μ ν) x) z := by
      have e1 := nodeBel_cauchyT_sub' (cont _) ka (cont _) kb z
      have k2 : HasCompactSupport fun x => nodeBel_rep s (nodeBel_hsol s (μ + ν)) x -
          nodeBel_rep s (nodeBel_hsol s μ) x :=
        nodeBel_hasCompactSupport_of_support (hsupp2 sa sb)
      have e2 := nodeBel_cauchyT_sub' (f := fun x => nodeBel_rep s (nodeBel_hsol s (μ + ν)) x -
          nodeBel_rep s (nodeBel_hsol s μ) x) ((cont _).sub (cont _)) k2 (cont _) kh z
      simp only [nodeBel_psi, nodeBel_psiD]
      rw [← e2, ← e1]; ring
    rw [e]
    refine (nodeBel_norm_cauchyT_le (M := nodeBel_sobC s 0 * ‖nodeBel_hsol s (μ + ν) -
      nodeBel_hsol s μ - nodeBel_hder s μ ν‖) (hsupp3 sa sb sh) (fun x => ?_) z).trans ?_
    · rw [← nodeBel_rep_sub hs1, ← nodeBel_rep_sub hs1]
      exact nodeBel_norm_rep_le hs1 _ x
    · have hr := nodeBel_hder_remainder hm hμR hνR hμ1 hμν (s := s)
      have h1 : nodeBel_sobC s 0 * ‖nodeBel_hsol s (μ + ν) - nodeBel_hsol s μ -
          nodeBel_hder s μ ν‖ * nodeBel_KR R ≤ S * (2 * A * L0 * nodeBel_Cm m ν ^ 2) := by
        calc _ = S * ‖nodeBel_hsol s (μ + ν) - nodeBel_hsol s μ - nodeBel_hder s μ ν‖ := by
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hr hS
      refine h1.trans ?_
      have : 0 ≤ S * L0 * nodeBel_Cm m ν ^ 2 := by positivity
      nlinarith
  · -- the bound
    refine (nodeBel_norm_cauchyT_le sh (fun x => nodeBel_norm_rep_le hs1 _ x) z).trans ?_
    have hn := nodeBel_hder_norm hm hμR hνR hμ1 (s := s)
    calc nodeBel_sobC s 0 * ‖nodeBel_hder s μ ν‖ * nodeBel_KR R
        = S * ‖nodeBel_hder s μ ν‖ := by ring
      _ ≤ S * (L0 * nodeBel_Cm m ν) := mul_le_mul_of_nonneg_left hn hS
      _ ≤ S * L0 * (1 + 4 * A) * nodeBel_Cm m ν := by
          have : 0 ≤ S * L0 * nodeBel_Cm m ν := by positivity
          nlinarith
  · -- continuity of the derivative
    rw [nodeBel_psiD, nodeBel_psiD, nodeBel_cauchyT_sub' (cont _) kh (cont _) kh' z]
    refine (nodeBel_norm_cauchyT_le (M := nodeBel_sobC s 0 * ‖nodeBel_hder s μ ν -
      nodeBel_hder s μ' ν‖) (hsupp2 sh sh') (fun x => ?_) z).trans ?_
    · rw [← nodeBel_rep_sub hs1]; exact nodeBel_norm_rep_le hs1 _ x
    · have hn := nodeBel_hder_sub_le hm hμR hμ'R hνR hμ1 hμ'1 (s := s)
      calc nodeBel_sobC s 0 * ‖nodeBel_hder s μ ν - nodeBel_hder s μ' ν‖ * nodeBel_KR R
          = S * ‖nodeBel_hder s μ ν - nodeBel_hder s μ' ν‖ := by ring
        _ ≤ S * (4 * A * L0 * nodeBel_Cm m (μ - μ') * nodeBel_Cm m ν) :=
            mul_le_mul_of_nonneg_left hn hS
        _ ≤ S * L0 * (1 + 4 * A) * nodeBel_Cm m (μ - μ') * nodeBel_Cm m ν := by
            have : 0 ≤ S * L0 * nodeBel_Cm m (μ - μ') * nodeBel_Cm m ν := by positivity
            nlinarith

/-- D_μ is additive in ν. -/
theorem nodeBel_psiD_add (hs : 1 < (s : ℝ)) (hm : (s : ℝ) + 2 < m) {μ ν ν' : 𝓢(ℂ, ℂ)}
    (hμR : tsupport μ ⊆ closedBall 0 R) (hνR : tsupport ν ⊆ closedBall 0 R)
    (hν'R : tsupport ν' ⊆ closedBall 0 R) (hμ : nodeBel_Cm m μ ≤ nodeBel_d0 s m R) (z : ℂ) :
    nodeBel_psiD s μ (ν + ν') z = nodeBel_psiD s μ ν z + nodeBel_psiD s μ ν' z := by
  have k1 := nodeBel_hasCompactSupport_of_support (nodeBel_support_rep_hder hs hm hμR hνR hμ)
  have k2 := nodeBel_hasCompactSupport_of_support (nodeBel_support_rep_hder hs hm hμR hν'R hμ)
  rw [nodeBel_psiD, nodeBel_psiD, nodeBel_psiD,
    nodeBel_cauchyT_add' (nodeBel_continuous_rep hs _) k1 (nodeBel_continuous_rep hs _) k2]
  congr 1; funext x; rw [nodeBel_hder_add, nodeBel_rep_add hs]

/-- D_μ is ℂ-homogeneous in ν. -/
theorem nodeBel_psiD_smul (c : ℂ) (μ ν : 𝓢(ℂ, ℂ)) (z : ℂ) :
    nodeBel_psiD s μ (c • ν) z = c * nodeBel_psiD s μ ν z := by
  rw [nodeBel_psiD, nodeBel_psiD, ← nodeBel_cauchyT_smul']
  congr 1; funext x; rw [nodeBel_hder_smul, nodeBel_rep_smul]

/-- The hypotheses of `nodeBel_psi_C1_partial` are met: s = 3, m = 6, and for every δ > 0 there
is a nonzero μ supported in the disc of radius 2 with ‖μ‖_{C^6} < δ. -/
lemma nodeBel_psi_C1_witness :
    2 < ((3 : ℝ≥0) : ℝ) ∧ ((3 : ℝ≥0) : ℝ) + 2 < ((6 : ℕ) : ℝ) ∧
      ∀ δ > 0, ∃ μ : 𝓢(ℂ, ℂ), μ ≠ 0 ∧ tsupport μ ⊆ closedBall 0 2 ∧ nodeBel_Cm 6 μ < δ :=
  nodeBel_psi_lip_witness

end GWMemoir
