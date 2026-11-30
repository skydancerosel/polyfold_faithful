import GWMemoir.NodeBelPsiB

/-!
# The normalized ψ is a homeomorphism of ℂ with ∞ ↦ ∞

Let s > 2 and m > s + 2, and let ψ_μ = z + C h̃_μ (`nodeBel_psi`) for μ supported in a given
disc.

* `nodeBel_norm_fderiv_cauchyT_le`: |D(C h̃_μ)| ≤ S₁·K_R·‖h_μ‖_{H^s} on all of ℂ.
* `nodeBel_psi_homeo_partial`: for ‖μ‖_{C^m} small, C h̃_μ is 1/2-Lipschitz. So ψ_μ is a C¹
  map with ‖Dψ_μ − 1‖ ≤ 1/2, ψ_μ − z is bounded, and ψ_μ is a homeomorphism of ℂ whose
  inverse is differentiable with invertible derivative. It extends to a homeomorphism of the
  one-point compactification ℂ ∪ {∞} with ∞ ↦ ∞.
* `nodeBel_psi_homeo_witness`: a nonzero μ meets all hypotheses.

Together with `nodeBel_psi_beltrami_partial` (∂̄ψ_μ = μ ∂ψ_μ), this gives the normalized
solution of the Beltrami equation for small smooth compactly supported μ.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Complex Function Metric
open scoped FourierTransform SchwartzMap Real NNReal ContDiff Convolution

noncomputable section

namespace GWMemoir

variable {s : ℝ≥0}

/-- The normalized solution ψ_μ(z) = z + C h̃_μ(z). -/
def nodeBel_psi (s : ℝ≥0) (μ : 𝓢(ℂ, ℂ)) (z : ℂ) : ℂ :=
  z + cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hsol s μ)) z

lemma nodeBel_norm_fderiv_rep_le (hs : 2 < (s : ℝ)) (G : nodeBel_H s) (x : ℂ) :
    ‖fderiv ℝ (nodeBel_rep s G) x‖ ≤ nodeBel_sobC s 1 * ‖G‖ := by
  have hs1 : ((1 : ℕ) : ℝ) + 1 < s := by push_cast; linarith
  have := (nodeBel_sobolev_partial hs1 G).2.2 1 le_rfl x
  rwa [norm_iteratedFDeriv_one] at this

/-- The derivative of C h̃_μ is bounded by S₁·K_R·‖h_μ‖_{H^s}. -/
lemma nodeBel_norm_fderiv_cauchyT_le (hs : 2 < (s : ℝ)) {R : ℝ} {μ : 𝓢(ℂ, ℂ)}
    (hμR : tsupport μ ⊆ closedBall 0 R) (hK : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1)
    (z : ℂ) :
    ‖fderiv ℝ (cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hsol s μ))) z‖ ≤
      nodeBel_sobC s 1 * ‖nodeBel_hsol s μ‖ * nodeBel_KR R := by
  obtain ⟨hC, -, hsupp, hc, -⟩ :=
    nodeBel_psi_partial hs (nodeBel_hasCompactSupport_of_tsupport hμR) hK
  set r := nodeBel_rep s (nodeBel_hsol s μ)
  have hrR : tsupport r ⊆ closedBall 0 R :=
    closure_minimal (hsupp.trans hμR) isClosed_closedBall
  have h0 : 0 ≤ nodeBel_sobC s 1 * ‖nodeBel_hsol s μ‖ * nodeBel_KR R :=
    mul_nonneg (mul_nonneg (nodeBel_sobC_nonneg s 1) (norm_nonneg _)) (nodeBel_KR_nonneg R)
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun v => ?_
  rw [nodeBel_fderiv_cauchyT hC hc]
  have hb : ∀ x, ‖fderiv ℝ r x v‖ ≤ nodeBel_sobC s 1 * ‖nodeBel_hsol s μ‖ * ‖v‖ := fun x =>
    ((fderiv ℝ r x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (nodeBel_norm_fderiv_rep_le hs _ x) (norm_nonneg _))
  refine (nodeBel_norm_cauchyT_le ((nodeBel_support_fderiv_apply_subset v).trans hrR) hb
    z).trans (le_of_eq ?_)
  ring

lemma nodeBel_contDiff_cauchyT_one {r : ℂ → ℂ} (hC : ContDiff ℝ 1 r) (hc : HasCompactSupport r) :
    ContDiff ℝ 1 (cauchyT nodeBel_Jc r) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z => (hasFDerivAt_cauchyT hC hc z).differentiableAt, ?_⟩
  have e : fderiv ℝ (cauchyT nodeBel_Jc r) =
      cauchyKer ⋆[(cmulL nodeBel_Jc).precompR ℂ, volume] fderiv ℝ r :=
    funext fun z => (hasFDerivAt_cauchyT hC hc z).fderiv
  rw [e]
  exact (HasCompactSupport.fderiv (𝕜 := ℝ) hc).continuous_convolution_right _
    locallyIntegrable_cauchyKer (hC.continuous_fderiv one_ne_zero)

/-- ‖h_μ‖_{H^s} ≤ 2C‖μ‖_{C^m} when 2^{s/2}‖K_μ‖ ≤ 1/2. -/
lemma nodeBel_norm_hsol_le {m : ℕ} (hm : (s : ℝ) + 2 < m) {R : ℝ} {μ : 𝓢(ℂ, ℂ)}
    (hμR : tsupport μ ⊆ closedBall 0 R) (hq : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ ≤ 1 / 2) :
    ‖nodeBel_hsol s μ‖ ≤ 2 * nodeBel_ofC s m R * nodeBel_Cm m μ := by
  have h0 : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s (0 : 𝓢(ℂ, ℂ))‖ < 1 := by
    rw [nodeBel_mulK_zero, norm_zero, mul_zero]; exact one_pos
  have hb := nodeBel_hsol_sub_le (s := s) (μ := μ) (ν := 0) (by linarith) h0
  rw [nodeBel_hsol_zero, sub_zero, sub_zero, norm_zero, mul_zero, add_zero] at hb
  have hO := nodeBel_norm_ofSchwartz_le_Cm hm μ hμR
  nlinarith [norm_nonneg (nodeBel_hsol s μ)]

/-- **ψ_μ is a homeomorphism of ℂ with differentiable inverse, and of S² = ℂ ∪ {∞} with
∞ ↦ ∞** (s > 2, m > s + 2, μ supported in a given disc and small in C^m). There is δ > 0
such that for ‖μ‖_{C^m} < δ:
* the smallness condition holds with 2^{s/2}‖K_μ‖ ≤ 1/2;
* ψ_μ is C¹ with ‖Dψ_μ − 1‖ ≤ 1/2 everywhere, and ψ_μ − z is bounded;
* ψ_μ is a homeomorphism of ℂ whose inverse is differentiable with invertible derivative;
* it extends to a homeomorphism of the one-point compactification with ∞ ↦ ∞.

The proof shows that C h̃_μ is 1/2-Lipschitz, so that ψ_μ is a Lipschitz perturbation of the
identity. -/
theorem nodeBel_psi_homeo_partial (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m) (R : ℝ) :
    ∃ δ > 0, ∀ μ : 𝓢(ℂ, ℂ), tsupport μ ⊆ closedBall 0 R → nodeBel_Cm m μ < δ →
      2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ ≤ 1 / 2 ∧
      ContDiff ℝ 1 (nodeBel_psi s μ) ∧
      (∀ z, ‖fderiv ℝ (nodeBel_psi s μ) z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) ∧
      (∃ M, ∀ z, ‖nodeBel_psi s μ z - z‖ ≤ M) ∧
      ∃ e : ℂ ≃ₜ ℂ, ⇑e = nodeBel_psi s μ ∧
        (∀ y, ∃ L : ℂ ≃L[ℝ] ℂ, HasFDerivAt e.symm (L : ℂ →L[ℝ] ℂ) y) ∧
        ∃ E : OnePoint ℂ ≃ₜ OnePoint ℂ, E OnePoint.infty = OnePoint.infty ∧
          ∀ z : ℂ, E (z : OnePoint ℂ) = ((nodeBel_psi s μ z : ℂ) : OnePoint ℂ) := by
  obtain ⟨δ₁, hδ₁, L₁, -, Hs⟩ := nodeBel_psi_sup_partial hs hm R
  set X := nodeBel_sobC s 1 * nodeBel_KR R * (2 * nodeBel_ofC s m R)
  have hX : 0 ≤ X := mul_nonneg (mul_nonneg (nodeBel_sobC_nonneg s 1) (nodeBel_KR_nonneg R))
    (mul_nonneg zero_le_two (nodeBel_ofC_nonneg s m R))
  refine ⟨min δ₁ (1 / (2 * (X + 1))), lt_min hδ₁ (by positivity), fun μ hμR hμ => ?_⟩
  obtain ⟨hq, hsup⟩ := Hs μ hμR (lt_of_lt_of_le hμ (min_le_left _ _))
  have hK : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1 := by linarith
  have hμ2 : nodeBel_Cm m μ ≤ 1 / (2 * (X + 1)) := hμ.le.trans (min_le_right _ _)
  have hn := nodeBel_norm_hsol_le hm hμR hq
  obtain ⟨hC, -, -, hc, -⟩ :=
    nodeBel_psi_partial hs (nodeBel_hasCompactSupport_of_tsupport hμR) hK
  set r := nodeBel_rep s (nodeBel_hsol s μ)
  set T := cauchyT nodeBel_Jc r
  have hTC : ContDiff ℝ 1 T := nodeBel_contDiff_cauchyT_one hC hc
  have hTd : Differentiable ℝ T := hTC.differentiable one_ne_zero
  have hT : ∀ z, ‖fderiv ℝ T z‖ ≤ 1 / 2 := by
    intro z
    have h1 := nodeBel_norm_fderiv_cauchyT_le hs hμR hK z
    have hCm := nodeBel_Cm_nonneg m μ
    have h2 : nodeBel_sobC s 1 * ‖nodeBel_hsol s μ‖ * nodeBel_KR R ≤ X * nodeBel_Cm m μ := by
      have := mul_le_mul_of_nonneg_left hn
        (mul_nonneg (nodeBel_sobC_nonneg s 1) (nodeBel_KR_nonneg R))
      calc nodeBel_sobC s 1 * ‖nodeBel_hsol s μ‖ * nodeBel_KR R
          = nodeBel_sobC s 1 * nodeBel_KR R * ‖nodeBel_hsol s μ‖ := by ring
        _ ≤ nodeBel_sobC s 1 * nodeBel_KR R * (2 * nodeBel_ofC s m R * nodeBel_Cm m μ) := this
        _ = X * nodeBel_Cm m μ := by ring
    have h3 : X * nodeBel_Cm m μ ≤ X * (1 / (2 * (X + 1))) := mul_le_mul_of_nonneg_left hμ2 hX
    have h4 : X * (1 / (2 * (X + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    linarith
  have hD : ∀ z, HasFDerivAt (nodeBel_psi s μ) (ContinuousLinearMap.id ℝ ℂ + fderiv ℝ T z) z :=
    fun z => (hasFDerivAt_id z).add (hTd z).hasFDerivAt
  have hLip : LipschitzWith (1 / 2) T := by
    refine lipschitzWith_of_nnnorm_fderiv_le hTd fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    simpa using hT x
  have hA : ApproximatesLinearOn (nodeBel_psi s μ)
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) Set.univ (1 / 2) := by
    intro x _ y _
    have := hLip.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at this
    have e : nodeBel_psi s μ x - nodeBel_psi s μ y -
        ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (x - y) = T x - T y := by
      simp only [nodeBel_psi, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply, T]
      ring
    rw [e]
    simpa using this
  have hcA : Subsingleton ℂ ∨ (1 / 2 : ℝ≥0) <
      ‖(((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ).symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    right
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.nnnorm_id, inv_one]
    norm_num
  set e := hA.toHomeomorph (nodeBel_psi s μ) hcA
  have he : ⇑e = nodeBel_psi s μ := rfl
  refine ⟨hq, contDiff_id.add hTC, fun z => ?_, ⟨L₁ * nodeBel_Cm m μ, fun z => ?_⟩, e, he,
    fun y => ?_, e.onePointCongr, rfl, fun z => rfl⟩
  · rw [(hD z).fderiv, add_sub_cancel_left]; exact hT z
  · simp only [nodeBel_psi, add_sub_cancel_left]; exact hsup z
  · set x := e.symm y
    have hu : ‖-fderiv ℝ T x‖ < 1 := by rw [norm_neg]; linarith [hT x]
    set L := ContinuousLinearEquiv.unitsEquiv ℝ ℂ (Units.oneSub (-fderiv ℝ T x) hu)
    have hL : (L : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ + fderiv ℝ T x := by
      ext1 v
      simp only [L, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquiv_apply,
        Units.val_oneSub, sub_neg_eq_add, add_apply, one_apply_eq_self,
        ContinuousLinearMap.id_apply]
    have hf : HasFDerivAt (nodeBel_psi s μ) (L : ℂ →L[ℝ] ℂ) (e.symm y) := by
      rw [hL]; exact hD x
    refine ⟨L.symm, HasFDerivAt.of_local_left_inverse e.symm.continuous.continuousAt hf ?_⟩
    exact Filter.Eventually.of_forall fun y' => by rw [← he]; exact e.apply_symm_apply y'

/-- **Witness**: there is a nonzero μ ∈ C_c^∞, supported in the disc of radius 2, for which
ψ_μ (with s = 3) is a homeomorphism of ℂ with differentiable inverse, extending to the
one-point compactification with ∞ ↦ ∞. -/
lemma nodeBel_psi_homeo_witness :
    ∃ μ : 𝓢(ℂ, ℂ), μ ≠ 0 ∧ tsupport μ ⊆ closedBall 0 2 ∧
      ∃ e : ℂ ≃ₜ ℂ, ⇑e = nodeBel_psi 3 μ ∧
        (∀ y, ∃ L : ℂ ≃L[ℝ] ℂ, HasFDerivAt e.symm (L : ℂ →L[ℝ] ℂ) y) ∧
        ∃ E : OnePoint ℂ ≃ₜ OnePoint ℂ, E OnePoint.infty = OnePoint.infty := by
  obtain ⟨δ, hδ, H⟩ := nodeBel_psi_homeo_partial (s := 3) (m := 6) (by norm_num) (by norm_num) 2
  obtain ⟨μ, hμ0, hμR, hμ⟩ := nodeBel_small_nbhd_witness_partial 6 le_rfl hδ
  obtain ⟨-, -, -, -, e, he, hinv, E, hE, -⟩ := H μ hμR hμ
  exact ⟨μ, hμ0, hμR, e, he, hinv, E, hE⟩

end GWMemoir
