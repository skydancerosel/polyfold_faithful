import GWMemoir.NodeBelHomeo

/-!
# Regularity of ψ_μ and of its inverse

For s > 2, m > s + 2 and μ supported in a closed disc of radius R with ‖μ‖_{C^m} small, the
normalized solution ψ_μ = z + C h̃_μ of the Beltrami equation (`nodeBel_psi`) is a homeomorphism
of ℂ (`nodeBel_psi_homeo_partial`). Here:

* `nodeBel_contDiff_cauchyT`: the Cauchy transform of a C^n function with compact support is C^n.
* **`nodeBel_psi_reg_partial`**: for k + 1 < s, ψ_μ and the inverse homeomorphism are of class
  C^k, Dψ_μ is invertible at every point, and the derivative of the inverse at y is
  (Dψ_μ(e⁻¹y))⁻¹.
* **`nodeBel_psi_inv_C1_partial`**: the inverse is C¹; its derivative is continuous and given by
  the same formula.
* `nodeBel_psi_reg_witness`: for every k the choice s = k + 3, m = k + 6 meets the hypotheses,
  with nonzero μ of arbitrarily small C^{k+6} norm.

The order k is bounded by s − 1: ψ_μ is built from h_μ ∈ H^s, and smallness of μ is measured in
C^m with m > s + 2.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Complex Function Metric
open scoped FourierTransform SchwartzMap Real NNReal ContDiff Convolution

noncomputable section

namespace GWMemoir

variable {s : ℝ≥0}

/-- The Cauchy transform of a `C^n` function with compact support is `C^n`. -/
lemma nodeBel_contDiff_cauchyT {n : ℕ∞} {r : ℂ → ℂ} (hC : ContDiff ℝ n r)
    (hc : HasCompactSupport r) : ContDiff ℝ n (cauchyT nodeBel_Jc r) :=
  hc.contDiff_convolution_right (cmulL nodeBel_Jc) locallyIntegrable_cauchyKer hC

/-- **Regularity of ψ_μ and of its inverse.** For k + 1 < s, s > 2, m > s + 2 and μ supported in
the disc of radius R with ‖μ‖_{C^m} small, ψ_μ is of class C^k, and so is the inverse of the
homeomorphism e = ψ_μ of ℂ; the derivative of the inverse at y is the inverse of Dψ_μ(e⁻¹y). -/
theorem nodeBel_psi_reg_partial (hs : 2 < (s : ℝ)) {k m : ℕ} (hk : (k : ℝ) + 1 < s)
    (hm : (s : ℝ) + 2 < m) (R : ℝ) :
    ∃ δ > 0, ∀ μ : 𝓢(ℂ, ℂ), tsupport μ ⊆ closedBall 0 R → nodeBel_Cm m μ < δ →
      ContDiff ℝ k (nodeBel_psi s μ) ∧
      ∃ e : ℂ ≃ₜ ℂ, ⇑e = nodeBel_psi s μ ∧ ContDiff ℝ k e.symm ∧
        (∀ x, (fderiv ℝ (nodeBel_psi s μ) x).IsInvertible) ∧
        ∀ y, HasFDerivAt e.symm
          (ContinuousLinearMap.inverse (fderiv ℝ (nodeBel_psi s μ) (e.symm y))) y := by
  obtain ⟨δ, hδ, H⟩ := nodeBel_psi_homeo_partial hs hm R
  refine ⟨δ, hδ, fun μ hμR hμ => ?_⟩
  obtain ⟨hq, hC1, hD, -, e, he, -⟩ := H μ hμR hμ
  have hK : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1 := by linarith
  obtain ⟨-, -, -, hc, -⟩ :=
    nodeBel_psi_partial hs (nodeBel_hasCompactSupport_of_tsupport hμR) hK
  have hrk : ContDiff ℝ k (nodeBel_rep s (nodeBel_hsol s μ)) :=
    (nodeBel_sobolev_partial hk _).1
  have hψk : ContDiff ℝ k (nodeBel_psi s μ) :=
    contDiff_id.add (nodeBel_contDiff_cauchyT (n := k) hrk hc)
  have hL : ∀ x, ∃ L : ℂ ≃L[ℝ] ℂ, (L : ℂ →L[ℝ] ℂ) = fderiv ℝ (nodeBel_psi s μ) x := by
    intro x
    have hu : ‖ContinuousLinearMap.id ℝ ℂ - fderiv ℝ (nodeBel_psi s μ) x‖ < 1 := by
      rw [norm_sub_rev]; linarith [hD x]
    refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ ℂ (Units.oneSub _ hu), ?_⟩
    ext1 v
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquiv_apply,
      Units.val_oneSub, sub_apply, one_apply_eq_self, ContinuousLinearMap.id_apply,
      sub_sub_cancel]
  choose L hLe using hL
  have hdiff : Differentiable ℝ (nodeBel_psi s μ) := hC1.differentiable one_ne_zero
  have hf : ∀ x, HasFDerivAt e (L x : ℂ →L[ℝ] ℂ) x := fun x => by
    rw [hLe, he]; exact (hdiff x).hasFDerivAt
  refine ⟨hψk, e, he, e.contDiff_symm hf (by rw [he]; exact hψk), fun x => ⟨L x, hLe x⟩,
    fun y => ?_⟩
  rw [← hLe, ContinuousLinearMap.inverse_equiv]
  exact HasFDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hf _)
    (Filter.Eventually.of_forall fun y' => e.apply_symm_apply y')

/-- **The inverse is C¹.** For s > 2, m > s + 2 and μ small in C^m, the inverse of ψ_μ is of
class C¹: its derivative y ↦ (Dψ_μ(e⁻¹y))⁻¹ is continuous. -/
theorem nodeBel_psi_inv_C1_partial (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ μ : 𝓢(ℂ, ℂ), tsupport μ ⊆ closedBall 0 R → nodeBel_Cm m μ < δ →
      ∃ e : ℂ ≃ₜ ℂ, ⇑e = nodeBel_psi s μ ∧ ContDiff ℝ 1 e.symm ∧
        Continuous (fderiv ℝ e.symm) ∧
        ∀ y, fderiv ℝ e.symm y =
          ContinuousLinearMap.inverse (fderiv ℝ (nodeBel_psi s μ) (e.symm y)) := by
  obtain ⟨δ, hδ, H⟩ := nodeBel_psi_reg_partial hs (k := 1) (by push_cast; linarith) hm R
  refine ⟨δ, hδ, fun μ hμR hμ => ?_⟩
  obtain ⟨-, e, he, hk, -, hd⟩ := H μ hμR hμ
  have hk' : ContDiff ℝ 1 e.symm := by exact_mod_cast hk
  exact ⟨e, he, hk', (contDiff_one_iff_fderiv.1 hk').2, fun y => (hd y).fderiv⟩

/-- The hypotheses of `nodeBel_psi_reg_partial` are met for every k: s = k + 3, m = k + 6, and
for every δ > 0 there is a nonzero μ supported in the disc of radius 2 with ‖μ‖_{C^{k+6}} < δ. -/
lemma nodeBel_psi_reg_witness (k : ℕ) :
    2 < (((k + 3 : ℕ) : ℝ≥0) : ℝ) ∧ (k : ℝ) + 1 < (((k + 3 : ℕ) : ℝ≥0) : ℝ) ∧
      (((k + 3 : ℕ) : ℝ≥0) : ℝ) + 2 < ((k + 6 : ℕ) : ℝ) ∧
      ∀ δ > 0, ∃ μ : 𝓢(ℂ, ℂ), μ ≠ 0 ∧ tsupport μ ⊆ closedBall 0 2 ∧
        nodeBel_Cm (k + 6) μ < δ := by
  refine ⟨?_, ?_, ?_, fun _ hδ => nodeBel_small_nbhd_witness_partial (k + 6) le_rfl hδ⟩ <;>
    push_cast <;> linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

end GWMemoir
