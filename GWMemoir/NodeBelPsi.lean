import GWMemoir.NodeBelDense
import GWMemoir.NodeBelRes
import GWMemoir.NodeBelSob
import GWMemoir.CauchyTransform

/-!
# The normalized solution ψ = z + Ch for a compactly supported multiplier (partial result)

Let s > 2, let μ be a Schwartz function with compact support meeting the smallness condition
of `NodeBelRes`, and let h ∈ H^s solve the Beltrami equation h − μBh = μ
(`h = nodeBel_RH s (nodeBel_mulK s μ) (nodeBel_ofSchwartz s μ)`). Then:

* `nodeBel_beltrami_ae_partial`: the function f represented by h satisfies f = μ + μ·Bf a.e.;
* `nodeBel_psi_partial`: the C¹ representative h̃ of f (`NodeBelSob`) vanishes outside the
  support of μ, so it has compact support; ψ = z + Ch̃, with C the convolution with 1/(πz) of
  `CauchyTransform`, is differentiable and ∂̄ψ = h̃ everywhere.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Complex Function Metric
open scoped FourierTransform SchwartzMap Real NNReal

noncomputable section

namespace GWMemoir

/-- Multiplication by i, the complex structure of ℂ. -/
def nodeBel_Jc : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ

lemma nodeBel_Jc_apply (v : ℂ) : nodeBel_Jc v = Complex.I * v := rfl

lemma nodeBel_Jc_sq (v : ℂ) : nodeBel_Jc (nodeBel_Jc v) = -v := by
  rw [nodeBel_Jc_apply, nodeBel_Jc_apply, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

variable {s : ℝ≥0} {μ : 𝓢(ℂ, ℂ)}

/-- The solution of the Beltrami equation h − μBh = μ in H^s. -/
def nodeBel_hsol (s : ℝ≥0) (μ : 𝓢(ℂ, ℂ)) : nodeBel_H s :=
  nodeBel_RH s (nodeBel_mulK s μ) (nodeBel_ofSchwartz s μ)

/-- **The Beltrami equation for the represented function**: f = μ + μ·Bf a.e. -/
theorem nodeBel_beltrami_ae_partial (hK : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1) :
    ∀ᵐ x ∂(volume : Measure ℂ), (nodeBel_real s (nodeBel_hsol s μ) : ℂ → ℂ) x =
      μ x + μ x * (nodeBel_B (nodeBel_real s (nodeBel_hsol s μ)) : ℂ → ℂ) x := by
  set h := nodeBel_hsol s μ
  have e : nodeBel_real s h - nodeBel_M (nodeBel_schwL μ) (nodeBel_B (nodeBel_real s h)) =
      μ.toLp 2 volume := by
    have := congrArg (nodeBel_real s) (nodeBel_RH_spec_partial hK (nodeBel_ofSchwartz s μ))
    rw [map_sub, nodeBel_real_MulH_partial, ← nodeBel_real_B_partial,
      nodeBel_real_ofSchwartz] at this
    exact this
  have e' : nodeBel_real s h = μ.toLp 2 volume +
      nodeBel_M (nodeBel_schwL μ) (nodeBel_B (nodeBel_real s h)) :=
    sub_eq_iff_eq_add.1 e
  have h0 : (nodeBel_real s h : ℂ → ℂ) =ᵐ[volume] ((μ.toLp 2 volume +
      nodeBel_M (nodeBel_schwL μ) (nodeBel_B (nodeBel_real s h)) : nodeBel_L2) : ℂ → ℂ) :=
    Filter.EventuallyEq.of_eq (congrArg (fun F : nodeBel_L2 => (F : ℂ → ℂ)) e')
  have h2 : (nodeBel_schwL μ : ℂ → ℂ) =ᵐ[volume] μ := SchwartzMap.coeFn_toLp _ _ _
  filter_upwards [h0, Lp.coeFn_add (μ.toLp 2) (nodeBel_M (nodeBel_schwL μ)
      (nodeBel_B (nodeBel_real s h))), SchwartzMap.coeFn_toLp μ 2 volume,
    nodeBel_M_ae (nodeBel_schwL μ) (nodeBel_B (nodeBel_real s h)), h2] with x h0 h1 h3 h4 h5
  rw [h0, h1, Pi.add_apply, h3, h4, h5]

/-- A continuous function vanishing a.e. on an open set vanishes on it. -/
lemma nodeBel_eqOn_zero {g : ℂ → ℂ} (hg : Continuous g) {U : Set ℂ} (hU : IsOpen U)
    (h : ∀ᵐ x ∂(volume : Measure ℂ), x ∈ U → g x = 0) : ∀ x ∈ U, g x = 0 := by
  have h' : g =ᵐ[volume.restrict U] 0 := (ae_restrict_iff' hU.measurableSet).2 h
  exact fun x hx => Measure.eqOn_open_of_ae_eq h' hU hg.continuousOn continuousOn_const hx

/-- **The normalized solution ψ = z + Ch** (s > 2, μ compactly supported and small). The C¹
representative h̃ of the solution h of h − μBh = μ vanishes outside the support of μ, and
ψ = z + Ch̃, with C the convolution with 1/(πz), is differentiable with ∂̄ψ = h̃. -/
theorem nodeBel_psi_partial (hs : 2 < (s : ℝ)) (hμ : HasCompactSupport μ)
    (hK : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1) :
    ContDiff ℝ 1 (nodeBel_rep s (nodeBel_hsol s μ)) ∧
      (nodeBel_real s (nodeBel_hsol s μ) : ℂ → ℂ) =ᵐ[volume]
        nodeBel_rep s (nodeBel_hsol s μ) ∧
      support (nodeBel_rep s (nodeBel_hsol s μ)) ⊆ tsupport μ ∧
      HasCompactSupport (nodeBel_rep s (nodeBel_hsol s μ)) ∧
      Differentiable ℝ (fun z => z + cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hsol s μ)) z) ∧
      ∀ z, dbar nodeBel_Jc
        (fun z => z + cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hsol s μ)) z) z =
          nodeBel_rep s (nodeBel_hsol s μ) z := by
  set r := nodeBel_rep s (nodeBel_hsol s μ)
  obtain ⟨hC1, hae, -⟩ := nodeBel_sobolev_partial (m := 1) (by push_cast; linarith)
    (nodeBel_hsol s μ)
  have hC : ContDiff ℝ 1 r := by simpa using hC1
  have hsupp : support r ⊆ tsupport μ := by
    intro x hx
    by_contra hxU
    refine hx (nodeBel_eqOn_zero hC.continuous (isClosed_tsupport μ).isOpen_compl ?_ x hxU)
    filter_upwards [hae, nodeBel_beltrami_ae_partial hK] with y h1 h2 hy
    change nodeBel_rep s (nodeBel_hsol s μ) y = 0
    rw [← h1, h2, image_eq_zero_of_notMem_tsupport hy, zero_mul, add_zero]
  have hc : HasCompactSupport r :=
    IsCompact.of_isClosed_subset hμ (isClosed_tsupport r)
      (closure_minimal hsupp (isClosed_tsupport μ))
  have hT : ∀ z, DifferentiableAt ℝ (cauchyT nodeBel_Jc r) z := fun z =>
    (hasFDerivAt_cauchyT hC hc z).differentiableAt
  refine ⟨hC, hae, hsupp, hc, fun z => differentiableAt_id.add (hT z), fun z => ?_⟩
  have hd : fderiv ℝ (fun z => z + cauchyT nodeBel_Jc r z) z =
      ContinuousLinearMap.id ℝ ℂ + fderiv ℝ (cauchyT nodeBel_Jc r) z :=
    (hasFDerivAt_id z |>.add (hT z).hasFDerivAt).fderiv
  have key := dbar_cauchyT nodeBel_Jc_sq hC hc z
  unfold dbar at key ⊢
  rw [hd, ← key]
  simp only [add_apply, ContinuousLinearMap.id_apply, nodeBel_Jc_apply, Complex.real_smul]
  push_cast
  linear_combination (1 / 2 : ℂ) * Complex.I_mul_I

/-- The hypotheses of `nodeBel_psi_partial` are met: for s = 3 there is a nonzero compactly
supported μ with the smallness condition. -/
lemma nodeBel_psi_witness :
    ∃ μ : 𝓢(ℂ, ℂ), HasCompactSupport μ ∧ μ ≠ 0 ∧
      2 ^ (((3 : ℝ≥0) : ℝ) / 2) * ‖nodeBel_mulK 3 μ‖ < 1 ∧ 2 < ((3 : ℝ≥0) : ℝ) := by
  obtain ⟨μ, h1, h2, h3⟩ := nodeBel_small_witness_partial 3
  exact ⟨μ, h1, h2, h3, by norm_num⟩

end GWMemoir
