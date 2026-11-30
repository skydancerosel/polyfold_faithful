import GWMemoir.NodeBelL2

/-!
# The Cauchy transform as the Fourier multiplier (πiξ)⁻¹ (partial result)

On L²(ℂ), with the conventions of `NodeBelL2` (𝓕(∂̄f) = πiξ·𝓕f, 𝓕(∂f) = πiξ̄·𝓕f):

* `nodeBel_CDom h`: (πiξ)⁻¹·𝓕h ∈ L², the domain of the Cauchy transform.
* `nodeBel_C`: Ch = 𝓕⁻¹((πiξ)⁻¹·𝓕h) ∈ L² for h in the domain.
* `nodeBel_dbar_C_partial`: ∂̄(Ch) = h on the Fourier side, πiξ·𝓕(Ch) = 𝓕h, and
  `nodeBel_C_unique_partial`: Ch is the only u ∈ L² with this property.
* `nodeBel_del_C_partial`: ∂(Ch) = Bh on the Fourier side, πiξ̄·𝓕(Ch) = 𝓕(Bh). So for
  ψ = z + Ch one has ∂̄ψ = h and ∂ψ = 1 + Bh.
* `nodeBel_C_dbar_partial`: for a Schwartz function u, ∂̄u lies in the domain and C(∂̄u) = u.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Complex
open scoped ENNReal FourierTransform SchwartzMap Real

noncomputable section

namespace GWMemoir

/-- The symbol of the Cauchy transform, (πiξ)⁻¹. -/
def nodeBel_cm (ξ : ℂ) : ℂ := (π * I * ξ)⁻¹

lemma nodeBel_piI_ne : (π : ℂ) * I ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero

lemma nodeBel_cm_mul {ξ : ℂ} (h : ξ ≠ 0) : π * I * ξ * nodeBel_cm ξ = 1 :=
  mul_inv_cancel₀ (mul_ne_zero nodeBel_piI_ne h)

/-- The domain of the Cauchy transform: (πiξ)⁻¹·𝓕h ∈ L². -/
def nodeBel_CDom (h : nodeBel_L2) : Prop :=
  MemLp (fun ξ => nodeBel_cm ξ * 𝓕 h ξ) 2 volume

/-- **The Cauchy transform** Ch = 𝓕⁻¹((πiξ)⁻¹·𝓕h). -/
def nodeBel_C (h : nodeBel_L2) (hh : nodeBel_CDom h) : nodeBel_L2 := 𝓕⁻ (hh.toLp _)

lemma nodeBel_fourier_C (h : nodeBel_L2) (hh : nodeBel_CDom h) :
    ((𝓕 (nodeBel_C h hh) : nodeBel_L2) : ℂ → ℂ) =ᵐ[volume] fun ξ => nodeBel_cm ξ * 𝓕 h ξ := by
  have e : 𝓕 (nodeBel_C h hh) = hh.toLp _ := (Lp.fourierTransformₗᵢ ℂ ℂ).apply_symm_apply _
  rw [e]
  exact hh.coeFn_toLp

/-- **∂̄(Ch) = h**, on the Fourier side. -/
theorem nodeBel_dbar_C_partial (h : nodeBel_L2) (hh : nodeBel_CDom h) :
    ∀ᵐ ξ ∂(volume : Measure ℂ), π * I * ξ * 𝓕 (nodeBel_C h hh) ξ = 𝓕 h ξ := by
  filter_upwards [nodeBel_fourier_C h hh, nodeBel_ae_ne_zero] with ξ h1 h2
  rw [h1, ← mul_assoc, nodeBel_cm_mul h2, one_mul]

/-- **∂(Ch) = Bh**, on the Fourier side. -/
theorem nodeBel_del_C_partial (h : nodeBel_L2) (hh : nodeBel_CDom h) :
    ∀ᵐ ξ ∂(volume : Measure ℂ),
      π * I * starRingEnd ℂ ξ * 𝓕 (nodeBel_C h hh) ξ = 𝓕 (nodeBel_B h) ξ := by
  have e : 𝓕 (nodeBel_B h) = nodeBel_Msym (𝓕 h) :=
    (Lp.fourierTransformₗᵢ ℂ ℂ).apply_symm_apply _
  rw [e, nodeBel_Msym_apply]
  filter_upwards [nodeBel_fourier_C h hh, nodeBel_ae_ne_zero,
    nodeBel_M_ae nodeBel_symL (𝓕 h), nodeBel_symL_ae] with ξ h1 h2 h3 h4
  rw [h1, h3, h4]
  unfold nodeBel_cm nodeBel_sym
  have := nodeBel_piI_ne
  field_simp

/-- **Uniqueness**: Ch is the only u ∈ L² with πiξ·𝓕u = 𝓕h. -/
theorem nodeBel_C_unique_partial (h : nodeBel_L2) (hh : nodeBel_CDom h) (u : nodeBel_L2)
    (hu : ∀ᵐ ξ ∂(volume : Measure ℂ), π * I * ξ * 𝓕 u ξ = 𝓕 h ξ) : u = nodeBel_C h hh := by
  have e : 𝓕 u = 𝓕 (nodeBel_C h hh) := by
    apply Lp.ext
    filter_upwards [hu, nodeBel_dbar_C_partial h hh, nodeBel_ae_ne_zero] with ξ h1 h2 h3
    exact mul_left_cancel₀ (mul_ne_zero nodeBel_piI_ne h3) (h1.trans h2.symm)
  exact (Lp.fourierTransformₗᵢ ℂ ℂ).injective e

/-- **C inverts ∂̄ on Schwartz functions**: ∂̄u is in the domain and C(∂̄u) = u. -/
theorem nodeBel_C_dbar_partial (u : 𝓢(ℂ, ℂ)) :
    ∃ hd : nodeBel_CDom ((nodeBel_dbar u).toLp 2), nodeBel_C _ hd = u.toLp 2 := by
  have hF : ∀ᵐ ξ ∂(volume : Measure ℂ),
      ((𝓕 ((nodeBel_dbar u).toLp 2) : nodeBel_L2) : ℂ → ℂ) ξ = π * I * (ξ * 𝓕 u ξ) := by
    rw [SchwartzMap.toLp_fourier_eq]
    filter_upwards [SchwartzMap.coeFn_toLp (𝓕 (nodeBel_dbar u)) 2 volume] with ξ h1
    rw [h1, nodeBel_fourier_dbar]
  have hd : nodeBel_CDom ((nodeBel_dbar u).toLp 2) := by
    refine (SchwartzMap.memLp (𝓕 u) 2 volume).ae_eq ?_
    filter_upwards [hF, nodeBel_ae_ne_zero] with ξ h1 h2
    rw [h1]
    linear_combination (-(𝓕 u ξ)) * nodeBel_cm_mul h2
  refine ⟨hd, (nodeBel_C_unique_partial _ hd _ ?_).symm⟩
  rw [SchwartzMap.toLp_fourier_eq]
  filter_upwards [hF, SchwartzMap.coeFn_toLp (𝓕 u) 2 volume] with ξ h1 h2
  rw [h1, h2]
  ring

end GWMemoir
