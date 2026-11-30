import GWMemoir.NodeBelMul

/-!
# Multiplication on H^s is the pointwise product (partial result)

* `nodeBel_denseRange_ofSchwartz`: Schwartz functions are dense in H^s.
* `nodeBel_real_MulH_partial`: for a Schwartz function μ and every element of H^s, the operator
  `nodeBel_MulH s (nodeBel_mulK s μ)` is the pointwise product with μ: the function it
  represents is μ·f, where f is the function represented by the argument.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Complex Function
open scoped ENNReal FourierTransform SchwartzMap Real NNReal

noncomputable section

namespace GWMemoir

/-- Every Schwartz function is the weighted Fourier transform of a Schwartz function. -/
lemma nodeBel_wF_surjective (s : ℝ≥0) : Surjective (nodeBel_wF s) := by
  intro g
  refine ⟨𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (nodeBel_w (-((s : ℝ) / 2))) g), ?_⟩
  ext ξ
  rw [nodeBel_wF_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (nodeBel_w_hasTemperateGrowth _), Complex.real_smul,
    ← mul_assoc, nodeBel_wc_mul_neg, one_mul]

/-- **Schwartz functions are dense in H^s.** -/
theorem nodeBel_denseRange_ofSchwartz (s : ℝ≥0) : DenseRange (nodeBel_ofSchwartz s) := by
  have h := SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (p := 2)
    (μ := (volume : Measure ℂ)) ENNReal.ofNat_ne_top
  have e : Set.range (nodeBel_ofSchwartz s) =
      Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℂ)) := by
    ext G
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨nodeBel_wF s f, rfl⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨f, rfl⟩ := nodeBel_wF_surjective s g
      exact ⟨f, rfl⟩
  unfold DenseRange
  rw [e]
  exact h

/-- A Schwartz function as an element of L^∞. -/
def nodeBel_schwL (μ : 𝓢(ℂ, ℂ)) : nodeBel_Linf := μ.toLp ⊤

lemma nodeBel_M_schwL_toLp (μ f : 𝓢(ℂ, ℂ)) :
    nodeBel_M (nodeBel_schwL μ) (f.toLp 2) = (nodeBel_smul μ f).toLp 2 := by
  have h2 : (nodeBel_schwL μ : ℂ → ℂ) =ᵐ[volume] μ := SchwartzMap.coeFn_toLp _ _ _
  apply Lp.ext
  filter_upwards [nodeBel_M_ae (nodeBel_schwL μ) (f.toLp 2), h2,
    SchwartzMap.coeFn_toLp f 2 volume,
    SchwartzMap.coeFn_toLp (nodeBel_smul μ f) 2 volume] with ξ h1 h2 h3 h4
  rw [h1, h4, nodeBel_smul_apply, h2, h3]

/-- **Multiplication on H^s is the pointwise product**: for a Schwartz function μ and every
G ∈ H^s, the function represented by `nodeBel_MulH s (nodeBel_mulK s μ) G` is μ·f, where f is
the function represented by G. -/
theorem nodeBel_real_MulH_partial (s : ℝ≥0) (μ : 𝓢(ℂ, ℂ)) (G : nodeBel_H s) :
    nodeBel_real s (nodeBel_MulH s (nodeBel_mulK s μ) G) =
      nodeBel_M (nodeBel_schwL μ) (nodeBel_real s G) := by
  have h := (nodeBel_denseRange_ofSchwartz s).equalizer
    ((nodeBel_real s).comp (nodeBel_MulH s (nodeBel_mulK s μ))).continuous
    ((nodeBel_M (nodeBel_schwL μ)).comp (nodeBel_real s)).continuous
    (funext fun f => by
      simp only [comp_apply, ContinuousLinearMap.coe_comp]
      rw [nodeBel_real_MulH_schwartz_partial, nodeBel_real_ofSchwartz, nodeBel_M_schwL_toLp])
  exact congrFun h G

end GWMemoir
