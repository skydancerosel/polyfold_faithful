import GWMemoir.AreaQInj
import GWMemoir.AreaPGlued
import GWMemoir.IndexOkLine
import GWMemoir.NeckTestForms

/-!
# The change from a holomorphic chart at a nodal point to the standard chart

Let `φ` be any `j`-holomorphic chart of `twoSpheres` at a nodal point `ι(e₂)`, `ι = inl` or
`ι = inr`, in the sense of the library's `IsHolChart`.  In the standard coordinate `σ₋₁` of the
sphere the chart reads `ψ(z) = φ(ι(σ₋₁⁻¹(z)))`.

* `areaQ_psi_differentiableAt`: `ψ` is complex differentiable where it is defined (the
  Cauchy–Riemann equation of `φ` and of `σ₋₁⁻¹`).
* `areaQ_psi_injOn`: `ψ` is injective there, so `ψ'(0) ≠ 0` (`areaQ_deriv_ne_zero`).
* **`areaQ_chart_local`**: near `0` the inverse `ρ = σ₋₁ ∘ ι⁻¹ ∘ φ⁻¹` is a `C¹` left inverse of
  `ψ`; on an open `W ∋ 0` inside the target of `φ`, `φ⁻¹ = ι ∘ σ₋₁⁻¹ ∘ ρ` and `ρ` is `C¹`.
-/

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-- The two embeddings `inl`, `inr` of `S²` into `twoSpheres`. -/
def AreaQSide (ι : S2 → S22) : Prop := ι = Sum.inl ∨ ι = Sum.inr

variable {ι : S2 → S22}

lemma AreaQSide.contMDiff (hι : AreaQSide ι) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ι := by
  rcases hι with rfl | rfl
  · exact ContMDiff.inl
  · exact ContMDiff.inr

lemma AreaQSide.injective (hι : AreaQSide ι) : Injective ι := by
  rcases hι with rfl | rfl
  · exact Sum.inl_injective
  · exact Sum.inr_injective

lemma AreaQSide.mfderiv_symm (hι : AreaQSide ι) (z : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => ι (nodeU_chart.symm z)) z =
      DtauS (-1) (by norm_num) z := by
  rcases hι with rfl | rfl
  · exact mfderiv_inl_holChart_symm _ _ z
  · exact mfderiv_inr_holChart_symm _ _ z

lemma AreaQSide.J (hι : AreaQSide ι) (y : S2) (v : E2) :
    twoSpheres.j.J (ι y) v = jStdMap y v := by
  rcases hι with rfl | rfl <;> rfl

lemma AreaQSide.not_nodal (hι : AreaQSide ι) {y : S2} (hy : y ≠ pt 2) :
    ∀ p ∈ twoSpheres.nodes, ι y ∉ p := by
  rcases hι with rfl | rfl
  · exact sobInv_inl_not_nodal hy
  · exact sobInv_inr_not_nodal hy

lemma AreaQSide.continuous (hι : AreaQSide ι) : Continuous ι := hι.contMDiff.continuous

/-- The left inverse of `ι`. -/
def areaQKappa (ι : S2 → S22) : S22 → S2 := Function.invFun ι

lemma areaQKappa_apply (hι : AreaQSide ι) (y : S2) : areaQKappa ι (ι y) = y :=
  Function.leftInverse_invFun hι.injective y

/-- `φ` read in the coordinate `σ₋₁`: `ψ(z) = φ(ι(σ₋₁⁻¹(z)))`. -/
def areaQPsi (φ : OpenPartialHomeomorph S22 ℂ) (ι : S2 → S22) (z : ℂ) : ℂ :=
  φ (ι (nodeU_chart.symm z))

/-- The set where `ψ` is defined. -/
def areaQU (φ : OpenPartialHomeomorph S22 ℂ) (ι : S2 → S22) : Set ℂ :=
  (fun z => ι (nodeU_chart.symm z)) ⁻¹' φ.source

/-- The inverse `ρ(w) = σ₋₁(ι⁻¹(φ⁻¹(w)))`. -/
def areaQRho (φ : OpenPartialHomeomorph S22 ℂ) (ι : S2 → S22) (w : ℂ) : ℂ :=
  nodeU_chart (areaQKappa ι (φ.symm w))

variable {φ : OpenPartialHomeomorph S22 ℂ}

lemma areaQ_continuous_g (hι : AreaQSide ι) : Continuous fun z => ι (nodeU_chart.symm z) :=
  hι.continuous.comp (contMDiff_holChart_symm (-1) (by norm_num)).continuous

lemma isOpen_areaQU (hι : AreaQSide ι) : IsOpen (areaQU φ ι) :=
  (areaQ_continuous_g hι).isOpen_preimage _ φ.open_source

lemma zero_mem_areaQU {x : S22} (hφ : twoSpheres.IsHolChart φ x) (hx : x = ι (pt 2)) :
    (0 : ℂ) ∈ areaQU φ ι := by
  change ι (nodeU_chart.symm 0) ∈ φ.source
  rw [nodeSa_chi_symm_zero, ← hx]; exact hφ.1

lemma areaQPsi_zero {x : S22} (hφ : twoSpheres.IsHolChart φ x) (hx : x = ι (pt 2)) :
    areaQPsi φ ι 0 = 0 := by
  simp only [areaQPsi]; rw [nodeSa_chi_symm_zero, ← hx]; exact hφ.2.1

lemma areaQRho_psi (hι : AreaQSide ι) {z : ℂ} (hz : z ∈ areaQU φ ι) :
    areaQRho φ ι (areaQPsi φ ι z) = z := by
  simp only [areaQRho, areaQPsi]
  rw [φ.left_inv hz, areaQKappa_apply hι, nodeSa_chi_chi_symm]

lemma areaQ_symm_psi {z : ℂ} (hz : z ∈ areaQU φ ι) :
    φ.symm (areaQPsi φ ι z) = ι (nodeU_chart.symm z) := φ.left_inv hz

lemma areaQ_psi_injOn (hι : AreaQSide ι) : InjOn (areaQPsi φ ι) (areaQU φ ι) := by
  intro z₁ h₁ z₂ h₂ e
  rw [← areaQRho_psi hι h₁, ← areaQRho_psi hι h₂, e]

/-- **`ψ` is complex differentiable** where it is defined. -/
theorem areaQ_psi_differentiableAt (hι : AreaQSide ι) {x : S22}
    (hφ : twoSpheres.IsHolChart φ x) {z : ℂ} (hz : z ∈ areaQU φ ι) :
    DifferentiableAt ℂ (areaQPsi φ ι) z := by
  set g : ℂ → S22 := fun z => ι (nodeU_chart.symm z) with hgdef
  have hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) g z :=
    (hι.contMDiff.mdifferentiable (by simp) _).comp z
      (mdifferentiable_holChart_symm (-1) (by norm_num) z)
  obtain ⟨hφd, hφJ⟩ := hφ.2.2 _ hz
  have hcomp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ ∘ g) z := hφd.comp z hg
  have hdiff : DifferentiableAt ℝ (φ ∘ g) z := mdifferentiableAt_iff_differentiableAt.1 hcomp
  have hmf : ∀ v, fderiv ℝ (φ ∘ g) z v =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (g z) (DtauS (-1) (by norm_num) z v) := by
    intro v
    have h : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ ∘ g) z : ℂ →L[ℝ] ℂ) =
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (g z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) g z) :=
      mfderiv_comp z hφd hg
    rw [mfderiv_eq_fderiv, hgdef, hι.mfderiv_symm] at h
    exact congrArg (fun T => T v) h
  have hI := DtauS_I (-1) (by norm_num) z 1
  rw [mul_one] at hI
  refine differentiableAt_of_CR hdiff.hasFDerivAt ?_
  rw [hmf, hmf, hI, ← hι.J]
  exact hφJ _

lemma areaQ_psi_analyticAt (hι : AreaQSide ι) {x : S22} (hφ : twoSpheres.IsHolChart φ x)
    {z : ℂ} (hz : z ∈ areaQU φ ι) : AnalyticAt ℂ (areaQPsi φ ι) z :=
  Complex.analyticAt_iff_eventually_differentiableAt.2 (by
    filter_upwards [(isOpen_areaQU hι).mem_nhds hz] with z' hz'
    exact areaQ_psi_differentiableAt hι hφ hz')

/-- **The local change of charts**: for a holomorphic chart `φ` at `ι(e₂)` there is an open
`W ∋ 0` inside the target of `φ` on which `ρ` is `C¹`, takes values where `ψ` is defined, and
`φ⁻¹ = ι ∘ σ₋₁⁻¹ ∘ ρ`; `ψ` is `C¹` at `0` with `ρ ∘ ψ = id` near `0`. -/
theorem areaQ_chart_local (hι : AreaQSide ι) {x : S22} (hφ : twoSpheres.IsHolChart φ x)
    (hx : x = ι (pt 2)) :
    ∃ W : Set ℂ, IsOpen W ∧ (0 : ℂ) ∈ W ∧ W ⊆ φ.target ∧
      (∀ w ∈ W, areaQRho φ ι w ∈ areaQU φ ι ∧
        φ.symm w = ι (nodeU_chart.symm (areaQRho φ ι w)) ∧ ContDiffAt ℝ 1 (areaQRho φ ι) w) ∧
      ContDiffAt ℝ 1 (areaQPsi φ ι) 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), areaQRho φ ι (areaQPsi φ ι z) = z := by
  have hUo := isOpen_areaQU (φ := φ) hι
  have h0U := zero_mem_areaQU hφ hx
  have hψ0 := areaQPsi_zero hφ hx
  have ha0 := areaQ_psi_analyticAt hι hφ h0U
  have hd0 : deriv (areaQPsi φ ι) 0 ≠ 0 :=
    areaQ_deriv_ne_zero ha0 (hUo.mem_nhds h0U) (areaQ_psi_injOn hι)
  have hdc : ∀ᶠ z in 𝓝 (0 : ℂ), deriv (areaQPsi φ ι) z ≠ 0 :=
    ha0.deriv.continuousAt.eventually_ne hd0
  set U' : Set ℂ := {z | z ∈ areaQU φ ι ∧ deriv (areaQPsi φ ι) z ≠ 0} with hU'
  have hU'n : U' ∈ 𝓝 (0 : ℂ) := by
    filter_upwards [hUo.mem_nhds h0U, hdc] with z h1 h2 using ⟨h1, h2⟩
  have hmap := ha0.hasStrictDerivAt.map_nhds_eq hd0
  rw [hψ0] at hmap
  have himg : areaQPsi φ ι '' U' ∈ 𝓝 (0 : ℂ) := by rw [← hmap]; exact image_mem_map hU'n
  have hρd : ∀ w ∈ areaQPsi φ ι '' U', DifferentiableAt ℂ (areaQRho φ ι) w := by
    rintro _ ⟨z, hz, rfl⟩
    have hl : ∀ᶠ z' in 𝓝 z, areaQRho φ ι (areaQPsi φ ι z') = z' := by
      filter_upwards [hUo.mem_nhds hz.1] with z' hz' using areaQRho_psi hι hz'
    exact ((areaQ_psi_analyticAt hι hφ hz.1).hasStrictDerivAt.to_local_left_inverse hz.2
      hl).hasDerivAt.differentiableAt
  refine ⟨interior (areaQPsi φ ι '' U'), isOpen_interior, mem_interior_iff_mem_nhds.2 himg,
    ?_, fun w hw => ?_, (ha0.contDiffAt).restrict_scalars ℝ, ?_⟩
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := interior_subset hw
    exact φ.map_source hz.1
  · obtain ⟨z, hz, rfl⟩ := interior_subset hw
    refine ⟨by rw [areaQRho_psi hι hz.1]; exact hz.1, by
      rw [areaQRho_psi hι hz.1, areaQ_symm_psi hz.1], ?_⟩
    have han : AnalyticAt ℂ (areaQRho φ ι) (areaQPsi φ ι z) :=
      Complex.analyticAt_iff_eventually_differentiableAt.2 (by
        filter_upwards [isOpen_interior.mem_nhds hw] with w' hw'
        exact hρd w' (interior_subset hw'))
    exact han.contDiffAt.restrict_scalars ℝ
  · filter_upwards [hUo.mem_nhds h0U] with z hz using areaQRho_psi hι hz

end GWMemoir
