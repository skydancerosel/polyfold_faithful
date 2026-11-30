import GWMemoir.AreaRCyl
import GWMemoir.AreaQDecay
import GWMemoir.AreaPWitness

/-!
# The class `(k, δ)` at a nodal point does not depend on the holomorphic chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.1: the
class `(k, δ)` of a map at a point is read in positive holomorphic polar coordinates
`σ(s, t) = φ⁻¹(e^{-2π(s+it)})` of a holomorphic chart `φ`.  The library's `IsClassNear` asks for
some holomorphic chart; `AreaPClassStd` reads the class in the standard charts `σ₋₁` of the two
spheres.

* **`areaR_transfer`**: the polar reading `β(s - s₀) F(e^{-2π(s+it)})` of a function `F` on a
  punctured disc is of class `H^{k,δ}` (continuous, bounded, `δ ≥ 0`); then so is the reading of
  `F ∘ ψ`, for `ψ` holomorphic at `0` with `ψ(0) = 0`, `ψ'(0) ≠ 0`, with every cut-off
  `β(s - s')`, `s'` large.  The change of variables is `AreaR.Chg` of `GWMemoir.AreaRCyl`, and
  `H^{k,δ}` is preserved by `AreaR.Chg.memH_comp_fst`.
* `areaR_rho_analyticAt`: the inverse change of chart `ρ` is holomorphic at `0`, `ρ(0) = 0`,
  `ρ'(0) ≠ 0`.
* **`areaR_classIn_std_of_chart`**, **`areaR_chart_of_classIn_std`**: for any holomorphic chart
  `φ` at a nodal point, the class `(k, δ)` read in `φ` and read in the standard chart agree
  (`areaR_chart_iff_std`).
* **`areaR_isClassNear_iff_inl`**, `areaR_isClassNear_iff_inr`, **`areaR_classStd_iff`**: for a
  continuous `η` and `δ ≥ 0`, `IsClassNear k δ η` at both nodal points is equivalent to
  `AreaPClassStd k δ η`; in particular `SobInvSec k δ η → AreaPClassStd k δ η`
  (`areaR_classStd_of_sobInvSec`).
-/

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace AreaR

/-! ## 1. Polar readings -/

/-- The polar reading `(s, t) ↦ β(s - s₀) F(e^{-2π(s+it)})`. -/
def areaRRd (F : ℂ → ℝ) (s₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (q.1 - s₀) * F (expPolar q)

lemma areaRRd_isPer (F : ℂ → ℝ) (s₀ : ℝ) : IsPer (areaRRd F s₀) := fun s t => by
  simp only [areaRRd, expPolar_add_one]

lemma areaRRd_continuous {S : Set ℂ} (hS : IsOpen S) {F : ℂ → ℝ} (hF : ContinuousOn F S)
    {s₀ : ℝ} (hs : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ S) : Continuous (areaRRd F s₀) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.1 < s₀
  · have h : areaRRd F s₀ =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q hq
      have hq' : q.1 < s₀ := hq
      rw [areaRRd, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    exact continuousAt_const.congr h.symm
  · push Not at hp
    have hFc : ContinuousAt F (expPolar p) := hF.continuousAt (hS.mem_nhds (hs p hp))
    have hst : Continuous fun q : ℝ × ℝ => Real.smoothTransition (q.1 - s₀) :=
      Real.smoothTransition.continuous.comp (continuous_fst.sub continuous_const)
    exact hst.continuousAt.mul (hFc.comp continuous_expPolar.continuousAt)

lemma areaRRd_bdd {F : ℂ → ℝ} {M : ℝ} (hF : ∀ w, |F w| ≤ M) (s₀ : ℝ) (q : ℝ × ℝ) :
    |areaRRd F s₀ q| ≤ M := by
  rw [areaRRd, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  calc Real.smoothTransition (q.1 - s₀) * |F (expPolar q)| ≤ 1 * M :=
        mul_le_mul (Real.smoothTransition.le_one _) (hF _) (abs_nonneg _) zero_le_one
    _ = M := one_mul M

/-- A continuous bounded function of class `H^{k,δ}`, `δ ≥ 0`, is in `L²`. -/
lemma areaR_memLp {k : ℕ} {δ M : ℝ} (hδ : 0 ≤ δ) {R : ℝ × ℝ → ℝ} (hRc : Continuous R)
    (hRb : ∀ q, |R q| ≤ M) (hR : MemH k δ R) : MemLp R 2 cyl := by
  obtain ⟨g, hg, hgw⟩ := hR 0 0 (by omega)
  have hg2 : MemLp g 2 cyl := memLp_of_weighted hδ hgw
  exact hg2.ae_eq (areaP_ae_eq_of_weak hRc.aestronglyMeasurable hRb hg hg2).symm

/-- **The transfer of the class `H^{k,δ}` of polar readings along a holomorphic change of
chart.** -/
theorem areaR_transfer (D : Chg) {ψ : ℂ → ℂ}
    (hD : ∀ p : ℝ × ℝ, D.s₁ ≤ p.1 → expPolar (D.Φ p) = ψ (expPolar p)) {k : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) {F : ℂ → ℝ} {s₀ M : ℝ} (hFc : Continuous (areaRRd F s₀))
    (hFb : ∀ q, |areaRRd F s₀ q| ≤ M) (hF : MemH k δ (areaRRd F s₀)) {s : ℝ}
    (hs₁ : D.s₁ ≤ s) (hs₂ : s₀ + 1 + D.M ≤ s) : MemH k δ (areaRRd (F ∘ ψ) s) := by
  have hL := areaR_memLp hδ hFc hFb hF
  have hχ : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (t - s) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχb : ∀ m : ℕ, ∃ C, ∀ t, |iteratedDeriv m (fun t : ℝ => Real.smoothTransition (t - s)) t|
      ≤ C := fun m => by
    obtain ⟨C, hC⟩ := (areaQ_mult_tr s m).bdd
    exact ⟨C, hC m le_rfl⟩
  have hχ0 : ∀ t < D.s₁, Real.smoothTransition (t - s) = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h := Chg.memH_comp_fst (D := D) hχ hχb hχ0 hδ hL (areaRRd_isPer F s₀) hF
  convert h using 1
  funext x
  simp only [areaRRd, Function.comp]
  by_cases hx : x.1 ≤ s
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · push Not at hx
    have h1 := D.sShift x (by linarith)
    have h2 : 1 ≤ (D.Φ x).1 - s₀ := by
      have := (abs_le.1 h1).1
      linarith
    rw [Real.smoothTransition.one_of_one_le h2, one_mul, hD x (by linarith)]

/-- For a neighbourhood `U` of `0`, `e^{-2π(s+it)} ∈ U` for `s` large. -/
lemma areaR_exists_s_mem {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ)) :
    ∃ s₃ : ℝ, ∀ p : ℝ × ℝ, s₃ ≤ p.1 → expPolar p ∈ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨areaRS ε + 1, fun p hp => hεU ?_⟩
  rw [expPolar_eq_L]
  exact areaR_exp_mem_ball hε (by rw [areaRL_re]; linarith)

/-- Two readings agree for `s ≥ s'` once the functions agree near the points `e^{-2π(s+it)}`. -/
lemma areaRRd_congr {F F' : ℂ → ℝ} {s₃ s : ℝ}
    (h : ∀ p : ℝ × ℝ, s₃ ≤ p.1 → F (expPolar p) = F' (expPolar p)) (hs : s₃ ≤ s) :
    areaRRd F s = areaRRd F' s := by
  funext q
  simp only [areaRRd]
  by_cases hq : q.1 ≤ s
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · push Not at hq
    rw [h q (by linarith)]

end AreaR

/-! ## 2. Charts at a nodal point -/

open AreaR

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {k : ℕ} {δ : ℝ} {η : twoSpheres.S → E} {ι : S2 → S22}
variable {φ : OpenPartialHomeomorph S22 ℂ}

/-- **The inverse change of chart is holomorphic at `0`**, with `ρ(0) = 0` and `ρ'(0) ≠ 0`. -/
theorem areaR_rho_analyticAt (hι : AreaQSide ι) {x : S22} (hφ : twoSpheres.IsHolChart φ x)
    (hx : x = ι (pt 2)) :
    AnalyticAt ℂ (areaQRho φ ι) 0 ∧ areaQRho φ ι 0 = 0 ∧ deriv (areaQRho φ ι) 0 ≠ 0 := by
  have hUo := isOpen_areaQU (φ := φ) hι
  have h0U := zero_mem_areaQU hφ hx
  have hψ0 := areaQPsi_zero hφ hx
  have ha0 := areaQ_psi_analyticAt hι hφ h0U
  have hd0 : deriv (areaQPsi φ ι) 0 ≠ 0 :=
    areaQ_deriv_ne_zero ha0 (hUo.mem_nhds h0U) (areaQ_psi_injOn hι)
  have hl0 : ∀ᶠ z in 𝓝 (0 : ℂ), areaQRho φ ι (areaQPsi φ ι z) = z := by
    filter_upwards [hUo.mem_nhds h0U] with z hz using areaQRho_psi hι hz
  have hρ0 : areaQRho φ ι 0 = 0 := by
    have := areaQRho_psi hι h0U
    rwa [hψ0] at this
  have hstr := ha0.hasStrictDerivAt.to_local_left_inverse hd0 hl0
  rw [hψ0] at hstr
  refine ⟨?_, hρ0, ?_⟩
  · have hdc : ∀ᶠ z in 𝓝 (0 : ℂ), deriv (areaQPsi φ ι) z ≠ 0 :=
      ha0.deriv.continuousAt.eventually_ne hd0
    set U' : Set ℂ := {z | z ∈ areaQU φ ι ∧ deriv (areaQPsi φ ι) z ≠ 0} with hU'
    have hU'n : U' ∈ 𝓝 (0 : ℂ) := by
      filter_upwards [hUo.mem_nhds h0U, hdc] with z h1 h2 using ⟨h1, h2⟩
    have hmap := ha0.hasStrictDerivAt.map_nhds_eq hd0
    rw [hψ0] at hmap
    have himg : areaQPsi φ ι '' U' ∈ 𝓝 (0 : ℂ) := by rw [← hmap]; exact image_mem_map hU'n
    refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
    filter_upwards [himg] with w hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hl : ∀ᶠ z' in 𝓝 z, areaQRho φ ι (areaQPsi φ ι z') = z' := by
      filter_upwards [hUo.mem_nhds hz.1] with z' hz' using areaQRho_psi hι hz'
    exact ((areaQ_psi_analyticAt hι hφ hz.1).hasStrictDerivAt.to_local_left_inverse hz.2
      hl).hasDerivAt.differentiableAt
  · rw [hstr.hasDerivAt.deriv]
    exact inv_ne_zero hd0

/-- `ℓ(η(φ⁻¹(w)) - η(x))`. -/
def areaRF (φ : OpenPartialHomeomorph S22 ℂ) (η : twoSpheres.S → E) (x : S22)
    (ℓ : E →L[ℝ] ℝ) (w : ℂ) : ℝ :=
  ℓ (η (φ.symm w) - η x)

lemma areaRF_bdd (hη : Continuous η) (φ : OpenPartialHomeomorph S22 ℂ) (x : S22)
    (ℓ : E →L[ℝ] ℝ) : ∃ M, ∀ w, |areaRF φ η x ℓ w| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (f := η) hη.continuousOn
  refine ⟨‖ℓ‖ * (C + C), fun w => ?_⟩
  rw [areaRF, ← Real.norm_eq_abs]
  refine (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (norm_sub_le _ _).trans (add_le_add (hC _ (mem_univ _)) (hC _ (mem_univ _)))

lemma areaRF_continuousOn (hη : Continuous η) (φ : OpenPartialHomeomorph S22 ℂ) (x : S22)
    (ℓ : E →L[ℝ] ℝ) : ContinuousOn (areaRF φ η x ℓ) φ.target :=
  ℓ.continuous.comp_continuousOn
    ((hη.comp_continuousOn φ.continuousOn_symm).sub continuousOn_const)

lemma areaRRd_areaRF (φ : OpenPartialHomeomorph S22 ℂ) (η : twoSpheres.S → E) (x : S22)
    (ℓ : E →L[ℝ] ℝ) (s₀ : ℝ) :
    areaRRd (areaRF φ η x ℓ) s₀ =
      fun p => Real.smoothTransition (p.1 - s₀) * ℓ (η (twoSpheres.polar φ p) - η x) := rfl

/-- **From any holomorphic chart to the standard chart** at a nodal point `ι(e₂)`. -/
theorem areaR_classIn_std_of_chart (hι : AreaQSide ι) {φstd : OpenPartialHomeomorph S22 ℂ}
    (hstd : ∀ z, φstd.symm z = ι (nodeU_chart.symm z))
    (hφ : twoSpheres.IsHolChart φ (ι (pt 2))) (hη : Continuous η) (hδ : 0 ≤ δ) {s₀ : ℝ}
    (hs : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ φ.target)
    (hH : ∀ ℓ : E →L[ℝ] ℝ, MemH k δ fun p =>
      Real.smoothTransition (p.1 - s₀) * ℓ (η (twoSpheres.polar φ p) - η (ι (pt 2)))) :
    AreaPClassIn φstd k δ η (ι (pt 2)) := by
  have hUo := isOpen_areaQU (φ := φ) hι
  have h0U := zero_mem_areaQU hφ rfl
  have ha0 := areaQ_psi_analyticAt hι hφ h0U
  have hd0 : deriv (areaQPsi φ ι) 0 ≠ 0 :=
    areaQ_deriv_ne_zero ha0 (hUo.mem_nhds h0U) (areaQ_psi_injOn hι)
  obtain ⟨D, hD⟩ := areaR_exists_chg ha0 (areaQPsi_zero hφ rfl) hd0
  obtain ⟨s₃, hs₃⟩ := areaR_exists_s_mem (hUo.mem_nhds h0U)
  refine ⟨max (max D.s₁ (s₀ + 1 + D.M)) s₃, fun ℓ => ?_⟩
  obtain ⟨M, hM⟩ := areaRF_bdd hη φ (ι (pt 2)) ℓ
  have hT := areaR_transfer D hD hδ
    (areaRRd_continuous φ.open_target (areaRF_continuousOn hη φ _ ℓ) hs)
    (areaRRd_bdd hM s₀) (hH ℓ) (s := max (max D.s₁ (s₀ + 1 + D.M)) s₃)
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
  rw [areaRRd_congr (F' := areaRF φstd η (ι (pt 2)) ℓ) (s₃ := s₃) (fun p hp => ?_)
    (le_max_right _ _), areaRRd_areaRF] at hT
  · exact hT
  · simp only [Function.comp, areaRF]
    rw [areaQ_symm_psi (hs₃ p hp), hstd]

/-- **From the standard chart to any holomorphic chart** at a nodal point `ι(e₂)`. -/
theorem areaR_chart_of_classIn_std (hι : AreaQSide ι) {φstd : OpenPartialHomeomorph S22 ℂ}
    (hstd : ∀ z, φstd.symm z = ι (nodeU_chart.symm z)) (hstdt : φstd.target = univ)
    (hφ : twoSpheres.IsHolChart φ (ι (pt 2))) (hη : Continuous η) (hδ : 0 ≤ δ)
    (h : AreaPClassIn φstd k δ η (ι (pt 2))) :
    ∃ s : ℝ, (∀ p : ℝ × ℝ, s ≤ p.1 → expPolar p ∈ φ.target) ∧ ∀ ℓ : E →L[ℝ] ℝ,
      MemH k δ fun p =>
        Real.smoothTransition (p.1 - s) * ℓ (η (twoSpheres.polar φ p) - η (ι (pt 2))) := by
  obtain ⟨s₀, hs₀⟩ := h
  obtain ⟨W, hWo, h0W, hWt, hW, -, -⟩ := areaQ_chart_local hι hφ rfl
  obtain ⟨ha, hρ0, hd⟩ := areaR_rho_analyticAt hι hφ rfl
  obtain ⟨D, hD⟩ := areaR_exists_chg ha hρ0 hd
  obtain ⟨s₃, hs₃⟩ := areaR_exists_s_mem (hWo.mem_nhds h0W)
  refine ⟨max (max D.s₁ (s₀ + 1 + D.M)) s₃, fun p hp => hWt (hs₃ p
    ((le_max_right _ _).trans hp)), fun ℓ => ?_⟩
  obtain ⟨M, hM⟩ := areaRF_bdd hη φstd (ι (pt 2)) ℓ
  have hcont : Continuous (areaRRd (areaRF φstd η (ι (pt 2)) ℓ) s₀) :=
    areaRRd_continuous isOpen_univ (by rw [← hstdt]; exact areaRF_continuousOn hη φstd _ ℓ)
      fun p _ => mem_univ _
  have hT := areaR_transfer D hD hδ hcont (areaRRd_bdd hM s₀) (hs₀ ℓ)
    (s := max (max D.s₁ (s₀ + 1 + D.M)) s₃)
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
  rw [areaRRd_congr (F' := areaRF φ η (ι (pt 2)) ℓ) (s₃ := s₃) (fun p hp => ?_)
    (le_max_right _ _), areaRRd_areaRF] at hT
  · exact hT
  · simp only [Function.comp, areaRF]
    rw [(hW _ (hs₃ p hp)).2.1, hstd]

/-- **The class `(k, δ)` at a nodal point in any holomorphic chart is the class in the standard
chart.** -/
theorem areaR_chart_iff_std (hι : AreaQSide ι) {φstd : OpenPartialHomeomorph S22 ℂ}
    (hstd : ∀ z, φstd.symm z = ι (nodeU_chart.symm z)) (hstdt : φstd.target = univ)
    (hφ : twoSpheres.IsHolChart φ (ι (pt 2))) (hη : Continuous η) (hδ : 0 ≤ δ) :
    (∃ s : ℝ, (∀ p : ℝ × ℝ, s ≤ p.1 → expPolar p ∈ φ.target) ∧ ∀ ℓ : E →L[ℝ] ℝ,
      MemH k δ fun p =>
        Real.smoothTransition (p.1 - s) * ℓ (η (twoSpheres.polar φ p) - η (ι (pt 2)))) ↔
      AreaPClassIn φstd k δ η (ι (pt 2)) :=
  ⟨fun ⟨_, hs, hH⟩ => areaR_classIn_std_of_chart hι hstd hφ hη hδ hs hH,
    areaR_chart_of_classIn_std hι hstd hstdt hφ hη hδ⟩

/-! ## 3. `IsClassNear` and `AreaPClassStd` -/

lemma areaR_classIn_std_of_isClassNear (hι : AreaQSide ι) {φstd : OpenPartialHomeomorph S22 ℂ}
    (hstd : ∀ z, φstd.symm z = ι (nodeU_chart.symm z)) (hη : Continuous η) (hδ : 0 ≤ δ)
    (h : twoSpheres.IsClassNear (E := E) k δ η (ι (pt 2))) :
    AreaPClassIn φstd k δ η (ι (pt 2)) := by
  obtain ⟨φ, hφ, s₀, hs, hH⟩ := h
  refine areaR_classIn_std_of_chart hι hstd hφ hη hδ (fun p hp => (hs p hp).1) fun ℓ => ?_
  simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using hH ℓ

/-- **`IsClassNear` at `inl e₂` is the class in the standard chart.** -/
theorem areaR_isClassNear_iff_inl (hη : Continuous η) (hδ : 0 ≤ δ) :
    twoSpheres.IsClassNear (E := E) k δ η (Sum.inl (pt 2)) ↔
      AreaPClassIn holChartInl k δ η (Sum.inl (pt 2)) :=
  ⟨areaR_classIn_std_of_isClassNear (Or.inl rfl) nodeSec_holChartInl_symm hη hδ,
    AreaPClassIn.isClassNear isHolChart_inl nodeSec_holChartInl_target⟩

/-- **`IsClassNear` at `inr e₂` is the class in the standard chart.** -/
theorem areaR_isClassNear_iff_inr (hη : Continuous η) (hδ : 0 ≤ δ) :
    twoSpheres.IsClassNear (E := E) k δ η (Sum.inr (pt 2)) ↔
      AreaPClassIn holChartInr k δ η (Sum.inr (pt 2)) :=
  ⟨areaR_classIn_std_of_isClassNear (Or.inr rfl) nodeSec_holChartInr_symm hη hδ,
    AreaPClassIn.isClassNear isHolChart_inr nodeSec_holChartInr_target⟩

/-- **The class at the nodes in some holomorphic chart is the class in the standard charts**,
for continuous `η` and `δ ≥ 0`. -/
theorem areaR_classStd_iff (hη : Continuous η) (hδ : 0 ≤ δ) :
    AreaPClassStd k δ η ↔
      ∀ p ∈ twoSpheres.nodes, ∀ x ∈ p, twoSpheres.IsClassNear (E := E) k δ η x := by
  refine ⟨AreaPClassStd.isClassNear, fun h => ⟨?_, ?_⟩⟩
  · exact (areaR_isClassNear_iff_inl hη hδ).1 (h _ rfl _ (Sym2.mem_mk_left _ _))
  · exact (areaR_isClassNear_iff_inr hη hδ).1 (h _ rfl _ (Sym2.mem_mk_right _ _))

/-- **The sections of class `(k, δ)` are of class `(k, δ)` in the standard charts.** -/
theorem areaR_classStd_of_sobInvSec (hη : SobInvSec k δ η) (hδ : 0 ≤ δ) :
    AreaPClassStd k δ η :=
  (areaR_classStd_iff hη.1 hδ).2 hη.2.1

/-! ## 4. Witnesses -/

/-- A change of variables of a half-cylinder for `ψ(z) = 2z + z²`. -/
theorem areaR_witness_chg : ∃ D : Chg, ∀ p : ℝ × ℝ, D.s₁ ≤ p.1 →
    expPolar (D.Φ p) = 2 * expPolar p + expPolar p ^ 2 := by
  have h1 : HasDerivAt (fun z : ℂ => 2 * z) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)
  have h2 : HasDerivAt (fun z : ℂ => z ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℂ)
  have h : HasDerivAt (fun z : ℂ => 2 * z + z ^ 2) 2 0 := by
    have := h1.add h2
    rw [add_zero] at this
    exact this
  refine areaR_exists_chg (ψ := fun z : ℂ => 2 * z + z ^ 2)
    ((analyticAt_const.mul analyticAt_id).add (analyticAt_id.pow 2)) (by simp) ?_
  rw [h.deriv]; norm_num

/-- The section `areaPEta d` of `GWMemoir.AreaPWitness` (not `C¹` at `inl e₂` for `d < 2π`) is
of class `(k, δ)` in the standard charts by `areaR_classStd_of_sobInvSec`, `0 ≤ δ < d`. -/
theorem areaR_witness_classStd {d : ℝ} (hd : 0 < d) {δ : ℝ} (hδ : 0 ≤ δ) (hδd : δ < d)
    (k : ℕ) : AreaPClassStd k δ (areaPEta d) :=
  areaR_classStd_of_sobInvSec (areaPEta_sobInvSec hd hδd k) hδ

/-- The hypotheses of `areaR_chart_iff_std` hold for `ι = inl`, the chart `σ₋₁` and
`areaPEta d`. -/
theorem areaR_witness_chart {d : ℝ} (hd : 0 < d) {δ : ℝ} (hδ : 0 ≤ δ) (hδd : δ < d) (k : ℕ) :
    ∃ s : ℝ, (∀ p : ℝ × ℝ, s ≤ p.1 → expPolar p ∈ holChartInl.target) ∧
      ∀ ℓ : E2 →L[ℝ] ℝ, MemH k δ fun p => Real.smoothTransition (p.1 - s) *
        ℓ (areaPEta d (twoSpheres.polar holChartInl p) - areaPEta d (Sum.inl (pt 2))) :=
  (areaR_chart_iff_std (ι := Sum.inl) (Or.inl rfl) nodeSec_holChartInl_symm
    nodeSec_holChartInl_target isHolChart_inl (areaPEta_continuous hd) hδ).2
    (areaR_witness_classStd hd hδ hδd k).1

end GWMemoir
