import GWMemoir.P1Frm3

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory
open Polyfold

/-!
# The integral of a `2`-form over `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Q = ℙ¹ = S²`: the integral `∫_{S²} α` of a smooth `2`-form for the complex orientation.

## What is formalized

* `p1fmCh s` (`s = ±1`): the stereographic charts `S² ∖ {s e₂} → ℝ²`, with `p1fmCh (-1) = χ̂`
  (`t4fChi`); `p1fmOm`: the area form `ω = omS2` as a form on the manifold; `P1fmPos e`: the chart
  `e` is positive for `ω`, that is for the complex orientation; **`p1fmCh_pos`**: the stereographic
  charts are positive, since they are holomorphic.
* `p1fmCf e α`: the coefficient of `α` in `e`; `p1fmCf_change`, `p1fmCf_integral_eq`: the change of
  variables.
* **`p1fmInt α = ∫_{ℝ²} a(y) dy`**, `a` the coefficient in `χ̂`, whose domain is `S²` up to one point.
  * **`p1fmInt_eq_chart`**: for `α` vanishing off the domain of any positive chart `e` of the maximal
    atlas, `∫_{S²} α` is the integral of the coefficient in `e`;
  * **`p1fmInt_eq_sum`**: `∫_{S²} α = ∑_j ∫_{e_j} ρ_j α` for every partition of unity over positive
    charts, so the definition does not depend on the choices;
  * **`p1fmCf_integrable`**, `p1fmInt_add`, `p1fmInt_smul`: linearity on smooth forms;
  * **`p1fmInt_alpha`**: `∫_{S²} αᵢ = 1` for the forms of disc data;
  * **`p1fmInt_om_pos`**: `∫_{S²} ω > 0`;
  * **`p1fmInt_eq_integral_mu`**: `∫_{S²} f ω = ∫ f dμ` for the area measure `μ` (`p1fmMu`).
-/

noncomputable section

namespace GWMemoir

/-! ## 1. The two stereographic charts -/

/-- The coordinates `R : ℂ ≃ ℝ²` in the basis `1, i`. -/
abbrev p1fmR : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

/-- **The stereographic chart `R ∘ σ_s : S² ∖ {s e₂} → ℝ²`**, `s = ±1`. -/
def p1fmCh (s : ℝ) (hs : s ^ 2 = 1) : OpenPartialHomeomorph S2 E2 :=
  (holChart s hs).transHomeomorph p1fmR.toHomeomorph

theorem p1fmCh_neg_one : p1fmCh (-1) (by norm_num) = t4fChi := rfl

lemma p1fmCh_target (s : ℝ) (hs : s ^ 2 = 1) : (p1fmCh s hs).target = univ := by
  ext z
  simp only [mem_univ, iff_true]
  change p1fmR.toHomeomorph.symm z ∈ (holChart s hs).target
  exact mem_univ _

lemma p1fmCh_mem_source {s : ℝ} {hs : s ^ 2 = 1} {w : S2} :
    w ∈ (p1fmCh s hs).source ↔ s * (w : E3) 2 ≠ 1 := Iff.rfl

theorem p1fmCh_mem (s : ℝ) (hs : s ^ 2 = 1) :
    p1fmCh s hs ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2 := by
  refine (p1fmCh s hs).mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · intro w hw
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (holChart s hs) w := contMDiffAt_holChart (s := s) (hs := hs) hw
    have h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (p1fmR : ℂ → E2) :=
      p1fmR.toContinuousLinearEquiv.contDiff.contMDiff
    exact (h2.contMDiffAt.comp w h1).contMDiffWithinAt
  · intro z _
    have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (holChart s hs).symm := contMDiff_holChart_symm s hs
    have h2 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (p1fmR.symm : E2 → ℂ) :=
      p1fmR.symm.toContinuousLinearEquiv.contDiff.contMDiff
    exact (h1.comp h2).contMDiffAt.contMDiffWithinAt

/-- The two charts cover `S²`. -/
lemma p1fmCh_cover (w : S2) :
    w ∈ (p1fmCh (-1) (by norm_num)).source ∨ w ∈ (p1fmCh 1 (by norm_num)).source := by
  rw [p1fmCh_mem_source, p1fmCh_mem_source]
  by_contra h
  push Not at h
  linarith [h.1, h.2]

/-- Each chart misses one point. -/
lemma p1fmCh_compl_subsingleton (s : ℝ) (hs : s ^ 2 = 1) :
    ((p1fmCh s hs).sourceᶜ).Subsingleton := by
  intro x hx y hy
  have key : ∀ z : S2, z ∈ (p1fmCh s hs).sourceᶜ → (z : E3) 0 = 0 ∧ (z : E3) 1 = 0 ∧ (z : E3) 2 = s := by
    intro z hz
    have h1 : s * (z : E3) 2 = 1 := not_not.1 (fun h => hz (p1fmCh_mem_source.2 h))
    have h2 : (z : E3) 2 = s := by
      have : s * (s * (z : E3) 2) = s := by rw [h1, mul_one]
      linear_combination this - (z : E3) 2 * hs
    have h3 := S2_sq z
    rw [h2, hs] at h3
    refine ⟨?_, ?_, h2⟩ <;> nlinarith [sq_nonneg ((z : E3) 0), sq_nonneg ((z : E3) 1)]
  obtain ⟨a0, a1, a2⟩ := key x hx
  obtain ⟨b0, b1, b2⟩ := key y hy
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · exact a0.trans b0.symm
  · exact a1.trans b1.symm
  · exact a2.trans b2.symm

/-! ## 2. The area form and positive charts -/

/-- The derivative of `e⁻¹` at `e(w)`, read in the chart at `w`. -/
abbrev p1fmDInv (e : OpenPartialHomeomorph S2 E2) (w : S2) : E2 →L[ℝ] E2 :=
  chartChangeDeriv 𝓘(ℝ, E2) e (chartAt E2 w) w

/-- **The area form `ω = omS2` of `S²` as a `2`-form on the manifold.** -/
def p1fmOm : ManifoldForm 𝓘(ℝ, E2) S2 2 :=
  fun w => (omS2Map w (p1Basis2 0) (p1Basis2 1) • p1Det p1Basis2 : E2 [⋀^Fin 2]→L[ℝ] ℝ)

lemma p1fmOm_apply (w : S2) (v : Fin 2 → E2) : p1fmOm w v = omS2Map w (v 0) (v 1) :=
  p1CxDet_apply w v

/-- **A chart is positive** if its coordinate frame is positive for the area form, that is for the
complex orientation of `S²` (`p1CxOr`). -/
def P1fmPos (e : OpenPartialHomeomorph S2 E2) : Prop :=
  ∀ w ∈ e.source, 0 < omS2Map w (p1fmDInv e w (p1Basis2 0)) (p1fmDInv e w (p1Basis2 1))

/-- The stereographic charts are positive (they are holomorphic). -/
theorem p1fmCh_pos (s : ℝ) (hs : s ^ 2 = 1) : P1fmPos (p1fmCh s hs) := by
  intro w hw
  set e := p1fmCh s hs with he
  set A : E2 →L[ℝ] E2 := chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 w) e w with hA
  have hem := p1fmCh_mem s hs
  have hcm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) (n := ∞) w
  have hAB : ∀ u, A (p1fmDInv e w u) = u := fun u => by
    rw [hA, p1fmDInv, chartChangeDeriv_comp_apply (n := ∞) (by simp) hem hcm hem hw
      (mem_chart_source E2 w) hw, chartChangeDeriv_self hw]
    rfl
  have hBA : ∀ u, p1fmDInv e w (A u) = u := fun u => by
    rw [hA, p1fmDInv, chartChangeDeriv_comp_apply (n := ∞) (by simp) hcm hem hcm
      (mem_chart_source E2 w) hw (mem_chart_source E2 w), chartChangeDeriv_self
      (mem_chart_source E2 w)]
    rfl
  have hmf : ∀ v, A v = p1fmR (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (holChart s hs) w v) := fun v => by
    have hmd := (holChart_holo s hs w hw).1
    have hfun : ⇑(𝓘(ℝ, E2).extendCoordChange (chartAt E2 w) e) =
        p1fmR ∘ writtenInExtChartAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) w (holChart s hs) := by
      funext y; rfl
    have hpt : (chartAt E2 w).extend 𝓘(ℝ, E2) w = extChartAt 𝓘(ℝ, E2) w w := rfl
    change fderivWithin ℝ (𝓘(ℝ, E2).extendCoordChange (chartAt E2 w) e) (range 𝓘(ℝ, E2))
      ((chartAt E2 w).extend 𝓘(ℝ, E2) w) v = _
    rw [hfun, hpt, LinearIsometryEquiv.comp_fderivWithin _
      (by rw [modelWithCornersSelf_coe, range_id]; exact uniqueDiffWithinAt_univ), hmd.mfderiv]
    rfl
  -- `det(A v, A (j v)) > 0`
  set v : E2 := p1fmDInv e w (p1Basis2 0) with hv
  have hv0 : v ≠ 0 := fun h => by
    have := hAB (p1Basis2 0)
    rw [← hv, h, map_zero] at this
    exact p1Basis2.ne_zero 0 this.symm
  have hj := p1os_omS2_pos w hv0
  set a : ℂ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (holChart s hs) w v with ha
  have h1 : A v = p1fmR a := hmf v
  have h2 : A (jStdMap w v) = p1fmR (Complex.I * a) :=
    (hmf _).trans (congrArg _ ((holChart_holo s hs w hw).2 v))
  have h3 : 0 < p1Basis2.det ![A v, A (jStdMap w v)] := by
    rw [h1, h2, p1os_det_R]
    refine Complex.normSq_pos.2 fun h => hv0 ?_
    have h4 : A v = 0 := by rw [h1, h, map_zero]
    rw [← hBA v, h4, map_zero]
  -- `ω ∘ A⁻¹ = c det`
  set G : E2 [⋀^Fin 2]→L[ℝ] ℝ := (show E2 [⋀^Fin 2]→L[ℝ] ℝ from p1fmOm w).compContinuousLinearMap
    (p1fmDInv e w) with hG
  have hG1 : G ![A v, A (jStdMap w v)] = omS2Map w v (jStdMap w v) := by
    change p1fmOm w _ = _
    rw [p1fmOm_apply]
    change omS2Map w (p1fmDInv e w (A v)) (p1fmDInv e w (A (jStdMap w v))) = _
    rw [hBA, hBA]
  have hG2 : G p1Basis2 = omS2Map w (p1fmDInv e w (p1Basis2 0)) (p1fmDInv e w (p1Basis2 1)) := by
    change p1fmOm w _ = _
    rw [p1fmOm_apply]; rfl
  have hG3 := congrArg (fun f => f ![A v, A (jStdMap w v)]) (p1fm_eq_co_det G)
  have hG4 : G ![A v, A (jStdMap w v)] = G p1Basis2 * p1Basis2.det ![A v, A (jStdMap w v)] := hG3
  rw [← hG2]
  rw [hG1] at hG4
  rw [hG4] at hj
  exact pos_of_mul_pos_left hj h3.le

/-! ## 3. The coefficient of a `2`-form in a chart -/

/-- **The coefficient of a `2`-form in the chart `e`**: `α = a(y) dy¹ ∧ dy²`. -/
def p1fmCf (e : OpenPartialHomeomorph S2 E2) (α : ManifoldForm 𝓘(ℝ, E2) S2 2) (y : E2) : ℝ :=
  ManifoldForm.chartForm 𝓘(ℝ, E2) e α y p1Basis2

variable {e e' : OpenPartialHomeomorph S2 E2}

lemma p1fmCf_eq (e : OpenPartialHomeomorph S2 E2) (α : ManifoldForm 𝓘(ℝ, E2) S2 2) (y : E2) :
    p1fmCf e α y = (p1fmDInv e (e.symm y)).det * p1fmCo α (e.symm y) :=
  alternatingMap_comp_eq_det_mul p1Basis2 (α (e.symm y)) (p1fmDInv e (e.symm y)) _

lemma p1fmCf_add (e : OpenPartialHomeomorph S2 E2) (α β : ManifoldForm 𝓘(ℝ, E2) S2 2) (y : E2) :
    p1fmCf e (α + β) y = p1fmCf e α y + p1fmCf e β y := rfl

lemma p1fmCf_smul (e : OpenPartialHomeomorph S2 E2) (c : ℝ) (α : ManifoldForm 𝓘(ℝ, E2) S2 2)
    (y : E2) : p1fmCf e (c • α) y = c * p1fmCf e α y := rfl

lemma p1fmCf_smulFun (e : OpenPartialHomeomorph S2 E2) (f : S2 → ℝ)
    (α : ManifoldForm 𝓘(ℝ, E2) S2 2) (y : E2) :
    p1fmCf e (ManifoldForm.smulFun f α) y = f (e.symm y) * p1fmCf e α y := rfl

lemma p1fmCf_eq_zero (e : OpenPartialHomeomorph S2 E2) {α : ManifoldForm 𝓘(ℝ, E2) S2 2} {y : E2}
    (h : α (e.symm y) = 0) : p1fmCf e α y = 0 := by
  rw [p1fmCf_eq, p1fmCo, h]; exact mul_zero _

lemma p1fmCf_self (e : OpenPartialHomeomorph S2 E2) (α : ManifoldForm 𝓘(ℝ, E2) S2 2) {w : S2}
    (hw : w ∈ e.source) : p1fmCf e α (e w) = (p1fmDInv e w).det * p1fmCo α w := by
  rw [p1fmCf_eq, e.left_inv hw]

/-- The coefficient of the area form in a chart. -/
lemma p1fmCf_om (e : OpenPartialHomeomorph S2 E2) {w : S2} (hw : w ∈ e.source) :
    p1fmCf e p1fmOm (e w) =
      omS2Map w (p1fmDInv e w (p1Basis2 0)) (p1fmDInv e w (p1Basis2 1)) := by
  rw [p1fmCf_self e _ hw]
  exact (alternatingMap_comp_eq_det_mul p1Basis2 (p1fmOm w) (p1fmDInv e w) p1Basis2).symm.trans
    (p1fmOm_apply w _)

/-- **The change of the coefficient under a change of charts.** -/
theorem p1fmCf_change (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2) (α : ManifoldForm 𝓘(ℝ, E2) S2 2) {w : S2}
    (hw : w ∈ e.source) (hw' : w ∈ e'.source) :
    p1fmCf e α (e w) = (chartChangeDeriv 𝓘(ℝ, E2) e e' w).det * p1fmCf e' α (e' w) := by
  have h1 := ManifoldForm.chartForm_eq_formPullback he he' α hw hw'
  have h2 := congrArg (fun f => f p1Basis2) h1
  refine h2.trans ?_
  have h3 := alternatingMap_comp_eq_det_mul p1Basis2
    (ManifoldForm.chartForm 𝓘(ℝ, E2) e' α (e' w)) (chartChangeDeriv 𝓘(ℝ, E2) e e' w) p1Basis2
  refine Eq.trans ?_ h3
  have h4 : 𝓘(ℝ, E2).extendCoordChange e e' (e.extend 𝓘(ℝ, E2) w) = e' w := by
    simp only [ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans, Function.comp_apply]
    rw [e.extend_left_inv hw]; rfl
  change ManifoldForm.chartForm 𝓘(ℝ, E2) e' α
    (𝓘(ℝ, E2).extendCoordChange e e' (e.extend 𝓘(ℝ, E2) w)) _ = _
  rw [h4]
  rfl

/-- Between positive charts the chart change has positive determinant. -/
theorem P1fmPos.det_pos (hp : P1fmPos e) (hp' : P1fmPos e')
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2) {w : S2}
    (hw : w ∈ e.source) (hw' : w ∈ e'.source) :
    0 < (chartChangeDeriv 𝓘(ℝ, E2) e e' w).det := by
  have h := p1fmCf_change he he' p1fmOm hw hw'
  have key : ∀ {e : OpenPartialHomeomorph S2 E2}, P1fmPos e → w ∈ e.source →
      0 < p1fmCf e p1fmOm (e w) := fun {e} hp hw => by
    rw [p1fmCf_om e hw]
    exact hp w hw
  have h1 := key hp hw
  have h2 := key hp' hw'
  rw [h] at h1
  exact pos_of_mul_pos_left h1 h2.le

/-! ## 4. Smoothness, supports, integrability -/

lemma p1fmCf_contDiffOn (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2)
    {α : ManifoldForm 𝓘(ℝ, E2) S2 2} (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α) :
    ContDiffOn ℝ ∞ (p1fmCf e α) e.target := by
  have h := hα.contDiffOn_chartForm (by simp) he
  have ht : (e.extend 𝓘(ℝ, E2)).target = e.target := by simp
  rw [ht] at h
  exact (ContinuousAlternatingMap.apply ℝ E2 ℝ p1Basis2).contDiff.comp_contDiffOn h

lemma p1fmCf_contDiff (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2) (ht : e.target = univ)
    {α : ManifoldForm 𝓘(ℝ, E2) S2 2} (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α) :
    ContDiff ℝ ∞ (p1fmCf e α) :=
  contDiffOn_univ.1 (ht ▸ p1fmCf_contDiffOn he hα)

/-- A function which vanishes off a closed subset of the domain of a chart with target `ℝ²` has
compact support in the chart. -/
lemma p1fm_hasCompactSupport {F : Type*} [Zero F] (e : OpenPartialHomeomorph S2 E2)
    {K : Set S2} (hK : IsClosed K) (hKe : K ⊆ e.source) {g : E2 → F}
    (h : ∀ y, e.symm y ∉ K → g y = 0) (ht : e.target = univ) : HasCompactSupport g := by
  refine HasCompactSupport.intro ((hK.isCompact.image_of_continuousOn (e.continuousOn.mono hKe)))
    fun y hy => h y fun hyK => hy ⟨_, hyK, e.right_inv (ht ▸ mem_univ y)⟩

/-- **The change of variables**: for a `2`-form vanishing off the overlap of two positive charts,
the integral of the coefficient does not depend on the chart, and neither does integrability. -/
theorem p1fmCf_integral_eq (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2) (hp : P1fmPos e) (hp' : P1fmPos e')
    (α : ManifoldForm 𝓘(ℝ, E2) S2 2) :
    (∫ y in e '' (e.source ∩ e'.source), p1fmCf e α y =
      ∫ y in e' '' (e.source ∩ e'.source), p1fmCf e' α y) ∧
    (IntegrableOn (p1fmCf e' α) (e' '' (e.source ∩ e'.source)) →
      IntegrableOn (p1fmCf e α) (e '' (e.source ∩ e'.source))) := by
  set U := e.source ∩ e'.source with hU
  have hUo : IsOpen U := e.open_source.inter e'.open_source
  have hs : MeasurableSet (e '' U) :=
    (e.isOpen_image_of_subset_source hUo inter_subset_left).measurableSet
  set f : E2 → E2 := ⇑(𝓘(ℝ, E2).extendCoordChange e e') with hf
  have hfe : ∀ w ∈ U, f (e w) = e' w := fun w hw => by
    change e' (e.symm (e w)) = _
    rw [e.left_inv hw.1]
  set f' : E2 → E2 →L[ℝ] E2 := fun y => chartChangeDeriv 𝓘(ℝ, E2) e e' (e.symm y) with hf'
  have hfd : ∀ y ∈ e '' U, HasFDerivWithinAt f (f' y) (e '' U) y := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 := hasFDerivWithinAt_chartChangeDeriv (I := 𝓘(ℝ, E2)) (n := ∞) (by simp) he he'
      hw.1 hw.2
    have h2 : f' (e w) = chartChangeDeriv 𝓘(ℝ, E2) e e' w := by
      simp only [hf', e.left_inv hw.1]
    rw [h2]
    exact h1.mono (fun y _ => by simp)
  have hinj : InjOn f (e '' U) := by
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
    rw [hfe w hw, hfe w' hw'] at h
    rw [e'.injOn hw.2 hw'.2 h]
  have him : f '' (e '' U) = e' '' U := by
    rw [image_image]
    exact image_congr hfe
  have hcf : ∀ y ∈ e '' U, |(f' y).det| • p1fmCf e' α (f y) = p1fmCf e α y := by
    rintro _ ⟨w, hw, rfl⟩
    have h2 : f' (e w) = chartChangeDeriv 𝓘(ℝ, E2) e e' w := by
      simp only [hf', e.left_inv hw.1]
    rw [h2, hfe w hw, p1fmCf_change he he' α hw.1 hw.2,
      abs_of_pos (hp.det_pos hp' he he' hw.1 hw.2), smul_eq_mul]
  constructor
  · rw [← him, integral_image_eq_integral_abs_det_fderiv_smul volume hs hfd hinj]
    exact (setIntegral_congr_fun hs hcf).symm
  · intro h
    rw [← him, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hfd hinj] at h
    exact h.congr_fun hcf hs

/-! ## 5. The cut-off for the two stereographic charts -/

/-- **The cut-off `ρ(w) = s(w₂ + 1/2)`**, `s` the smooth transition: `ρ = 0` for `w₂ ≤ −1/2` and
`ρ = 1` for `w₂ ≥ 1/2`. -/
def p1fmRho (w : S2) : ℝ := Real.smoothTransition ((w : E3) 2 + 1 / 2)

lemma p1fm_contMDiff_coord (i : Fin 3) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun w : S2 => (w : E3) i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp (contMDiff_coe_sphere (n := 2))

lemma p1fmRho_contMDiff : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ p1fmRho :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).contMDiff.comp
    (p1fm_contMDiff_coord 2)

/-- The chart `χ₋ = χ̂` is defined on `{w₂ ≥ −1/2}`, `χ₊` on `{w₂ ≤ 1/2}`. -/
def p1fmKm : Set S2 := {w | -(1 / 2) ≤ (w : E3) 2}

/-- See `p1fmKm`. -/
def p1fmKp : Set S2 := {w | (w : E3) 2 ≤ 1 / 2}

lemma p1fmKm_closed : IsClosed p1fmKm :=
  isClosed_le continuous_const (p1fm_contMDiff_coord 2).continuous

lemma p1fmKp_closed : IsClosed p1fmKp :=
  isClosed_le (p1fm_contMDiff_coord 2).continuous continuous_const

lemma p1fmKm_subset : p1fmKm ⊆ (p1fmCh (-1) (by norm_num)).source := fun w hw => by
  rw [p1fmCh_mem_source]
  have : -(1 / 2) ≤ (w : E3) 2 := hw
  intro h; linarith

lemma p1fmKp_subset : p1fmKp ⊆ (p1fmCh 1 (by norm_num)).source := fun w hw => by
  rw [p1fmCh_mem_source]
  have : (w : E3) 2 ≤ 1 / 2 := hw
  intro h; linarith

lemma p1fmRho_eq_zero {w : S2} (hw : w ∉ p1fmKm) : p1fmRho w = 0 := by
  have : ¬ -(1 / 2) ≤ (w : E3) 2 := hw
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma p1fmRho_eq_one {w : S2} (hw : w ∉ p1fmKp) : 1 - p1fmRho w = 0 := by
  have : ¬ (w : E3) 2 ≤ 1 / 2 := hw
  rw [p1fmRho, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

lemma p1fm_split {k : ℕ} (α : ManifoldForm 𝓘(ℝ, E2) S2 k) :
    ManifoldForm.smulFun p1fmRho α + ManifoldForm.smulFun (fun w => 1 - p1fmRho w) α = α := by
  funext w
  change p1fmRho w • α w + (1 - p1fmRho w) • α w = α w
  rw [← add_smul, add_sub_cancel, one_smul]

lemma p1fm_smooth_left {k : ℕ} {α : ManifoldForm 𝓘(ℝ, E2) S2 k}
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α) :
    ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (ManifoldForm.smulFun p1fmRho α) :=
  hα.smulFun le_rfl p1fmRho_contMDiff

lemma p1fm_smooth_right {k : ℕ} {α : ManifoldForm 𝓘(ℝ, E2) S2 k}
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α) :
    ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (ManifoldForm.smulFun (fun w => 1 - p1fmRho w) α) :=
  hα.smulFun le_rfl (contMDiff_const.sub p1fmRho_contMDiff)

/-! ## 6. The integral over `S²` -/

/-- **The integral of a `2`-form over `S²`**: `∫_{ℝ²} a(y) dy` with `a` the coefficient of `α` in
the stereographic chart `χ̂`, which covers `S²` up to one point. -/
def p1fmInt (α : ManifoldForm 𝓘(ℝ, E2) S2 2) : ℝ := ∫ y, p1fmCf t4fChi α y

/-- The part of a chart target outside the overlap with a stereographic chart is a null set. -/
lemma p1fm_null (e : OpenPartialHomeomorph S2 E2) (s : ℝ) (hs : s ^ 2 = 1) :
    volume (e.target \ e '' (e.source ∩ (p1fmCh s hs).source)) = 0 := by
  refine Set.Subsingleton.measure_zero (fun y hy z hz => ?_) _
  have key : ∀ y ∈ e.target \ e '' (e.source ∩ (p1fmCh s hs).source),
      e.symm y ∈ (p1fmCh s hs).sourceᶜ := fun y hy h =>
    hy.2 ⟨e.symm y, ⟨e.map_target hy.1, h⟩, e.right_inv hy.1⟩
  have h := p1fmCh_compl_subsingleton s hs (key y hy) (key z hz)
  rw [← e.right_inv hy.1, ← e.right_inv hz.1, h]

lemma p1fm_ae (e : OpenPartialHomeomorph S2 E2) (s : ℝ) (hs : s ^ 2 = 1) :
    (e '' (e.source ∩ (p1fmCh s hs).source) : Set E2) =ᵐ[volume] e.target := by
  refine Filter.EventuallyLE.antisymm (Eventually.of_forall ?_)
    (ae_le_set.2 (p1fm_null e s hs))
  rintro _ ⟨w, hw, rfl⟩
  exact e.map_source hw.1

/-- **The integral does not depend on the chart.**  Let `e` be a chart of `S²` which is positive for
the complex orientation, and `α` a `2`-form vanishing off the domain of `e`.  Then `∫_{S²} α` is the
integral over the target of `e` of the coefficient of `α` in `e`. -/
theorem p1fmInt_eq_chart (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2) (hp : P1fmPos e)
    {α : ManifoldForm 𝓘(ℝ, E2) S2 2} (h0 : ∀ w ∉ e.source, α w = 0) :
    p1fmInt α = ∫ y in e.target, p1fmCf e α y := by
  have hn : ((-1 : ℝ)) ^ 2 = 1 := by norm_num
  have h := (p1fmCf_integral_eq he (p1fmCh_mem (-1) hn) hp (p1fmCh_pos (-1) hn) α).1
  rw [setIntegral_congr_set (p1fm_ae e (-1) hn)] at h
  rw [h, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rfl
  · intro y hy
    refine p1fmCf_eq_zero _ (h0 _ fun hw => hy ⟨t4fChi.symm y, ⟨hw, ?_⟩, ?_⟩)
    · exact t4fChi.map_target (by rw [t4fChi_target]; trivial)
    · exact t4fChi.right_inv (by rw [t4fChi_target]; trivial)

/-- In particular either stereographic chart may be used, for every `α`. -/
theorem p1fmInt_eq_ch (s : ℝ) (hs : s ^ 2 = 1) (α : ManifoldForm 𝓘(ℝ, E2) S2 2) :
    p1fmInt α = ∫ y, p1fmCf (p1fmCh s hs) α y := by
  have hn : ((-1 : ℝ)) ^ 2 = 1 := by norm_num
  have h := (p1fmCf_integral_eq (p1fmCh_mem (-1) hn) (p1fmCh_mem s hs) (p1fmCh_pos (-1) hn)
    (p1fmCh_pos s hs) α).1
  rw [setIntegral_congr_set (p1fm_ae _ s hs), inter_comm,
    setIntegral_congr_set (p1fm_ae _ (-1) hn), p1fmCh_target, p1fmCh_target, setIntegral_univ,
    setIntegral_univ] at h
  exact h

/-- **The coefficient of a smooth `2`-form in a stereographic chart is integrable.** -/
theorem p1fmCf_integrable (s : ℝ) (hs : s ^ 2 = 1) {α : ManifoldForm 𝓘(ℝ, E2) S2 2}
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α) : Integrable (p1fmCf (p1fmCh s hs) α) := by
  -- a form with support in the domain of one stereographic chart
  have key : ∀ (s' : ℝ) (hs' : s' ^ 2 = 1) (K : Set S2), IsClosed K → K ⊆ (p1fmCh s' hs').source →
      ∀ α : ManifoldForm 𝓘(ℝ, E2) S2 2, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α →
      (∀ w ∉ K, α w = 0) → Integrable (p1fmCf (p1fmCh s hs) α) := by
    intro s' hs' K hK hKs α hα h0
    have h1 : Integrable (p1fmCf (p1fmCh s' hs') α) :=
      (p1fmCf_contDiff (p1fmCh_mem s' hs') (p1fmCh_target s' hs') hα).continuous
        |>.integrable_of_hasCompactSupport (p1fm_hasCompactSupport _ hK hKs
          (fun y hy => p1fmCf_eq_zero _ (h0 _ hy)) (p1fmCh_target s' hs'))
    have h2 := (p1fmCf_integral_eq (p1fmCh_mem s hs) (p1fmCh_mem s' hs') (p1fmCh_pos s hs)
      (p1fmCh_pos s' hs') α).2 h1.integrableOn
    have h3 := h2.congr_set_ae (p1fm_ae _ s' hs').symm
    rwa [p1fmCh_target, integrableOn_univ] at h3
  have h1 := key (-1) (by norm_num) p1fmKm p1fmKm_closed p1fmKm_subset _ (p1fm_smooth_left hα)
    (fun w hw => by change p1fmRho w • α w = 0; rw [p1fmRho_eq_zero hw, zero_smul])
  have h2 := key 1 (by norm_num) p1fmKp p1fmKp_closed p1fmKp_subset _ (p1fm_smooth_right hα)
    (fun w hw => by change (1 - p1fmRho w) • α w = 0; rw [p1fmRho_eq_one hw, zero_smul])
  have h3 := h1.add h2
  rw [← p1fm_split α]
  exact h3

/-! ## 7. Linearity and normalisation -/

theorem p1fmInt_add {α β : ManifoldForm 𝓘(ℝ, E2) S2 2}
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α)
    (hβ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ β) :
    p1fmInt (α + β) = p1fmInt α + p1fmInt β :=
  integral_add (p1fmCf_integrable (-1) (by norm_num) hα) (p1fmCf_integrable (-1) (by norm_num) hβ)

theorem p1fmInt_smul (c : ℝ) (α : ManifoldForm 𝓘(ℝ, E2) S2 2) :
    p1fmInt (c • α) = c * p1fmInt α :=
  integral_const_mul c _

/-- **The integral through a partition of unity**: for finitely many positive charts `e_j` and
smooth functions `ρ_j` vanishing off the domain of `e_j` with `∑ ρ_j = 1`,
`∫_{S²} α = ∑_j ∫_{e_j} ρ_j α`. -/
theorem p1fmInt_eq_sum {ι : Type*} (u : Finset ι) (e : ι → OpenPartialHomeomorph S2 E2)
    (he : ∀ j ∈ u, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2) (hp : ∀ j ∈ u, P1fmPos (e j))
    (ρ : ι → S2 → ℝ) (hρ : ∀ j ∈ u, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (ρ j))
    (h0 : ∀ j ∈ u, ∀ w ∉ (e j).source, ρ j w = 0) (h1 : ∀ w, ∑ j ∈ u, ρ j w = 1)
    {α : ManifoldForm 𝓘(ℝ, E2) S2 2} (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α) :
    p1fmInt α = ∑ j ∈ u, ∫ y in (e j).target,
      ρ j ((e j).symm y) * p1fmCf (e j) α y := by
  have h2 : p1fmInt α = ∑ j ∈ u, p1fmInt (ManifoldForm.smulFun (ρ j) α) := by
    have h3 := integral_finsetSum (μ := (volume : Measure E2)) u
      (f := fun j => p1fmCf t4fChi (ManifoldForm.smulFun (ρ j) α))
      (fun j hj => p1fmCf_integrable (-1) (by norm_num) (hα.smulFun le_rfl (hρ j hj)))
    refine Eq.trans ?_ h3
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [p1fmCf_smulFun]
    rw [← Finset.sum_mul, h1, one_mul]
  rw [h2]
  refine Finset.sum_congr rfl fun j hj => ?_
  refine p1fmInt_eq_chart (he j hj) (hp j hj) fun w hw => ?_
  change ρ j w • α w = 0
  rw [h0 j hj w hw, zero_smul]

/-- The coefficient of the form `αᵢ` of disc data in `χ̂` is the bump `βᵢ`. -/
theorem p1fmCf_alpha (D : P1DiscData) (i : Fin 3) (y : E2) :
    p1fmCf t4fChi (D.alpha i) y = D.β i y := by
  have hy : y ∈ t4fChi.target := by rw [t4fChi_target]; trivial
  have h := D.alpha_frame i (t4fChi.map_target hy)
  rw [t4fChi.right_inv hy] at h
  exact h

/-- **`∫_{S²} αᵢ = 1` for disc data.** -/
theorem p1fmInt_alpha (D : P1DiscData) (i : Fin 3) : p1fmInt (D.alpha i) = 1 := by
  rw [← D.β_integral i]
  exact integral_congr_ae (Eventually.of_forall fun y => p1fmCf_alpha D i y)

/-! ## 8. The integral as `∫ f dμ` for the area measure -/

/-- The coefficient `ω = a dy¹ ∧ dy²` of the area form in `χ̂`. -/
def p1fmDens (y : E2) : ℝ := p1fmCf t4fChi p1fmOm y

lemma p1fmDens_pos (y : E2) : 0 < p1fmDens y := by
  have hy : y ∈ t4fChi.target := by rw [t4fChi_target]; trivial
  have h := p1fmCf_om t4fChi (t4fChi.map_target hy)
  rw [t4fChi.right_inv hy] at h
  exact lt_of_lt_of_eq (p1fmCh_pos (-1) (by norm_num) _ (t4fChi.map_target hy)) h.symm

/-- A `2`-form is smooth if its coefficients in the charts are. -/
lemma p1fm_contMDiff_of_cf {α : ManifoldForm 𝓘(ℝ, E2) S2 2}
    (h : ∀ x : S2, ContDiffOn ℝ ∞ (p1fmCf (chartAt E2 x) α) (extChartAt 𝓘(ℝ, E2) x).target) :
    ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α := fun x =>
  ((h x).smul (contDiffOn_const (c := p1Det p1Basis2))).congr
    fun y _ => p1fm_eq_co_det (ManifoldForm.chartForm 𝓘(ℝ, E2) (chartAt E2 x) α y)

lemma p1fmOm_contMDiff : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ p1fmOm := by
  refine p1fm_contMDiff_of_cf fun x => ?_
  have h : ∀ y, p1fmCf (chartAt E2 x) p1fmOm y =
      inChart omS2Map x y (p1Basis2 0) (p1Basis2 1) := fun y =>
    p1fmOm_apply ((chartAt E2 x).symm y) _
  rw [show p1fmCf (chartAt E2 x) p1fmOm = _ from funext h]
  exact (((contDiff_inChart_omS2Map x).clm_apply contDiff_const).clm_apply
    contDiff_const).contDiffOn

/-- **The area `∫_{S²} ω` is positive**: `p1fmInt` is the integral for the orientation of `ω`, the
complex orientation of `S²`. -/
theorem p1fmInt_om_pos : 0 < p1fmInt p1fmOm := by
  refine (integral_pos_iff_support_of_nonneg (fun y => (p1fmDens_pos y).le)
    (p1fmCf_integrable (-1) (by norm_num) p1fmOm_contMDiff)).2 ?_
  have h : support p1fmDens = univ :=
    eq_univ_of_forall fun y => (p1fmDens_pos y).ne'
  rw [h]
  exact isOpen_univ.measure_pos volume univ_nonempty

/-- **The area measure of `S²`**: the image under `χ̂⁻¹` of `a(y) dy`, `ω = a dy¹ ∧ dy²`. -/
def p1fmMu : Measure S2 :=
  (volume.withDensity fun y => ENNReal.ofReal (p1fmDens y)).map t4fChi.symm

/-- **For `α = f · ω` the integral is `∫ f dμ`.** -/
theorem p1fmInt_eq_integral_mu {f : S2 → ℝ} (hf : Measurable f) :
    p1fmInt (ManifoldForm.smulFun f p1fmOm) = ∫ w, f w ∂p1fmMu := by
  have hsm : Continuous (t4fChi.symm : E2 → S2) := by
    have := t4fChi.continuousOn_symm
    rwa [t4fChi_target, continuousOn_univ] at this
  have hd : Measurable p1fmDens :=
    (p1fmCf_contDiff t4fChi_mem t4fChi_target p1fmOm_contMDiff).continuous.measurable
  rw [p1fmMu, integral_map hsm.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [p1fmCf_smulFun, ENNReal.toReal_ofReal (p1fmDens_pos y).le, smul_eq_mul, mul_comm]
  rfl

end GWMemoir
