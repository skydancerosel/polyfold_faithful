import SFT.MarkedInvariance.FormSplitUnion

/-!
# The form on the value of the sphere, in the chart

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§4.4 and 9.4.

* `valueRep_eq`: the form `valueRep` is `3` times the expression of `η` in the chart of `Q`.
* `valueRep_eq_zero`: it is `0` at the values `q` with `η q = 0`.
* `continuousAt_valueRep`, **`valueRep_ne_zero`**: for a smooth form of the degree `dim Q` the density is continuous, and it is not `0` at the point of the chart at `q` if `η q ≠ 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization Polyfold.MPolyfold

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] {k m : ℕ}

set_option maxHeartbeats 800000 in
-- the model of the chart is unfolded
/-- The reading of the family of `η` in the chart at `q₁` is the expression of `η` in this chart. -/
theorem chartRep_eq (q₁ : Q) (η : ManifoldForm 𝓘(ℝ, E) Q m) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) q₁).target) (w : Fin m → E) :
    (exists_chartRep (isChart_valueMChart q₁) (formFamily Homeomorph.ulift.{1} η : FormFam (QPoly E Q) m)).choose z w = ManifoldForm.chartForm 𝓘(ℝ, E) (chartAt E q₁) η z w := by
  have hφ := isChart_valueMChart (E := E) q₁
  have hspec := (exists_chartRep hφ (formFamily Homeomorph.ulift.{1} η : FormFam (QPoly E Q) m)).choose_spec
  let q : ((valueMChart (E := E) q₁).model.E.whitney m) 0 := ScBanach.whitneyMk (E := (valueMChart (E := E) q₁).model.E) (show E from z) (show Fin m → E from w)
  have hz' : (show (valueMChart (E := E) q₁).model.E 1 from z) ∈ (valueMChart (E := E) q₁).model.E.lvlSet (valueMChart (E := E) q₁).model.O 1 := by
    change (ScBanach.const E).toBase 1 z ∈ (extChartAt 𝓘(ℝ, E) q₁).target
    rw [ScBanach.const_toBase]; exact hz
  have hT : IsOpen (extChartAt 𝓘(ℝ, E) q₁).target := isOpen_extChartAt_target q₁
  have hO : IsRelOpenInQuadrant (valueMChart (E := E) q₁).model.E (valueMChart (E := E) q₁).model.C (valueMChart (E := E) q₁).model.O :=
    ⟨isPartialQuadrant_univ _, _, hT, (inter_univ _).symm⟩
  have hq : q ∈ retractWhitney (valueMChart (E := E) q₁).model.E (valueMChart (E := E) q₁).model.C (valueMChart (E := E) q₁).model.O m := by
    rw [retractWhitney_of_isRelOpen hO]
    exact ScBanach.mem_whitneySet.2 hz'
  have hv : ScBanach.whitneyVec q = w := ScBanach.whitneyVec_mk _ _
  have h1 := chartForm_formFamily (I := 𝓘(ℝ, E)) Homeomorph.ulift.{1} η (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) q₁) hq
  refine Eq.trans ?_ (h1.trans (congrArg (ManifoldForm.chartForm 𝓘(ℝ, E) (chartAt E q₁) η z) hv))
  refine Eq.trans ?_ (dif_pos hq).symm
  refine Eq.trans ?_ (hspec _ (chartPoint_mem_source hφ hq.1) _)
  refine congrArg₂ (fun a b => (exists_chartRep hφ (formFamily Homeomorph.ulift.{1} η : FormFam (QPoly E Q) m)).choose a b) ?_ (funext fun i => ?_)
  · rw [levelVal_chartPoint]
    exact (ScBanach.const_toBase E 1 z).symm.trans ((valueMChart (E := E) q₁).apply_symm_apply hq.1).symm
  · change w i = (tangentChartMap hφ (TangentSpace.mk (TangentPre.ofVec hφ (hq.2 i)))).2
    rw [tangentChartMap_mk_ofVec]
    exact (congrFun hv i).symm

/-- **The form `valueRep` in the chart.** -/
theorem valueRep_eq (e : E ≃L[ℝ] Par k) (q₁ : Q) (η : ManifoldForm 𝓘(ℝ, E) Q m) {t : Par k} (ht : e.symm t ∈ (extChartAt 𝓘(ℝ, E) q₁).target) (v : Fin m → Par k) :
    valueRep e q₁ η t v = 3 * ManifoldForm.chartForm 𝓘(ℝ, E) (chartAt E q₁) η (e.symm t) fun i => e.symm (v i) :=
  congrArg ((3 : ℝ) * ·) (chartRep_eq q₁ η ht fun i => e.symm (v i))

theorem symm_valueChart_mem (e : E ≃L[ℝ] Par k) (q₁ : Q) {q : Q} (hq : q ∈ (chartAt E q₁).source) : e.symm (valueChart e q₁ q) ∈ (extChartAt 𝓘(ℝ, E) q₁).target ∧ (extChartAt 𝓘(ℝ, E) q₁).symm (e.symm (valueChart e q₁ q)) = q := by
  have h : q ∈ (extChartAt 𝓘(ℝ, E) q₁).source := by rwa [extChartAt_source]
  rw [valueChart, e.symm_apply_apply]
  exact ⟨(extChartAt 𝓘(ℝ, E) q₁).map_source h, (extChartAt 𝓘(ℝ, E) q₁).left_inv h⟩

/-- The form is `0` in the chart at the values where `η` is `0`. -/
theorem valueRep_eq_zero (e : E ≃L[ℝ] Par k) (q₁ : Q) (η : ManifoldForm 𝓘(ℝ, E) Q m) {q : Q} (hq : q ∈ (chartAt E q₁).source) (h0 : η q = 0) : valueRep e q₁ η (valueChart e q₁ q) = 0 := by
  obtain ⟨h1, h2⟩ := symm_valueChart_mem e q₁ hq
  ext v
  rw [valueRep_eq e q₁ η h1, ManifoldForm.chartForm_apply]
  have h3 : η (((chartAt E q₁).extend 𝓘(ℝ, E)).symm (e.symm (valueChart e q₁ q))) = 0 := by
    have h4 : ((chartAt E q₁).extend 𝓘(ℝ, E)).symm (e.symm (valueChart e q₁ q)) = q := h2
    rw [h4, h0]
  rw [h3]
  exact mul_zero _

/-- The density of `valueRep` is continuous at the points of the chart. -/
theorem continuousAt_valueRep (e : E ≃L[ℝ] Par k) (q₁ : Q) (η : ManifoldForm 𝓘(ℝ, E) Q m) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η) {q : Q} (hq : q ∈ (chartAt E q₁).source) (v : Fin m → Par k) : ContinuousAt (fun t => valueRep e q₁ η t v) (valueChart e q₁ q) := by
  have h1 := symm_valueChart_mem e q₁ hq
  have hO : IsOpen (extChartAt 𝓘(ℝ, E) q₁).target := isOpen_extChartAt_target q₁
  have h2 : ContinuousAt (fun z => ManifoldForm.chartForm 𝓘(ℝ, E) (chartAt E q₁) η z fun i => e.symm (v i)) (e.symm (valueChart e q₁ q)) :=
    (contDiffOn_alt_eval (v := fun _ i => e.symm (v i)) (hη q₁) fun i => contDiff_const).continuousOn.continuousAt (hO.mem_nhds h1.1)
  have h3 : ContinuousAt (fun t => 3 * ManifoldForm.chartForm 𝓘(ℝ, E) (chartAt E q₁) η (e.symm t) fun i => e.symm (v i)) (valueChart e q₁ q) :=
    continuousAt_const.mul (ContinuousAt.comp (g := fun z => ManifoldForm.chartForm 𝓘(ℝ, E) (chartAt E q₁) η z fun i => e.symm (v i)) h2 e.symm.continuous.continuousAt)
  refine h3.congr ?_
  filter_upwards [(hO.preimage e.symm.continuous).mem_nhds h1.1] with t ht
  exact (valueRep_eq e q₁ η ht v).symm

/-- **The density is not `0` at the point of the chart at `q`** if `η q ≠ 0`. -/
theorem valueRep_ne_zero (e : E ≃L[ℝ] Par k) (q : Q) (η : ManifoldForm 𝓘(ℝ, E) Q k) (h0 : η q ≠ 0) : valueRep e q η (valueChart e q q) (parBasis k) ≠ 0 := by
  classical
  intro h1
  rw [valueRep_eq e q η (symm_valueChart_mem e q (mem_chart_source E q)).1, valueChart, e.symm_apply_apply, ManifoldForm.chartForm_extChartAt_self] at h1
  have h2 : η q (fun i => e.symm (parBasis k i)) = 0 := (mul_eq_zero.1 h1).resolve_left (by norm_num)
  refine h0 (ContinuousAlternatingMap.toAlternatingMap_injective (Module.Basis.ext_alternating ((parBasis k).map e.symm.toLinearEquiv) fun v hv => ?_))
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv)
  have h3 := (η q).toAlternatingMap.map_perm (fun i => e.symm (parBasis k i)) σ
  refine Eq.trans h3 ?_
  rw [show (η q).toAlternatingMap (fun i => e.symm (parBasis k i)) = 0 from h2, smul_zero]
  rfl

end SFT
