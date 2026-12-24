import GWMemoir.LocalAdditionDiffeo

/-!
# Charts, metric and uniform radius for the exponential map (Memoir Definition 3.6 (2)–(3))

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, pp. 62–63, and
Definition 3.6 (2)–(3), p. 65, for an arbitrary closed (compact, Hausdorff, smooth,
finite-dimensional) manifold `Q`.

Main results.

* `tangentChart e`: the chart `(q, v) ↦ (e(q), Te(q) v)` of `TQ` induced by a smooth chart `e` of
  `Q`, smooth in both directions (`contMDiffOn_tangentChart`, `contMDiffOn_tangentChart_symm`).
* `exists_disjoint_charts` (Definition 3.6 (2)): for a finite `W ⊂ Q` and neighbourhoods `U(w)`,
  smooth charts `ψ_w : (R(w), w) → (E, 0)` onto `E`, with pairwise disjoint closures of the domains
  and `closure R(w) ⊂ U(w)`.
* `exists_metric_isFlatOver` (Definition 3.6 (3)): a smooth Riemannian metric on `Q` which over
  every `R_r(w)` is the pull-back of the Euclidean metric by `ψ_w`.
* `metricNorm g`: the length `|v|_g` as a continuous function on `TQ`, with convex discs
  (`convex_metricNorm_lt`).
* `exists_radius`: a neighbourhood of the zero section contains `{|v|_g < ε}` for some `ε > 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option autoImplicit false

open scoped Manifold ContDiff ENNReal
open Set Function Bundle Topology Filter

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. Smooth charts and the induced coordinates of the tangent bundle -/

section TangentChart

variable {e : OpenPartialHomeomorph Q E}

/-- The derivative `Te(q) : T_q Q → E` of a chart, as a map between the model spaces. -/
def dchart (e : OpenPartialHomeomorph Q E) (q : Q) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e q

/-- The derivative of the inverse of a chart. -/
def dchartSymm (e : OpenPartialHomeomorph Q E) (a : E) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm a

theorem mdifferentiable_of_mem (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) :
    e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩

theorem dchartSymm_dchart (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {q : Q}
    (hq : q ∈ e.source) (v : E) : dchartSymm e (e q) (dchart e q v) = v :=
  congrArg (fun A : E →L[ℝ] E => A v) ((mdifferentiable_of_mem he).symm_comp_deriv hq)

theorem dchart_dchartSymm (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {a : E}
    (ha : a ∈ e.target) (b : E) : dchart e (e.symm a) (dchartSymm e a b) = b :=
  congrArg (fun A : E →L[ℝ] E => A b) ((mdifferentiable_of_mem he).comp_symm_deriv ha)

theorem dchart_dchartSymm' (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {q : Q}
    (hq : q ∈ e.source) (b : E) : dchart e q (dchartSymm e (e q) b) = b := by
  have := dchart_dchartSymm he (e.map_source hq) b
  rwa [e.left_inv hq] at this

/-- The derivative of a chart as a linear isomorphism. -/
def dchartEquiv (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {q : Q} (hq : q ∈ e.source) :
    E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (dchart e q) (dchartSymm e (e q))
    (dchartSymm_dchart he hq) (dchart_dchartSymm' he hq)

/-- The fibre coordinate `(q, v) ↦ Te(q) v` of a chart. -/
def vecCoord (e : OpenPartialHomeomorph Q E) (x : TangentBundle 𝓘(ℝ, E) Q) : E :=
  dchart e x.proj x.2

theorem vecCoord_mk (e : OpenPartialHomeomorph Q E) (q : Q) (v : E) :
    vecCoord e (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) = dchart e q v := rfl

theorem contMDiff_proj : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞
    (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) :=
  Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E))

theorem continuous_proj' : Continuous (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) :=
  contMDiff_proj.continuous

theorem isOpen_over (e : OpenPartialHomeomorph Q E) :
    IsOpen {x : TangentBundle 𝓘(ℝ, E) Q | x.proj ∈ e.source} :=
  e.open_source.preimage continuous_proj'

theorem contMDiffOn_vecCoord (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) :
    ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ (vecCoord e)
      {x : TangentBundle 𝓘(ℝ, E) Q | x.proj ∈ e.source} := by
  have h := (contMDiffOn_of_mem_maximalAtlas he).contMDiffOn_tangentMapWithin (m := ∞)
    (by simp) e.open_source.uniqueMDiffOn
  have h2 := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) E 𝓘(ℝ, E)).comp_contMDiffOn h
  refine h2.congr fun x hx => ?_
  change _ = mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e e.source x.proj x.2
  rw [mfderivWithin_of_isOpen e.open_source hx]
  rfl

theorem contMDiffOn_baseCoord (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) :
    ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ (fun x : TangentBundle 𝓘(ℝ, E) Q => e x.proj)
      {x : TangentBundle 𝓘(ℝ, E) Q | x.proj ∈ e.source} :=
  (contMDiffOn_of_mem_maximalAtlas he).comp contMDiff_proj.contMDiffOn (fun _ hx => hx)

theorem contMDiffOn_tangentSymm (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) :
    ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E).tangent ∞
      (fun z : E × E => (⟨e.symm z.1, dchartSymm e z.1 z.2⟩ : TangentBundle 𝓘(ℝ, E) Q))
      (e.target ×ˢ univ) := by
  have h := (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffOn_tangentMapWithin (m := ∞)
    (by simp) e.open_target.uniqueMDiffOn
  have h2 := h.comp (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, E))
    (n := ∞)).contMDiffOn (s := {z : ModelProd E E | z.1 ∈ e.target}) (fun z hz => hz)
  have h3 : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞
      (fun z : ModelProd E E =>
        (⟨e.symm z.1, dchartSymm e z.1 z.2⟩ : TangentBundle 𝓘(ℝ, E) Q))
      {z : ModelProd E E | z.1 ∈ e.target} := by
    refine h2.congr fun z hz => ?_
    change _ = (⟨e.symm z.1, mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm e.target z.1 z.2⟩ :
      TangentBundle 𝓘(ℝ, E) Q)
    rw [mfderivWithin_of_isOpen e.open_target hz]
    rfl
  rw [modelWithCornersSelf_prod]
  exact h3.mono fun z hz => hz.1

/-- The chart `(q, v) ↦ (e(q), Te(q) v)` of `TQ` induced by a smooth chart `e` of `Q`. -/
def tangentChart (e : OpenPartialHomeomorph Q E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) :
    OpenPartialHomeomorph (TangentBundle 𝓘(ℝ, E) Q) (E × E) where
  toFun x := (e x.proj, vecCoord e x)
  invFun z := ⟨e.symm z.1, dchartSymm e z.1 z.2⟩
  source := {x | x.proj ∈ e.source}
  target := e.target ×ˢ univ
  map_source' x hx := ⟨e.map_source hx, mem_univ _⟩
  map_target' z hz := e.map_target hz.1
  left_inv' := by
    rintro ⟨q, v⟩ hx
    have h1 : e.symm (e q) = q := e.left_inv hx
    have h2 : dchartSymm e (e q) (dchart e q v) = v := dchartSymm_dchart he hx v
    change (⟨e.symm (e q), dchartSymm e (e q) (dchart e q v)⟩ : TangentBundle 𝓘(ℝ, E) Q) = _
    rw [h2, h1]
  right_inv' z hz := Prod.ext (e.right_inv hz.1) (dchart_dchartSymm he hz.1 z.2)
  open_source := isOpen_over e
  open_target := e.open_target.prod isOpen_univ
  continuousOn_toFun :=
    (contMDiffOn_baseCoord he).continuousOn.prodMk (contMDiffOn_vecCoord he).continuousOn
  continuousOn_invFun := (contMDiffOn_tangentSymm he).continuousOn

theorem contMDiffOn_tangentChart (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) :
    ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E × E) ∞ (tangentChart e he) (tangentChart e he).source :=
  (contMDiffOn_baseCoord he).prodMk_space (contMDiffOn_vecCoord he)

theorem contMDiffOn_tangentChart_symm (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) :
    ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E).tangent ∞ (tangentChart e he).symm
      (tangentChart e he).target := contMDiffOn_tangentSymm he

end TangentChart

/-! ## 2. The charts of Definition 3.6 (2) -/

section Charts

/-- A chart `e` followed by the smooth bijection of the ball `B_r(c)` onto `E`; its domain is
`e⁻¹(B_r(c))`. -/
def ballChart (e : OpenPartialHomeomorph Q E) (c : E) (r : ℝ) : OpenPartialHomeomorph Q E :=
  e.trans (OpenPartialHomeomorph.univBall c r).symm

variable {e : OpenPartialHomeomorph Q E}

theorem ballChart_source (e : OpenPartialHomeomorph Q E) (c : E) {r : ℝ} (hr : 0 < r) :
    (ballChart e c r).source = e.source ∩ e ⁻¹' Metric.ball c r := by
  simp [ballChart, OpenPartialHomeomorph.univBall_target c hr]

theorem ballChart_target (e : OpenPartialHomeomorph Q E) (c : E) {r : ℝ} (hr : 0 < r)
    (h : Metric.ball c r ⊆ e.target) : (ballChart e c r).target = univ := by
  rw [ballChart, OpenPartialHomeomorph.trans_target, eq_univ_iff_forall]
  intro x
  refine ⟨by simp, h ?_⟩
  have := (OpenPartialHomeomorph.univBall c r).map_source (x := x) (by simp)
  rwa [OpenPartialHomeomorph.univBall_target c hr] at this

theorem ballChart_mem (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (c : E) {r : ℝ}
    (hr : 0 < r) : ballChart e c r ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (OpenPartialHomeomorph.univBall c r).symm
        (Metric.ball c r) :=
      contMDiffOn_iff_contDiffOn.2 OpenPartialHomeomorph.contDiffOn_univBall_symm
    rw [ballChart_source e c hr]
    exact h2.comp ((contMDiffOn_of_mem_maximalAtlas he).mono inter_subset_left)
      (fun x hx => hx.2)
  · have h2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (OpenPartialHomeomorph.univBall c r) :=
      contMDiff_iff_contDiff.2 OpenPartialHomeomorph.contDiff_univBall
    exact (contMDiffOn_symm_of_mem_maximalAtlas he).comp h2.contMDiffOn (fun x hx => hx.2)

theorem ballChart_center (e : OpenPartialHomeomorph Q E) (q : Q) (r : ℝ) :
    ballChart e (e q) r q = 0 := by
  simp [ballChart]

/-- A smooth chart centred at `q`, onto `E`, with the closure of its domain inside a given
neighbourhood of `q`. -/
theorem exists_chart_onto [T2Space Q] (q : Q) {N : Set Q} (hN : N ∈ 𝓝 q) :
    ∃ ψ : OpenPartialHomeomorph Q E, ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q ∧
      q ∈ ψ.source ∧ ψ q = 0 ∧ ψ.target = univ ∧ closure ψ.source ⊆ N := by
  have : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace E Q
  obtain ⟨N', hN', hc, hsub⟩ := exists_mem_nhds_isClosed_subset hN
  set e := chartAt E q
  have hq : q ∈ e.source := mem_chart_source E q
  have h1 : e.target ∩ e.symm ⁻¹' N' ∈ 𝓝 (e q) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hq))
      ((e.continuousAt_symm (e.map_source hq)).preimage_mem_nhds (by rwa [e.left_inv hq]))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨ballChart e (e q) r, ballChart_mem (IsManifold.chart_mem_maximalAtlas q) _ hr, ?_,
    ballChart_center e q r, ballChart_target e _ hr (hball.trans inter_subset_left), ?_⟩
  · rw [ballChart_source _ _ hr]; exact ⟨hq, Metric.mem_ball_self hr⟩
  · refine (closure_minimal ?_ hc).trans hsub
    rw [ballChart_source _ _ hr]
    rintro x ⟨hx, hxr⟩
    have := (hball hxr).2
    rwa [mem_preimage, e.left_inv hx] at this

/-- **Memoir Definition 3.6 (2).** For a finite set `W ⊂ Q` and neighbourhoods `U(w)` there are
smooth charts `ψ_w : (R(w), w) → (E, 0)` onto `E`, with `closure R(w) ⊂ U(w)`, and with pairwise
disjoint closures of the domains. -/
theorem exists_disjoint_charts [T2Space Q] (W : Finset Q) (U : Q → Set Q)
    (hU : ∀ w ∈ W, U w ∈ 𝓝 w) :
    ∃ ψ : Q → OpenPartialHomeomorph Q E,
      (∀ w ∈ W, ψ w ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) ∧
      (∀ w ∈ W, w ∈ (ψ w).source ∧ ψ w w = 0) ∧ (∀ w ∈ W, (ψ w).target = univ) ∧
      (∀ w ∈ W, closure (ψ w).source ⊆ U w) ∧
      ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → Disjoint (closure (ψ w).source) (closure (ψ w').source) := by
  classical
  obtain ⟨V, hV, hVd⟩ := W.finite_toSet.t2_separation
  have h : ∀ w : Q, ∃ ψ : OpenPartialHomeomorph Q E,
      ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q ∧ w ∈ ψ.source ∧ ψ w = 0 ∧ ψ.target = univ ∧
        (w ∈ W → closure ψ.source ⊆ U w ∩ V w) := by
    intro w
    by_cases hw : w ∈ W
    · obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_chart_onto (E := E) w
        (inter_mem (hU w hw) ((hV w).2.mem_nhds (hV w).1))
      exact ⟨ψ, h1, h2, h3, h4, fun _ => h5⟩
    · obtain ⟨ψ, h1, h2, h3, h4, -⟩ := exists_chart_onto (E := E) w univ_mem
      exact ⟨ψ, h1, h2, h3, h4, fun h => absurd h hw⟩
  choose ψ h1 h2 h3 h4 h5 using h
  refine ⟨ψ, fun w _ => h1 w, fun w _ => ⟨h2 w, h3 w⟩, fun w _ => h4 w,
    fun w hw => (h5 w hw).trans inter_subset_left, fun w hw w' hw' hne => ?_⟩
  exact (hVd hw hw' hne).mono ((h5 w hw).trans inter_subset_right)
    ((h5 w' hw').trans inter_subset_right)

/-- The closed ball `ψ⁻¹(closedBall 0 r)` of a chart onto `E` is compact. -/
theorem isCompact_chartBall {ψ : OpenPartialHomeomorph Q E} (hψ : ψ.target = univ) (r : ℝ) :
    IsCompact {q | q ∈ ψ.source ∧ ‖ψ q‖ ≤ r} := by
  have h : {q | q ∈ ψ.source ∧ ‖ψ q‖ ≤ r} = ψ.symm '' Metric.closedBall 0 r := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨ψ q, by simpa using h2, ψ.left_inv h1⟩
    · rintro ⟨a, ha, rfl⟩
      have hat : a ∈ ψ.target := by rw [hψ]; trivial
      exact ⟨ψ.map_target hat, by rw [ψ.right_inv hat]; simpa using ha⟩
  rw [h]
  refine (isCompact_closedBall 0 r).image_of_continuousOn (ψ.continuousOn_symm.mono ?_)
  rw [hψ]; exact subset_univ _

theorem isOpen_chartBall (ψ : OpenPartialHomeomorph Q E) (r : ℝ) :
    IsOpen {q | q ∈ ψ.source ∧ ‖ψ q‖ < r} :=
  ψ.continuousOn.norm.isOpen_inter_preimage ψ.open_source isOpen_Iio

end Charts

/-! ## 3. A Riemannian metric that is flat in given charts -/

section Metric

variable {e : OpenPartialHomeomorph Q E}

/-- The pull-back of the Euclidean metric by a chart. -/
def flatForm (e : OpenPartialHomeomorph Q E) (q : Q) :
    TangentSpace 𝓘(ℝ, E) q →L[ℝ] TangentSpace 𝓘(ℝ, E) q →L[ℝ] ℝ :=
  ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp (dchart e q) (dchart e q) : E →L[ℝ] E →L[ℝ] ℝ)

theorem flatForm_apply (e : OpenPartialHomeomorph Q E) (q : Q) (v w : TangentSpace 𝓘(ℝ, E) q) :
    flatForm e q v w = inner ℝ (dchart e q v) (dchart e q w) := rfl

theorem contMDiffOn_flatForm (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun q : Q => TangentSpace 𝓘(ℝ, E) q →L[ℝ] TangentSpace 𝓘(ℝ, E) q →L[ℝ] ℝ)
        q (flatForm e q)) e.source := by
  intro q₀ hq₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hD := (contMDiffAt_of_mem_maximalAtlas he hq₀).mfderiv_const (m := ∞) (by simp)
  have hB : ContDiff ℝ ∞ (fun A : E →L[ℝ] E =>
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp A A)) := by
    have : (fun A : E →L[ℝ] E => ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp A A)) =
        fun A => (((ContinuousLinearMap.compL ℝ E E ℝ).flip A).comp
          ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp A)) := by
      funext A; ext v w; rfl
    rw [this]
    exact ((ContinuousLinearMap.compL ℝ E E ℝ).flip.contDiff).clm_comp
      (contDiff_const.clm_comp contDiff_id)
  refine (hB.contDiffAt.contMDiffAt.comp q₀ hD).congr_of_eventuallyEq ?_
  filter_upwards [chart_source_mem_nhds E q₀] with q hq
  have hb : q ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) q₀).baseSet := by simpa using hq
  ext v w
  rw [inCoordinates_apply_eq₂ hb hb (by simp)]
  simp only [comp_apply, ContinuousLinearMap.bilinearComp_apply, inTangentCoordinates, id]
  have hc : ∀ u : E, ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) E
      (TangentSpace 𝓘(ℝ, E)) q₀ q (e q₀) (e q) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e q) u =
      dchart e q ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) q₀).symm q u) := by
    intro u
    rw [ContinuousLinearMap.inCoordinates_eq hb
      (by rw [TangentBundle.trivializationAt_baseSet, chartAt_self_eq]; trivial)]
    simp [dchart]
    rfl
  rw [hc, hc]
  simp [flatForm_apply]

/-- A positive definite bilinear form on a finite-dimensional space has bounded unit ball. -/
theorem isVonNBounded_of_pos (b : E →L[ℝ] E →L[ℝ] ℝ) (hb : ∀ v : E, v ≠ 0 → 0 < b v v) :
    Bornology.IsVonNBounded ℝ {v : E | b v v < 1} := by
  obtain ⟨c, hc, hbc⟩ : ∃ c > 0, ∀ v : E, c * ‖v‖ ^ 2 ≤ b v v := by
    have hcont : Continuous fun v : E => b v v := by fun_prop
    rcases (Metric.sphere (0 : E) 1).eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun v => ?_⟩
      have hv : v = 0 := by
        by_contra hv
        have : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : E) 1 := by
          simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
        rw [h] at this; exact this
      simp [hv]
    · obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn h hcont.continuousOn
      have hv0 : v₀ ≠ 0 := by rintro rfl; simp at hv₀
      refine ⟨b v₀ v₀, hb v₀ hv0, fun v => ?_⟩
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      have h1 : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hn]
      have h2 : b v₀ v₀ ≤ b (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin h1
      simp only [map_smul, smul_apply, smul_eq_mul] at h2
      have h3 : ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * b v v)) = b v v := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖v‖)]
  refine (NormedSpace.isVonNBounded_ball ℝ E (c⁻¹ + 1)).subset fun v hv => ?_
  have h1 : c * ‖v‖ ^ 2 < 1 := (hbc v).trans_lt hv
  have h2 : ‖v‖ ^ 2 < c⁻¹ := by
    rw [← one_div, lt_div_iff₀' hc]; exact h1
  have hi : 0 < c⁻¹ := inv_pos.2 hc
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg v]

/-- **Memoir Definition 3.6 (3), the metric.** On a compact Hausdorff `Q`, for charts `ψ_w` onto `E`
with disjoint domains and any `r`, there is a smooth Riemannian metric which over
`R_r(w) = ψ_w⁻¹(B_r(0))` is the pull-back of the Euclidean metric by `ψ_w`, for every `w ∈ W`. -/
theorem exists_metric_isFlatOver [CompactSpace Q] [T2Space Q] (W : Finset Q)
    (ψ : Q → OpenPartialHomeomorph Q E)
    (hψ : ∀ w ∈ W, ψ w ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (honto : ∀ w ∈ W, (ψ w).target = univ)
    (hdisj : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → Disjoint (ψ w).source (ψ w').source) (r : ℝ) :
    ∃ g : RiemMetric E Q, ∀ w ∈ W, IsFlatOver g (ψ w) r := by
  classical
  let V : Q → Type := fun q =>
    TangentSpace 𝓘(ℝ, E) q →L[ℝ] TangentSpace 𝓘(ℝ, E) q →L[ℝ] ℝ
  let t : ∀ q : Q, Set (V q) := fun q =>
    {b | (∀ v w, b v w = b w v) ∧ (∀ v, v ≠ 0 → 0 < b v v) ∧
      ∀ w ∈ W, q ∈ (ψ w).source → ‖ψ w q‖ < r → b = flatForm (ψ w) q}
  have ht : ∀ q, Convex ℝ (t q) := by
    intro q b hb b' hb' x y hx hy hxy
    refine ⟨fun v w => ?_, fun v hv => ?_, fun w hw hq hr => ?_⟩
    · change x * b v w + y * b' v w = x * b w v + y * b' w v
      rw [hb.1 v w, hb'.1 v w]
    · change 0 < x * b v v + y * b' v v
      have h1 := hb.2.1 v hv
      have h2 := hb'.2.1 v hv
      rcases hx.eq_or_lt with rfl | hx
      · have : y = 1 := by linarith
        subst this; linarith
      · have := mul_pos hx h1
        have := mul_nonneg hy h2.le
        linarith
    · rw [hb.2.2 w hw hq hr, hb'.2.2 w hw hq hr, ← add_smul, hxy, one_smul]
  have hflat : ∀ (e : OpenPartialHomeomorph Q E), e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q →
      ∀ q ∈ e.source, (∀ v w, flatForm e q v w = flatForm e q w v) ∧
        (∀ v, v ≠ 0 → 0 < flatForm e q v v) := by
    intro e he q hq
    refine ⟨fun v w => ?_, fun v hv => ?_⟩
    · rw [flatForm_apply, flatForm_apply, real_inner_comm]
    · rw [flatForm_apply]
      refine real_inner_self_pos.2 fun h0 => hv ?_
      have := dchartSymm_dchart he hq v
      rw [h0, map_zero] at this
      exact this.symm
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) 𝓘(ℝ, E) V t ht
    (by
      intro q
      by_cases hq : ∃ w ∈ W, q ∈ (ψ w).source
      · obtain ⟨w, hw, hqw⟩ := hq
        refine ⟨(ψ w).source, (ψ w).open_source.mem_nhds hqw, flatForm (ψ w),
          contMDiffOn_flatForm (hψ w hw), fun y hy =>
          ⟨(hflat _ (hψ w hw) y hy).1, (hflat _ (hψ w hw) y hy).2, fun w' hw' hy' _ => ?_⟩⟩
        by_cases hww : w = w'
        · rw [hww]
        · exact absurd hy' (disjoint_left.1 (hdisj w hw w' hw' hww) hy)
      · push Not at hq
        have hN : (⋂ w ∈ W, {y | y ∈ (ψ w).source ∧ ‖ψ w y‖ ≤ r}ᶜ) ∈ 𝓝 q := by
          rw [Finset.iInter_mem_sets]
          intro w hw
          exact (isCompact_chartBall (honto w hw) r).isClosed.isOpen_compl.mem_nhds
            fun h => hq w hw h.1
        refine ⟨_, inter_mem hN (chart_source_mem_nhds E q), flatForm (chartAt E q),
          (contMDiffOn_flatForm (IsManifold.chart_mem_maximalAtlas q)).mono inter_subset_right,
          fun y hy => ⟨(hflat _ (IsManifold.chart_mem_maximalAtlas q) y hy.2).1,
            (hflat _ (IsManifold.chart_mem_maximalAtlas q) y hy.2).2, fun w hw hyw hr => ?_⟩⟩
        exact absurd ⟨hyw, hr.le⟩ (mem_iInter₂.1 hy.1 w hw))
  refine ⟨⟨fun q => s q, fun q => (hs q).1, fun q => (hs q).2.1,
    fun q => isVonNBounded_of_pos (E := E) (s q) (hs q).2.1, s.contMDiff⟩, ?_⟩
  intro w hw p hp hr v v'
  change s p v v' = _
  rw [(hs p).2.2 w hw hp hr]
  rfl

/-- The length `|v|_g` of a tangent vector. -/
def metricNorm (g : RiemMetric E Q) (x : TangentBundle 𝓘(ℝ, E) Q) : ℝ :=
  √(g.inner x.proj x.2 x.2)

theorem metricNorm_nonneg (g : RiemMetric E Q) (x : TangentBundle 𝓘(ℝ, E) Q) :
    0 ≤ metricNorm g x := Real.sqrt_nonneg _

theorem metricNorm_zero (g : RiemMetric E Q) (q : Q) :
    metricNorm g (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) = 0 := by
  simp [metricNorm]

theorem continuous_metricNorm (g : RiemMetric E Q) : Continuous (metricNorm g) := by
  let _ : RiemannianBundle (fun x : Q => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : Q => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have h : Continuous (fun x : TangentBundle 𝓘(ℝ, E) Q => inner ℝ x.2 x.2) :=
    Continuous.inner_bundle (b := fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj)
      (v := fun x => x.2) (w := fun x => x.2) continuous_id continuous_id
  exact Real.continuous_sqrt.comp h

/-- Over `R_r(w)` the length for a metric flat there is `|Tψ_w(p) v|`. -/
theorem metricNorm_of_isFlatOver {g : RiemMetric E Q} {ψ : OpenPartialHomeomorph Q E} {r : ℝ}
    (h : IsFlatOver g ψ r) {x : TangentBundle 𝓘(ℝ, E) Q} (hx : x.proj ∈ ψ.source)
    (hr : ‖ψ x.proj‖ < r) : metricNorm g x = ‖vecCoord ψ x‖ := by
  rw [metricNorm, h _ hx hr, norm_eq_sqrt_real_inner]
  rfl

/-- The disc in `T_q Q` of radius `r` is convex. -/
theorem convex_metricNorm_lt (g : RiemMetric E Q) (q : Q) (r : ℝ) :
    Convex ℝ {v : TangentSpace 𝓘(ℝ, E) q |
      metricNorm g (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) < r} := by
  let _ : RiemannianBundle (fun x : Q => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : Q => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have h : {v : TangentSpace 𝓘(ℝ, E) q | metricNorm g (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) < r} =
      Metric.ball (0 : TangentSpace 𝓘(ℝ, E) q) r := by
    ext v
    rw [mem_ball_zero_iff, norm_eq_sqrt_real_inner]
    rfl
  rw [h]
  exact convex_ball _ _

/-- Near `q`, a neighbourhood `Ω` of `(q, 0)` contains all vectors of length `< ε`, for some
`ε > 0`. -/
theorem exists_radius_nhds (g : RiemMetric E Q) (q : Q)
    {Ω : Set (TangentBundle 𝓘(ℝ, E) Q)}
    (h0 : Ω ∈ 𝓝 (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q)) :
    ∃ ε > 0, ∀ᶠ p in 𝓝 q, ∀ x : TangentBundle 𝓘(ℝ, E) Q,
      x.proj = p → metricNorm g x < ε → x ∈ Ω := by
  let _ : RiemannianBundle (fun x : Q => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : Q => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  set T := trivializationAt E (TangentSpace 𝓘(ℝ, E)) q
  have hqT : q ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  have hx0 : (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ T.source := T.mem_source.2 hqT
  have hT0 : T ⟨q, 0⟩ = (q, 0) := T.zeroSection ℝ hqT
  have h1 : T.toOpenPartialHomeomorph.symm ⁻¹' Ω ∈ 𝓝 ((q, 0) : Q × E) := by
    have hc : ContinuousAt T.toOpenPartialHomeomorph.symm (T ⟨q, 0⟩) :=
      T.toOpenPartialHomeomorph.symm.continuousAt (T.map_source hx0)
    have := hc.preimage_mem_nhds (t := Ω) (by
      have : T.toOpenPartialHomeomorph.symm (T ⟨q, 0⟩) = ⟨q, 0⟩ :=
        T.toOpenPartialHomeomorph.left_inv hx0
      rw [this]; exact h0)
    rwa [hT0] at this
  obtain ⟨N, hN, B, hB, hNB⟩ := mem_nhds_prod_iff.1 h1
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.1 hB
  obtain ⟨C, hC, hCev⟩ := eventually_norm_trivializationAt_lt E (TangentSpace 𝓘(ℝ, E)) q
  refine ⟨δ / C, by positivity, ?_⟩
  filter_upwards [hN, hCev, T.open_baseSet.mem_nhds hqT]
  rintro _ hxN hxC hxT x rfl hxε
  have hxs : x ∈ T.source := T.mem_source.2 hxT
  have hn : metricNorm g x = ‖x.2‖ := by
    rw [norm_eq_sqrt_real_inner]; rfl
  have h2 : ‖(T x).2‖ < δ := by
    have h3 : (T x).2 = T.continuousLinearMapAt ℝ x.proj x.2 := by
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
        if_pos hxT]
    rw [h3]
    calc _ ≤ ‖T.continuousLinearMapAt ℝ x.proj‖ * ‖x.2‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖x.2‖ := by gcongr
      _ < C * (δ / C) := by rw [← hn]; gcongr
      _ = δ := by field_simp
  have h4 : T x ∈ N ×ˢ B := ⟨by rw [T.coe_fst hxs]; exact hxN, hδB (by simpa using h2)⟩
  have h5 : T.toOpenPartialHomeomorph.symm (T x) ∈ Ω := hNB h4
  rwa [show T.toOpenPartialHomeomorph.symm (T x) = x from
    T.toOpenPartialHomeomorph.left_inv hxs] at h5

/-- On a compact `Q`, a property of the points of `Q` and of radii that holds near every point for
some radius, and passes to smaller radii, holds for one radius everywhere. -/
theorem exists_uniform_radius [CompactSpace Q] {P : Q → ℝ → Prop}
    (hmono : ∀ q ε ε', ε' ≤ ε → P q ε → P q ε')
    (hloc : ∀ q, ∃ ε > 0, ∀ᶠ p in 𝓝 q, P p ε) : ∃ ε > 0, ∀ q, P q ε := by
  have h := isCompact_univ.induction_on (X := Q) (p := fun s => ∃ ε > 0, ∀ q ∈ s, P q ε)
    ⟨1, one_pos, by simp⟩ (fun s t hst ⟨ε, hε, h⟩ => ⟨ε, hε, fun q hq => h q (hst hq)⟩)
    (fun s t ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩ => ⟨min ε ε', lt_min hε hε', fun q hq => by
      rcases hq with hq | hq
      · exact hmono q _ _ (min_le_left _ _) (h q hq)
      · exact hmono q _ _ (min_le_right _ _) (h' q hq)⟩)
    (fun q _ => by
      obtain ⟨ε, hε, h⟩ := hloc q
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h, ε, hε, fun p hp => hp⟩)
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, fun q => h q (mem_univ q)⟩

/-- **Uniform radius.** On a compact `Q`, every neighbourhood `Ω` of the zero section contains
`{|v|_g < ε}` for some `ε > 0`. -/
theorem exists_radius [CompactSpace Q] (g : RiemMetric E Q)
    {Ω : Set (TangentBundle 𝓘(ℝ, E) Q)}
    (h0 : ∀ q : Q, Ω ∈ 𝓝 (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q)) :
    ∃ ε > 0, ∀ x, metricNorm g x < ε → x ∈ Ω := by
  obtain ⟨ε, hε, h⟩ := exists_uniform_radius
    (P := fun p ε => ∀ x : TangentBundle 𝓘(ℝ, E) Q, x.proj = p → metricNorm g x < ε → x ∈ Ω)
    (fun q ε ε' hε h x hx hx' => h x hx (hx'.trans_le hε))
    (fun q => exists_radius_nhds g q (h0 q))
  exact ⟨ε, hε, fun x hx => h x.proj x rfl hx⟩

end Metric
end GWMemoir.General
