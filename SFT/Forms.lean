import Polyfold.Chapter4.ManifoldFaceForms

/-!
# Pull-back of differential forms by smooth maps between manifolds

Preparation for Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.1.

Forms on a manifold are the `ManifoldForm`s of `Polyfold.Chapter4.ManifoldForms`, with their
exterior derivative `ManifoldForm.extDeriv`.  This file adds the pull-back `f^*ω` by a map `f` between
two manifolds without boundary, and proves that it is smooth for smooth `f` and `ω`, and that
`d(f^*ω) = f^*(dω)`; also the formula for `d(f λ)`, `f` a function and
`λ` a `1`-form.

## Main definitions and results

* `pull f ω`: the pull-back.
* `chartForm_pull`: its expression in charts.
* `extDeriv_pull`: `d(f^*ω) = f^*(dω)`; `ContMDiffForm.pull`: smoothness.
* `extDeriv_smulFun_one`: `d(f λ)(v, w) = f dλ(v, w) + df(v) λ(w) - df(w) λ(v)`.
* `IsSymplecticForm`: a smooth, closed and non-degenerate `2`-form.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped Manifold
open Polyfold Polyfold.ManifoldForm

/-- Smoothness `C^∞` (Mathlib's `∞` of the scope `ContDiff`, which also makes `ω` a notation). -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

namespace SFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {k : ℕ}

/-- **The pull-back** `f^*ω`: `(f^*ω)(x)(v₁, …, v_k) = ω(f x)(Tf v₁, …, Tf v_k)`. -/
def pull (J : ModelWithCorners ℝ E' H') (I : ModelWithCorners ℝ E H) (f : N → M)
    (ω : ManifoldForm I M k) : ManifoldForm J N k :=
  fun x => (ω (f x)).compContinuousLinearMap (mfderiv J I f x)

theorem pull_apply (f : N → M) (ω : ManifoldForm I M k) (x : N) (v : Fin k → TangentSpace J x) :
    pull J I f ω x v = ω (f x) (fun i => mfderiv J I f x (v i)) := rfl

section Chart

variable [IsManifold I ∞ M] [IsManifold J ∞ N] [I.Boundaryless] [J.Boundaryless]

/-- The tangent map read in charts: the derivative of `f` in the charts at `x` and `f x`, at a
nearby point `x'`. -/
theorem hasFDerivAt_writtenInExtChartAt {f : N → M} {x x' : N} (hx' : x' ∈ (chartAt H' x).source)
    (hf' : f x' ∈ (chartAt H (f x)).source) (hd : MDifferentiableAt J I f x') :
    HasFDerivAt (writtenInExtChartAt J I x f)
      ((tangentCoordChange I (f x') (f x) (f x')).comp
        ((mfderiv J I f x').comp (tangentCoordChange J x x' x'))) (extChartAt J x x') := by
  have h1 := hasFDerivWithinAt_tangentCoordChange (I := J) (x := x) (y := x') (z := x')
    ⟨by rwa [extChartAt_source], mem_extChartAt_source x'⟩
  have h3 := hasFDerivWithinAt_tangentCoordChange (I := I) (x := f x') (y := f x) (z := f x')
    ⟨mem_extChartAt_source _, by rwa [extChartAt_source]⟩
  rw [J.range_eq_univ, hasFDerivWithinAt_univ] at h1
  rw [I.range_eq_univ, hasFDerivWithinAt_univ] at h3
  have h2 : HasFDerivAt (writtenInExtChartAt J I x' f) (mfderiv J I f x' : E' →L[ℝ] E)
      (extChartAt J x' x') :=
    hasFDerivWithinAt_univ.1 (J.range_eq_univ ▸ hd.hasMFDerivAt.2)
  have hx1 : (extChartAt J x).symm (extChartAt J x x') = x' :=
    (extChartAt J x).left_inv (by rwa [extChartAt_source])
  have e1 : (extChartAt J x' ∘ (extChartAt J x).symm) (extChartAt J x x') = extChartAt J x' x' := by
    rw [comp_apply, hx1]
  have e2 : writtenInExtChartAt J I x' f (extChartAt J x' x') = extChartAt I (f x') (f x') := by
    simp [writtenInExtChartAt]
  have h2' : HasFDerivAt (writtenInExtChartAt J I x' f) (mfderiv J I f x')
      ((extChartAt J x' ∘ (extChartAt J x).symm) (extChartAt J x x')) := by rw [e1]; exact h2
  have h12 := h2'.comp _ h1
  have h3' : HasFDerivAt (extChartAt I (f x) ∘ (extChartAt I (f x')).symm)
      (tangentCoordChange I (f x') (f x) (f x'))
      ((writtenInExtChartAt J I x' f ∘ (extChartAt J x' ∘ (extChartAt J x).symm))
        (extChartAt J x x')) := by
    rw [comp_apply, e1, e2]; exact h3
  refine (h3'.comp _ h12).congr_of_eventuallyEq ?_
  -- near `extChartAt x x'` the composition is the reading of `f`
  have hc1 : ContinuousAt (extChartAt J x).symm (extChartAt J x x') :=
    continuousAt_extChartAt_symm'' (by
      exact (extChartAt J x).map_source (by rwa [extChartAt_source]))
  have hn1 : ∀ᶠ y in 𝓝 (extChartAt J x x'), (extChartAt J x).symm y ∈ (extChartAt J x').source := by
    refine hc1.eventually ?_
    rw [hx1]; exact extChartAt_source_mem_nhds x'
  have hn2 : ∀ᶠ y in 𝓝 (extChartAt J x x'),
      f ((extChartAt J x).symm y) ∈ (extChartAt I (f x')).source := by
    have hc2 : ContinuousAt (fun y => f ((extChartAt J x).symm y)) (extChartAt J x x') :=
      ContinuousAt.comp (g := f) (by rw [hx1]; exact hd.continuousAt) hc1
    refine hc2.eventually ?_
    change (extChartAt I (f x')).source ∈ 𝓝 (f ((extChartAt J x).symm (extChartAt J x x')))
    rw [hx1]; exact extChartAt_source_mem_nhds (f x')
  filter_upwards [hn1, hn2] with y hy1 hy2
  simp only [writtenInExtChartAt, comp_apply]
  rw [(extChartAt J x').left_inv hy1, (extChartAt I (f x')).left_inv hy2]

/-- **The expression of `f^*ω` in charts** is the pull-back of the expression of `ω` by the
expression of `f`. -/
theorem chartForm_pull {f : N → M} (ω : ManifoldForm I M k) {x x' : N}
    (hx' : x' ∈ (chartAt H' x).source) (hf' : f x' ∈ (chartAt H (f x)).source)
    (hd : MDifferentiableAt J I f x') :
    chartForm J (chartAt H' x) (pull J I f ω) (extChartAt J x x') =
      formPullback (writtenInExtChartAt J I x f) (fderiv ℝ (writtenInExtChartAt J I x f))
        (chartForm I (chartAt H (f x)) ω) (extChartAt J x x') := by
  have hx1 : ((chartAt H' x).extend J).symm (extChartAt J x x') = x' :=
    (extChartAt J x).left_inv (by rwa [extChartAt_source])
  have hF : writtenInExtChartAt J I x f (extChartAt J x x') = (extChartAt I (f x)) (f x') := by
    simp only [writtenInExtChartAt, comp_apply]
    rw [(extChartAt J x).left_inv (by rwa [extChartAt_source])]
  have hx2 : ((chartAt H (f x)).extend I).symm ((extChartAt I (f x)) (f x')) = f x' :=
    (extChartAt I (f x)).left_inv (by rwa [extChartAt_source])
  ext v
  rw [formPullback_apply, hF, chartForm_apply, chartForm_apply, hx1, hx2, pull_apply]
  congr 1
  funext i
  rw [(hasFDerivAt_writtenInExtChartAt hx' hf' hd).fderiv]
  have key : ∀ w : E, tangentCoordChange I (f x) (f x') (f x')
      (tangentCoordChange I (f x') (f x) (f x') w) = w := fun w => by
    rw [tangentCoordChange_comp, tangentCoordChange_self (mem_extChartAt_source _)]
    exact ⟨⟨mem_extChartAt_source _, by rwa [extChartAt_source]⟩, mem_extChartAt_source _⟩
  exact (key _).symm

/-- `chartForm_pull` on a neighbourhood. -/
theorem chartForm_pull_eventuallyEq {f : N → M} (ω : ManifoldForm I M k) {x x' : N}
    (hx' : x' ∈ (chartAt H' x).source) (hf' : f x' ∈ (chartAt H (f x)).source)
    (hd : ∀ᶠ z in 𝓝 x', MDifferentiableAt J I f z) :
    chartForm J (chartAt H' x) (pull J I f ω) =ᶠ[𝓝 (extChartAt J x x')]
      formPullback (writtenInExtChartAt J I x f) (fderiv ℝ (writtenInExtChartAt J I x f))
        (chartForm I (chartAt H (f x)) ω) := by
  have hx1 : (extChartAt J x).symm (extChartAt J x x') = x' :=
    (extChartAt J x).left_inv (by rwa [extChartAt_source])
  have hs : x' ∈ (extChartAt J x).source := by rwa [extChartAt_source]
  have hc1 : ContinuousAt (extChartAt J x).symm (extChartAt J x x') :=
    continuousAt_extChartAt_symm'' ((extChartAt J x).map_source hs)
  have ht : (extChartAt J x).target ∈ 𝓝 (extChartAt J x x') := by
    exact (isOpen_extChartAt_target x).mem_nhds ((extChartAt J x).map_source hs)
  have hev : ∀ᶠ z in 𝓝 x', MDifferentiableAt J I f z ∧ z ∈ (chartAt H' x).source ∧
      f z ∈ (chartAt H (f x)).source :=
    hd.and (Filter.Eventually.and ((chartAt H' x).open_source.mem_nhds hx')
      (hd.self_of_nhds.continuousAt.eventually ((chartAt H (f x)).open_source.mem_nhds hf')))
  rw [← hx1] at hev
  filter_upwards [ht, hc1.eventually hev] with y hy1 hy2
  have := chartForm_pull (J := J) ω hy2.2.1 hy2.2.2 hy2.1
  rwa [(extChartAt J x).right_inv hy1] at this

omit [I.Boundaryless] in
theorem contDiffAt_writtenInExtChartAt {f : N → M} {x x' : N}
    (hx' : x' ∈ (chartAt H' x).source) (hf' : f x' ∈ (chartAt H (f x)).source)
    (hd : ContMDiffAt J I ∞ f x') :
    ContDiffAt ℝ ∞ (writtenInExtChartAt J I x f) (extChartAt J x x') := by
  have := (contMDiffAt_iff_of_mem_source (I := J) (I' := I) (n := ∞) (x := x) (y := f x)
    (x' := x') (f := f) hx' hf').1 hd
  have h2 := this.2
  rwa [J.range_eq_univ, contDiffWithinAt_univ] at h2

omit [IsManifold I ∞ M] in
/-- A smooth form read in a chart is smooth at the points of the chart target. -/
theorem ContMDiffForm.contDiffAt {ω : ManifoldForm I M k} {r : WithTop ℕ∞} (hω : ContMDiffForm I r ω)
    (x : M) {y : E} (hy : y ∈ (extChartAt I x).target) :
    ContDiffAt ℝ r (chartForm I (chartAt H x) ω) y :=
  (hω x).contDiffAt ((isOpen_extChartAt_target x).mem_nhds hy)

/-- It is enough to read a form at each point in the chart at that point. -/
theorem contMDiffForm_of_contDiffAt_self {η : ManifoldForm I M k}
    (h : ∀ x, ContDiffAt ℝ ∞ (chartForm I (chartAt H x) η) (extChartAt I x x)) :
    ContMDiffForm I ∞ η := fun x y hy => by
  set p := (extChartAt I x).symm y
  have hp : p ∈ (chartAt H x).source := by
    rw [← extChartAt_source I]; exact (extChartAt I x).map_target hy
  have hy' : extChartAt I x p = y := (extChartAt I x).right_inv hy
  have he := IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x
  have hc := IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) p
  have hev := chartForm_eventuallyEq_formPullback he hc η hp (mem_chart_source H p)
  have hφ := I.contDiffWithinAt_extendCoordChange' (n := ∞) he hc hp (mem_chart_source H p)
  have hfx : I.extendCoordChange (chartAt H x) (chartAt H p) (extChartAt I x p)
      = extChartAt I p p := by
    simp only [ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans, Function.comp_apply]
    exact congrArg _ ((extChartAt I x).left_inv (by rwa [extChartAt_source]))
  rw [I.range_eq_univ] at hev hφ
  have h1 : ContDiffWithinAt ℝ ∞ (fun z => chartForm I (chartAt H p) η
      (I.extendCoordChange (chartAt H x) (chartAt H p) z)) univ (extChartAt I x p) := by
    have h0 : ContDiffAt ℝ ∞ (chartForm I (chartAt H p) η)
        (I.extendCoordChange (chartAt H x) (chartAt H p) (extChartAt I x p)) := hfx ▸ h p
    exact h0.contDiffWithinAt.comp (t := univ) _ hφ (mapsTo_univ _ _)
  have h2 : ContDiffWithinAt ℝ ∞ (fderivWithin ℝ (I.extendCoordChange (chartAt H x) (chartAt H p))
      univ) univ (extChartAt I x p) := hφ.fderivWithin_right uniqueDiffOn_univ (by simp) (mem_univ _)
  have h3 := (ContDiffWithinAt.formPullback' h1 h2).congr_of_eventuallyEq hev
    (hev.self_of_nhdsWithin (mem_univ _))
  rw [contDiffWithinAt_univ] at h3
  exact (hy' ▸ h3).contDiffWithinAt

/-- **The pull-back of a smooth form by a smooth map is smooth.** -/
theorem ContMDiffForm.pull {f : N → M} (hf : ContMDiff J I ∞ f) {ω : ManifoldForm I M k}
    (hω : ContMDiffForm I ∞ ω) : ContMDiffForm J ∞ (pull J I f ω) := by
  refine contMDiffForm_of_contDiffAt_self fun x => ?_
  have h1 := chartForm_pull_eventuallyEq (J := J) (I := I) (f := f) ω (mem_chart_source H' x)
    (mem_chart_source H (f x)) (.of_forall fun z => (hf z).mdifferentiableAt (by simp))
  have h2 := contDiffAt_writtenInExtChartAt (J := J) (I := I) (mem_chart_source H' x)
    (mem_chart_source H (f x)) (hf x)
  have hF : writtenInExtChartAt J I x f (extChartAt J x x) = extChartAt I (f x) (f x) := by
    simp [writtenInExtChartAt]
  refine ContDiffAt.congr_of_eventuallyEq ?_ h1
  rw [← contDiffWithinAt_univ]
  refine ContDiffWithinAt.formPullback' (r := ∞) ?_ ?_
  · rw [contDiffWithinAt_univ]
    have h0 : ContDiffAt ℝ ∞ (chartForm I (chartAt H (f x)) ω)
        (writtenInExtChartAt J I x f (extChartAt J x x)) :=
      hF ▸ ContMDiffForm.contDiffAt hω _ (mem_extChartAt_target _)
    exact h0.comp _ h2
  · rw [contDiffWithinAt_univ]; exact h2.fderiv_right (by simp)

/-- **`d(f^*ω) = f^*(dω)`**, at a point near which `f` is smooth. -/
theorem extDeriv_pull {f : N → M} {ω : ManifoldForm I M k} (hω : ContMDiffForm I 1 ω) {x : N}
    (hf : ContMDiffAt J I ∞ f x) :
    extDeriv (pull J I f ω) x = pull J I f (extDeriv ω) x := by
  have hd : ∀ᶠ z in 𝓝 x, MDifferentiableAt J I f z :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1
      (hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by norm_cast))).mono fun z hz =>
        hz.mdifferentiableAt (by simp)
  have h1 := chartForm_pull_eventuallyEq (J := J) ω (mem_chart_source H' x)
    (mem_chart_source H (f x)) hd
  have hF : writtenInExtChartAt J I x f (extChartAt J x x) = extChartAt I (f x) (f x) := by
    simp [writtenInExtChartAt]
  have hωd : DifferentiableAt ℝ (chartForm I (chartAt H (f x)) ω)
      (writtenInExtChartAt J I x f (extChartAt J x x)) := by
    have := hω.differentiableWithinAt le_rfl (f x) (mem_extChartAt_target (I := I) (f x))
    rwa [I.range_eq_univ, differentiableWithinAt_univ, ← hF] at this
  have h2 := _root_.extDeriv_pullback hωd (contDiffAt_writtenInExtChartAt (J := J) (I := I)
    (mem_chart_source H' x) (mem_chart_source H (f x)) hf) (by simp; norm_cast)
  have h3 : extDeriv (pull J I f ω) x = _root_.extDeriv
      (chartForm J (chartAt H' x) (pull J I f ω)) (extChartAt J x x) := by
    rw [ManifoldForm.extDeriv_apply, J.range_eq_univ, extDerivWithin_univ]
  rw [h3, h1.extDeriv_eq]
  refine h2.trans ?_
  rw [← chartForm_extChartAt_self (pull J I f (extDeriv ω)) x,
    chartForm_pull (J := J) _ (mem_chart_source H' x) (mem_chart_source H (f x)) hd.self_of_nhds,
    formPullback, hF, chartForm_extChartAt_self, ManifoldForm.extDeriv_apply, I.range_eq_univ,
    extDerivWithin_univ]

/-- The expression of `dω` in a chart is `d` of the expression of `ω`, near every point. -/
theorem chartForm_extDeriv_eventuallyEq {ω : ManifoldForm I M k} (hω : ContMDiffForm I 1 ω) (x : M)
    {y : E} (hy : y ∈ (extChartAt I x).target) :
    chartForm I (chartAt H x) (extDeriv ω) =ᶠ[𝓝 y] _root_.extDeriv (chartForm I (chartAt H x) ω) := by
  filter_upwards [(isOpen_extChartAt_target (I := I) x).mem_nhds hy] with z hz
  have := chartForm_extDeriv_of_mem_target (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x)
    hω hz
  rw [this, extDerivWithin_extend_target _ _ hz, I.range_eq_univ, extDerivWithin_univ]

omit [IsManifold I ∞ M] in
/-- `dω` in the chart at `x`, at `x`. -/
theorem extDeriv_eq_chart (ω : ManifoldForm I M k) (x : M) :
    extDeriv ω x = _root_.extDeriv (chartForm I (chartAt H x) ω) (extChartAt I x x) := by
  rw [ManifoldForm.extDeriv_apply, I.range_eq_univ, extDerivWithin_univ]

/-- The derivative of `y ↦ l(y)(u)` for a field `l` of forms and fixed vectors `u`. -/
theorem fderiv_form_apply {l : E → E [⋀^Fin k]→L[ℝ] ℝ} {y : E} (h : DifferentiableAt ℝ l y)
    (u : Fin k → E) (v : E) : fderiv ℝ (fun z => l z u) y v = fderiv ℝ l y v u := by
  have := ((ContinuousAlternatingMap.apply ℝ E ℝ u).hasFDerivAt.comp y h.hasFDerivAt).fderiv
  exact congrArg (fun L : E →L[ℝ] ℝ => L v) this

/-- `d` of a `1`-form on a normed space: `dλ(v, w) = Dλ(v) w - Dλ(w) v`. -/
theorem extDeriv_one_apply {l : E → E [⋀^Fin 1]→L[ℝ] ℝ} {y : E}
    (h : DifferentiableAt ℝ l y) (v w : E) :
    _root_.extDeriv l y ![v, w] = fderiv ℝ l y v ![w] - fderiv ℝ l y w ![v] := by
  rw [_root_.extDeriv_apply h, Fin.sum_univ_two]
  have e0 : (0 : Fin 2).removeNth ![v, w] = ![w] := by ext i; fin_cases i; rfl
  have e1 : (1 : Fin 2).removeNth ![v, w] = ![v] := by ext i; fin_cases i; rfl
  rw [e0, e1, fderiv_form_apply h, fderiv_form_apply h]
  simp [sub_eq_add_neg]

/-- `d` of a `2`-form on a normed space:
`dω(u, v, w) = Dω(u)(v, w) - Dω(v)(u, w) + Dω(w)(u, v)`. -/
theorem extDeriv_two_apply {l : E → E [⋀^Fin 2]→L[ℝ] ℝ} {y : E}
    (h : DifferentiableAt ℝ l y) (u v w : E) :
    _root_.extDeriv l y ![u, v, w] =
      fderiv ℝ l y u ![v, w] - fderiv ℝ l y v ![u, w] + fderiv ℝ l y w ![u, v] := by
  rw [_root_.extDeriv_apply h, Fin.sum_univ_three]
  have e0 : (0 : Fin 3).removeNth ![u, v, w] = ![v, w] := by ext i; fin_cases i <;> rfl
  have e1 : (1 : Fin 3).removeNth ![u, v, w] = ![u, w] := by ext i; fin_cases i <;> rfl
  have e2 : (2 : Fin 3).removeNth ![u, v, w] = ![u, v] := by ext i; fin_cases i <;> rfl
  rw [e0, e1, e2, fderiv_form_apply h, fderiv_form_apply h, fderiv_form_apply h]
  simp [sub_eq_add_neg]

/-- `d(g λ)` for a function `g` and a `1`-form `λ` on a normed space. -/
theorem extDeriv_smul_one_apply {g : E → ℝ} {g' : E →L[ℝ] ℝ} {l : E → E [⋀^Fin 1]→L[ℝ] ℝ} {y : E}
    (hg : HasFDerivAt g g' y) (h : DifferentiableAt ℝ l y) (v w : E) :
    _root_.extDeriv (fun z => g z • l z) y ![v, w] =
      g y * _root_.extDeriv l y ![v, w] + (g' v * l y ![w] - g' w * l y ![v]) := by
  have hD : HasFDerivAt (fun z => g z • l z) (g y • fderiv ℝ l y + g'.smulRight (l y)) y :=
    hg.smul h.hasFDerivAt
  rw [extDeriv_one_apply hD.differentiableAt v w, extDeriv_one_apply h v w, hD.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

variable (I) in
/-- The differential of a real function, `df(x) : T_xM → ℝ`. -/
def dfun (f : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f x

omit [IsManifold I ∞ M] in
/-- **`d(f λ) = f dλ + df ∧ λ`** for a function `f` and a `1`-form `λ`. -/
theorem extDeriv_smulFun_one {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    {l : ManifoldForm I M 1} (hl : ContMDiffForm I 1 l) (v w : TangentSpace I x) :
    ManifoldForm.extDeriv (smulFun f l) x ![v, w] = f x * ManifoldForm.extDeriv l x ![v, w] +
      (dfun I f x v * l x ![w] - dfun I f x w * l x ![v]) := by
  have hx := mem_extChartAt_target (I := I) x
  have hld : DifferentiableAt ℝ (chartForm I (chartAt H x) l) (extChartAt I x x) :=
    (ContMDiffForm.contDiffAt hl x hx).differentiableAt (by simp)
  have hfd : HasFDerivAt (f ∘ (extChartAt I x).symm) (dfun I f x : E →L[ℝ] ℝ)
      (extChartAt I x x) := by
    exact hasFDerivWithinAt_univ.1 (I.range_eq_univ ▸ hf.hasMFDerivAt.2)
  have heq : chartForm I (chartAt H x) (smulFun f l) =
      fun y => (f ∘ (extChartAt I x).symm) y • chartForm I (chartAt H x) l y :=
    funext fun y => chartForm_smulFun _ f l y
  have hfx : (f ∘ (extChartAt I x).symm) (extChartAt I x x) = f x := by simp
  have hlx : chartForm I (chartAt H x) l (extChartAt I x x) = l x := chartForm_extChartAt_self l x
  have key := extDeriv_smul_one_apply hfd hld v w
  rw [hfx, hlx] at key
  rw [extDeriv_eq_chart, extDeriv_eq_chart, heq]
  exact key

end Chart

/-! ### Symplectic forms -/

/-- **A symplectic form** on a manifold: a smooth, closed, non-degenerate `2`-form. -/
structure IsSymplecticForm (Ω : ManifoldForm I M 2) : Prop where
  smooth : ContMDiffForm I ∞ Ω
  closed : ManifoldForm.extDeriv Ω = 0
  nondeg : ∀ (x : M) (v : TangentSpace I x), (∀ w, Ω x ![v, w] = 0) → v = 0

end SFT
