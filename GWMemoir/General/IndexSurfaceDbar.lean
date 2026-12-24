import GWMemoir.General.LocalClasses
import GWMemoir.General.IndexLocalFrame
import GWMemoir.P1UnA1

/-!
# Holomorphic functions and `∂̄` on a closed surface, for vector valued functions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11): the
calculus on the closed surface `S` used for the index formula.  At every point `y` a holomorphic chart
`ctr y` with `ctr y y = 0` is chosen; a `(0,1)`-form with values in `V` is written as the function
whose value at `z` is its coefficient of `d\bar w`, `w = ctr z`.

* `HolAtW f y`: `f : S → V` is holomorphic near `y`; `HolAtW.read`: in every holomorphic chart.
* `smoothNear_iff_read`: smoothness near a point, read in a holomorphic chart.
* `coDeriv κ z`: the derivative at `z` of the coordinate `κ` with respect to `ctr z`.
* `dbarS f`: the coefficient of `∂̄f`; **`dbarS_eq`**: in another chart; `dbarS_clm_apply`: the
  product rule with holomorphic factors.
* **`exists_dbarS_near`**, **`holAtW_of_dbar_zero`**: the equation `∂̄k = s` near a point, and
  holomorphic extension.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℂ V'] [CompleteSpace V']

/-! ## 1. Centred charts -/

/-- A holomorphic chart centred at `y`. -/
def ctr (y : X.S) : OpenPartialHomeomorph X.S ℂ := (p1so_exists_holChart X y).choose

lemma ctr_hol (y : X.S) : P1soHolChart X (ctr y) := (p1so_exists_holChart X y).choose_spec.1

lemma mem_ctr (y : X.S) : y ∈ (ctr y).source := (p1so_exists_holChart X y).choose_spec.2.1

@[simp] lemma ctr_self (y : X.S) : ctr y y = 0 := (p1so_exists_holChart X y).choose_spec.2.2

lemma ctr_symm_zero (y : X.S) : (ctr y).symm 0 = y := by
  rw [← ctr_self y, (ctr y).left_inv (mem_ctr y)]

lemma zero_mem_ctr (y : X.S) : (0 : ℂ) ∈ (ctr y).target := by
  rw [← ctr_self y]; exact (ctr y).map_source (mem_ctr y)

lemma ctr_ne_zero {y z : X.S} (hz : z ∈ (ctr y).source) (h : z ≠ y) : ctr y z ≠ 0 := fun h0 =>
  h ((ctr y).injOn hz (mem_ctr y) (by rw [h0, ctr_self]))

lemma tendsto_symm {κ : OpenPartialHomeomorph X.S ℂ} {y : X.S} (hy : y ∈ κ.source) :
    Tendsto κ.symm (𝓝 (κ y)) (𝓝 y) := by
  have := κ.continuousAt_symm (κ.map_source hy)
  rwa [ContinuousAt, κ.left_inv hy] at this

/-- Properties near `y` and near `κ y`. -/
lemma eventually_chart {κ : OpenPartialHomeomorph X.S ℂ} {y : X.S} (hy : y ∈ κ.source)
    {P : ℂ → Prop} : (∀ᶠ z in 𝓝 y, P (κ z)) ↔ ∀ᶠ w in 𝓝 (κ y), P w := by
  constructor
  · intro h
    filter_upwards [(tendsto_symm hy).eventually h, κ.open_target.mem_nhds (κ.map_source hy)]
      with w h1 h2
    rwa [κ.right_inv h2] at h1
  · exact fun h => (κ.continuousAt hy).eventually h

/-! ## 2. Holomorphic functions -/

/-- `f : S → V` is holomorphic near `y`. -/
def HolAtW (f : X.S → V) (y : X.S) : Prop := AnalyticAt ℂ (fun w => f ((ctr y).symm w)) 0

lemma analyticAt_trans {κ κ' : OpenPartialHomeomorph X.S ℂ} (h : P1soHolChart X κ)
    (h' : P1soHolChart X κ') {y : X.S} (hy : y ∈ κ.source) (hy' : y ∈ κ'.source) :
    AnalyticAt ℂ (fun w => κ (κ'.symm w)) (κ' y) :=
  p1ua_trans_analyticAt h' h (κ'.map_source hy') (by rwa [κ'.left_inv hy'])

lemma analyticAt_read_change {f : X.S → V} {κ κ' : OpenPartialHomeomorph X.S ℂ}
    (h : P1soHolChart X κ) (h' : P1soHolChart X κ') {y : X.S} (hy : y ∈ κ.source)
    (hy' : y ∈ κ'.source) (hf : AnalyticAt ℂ (fun w => f (κ.symm w)) (κ y)) :
    AnalyticAt ℂ (fun w => f (κ'.symm w)) (κ' y) := by
  have hc := AnalyticAt.fun_comp (g := fun z => f (κ.symm z)) (f := fun w => κ (κ'.symm w))
    (x := κ' y) (by rwa [κ'.left_inv hy']) (analyticAt_trans h h' hy hy')
  refine hc.congr ?_
  filter_upwards [(tendsto_symm hy').eventually (κ.open_source.mem_nhds hy)] with w hw
  rw [κ.left_inv hw]

lemma holAtW_iff {f : X.S → V} {y : X.S} {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ)
    (hy : y ∈ κ.source) : HolAtW f y ↔ AnalyticAt ℂ (fun w => f (κ.symm w)) (κ y) := by
  rw [HolAtW, ← ctr_self y]
  exact ⟨analyticAt_read_change (ctr_hol y) hκ (mem_ctr y) hy,
    analyticAt_read_change hκ (ctr_hol y) hy (mem_ctr y)⟩

namespace HolAtW

variable {f f' : X.S → V} {y : X.S}

lemma read (h : HolAtW f y) {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ)
    (hy : y ∈ κ.source) : AnalyticAt ℂ (fun w => f (κ.symm w)) (κ y) := (holAtW_iff hκ hy).1 h

lemma eventually (h : HolAtW f y) : ∀ᶠ z in 𝓝 y, HolAtW f z := by
  have h1 := (h.read (ctr_hol y) (mem_ctr y)).eventually_analyticAt
  filter_upwards [(ctr y).open_source.mem_nhds (mem_ctr y), (eventually_chart (mem_ctr y)).2 h1]
    with z hz hz'
  exact (holAtW_iff (ctr_hol y) hz).2 hz'

lemma congr (h : HolAtW f y) (h' : f =ᶠ[𝓝 y] f') : HolAtW f' y := by
  refine AnalyticAt.congr h ?_
  have := tendsto_symm (mem_ctr y)
  rw [ctr_self] at this
  exact this.eventually h'

lemma const (c : V) : HolAtW (fun _ : X.S => c) y := analyticAt_const

lemma add (h : HolAtW f y) (h' : HolAtW f' y) : HolAtW (fun z => f z + f' z) y :=
  AnalyticAt.add h h'

lemma sub (h : HolAtW f y) (h' : HolAtW f' y) : HolAtW (fun z => f z - f' z) y :=
  AnalyticAt.sub h h'

lemma smul {c : X.S → ℂ} (hc : HolAtW c y) (h : HolAtW f y) : HolAtW (fun z => c z • f z) y :=
  AnalyticAt.smul hc h

lemma clm_apply {M : X.S → V →L[ℂ] V'} (hM : HolAtW M y) (h : HolAtW f y) :
    HolAtW (fun z => M z (f z)) y :=
  AnalyticAt.fun_comp (g := fun p : (V →L[ℂ] V') × V => p.1 p.2)
    (f := fun w => (M ((ctr y).symm w), f ((ctr y).symm w)))
    ((ContinuousLinearMap.id ℂ (V →L[ℂ] V')).analyticAt_bilinear _) (AnalyticAt.prod hM h)

lemma mul {M M' : X.S → V →L[ℂ] V} (hM : HolAtW M y) (h : HolAtW M' y) :
    HolAtW (fun z => M z * M' z) y := AnalyticAt.mul hM h

lemma inverse {M : X.S → V →L[ℂ] V} (hM : HolAtW M y) (h : IsUnit (M y)) :
    HolAtW (fun z => Ring.inverse (M z)) y := by
  obtain ⟨U, hU⟩ := h
  have h1 : AnalyticAt ℂ Ring.inverse (M ((ctr y).symm 0)) := by
    rw [ctr_symm_zero, ← hU]; exact analyticAt_inverse U
  exact AnalyticAt.fun_comp (g := Ring.inverse) (f := fun w => M ((ctr y).symm w)) h1 hM

lemma continuousAt (h : HolAtW f y) : ContinuousAt f y := by
  have h1 : ContinuousAt (fun w => f ((ctr y).symm w)) (ctr y y) := by
    rw [ctr_self]; exact AnalyticAt.continuousAt h
  have h2 := h1.comp (f := ctr y) ((ctr y).continuousAt (mem_ctr y))
  refine h2.congr ?_
  filter_upwards [(ctr y).open_source.mem_nhds (mem_ctr y)] with z hz
  exact congrArg f ((ctr y).left_inv hz)

end HolAtW

lemma holAtW_chart {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {y : X.S}
    (hy : y ∈ κ.source) : HolAtW κ y := by
  refine (holAtW_iff hκ hy).2 (analyticAt_id.congr ?_)
  filter_upwards [κ.open_target.mem_nhds (κ.map_source hy)] with w hw using (κ.right_inv hw).symm

/-! ## 3. Smooth functions -/

lemma smoothNear_iff_read {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X.S → F}
    {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {y : X.S} (hy : y ∈ κ.source) :
    SmoothNear f y ↔ ∀ᶠ w in 𝓝 (κ y), ContDiffAt ℝ ∞ (fun w => f (κ.symm w)) w := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [κ.open_target.mem_nhds (κ.map_source hy), (tendsto_symm hy).eventually h]
      with w hw h1
    exact (h1.comp w (hκ.smooth_symm w hw)).contDiffAt
  filter_upwards [κ.open_source.mem_nhds hy, (eventually_chart hy).2 h] with z hz h1
  have h2 := h1.contMDiffAt.comp z (hκ.smooth z hz)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [κ.open_source.mem_nhds hz] with x hx
  exact congrArg f (κ.left_inv hx).symm

section Smooth

variable {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {f f' : X.S → F} {y : X.S}

lemma SmoothNear.congr_near (h : SmoothNear f y) (h' : f =ᶠ[𝓝 y] f') : SmoothNear f' y := by
  filter_upwards [h, eventually_eventually_nhds.2 h'] with z h1 h2
  exact h1.congr_of_eventuallyEq (EventuallyEq.symm h2)

lemma SmoothNear.eventually_near (h : SmoothNear f y) : ∀ᶠ z in 𝓝 y, SmoothNear f z :=
  eventually_eventually_nhds.2 h

lemma SmoothNear.const (c : F) : SmoothNear (fun _ : X.S => c) y :=
  Eventually.of_forall fun _ => contMDiffAt_const

lemma SmoothNear.add (h : SmoothNear f y) (h' : SmoothNear f' y) :
    SmoothNear (fun z => f z + f' z) y := by
  filter_upwards [h, h'] with z h1 h2 using h1.add h2

lemma SmoothNear.sub (h : SmoothNear f y) (h' : SmoothNear f' y) :
    SmoothNear (fun z => f z - f' z) y := by
  filter_upwards [h, h'] with z h1 h2 using h1.sub h2

lemma SmoothNear.smul_real {c : X.S → ℝ} (hc : SmoothNear c y) (h : SmoothNear f y) :
    SmoothNear (fun z => c z • f z) y := by
  filter_upwards [hc, h] with z h1 h2 using h1.smul h2

lemma SmoothNear.comp_contDiff {T : F → F'} (hT : ContDiff ℝ ∞ T) (h : SmoothNear f y) :
    SmoothNear (fun z => T (f z)) y := by
  filter_upwards [h] with z h1 using hT.contMDiff.contMDiffAt.comp z h1

lemma SmoothNear.continuousAt_near (h : SmoothNear f y) : ContinuousAt f y :=
  (ContMDiffAt.continuousAt h.self_of_nhds)

lemma SmoothNear.differentiableAt (h : SmoothNear f y) {κ : OpenPartialHomeomorph X.S ℂ}
    (hκ : P1soHolChart X κ) (hy : y ∈ κ.source) :
    DifferentiableAt ℝ (fun w => f (κ.symm w)) (κ y) :=
  ((smoothNear_iff_read hκ hy).1 h).self_of_nhds.differentiableAt (by simp)

end Smooth

lemma HolAtW.smoothNear {f : X.S → V} {y : X.S} (h : HolAtW f y) : SmoothNear f y := by
  rw [smoothNear_iff_read (ctr_hol y) (mem_ctr y)]
  have h1 := h.read (ctr_hol y) (mem_ctr y)
  filter_upwards [h1.eventually_analyticAt] with w hw
  exact (hw.contDiffAt (n := ∞)).restrict_scalars ℝ

lemma SmoothNear.clm_applyC {M : X.S → V →L[ℂ] V'} {f : X.S → V} {y : X.S} (hM : SmoothNear M y)
    (h : SmoothNear f y) : SmoothNear (fun z => M z (f z)) y := by
  rw [smoothNear_iff_read (ctr_hol y) (mem_ctr y)] at hM h ⊢
  filter_upwards [hM, h] with w h1 h2
  exact ((ContinuousLinearMap.restrictScalarsL ℂ V V' ℝ ℝ).contDiff.contDiffAt.comp w h1).clm_apply h2

lemma SmoothNear.smulC {c : X.S → ℂ} {f : X.S → V} {y : X.S} (hc : SmoothNear c y)
    (h : SmoothNear f y) : SmoothNear (fun z => c z • f z) y := by
  rw [smoothNear_iff_read (ctr_hol y) (mem_ctr y)] at hc h ⊢
  filter_upwards [hc, h] with w h1 h2 using h1.smul h2

/-! ## 4. The operator `∂̄` -/

/-- The derivative at `z` of the coordinate `κ` with respect to the coordinate `ctr z`. -/
def coDeriv (κ : OpenPartialHomeomorph X.S ℂ) (z : X.S) : ℂ :=
  deriv (fun w => κ ((ctr z).symm w)) 0

/-- `∂̄f` at `z`, the coefficient of `d\bar w`, `w = ctr z`. -/
def dbarS (f : X.S → V) (z : X.S) : V := dbarW (fun w => f ((ctr z).symm w)) 0

/-- **`∂̄f` in another chart.** -/
theorem dbarS_eq {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {f : X.S → V} {z : X.S}
    (hz : z ∈ κ.source) (hf : DifferentiableAt ℝ (fun w => f (κ.symm w)) (κ z)) :
    dbarS f z = (starRingEnd ℂ) (coDeriv κ z) • dbarW (fun w => f (κ.symm w)) (κ z) := by
  have h1 := analyticAt_trans hκ (ctr_hol z) hz (mem_ctr z)
  rw [ctr_self] at h1
  have h2 := dbarW_comp_hol (f := fun w => f (κ.symm w)) h1.differentiableAt
    (by rwa [ctr_symm_zero])
  rw [ctr_symm_zero] at h2
  rw [coDeriv, ← h2, dbarS]
  refine dbarW_congr ?_
  have h3 := tendsto_symm (mem_ctr z)
  rw [ctr_self] at h3
  filter_upwards [h3.eventually (κ.open_source.mem_nhds hz)] with w hw
  rw [κ.left_inv hw]

lemma coDeriv_ne_zero {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {z : X.S}
    (hz : z ∈ κ.source) : coDeriv κ z ≠ 0 := by
  have h1 := analyticAt_trans hκ (ctr_hol z) hz (mem_ctr z)
  have h2 := analyticAt_trans (ctr_hol z) hκ (mem_ctr z) hz
  rw [ctr_self] at h1
  have h3 : HasDerivAt (fun w => ctr z (κ.symm (κ ((ctr z).symm w)))) (_ * coDeriv κ z) 0 :=
    HasDerivAt.comp (h₂ := fun w => ctr z (κ.symm w)) (h := fun w => κ ((ctr z).symm w)) 0
      (by rw [ctr_symm_zero]; exact h2.differentiableAt.hasDerivAt) h1.differentiableAt.hasDerivAt
  have h4 : (fun w => ctr z (κ.symm (κ ((ctr z).symm w)))) =ᶠ[𝓝 0] id := by
    have h5 := tendsto_symm (mem_ctr z)
    rw [ctr_self] at h5
    filter_upwards [h5.eventually (κ.open_source.mem_nhds hz),
      (ctr z).open_target.mem_nhds (zero_mem_ctr z)] with w hw hw'
    rw [κ.left_inv hw, (ctr z).right_inv hw']; rfl
  have h5 := (h3.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_id 0)
  intro h0
  rw [h0, mul_zero] at h5
  exact zero_ne_one h5

/-- In terms of the derivative of the transition to a fixed chart. -/
lemma coDeriv_eq {κ κ' : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ)
    (hκ' : P1soHolChart X κ') {z : X.S} (hz : z ∈ κ.source) (hz' : z ∈ κ'.source) :
    coDeriv κ z = deriv (fun w => κ (κ'.symm w)) (κ' z) * coDeriv κ' z := by
  have h1 := analyticAt_trans hκ' (ctr_hol z) hz' (mem_ctr z)
  have h2 := analyticAt_trans hκ hκ' hz hz'
  rw [ctr_self] at h1
  have h3 : HasDerivAt (fun w => κ (κ'.symm (κ' ((ctr z).symm w))))
      (deriv (fun w => κ (κ'.symm w)) (κ' z) * coDeriv κ' z) 0 :=
    HasDerivAt.comp (h₂ := fun w => κ (κ'.symm w)) (h := fun w => κ' ((ctr z).symm w)) 0
      (by rw [ctr_symm_zero]; exact h2.differentiableAt.hasDerivAt) h1.differentiableAt.hasDerivAt
  refine (h3.congr_of_eventuallyEq ?_).deriv
  have h5 := tendsto_symm (mem_ctr z)
  rw [ctr_self] at h5
  filter_upwards [h5.eventually (κ'.open_source.mem_nhds hz')] with w hw
  rw [κ'.left_inv hw]

lemma dbarS_congr {f f' : X.S → V} {z : X.S} (h : f =ᶠ[𝓝 z] f') : dbarS f z = dbarS f' z := by
  refine dbarW_congr ?_
  have h5 := tendsto_symm (mem_ctr z)
  rw [ctr_self] at h5
  exact h5.eventually h

lemma SmoothNear.differentiableAt_ctr {f : X.S → V} {z : X.S} (h : SmoothNear f z) :
    DifferentiableAt ℝ (fun w => f ((ctr z).symm w)) 0 := by
  have := h.differentiableAt (ctr_hol z) (mem_ctr z)
  rwa [ctr_self] at this

lemma dbarS_add {f f' : X.S → V} {z : X.S} (h : SmoothNear f z) (h' : SmoothNear f' z) :
    dbarS (fun x => f x + f' x) z = dbarS f z + dbarS f' z :=
  dbarW_add h.differentiableAt_ctr h'.differentiableAt_ctr

lemma dbarS_sub {f f' : X.S → V} {z : X.S} (h : SmoothNear f z) (h' : SmoothNear f' z) :
    dbarS (fun x => f x - f' x) z = dbarS f z - dbarS f' z :=
  dbarW_sub h.differentiableAt_ctr h'.differentiableAt_ctr

/-- **The product rule with a holomorphic family of linear maps.** -/
lemma dbarS_clm_apply {M : X.S → V →L[ℂ] V'} {f : X.S → V} {z : X.S} (hM : HolAtW M z)
    (h : SmoothNear f z) : dbarS (fun x => M x (f x)) z = M z (dbarS f z) := by
  have h1 := dbarW_clm_apply (h := fun w => M ((ctr z).symm w)) (f := fun w => f ((ctr z).symm w))
    (z := 0) (AnalyticAt.differentiableAt hM) h.differentiableAt_ctr
  rw [ctr_symm_zero] at h1
  exact h1

lemma dbarS_const_smul (c : ℂ) {f : X.S → V} {z : X.S} (h : SmoothNear f z) :
    dbarS (fun x => c • f x) z = c • dbarS f z :=
  dbarS_clm_apply (M := fun _ => c • ContinuousLinearMap.id ℂ V) (HolAtW.const _) h

lemma dbarS_of_hol {f : X.S → V} {z : X.S} (h : HolAtW f z) : dbarS f z = 0 :=
  (dbarW_eq_zero_iff h.smoothNear.differentiableAt_ctr).2 (AnalyticAt.differentiableAt h)

/-- `∂̄f` read in a chart, as a function near `y`. -/
def surfaceDbar (κ : OpenPartialHomeomorph X.S ℂ) (f : X.S → V) (z : X.S) : V :=
  dbarW (fun w => f (κ.symm w)) (κ z)

lemma smoothNear_surfaceDbar {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {f : X.S → V}
    {y : X.S} (hy : y ∈ κ.source) (h : SmoothNear f y) : SmoothNear (surfaceDbar κ f) y := by
  rw [smoothNear_iff_read hκ hy] at h ⊢
  have h1 : ∀ᶠ w in 𝓝 (κ y), ContDiffAt ℝ ∞ (dbarW fun w => f (κ.symm w)) w := by
    filter_upwards [h] with w hw
    have h2 : ContDiffAt ℝ ∞ (fderiv ℝ fun w => f (κ.symm w)) w := hw.fderiv_right (by simp)
    have h3 : ∀ v : ℂ, ContDiffAt ℝ ∞ (fun x => fderiv ℝ (fun w => f (κ.symm w)) x v) w := fun v =>
      h2.clm_apply contDiffAt_const
    exact ((h3 1).add ((frameMulI V).contDiff.contDiffAt.comp w (h3 Complex.I))).const_smul (1 / 2 : ℝ)
  filter_upwards [eventually_eventually_nhds.2 h1, eventually_eventually_nhds.2
    (κ.open_target.mem_nhds (κ.map_source hy))] with w h2 h3
  refine h2.self_of_nhds.congr_of_eventuallyEq ?_
  filter_upwards [h3] with x hx
  rw [surfaceDbar, κ.right_inv hx]

lemma dbarS_eq_surfaceDbar {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {f : X.S → V}
    {z : X.S} (hz : z ∈ κ.source) (hf : SmoothNear f z) :
    dbarS f z = (starRingEnd ℂ) (coDeriv κ z) • surfaceDbar κ f z :=
  dbarS_eq hκ hz (hf.differentiableAt hκ hz)

/-! ## 5. Local solutions -/

/-- **The equation `∂̄k = s` near a point.** -/
theorem exists_dbarS_near {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {s : X.S → V}
    {y : X.S} (hy : y ∈ κ.source) (hs : SmoothNear s y) :
    ∃ k : X.S → V, SmoothNear k y ∧ ∀ᶠ z in 𝓝 y, surfaceDbar κ k z = s z := by
  obtain ⟨k, h1, h2⟩ := exists_dbar_near ((smoothNear_iff_read hκ hy).1 hs)
  have h3 : (fun w => k (κ (κ.symm w))) =ᶠ[𝓝 (κ y)] k := by
    filter_upwards [κ.open_target.mem_nhds (κ.map_source hy)] with w hw
    rw [κ.right_inv hw]
  refine ⟨fun z => k (κ z), (smoothNear_iff_read hκ hy).2 ?_, ?_⟩
  · filter_upwards [eventually_eventually_nhds.2 h3] with w hw
    exact h1.contDiffAt.congr_of_eventuallyEq hw
  · filter_upwards [(eventually_chart hy).2 (eventually_eventually_nhds.2 h3),
      (eventually_chart hy).2 h2, κ.open_source.mem_nhds hy] with z h4 h5 h6
    rw [surfaceDbar, dbarW_congr h4, h5, κ.left_inv h6]

/-- **Holomorphic extension**: a function which is continuous at `y`, smooth off `y` with `∂̄f = 0`
there, is holomorphic near `y`. -/
theorem holAtW_of_dbar_zero {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {f : X.S → V}
    {y : X.S} (hy : y ∈ κ.source) (hc : ContinuousAt f y)
    (h : ∀ᶠ z in 𝓝[≠] y, DifferentiableAt ℝ (fun w => f (κ.symm w)) (κ z) ∧ surfaceDbar κ f z = 0) :
    HolAtW f y := by
  rw [holAtW_iff hκ hy]
  have h1 := tendsto_symm hy
  refine analyticAt_of_dbar_zero ?_ ?_
  · rw [ContinuousAt, κ.left_inv hy]; exact hc.tendsto.comp h1
  · rw [eventually_nhdsWithin_iff] at h ⊢
    filter_upwards [h1.eventually h, κ.open_target.mem_nhds (κ.map_source hy)] with w h2 h3 h4
    have h5 := h2 fun h => h4 (by
      rw [mem_singleton_iff] at h ⊢; rw [← h, κ.right_inv h3])
    rw [surfaceDbar, κ.right_inv h3] at h5
    exact h5

lemma holAtW_of_dbar_zero' {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {f : X.S → V}
    {y : X.S} (hy : y ∈ κ.source) (hs : SmoothNear f y) (h : ∀ᶠ z in 𝓝[≠] y, surfaceDbar κ f z = 0) :
    HolAtW f y := by
  refine holAtW_of_dbar_zero hκ hy hs.continuousAt_near ?_
  filter_upwards [h, mem_nhdsWithin_of_mem_nhds hs.eventually_near,
    mem_nhdsWithin_of_mem_nhds (κ.open_source.mem_nhds hy)]
    with z h1 h2 h3 using ⟨h2.differentiableAt hκ h3, h1⟩

end GWMemoir.General
