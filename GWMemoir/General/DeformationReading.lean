import GWMemoir.General.DbarCohomology
import GWMemoir.General.DeformationCauchyHolder

/-!
# Vector fields and fields of endomorphisms in charts

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, p. 15: the operator `∂̄ : Γ₀(α) → Ω^{0,1}(α)` "in holomorphic coordinates".

A smooth chart `φ` of the surface `S` with values in a normed space `F` (`F = ℂ`, or the model of
`S`) has a differential `dc φ x : T_x S → F` with inverse `dci φ x`.  A vector field `V` is read as
the function `readV φ V`, a field of endomorphisms `A` of `TS` as `readE φ A`, on the image of `φ`.

* `SmoothChart`; `HolChart.smoothChart`: holomorphic charts are smooth; `smoothChart_chartAt`.
* `readV_change`, `readE_change`: the change of the chart.
* `SmoothVectorField.read`, `SmoothField.read`, `smoothVectorField_of_read`, `smoothField_of_read`:
  smoothness of sections of `TS` and `End(TS)` is smoothness of the readings, in one chart at every
  point or in all charts.
* **`isDbar_iff_coeff`**: `A = ∂̄ξ` means that the coefficient of `A` is `∂f/∂\bar z`, `f` the reading of
  `ξ`, in every holomorphic chart; `isDbar_of_coeff`: one chart at every point suffices.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex

noncomputable section

namespace GWMemoir.General

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-! ## 1. Smooth charts -/

/-- A smooth chart of the surface with values in `F`. -/
structure SmoothChart (φ : OpenPartialHomeomorph M F) : Prop where
  smooth : ∀ y ∈ φ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ φ y
  smooth_symm : ∀ z ∈ φ.target, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E2) ∞ φ.symm z

lemma HolChart.smoothChart {k : AlmostComplexStructure E2 M} {φ : OpenPartialHomeomorph M ℂ}
    (h : HolChart k φ) : SmoothChart φ := ⟨h.smooth, h.smooth_symm⟩

lemma smoothChart_chartAt (x : M) : SmoothChart (chartAt E2 x) :=
  ⟨fun _ hy => contMDiffAt_extChartAt' (I := 𝓘(ℝ, E2)) hy,
    fun _ hz => (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (n := ∞) (H := E2) (x := x)).contMDiffAt
      ((chartAt E2 x).open_target.mem_nhds hz)⟩

/-- The differential of a chart at `x`. -/
def dc (φ : OpenPartialHomeomorph M F) (x : M) : E2 →L[ℝ] F := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, F) φ x

/-- The differential of the inverse of a chart at `φ(x)`. -/
def dci (φ : OpenPartialHomeomorph M F) (x : M) : F →L[ℝ] E2 :=
  mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E2) φ.symm (φ x)

namespace SmoothChart

variable {φ : OpenPartialHomeomorph M F} {ψ : OpenPartialHomeomorph M F'}

lemma hasMFDerivAt (hφ : SmoothChart φ) {x : M} (hx : x ∈ φ.source) :
    HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, F) φ x (dc (F := F) φ x) :=
  ((hφ.smooth x hx).mdifferentiableAt (by simp)).hasMFDerivAt

lemma hasMFDerivAt_symm (hφ : SmoothChart φ) {x : M} (hx : x ∈ φ.source) :
    HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, E2) φ.symm (φ x) (dci (F := F) φ x) :=
  ((hφ.smooth_symm _ (φ.map_source hx)).mdifferentiableAt (by simp)).hasMFDerivAt

lemma dci_comp_dc (hφ : SmoothChart φ) {x : M} (hx : x ∈ φ.source) :
    (dci φ x).comp (dc φ x) = ContinuousLinearMap.id ℝ E2 := by
  have h1 := (hφ.hasMFDerivAt_symm hx).comp x (hφ.hasMFDerivAt hx)
  have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ.symm ∘ φ) x
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E2) x)) :=
    (hasMFDerivAt_id x).congr_of_eventuallyEq (by
      filter_upwards [φ.open_source.mem_nhds hx] with y hy
      rw [comp_apply, φ.left_inv hy]; rfl)
  exact hasMFDerivAt_unique h1 h2

@[simp] lemma dci_dc (hφ : SmoothChart φ) {x : M} (hx : x ∈ φ.source) (v : E2) :
    dci φ x (dc φ x v) = v :=
  congrArg (fun T : E2 →L[ℝ] E2 => T v) (hφ.dci_comp_dc hx)

/-- **The change of charts** has the differential `dψ ∘ dφ⁻¹`. -/
lemma hasFDerivAt_change (hφ : SmoothChart φ) (hψ : SmoothChart ψ) {x : M}
    (hx : x ∈ φ.source) (hx' : x ∈ ψ.source) :
    HasFDerivAt (fun z => ψ (φ.symm z)) ((dc ψ x).comp (dci φ x)) (φ x) := by
  have h1 := HasMFDerivAt.comp (φ x) (g := ψ) (f := φ.symm)
    (by rw [φ.left_inv hx]; exact hψ.hasMFDerivAt hx') (hφ.hasMFDerivAt_symm hx)
  exact hasMFDerivAt_iff_hasFDerivAt.1 h1

lemma contDiffAt_change (hφ : SmoothChart φ) (hψ : SmoothChart ψ) {x : M}
    (hx : x ∈ φ.source) (hx' : x ∈ ψ.source) :
    ContDiffAt ℝ ∞ (fun z => ψ (φ.symm z)) (φ x) := by
  rw [← contMDiffAt_iff_contDiffAt]
  refine ContMDiffAt.comp (φ x) (g := ψ) (f := φ.symm) ?_ (hφ.smooth_symm _ (φ.map_source hx))
  rw [φ.left_inv hx]; exact hψ.smooth x hx'

lemma dc_comp_dci (hφ : SmoothChart φ) {x : M} (hx : x ∈ φ.source) :
    (dc φ x).comp (dci φ x) = ContinuousLinearMap.id ℝ F := by
  refine (hφ.hasFDerivAt_change hφ hx hx).unique ((hasFDerivAt_id (φ x)).congr_of_eventuallyEq ?_)
  filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with z hz
  exact φ.right_inv hz

@[simp] lemma dc_dci (hφ : SmoothChart φ) {x : M} (hx : x ∈ φ.source) (w : F) :
    dc φ x (dci φ x w) = w :=
  congrArg (fun T : F →L[ℝ] F => T w) (hφ.dc_comp_dci hx)

/-- `z` near `φ(x)` gives points near `x`. -/
lemma eventually_symm {x : M} (hx : x ∈ φ.source) {p : M → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∀ᶠ z in 𝓝 (φ x), z ∈ φ.target ∧ p (φ.symm z) := by
  have h1 := φ.continuousAt_symm (φ.map_source hx)
  rw [ContinuousAt, φ.left_inv hx] at h1
  filter_upwards [φ.open_target.mem_nhds (φ.map_source hx), h1.eventually h] with z hz hz'
  exact ⟨hz, hz'⟩

end SmoothChart

/-! ## 2. The readings -/

/-- The vector field `V` read in the chart `φ`. -/
def readV (φ : OpenPartialHomeomorph M F) (V : M → E2) (z : F) : F :=
  dc φ (φ.symm z) (V (φ.symm z))

/-- The field `A` of endomorphisms of `TS` read in the chart `φ`. -/
def readE (φ : OpenPartialHomeomorph M F) (A : M → E2 →L[ℝ] E2) (z : F) : F →L[ℝ] F :=
  (dc φ (φ.symm z)).comp ((A (φ.symm z)).comp (dci φ (φ.symm z)))

section Read

variable {φ : OpenPartialHomeomorph M F} {ψ : OpenPartialHomeomorph M F'}

lemma readV_apply {x : M} (hx : x ∈ φ.source) (V : M → E2) :
    readV φ V (φ x) = dc φ x (V x) := by rw [readV, φ.left_inv hx]

lemma readE_apply {x : M} (hx : x ∈ φ.source) (A : M → E2 →L[ℝ] E2) (w : F) :
    readE φ A (φ x) w = dc φ x (A x (dci φ x w)) := by
  rw [readE, φ.left_inv hx]; rfl

/-- **The change of the chart** for a vector field. -/
lemma readV_change (hφ : SmoothChart φ) (hψ : SmoothChart ψ) (V : M → E2) {x : M}
    (hx : x ∈ φ.source) (hx' : x ∈ ψ.source) :
    readV ψ V (ψ x) = fderiv ℝ (fun z => ψ (φ.symm z)) (φ x) (readV φ V (φ x)) := by
  rw [(hφ.hasFDerivAt_change hψ hx hx').fderiv, readV_apply hx', readV_apply hx,
    ContinuousLinearMap.comp_apply, hφ.dci_dc hx]

/-- **The change of the chart** for a field of endomorphisms. -/
lemma readE_change (hφ : SmoothChart φ) (hψ : SmoothChart ψ) (A : M → E2 →L[ℝ] E2)
    {x : M} (hx : x ∈ φ.source) (hx' : x ∈ ψ.source) :
    readE ψ A (ψ x) = (fderiv ℝ (fun z => ψ (φ.symm z)) (φ x)).comp
      ((readE φ A (φ x)).comp (fderiv ℝ (fun z => φ (ψ.symm z)) (ψ x))) := by
  rw [(hφ.hasFDerivAt_change hψ hx hx').fderiv, (hψ.hasFDerivAt_change hφ hx' hx).fderiv]
  ext w
  simp only [ContinuousLinearMap.comp_apply]
  rw [readE_apply hx', readE_apply hx, hφ.dci_dc hx, hφ.dci_dc hx]

variable (φ) in
lemma readV_congr {V W : M → E2} {x : M} (hx : x ∈ φ.source) (h : V =ᶠ[𝓝 x] W) :
    readV φ V =ᶠ[𝓝 (φ x)] readV φ W := by
  filter_upwards [SmoothChart.eventually_symm hx h] with z hz
  rw [readV, readV, hz.2]

variable (φ) in
lemma readE_congr {A B : M → E2 →L[ℝ] E2} {x : M} (hx : x ∈ φ.source) (h : A =ᶠ[𝓝 x] B) :
    readE φ A =ᶠ[𝓝 (φ x)] readE φ B := by
  filter_upwards [SmoothChart.eventually_symm hx h] with z hz
  rw [readE, readE, hz.2]

/-- Smoothness at a point can be tested in any chart. -/
lemma contDiffAt_readV_change (hφ : SmoothChart φ) (hψ : SmoothChart ψ) {V : M → E2}
    {x : M} (hx : x ∈ φ.source) (hx' : x ∈ ψ.source)
    (h : ContDiffAt ℝ ∞ (readV φ V) (φ x)) : ContDiffAt ℝ ∞ (readV ψ V) (ψ x) := by
  have h1 := hψ.contDiffAt_change hφ hx' hx
  have h2 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (fun z => ψ (φ.symm z)) z) (φ x) :=
    (hφ.contDiffAt_change hψ hx hx').fderiv_right (by simp)
  have e : φ (ψ.symm (ψ x)) = φ x := by rw [ψ.left_inv hx']
  have h3 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (fun z => ψ (φ.symm z)) (φ (ψ.symm z))
      (readV φ V (φ (ψ.symm z)))) (ψ x) :=
    ContDiffAt.clm_apply (ContDiffAt.fun_comp (ψ x)
        (g := fun z => fderiv ℝ (fun z => ψ (φ.symm z)) z) (by rw [e]; exact h2) h1)
      (ContDiffAt.fun_comp (ψ x) (g := readV φ V) (by rw [e]; exact h) h1)
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [SmoothChart.eventually_symm hx' (φ.open_source.mem_nhds hx)] with z ⟨hz, hz'⟩
  have := readV_change hφ hψ V hz' (ψ.map_target hz)
  rwa [ψ.right_inv hz] at this

lemma contDiffAt_readE_change (hφ : SmoothChart φ) (hψ : SmoothChart ψ)
    {A : M → E2 →L[ℝ] E2} {x : M} (hx : x ∈ φ.source) (hx' : x ∈ ψ.source)
    (h : ContDiffAt ℝ ∞ (readE φ A) (φ x)) : ContDiffAt ℝ ∞ (readE ψ A) (ψ x) := by
  have h1 := hψ.contDiffAt_change hφ hx' hx
  have h2 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (fun z => ψ (φ.symm z)) z) (φ x) :=
    (hφ.contDiffAt_change hψ hx hx').fderiv_right (by simp)
  have h4 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (fun z => φ (ψ.symm z)) z) (ψ x) :=
    h1.fderiv_right (by simp)
  have e : φ (ψ.symm (ψ x)) = φ x := by rw [ψ.left_inv hx']
  have h3 : ContDiffAt ℝ ∞ (fun z => (fderiv ℝ (fun z => ψ (φ.symm z)) (φ (ψ.symm z))).comp
      ((readE φ A (φ (ψ.symm z))).comp (fderiv ℝ (fun z => φ (ψ.symm z)) z))) (ψ x) :=
    ContDiffAt.clm_comp (ContDiffAt.fun_comp (ψ x)
        (g := fun z => fderiv ℝ (fun z => ψ (φ.symm z)) z) (by rw [e]; exact h2) h1)
      ((ContDiffAt.fun_comp (ψ x) (g := readE φ A) (by rw [e]; exact h) h1).clm_comp h4)
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [SmoothChart.eventually_symm hx' (φ.open_source.mem_nhds hx)] with z ⟨hz, hz'⟩
  have := readE_change hφ hψ A hz' (ψ.map_target hz)
  rwa [ψ.right_inv hz] at this

end Read

/-! ## 3. Smooth sections -/

lemma dc_chartAt {x₀ x : M} (hx : x ∈ (chartAt E2 x₀).source) :
    dc (chartAt E2 x₀) x = tangentCoordChange 𝓘(ℝ, E2) x x₀ x := by
  have h1 := ((smoothChart_chartAt x₀).smooth x hx).mdifferentiableAt (by simp)
  have h2 := h1.mfderiv
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (chartAt E2 x₀) x = _
  rw [h2, tangentCoordChange_def]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp]
  rfl

lemma dci_chartAt {x₀ x : M} (hx : x ∈ (chartAt E2 x₀).source) :
    dci (chartAt E2 x₀) x = tangentCoordChange 𝓘(ℝ, E2) x₀ x x := by
  have hx1 : x ∈ (extChartAt 𝓘(ℝ, E2) x₀).source := by rwa [extChartAt_source]
  have hxx := mem_extChartAt_source (I := 𝓘(ℝ, E2)) x
  ext1 v
  have h := (smoothChart_chartAt x₀).dc_dci hx v
  rw [dc_chartAt hx] at h
  have h2 := congrArg (tangentCoordChange 𝓘(ℝ, E2) x₀ x x) h
  rwa [tangentCoordChange_comp ⟨⟨hxx, hx1⟩, hxx⟩, tangentCoordChange_self hxx] at h2

lemma inTC_eq_readE (A : M → E2 →L[ℝ] E2) {x₀ x : M} (hx : x ∈ (chartAt E2 x₀).source) :
    inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id A x₀ x =
      readE (chartAt E2 x₀) A (chartAt E2 x₀ x) := by
  rw [inTangentCoordinates_eq (𝕜 := ℝ) _ _ _ hx hx]
  ext1 v
  rw [readE_apply hx, dc_chartAt hx, dci_chartAt hx]
  rfl

lemma smoothField_iff_chartAt {A : M → E2 →L[ℝ] E2} : SmoothField A ↔
    ∀ x₀, ContDiffAt ℝ ∞ (readE (chartAt E2 x₀) A) (chartAt E2 x₀ x₀) := by
  refine forall_congr' fun x₀ => ?_
  have hx₀ := mem_chart_source E2 x₀
  have hc := smoothChart_chartAt x₀
  constructor
  · intro h
    rw [← contMDiffAt_iff_contDiffAt]
    have h1 := ContMDiffAt.comp (chartAt E2 x₀ x₀)
      (g := inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id A x₀) (f := (chartAt E2 x₀).symm)
      (by rw [(chartAt E2 x₀).left_inv hx₀]; exact h) (hc.smooth_symm _ (mem_chart_target E2 x₀))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E2 x₀).open_target.mem_nhds (mem_chart_target E2 x₀)] with z hz
    rw [comp_apply, inTC_eq_readE A ((chartAt E2 x₀).map_target hz), (chartAt E2 x₀).right_inv hz]
  · intro h
    have h1 := ContMDiffAt.comp x₀ (contMDiffAt_iff_contDiffAt.2 h) (hc.smooth x₀ hx₀)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E2 x₀).open_source.mem_nhds hx₀] with x hx
    rw [comp_apply, inTC_eq_readE A hx]

lemma smoothVectorField_iff_chartAt {V : M → E2} : SmoothVectorField V ↔
    ∀ x₀, ContDiffAt ℝ ∞ (readV (chartAt E2 x₀) V) (chartAt E2 x₀ x₀) := by
  refine forall_congr' fun x₀ => ?_
  have hx₀ := mem_chart_source E2 x₀
  have hc := smoothChart_chartAt x₀
  constructor
  · intro h
    rw [← contMDiffAt_iff_contDiffAt]
    have h1 := ContMDiffAt.comp (chartAt E2 x₀ x₀)
      (g := fun x => tangentCoordChange 𝓘(ℝ, E2) x x₀ x (V x)) (f := (chartAt E2 x₀).symm)
      (by rw [(chartAt E2 x₀).left_inv hx₀]; exact h) (hc.smooth_symm _ (mem_chart_target E2 x₀))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E2 x₀).open_target.mem_nhds (mem_chart_target E2 x₀)] with z hz
    rw [comp_apply, readV, dc_chartAt ((chartAt E2 x₀).map_target hz)]
  · intro h
    have h1 := ContMDiffAt.comp x₀ (contMDiffAt_iff_contDiffAt.2 h) (hc.smooth x₀ hx₀)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E2 x₀).open_source.mem_nhds hx₀] with x hx
    rw [comp_apply, readV_apply hx, dc_chartAt hx]

/-- **A smooth vector field has smooth readings in all charts.** -/
theorem SmoothVectorField.read {V : M → E2} (h : SmoothVectorField V)
    {φ : OpenPartialHomeomorph M F} (hφ : SmoothChart φ) {x : M} (hx : x ∈ φ.source) :
    ContDiffAt ℝ ∞ (readV φ V) (φ x) :=
  contDiffAt_readV_change (smoothChart_chartAt x) hφ (mem_chart_source E2 x) hx
    (smoothVectorField_iff_chartAt.1 h x)

/-- **A smooth field of endomorphisms has smooth readings in all charts.** -/
theorem SmoothField.read {A : M → E2 →L[ℝ] E2} (h : SmoothField A)
    {φ : OpenPartialHomeomorph M F} (hφ : SmoothChart φ) {x : M} (hx : x ∈ φ.source) :
    ContDiffAt ℝ ∞ (readE φ A) (φ x) :=
  contDiffAt_readE_change (smoothChart_chartAt x) hφ (mem_chart_source E2 x) hx
    (smoothField_iff_chartAt.1 h x)

theorem SmoothVectorField.contDiffOn {V : M → E2} (h : SmoothVectorField V)
    {φ : OpenPartialHomeomorph M F} (hφ : SmoothChart φ) :
    ContDiffOn ℝ ∞ (readV φ V) φ.target := fun z hz => by
  have := h.read hφ (φ.map_target hz)
  rw [φ.right_inv hz] at this
  exact this.contDiffWithinAt

theorem SmoothField.contDiffOn {A : M → E2 →L[ℝ] E2} (h : SmoothField A)
    {φ : OpenPartialHomeomorph M F} (hφ : SmoothChart φ) :
    ContDiffOn ℝ ∞ (readE φ A) φ.target := fun z hz => by
  have := h.read hφ (φ.map_target hz)
  rw [φ.right_inv hz] at this
  exact this.contDiffWithinAt

/-- **Smoothness of a vector field** is tested in one chart at every point. -/
theorem smoothVectorField_of_read {V : M → E2} (h : ∀ x, ∃ φ : OpenPartialHomeomorph M F,
    SmoothChart φ ∧ x ∈ φ.source ∧ ContDiffAt ℝ ∞ (readV φ V) (φ x)) : SmoothVectorField V :=
  smoothVectorField_iff_chartAt.2 fun x => by
    obtain ⟨φ, hφ, hx, h1⟩ := h x
    exact contDiffAt_readV_change hφ (smoothChart_chartAt x) hx (mem_chart_source E2 x) h1

/-- **Smoothness of a field of endomorphisms** is tested in one chart at every point. -/
theorem smoothField_of_read {A : M → E2 →L[ℝ] E2} (h : ∀ x, ∃ φ : OpenPartialHomeomorph M F,
    SmoothChart φ ∧ x ∈ φ.source ∧ ContDiffAt ℝ ∞ (readE φ A) (φ x)) : SmoothField A :=
  smoothField_iff_chartAt.2 fun x => by
    obtain ⟨φ, hφ, hx, h1⟩ := h x
    exact contDiffAt_readE_change hφ (smoothChart_chartAt x) hx (mem_chart_source E2 x) h1

/-! ## 4. The operator `∂̄` in holomorphic charts -/

section Dbar

variable {k : AlmostComplexStructure E2 M} {φ ψ : OpenPartialHomeomorph M ℂ}

/-- The coefficient `s` of the antilinear form `s d\bar z` which `A` is in the chart `φ`. -/
def coeff (φ : OpenPartialHomeomorph M ℂ) (A : M → E2 →L[ℝ] E2) (z : ℂ) : ℂ := readE φ A z 1

lemma HolChart.dci_I (h : HolChart k φ) {x : M} (hx : x ∈ φ.source) (w : ℂ) :
    dci φ x (I * w) = k.J x (dci φ x w) := by
  refine h.dC_injective hx ?_
  rw [h.holo x hx]
  change dc φ x (dci φ x (I * w)) = I * dc φ x (dci φ x w)
  rw [h.smoothChart.dc_dci hx, h.smoothChart.dc_dci hx]

/-- A real-linear map which anticommutes with `i` is `w ↦ L(1) \bar w`. -/
lemma antilinear_apply {L : ℂ →L[ℝ] ℂ} (h : ∀ w, L (I * w) = -(I * L w)) (w : ℂ) :
    L w = L 1 * (starRingEnd ℂ) w := by
  have h1 : L I = -(I * L 1) := by simpa using h 1
  conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • I by
    rw [real_smul, real_smul, mul_one, re_add_im]]
  rw [map_add, map_smul, map_smul, h1, real_smul, real_smul]
  apply Complex.ext <;> simp <;> ring

/-- An antilinear field in a holomorphic chart. -/
lemma readE_antilinear (h : HolChart k φ) (A : Omega01 k) {z : ℂ} (hz : z ∈ φ.target) (w : ℂ) :
    readE φ A.val z w = coeff φ A.val z * (starRingEnd ℂ) w := by
  refine antilinear_apply (fun w => ?_) w
  have hx := φ.map_target hz
  have h1 : ∀ w, readE φ A.val z w =
      dc φ (φ.symm z) (A.val (φ.symm z) (dci φ (φ.symm z) w)) := fun w => rfl
  rw [h1, h1, h.dci_I hx, A.anti, map_neg]
  exact congrArg Neg.neg (h.holo _ hx _)

/-- `Df` of the reading of a function on `S`. -/
lemma dC_eq_fderiv (hφ : SmoothChart φ) {f : M → ℂ} {x : M} (hx : x ∈ φ.source)
    (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) f x) (v : E2) :
    dC f x v = fderiv ℝ (fun z => f (φ.symm z)) (φ x) (dc φ x v) := by
  have h1 := HasMFDerivAt.comp (φ x) (g := f) (f := φ.symm)
    (by rw [φ.left_inv hx]; exact hf.hasMFDerivAt) (hφ.hasMFDerivAt_symm hx)
  have h2 : HasFDerivAt (fun z => f (φ.symm z)) ((dC f x).comp (dci φ x)) (φ x) :=
    hasMFDerivAt_iff_hasFDerivAt.1 h1
  rw [h2.fderiv, ContinuousLinearMap.comp_apply, hφ.dci_dc hx]

/-- **`∂̄ξ` in a holomorphic chart is `(∂f/∂\bar z) d\bar z`**, `f` the reading of `ξ`. -/
theorem isDbar_iff_coeff {V : M → E2} (hV : SmoothVectorField V) (A : Omega01 k) :
    IsDbar k V A.val ↔ ∀ φ, HolChart k φ → ∀ x ∈ φ.source,
      dbar nodeKS_J (readV φ V) (φ x) = coeff φ A.val (φ x) := by
  refine forall_congr' fun φ => forall_congr' fun hφ => forall_congr' fun x =>
    forall_congr' fun hx => ?_
  have hf := mdiffAt_readVF hφ hV hx
  have e : ∀ v, dC (readVF φ V) x v = fderiv ℝ (readV φ V) (φ x) (dc φ x v) :=
    fun v => dC_eq_fderiv hφ.smoothChart hx hf v
  have hsq : ∀ L : ℂ →L[ℝ] ℂ, ∀ w, L w + I * L (I * w) =
      (L 1 + I * L I) * (starRingEnd ℂ) w := fun L w => by
    have h1 := antilinear_apply (L := L + ((ContinuousLinearMap.mul ℝ ℂ) I).comp
      (L.comp ((ContinuousLinearMap.mul ℝ ℂ) I))) (fun w => by
        change L (I * w) + I * L (I * (I * w)) = -(I * (L w + I * L (I * w)))
        rw [← mul_assoc I I w, I_mul_I, neg_one_mul, map_neg]
        linear_combination L (I * w) * I_mul_I) w
    change L w + I * L (I * w) = (L 1 + I * L (I * 1)) * (starRingEnd ℂ) w at h1
    rwa [mul_one] at h1
  have hA : ∀ v, dC φ x (A.val x v) = coeff φ A.val (φ x) * (starRingEnd ℂ) (dc φ x v) :=
    fun v => by
      rw [← readE_antilinear hφ A (φ.map_source hx), readE_apply hx, hφ.smoothChart.dci_dc hx]
      rfl
  have hk : ∀ v, dc φ x (k.J x v) = I * dc φ x v := hφ.holo x hx
  rw [nodeKS_dbar_apply]
  constructor
  · intro h
    have h1 := h (dci φ x 1)
    rw [hA, e, e, hk, hsq, hφ.smoothChart.dc_dci hx, map_one, mul_one, mul_one] at h1
    rw [← h1]; ring
  · intro h v
    rw [hA, e, e, hk, hsq, ← h]; ring

/-- It is enough to have the equation in one holomorphic chart at every point. -/
theorem isDbar_of_coeff {m : ℕ} {X : NodalSurface m} {k : AlmostComplexStructure E2 X.S}
    {V : X.S → E2} (hV : SmoothVectorField V) (A : Omega01 k)
    (h : ∀ x, ∃ φ, HolChart k φ ∧ x ∈ φ.source ∧
      dbar nodeKS_J (readV φ V) (φ x) = coeff φ A.val (φ x)) : IsDbar k V A.val := by
  obtain ⟨B, hB⟩ := exists_isDbar k hV
  have e : A = B := Omega01.ext fun x v => by
    obtain ⟨φ, hφ, hx, h1⟩ := h x
    have h2 := (isDbar_iff_coeff hV B).1 hB φ hφ x hx
    have h3 : readE φ A.val (φ x) (dc φ x v) = readE φ B.val (φ x) (dc φ x v) := by
      rw [readE_antilinear hφ A (φ.map_source hx), readE_antilinear hφ B (φ.map_source hx),
        ← h1, h2]
    rw [readE_apply hx, readE_apply hx, hφ.smoothChart.dci_dc hx] at h3
    exact hφ.dC_injective hx h3
  rw [e]; exact hB

end Dbar

end GWMemoir.General
