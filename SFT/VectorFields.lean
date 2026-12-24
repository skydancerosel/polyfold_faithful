import SFT.TopForm

/-!
# Vector fields and the Lie derivative of a `1`-form

Preparation for Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.1.

`Q` is a smooth manifold without boundary modelled on a normed space `E`.  As in Mathlib, the tangent
space `T_qQ` is the model space `E`, the tangent vectors being read in the chart `chartAt E q`; so a
vector field is a function `X : Q → E`, and a `k`-form is a function on `Q` with values in the
alternating `k`-linear forms on `E` (a `ManifoldForm`).  A vector field is read in the chart at `q` by `fieldChart X q`, and it is smooth if
these readings are.  The Lie derivative of a `1`-form is given by the usual formula in the chart at
each point, `(L_X λ)(v) = Dλ(X) v + λ(DX v)`; `lieDerivOne_eq` is Cartan's formula
`L_X λ = d(λ(X)) + i_X dλ`, which shows that the result does not depend on charts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped Manifold
open Polyfold Polyfold.ManifoldForm

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

namespace SFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]

variable (E Q) in
/-- `k`-forms on a manifold `Q` modelled on `E`. -/
abbrev Form (k : ℕ) : Type _ := Q → E [⋀^Fin k]→L[ℝ] ℝ

/-- The expression of a form in the chart at `q` (this is `ManifoldForm.chartForm`). -/
def formChart [IsManifold 𝓘(ℝ, E) ∞ Q] {k : ℕ} (η : Form E Q k) (q : Q) (y : E) :
    E [⋀^Fin k]→L[ℝ] ℝ :=
  (η ((extChartAt 𝓘(ℝ, E) q).symm y)).compContinuousLinearMap
    (tangentCoordChange 𝓘(ℝ, E) q ((extChartAt 𝓘(ℝ, E) q).symm y) ((extChartAt 𝓘(ℝ, E) q).symm y))

/-- A smooth form: its expressions in the charts are smooth. -/
def IsSmoothForm [IsManifold 𝓘(ℝ, E) ∞ Q] {k : ℕ} (η : Form E Q k) : Prop :=
  ∀ q : Q, ContDiffOn ℝ ∞ (formChart η q) (extChartAt 𝓘(ℝ, E) q).target

/-- The exterior derivative on `Q`. -/
def dForm {k : ℕ} (η : Form E Q k) : Form E Q (k + 1) :=
  ManifoldForm.extDeriv (I := 𝓘(ℝ, E)) (M := Q) η

variable (E Q) in
/-- Vector fields on `Q`, without regularity. -/
abbrev VField : Type _ := Q → E

variable [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- The vector field `X` read in the chart at `q`. -/
def fieldChart (X : VField E Q) (q : Q) (y : E) : E :=
  tangentCoordChange 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) q).symm y) q ((extChartAt 𝓘(ℝ, E) q).symm y)
    (X ((extChartAt 𝓘(ℝ, E) q).symm y))

/-- A smooth vector field: its readings in the charts are smooth. -/
def IsSmoothField (X : VField E Q) : Prop :=
  ∀ q : Q, ContDiffOn ℝ ∞ (fieldChart X q) (extChartAt 𝓘(ℝ, E) q).target

/-! ### Reading forms and fields in a chart -/

section Chart

variable {q p : Q}

/-- `T_y(φ_q⁻¹)`, `y = φ_q(p)`, with `T_pQ` read in the chart at `p`. -/
abbrev frameAt (q p : Q) : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) q p p

/-- The inverse of `frameAt q p`: the derivative of the chart at `q`, at the point `p`. -/
abbrev coframeAt (q p : Q) : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) p q p

theorem frameAt_coframeAt (hp : p ∈ (chartAt E q).source) (v : E) :
    frameAt q p (coframeAt q p v) = v := by
  rw [tangentCoordChange_comp, tangentCoordChange_self (mem_extChartAt_source _)]
  exact ⟨⟨mem_extChartAt_source _, by rwa [extChartAt_source]⟩, mem_extChartAt_source _⟩

theorem coframeAt_frameAt (hp : p ∈ (chartAt E q).source) (v : E) :
    coframeAt q p (frameAt q p v) = v := by
  rw [tangentCoordChange_comp, tangentCoordChange_self (by rwa [extChartAt_source])]
  exact ⟨⟨by rwa [extChartAt_source], mem_extChartAt_source _⟩, by rwa [extChartAt_source]⟩

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem symm_extChartAt (hp : p ∈ (chartAt E q).source) :
    (extChartAt 𝓘(ℝ, E) q).symm (extChartAt 𝓘(ℝ, E) q p) = p :=
  (extChartAt 𝓘(ℝ, E) q).left_inv (by rwa [extChartAt_source])

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem extChartAt_mem_target (hp : p ∈ (chartAt E q).source) :
    extChartAt 𝓘(ℝ, E) q p ∈ (extChartAt 𝓘(ℝ, E) q).target :=
  (extChartAt 𝓘(ℝ, E) q).map_source (by rwa [extChartAt_source])

theorem chartForm_at {k : ℕ} (η : Form E Q k) (hp : p ∈ (chartAt E q).source) (v : Fin k → E) :
    formChart η q (extChartAt 𝓘(ℝ, E) q p) v = η p (fun i => frameAt q p (v i)) := by
  rw [formChart, symm_extChartAt hp]; rfl

theorem fieldChart_at (X : VField E Q) (hp : p ∈ (chartAt E q).source) :
    fieldChart X q (extChartAt 𝓘(ℝ, E) q p) = coframeAt q p (X p) := by
  rw [fieldChart, symm_extChartAt hp]

theorem fieldChart_self (X : VField E Q) (q : Q) :
    fieldChart X q (extChartAt 𝓘(ℝ, E) q q) = X q := by
  rw [fieldChart_at X (mem_chart_source E q)]
  exact tangentCoordChange_self (mem_extChartAt_source _)

/-- A `1`-form evaluated on a field, in the chart. -/
theorem chartForm_one_field (l : Form E Q 1) (X : VField E Q) (hp : p ∈ (chartAt E q).source) :
    formChart l q (extChartAt 𝓘(ℝ, E) q p)
      ![fieldChart X q (extChartAt 𝓘(ℝ, E) q p)] = l p ![X p] := by
  rw [chartForm_at l hp, fieldChart_at X hp]
  congr 1
  funext i; fin_cases i
  exact frameAt_coframeAt hp _

theorem chartForm_one_at (l : Form E Q 1) (hp : p ∈ (chartAt E q).source) (v : E) :
    formChart l q (extChartAt 𝓘(ℝ, E) q p) ![v] = l p ![frameAt q p v] := by
  rw [chartForm_at l hp]; congr 1; funext i; fin_cases i; rfl

theorem chartForm_two_at (w : Form E Q 2) (hp : p ∈ (chartAt E q).source) (u v : E) :
    formChart w q (extChartAt 𝓘(ℝ, E) q p) ![u, v] =
      w p ![frameAt q p u, frameAt q p v] := by
  rw [chartForm_at w hp]; congr 1; funext i; fin_cases i <;> rfl

/-- The Reeb vectors correspond under the chart. -/
theorem isReebVector_chart {l : Form E Q 1} {w : Form E Q 2} {X : VField E Q}
    (hp : p ∈ (chartAt E q).source) (h : IsReebVector (l p) (w p) (X p)) :
    IsReebVector (formChart l q (extChartAt 𝓘(ℝ, E) q p))
      (formChart w q (extChartAt 𝓘(ℝ, E) q p))
      (fieldChart X q (extChartAt 𝓘(ℝ, E) q p)) where
  one := by rw [chartForm_one_field l X hp]; exact h.one
  ker v := by
    rw [chartForm_two_at w hp, fieldChart_at X hp, frameAt_coframeAt hp]; exact h.ker _

end Chart

/-! ### Smooth fields as sections of the tangent bundle -/

/-- A smooth vector field is a smooth section of the tangent bundle, in Mathlib's sense. -/
theorem IsSmoothField.section {X : VField E Q} (h : IsSmoothField X) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun q => (⟨q, X q⟩ : TangentBundle 𝓘(ℝ, E) Q)) := fun q => by
  refine (Bundle.contMDiffAt_section (F := E) (E := TangentSpace 𝓘(ℝ, E)) (s := X) q).2 ?_
  change ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x => tangentCoordChange 𝓘(ℝ, E) x q x (X x)) q
  have h1 : ContDiffAt ℝ ∞ (fieldChart X q) (extChartAt 𝓘(ℝ, E) q q) :=
    (h q).contDiffAt ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q))
  have h2 := h1.contMDiffAt.comp q (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := q))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E q).open_source.mem_nhds (mem_chart_source E q)] with p hp
  exact (fieldChart_at X hp).symm

/-! ### The Lie derivative of a `1`-form -/

/-- **The Lie derivative of a `1`-form** `λ` along `X`: in the chart at `q`,
`(L_X λ)(v) = Dλ(X) v + λ(DX v)`. -/
def lieDerivOne (X : VField E Q) (l : Form E Q 1) (q : Q) (v : E) : ℝ :=
  fderiv ℝ (formChart l q) (extChartAt 𝓘(ℝ, E) q q) (X q) ![v] +
    formChart l q (extChartAt 𝓘(ℝ, E) q q)
      ![fderiv ℝ (fieldChart X q) (extChartAt 𝓘(ℝ, E) q q) v]

/-- A smooth form is smooth in the charts. -/
theorem IsSmoothForm.contDiffAt {k : ℕ} {η : Form E Q k} (h : IsSmoothForm η) (q : Q) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) q).target) : ContDiffAt ℝ ∞ (formChart η q) y :=
  (h q).contDiffAt ((isOpen_extChartAt_target q).mem_nhds hy)

theorem dForm_eq_chart {k : ℕ} (η : Form E Q k) (q : Q) :
    dForm η q = _root_.extDeriv (formChart η q) (extChartAt 𝓘(ℝ, E) q q) :=
  extDeriv_eq_chart (I := 𝓘(ℝ, E)) (M := Q) η q

theorem IsSmoothForm.dForm {k : ℕ} {η : Form E Q k} (h : IsSmoothForm η) : IsSmoothForm (dForm η) :=
  ContMDiffForm.extDeriv (I := 𝓘(ℝ, E)) (M := Q) (r := ∞) h

/-- `d(dη) = 0`. -/
theorem dForm_dForm {k : ℕ} {η : Form E Q k} (h : IsSmoothForm η) : SFT.dForm (SFT.dForm η) = 0 :=
  ManifoldForm.extDeriv_extDeriv (I := 𝓘(ℝ, E)) (M := Q)
    (ContMDiffForm.of_le (I := 𝓘(ℝ, E)) (M := Q) h (by norm_cast))

/-- The expression of `dη` in a chart is `d` of the expression of `η`. -/
theorem formChart_dForm {k : ℕ} {η : Form E Q k} (h : IsSmoothForm η) (q : Q) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    formChart (SFT.dForm η) q =ᶠ[𝓝 y] _root_.extDeriv (formChart η q) :=
  chartForm_extDeriv_eventuallyEq (I := 𝓘(ℝ, E)) (M := Q)
    (ContMDiffForm.of_le (I := 𝓘(ℝ, E)) (M := Q) h (by norm_cast)) q hy

omit [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] in
/-- The derivative of `y ↦ λ_y(X_y)` on a normed space. -/
theorem hasFDerivAt_one_field {l : E → E [⋀^Fin 1]→L[ℝ] ℝ} {X : E → E} {y : E}
    (hl : DifferentiableAt ℝ l y) (hX : DifferentiableAt ℝ X y) (v : E) :
    fderiv ℝ (fun z => l z ![X z]) y v = fderiv ℝ l y v ![X y] + l y ![fderiv ℝ X y v] := by
  have h1 : (fun z => l z ![X z]) = fun z => oneL E (l z) (X z) := by
    funext z; rw [oneL_apply]
  have h2 := ((oneL E).hasFDerivAt.comp y hl.hasFDerivAt).clm_apply hX.hasFDerivAt
  rw [h1]
  refine (congrArg (fun L : E →L[ℝ] ℝ => L v) h2.fderiv).trans ?_
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply, oneL_apply]
  ring

/-- **Cartan's formula** for a `1`-form: `L_X λ = d(λ(X)) + i_X dλ`. -/
theorem lieDerivOne_eq {X : VField E Q} (hX : IsSmoothField X) {l : Form E Q 1}
    (hl : IsSmoothForm l) (q : Q) (v : E) :
    lieDerivOne X l q v =
      dfun 𝓘(ℝ, E) (fun p => l p ![X p]) q v + dForm l q ![X q, v] := by
  have hq := mem_extChartAt_target (I := 𝓘(ℝ, E)) q
  have hld := (hl.contDiffAt q hq).differentiableAt (by simp)
  have hXd : DifferentiableAt ℝ (fieldChart X q) (extChartAt 𝓘(ℝ, E) q q) :=
    ((hX q).contDiffAt ((isOpen_extChartAt_target q).mem_nhds hq)).differentiableAt (by simp)
  have h1 : dfun 𝓘(ℝ, E) (fun p => l p ![X p]) q =
      fderiv ℝ (fun z => formChart l q z ![fieldChart X q z])
        (extChartAt 𝓘(ℝ, E) q q) := by
    have hev : (fun z => formChart l q z ![fieldChart X q z]) =ᶠ[
        𝓝 (extChartAt 𝓘(ℝ, E) q q)] writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) q (fun p => l p ![X p]) := by
      filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds hq] with z hz
      have hp : (extChartAt 𝓘(ℝ, E) q).symm z ∈ (chartAt E q).source := by
        rw [← extChartAt_source 𝓘(ℝ, E)]; exact (extChartAt 𝓘(ℝ, E) q).map_target hz
      have := chartForm_one_field l X hp
      rw [(extChartAt 𝓘(ℝ, E) q).right_inv hz] at this
      exact this
    have hd : DifferentiableAt ℝ (fun z => formChart l q z ![fieldChart X q z])
        (extChartAt 𝓘(ℝ, E) q q) := by
      have h1 : (fun z => formChart l q z ![fieldChart X q z]) =
          fun z => oneL E (formChart l q z) (fieldChart X q z) := by
        funext z; rw [oneL_apply]
      rw [h1]
      exact ((oneL E).differentiableAt.comp _ hld).clm_apply hXd
    have hd' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun p => l p ![X p]) q
        (fderiv ℝ (fun z => formChart l q z ![fieldChart X q z])
          (extChartAt 𝓘(ℝ, E) q q)) := by
      refine ⟨?_, ?_⟩
      · have hc := hd.continuousAt.comp (continuousAt_extChartAt (I := 𝓘(ℝ, E)) q)
        refine hc.congr ?_
        filter_upwards [(chartAt E q).open_source.mem_nhds (mem_chart_source E q)] with p hp
        exact chartForm_one_field l X hp
      · exact (hd.hasFDerivAt.congr_of_eventuallyEq hev.symm).hasFDerivWithinAt
    exact hd'.mfderiv
  have h3 := hasFDerivAt_one_field hld hXd v
  have h4 := extDeriv_one_apply hld (X q) v
  rw [dForm_eq_chart, h1, lieDerivOne]
  refine Eq.trans ?_ (congrArg₂ (· + ·) h3 h4).symm
  rw [fieldChart_self]
  ring

end SFT
