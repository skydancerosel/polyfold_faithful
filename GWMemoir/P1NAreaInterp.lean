import GWMemoir.P1NAreaPos

/-!
# The comparison map by interpolation in one chart of the target

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.4 (p. 4).
This file constructs the comparison map `ŵ` of `GWMemoir.P1NAreaPos` from a map `w` and a model
map `w₀` on a component `C`.

Let `U ⊆ C` be open with `w` and `w₀` in `φ_q⁻¹(B(c, R))` on `U`, and `β : S → [0, 1]` smooth
with support in `U` and `β = 1` near the punctures `P` of `w`.  The interpolated map is

  `ŵ = φ_q⁻¹(V + β (V₀ - V))` on `U`, `V = φ_q ∘ w`, `V₀ = φ_q ∘ w₀`, and `ŵ = w` off `U`

(`p1naInterp`; its chart reading is `p1naInterpV`).  It is `w` where `β = 0` nearby and `w₀`
where `β = 1` nearby, and it is `C¹` on `C` if `w` is `C¹` on `C` off `P` and `w₀` is `C¹` on
`C`.  The pair `(w, ŵ)` satisfies `P1NACmp` with `K = supp β`, so `∫_C w*ω = ∫_C ŵ*ω`.

* `P1NAInterp`: the hypotheses.
* `P1NAInterp.eventuallyEq_of_zero`, `P1NAInterp.eventuallyEq_of_one`: `ŵ = w` and `ŵ = w₀` near
  points where `β = 0`, `β = 1` nearby.
* **`P1NAInterp.cmp`**: the comparison data for `(w, ŵ)`; **`P1NAInterp.area_eq`**.
* `P1NAInterp.pull_eq`: `ŵ*ω = V̂*ω_q` on `U`, `V̂ = V + β (V₀ - V)`.
* `p1na_mfderiv_interp`, `P1NAInterp.areaMD_interpV`:
  `dV̂ = dV + β (dV₀ - dV) + dβ ⊗ (V₀ - V)` on `U` off `P`.
* **`P1NAInterp.area_nonneg`**: `∫_C w*ω ≥ 0` if `ω(dw v, dw (j v)) ≥ 0` where `β = 0` nearby,
  `ω(dw₀ v, dw₀ (j v)) ≥ 0` where `β = 1` nearby, and `ω_q(dV̂ v, dV̂ (j v)) ≥ 0` at the remaining
  points of `U` (the collar, where `β` is not locally constant `0` or `1`).
* **`P1NAInterp.area_pos`**: `∫_C w*ω > 0` if moreover `ω(dw v, dw (j v)) > 0` for `v ≠ 0` at a
  point with `β = 0` nearby, or `ω(dw₀ v, dw₀ (j v)) > 0` for `v ≠ 0` at a point with `β = 1`
  nearby.
* **`P1NAInterp.area_pos_of_holo`**: the target `S²` with `w₀` holomorphic on `C`.

By the formula for `dV̂` the collar condition holds when `V` is close to `V₀` in `C¹` on the
collar and `ω_q(dV₀ v, dV₀ (j v))` has a positive lower bound there.

`P1NAInterp` holds with `w₀ = w` and `P = ∅` for every `w` of class `C¹` on `C`, every open
`U ⊆ C` mapped into the ball and every cut-off `β` supported in `U` (`p1naInterp_self`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir

section General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

variable {m : ℕ} (X : NodalSurface m)

/-! ## 1. The derivative of an interpolation of vector valued maps -/

lemma p1na_areaT_center (y : X.S) :
    X.areaT y (extChartAt 𝓘(ℝ, E2) y y) = ContinuousLinearMap.id ℝ E2 := by
  ext1 w
  simp only [NodalSurface.areaT, NodalSurface.areaPt_center]
  exact tangentCoordChange_self (mem_extChartAt_source y)

/-- In the chart at `y` the derivative of `g ∘ φ_y⁻¹` at `φ_y(y)` is `T_y g`. -/
lemma p1na_hasFDerivAt_center {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : X.S → F}
    {y : X.S} (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) g y) :
    HasFDerivAt (g ∘ X.areaPt y) (X.areaMD g y) (extChartAt 𝓘(ℝ, E2) y y) := by
  have h := NodalSurface.hasFDerivAt_comp_areaPt (X := X) (x₀ := y) (g := g)
    (NodalSurface.center_mem_target y) (by rwa [NodalSurface.areaPt_center])
  rwa [NodalSurface.areaPt_center, p1na_areaT_center, ContinuousLinearMap.comp_id] at h

/-- **The derivative of an interpolation**:
`d(V + β (V₀ - V)) = dV + β (dV₀ - dV) + dβ ⊗ (V₀ - V)`. -/
lemma p1na_mfderiv_interp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {V V₀ : X.S → F}
    {β : X.S → ℝ} {y : X.S} (hV : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) V y)
    (hV₀ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) V₀ y)
    (hβ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) β y) :
    X.areaMD (fun z => V z + β z • (V₀ z - V z)) y =
      X.areaMD V y + (β y • (X.areaMD V₀ y - X.areaMD V y) +
        (X.areaMD β y).smulRight (V₀ y - V y)) := by
  have hG : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) (fun z => V z + β z • (V₀ z - V z)) y :=
    hV.add (hβ.smul (hV₀.sub hV))
  have d1 := p1na_hasFDerivAt_center X hV
  have d2 := p1na_hasFDerivAt_center X hV₀
  have d3 := p1na_hasFDerivAt_center X hβ
  have dG := p1na_hasFDerivAt_center X hG
  have hd := d1.add (d3.smul (d2.sub d1))
  have h := dG.unique hd
  simp only [Pi.sub_apply, Function.comp_apply] at h
  rw [NodalSurface.areaPt_center] at h
  exact h

/-! ## 2. The interpolated map -/

variable (E) in
/-- The chart reading `V + β (V₀ - V)` of the interpolated map, `V = φ_q ∘ w`,
`V₀ = φ_q ∘ w₀`. -/
def p1naInterpV (q : Q) (β : X.S → ℝ) (w w₀ : X.S → Q) (y : X.S) : E :=
  extChartAt 𝓘(ℝ, E) q (w y) + β y • (extChartAt 𝓘(ℝ, E) q (w₀ y) - extChartAt 𝓘(ℝ, E) q (w y))

variable (E) in
open Classical in
/-- The interpolated map: `φ_q⁻¹(V + β (V₀ - V))` on `U` and `w` off `U`. -/
def p1naInterp (q : Q) (U : Set X.S) (β : X.S → ℝ) (w w₀ : X.S → Q) (y : X.S) : Q :=
  if y ∈ U then (extChartAt 𝓘(ℝ, E) q).symm (p1naInterpV E X q β w w₀ y) else w y

/-- **The hypotheses of the interpolation** on the component `C` through `x`: `U ⊆ C` open;
`β : S → [0, 1]` smooth with support in `U` and `β = 1` near each point of `P`; `w` is `C¹` on
`C` off `P`, continuous on `U`, and `φ_q ∘ w` decays at the points of `P`; `w₀` is `C¹` on `C`;
on `U` both maps lie in `φ_q⁻¹(B(c, R))`. -/
structure P1NAInterp (q : Q) (c : E) (R : ℝ) (x : X.S) (U : Set X.S) (P : Finset X.S)
    (β : X.S → ℝ) (w w₀ : X.S → Q) : Prop where
  ball_subset : ball c R ⊆ (extChartAt 𝓘(ℝ, E) q).target
  isOpen : IsOpen U
  subset_comp : U ⊆ connectedComponent x
  smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ β
  mem_Icc : ∀ y, β y ∈ Icc (0 : ℝ) 1
  tsupport_subset : tsupport β ⊆ U
  punct : ∀ p ∈ P, ∀ᶠ z in 𝓝 p, β z = 1
  contMDiffAt : ∀ y ∈ connectedComponent x, y ∉ P → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 w y
  continuousOn : ContinuousOn w U
  decay : ∀ p ∈ P, AreaPDecayAt ((fun z => extChartAt 𝓘(ℝ, E) q (w z)) ∘ X.areaPt p)
    (extChartAt 𝓘(ℝ, E2) p p)
  mem_source : ∀ y ∈ U, w y ∈ (extChartAt 𝓘(ℝ, E) q).source
  mem_ball : ∀ y ∈ U, extChartAt 𝓘(ℝ, E) q (w y) ∈ ball c R
  contMDiffAt₀ : ∀ y ∈ connectedComponent x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 w₀ y
  mem_source₀ : ∀ y ∈ U, w₀ y ∈ (extChartAt 𝓘(ℝ, E) q).source
  mem_ball₀ : ∀ y ∈ U, extChartAt 𝓘(ℝ, E) q (w₀ y) ∈ ball c R

variable {X}
variable {q : Q} {c : E} {R : ℝ} {x : X.S} {U : Set X.S} {P : Finset X.S} {β : X.S → ℝ}
  {w w₀ : X.S → Q}

namespace P1NAInterp

variable (h : P1NAInterp X q c R x U P β w w₀)
include h

lemma punct_mem {p : X.S} (hp : p ∈ P) : p ∈ U := by
  refine h.tsupport_subset (subset_tsupport _ (mem_support.2 ?_))
  rw [(h.punct p hp).self_of_nhds]
  exact one_ne_zero

/-- The chart reading takes its values in the ball on `U`. -/
lemma interpV_mem_ball {y : X.S} (hy : y ∈ U) : p1naInterpV E X q β w w₀ y ∈ ball c R :=
  (convex_ball c R).add_smul_sub_mem (h.mem_ball y hy) (h.mem_ball₀ y hy) (h.mem_Icc y)

lemma interp_of_mem {y : X.S} (hy : y ∈ U) :
    p1naInterp E X q U β w w₀ y = (extChartAt 𝓘(ℝ, E) q).symm (p1naInterpV E X q β w w₀ y) := by
  simp [p1naInterp, hy]

lemma interp_mem_source {y : X.S} (hy : y ∈ U) :
    p1naInterp E X q U β w w₀ y ∈ (extChartAt 𝓘(ℝ, E) q).source := by
  rw [h.interp_of_mem hy]
  exact (extChartAt 𝓘(ℝ, E) q).map_target (h.ball_subset (h.interpV_mem_ball hy))

/-- On `U` the chart reading of `ŵ` is `V + β (V₀ - V)`. -/
lemma chart_interp {y : X.S} (hy : y ∈ U) :
    extChartAt 𝓘(ℝ, E) q (p1naInterp E X q U β w w₀ y) = p1naInterpV E X q β w w₀ y := by
  rw [h.interp_of_mem hy]
  exact (extChartAt 𝓘(ℝ, E) q).right_inv (h.ball_subset (h.interpV_mem_ball hy))

/-- `ŵ = w` wherever `β = 0`. -/
lemma interp_of_zero {y : X.S} (hy : β y = 0) : p1naInterp E X q U β w w₀ y = w y := by
  by_cases hyU : y ∈ U
  · rw [h.interp_of_mem hyU]
    simp only [p1naInterpV, hy, zero_smul, add_zero]
    exact (extChartAt 𝓘(ℝ, E) q).left_inv (h.mem_source y hyU)
  · simp [p1naInterp, hyU]

/-- `ŵ = w₀` at the points of `U` with `β = 1`. -/
lemma interp_of_one {y : X.S} (hyU : y ∈ U) (hy : β y = 1) :
    p1naInterp E X q U β w w₀ y = w₀ y := by
  rw [h.interp_of_mem hyU]
  simp only [p1naInterpV, hy, one_smul, add_sub_cancel]
  exact (extChartAt 𝓘(ℝ, E) q).left_inv (h.mem_source₀ y hyU)

/-- `ŵ = w` near a point where `β = 0` nearby. -/
lemma eventuallyEq_of_zero {y : X.S} (hy : ∀ᶠ z in 𝓝 y, β z = 0) :
    p1naInterp E X q U β w w₀ =ᶠ[𝓝 y] w := by
  filter_upwards [hy] with z hz using h.interp_of_zero hz

/-- `ŵ = w₀` near a point where `β = 1` nearby. -/
lemma eventuallyEq_of_one {y : X.S} (hy : ∀ᶠ z in 𝓝 y, β z = 1) :
    p1naInterp E X q U β w w₀ =ᶠ[𝓝 y] w₀ := by
  have hyU : y ∈ U := by
    refine h.tsupport_subset (subset_tsupport _ (mem_support.2 ?_))
    rw [hy.self_of_nhds]
    exact one_ne_zero
  filter_upwards [hy, h.isOpen.mem_nhds hyU] with z hz hzU using h.interp_of_one hzU hz

/-- `ŵ = w` near a point off the support of `β`. -/
lemma eventuallyEq_of_notMem {y : X.S} (hy : y ∉ tsupport β) :
    p1naInterp E X q U β w w₀ =ᶠ[𝓝 y] w :=
  h.eventuallyEq_of_zero (notMem_tsupport_iff_eventuallyEq.1 hy)

lemma interpV_contMDiffAt {y : X.S} (hy : y ∈ U) (hyP : y ∉ P) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (p1naInterpV E X q β w w₀) y := by
  have hyC := h.subset_comp hy
  have hV : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (fun z => extChartAt 𝓘(ℝ, E) q (w z)) y :=
    (contMDiffAt_extChartAt' (n := 1)
      ((extChartAt_source 𝓘(ℝ, E) q) ▸ h.mem_source y hy)).comp y (h.contMDiffAt y hyC hyP)
  have hV₀ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (fun z => extChartAt 𝓘(ℝ, E) q (w₀ z)) y :=
    (contMDiffAt_extChartAt' (n := 1)
      ((extChartAt_source 𝓘(ℝ, E) q) ▸ h.mem_source₀ y hy)).comp y (h.contMDiffAt₀ y hyC)
  exact hV.add (((h.smooth.of_le (by simp)).contMDiffAt).smul (hV₀.sub hV))

/-- **The derivative of the chart reading** at a point of `U` off `P`:
`dV̂ = dV + β (dV₀ - dV) + dβ ⊗ (V₀ - V)`, `V = φ_q ∘ w`, `V₀ = φ_q ∘ w₀`. -/
lemma areaMD_interpV {y : X.S} (hy : y ∈ U) (hyP : y ∉ P) :
    X.areaMD (p1naInterpV E X q β w w₀) y =
      X.areaMD (fun z => extChartAt 𝓘(ℝ, E) q (w z)) y +
        (β y • (X.areaMD (fun z => extChartAt 𝓘(ℝ, E) q (w₀ z)) y -
            X.areaMD (fun z => extChartAt 𝓘(ℝ, E) q (w z)) y) +
          (X.areaMD β y).smulRight
            (extChartAt 𝓘(ℝ, E) q (w₀ y) - extChartAt 𝓘(ℝ, E) q (w y))) := by
  have hyC := h.subset_comp hy
  have hV : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (fun z => extChartAt 𝓘(ℝ, E) q (w z)) y :=
    (contMDiffAt_extChartAt' (n := 1)
      ((extChartAt_source 𝓘(ℝ, E) q) ▸ h.mem_source y hy)).comp y (h.contMDiffAt y hyC hyP)
  have hV₀ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (fun z => extChartAt 𝓘(ℝ, E) q (w₀ z)) y :=
    (contMDiffAt_extChartAt' (n := 1)
      ((extChartAt_source 𝓘(ℝ, E) q) ▸ h.mem_source₀ y hy)).comp y (h.contMDiffAt₀ y hyC)
  exact p1na_mfderiv_interp X (hV.mdifferentiableAt one_ne_zero)
    (hV₀.mdifferentiableAt one_ne_zero) ((h.smooth y).mdifferentiableAt (by simp))

/-- **`ŵ` is `C¹` on the component.** -/
lemma interp_contMDiffAt {y : X.S} (hy : y ∈ connectedComponent x) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (p1naInterp E X q U β w w₀) y := by
  by_cases hyP : y ∈ P
  · exact (h.contMDiffAt₀ y hy).congr_of_eventuallyEq (h.eventuallyEq_of_one (h.punct y hyP))
  by_cases hyU : y ∈ U
  · have hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (extChartAt 𝓘(ℝ, E) q).symm
        (p1naInterpV E X q β w w₀ y) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
        ((isOpen_extChartAt_target q).mem_nhds
          (h.ball_subset (h.interpV_mem_ball hyU)))).of_le (by simp)
    refine (hs.comp y (h.interpV_contMDiffAt hyU hyP)).congr_of_eventuallyEq ?_
    filter_upwards [h.isOpen.mem_nhds hyU] with z hz using h.interp_of_mem hz
  · exact (h.contMDiffAt y hy hyP).congr_of_eventuallyEq
      (h.eventuallyEq_of_notMem fun hc => hyU (h.tsupport_subset hc))

/-- **The comparison data** for `w` and the interpolated map, with `K = supp β`. -/
theorem cmp : P1NACmp X q c R x (tsupport β) U P w (p1naInterp E X q U β w w₀) where
  ball_subset := h.ball_subset
  isClosed := isClosed_tsupport β
  isOpen := h.isOpen
  subset := h.tsupport_subset
  punct_mem := fun _ hp => h.punct_mem hp
  continuousOn := h.continuousOn
  contMDiffAt := fun y hy hyP => h.contMDiffAt y (h.subset_comp hy) hyP
  decay := h.decay
  mem_source := h.mem_source
  mem_ball := h.mem_ball
  contMDiffAt' := fun _ hy => h.interp_contMDiffAt hy
  mem_source' := fun _ hy => h.interp_mem_source hy
  mem_ball' := fun y hy => by rw [h.chart_interp hy]; exact h.interpV_mem_ball hy
  eq_off := fun y _ hy => (h.interp_of_zero (image_eq_zero_of_notMem_tsupport hy)).symm

/-- **`∫_C w*ω = ∫_C ŵ*ω`** for the interpolated map `ŵ`. -/
theorem area_eq (om : SymplecticForm E Q) :
    X.area om w x = X.area om (p1naInterp E X q U β w w₀) x :=
  h.cmp.area_eq om

/-- **`ŵ*ω` on `U`**: `ŵ*ω = V̂*ω_q` with `V̂ = V + β (V₀ - V)` and `ω_q = inChart ω q`. -/
lemma pull_eq (om : SymplecticForm E Q) {y : X.S} (hy : y ∈ U) :
    p1naPull X om (p1naInterp E X q U β w w₀) y =
      (inChart om.form q (p1naInterpV E X q β w w₀ y)).bilinearComp
        (X.areaMD (p1naInterpV E X q β w w₀) y) (X.areaMD (p1naInterpV E X q β w w₀) y) := by
  have hc := (h.interp_contMDiffAt (h.subset_comp hy)).continuousAt
  rw [p1na_pull_chart X om q hc (h.interp_mem_source hy), h.chart_interp hy]
  have hev : (fun z => extChartAt 𝓘(ℝ, E) q (p1naInterp E X q U β w w₀ z)) =ᶠ[𝓝 y]
      p1naInterpV E X q β w w₀ := by
    filter_upwards [h.isOpen.mem_nhds hy] with z hz using h.chart_interp hz
  simp only [NodalSurface.areaMD]
  rw [hev.mfderiv_eq]

/-- The pointwise condition for `ŵ` from the three regions: `β = 0` nearby, `β = 1` nearby, and
the collar. -/
lemma tame (om : SymplecticForm E Q)
    (hcore : ∀ y ∈ connectedComponent x, (∀ᶠ z in 𝓝 y, β z = 0) → ∀ v,
      0 ≤ om.form (w y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w y v)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w y (X.j.J y v)))
    (hin : ∀ y ∈ connectedComponent x, (∀ᶠ z in 𝓝 y, β z = 1) → ∀ v,
      0 ≤ om.form (w₀ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w₀ y v)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w₀ y (X.j.J y v)))
    (hcol : ∀ y ∈ U, ¬ (∀ᶠ z in 𝓝 y, β z = 0) → ¬ (∀ᶠ z in 𝓝 y, β z = 1) → ∀ v,
      0 ≤ inChart om.form q (p1naInterpV E X q β w w₀ y)
        (X.areaMD (p1naInterpV E X q β w w₀) y v)
        (X.areaMD (p1naInterpV E X q β w w₀) y (X.j.J y v)))
    {y : X.S} (hy : y ∈ connectedComponent x) (v : E2) :
    0 ≤ om.form (p1naInterp E X q U β w w₀ y)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (p1naInterp E X q U β w w₀) y v)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (p1naInterp E X q U β w w₀) y (X.j.J y v)) := by
  by_cases h0 : ∀ᶠ z in 𝓝 y, β z = 0
  · have he := h.eventuallyEq_of_zero h0
    rw [he.mfderiv_eq, he.eq_of_nhds]
    exact hcore y hy h0 v
  by_cases h1 : ∀ᶠ z in 𝓝 y, β z = 1
  · have he := h.eventuallyEq_of_one h1
    rw [he.mfderiv_eq, he.eq_of_nhds]
    exact hin y hy h1 v
  have hyU : y ∈ U := by
    by_contra hyU
    exact h0 (notMem_tsupport_iff_eventuallyEq.1 fun hc => hyU (h.tsupport_subset hc))
  have hyP : y ∉ P := fun hp => h1 (h.punct y hp)
  have hp := congrArg (fun L : E2 →L[ℝ] E2 →L[ℝ] ℝ => L v (X.j.J y v)) (h.pull_eq om hyU)
  have hgoal : om.form (p1naInterp E X q U β w w₀ y)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (p1naInterp E X q U β w w₀) y v)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (p1naInterp E X q U β w w₀) y (X.j.J y v)) =
      inChart om.form q (p1naInterpV E X q β w w₀ y)
        (X.areaMD (p1naInterpV E X q β w w₀) y v)
        (X.areaMD (p1naInterpV E X q β w w₀) y (X.j.J y v)) := hp
  rw [hgoal]
  exact hcol y hyU h0 h1 v

/-- **Area `≥ 0`**: `∫_C w*ω ≥ 0` if `w*ω` is pointwise `≥ 0` on complex lines where `β = 0`
nearby, `w₀*ω` is where `β = 1` nearby, and the chart reading `V̂ = V + β (V₀ - V)` satisfies
`ω_q(dV̂ v, dV̂ (j v)) ≥ 0` on the collar. -/
theorem area_nonneg (om : SymplecticForm E Q)
    (hcore : ∀ y ∈ connectedComponent x, (∀ᶠ z in 𝓝 y, β z = 0) → ∀ v,
      0 ≤ om.form (w y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w y v)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w y (X.j.J y v)))
    (hin : ∀ y ∈ connectedComponent x, (∀ᶠ z in 𝓝 y, β z = 1) → ∀ v,
      0 ≤ om.form (w₀ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w₀ y v)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w₀ y (X.j.J y v)))
    (hcol : ∀ y ∈ U, ¬ (∀ᶠ z in 𝓝 y, β z = 0) → ¬ (∀ᶠ z in 𝓝 y, β z = 1) → ∀ v,
      0 ≤ inChart om.form q (p1naInterpV E X q β w w₀ y)
        (X.areaMD (p1naInterpV E X q β w w₀) y v)
        (X.areaMD (p1naInterpV E X q β w w₀) y (X.j.J y v))) :
    0 ≤ X.area om w x :=
  h.cmp.area_nonneg om fun _ hy v => h.tame om hcore hin hcol hy v

/-- **Area `> 0`**: under the conditions of `area_nonneg`, `∫_C w*ω > 0` if at one point `z` of
the component either `β = 0` near `z` and `ω(dw v, dw (j v)) > 0` for `v ≠ 0`, or `β = 1` near
`z` and `ω(dw₀ v, dw₀ (j v)) > 0` for `v ≠ 0`. -/
theorem area_pos (om : SymplecticForm E Q)
    (hcore : ∀ y ∈ connectedComponent x, (∀ᶠ z in 𝓝 y, β z = 0) → ∀ v,
      0 ≤ om.form (w y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w y v)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w y (X.j.J y v)))
    (hin : ∀ y ∈ connectedComponent x, (∀ᶠ z in 𝓝 y, β z = 1) → ∀ v,
      0 ≤ om.form (w₀ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w₀ y v)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w₀ y (X.j.J y v)))
    (hcol : ∀ y ∈ U, ¬ (∀ᶠ z in 𝓝 y, β z = 0) → ¬ (∀ᶠ z in 𝓝 y, β z = 1) → ∀ v,
      0 ≤ inChart om.form q (p1naInterpV E X q β w w₀ y)
        (X.areaMD (p1naInterpV E X q β w w₀) y v)
        (X.areaMD (p1naInterpV E X q β w w₀) y (X.j.J y v)))
    (hpos : ∃ z ∈ connectedComponent x,
      ((∀ᶠ y in 𝓝 z, β y = 0) ∧ ∀ v, v ≠ 0 →
        0 < om.form (w z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w z v)
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w z (X.j.J z v))) ∨
      ((∀ᶠ y in 𝓝 z, β y = 1) ∧ ∀ v, v ≠ 0 →
        0 < om.form (w₀ z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w₀ z v)
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) w₀ z (X.j.J z v)))) :
    0 < X.area om w x := by
  obtain ⟨z, hz, hz'⟩ := hpos
  refine h.cmp.area_pos om (fun _ hy v => h.tame om hcore hin hcol hy v) ⟨z, hz, fun v hv => ?_⟩
  rcases hz' with ⟨h0, hp⟩ | ⟨h1, hp⟩
  · have he := h.eventuallyEq_of_zero h0
    rw [he.mfderiv_eq, he.eq_of_nhds]
    exact hp v hv
  · have he := h.eventuallyEq_of_one h1
    rw [he.mfderiv_eq, he.eq_of_nhds]
    exact hp v hv

end P1NAInterp

variable (X) in
/-- The hypotheses of the interpolation hold with `w₀ = w` and `P = ∅`, for every `w` of class
`C¹` on the component, every open `U` inside the component which `w` maps into
`φ_q⁻¹(B(c, R))`, and every smooth `β : S → [0, 1]` with support in `U`. -/
theorem p1naInterp_self (q : Q) {c : E} {R : ℝ}
    (hR : ball c R ⊆ (extChartAt 𝓘(ℝ, E) q).target) (w : X.S → Q) (x : X.S)
    (hw1 : ∀ y ∈ connectedComponent x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 w y)
    {U : Set X.S} (hU : IsOpen U) (hUC : U ⊆ connectedComponent x)
    (hws : ∀ y ∈ U, w y ∈ (extChartAt 𝓘(ℝ, E) q).source)
    (hwb : ∀ y ∈ U, extChartAt 𝓘(ℝ, E) q (w y) ∈ ball c R)
    {β : X.S → ℝ} (hβ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ β) (hβ01 : ∀ y, β y ∈ Icc (0 : ℝ) 1)
    (hβU : tsupport β ⊆ U) :
    P1NAInterp X q c R x U ∅ β w w where
  ball_subset := hR
  isOpen := hU
  subset_comp := hUC
  smooth := hβ
  mem_Icc := hβ01
  tsupport_subset := hβU
  punct := fun p hp => absurd hp (Finset.notMem_empty p)
  contMDiffAt := fun y hy _ => hw1 y hy
  continuousOn := fun y hy => (hw1 y (hUC hy)).continuousAt.continuousWithinAt
  decay := fun p hp => absurd hp (Finset.notMem_empty p)
  mem_source := hws
  mem_ball := hwb
  contMDiffAt₀ := hw1
  mem_source₀ := hws
  mem_ball₀ := hwb

end General

/-! ## 3. The target `S²` with a holomorphic model map -/

section Sphere

variable {m : ℕ} {X : NodalSurface m}
variable {q : S2} {c : E2} {R : ℝ} {x : X.S} {U : Set X.S} {P : Finset X.S} {β : X.S → ℝ}
  {w w₀ : X.S → S2}

/-- **Area `≥ 0` for the target `S²`**, with `w₀` holomorphic where `β = 1` nearby. -/
theorem P1NAInterp.area_nonneg_of_holo (h : P1NAInterp X q c R x U P β w w₀)
    (hcore : ∀ y ∈ connectedComponent x, (∀ᶠ z in 𝓝 y, β z = 0) → ∀ v,
      0 ≤ omS2.form (w y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y v)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y (X.j.J y v)))
    (hh : ∀ y ∈ connectedComponent x, (∀ᶠ z in 𝓝 y, β z = 1) → ∀ v,
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w₀ y (X.j.J y v) =
        jStdMap (w₀ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w₀ y v))
    (hcol : ∀ y ∈ U, ¬ (∀ᶠ z in 𝓝 y, β z = 0) → ¬ (∀ᶠ z in 𝓝 y, β z = 1) → ∀ v,
      0 ≤ inChart omS2.form q (p1naInterpV E2 X q β w w₀ y)
        (X.areaMD (p1naInterpV E2 X q β w w₀) y v)
        (X.areaMD (p1naInterpV E2 X q β w w₀) y (X.j.J y v))) :
    0 ≤ X.area omS2 w x :=
  h.area_nonneg omS2 hcore (fun y hy h1 v => (p1na_omS2_holo X (hh y hy h1) v).1) hcol

/-- **Area `> 0` for the target `S²`**, with `w₀` holomorphic where `β = 1` nearby and with
injective differential at one point `z` with `β = 1` near `z`. -/
theorem P1NAInterp.area_pos_of_holo (h : P1NAInterp X q c R x U P β w w₀)
    (hcore : ∀ y ∈ connectedComponent x, (∀ᶠ z in 𝓝 y, β z = 0) → ∀ v,
      0 ≤ omS2.form (w y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y v)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y (X.j.J y v)))
    (hh : ∀ y ∈ connectedComponent x, (∀ᶠ z in 𝓝 y, β z = 1) → ∀ v,
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w₀ y (X.j.J y v) =
        jStdMap (w₀ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w₀ y v))
    (hcol : ∀ y ∈ U, ¬ (∀ᶠ z in 𝓝 y, β z = 0) → ¬ (∀ᶠ z in 𝓝 y, β z = 1) → ∀ v,
      0 ≤ inChart omS2.form q (p1naInterpV E2 X q β w w₀ y)
        (X.areaMD (p1naInterpV E2 X q β w w₀) y v)
        (X.areaMD (p1naInterpV E2 X q β w w₀) y (X.j.J y v)))
    (hinj : ∃ z ∈ connectedComponent x, (∀ᶠ y in 𝓝 z, β y = 1) ∧
      ∀ v, v ≠ 0 → mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w₀ z v ≠ 0) :
    0 < X.area omS2 w x := by
  obtain ⟨z, hz, h1, hzi⟩ := hinj
  exact h.area_pos omS2 hcore (fun y hy h1 v => (p1na_omS2_holo X (hh y hy h1) v).1) hcol
    ⟨z, hz, Or.inr ⟨h1, fun v hv => (p1na_omS2_holo X (hh z hz h1) v).2 (hzi v hv)⟩⟩

end Sphere

end GWMemoir
