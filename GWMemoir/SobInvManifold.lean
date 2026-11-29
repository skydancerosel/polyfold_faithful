import GWMemoir.SobInvChart

/-!
# Invariance of local `H^k` on surfaces, and the class `IsHlocNear`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4
(pp. 3–4) and §3.1 (p. 66).

The library's local class `NodalSurface.IsHlocNear k u x` reads `u` in the chart
`extChartAt x` of the surface, at one scale `ε`.  Here it is compared with the class `SobInvAt`
of `GWMemoir.SobInvChart` (all small scales, continuity at the point), and the class is moved
between charts.

* `sobInv_LE2`, `sobInv_Lℂ`: the placements of the strip in `E2 = ℝ²` (that of
  `NodalSurface.place`) and in `ℂ` (`(s, t) ↦ s + i t`).
* `SobInvHloc k f x`: `f : M → E` is of class `SobInvAt` at `x`, read in `extChartAt x`, on a
  smooth surface `M`.  It implies continuity at `x` (`SobInvHloc.continuousAt`).
* **`sobInvHloc_iff_chart`**: **the class does not depend on the chart**: for any chart
  `φ : M → V` smooth on its source with smooth inverse on its target (for instance the holomorphic
  stereographic charts `σ_s` of `S²`, `sobInvHloc_iff_hol`), and `y` in its source,
  `SobInvHloc k f y ↔ SobInvAt k (f ∘ φ⁻¹) (φ y)`.
* **`isHlocNear_of_sobInvHloc`**, **`sobInvHloc_of_isHlocNear`**: on a noded surface whose charts
  are onto `ℝ²` (`S²`, `twoSpheres`), for maps into a model space `E`: `SobInvHloc k u x` implies
  `IsHlocNear k u x`; for continuous `u` the converse holds.  So for continuous maps the library's
  one-scale class `IsHlocNear` is the chart-independent local class `H^k`.
* `sobInvHloc_inl_iff`, `sobInvHloc_inr_iff`: on `S² ⊔ S²` the class at `inl y` is that of the
  restriction to the first sphere at `y`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The placements in `ℝ²` and `ℂ` -/

/-- `(s, t) ↦ s e₀ + t e₁` in `E2`. -/
def sobInv_LE2 : (ℝ × ℝ) ≃L[ℝ] E2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => EuclideanSpace.single 0 p.1 + EuclideanSpace.single 1 p.2
      invFun := fun v => (v 0, v 1)
      map_add' := fun p q => by
        ext i; fin_cases i <;> simp
      map_smul' := fun c p => by
        ext i; fin_cases i <;> simp
      left_inv := fun p => by simp
      right_inv := fun v => by
        ext i; fin_cases i <;> simp }

lemma sobInv_LE2_apply (p : ℝ × ℝ) :
    sobInv_LE2 p = EuclideanSpace.single 0 p.1 + EuclideanSpace.single 1 p.2 := rfl

/-- `(s, t) ↦ s + i t` in `ℂ`. -/
def sobInv_Lℂ : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

lemma sobInv_place_eq {m : ℕ} (X : NodalSurface m) (x : X.S) (ε : ℝ) (p : ℝ × ℝ) :
    X.place x ε p = sobInv_pl sobInv_LE2 (extChartAt 𝓘(ℝ, E2) x x) ε p := rfl

/-! ## 2. The class on a surface -/

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : ℕ}

variable (k) in
/-- **Local `H^k` at `x`** on a smooth surface, read in the chart `extChartAt x`. -/
def SobInvHloc (f : M → E) (x : M) : Prop :=
  SobInvAt sobInv_LE2 k (f ∘ (extChartAt 𝓘(ℝ, E2) x).symm) (extChartAt 𝓘(ℝ, E2) x x)

lemma SobInvHloc.continuousAt {f : M → E} {x : M} (h : SobInvHloc k f x) : ContinuousAt f x := by
  have h1 : ContinuousAt ((f ∘ (extChartAt 𝓘(ℝ, E2) x).symm) ∘ extChartAt 𝓘(ℝ, E2) x) x :=
    h.1.comp_of_eq (continuousAt_extChartAt x) rfl
  refine h1.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) x] with y hy
  simp only [Function.comp_apply, (extChartAt 𝓘(ℝ, E2) x).left_inv hy]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The class does not depend on the chart.** -/
theorem sobInvHloc_iff_chart (L : (ℝ × ℝ) ≃L[ℝ] V) (φc : OpenPartialHomeomorph M V)
    (hφ : ∀ y ∈ φc.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ φc y)
    (hφs : ∀ v ∈ φc.target, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E2) ∞ φc.symm v)
    {y : M} (hy : y ∈ φc.source) (f : M → E) :
    SobInvHloc k f y ↔ SobInvAt L k (f ∘ φc.symm) (φc y) := by
  set e := extChartAt 𝓘(ℝ, E2) y
  have heo : IsOpen e.source := isOpen_extChartAt_source y
  have heto : IsOpen e.target := isOpen_extChartAt_target y
  have hys : y ∈ e.source := mem_extChartAt_source y
  have hes : e.source = (chartAt E2 y).source := extChartAt_source _ y
  have hsm : ∀ x ∈ e.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ e x := fun x hx =>
    contMDiffAt_extChartAt' (by rwa [← hes])
  have hsms : ∀ v ∈ e.target, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ e.symm v := fun v hv =>
    (contMDiffOn_extChartAt_symm y v hv).contMDiffAt (heto.mem_nhds hv)
  constructor
  · intro h
    have hev : ∀ᶠ v in 𝓝 (φc y), v ∈ φc.target ∧ φc.symm v ∈ e.source := by
      have h1 : ∀ᶠ v in 𝓝 (φc y), v ∈ φc.target := φc.open_target.mem_nhds (φc.map_source hy)
      have h2 : ∀ᶠ v in 𝓝 (φc y), φc.symm v ∈ e.source := by
        refine (φc.continuousAt_symm (φc.map_source hy)).preimage_mem_nhds ?_
        rw [φc.left_inv hy]; exact heo.mem_nhds hys
      exact h1.and h2
    have hc := h.comp (L₁ := L) (ψ := fun v => e (φc.symm v)) (φ := fun u => φc (e.symm u))
      (w := φc y) (by rw [φc.left_inv hy]) (hev.mono fun v hv => ?_)
    · refine hc.congr ?_
      filter_upwards [hev] with v hv
      exact congrArg f (e.left_inv hv.2)
    · refine ⟨contMDiffAt_iff_contDiffAt.1 ((hsm _ hv.2).comp v (hφs v hv.1)), ?_, ?_⟩
      · simp only [e.left_inv hv.2, φc.right_inv hv.1]
      · have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ (fun u => φc (e.symm u)) (e (φc.symm v)) := by
          refine ContMDiffAt.comp _ ?_ (hsms _ (e.map_source hv.2))
          rw [e.left_inv hv.2]; exact hφ _ (φc.map_target hv.1)
        exact (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)
  · intro h
    have hev : ∀ᶠ u in 𝓝 (e y), u ∈ e.target ∧ e.symm u ∈ φc.source := by
      have h1 : ∀ᶠ u in 𝓝 (e y), u ∈ e.target := heto.mem_nhds (e.map_source hys)
      have h2 : ∀ᶠ u in 𝓝 (e y), e.symm u ∈ φc.source := by
        refine (continuousAt_extChartAt_symm y).preimage_mem_nhds ?_
        rw [extChartAt_to_inv]; exact φc.open_source.mem_nhds hy
      exact h1.and h2
    have hc := h.comp (L₁ := sobInv_LE2) (ψ := fun u => φc (e.symm u))
      (φ := fun v => e (φc.symm v)) (w := e y) (by simp only [e, extChartAt_to_inv])
      (hev.mono fun u hu => ?_)
    · refine hc.congr ?_
      filter_upwards [hev] with u hu
      exact congrArg f (φc.left_inv hu.2)
    · refine ⟨contMDiffAt_iff_contDiffAt.1 ((hφ _ hu.2).comp u (hsms u hu.1)), ?_, ?_⟩
      · simp only [φc.left_inv hu.2, e.right_inv hu.1]
      · have h1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E2) ∞ (fun v => e (φc.symm v)) (φc (e.symm u)) := by
          refine ContMDiffAt.comp _ ?_ (hφs _ (φc.map_source hu.2))
          rw [φc.left_inv hu.2]; exact hsm _ (e.map_target hu.1)
        exact (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)

end Manifold

/-! ## 3. The holomorphic charts of `S²` -/

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- **The class in the holomorphic stereographic charts `σ_s` of `S²`.** -/
theorem sobInvHloc_iff_hol (s : ℝ) (hs : s ^ 2 = 1) {y : S2} (hy : y ∈ (holChart s hs).source)
    (f : S2 → E) :
    SobInvHloc k f y ↔ SobInvAt sobInv_Lℂ k (f ∘ (holChart s hs).symm) (holChart s hs y) :=
  sobInvHloc_iff_chart sobInv_Lℂ (holChart s hs) (fun _ hy => contMDiffAt_holChart s hs hy)
    (fun v _ => contMDiff_holChart_symm s hs v) hy f

lemma sobInv_extChart_inl_symm (y : S2) (v : E2) :
    (extChartAt 𝓘(ℝ, E2) (Sum.inl y : S22)).symm v = Sum.inl ((extChartAt 𝓘(ℝ, E2) y).symm v) := by
  simp only [extChartAt, OpenPartialHomeomorph.extend, ChartedSpace.sum_chartAt_inl]
  rfl

lemma sobInv_extChart_inr_symm (y : S2) (v : E2) :
    (extChartAt 𝓘(ℝ, E2) (Sum.inr y : S22)).symm v = Sum.inr ((extChartAt 𝓘(ℝ, E2) y).symm v) := by
  simp only [extChartAt, OpenPartialHomeomorph.extend, ChartedSpace.sum_chartAt_inr]
  rfl

/-- On `S² ⊔ S²`, the class at `inl y` is that of the restriction to the first sphere. -/
theorem sobInvHloc_inl_iff (f : S22 → E) (y : S2) :
    SobInvHloc k f (Sum.inl y) ↔ SobInvHloc k (f ∘ Sum.inl) y := by
  have e1 : f ∘ (extChartAt 𝓘(ℝ, E2) (Sum.inl y : S22)).symm =
      (f ∘ Sum.inl) ∘ (extChartAt 𝓘(ℝ, E2) y).symm := by
    funext v; simp only [Function.comp_apply, sobInv_extChart_inl_symm]
  unfold SobInvHloc
  rw [e1, extChartAt_inl_apply]

theorem sobInvHloc_inr_iff (f : S22 → E) (y : S2) :
    SobInvHloc k f (Sum.inr y) ↔ SobInvHloc k (f ∘ Sum.inr) y := by
  have e1 : f ∘ (extChartAt 𝓘(ℝ, E2) (Sum.inr y : S22)).symm =
      (f ∘ Sum.inr) ∘ (extChartAt 𝓘(ℝ, E2) y).symm := by
    funext v; simp only [Function.comp_apply, sobInv_extChart_inr_symm]
  unfold SobInvHloc
  rw [e1, extChartAt_inr_apply]

end Sphere

/-! ## 4. Comparison with `IsHlocNear` -/

section Bridge

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {m : ℕ} (X : NodalSurface m) {k : ℕ}

/-- **`SobInvHloc` gives the library's `IsHlocNear`** on a surface whose charts are onto `ℝ²`. -/
theorem isHlocNear_of_sobInvHloc (hX : ∀ x : X.S, (extChartAt 𝓘(ℝ, E2) x).target = univ)
    {u : X.S → E} {x : X.S} (h : SobInvHloc k u x) : X.IsHlocNear (E := E) k u x := by
  obtain ⟨ε, hgood, hε⟩ := (h.2.and self_mem_nhdsWithin).exists
  refine ⟨ε, hε, fun p _ => ⟨by rw [hX]; trivial, by rw [extChartAt_model_space_eq_id]; trivial⟩,
    fun ℓ => ?_⟩
  have := (hgood ℓ).memH
  convert this using 1
  funext p
  simp only [sobInv_cut, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
    Function.comp_apply]
  rfl

/-- **For continuous maps, `IsHlocNear` gives `SobInvHloc`** (all small scales), on a surface
whose charts are onto `ℝ²`. -/
theorem sobInvHloc_of_isHlocNear (hX : ∀ x : X.S, (extChartAt 𝓘(ℝ, E2) x).target = univ)
    {u : X.S → E} (hu : Continuous u) {x : X.S} (h : X.IsHlocNear (E := E) k u x) :
    SobInvHloc k u x := by
  obtain ⟨ε, hε, -, hH⟩ := h
  have hcs : Continuous (extChartAt 𝓘(ℝ, E2) x).symm := by
    have := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) x
    rw [hX] at this
    exact continuousOn_univ.1 this
  have hcomp : Continuous (u ∘ (extChartAt 𝓘(ℝ, E2) x).symm) := hu.comp hcs
  have hgood : ∀ ℓ : E →L[ℝ] ℝ, SobInvGood k
      (sobInv_cut sobInv_LE2 (u ∘ (extChartAt 𝓘(ℝ, E2) x).symm) ℓ (extChartAt 𝓘(ℝ, E2) x x) ε) := by
    intro ℓ
    refine sobInvGood_of ?_ ?_
    · have hc : Continuous (sobInv_cut sobInv_LE2 (u ∘ (extChartAt 𝓘(ℝ, E2) x).symm) ℓ
          (extChartAt 𝓘(ℝ, E2) x x) ε) :=
        sobInv_contDiff_χ.continuous.mul
          (ℓ.continuous.comp (hcomp.comp (sobInv_contDiff_pl _ _ ε).continuous))
      have hχc : HasCompactSupport sobInv_χ :=
        sobInv_isCompact_K.of_isClosed_subset (isClosed_tsupport _) sobInv_tsupport_χ
      exact hc.memLp_of_hasCompactSupport hχc.mul_right
    · have := hH ℓ
      convert this using 1
      funext p
      simp only [sobInv_cut, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
        Function.comp_apply]
      rfl
  refine sobInv_comp_of_good (L₁ := sobInv_LE2) (ψ := id) (φ := id) (h := fun _ => (1 : ℝ))
    hcomp.continuousAt hε hgood rfl (Eventually.of_forall fun y =>
      ⟨contDiffAt_id, contDiffAt_const, rfl, differentiableAt_id⟩) |>.congr ?_
  exact Eventually.of_forall fun y => by simp

/-- **For continuous maps, `IsHlocNear` and `SobInvHloc` agree** (charts onto `ℝ²`). -/
theorem isHlocNear_iff_sobInvHloc (hX : ∀ x : X.S, (extChartAt 𝓘(ℝ, E2) x).target = univ)
    {u : X.S → E} (hu : Continuous u) (x : X.S) :
    X.IsHlocNear (E := E) k u x ↔ SobInvHloc k u x :=
  ⟨sobInvHloc_of_isHlocNear X hX hu, isHlocNear_of_sobInvHloc X hX⟩

end Bridge

end GWMemoir
