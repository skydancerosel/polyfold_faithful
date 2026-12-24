import GWMemoir.General.GenusPlane
import GWMemoir.General.GluedArea

/-!
# Differential forms on a closed surface

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §1.1 and §2.1; used for the first and second cohomology of the closed surfaces, on which
the genus and the arithmetic genus depend.

The forms are those of `ClosedForms`, with the closed surface `S` as the manifold.

## Main definitions and results

* `wedge a b`: the product of two linear forms on the plane.
* `OneSmoothAt`, `TwoSmoothAt`, `PrimAt λ θ x`: smoothness, and `dλ = θ`, at a point;
  `isPrimitive_iff`; `primAt_differential` (`d(df) = 0`), `PrimAt.smul_fun`
  (`d(f λ) = df ∧ λ + f dλ`).
* `twoForm`: smooth fields of antisymmetric forms are closed `2`-forms on a surface.
* `integral₂`: the integral over `S`; **`integral₂_eq_zero`**: Stokes' theorem;
  **`integral₂_pos`**: positivity.
* `SmoothCocycle F`: a closed `1`-form given by smooth local primitives; `formOf F`: the form.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. Products of linear forms -/

/-- `a ∧ b`, with `(a ∧ b)(v, w) = a(v) b(w) - a(w) b(v)`. -/
def wedge (a b : E2 →L[ℝ] ℝ) : E2 →L[ℝ] E2 →L[ℝ] ℝ := a.smulRight b - b.smulRight a

@[simp] lemma wedge_apply (a b : E2 →L[ℝ] ℝ) (v w : E2) : wedge a b v w = a v * b w - a w * b v := by
  simp [wedge, mul_comm]

lemma contDiffAt_wedge {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    {a b : F → E2 →L[ℝ] ℝ} {y : F} (ha : ContDiffAt ℝ n a y) (hb : ContDiffAt ℝ n b y) :
    ContDiffAt ℝ n (fun y => wedge (a y) (b y)) y := by
  have h : ∀ {a b : F → E2 →L[ℝ] ℝ}, ContDiffAt ℝ n a y → ContDiffAt ℝ n b y →
      ContDiffAt ℝ n (fun y => (a y).smulRight (b y)) y := fun ha hb =>
    ((ContinuousLinearMap.smulRightL ℝ E2 (E2 →L[ℝ] ℝ)).isBoundedBilinearMap.contDiff.contDiffAt).comp
      y (ha.prodMk hb)
  exact (h ha hb).sub (h hb ha)

/-! ## 2. Smoothness and the differential at a point -/

/-- The `1`-form `λ` is smooth at `x`. -/
def OneSmoothAt (lam : X.S → E2 →L[ℝ] ℝ) (x : X.S) : Prop :=
  ∀ q : X.S, x ∈ (extChartAt 𝓘(ℝ, E2) q).source →
    ContDiffAt ℝ ∞ (formChart lam q) (extChartAt 𝓘(ℝ, E2) q x)

/-- The field of bilinear forms `θ` is smooth at `x`. -/
def TwoSmoothAt (θ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) (x : X.S) : Prop :=
  ∀ q : X.S, x ∈ (extChartAt 𝓘(ℝ, E2) q).source →
    ContDiffAt ℝ ∞ (inChart θ q) (extChartAt 𝓘(ℝ, E2) q x)

/-- `λ` is smooth at `x` and `dλ = θ` at `x`. -/
structure PrimAt (lam : X.S → E2 →L[ℝ] ℝ) (θ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) (x : X.S) : Prop where
  smooth : OneSmoothAt lam x
  eq : ∀ q : X.S, x ∈ (extChartAt 𝓘(ℝ, E2) q).source → ∀ a b : E2,
    inChart θ q (extChartAt 𝓘(ℝ, E2) q x) a b =
      fderiv ℝ (formChart lam q) (extChartAt 𝓘(ℝ, E2) q x) a b -
        fderiv ℝ (formChart lam q) (extChartAt 𝓘(ℝ, E2) q x) b a

theorem isPrimitive_iff {lam : X.S → E2 →L[ℝ] ℝ} {θ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} :
    IsPrimitive lam θ ↔ ∀ x, PrimAt lam θ x := by
  constructor
  · intro h x
    exact ⟨fun q hx => (h.1 q).contDiffAt ((isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) q).mem_nhds
      ((extChartAt 𝓘(ℝ, E2) q).map_source hx)),
      fun q hx => h.2 q _ ((extChartAt 𝓘(ℝ, E2) q).map_source hx)⟩
  · intro h
    refine ⟨fun q y hy => ?_, fun q y hy a b => ?_⟩
    · have h1 := (h (X.areaPt q y)).smooth q (NodalSurface.areaPt_mem hy)
      rw [NodalSurface.extChartAt_areaPt hy] at h1
      exact h1.contDiffWithinAt
    · have h1 := (h (X.areaPt q y)).eq q (NodalSurface.areaPt_mem hy) a b
      rwa [NodalSurface.extChartAt_areaPt hy] at h1

lemma tendsto_areaPt_of_mem {q x : X.S} (hx : x ∈ (extChartAt 𝓘(ℝ, E2) q).source) :
    Tendsto (X.areaPt q) (𝓝 (extChartAt 𝓘(ℝ, E2) q x)) (𝓝 x) := by
  have h := NodalSurface.continuousAt_areaPt (X := X) ((extChartAt 𝓘(ℝ, E2) q).map_source hx)
  rwa [ContinuousAt, NodalSurface.areaPt_extChartAt hx] at h

lemma formChart_congr {lam mu : X.S → E2 →L[ℝ] ℝ} {q x : X.S}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E2) q).source) (h : lam =ᶠ[𝓝 x] mu) :
    formChart lam q =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E2) q x)] formChart mu q := by
  filter_upwards [(tendsto_areaPt_of_mem hx).eventually h] with y hy
  change (lam (X.areaPt q y)).comp _ = (mu (X.areaPt q y)).comp _
  rw [hy]

lemma inChart_congr {θ τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} {q x : X.S}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E2) q).source) (h : θ =ᶠ[𝓝 x] τ) :
    inChart θ q =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E2) q x)] inChart τ q := by
  filter_upwards [(tendsto_areaPt_of_mem hx).eventually h] with y hy
  change (θ (X.areaPt q y)).bilinearComp _ _ = (τ (X.areaPt q y)).bilinearComp _ _
  rw [hy]

lemma inChart_congr_at {θ τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} {q x : X.S}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E2) q).source) (h : θ x = τ x) :
    inChart θ q (extChartAt 𝓘(ℝ, E2) q x) = inChart τ q (extChartAt 𝓘(ℝ, E2) q x) := by
  have e : X.areaPt q (extChartAt 𝓘(ℝ, E2) q x) = x := NodalSurface.areaPt_extChartAt hx
  change (θ (X.areaPt q _)).bilinearComp _ _ = (τ (X.areaPt q _)).bilinearComp _ _
  rw [e, h]

lemma OneSmoothAt.congr {lam mu : X.S → E2 →L[ℝ] ℝ} {x : X.S} (h : OneSmoothAt lam x)
    (e : mu =ᶠ[𝓝 x] lam) : OneSmoothAt mu x := fun q hx =>
  (h q hx).congr_of_eventuallyEq (formChart_congr hx e)

lemma TwoSmoothAt.congr {θ τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} {x : X.S} (h : TwoSmoothAt θ x)
    (e : τ =ᶠ[𝓝 x] θ) : TwoSmoothAt τ x := fun q hx =>
  (h q hx).congr_of_eventuallyEq (inChart_congr hx e)

lemma PrimAt.congr {lam mu : X.S → E2 →L[ℝ] ℝ} {θ τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} {x : X.S}
    (h : PrimAt lam θ x) (e : mu =ᶠ[𝓝 x] lam) (e' : τ x = θ x) : PrimAt mu τ x :=
  ⟨h.smooth.congr e, fun q hx a b => by
    rw [inChart_congr_at hx e', (formChart_congr hx e).fderiv_eq, h.eq q hx a b]⟩

lemma primAt_zero (x : X.S) : PrimAt (fun _ => 0) (fun _ => 0) x :=
  isPrimitive_iff.1 (isPrimitive_zero (E := E2) (Q := X.S)) x

lemma PrimAt.add {lam mu : X.S → E2 →L[ℝ] ℝ} {θ τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} {x : X.S}
    (h : PrimAt lam θ x) (h' : PrimAt mu τ x) :
    PrimAt (fun z => lam z + mu z) (fun z => θ z + τ z) x := by
  refine ⟨fun q hx => (h.smooth q hx).add (h'.smooth q hx), fun q hx a b => ?_⟩
  have e : formChart (fun z => lam z + mu z) q = fun y => formChart lam q y + formChart mu q y :=
    formChart_add lam mu q
  have e' : inChart (fun z => θ z + τ z) q = fun y => inChart θ q y + inChart τ q y :=
    inChart_add θ τ q
  rw [e, e', fderiv_fun_add ((h.smooth q hx).differentiableAt (by simp))
    ((h'.smooth q hx).differentiableAt (by simp))]
  simp only [_root_.add_apply, h.eq q hx, h'.eq q hx]; ring

lemma PrimAt.sum {ι : Type*} (s : Finset ι) {lam : ι → X.S → E2 →L[ℝ] ℝ}
    {θ : ι → X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} {x : X.S} (h : ∀ i ∈ s, PrimAt (lam i) (θ i) x) :
    PrimAt (fun z => ∑ i ∈ s, lam i z) (fun z => ∑ i ∈ s, θ i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using primAt_zero x
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The differential of a function. -/
def differential (f : X.S → ℝ) (z : X.S) : E2 →L[ℝ] ℝ := X.areaMD f z

lemma differential_congr {f g : X.S → ℝ} {x : X.S} (h : f =ᶠ[𝓝 x] g) :
    differential f x = differential g x := h.mfderiv_eq

lemma formChart_differential {f : X.S → ℝ} {q x : X.S}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E2) q).source) (hf : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f x) :
    formChart (differential f) q =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E2) q x)] fderiv ℝ (f ∘ X.areaPt q) := by
  have h1 : ∀ᶠ z in 𝓝 x, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) f z := by
    have h0 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) 1 f x := hf.of_le (by simp)
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h0] with z hz
      using hz.mdifferentiableAt (by simp)
  filter_upwards [(tendsto_areaPt_of_mem hx).eventually h1,
    (isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) q).mem_nhds
      ((extChartAt 𝓘(ℝ, E2) q).map_source hx)] with y h2 h3
  exact ((NodalSurface.hasFDerivAt_comp_areaPt h3 h2).fderiv).symm

lemma contDiffAt_comp_areaPt_of {f : X.S → ℝ} {q x : X.S}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E2) q).source) (hf : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f x) :
    ContDiffAt ℝ ∞ (f ∘ X.areaPt q) (extChartAt 𝓘(ℝ, E2) q x) := by
  have hy := (extChartAt 𝓘(ℝ, E2) q).map_source hx
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (X.areaPt q) (extChartAt 𝓘(ℝ, E2) q x) :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) q).mem_nhds hy)
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f (X.areaPt q (extChartAt 𝓘(ℝ, E2) q x)) := by
    rwa [NodalSurface.areaPt_extChartAt hx]
  exact contMDiffAt_iff_contDiffAt.1 (h2.comp _ h1)

/-- **`d(df) = 0`.** -/
theorem primAt_differential {f : X.S → ℝ} {x : X.S} (hf : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f x) :
    PrimAt (differential f) (fun _ => 0) x := by
  refine ⟨fun q hx => ?_, fun q hx a b => ?_⟩
  · exact ((contDiffAt_comp_areaPt_of hx hf).fderiv_right (m := ∞) (by simp)).congr_of_eventuallyEq
      (formChart_differential hx hf)
  · rw [(formChart_differential hx hf).fderiv_eq]
    have h1 := (contDiffAt_comp_areaPt_of hx hf).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)) a b
    rw [h1, sub_self]
    have h2 := congrFun (inChart_zero (E := E2) (Q := X.S) q) (extChartAt 𝓘(ℝ, E2) q x)
    exact congrArg (fun T : E2 →L[ℝ] E2 →L[ℝ] ℝ => T a b) h2

/-- **`d(f λ) = df ∧ λ + f dλ`.** -/
theorem PrimAt.smul_fun {lam : X.S → E2 →L[ℝ] ℝ} {θ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} {x : X.S}
    (h : PrimAt lam θ x) {f : X.S → ℝ} (hf : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f x) :
    PrimAt (fun z => f z • lam z) (fun z => wedge (differential f z) (lam z) + f z • θ z) x := by
  have e : ∀ q, formChart (fun z => f z • lam z) q =
      fun y => (f ∘ X.areaPt q) y • formChart lam q y := fun q => by funext y; ext a; rfl
  refine ⟨fun q hx => ?_, fun q hx a b => ?_⟩
  · rw [e]; exact (contDiffAt_comp_areaPt_of hx hf).smul (h.smooth q hx)
  · have h1 := (contDiffAt_comp_areaPt_of hx hf).differentiableAt (by simp)
    have h2 := (h.smooth q hx).differentiableAt (by simp)
    have h3 := h.eq q hx a b
    have h4 := (formChart_differential hx hf).self_of_nhds
    set y := extChartAt 𝓘(ℝ, E2) q x with hy
    have e1 : inChart (fun z => wedge (differential f z) (lam z) + f z • θ z) q y a b =
        formChart (differential f) q y a * formChart lam q y b -
          formChart (differential f) q y b * formChart lam q y a +
            (f ∘ X.areaPt q) y * inChart θ q y a b := by
      change (wedge (differential f (X.areaPt q y)) (lam (X.areaPt q y)) +
        f (X.areaPt q y) • θ (X.areaPt q y)) (X.areaT q y a) (X.areaT q y b) = _
      rw [_root_.add_apply, _root_.add_apply, wedge_apply]
      rfl
    rw [e1, h4, h3, e, fderiv_fun_smul h1 h2]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring

lemma OneSmoothAt.add {lam mu : X.S → E2 →L[ℝ] ℝ} {x : X.S} (h : OneSmoothAt lam x)
    (h' : OneSmoothAt mu x) : OneSmoothAt (fun z => lam z + mu z) x := fun q hx =>
  (h q hx).add (h' q hx)

lemma OneSmoothAt.smul_fun {lam : X.S → E2 →L[ℝ] ℝ} {x : X.S} (h : OneSmoothAt lam x)
    {f : X.S → ℝ} (hf : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f x) :
    OneSmoothAt (fun z => f z • lam z) x := fun q hx =>
  (contDiffAt_comp_areaPt_of hx hf).smul (h q hx)

lemma TwoSmoothAt.add {θ τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} {x : X.S} (h : TwoSmoothAt θ x)
    (h' : TwoSmoothAt τ x) : TwoSmoothAt (fun z => θ z + τ z) x := fun q hx =>
  (h q hx).add (h' q hx)

lemma TwoSmoothAt.smul_fun {θ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} {x : X.S} (h : TwoSmoothAt θ x)
    {f : X.S → ℝ} (hf : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f x) :
    TwoSmoothAt (fun z => f z • θ z) x := fun q hx =>
  (contDiffAt_comp_areaPt_of hx hf).smul (h q hx)

lemma twoSmoothAt_wedge {lam mu : X.S → E2 →L[ℝ] ℝ} {x : X.S} (h : OneSmoothAt lam x)
    (h' : OneSmoothAt mu x) : TwoSmoothAt (fun z => wedge (lam z) (mu z)) x := fun q hx => by
  have e : inChart (fun z => wedge (lam z) (mu z)) q =
      fun y => wedge (formChart lam q y) (formChart mu q y) := by
    funext y; ext a b
    change wedge (lam (X.areaPt q y)) (mu (X.areaPt q y)) (X.areaT q y a) (X.areaT q y b) = _
    rw [wedge_apply, wedge_apply]; rfl
  rw [e]; exact contDiffAt_wedge (h q hx) (h' q hx)

/-! ## 3. `2`-forms on a surface -/

/-- An antisymmetric field of trilinear forms on the plane satisfies the cyclic identity. -/
lemma cyclic_of_antisymm (D : E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) (h : ∀ a b c, D a b c = -D a c b)
    (a b c : E2) : D a b c + D b c a + D c a b = 0 := by
  have h0 : ∀ v w, D v w w = 0 := fun v w => by linarith [h v w w]
  rw [area_decomp a, area_decomp b, area_decomp c]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, h0]
  rw [h (areaE 0) (areaE 1) (areaE 0), h (areaE 1) (areaE 1) (areaE 0)]
  ring

/-- **Smooth fields of antisymmetric forms are closed `2`-forms** on a surface. -/
def twoForm (θ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) (h : ∀ x v w, θ x v w = -θ x w v)
    (hs : ∀ x, TwoSmoothAt θ x) : closedTwoForms E2 X.S := by
  have h1 : ∀ q : X.S, ∀ y ∈ (extChartAt 𝓘(ℝ, E2) q).target, ContDiffAt ℝ ∞ (inChart θ q) y :=
    fun q y hy => by
      have h1 := hs (X.areaPt q y) q (NodalSurface.areaPt_mem hy)
      rwa [NodalSurface.extChartAt_areaPt hy] at h1
  refine ⟨θ, h, fun q y hy => (h1 q y hy).contDiffWithinAt, fun q y hy a b c =>
    cyclic_of_antisymm _ (fun a b c => ?_) a b c⟩
  have h2 : HasFDerivAt (inChart θ q) (fderiv ℝ (inChart θ q) y) y :=
    ((h1 q y hy).differentiableAt (by simp)).hasFDerivAt
  have h3 : ∀ b c : E2, HasFDerivAt (fun y => inChart θ q y b c)
      (((ContinuousLinearMap.apply ℝ ℝ c).comp (ContinuousLinearMap.apply ℝ (E2 →L[ℝ] ℝ) b)).comp
        (fderiv ℝ (inChart θ q) y)) y := fun b c =>
    ((ContinuousLinearMap.apply ℝ ℝ c).comp
      (ContinuousLinearMap.apply ℝ (E2 →L[ℝ] ℝ) b)).hasFDerivAt.comp y h2
  have h4 : (fun y => inChart θ q y b c) = fun y => -inChart θ q y c b := by
    funext y; exact h _ _ _
  have h5 := h3 b c
  rw [h4] at h5
  exact congrArg (fun T : E2 →L[ℝ] ℝ => T a) (h5.unique (h3 c b).neg)

@[simp] lemma twoForm_coe (θ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) (h : ∀ x v w, θ x v w = -θ x w v)
    (hs : ∀ x, TwoSmoothAt θ x) : (twoForm θ h hs).1 = θ := rfl

lemma closedTwoForms.twoSmoothAt (θ : closedTwoForms E2 X.S) (x : X.S) : TwoSmoothAt θ.1 x :=
  fun q hx => (closedTwoForms.smooth θ q).contDiffAt
    ((isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) q).mem_nhds ((extChartAt 𝓘(ℝ, E2) q).map_source hx))

/-- The product of a smooth function and a `2`-form. -/
def mulForm (f : X.S → ℝ) (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f) (θ : closedTwoForms E2 X.S) :
    closedTwoForms E2 X.S :=
  twoForm (fun z => f z • θ.1 z) (fun x v w => by
    simp only [_root_.smul_apply, smul_eq_mul, closedTwoForms.antisymm θ x v w]; ring)
    fun x => (closedTwoForms.twoSmoothAt θ x).smul_fun (hf x)

@[simp] lemma mulForm_coe (f : X.S → ℝ) (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f)
    (θ : closedTwoForms E2 X.S) : (mulForm f hf θ).1 = fun z => f z • θ.1 z := rfl

/-- The product of two smooth `1`-forms. -/
def wedgeForm (lam mu : X.S → E2 →L[ℝ] ℝ) (h : ∀ x, OneSmoothAt lam x) (h' : ∀ x, OneSmoothAt mu x) :
    closedTwoForms E2 X.S :=
  twoForm (fun z => wedge (lam z) (mu z)) (fun x v w => by simp only [wedge_apply]; ring)
    fun x => twoSmoothAt_wedge (h x) (h' x)

@[simp] lemma wedgeForm_coe (lam mu : X.S → E2 →L[ℝ] ℝ) (h : ∀ x, OneSmoothAt lam x)
    (h' : ∀ x, OneSmoothAt mu x) : (wedgeForm lam mu h h').1 = fun z => wedge (lam z) (mu z) := rfl

/-! ## 4. The integral -/

lemma punctAdm_id : PunctAdm E2 X ∅ (id : X.S → X.S) :=
  ⟨continuous_id, fun _ _ => contMDiffAt_id, fun p hp => absurd hp (Finset.notMem_empty p)⟩

lemma pullTwo_id (θ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) : pullTwo X θ (id : X.S → X.S) = θ := by
  funext y; ext a b
  rw [pullTwo_apply, mfderiv_id]; rfl

lemma surfIntegrable_closed (θ : closedTwoForms E2 X.S) : SurfIntegrable X θ.1 := by
  have h := (punctAdm_id (X := X)).surfIntegrable θ
  rwa [pullTwo_id] at h

/-- **The integral of a `2`-form over the closed surface `S`.** -/
def integral₂ : closedTwoForms E2 X.S →ₗ[ℝ] ℝ where
  toFun θ := X.surfaceIntegral θ.1
  map_add' θ τ := surfaceIntegral_add (surfIntegrable_closed θ) (surfIntegrable_closed τ)
  map_smul' c θ := surfaceIntegral_smul c θ.1

/-- **Stokes' theorem**: `∫_S dλ = 0`. -/
theorem integral₂_eq_zero {lam : X.S → E2 →L[ℝ] ℝ} {θ : closedTwoForms E2 X.S}
    (h : IsPrimitive lam θ.1) : integral₂ θ = 0 := by
  have h1 := (punctAdm_id (X := X)).stokes h
  rwa [pullTwo_id] at h1

/-- **Positivity of the integral**: if `θ(v, j v) ≥ 0` everywhere and `θ(v, j v) > 0` at one point
for `v ≠ 0`, then `∫_S θ > 0`. -/
theorem integral₂_pos (θ : closedTwoForms E2 X.S) (h : ∀ x v, 0 ≤ θ.1 x v (X.j.J x v)) {z₀ : X.S}
    (h0 : ∀ v, v ≠ 0 → 0 < θ.1 z₀ v (X.j.J z₀ v)) : 0 < integral₂ θ := by
  classical
  obtain ⟨ρ, s, hsupp, hone, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  change 0 < X.surfaceIntegral θ.1
  rw [hsum]
  have hframe : ∀ {i : X.S} {y : E2}, y ∈ (extChartAt 𝓘(ℝ, E2) i).target →
      θ.1 (X.areaPt i y) (X.areaT i y (areaE 0))
          (X.j.J (X.areaPt i y) (X.areaT i y (areaE 0))) =
        X.areaJ i y (areaE 0) 1 *
          θ.1 (X.areaPt i y) (X.areaT i y (areaE 0)) (X.areaT i y (areaE 1)) := fun hy => by
    rw [p1na_J_frame X hy, map_add, map_smul, map_smul, closedTwoForms.self_eq_zero, smul_zero,
      zero_add, smul_eq_mul]
  have hdens : ∀ (i : X.S) (y : E2), X.areaDens i (fun z => ρ i z • θ.1 z) y =
      ρ i (X.areaPt i y) * (X.areaSgn i y *
        θ.1 (X.areaPt i y) (X.areaT i y (areaE 0)) (X.areaT i y (areaE 1))) := fun i y => by
    simp only [NodalSurface.areaDens, _root_.smul_apply, smul_eq_mul]; ring
  have hnn : ∀ (i : X.S) (y : E2), y ∈ (extChartAt 𝓘(ℝ, E2) i).target →
      0 ≤ X.areaDens i (fun z => ρ i z • θ.1 z) y := fun i y hy => by
    rw [hdens]
    refine mul_nonneg (ρ.nonneg i _) (p1sm_sign_mul_nonneg ?_)
    rw [← hframe hy]; exact h _ _
  obtain ⟨i, his, hρi⟩ : ∃ i ∈ s, 0 < ρ i z₀ := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_nonpos hcon
    rw [hone z₀] at this
    linarith
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i, his, ?_⟩
  · rw [NodalSurface.chartIntegral_eq_areaDens]
    exact setIntegral_nonneg (isOpen_extChartAt_target i).measurableSet (hnn i)
  have hUo := isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) (M := X.S) i
  have hz₀s : z₀ ∈ (extChartAt 𝓘(ℝ, E2) i).source :=
    hsupp i (subset_tsupport _ (mem_support.2 hρi.ne'))
  set y₀ := extChartAt 𝓘(ℝ, E2) i z₀ with hy₀
  have hy₀t : y₀ ∈ (extChartAt 𝓘(ℝ, E2) i).target := (extChartAt 𝓘(ℝ, E2) i).map_source hz₀s
  have hpt : X.areaPt i y₀ = z₀ := NodalSurface.areaPt_extChartAt hz₀s
  have hint := surfIntegrable_closed θ i (ρ i) (ρ i).contMDiff (hsupp i)
  have hpos : 0 < X.areaDens i (fun z => ρ i z • θ.1 z) y₀ := by
    rw [hdens]
    refine mul_pos (by rwa [hpt]) (p1na_sign_mul_pos ?_)
    rw [← hframe hy₀t, hpt]
    exact h0 _ (p1na_areaT_ne X hy₀t)
  -- the density is `|ρ θ(T e₀, T e₁)|`
  let g : E2 → ℝ := fun y => |(ρ i ∘ X.areaPt i) y * inChart θ.1 i y (areaE 0) (areaE 1)|
  have hg : ContinuousAt g y₀ := by
    have h1 := ((closedTwoForms.twoSmoothAt θ z₀) i hz₀s).continuousAt
    have h2 := (contDiffAt_comp_areaPt_of hz₀s ((ρ i).contMDiff z₀)).continuousAt
    exact (h2.mul ((h1.clm_apply continuousAt_const).clm_apply continuousAt_const)).abs
  have hgd : ∀ y ∈ (extChartAt 𝓘(ℝ, E2) i).target,
      X.areaDens i (fun z => ρ i z • θ.1 z) y = 0 ∧ g y = 0 ∨
        X.areaDens i (fun z => ρ i z • θ.1 z) y = g y := fun y hy => by
    have h1 := hnn i y hy
    have h2 : g y = |ρ i (X.areaPt i y) *
        θ.1 (X.areaPt i y) (X.areaT i y (areaE 0)) (X.areaT i y (areaE 1))| := rfl
    rw [hdens] at h1 ⊢
    have h3 : X.areaJ i y (areaE 0) 1 ≠ 0 := fun h3 => by
      have h4 := NodalSurface.areaJ_sq (X := X) hy (areaE 0)
      have h5 : X.areaJ i y (areaE 0) = X.areaJ i y (areaE 0) 0 • areaE 0 := by
        conv_lhs => rw [area_decomp (X.areaJ i y (areaE 0)), h3, zero_smul, add_zero]
      rw [h5, map_smul, h5, smul_smul] at h4
      have h6 := congrArg (fun w : E2 => w 0) h4
      simp [areaE] at h6
      nlinarith [mul_self_nonneg (X.areaJ i y (areaE 0) 0)]
    right
    rw [h2]
    rcases lt_or_gt_of_ne h3 with h4 | h4
    · simp only [NodalSurface.areaSgn, sign_neg h4, SignType.coe_neg, SignType.coe_one] at h1 ⊢
      rw [abs_of_nonpos (by linarith)]; ring
    · simp only [NodalSurface.areaSgn, sign_pos h4, SignType.coe_one, one_mul] at h1 ⊢
      rw [abs_of_nonneg h1]
  have hgd' : ∀ y ∈ (extChartAt 𝓘(ℝ, E2) i).target,
      X.areaDens i (fun z => ρ i z • θ.1 z) y = g y := fun y hy => by
    rcases hgd y hy with ⟨h1, h2⟩ | h1
    · rw [h1, h2]
    · exact h1
  rw [NodalSurface.chartIntegral_eq_areaDens]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).2 ?_
  · exact (ae_restrict_iff' hUo.measurableSet).2 (ae_of_all _ fun y hy => hnn i y hy)
  · refine MeasureTheory.Measure.measure_pos_of_mem_nhds volume (x := y₀) ?_
    rw [hgd' y₀ hy₀t] at hpos
    filter_upwards [hg.eventually (lt_mem_nhds hpos), hUo.mem_nhds hy₀t] with y hy hyt
    exact ⟨mem_support.2 (by rw [hgd' y hyt]; exact ne_of_gt hy), hyt⟩

/-! ## 5. Closed `1`-forms given by smooth local primitives -/

/-- Smooth local primitives of a closed `1`-form. -/
structure SmoothCocycle (F : X.S → X.S → ℝ) : Prop where
  cocycle : P1utCo F
  smooth : ∀ p, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (F p) p

/-- The closed `1`-form with the local primitives `F_p`. -/
def formOf (F : X.S → X.S → ℝ) (p : X.S) : E2 →L[ℝ] ℝ := differential (F p) p

lemma differential_add_const (f : X.S → ℝ) (c : ℝ) (x : X.S) :
    differential (fun z => f z + c) x = differential f x := by
  by_cases hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) f x
  · have h := hf.hasMFDerivAt.add (hasMFDerivAt_const c x)
    exact h.mfderiv.trans (add_zero _)
  · have h1 : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun z => f z + c) x := fun h => hf (by
      have := h.add (mdifferentiableAt_const (c := -c))
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      simp)
    exact (mfderiv_zero_of_not_mdifferentiableAt h1).trans
      (mfderiv_zero_of_not_mdifferentiableAt hf).symm

/-- Functions which differ by a constant have the same differential. -/
lemma differential_eq_of_sub {f g : X.S → ℝ} {x : X.S} (h : ∀ᶠ w in 𝓝 x, f w - g w = f x - g x) :
    differential f x = differential g x := by
  rw [← differential_add_const g (f x - g x)]
  refine differential_congr ?_
  filter_upwards [h] with w hw
  linarith

/-- Near `p` the form is the differential of `F_p`. -/
lemma formOf_eventuallyEq {F : X.S → X.S → ℝ} (h : P1utCo F) (p : X.S) :
    formOf F =ᶠ[𝓝 p] differential (F p) := by
  filter_upwards [h p] with z hz using (differential_eq_of_sub hz).symm

theorem SmoothCocycle.primAt {F : X.S → X.S → ℝ} (h : SmoothCocycle F) (p : X.S) :
    PrimAt (formOf F) (fun _ => 0) p :=
  (primAt_differential (h.smooth p)).congr (formOf_eventuallyEq h.cocycle p) rfl

lemma SmoothCocycle.oneSmoothAt {F : X.S → X.S → ℝ} (h : SmoothCocycle F) (p : X.S) :
    OneSmoothAt (formOf F) p := (h.primAt p).smooth

end GWMemoir.General
