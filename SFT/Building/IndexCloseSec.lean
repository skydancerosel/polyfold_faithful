import SFT.Building.IndexNormalAll
import SFT.Building.MapAsymptotic
import GWMemoir.General.IndexOperatorIndex
import GWMemoir.General.IndexFormula

/-!
# The trivial bundle over the punctured surface and over the closed surface: sections and forms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

`F` is a complex vector space of finite dimension. The sections of the trivial bundle over the punctured surface, which decay at the punctures with weights in `(0, 2π)`, are compared with the smooth
functions on the closed surface.

* `triv W F`: the trivial bundle.
* `secs_of_smooth`: a smooth function on the closed surface which vanishes at the punctures and has equal values at the nodal pairs is a section of every level.
* **`smooth_of_dbar`**: a section `h`, for which `∂̄h` extends smoothly over the closed surface, is smooth on the closed surface.
* `IsSmoothF`: forms which extend smoothly over the points with weights. `IsSmoothF.mem_forms`: they are forms of every level.
* `toForm`: the form of a coefficient function of `GWMemoir.General.FrameSystem`; `isSmoothF_toForm`, `exists_toForm`, `toForm_injOn`: this is a bijection to the smooth forms.
* `dbar_eq_toForm`: `∂̄` is the operator of the frame system.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

instance : CompleteSpace F := FiniteDimensional.complete ℂ F

variable (W F) in
/-- **The trivial bundle** with fibre the complex vector space `F`. -/
def triv : W.EndBundle F := EndBundle.const W (frameMulI F) frameMulI_sq

variable (W F) in
lemma isMatched_triv : (triv W F).IsMatched := isMatched_const W _ _

lemma triv_P (y : X.S) (v : F) : (triv W F).P y v = v := rfl
lemma triv_K (y : X.S) (v : F) : (triv W F).K y v = Complex.I • v := rfl

/-! ## 1. Smooth sections -/

variable {ℓ m : ℕ} {hℓ : 2 ≤ ℓ}

/-- **Smooth functions on the closed surface are sections of every level.** -/
theorem secs_of_smooth {s : X.S → F} (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ s) (h0 : ∀ x ∈ W.Γ, s x = 0) (h1 : ∀ x y, s(x, y) ∈ W.D → s x = s y) :
    s ∈ (triv W F).secs ℓ hℓ m := by
  refine ⟨mem_maps.2 ⟨hs.continuous, h0, h1, fun x _ => ?_, fun x _ => hloc_of_contMDiff _ (Eventually.of_forall fun z => hs z)⟩, fun y _ => rfl⟩
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  exact ⟨φ, hφ, endClass_smooth hs hφ (by omega) (W.w_pos m x).le (W.lt m x)⟩

/-- Products with complex functions are smooth. -/
lemma smooth_csmul {c : X.S → ℂ} {r : X.S → F} {z : X.S} (hc : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ c z) (hr : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ r z) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (fun z => c z • r z) z :=
  ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F).contDiff.contMDiff.contMDiffAt.comp z hc).clm_apply hr

/-- The conjugate of a smooth function is smooth. -/
lemma smooth_conj {c : X.S → ℂ} {z : X.S} (hc : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ c z) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun z => (starRingEnd ℂ) (c z)) z :=
  Complex.conjCLE.contDiff.contMDiff.contMDiffAt.comp z hc

/-! ## 2. `∂̄` in a coordinate -/

/-- `∂̄f` on `∂_x` is the coefficient of `d\bar w`. -/
lemma dbar_vec [Nonempty X.S] {f : X.S → F} {φ : OpenPartialHomeomorph X.S ℂ} {x z : X.S} (hφ : X.IsHolChart φ x) (hz : z ∈ φ.source) (hzW : z ∉ W.pts)
    (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) f z) : (triv W F).dbar f z (X.vec φ z 1) = surfaceDbar (X := X.conn) φ f z := by
  rw [dbar_apply _ f hzW, hφ.J_vec hz, mul_one]
  change _ = dbarW (fun w => f (φ.symm w)) (φ z)
  rw [dbarW_eq, (hφ.d_vec hz hf).fderiv]; rfl

/-- The values of an anti-linear form. -/
lemma form_vec {ξ : X.S → E2 →L[ℝ] F} (h : (triv W F).IsForm ξ) {φ : OpenPartialHomeomorph X.S ℂ} {x z : X.S} (hφ : X.IsHolChart φ x) (hz : z ∈ φ.source) (hzW : z ∉ W.pts) (c : ℂ) :
    ξ z (X.vec φ z c) = (starRingEnd ℂ) c • ξ z (X.vec φ z 1) := by
  have h1 : X.vec φ z c = c.re • X.vec φ z 1 + c.im • X.j.J z (X.vec φ z 1) := by
    rw [hφ.J_vec hz, mul_one, ← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [h1, map_add, map_smul, map_smul, h.anti z hzW, triv_K]
  have h2 : (starRingEnd ℂ) c = (c.re : ℂ) - c.im * Complex.I := by apply Complex.ext <;> simp
  rw [h2, sub_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, smul_neg, sub_eq_add_neg]

/-- The change of the coordinate is complex linear. -/
lemma dφ_vec_mul {φ φ' : OpenPartialHomeomorph X.S ℂ} {x x' z : X.S} (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x') (hz : z ∈ φ.source) (hz' : z ∈ φ'.source) (c : ℂ) :
    X.dφ φ z (X.vec φ' z c) = c * X.dφ φ z (X.vec φ' z 1) := by
  have h1 : X.vec φ' z c = c.re • X.vec φ' z 1 + c.im • X.j.J z (X.vec φ' z 1) := by
    rw [hφ'.J_vec hz', mul_one, ← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have h2 : X.dφ φ z (X.j.J z (X.vec φ' z 1)) = Complex.I * X.dφ φ z (X.vec φ' z 1) := (hφ.2.2 z hz).2 _
  rw [h1, map_add, map_smul, map_smul, h2, Complex.real_smul, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im c]
  ring

/-! ## 3. Regularity over the closed surface -/

variable (W) in
/-- **Forms which extend smoothly over the closed surface**; the values at the points with weights are not used. -/
structure IsSmoothF (ξ : X.S → E2 →L[ℝ] F) : Prop where
  form : (triv W F).IsForm ξ
  read : ∀ y, ∃ φ, X.IsHolChart φ y ∧ ∃ r : X.S → F, (∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ r z) ∧ ∀ᶠ z in 𝓝 y, z ∉ W.pts → ξ z (X.vec φ z 1) = r z

/-- The coefficient in an arbitrary coordinate. -/
lemma IsSmoothF.read_chart {ξ : X.S → E2 →L[ℝ] F} (h : IsSmoothF W ξ) {φ : OpenPartialHomeomorph X.S ℂ} {x y : X.S} (hφ : X.IsHolChart φ x) (hy : y ∈ φ.source) :
    ∃ r : X.S → F, (∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ r z) ∧ ∀ᶠ z in 𝓝 y, z ∉ W.pts → ξ z (X.vec φ z 1) = r z := by
  obtain ⟨φ', hφ', r, h1, h2⟩ := h.read y
  refine ⟨fun z => (starRingEnd ℂ) (X.dφ φ' z (X.vec φ z 1)) • r z, ?_, ?_⟩
  · filter_upwards [h1, φ.open_source.mem_nhds hy, φ'.open_source.mem_nhds hφ'.1] with z a1 a2 a3
    have b1 := hφ'.smooth_factor hφ a3 a2 (contMDiffAt_const (c := (1 : ℂ)))
    exact smooth_csmul (smooth_conj b1) a1
  · filter_upwards [h2, φ.open_source.mem_nhds hy, φ'.open_source.mem_nhds hφ'.1] with z a1 a2 a3 a4
    rw [← a1 a4, ← form_vec h.form hφ' a3 a4, hφ'.vec_dφ a3]

/-- **Regularity over the closed surface**: a continuous function `h`, differentiable off the points with weights, is smooth on the closed surface if `∂̄h` extends smoothly. -/
theorem smooth_of_dbar [Nonempty X.S] {h : X.S → F} (hc : Continuous h) (hd : ∀ z ∉ W.pts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) h z) (hs : IsSmoothF W ((triv W F).dbar h)) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ h := fun y => by
  have hφ : X.IsHolChart (ctr (X := X.conn) y) y := (ctr_hol (X := X.conn) y).isHolChart (mem_ctr (X := X.conn) y) (ctr_self (X := X.conn) y)
  obtain ⟨r, h1, h2⟩ := hs.read_chart hφ hφ.1
  obtain ⟨k, hk, hk'⟩ := exists_dbarS_near (X := X.conn) (ctr_hol (X := X.conn) y) (mem_ctr (X := X.conn) y) (s := r) h1
  have hk1 : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ k z := hk
  have hol : HolAtW (X := X.conn) (fun z => h z - k z) y := by
    refine holAtW_of_dbar_zero (X := X.conn) (ctr_hol (X := X.conn) y) (mem_ctr (X := X.conn) y) ((hc.continuousAt).sub hk1.self_of_nhds.continuousAt) ?_
    have h3 : ∀ᶠ z in 𝓝[≠] y, z ∉ W.pts := EndSystem.eventually_ne_notMem (W := W) y
    filter_upwards [h3, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds hk', nhdsWithin_le_nhds hk1, nhdsWithin_le_nhds ((ctr (X := X.conn) y).open_source.mem_nhds hφ.1)] with z a1 a2 a3 a4 a5
    have b1 := (hφ.d_vec a5 (hd z a1)).differentiableAt
    have b2 := (hφ.d_vec a5 (a4.mdifferentiableAt (by simp))).differentiableAt
    refine ⟨b1.sub b2, ?_⟩
    have b3 := dbar_vec hφ a5 a1 (hd z a1)
    refine (dbarW_sub b1 b2).trans ?_
    change surfaceDbar (X := X.conn) (ctr (X := X.conn) y) h z - surfaceDbar (X := X.conn) (ctr (X := X.conn) y) k z = 0
    rw [← b3, a2 a1, a3, sub_self]
  have h4 : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (fun z => h z - k z) z := hol.smoothNear
  exact (h4.self_of_nhds.add hk1.self_of_nhds).congr_of_eventuallyEq (Eventually.of_forall fun z => (sub_add_cancel (h z) (k z)).symm)

/-! ## 4. Smooth forms -/

/-- **Smooth forms on the closed surface are forms of every level.** -/
theorem IsSmoothF.mem_forms {ξ : X.S → E2 →L[ℝ] F} (h : IsSmoothF W ξ) (hk : 2 ≤ ℓ + m) : ξ ∈ (triv W F).forms ℓ m := by
  refine ⟨h.form, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨φ, hφ, r, h1, h2⟩ := h.read x
    obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 (h1.and (φ.open_source.mem_nhds hφ.1))
    obtain ⟨χ, h3⟩ := W.exists_cut (C := {x}) isClosed_singleton hUo (singleton_subset_iff.2 hxU)
    let g : X.S → F := fun z => χ.χ z • ((starRingEnd ℂ) (-2 * Real.pi * φ z) • r z)
    have hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ g := contMDiff_of_tsupport fun z hz => by
      obtain ⟨a1, a2⟩ := hU (χ.supp (tsupport_smul_subset_left _ _ hz))
      have b1 := (smooth_ds hφ a2).self_of_nhds
      exact (χ.smooth z).smul (smooth_csmul (smooth_conj b1) a1)
    have h4 := endClass_smooth hg hφ hk (W.w_pos m x).le (W.lt m x)
    have h5 : g x = 0 := by simp only [g, hφ.2.1]; simp
    rw [h5] at h4
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds ((h2.and (χ.near x hx)).and (φ.open_source.mem_nhds hφ.1))
    obtain ⟨s', hs'⟩ := hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
    refine ⟨φ, hφ, P1WiEnd.congr h4 (s₁ := max s s') fun p hp => ?_⟩
    obtain ⟨⟨a1, a2⟩, a3⟩ := (hs p ((le_max_left _ _).trans hp)).2
    have a4 : X.polar φ p ∉ W.pts := (hs' p ((le_max_right _ _).trans hp)).2
    have a5 : χ.χ (X.polar φ p) = 1 := a2.trans (h3 x rfl)
    rw [sub_zero, NodedSurface.ds, form_vec h.form hφ a3 a4, a1 a4]
    simp only [g, a5, one_smul]
  · obtain ⟨φ, hφ, r, h1, h2⟩ := h.read y
    refine ⟨φ, hφ, NodedSurface.hloc_congr (hloc_of_contMDiff _ h1) ?_⟩
    filter_upwards [h2, EndSystem.eventually_notMem hy] with z a1 a2 using (a1 a2).symm

/-! ## 5. The frame system of the closed surface -/

section System

variable [Nonempty X.S]

variable (X F) in
/-- **The smooth functions with values in `F`** on the closed surface, with their smooth `(0,1)`-forms. -/
abbrev gS : FrameSystem X.conn F := constSys X.conn F ∅

variable (W) in
/-- The points with weights. -/
def ptsF : Finset X.conn.S := W.finite_pts.toFinset

lemma mem_ptsF {z : X.S} : z ∈ ptsF W ↔ z ∈ W.pts := Set.Finite.mem_toFinset _

variable (W F) in
/-- The forms off the points with weights. -/
abbrev gF : FrameSystem X.conn F := (gS X F).enlarge (T' := ptsF W) (Finset.empty_subset _)

/-- The coordinate `ctr y` is centred at `y`. -/
lemma isHolChart_ctr (y : X.S) : X.IsHolChart (ctr (X := X.conn) y) y := (ctr_hol (X := X.conn) y).isHolChart (mem_ctr (X := X.conn) y) (ctr_self (X := X.conn) y)

/-- **The sections of the system are the smooth functions.** -/
theorem mem_gS_sec {s : X.S → F} : s ∈ (gS X F).sec ↔ ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ s := by
  constructor
  · rintro ⟨-, h⟩ y
    obtain ⟨f, h1, h2⟩ := h y
    have h1' : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f z := h1
    exact h1'.self_of_nhds.congr_of_eventuallyEq (h2.mono fun z hz => hz (Finset.notMem_empty z))
  · exact fun h => ⟨fun z hz => absurd hz (Finset.notMem_empty z), fun y => ⟨s, Eventually.of_forall fun z => h z, Eventually.of_forall fun z _ => rfl⟩⟩

open Classical in
variable (W) in
/-- **The form of a coefficient function**: `θ(z) d\bar w`, `w` the chosen coordinate at `z`; `0` at the points with weights. -/
def toForm (θ : X.S → F) (z : X.S) : E2 →L[ℝ] F :=
  if z ∈ W.pts then 0 else ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L X.dφ (ctr (X := X.conn) z) z).smulRight (θ z)

lemma toForm_apply (θ : X.S → F) {z : X.S} (hz : z ∉ W.pts) (v : E2) : toForm W θ z v = (starRingEnd ℂ) (X.dφ (ctr (X := X.conn) z) z v) • θ z := by
  rw [toForm, if_neg hz]; rfl

lemma isForm_toForm (θ : X.S → F) : (triv W F).IsForm (toForm W θ) :=
  ⟨fun y hy v => by
    have h1 : X.dφ (ctr (X := X.conn) y) y (X.j.J y v) = Complex.I * X.dφ (ctr (X := X.conn) y) y v := ((isHolChart_ctr y).2.2 y (isHolChart_ctr y).1).2 v
    rw [toForm_apply θ hy, toForm_apply θ hy, triv_K, h1, map_mul, Complex.conj_I, neg_mul, neg_smul, mul_smul], fun y hy => if_pos hy⟩

lemma toForm_ctr (θ : X.S → F) {z : X.S} (hz : z ∉ W.pts) : toForm W θ z (X.vec (ctr (X := X.conn) z) z 1) = θ z := by
  rw [toForm_apply θ hz, (isHolChart_ctr z).dφ_vec (isHolChart_ctr z).1, map_one, one_smul]

/-- The factor of the frame system is the derivative of the change of the coordinate. -/
lemma coDeriv_eq {y z : X.S} (hz : z ∈ (ctr (X := X.conn) y).source) :
    coDeriv (X := X.conn) (ctr (X := X.conn) y) z = X.dφ (ctr (X := X.conn) y) z (X.vec (ctr (X := X.conn) z) z 1) := by
  have h1 := (isHolChart_ctr y).dφ_vec_change (isHolChart_ctr z) hz (isHolChart_ctr z).1
  rw [(isHolChart_ctr z).2.1] at h1
  have h2 := (analyticAt_trans (X := X.conn) (ctr_hol (X := X.conn) y) (ctr_hol (X := X.conn) z) hz (mem_ctr (X := X.conn) z)).differentiableAt
  rw [ctr_self (X := X.conn) z] at h2
  have h3 := h2.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h4 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) (h3.unique h1)
  change deriv (fun w => ctr (X := X.conn) y ((ctr (X := X.conn) z).symm w)) 0 = _
  simpa using h4

lemma toForm_vec (θ : X.S → F) {y z : X.S} (hz : z ∈ (ctr (X := X.conn) y).source) (hzW : z ∉ W.pts) :
    GWMemoir.General.cf (X := X.conn) y z • toForm W θ z (X.vec (ctr (X := X.conn) y) z 1) = θ z := by
  have h1 := toForm_ctr θ hzW
  rw [← (isHolChart_ctr y).vec_dφ hz (X.vec (ctr (X := X.conn) z) z 1), form_vec (isForm_toForm θ) (isHolChart_ctr y) hz hzW, ← coDeriv_eq hz] at h1
  exact h1

/-- **The forms of the system give smooth forms.** -/
theorem isSmoothF_toForm {θ : X.S → F} (h : θ ∈ (gF W F).frm) : IsSmoothF W (toForm W θ) := by
  refine ⟨isForm_toForm θ, fun y => ⟨_, isHolChart_ctr y, ?_⟩⟩
  obtain ⟨s, h1, h2⟩ := h.2 y
  refine ⟨s, h1, ?_⟩
  have h3 : ∀ᶠ z in 𝓝 y, z ∈ (ctr (X := X.conn) y).source := (ctr (X := X.conn) y).open_source.mem_nhds (isHolChart_ctr y).1
  have h2' : ∀ᶠ z in 𝓝 y, z ∉ ptsF W → θ z = GWMemoir.General.cf (X := X.conn) y z • s z := h2
  filter_upwards [h2', h3] with z a1 a2 a3
  have a4 := a1 fun h => a3 (mem_ptsF.1 h)
  rw [← toForm_vec θ a2 a3] at a4
  exact smul_right_injective F (cf_ne_zero (X := X.conn) a2) a4

/-- **Every smooth form is a form of the system.** -/
theorem exists_toForm {ξ : X.S → E2 →L[ℝ] F} (h : IsSmoothF W ξ) : ∃ θ ∈ (gF W F).frm, toForm W θ = ξ := by
  classical
  let θ : X.S → F := fun z => if z ∈ W.pts then 0 else ξ z (X.vec (ctr (X := X.conn) z) z 1)
  have h0 : toForm W θ = ξ := funext fun z => by
    by_cases hz : z ∈ W.pts
    · rw [(isForm_toForm θ).zero z hz, h.form.zero z hz]
    · ext1 v
      have h1 := isHolChart_ctr (X := X) z
      rw [toForm_apply θ hz, show θ z = _ from if_neg hz, ← form_vec h.form h1 h1.1 hz, h1.vec_dφ h1.1]
  refine ⟨θ, ⟨fun z hz => if_pos (mem_ptsF.1 hz), fun y => ?_⟩, h0⟩
  obtain ⟨r, h1, h2⟩ := h.read_chart (isHolChart_ctr y) (isHolChart_ctr y).1
  refine ⟨r, h1, ?_⟩
  have h3 : ∀ᶠ z in 𝓝 y, z ∈ (ctr (X := X.conn) y).source := (ctr (X := X.conn) y).open_source.mem_nhds (isHolChart_ctr y).1
  have h4 : ∀ᶠ z in 𝓝 y, z ∉ ptsF W → θ z = GWMemoir.General.cf (X := X.conn) y z • r z := by
    filter_upwards [h2, h3] with z a1 a2 a3
    have a4 : z ∉ W.pts := fun h => a3 (mem_ptsF.2 h)
    rw [← a1 a4, ← toForm_vec θ a2 a4, h0]
  exact h4

lemma toForm_injOn {θ θ' : X.S → F} (h : θ ∈ (gF W F).frm) (h' : θ' ∈ (gF W F).frm) (e : toForm W θ = toForm W θ') : θ = θ' := funext fun z => by
  by_cases hz : z ∈ W.pts
  · rw [h.1 z (mem_ptsF.2 hz), h'.1 z (mem_ptsF.2 hz)]
  · rw [← toForm_ctr θ hz, ← toForm_ctr θ' hz, e]

/-- A form is given by its coefficients. -/
lemma toForm_eq {ξ : X.S → E2 →L[ℝ] F} (h : (triv W F).IsForm ξ) {θ : X.S → F} (hθ : ∀ z ∉ W.pts, θ z = ξ z (X.vec (ctr (X := X.conn) z) z 1)) : toForm W θ = ξ := funext fun z => by
  by_cases hz : z ∈ W.pts
  · rw [(isForm_toForm θ).zero z hz, h.zero z hz]
  · ext1 v
    have h1 := isHolChart_ctr (X := X) z
    rw [toForm_apply θ hz, hθ z hz, ← form_vec h h1 h1.1 hz, h1.vec_dφ h1.1]

/-- The coefficients of `∂̄s` are the values of the operator of the frame system. -/
lemma dfun_eq_dbar {s : X.S → F} (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ s) {z : X.S} (hz : z ∉ W.pts) :
    (gS X F).dfun s z = (triv W F).dbar s z (X.vec (ctr (X := X.conn) z) z 1) := by
  have h1 := isHolChart_ctr (X := X) z
  have h3 := (FrameSystem.dfun_eq (𝔤 := gS X F) (η := s) (f := s) (y := z) (Eventually.of_forall fun z => hs z) (Eventually.of_forall fun z _ => rfl)).self_of_nhds (Finset.notMem_empty _)
  have h4 : GWMemoir.General.cf (X := X.conn) z z = 1 := by
    change (starRingEnd ℂ) (coDeriv (X := X.conn) (ctr (X := X.conn) z) z) = 1
    exact (congrArg _ ((coDeriv_eq h1.1).trans (h1.dφ_vec h1.1 1))).trans (map_one _)
  rw [h4, one_smul] at h3
  exact h3.trans (dbar_vec h1 h1.1 hz ((hs z).mdifferentiableAt (by simp))).symm

/-- **`∂̄` of a smooth function is the operator of the frame system.** -/
theorem dbar_eq_toForm (s : (gS X F).sec) : toForm W ((gS X F).enlargeFrm (T' := ptsF W) (Finset.empty_subset _) ((gS X F).D s)).1 = (triv W F).dbar s.1 :=
  toForm_eq ((triv W F).isForm_dbar s.1) fun _ hz => (FrameSystem.cutOff_of_notMem fun h => hz (mem_ptsF.1 h)).trans (dfun_eq_dbar (mem_gS_sec.1 s.2) hz)

end System

end SFT.EndSystem.EndBundle
