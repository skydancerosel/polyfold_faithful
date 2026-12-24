import SFT.Building.EndCoefficients
import GWMemoir.General.RegularityEquation
import GWMemoir.G2B1

/-!
# The forms of type `(0,1)` on a noded surface with weights at finitely many points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorems 11.2 and 11.3 (the bundle of the
`(0,1)`-forms over the maps of a building), Definition 18.21 (weights); HWZ, *Applications of Polyfold Theory I*, §1.2 and §2.4,
for nodes. The forms are complex anti-linear, `ξ(y) : T_yS → V_y`, of class `H^{ℓ+m}_loc` off the points with weights and of class
`(ℓ + m, w_m(x))` at these points, where they are read by the values `ξ(∂_s)` in holomorphic polar coordinates. In the source `ℓ = 2`.

The bundle `V` is given as a summand of a trivial bundle: `V_y` is the range of a projection `P(y)`, and `K(y)` is the complex
structure on `V_y`, extended by `0`. The maps `P`, `K` are smooth off the points with weights and have bounded derivatives in polar
coordinates there. No limits at these points are assumed: along a map which is asymptotic to a periodic orbit they are loops in `t`.

* `EndSystem.EndBundle`: the data `P`, `K`; `EndBundle.ofSmooth`, `EndBundle.const`: examples.
* `EndBundle.IsForm`, **`EndBundle.forms`**: the forms, and the forms of level `m`, without coverings; `IsForm.hloc_change`,
  `IsForm.end_change`: the classes do not depend on the holomorphic coordinates.
* **`EndBundle.sp`**: the sc-Banach space; **`EndBundle.formEquiv`**: its elements of level `m` are the forms of level `m`.
* **`EndBundle.exists_opForm`**: a criterion for sc-operators into this space.
* **`EndBundle.exists_dbarOp`**: `h ↦ ½ (P ∇h + K ∇h j)` is an sc-operator from the maps of order `ℓ + 1` to the forms of order `ℓ`;
  `dbar_mem`: the level.
* `EndBundle.IsZeroOrder`, `IsZeroOrder.exists_op`: terms of order zero; `isZeroOrder_comm`, `dbar_smul`: the commutator with a cut-off.
* **`EndBundle.exists_mapOp`**: complex linear maps between two bundles; `EndBundle.link`, `exists_linkOp`: the map
  `½ (P' P - K' K)` from `V` to `V'`, the identity for `V' = V`; so it compares the bundles of a family.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

local notation "β" => Real.smoothTransition

noncomputable section

namespace SFT

/-! ## 1. Coordinate vector fields -/

namespace NodedSurface

variable {X : NodedSurface} {φ φ' : OpenPartialHomeomorph X.S ℂ} {x x' y : X.S}

/-- The derivative of a map into a normed space at a point of the surface. -/
def d (X : NodedSurface) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : X.S → F) (y : X.S) : E2 →L[ℝ] F :=
  mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, F) h y

/-- The tangent vector at `y` with the coordinate `c` in the chart `φ`; `vec φ y 1 = ∂_x`, `vec φ y i = ∂_y`. -/
def vec (X : NodedSurface) (φ : OpenPartialHomeomorph X.S ℂ) (y : X.S) : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ y)

/-- **The vector field `∂_s`** of the polar coordinates `φ = e^{-2π(s+it)}`. -/
def ds (X : NodedSurface) (φ : OpenPartialHomeomorph X.S ℂ) (y : X.S) : E2 := X.vec φ y (-2 * Real.pi * φ y)

lemma IsHolChart.hasMFDerivAt (hφ : X.IsHolChart φ x) (hy : y ∈ φ.source) :
    HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y (X.dφ φ y) := (hφ.2.2 y hy).1.hasMFDerivAt

lemma IsHolChart.hasMFDerivAt_symm (hφ : X.IsHolChart φ x) (hy : y ∈ φ.source) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ y) (X.vec φ y) :=
  ((hφ.smooth_symm _ (φ.map_source hy)).mdifferentiableAt (by simp)).hasMFDerivAt

lemma IsHolChart.dφ_vec (hφ : X.IsHolChart φ x) (hy : y ∈ φ.source) (c : ℂ) : X.dφ φ y (X.vec φ y c) = c := by
  have h1 := hφ.hasMFDerivAt_symm hy
  have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (φ.symm (φ y)) (X.dφ φ y) := by
    have := hφ.hasMFDerivAt hy
    rw [φ.left_inv hy]; exact this
  have h3 := h2.comp (φ y) h1
  have h4 : φ ∘ φ.symm =ᶠ[𝓝 (φ y)] id := by
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hy)] with z hz using φ.right_inv hz
  have h5 := (h3.congr_of_eventuallyEq h4.symm).mfderiv
  rw [mfderiv_id] at h5
  exact (congrArg (fun T : ℂ →L[ℝ] ℂ => T c) h5).symm

lemma IsHolChart.vec_dφ (hφ : X.IsHolChart φ x) (hy : y ∈ φ.source) (v : E2) : X.vec φ y (X.dφ φ y v) = v := by
  have h3 := (hφ.hasMFDerivAt_symm hy).comp y (hφ.hasMFDerivAt hy)
  have h4 : φ.symm ∘ φ =ᶠ[𝓝 y] id := by
    filter_upwards [φ.open_source.mem_nhds hy] with z hz using φ.left_inv hz
  have h5 := (h3.congr_of_eventuallyEq h4.symm).mfderiv
  rw [mfderiv_id] at h5
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T v) h5).symm

lemma IsHolChart.J_vec (hφ : X.IsHolChart φ x) (hy : y ∈ φ.source) (c : ℂ) :
    X.j.J y (X.vec φ y c) = X.vec φ y (Complex.I * c) := by
  have h : X.dφ φ y (X.j.J y (X.vec φ y c)) = Complex.I * X.dφ φ y (X.vec φ y c) := (hφ.2.2 y hy).2 _
  rw [hφ.dφ_vec hy] at h
  rw [← h, hφ.vec_dφ hy]

/-- The derivative in a chart. -/
lemma IsHolChart.d_vec (hφ : X.IsHolChart φ x) (hy : y ∈ φ.source) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : X.S → F}
    (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) h y) :
    HasFDerivAt (fun z => h (φ.symm z)) ((X.d h y).comp (X.vec φ y)) (φ y) := by
  have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, F) h (φ.symm (φ y)) (X.d (F := F) h y) := by
    rw [φ.left_inv hy]; exact (hh.hasMFDerivAt :)
  have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (fun z => h (φ.symm z)) (φ y) ((X.d h y).comp (X.vec φ y)) :=
    h2.comp (φ y) (hφ.hasMFDerivAt_symm hy)
  exact h3.hasFDerivAt

/-- The change of charts. -/
lemma IsHolChart.dφ_vec_change (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x') (hy : y ∈ φ.source) (hy' : y ∈ φ'.source) :
    HasFDerivAt (fun z => φ (φ'.symm z)) ((X.dφ φ y).comp (X.vec φ' y)) (φ' y) :=
  hφ'.d_vec hy' (hφ.2.2 y hy).1

/-- The change of two coordinates is smooth. -/
lemma IsHolChart.contDiffAt_change (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x') (hy : y ∈ φ.source) (hy' : y ∈ φ'.source) :
    ContDiffAt ℝ ∞ (fun z => φ (φ'.symm z)) (φ' y) := by
  refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := φ) (φ' y) ?_ (hφ'.smooth_symm _ (φ'.map_source hy')))
  rw [φ'.left_inv hy']; exact hφ.smooth y hy

/-- **The factor between two coordinate vector fields**: the coordinate in the chart `φ` of the vector with the coordinate `c'`
in the chart `φ'` depends smoothly on the point. -/
theorem IsHolChart.smooth_factor (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x') (hy : y ∈ φ.source) (hy' : y ∈ φ'.source)
    {c' : X.S → ℂ} (hc : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ c' y) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun z => X.dφ φ z (X.vec φ' z (c' z))) y := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ (fun z => fderiv ℝ (fun w => φ (φ'.symm w)) (φ' z)) y :=
    ((hφ.contDiffAt_change hφ' hy hy').fderiv_right (m := ∞) (by simp)).contMDiffAt.comp y (hφ'.smooth y hy')
  refine (h1.clm_apply hc).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hy, φ'.open_source.mem_nhds hy'] with z hz hz'
  rw [(hφ.dφ_vec_change hφ' hz hz').fderiv]; rfl

/-- **The factor between the vector fields `∂_s`** of two coordinates centred at the same point is a smooth function of `z = φ'`
near the point, with the value `1` there. -/
theorem IsHolChart.exists_ds_factor (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x) : ∃ q : ℂ → ℂ, ContDiff ℝ ∞ q ∧ q 0 = 1 ∧
    ∀ᶠ y in 𝓝 x, X.dφ φ y (X.ds φ' y) = q (φ' y) * (-2 * Real.pi * φ y) := by
  obtain ⟨hψ, hψ0, hd⟩ := hφ.analytic_change hφ'
  obtain ⟨g, hg, hgψ, -⟩ := exists_log hψ hψ0 hd
  refine ⟨fun w => 1 - 2 * Real.pi * fderiv ℝ g w w, contDiff_const.sub (contDiff_const.mul
    ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_id)), by simp, ?_⟩
  have h0 : ∀ᶠ y in 𝓝 x, ∀ᶠ w in 𝓝 (φ' y), φ (φ'.symm w) = w * Complex.exp (-2 * Real.pi * g w) := by
    have h1 : ContinuousAt φ' x := φ'.continuousAt hφ'.1
    rw [ContinuousAt, hφ'.2.1] at h1
    exact h1.eventually (eventually_eventually_nhds.2 hgψ)
  filter_upwards [h0, φ.open_source.mem_nhds hφ.1, φ'.open_source.mem_nhds hφ'.1] with y h1 hy hy'
  set w := φ' y
  have h2 : HasFDerivAt (fun w : ℂ => w * Complex.exp (-2 * Real.pi * g w))
      (w • (Complex.exp (-2 * Real.pi * g w) • ((-2 * Real.pi : ℂ) • fderiv ℝ g w)) +
        Complex.exp (-2 * Real.pi * g w) • ContinuousLinearMap.id ℝ ℂ) w :=
    (hasFDerivAt_id w).mul (((hg.differentiable (by simp) w).hasFDerivAt.const_mul (-2 * Real.pi : ℂ)).cexp)
  have h3 := (hφ.dφ_vec_change hφ' hy hy').unique (h2.congr_of_eventuallyEq h1)
  have h4 := congrArg (fun T : ℂ →L[ℝ] ℂ => T w) h3
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_id', id_eq, smul_eq_mul] at h4
  have h5 : φ y = w * Complex.exp (-2 * Real.pi * g w) := by
    have := h1.self_of_nhds
    rwa [φ'.left_inv hy'] at this
  have h6 : X.dφ φ y (X.ds φ' y) = (-2 * Real.pi : ℝ) • X.dφ φ y (X.vec φ' y w) := by
    rw [ds, ← map_smul, ← map_smul]
    congr 2
    simp [w]
  rw [h6, h4, h5, Complex.real_smul]
  push_cast; ring

end NodedSurface

/-! ## 2. Complex bundles, and the forms of type `(0,1)` -/

section Forms

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable (W F) in
/-- **A complex vector bundle over `S ∖ W`, given as a summand of the trivial bundle with fibre `F`**: the fibre at `y` is the
range of the projection `P y`, and `K y` is the complex structure on it, extended by `0` to the kernel of `P y`. Both are
coefficients: they need not extend to the points of `W`, where they may tend to loops `t ↦ P(t)`, `t ↦ K(t)`. The values at the
points of `W` are not used. -/
structure EndSystem.EndBundle where
  P : X.S → F →L[ℝ] F
  K : X.S → F →L[ℝ] F
  P_P : ∀ y ∉ W.pts, ∀ v, P y (P y v) = P y v
  K_K : ∀ y ∉ W.pts, ∀ v, K y (K y v) = -P y v
  P_K : ∀ y ∉ W.pts, ∀ v, P y (K y v) = K y v
  K_P : ∀ y ∉ W.pts, ∀ v, K y (P y v) = K y v
  P_coeff : W.IsCoeff P
  K_coeff : W.IsCoeff K

namespace EndSystem.EndBundle

variable (B : W.EndBundle F)

/-- The fibre at `y`. -/
def fib (y : X.S) : Submodule ℝ F := LinearMap.range (B.P y : F →ₗ[ℝ] F)

lemma mem_fib {y : X.S} (hy : y ∉ W.pts) {v : F} : v ∈ B.fib y ↔ B.P y v = v :=
  ⟨by rintro ⟨u, rfl⟩; exact B.P_P y hy u, fun h => ⟨v, h⟩⟩

/-- **The complex anti-linear forms** `ξ(y) : T_yS → V_y`, `ξ ∘ j = -K ξ`, for `y` off the points of `W`; the value at a point of `W`
carries no information and is set to `0`. -/
structure IsForm (ξ : X.S → E2 →L[ℝ] F) : Prop where
  anti : ∀ y ∉ W.pts, ∀ v, ξ y (X.j.J y v) = -B.K y (ξ y v)
  zero : ∀ y ∈ W.pts, ξ y = 0

variable {B} {ξ ξ' : X.S → E2 →L[ℝ] F}

lemma J_J {y : X.S} (v : E2) : X.j.J y (X.j.J y v) = -v := congrArg (fun T : E2 →L[ℝ] E2 => T v) (X.j.sq y)

/-- The values of a form lie in the bundle. -/
theorem IsForm.proj (h : B.IsForm ξ) {y : X.S} (hy : y ∉ W.pts) (v : E2) : B.P y (ξ y v) = ξ y v := by
  have h1 : ξ y v = B.K y (ξ y (X.j.J y v)) := by
    have := h.anti y hy (X.j.J y v)
    rw [J_J, map_neg] at this
    exact neg_injective this
  rw [h1, B.P_K y hy]

theorem IsForm.mem_fib (h : B.IsForm ξ) {y : X.S} (hy : y ∉ W.pts) (v : E2) : ξ y v ∈ B.fib y :=
  (B.mem_fib hy).2 (h.proj hy v)

theorem IsForm.add (h : B.IsForm ξ) (h' : B.IsForm ξ') : B.IsForm (ξ + ξ') :=
  ⟨fun y hy v => by simp only [Pi.add_apply, _root_.add_apply, h.anti y hy, h'.anti y hy, map_add, neg_add], fun y hy => by
    rw [Pi.add_apply, h.zero y hy, h'.zero y hy, add_zero]⟩

theorem IsForm.smul (h : B.IsForm ξ) (c : ℝ) : B.IsForm (c • ξ) :=
  ⟨fun y hy v => by simp only [Pi.smul_apply, _root_.smul_apply, h.anti y hy, map_smul, smul_neg], fun y hy => by
    rw [Pi.smul_apply, h.zero y hy, smul_zero]⟩

variable {φ φ' : OpenPartialHomeomorph X.S ℂ} {x x' y : X.S}

/-- The values of an anti-linear form on complex multiples. -/
lemma anti_mul {K : F →L[ℝ] F} {η : E2 →L[ℝ] F} (h : ∀ v, η (X.j.J y v) = -K (η v)) (hφ : X.IsHolChart φ x) (hy : y ∈ φ.source)
    (q c : ℂ) : η (X.vec φ y (q * c)) = (q.re • ContinuousLinearMap.id ℝ F - q.im • K) (η (X.vec φ y c)) := by
  have h1 : q * c = q.re • c + q.im • (Complex.I * c) := by
    conv_lhs => rw [← Complex.re_add_im q]
    simp only [Complex.real_smul]; ring
  rw [h1, map_add, map_smul, map_smul, ← hφ.J_vec hy, map_add, map_smul, map_smul, h]
  simp [sub_eq_add_neg]

/-- **The class `H^k_loc` of the values on coordinate vector fields does not depend on the coordinates.** -/
theorem IsForm.hloc_change (h : B.IsForm ξ) {k : ℕ} (hyn : y ∉ W.pts) (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x')
    (hy : y ∈ φ.source) (hy' : y ∈ φ'.source) {c c' : X.S → ℂ} (hc : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ c z) (hc0 : c y ≠ 0)
    (hc' : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ c' z) (hξ : SobInvHloc k (fun z => ξ z (X.vec φ z (c z))) y) :
    SobInvHloc k (fun z => ξ z (X.vec φ' z (c' z))) y := by
  have : Nonempty X.S := ⟨x⟩
  let q : X.S → ℂ := fun z => (c z)⁻¹ * X.dφ φ z (X.vec φ' z (c' z))
  have h0 : ∀ᶠ z in 𝓝 y, c z ≠ 0 := hc.self_of_nhds.continuousAt.eventually_ne hc0
  have hs := (φ.open_source.mem_nhds hy)
  have hs' := (φ'.open_source.mem_nhds hy')
  have hn := EndSystem.eventually_notMem hyn
  have hM : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) ∞
      (fun z => (q z).re • ContinuousLinearMap.id ℝ F - (q z).im • B.K z) z := by
    filter_upwards [hs, hs', hc, hc', h0, hn] with z h1 h2 h3 h4 h5 h6
    have hq : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ q z :=
      ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt).comp z
        ((((contDiffAt_inv ℝ h5).contMDiffAt (x := c z)).comp z h3).prodMk_space (hφ.smooth_factor hφ' h1 h2 h4))
    exact ((Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp z hq).smul contMDiffAt_const).sub
      ((Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp z hq).smul (B.K_coeff.smooth z h6))
  refine NodedSurface.hloc_congr (sobInvHloc_mul (X := X.conn) hM hξ) ?_
  filter_upwards [hs, h0, hn] with z h1 h5 h6
  rw [← anti_mul (h.anti z h6) hφ h1]
  congr 1
  rw [← hφ.vec_dφ h1 (X.vec φ' z (c' z))]
  congr 1
  simp only [q]
  field_simp

lemma _root_.SFT.EndSystem.eventually_ne_notMem (x : X.S) : ∀ᶠ z in 𝓝[≠] x, z ∉ W.pts := by
  have h : (W.pts \ {x})ᶜ ∈ 𝓝 x := (W.finite_pts.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h] with z hz hzx hzW using hz ⟨hzW, hzx⟩

/-- **The class `(k, δ)` of the values on `∂_s` does not depend on the coordinates.** -/
theorem IsForm.end_change (h : B.IsForm ξ) {k : ℕ} {δ : ℝ} (hx : x ∈ W.pts) (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x)
    (hξ : P1WiEnd k δ fun p => ξ (X.polar φ p) (X.ds φ (X.polar φ p))) :
    P1WiEnd k δ fun p => ξ (X.polar φ' p) (X.ds φ' (X.polar φ' p)) := by
  have h1 : P1WiEnd k δ fun p => ξ (X.polar φ' p) (X.ds φ (X.polar φ' p)) := by
    have h2 : EndClass k δ (fun p => (fun y => ξ y (X.ds φ y)) (X.polar φ p)) 0 := by
      rw [EndClass]; simpa only [sub_zero] using hξ
    have h3 := NodedSurface.endClass_change (f := fun y => ξ y (X.ds φ y)) hφ hφ' h2
    rw [EndClass] at h3
    simpa only [sub_zero] using h3
  obtain ⟨q, hq, -, hq1⟩ := hφ.exists_ds_factor hφ'
  have hM : BddEnd fun p => (q (expPolar p)).re • ContinuousLinearMap.id ℝ F - (q (expPolar p)).im • B.K (X.polar φ' p) := by
    have h2 : BddEnd fun p => q (expPolar p) := bddEnd_polar (Eventually.of_forall fun z => hq.contDiffAt)
    have h3 := ((h2.clm Complex.reCLM).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ F))).add
      (((h2.clm Complex.imCLM).bilin (ContinuousLinearMap.lsmul ℝ ℝ) (B.K_coeff.bdd x hx φ' hφ')).clm
        (-ContinuousLinearMap.id ℝ (F →L[ℝ] F)))
    exact h3.congr (s₁ := 0) fun p _ => by simp [sub_eq_add_neg]
  obtain ⟨s, hs⟩ := hφ'.exists_polar_mem ((EndSystem.eventually_ne_notMem (W := W) x).and
    (nhdsWithin_le_nhds (hq1.and (φ.open_source.mem_nhds hφ.1))))
  refine (hM.mul_end h1).congr (s₁ := s) fun p hp => ?_
  obtain ⟨h2, h3, h4, h5⟩ := hs p hp
  rw [NodedSurface.ds, ← anti_mul (h.anti _ h3) hφ h5]
  have h6 : φ' (X.polar φ' p) = expPolar p := φ'.right_inv h2
  rw [h6] at h4
  rw [← h4, hφ.vec_dφ h5]

end EndSystem.EndBundle

end Forms

/-! ## 3. Derivatives of maps -/

section Derivatives

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {φ : OpenPartialHomeomorph X.S ℂ} {x y : X.S} {f : X.S → F} {k : ℕ} {δ : ℝ}

namespace NodedSurface

/-- Maps of class `H^k_loc`, `k ≥ 3`, are differentiable. -/
theorem mdiff_of_hloc (hk : 3 ≤ k) (h : ∀ᶠ z in 𝓝 y, SobInvHloc k f z) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) f y := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
  have h1 : ∀ᶠ w in 𝓝 (φ y), SobInvAt sobInv_Lℂ k (f ∘ φ.symm) w := by
    have h2 : Tendsto φ.symm (𝓝 (φ y)) (𝓝 y) := by
      have := φ.continuousAt_symm (φ.map_source hφ.1)
      rwa [ContinuousAt, φ.left_inv hφ.1] at this
    filter_upwards [h2.eventually h, φ.open_target.mem_nhds (φ.map_source hφ.1)] with w hw hwt
    have := (hloc_iff_chart hφ (φ.map_target hwt) f).1 hw
    rwa [φ.right_inv hwt] at this
  have h3 : ContDiffAt ℝ 1 (f ∘ φ.symm) (φ y) := areaH_contDiffAt_of_sobInvAt sobInv_Lℂ hk h1
    (fun w hw => (show SobInvAt sobInv_Lℂ k (f ∘ φ.symm) w from hw).1.continuousWithinAt) h1.self_of_nhds
  have h4 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ((f ∘ φ.symm) ∘ φ) y :=
    (h3.differentiableAt one_ne_zero).mdifferentiableAt.comp y (hφ.2.2 y hφ.1).1
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hφ.1] with z hz
  simp only [comp_apply, φ.left_inv hz]

/-- **The derivatives in the directions of a holomorphic coordinate** have one derivative less. -/
theorem hloc_d (hk : 2 ≤ k) (h : ∀ᶠ z in 𝓝 y, SobInvHloc (k + 1) f z) (hφ : X.IsHolChart φ x) (hy : y ∈ φ.source) (c : ℂ) :
    SobInvHloc k (fun z => X.d f z (X.vec φ z c)) y := by
  refine (hloc_iff_chart hφ hy _).2 ?_
  have h2 : Tendsto φ.symm (𝓝 (φ y)) (𝓝 y) := by
    have := φ.continuousAt_symm (φ.map_source hy)
    rwa [ContinuousAt, φ.left_inv hy] at this
  have h3 : ∀ᶠ w in 𝓝 (φ y), w ∈ φ.target := φ.open_target.mem_nhds (φ.map_source hy)
  have h1 : ∀ᶠ w in 𝓝 (φ y), SobInvAt sobInv_Lℂ (k + 1) (f ∘ φ.symm) w := by
    filter_upwards [h2.eventually h, h3] with w hw hwt
    have := (hloc_iff_chart hφ (φ.map_target hwt) f).1 hw
    rwa [φ.right_inv hwt] at this
  refine (g2b_fd hk h1 (fun w hw => (show SobInvAt sobInv_Lℂ (k + 1) (f ∘ φ.symm) w from hw).1.continuousWithinAt)
    h1.self_of_nhds c).congr ?_
  filter_upwards [h2.eventually (eventually_eventually_nhds.2 h), h3] with w hw hwt
  have h4 := hφ.d_vec (φ.map_target hwt) (mdiff_of_hloc (by omega) hw)
  rw [φ.right_inv hwt] at h4
  change fderiv ℝ (fun z => f (φ.symm z)) w c = _
  rw [h4.fderiv]; rfl

/-- The derivative of a map in polar coordinates. -/
theorem d_polar (hφ : X.IsHolChart φ x) {p : ℝ × ℝ} (hp : expPolar p ∈ φ.target)
    (h : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) f (X.polar φ p)) :
    HasFDerivAt (fun q => f (X.polar φ q)) (((X.d f (X.polar φ p)).comp (X.vec φ (X.polar φ p))).comp (expPolar p • areaPLin)) p := by
  have h1 := hφ.d_vec (φ.map_target hp) h
  rw [φ.right_inv hp] at h1
  exact h1.comp p (areaP_hasFDerivAt_expPolar p)

/-- **The derivatives `∂_s`, `∂_t` at a point with weight.** -/
theorem end_d (hk : 2 ≤ k) (h : ∀ᶠ z in 𝓝[≠] x, SobInvHloc (k + 1) f z) (hφ : X.IsHolChart φ x)
    (he : EndClass (k + 1) δ (fun p => f (X.polar φ p)) (f x)) :
    P1WiEnd k δ (fun p => X.d f (X.polar φ p) (X.ds φ (X.polar φ p))) ∧
      P1WiEnd k δ fun p => X.d f (X.polar φ p) (X.j.J (X.polar φ p) (X.ds φ (X.polar φ p))) := by
  obtain ⟨s₀, h0⟩ := cylClass_cut he
  have hC := h0 s₀ le_rfl
  have h' : ∀ᶠ z in 𝓝[≠] x, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) f z := by
    have h1 := eventually_eventually_nhdsWithin.2 h
    filter_upwards [h1, self_mem_nhdsWithin] with z hz hzx
    refine mdiff_of_hloc (k := k + 1) (by omega) ?_
    rwa [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hzx)] at hz
  obtain ⟨s₁, hs₁⟩ := hφ.exists_polar_mem h'
  have key : ∀ p : ℝ × ℝ, max (s₀ + 2) s₁ ≤ p.1 → fderiv ℝ (fun q : ℝ × ℝ => β (q.1 - s₀) • (f (X.polar φ q) - f x)) p =
      ((X.d f (X.polar φ p)).comp (X.vec φ (X.polar φ p))).comp (expPolar p • areaPLin) := fun p hp => by
    obtain ⟨h1, h2⟩ := max_le_iff.1 hp
    obtain ⟨h3, h4⟩ := hs₁ p h2
    refine HasFDerivAt.fderiv (((d_polar hφ h3 h4).sub_const (f x)).congr_of_eventuallyEq ?_)
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (show s₀ + 1 < p.1 by linarith))] with q hq
    have hq' : s₀ + 1 < q.1 := hq
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  have hφp : ∀ p : ℝ × ℝ, max (s₀ + 2) s₁ ≤ p.1 → φ (X.polar φ p) = expPolar p ∧ X.polar φ p ∈ φ.source := fun p hp =>
    ⟨φ.right_inv (hs₁ p (max_le_iff.1 hp).2).1, φ.map_target (hs₁ p (max_le_iff.1 hp).2).1⟩
  refine ⟨(hC.fderiv_s hk).end_.congr (s₁ := max (s₀ + 2) s₁) fun p hp => ?_,
    (hC.fderiv_t hk).end_.congr (s₁ := max (s₀ + 2) s₁) fun p hp => ?_⟩
  · obtain ⟨h1, h2⟩ := hφp p hp
    rw [key p hp, ds, h1]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, areaPLin_apply]
    congr 2; simp; ring
  · obtain ⟨h1, h2⟩ := hφp p hp
    rw [key p hp, ds, hφ.J_vec h2, h1]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, areaPLin_apply]
    congr 2; simp; ring

end NodedSurface

end Derivatives

/-! ## 4. The forms of class `(ℓ + m, δ_m)` -/

namespace EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (B : W.EndBundle F) {φ φ' : OpenPartialHomeomorph X.S ℂ} {x x' y : X.S} {ξ : X.S → E2 →L[ℝ] F} {ℓ m : ℕ}

/-- **The forms of type `(0,1)` with values in the bundle, of level `m`**: off the points of `W` of class `H^{ℓ+m}_loc`, by the values
on `∂_x` in a holomorphic coordinate `x + iy`; at the points `x` of `W` of class `(ℓ + m, w_m(x))`, by the values on `∂_s` in
holomorphic polar coordinates. There are no constants and no conditions of matching. -/
def forms (ℓ m : ℕ) : Submodule ℝ (X.S → E2 →L[ℝ] F) where
  carrier := {ξ | B.IsForm ξ ∧ (∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧
      P1WiEnd (ℓ + m) (W.w m x) fun p => ξ (X.polar φ p) (X.ds φ (X.polar φ p))) ∧
    ∀ y ∉ W.pts, ∃ φ, X.IsHolChart φ y ∧ SobInvHloc (ℓ + m) (fun z => ξ z (X.vec φ z 1)) y}
  add_mem' {ξ ξ'} h h' := by
    refine ⟨h.1.add h'.1, fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨φ, h1, h2⟩ := h.2.1 x hx
      obtain ⟨φ', h1', h2'⟩ := h'.2.1 x hx
      exact ⟨φ, h1, h2.add (h'.1.end_change hx h1' h1 h2')⟩
    · obtain ⟨φ, h1, h2⟩ := h.2.2 y hy
      obtain ⟨φ', h1', h2'⟩ := h'.2.2 y hy
      exact ⟨φ, h1, SobInvAt.add h2 (h'.1.hloc_change hy h1' h1 h1'.1 h1.1 (Eventually.of_forall fun _ => contMDiffAt_const)
        one_ne_zero (Eventually.of_forall fun _ => contMDiffAt_const) h2')⟩
  zero_mem' := ⟨⟨fun y _ v => by simp, fun _ _ => rfl⟩, fun x hx => by
      obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
      refine ⟨φ, hφ, ?_⟩
      have := EndClass.const (F := F) (k := ℓ + m) (W.w_pos m x).le 0
      rw [EndClass] at this
      simpa using this, fun y _ => by
      obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
      exact ⟨φ, hφ, NodedSurface.hloc_const (0 : F)⟩⟩
  smul_mem' c ξ h := by
    refine ⟨h.1.smul c, fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨φ, h1, h2⟩ := h.2.1 x hx
      exact ⟨φ, h1, h2.clm (c • ContinuousLinearMap.id ℝ F)⟩
    · obtain ⟨φ, h1, h2⟩ := h.2.2 y hy
      exact ⟨φ, h1, NodedSurface.hloc_clm h2 (c • ContinuousLinearMap.id ℝ F)⟩

variable {B}

theorem mem_forms : ξ ∈ B.forms ℓ m ↔ B.IsForm ξ ∧ (∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧
      P1WiEnd (ℓ + m) (W.w m x) fun p => ξ (X.polar φ p) (X.ds φ (X.polar φ p))) ∧
    ∀ y ∉ W.pts, ∃ φ, X.IsHolChart φ y ∧ SobInvHloc (ℓ + m) (fun z => ξ z (X.vec φ z 1)) y := Iff.rfl

/-- The class at the points of `W` in every coordinate. -/
theorem forms_end (h : ξ ∈ B.forms ℓ m) (hx : x ∈ W.pts) (hφ : X.IsHolChart φ x) :
    P1WiEnd (ℓ + m) (W.w m x) fun p => ξ (X.polar φ p) (X.ds φ (X.polar φ p)) := by
  obtain ⟨φ', h1, h2⟩ := h.2.1 x hx
  exact h.1.end_change hx h1 hφ h2

/-- The class at the other points, by the values on any vector field which is smooth in a holomorphic coordinate. -/
theorem forms_hloc (h : ξ ∈ B.forms ℓ m) (hy : y ∉ W.pts) (hφ : X.IsHolChart φ x) (hys : y ∈ φ.source) {c : X.S → ℂ}
    (hc : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ c z) : SobInvHloc (ℓ + m) (fun z => ξ z (X.vec φ z (c z))) y := by
  obtain ⟨φ', h1, h2⟩ := h.2.2 y hy
  exact h.1.hloc_change hy h1 hφ h1.1 hys (Eventually.of_forall fun _ => contMDiffAt_const) one_ne_zero hc h2

/-- The vector field `∂_s` has a smooth coefficient. -/
lemma smooth_ds (hφ : X.IsHolChart φ x) (hys : y ∈ φ.source) :
    ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun z => -2 * Real.pi * φ z) z := by
  filter_upwards [φ.open_source.mem_nhds hys] with z hz
  exact ((ContinuousLinearMap.mul ℝ ℂ (-2 * Real.pi)).contDiff.contMDiff.contMDiffAt).comp z (hφ.smooth z hz)

/-- The class off the points of `W` from the values on `∂_s` in one coordinate. -/
theorem hloc_of_ds (h : B.IsForm ξ) {k : ℕ} (hy : y ∉ W.pts) (hφ : X.IsHolChart φ x) (hys : y ∈ φ.source) (h0 : φ y ≠ 0)
    (hξ : SobInvHloc k (fun z => ξ z (X.ds φ z)) y) : ∃ φ', X.IsHolChart φ' y ∧ SobInvHloc k (fun z => ξ z (X.vec φ' z 1)) y := by
  obtain ⟨φ', hφ'⟩ := X.exists_isHolChart y
  refine ⟨φ', hφ', h.hloc_change hy hφ hφ' hys hφ'.1 (smooth_ds hφ hys) ?_ (Eventually.of_forall fun _ => contMDiffAt_const) hξ⟩
  exact mul_ne_zero (by simp [Real.pi_ne_zero]) h0

/-! ## 5. Forms and tuples of maps -/

variable (B)

/-- The coordinate of `v` with respect to `∂_s`, `∂_t = j ∂_s`: `v = Re(λ) ∂_s + Im(λ) ∂_t`. -/
def lam (φ : OpenPartialHomeomorph X.S ℂ) (y : X.S) : E2 →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (-2 * Real.pi * φ y)⁻¹ ∘L X.dφ φ y

/-- The anti-linear form at `y` with the value `P u` on `∂_s`. -/
def antiForm (φ : OpenPartialHomeomorph X.S ℂ) (y : X.S) : F →L[ℝ] E2 →L[ℝ] F :=
  (ContinuousLinearMap.smulRightL ℝ E2 F (Complex.reCLM ∘L lam φ y)) ∘L B.P y -
    (ContinuousLinearMap.smulRightL ℝ E2 F (Complex.imCLM ∘L lam φ y)) ∘L B.K y

lemma antiForm_apply (φ : OpenPartialHomeomorph X.S ℂ) (y : X.S) (u : F) (v : E2) :
    B.antiForm φ y u v = (lam φ y v).re • B.P y u - (lam φ y v).im • B.K y u := rfl

lemma antiForm_anti (hy : y ∉ W.pts) (hφ : X.IsHolChart φ x) (hys : y ∈ φ.source) (u : F) (v : E2) :
    B.antiForm φ y u (X.j.J y v) = -B.K y (B.antiForm φ y u v) := by
  have h1 : lam φ y (X.j.J y v) = Complex.I * lam φ y v := by
    have h2 : X.dφ φ y (X.j.J y v) = Complex.I * X.dφ φ y v := (hφ.2.2 y hys).2 v
    simp only [lam, ContinuousLinearMap.comp_apply, h2, ContinuousLinearMap.mul_apply']; ring
  simp only [antiForm_apply, h1, map_sub, map_smul, B.K_K y hy, B.K_P y hy]
  simp [sub_eq_add_neg, add_comm]

lemma lam_ds (hφ : X.IsHolChart φ x) (hys : y ∈ φ.source) (h0 : φ y ≠ 0) : lam φ y (X.ds φ y) = 1 := by
  have h1 : (-2 * Real.pi * φ y : ℂ) ≠ 0 := mul_ne_zero (by simp [Real.pi_ne_zero]) h0
  simp only [lam, NodedSurface.ds, ContinuousLinearMap.comp_apply, hφ.dφ_vec hys, ContinuousLinearMap.mul_apply']
  exact inv_mul_cancel₀ h1

lemma antiForm_ds (hφ : X.IsHolChart φ x) (hys : y ∈ φ.source) (h0 : φ y ≠ 0) (u : F) :
    B.antiForm φ y u (X.ds φ y) = B.P y u := by
  rw [antiForm_apply, lam_ds hφ hys h0]; simp

variable {B} in
/-- **An anti-linear form is determined by its value on `∂_s`.** -/
lemma antiForm_eq (h : B.IsForm ξ) (hy : y ∉ W.pts) (hφ : X.IsHolChart φ x) (hys : y ∈ φ.source) (h0 : φ y ≠ 0) :
    B.antiForm φ y (ξ y (X.ds φ y)) = ξ y := by
  ext1 v
  have h1 : (-2 * Real.pi * φ y : ℂ) ≠ 0 := mul_ne_zero (by simp [Real.pi_ne_zero]) h0
  have h2 : v = X.vec φ y (lam φ y v * (-2 * Real.pi * φ y)) := by
    conv_lhs => rw [← hφ.vec_dφ hys v]
    congr 1
    simp only [lam, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
    field_simp
  conv_rhs => rw [h2, anti_mul (h.anti y hy) hφ hys]
  rw [antiForm_apply, h.proj hy]
  rfl

variable (W) in
/-- A partition of unity subordinate to the chosen covering. -/
def _root_.SFT.EndSystem.part : SmoothPartitionOfUnity W.cov.Idx 𝓘(ℝ, E2) X.S univ := W.cov.exists_partition.choose

variable (W) in
lemma _root_.SFT.EndSystem.part_sub : W.part.IsSubordinate W.cov.reg := W.cov.exists_partition.choose_spec

variable (W) in
/-- The sum of the squares of the partition. -/
def sq (y : X.S) : ℝ := ∑ a, W.part a y ^ 2

lemma sq_pos (y : X.S) : 0 < sq W y := by
  have h1 : ∑ a, W.part a y = 1 := Cover.sum_partition y
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, Finset.mem_univ _, by positivity⟩

lemma smooth_sq : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (sq W) := by
  unfold sq
  exact contMDiff_finsetSum fun a _ => (contDiff_id.pow 2).contMDiff.comp (W.part a).contMDiff

/-- The coefficients `ρ_a / ∑ ρ_b²`. -/
def cf (a : W.cov.Idx) (y : X.S) : ℝ := W.part a y / sq W y

lemma smooth_cf (a : W.cov.Idx) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (cf a) := fun y =>
  ((contDiffAt_fst.div contDiffAt_snd (sq_pos y).ne').contMDiffAt (x := ((W.part a y : ℝ), sq W y))).comp y
    (((W.part a).contMDiff y).prodMk_space (smooth_sq y))

/-- Off the points of `W` the function `ρ_a` vanishes near `y`, or `y` lies in the chart, off its centre. -/
lemma part_cases (a : W.cov.Idx) {y : X.S} (hy : y ∉ W.pts) :
    (∀ᶠ z in 𝓝 y, W.part a z = 0) ∨ y ∈ (W.cov.ch a).source ∧ W.cov.ch a y ≠ 0 := by
  by_cases h : y ∈ tsupport (W.part a)
  · have h1 := W.part_sub a h
    exact Or.inr ⟨h1.1, Cover.ch_ne_zero hy h1⟩
  · exact Or.inl (Cover.eventually_zero a h)

/-- Near a point `x` of `W` only the function of `x` is not zero. -/
lemma part_near (x : W.pts) : ∀ᶠ y in 𝓝 x.1, W.part (Sum.inr x) y = 1 ∧ cf (Sum.inr x) y = 1 ∧
    ∀ a, a ≠ Sum.inr x → W.part a y = 0 := by
  classical
  filter_upwards [Cover.eventually_partition W.part_sub x] with y hy
  refine ⟨hy.1, ?_, hy.2⟩
  rw [cf, sq, Finset.sum_eq_single (Sum.inr x) (fun b _ hb => by rw [hy.2 b hb]; ring) (fun h => absurd (Finset.mem_univ _) h), hy.1]
  norm_num

/-- **The tuple of a form**: `(ρ_a ξ(∂_s^a))_a`. -/
def res (W : EndSystem X) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (y : X.S) :
    (E2 →L[ℝ] F) →L[ℝ] (W.cov.Idx → F) :=
  ContinuousLinearMap.pi fun a => W.part a y • ContinuousLinearMap.apply ℝ F (X.ds (W.cov.ch a) y)

lemma res_apply (y : X.S) (η : E2 →L[ℝ] F) (a : W.cov.Idx) : res W F y η a = W.part a y • η (X.ds (W.cov.ch a) y) := rfl

open Classical in
/-- **The form of a tuple.** -/
def ext (y : X.S) : (W.cov.Idx → F) →L[ℝ] E2 →L[ℝ] F :=
  if y ∈ W.pts then 0 else ∑ a, cf a y • (B.antiForm (W.cov.ch a) y ∘L ContinuousLinearMap.proj a)

lemma ext_pt (hy : y ∈ W.pts) : B.ext y = 0 := if_pos hy

lemma ext_apply (hy : y ∉ W.pts) (u : W.cov.Idx → F) : B.ext y u = ∑ a, cf a y • B.antiForm (W.cov.ch a) y (u a) := by
  rw [ext, if_neg hy, _root_.sum_apply]; rfl

variable {B} in
/-- The form of the tuple of a form is the form itself. -/
theorem ext_res (h : B.IsForm ξ) (y : X.S) : B.ext y (res W F y (ξ y)) = ξ y := by
  by_cases hy : y ∈ W.pts
  · rw [ext_pt B hy, h.zero y hy]; rfl
  have h1 : ∀ a, cf a y • B.antiForm (W.cov.ch a) y (res W F y (ξ y) a) = (W.part a y ^ 2 / sq W y) • ξ y := fun a => by
    rcases part_cases a hy with h2 | ⟨h2, h3⟩
    · simp [res_apply, h2.self_of_nhds]
    · rw [res_apply, map_smul, antiForm_eq h hy (W.cov.isHol a) h2 h3, smul_smul, cf]
      congr 1; ring
  rw [ext_apply B hy, Finset.sum_congr rfl fun a _ => h1 a, ← Finset.sum_smul, ← Finset.sum_div]
  rw [show ∑ a, W.part a y ^ 2 = sq W y from rfl, div_self (sq_pos y).ne', one_smul]

/-- Maps into a product. -/
theorem _root_.SFT.EndSystem.maps_piF {W : EndSystem X} {ι : Type} [Fintype ι] {hℓ : 2 ≤ ℓ} {f : X.S → ι → F}
    (h : ∀ i, (fun y => f y i) ∈ W.maps F ℓ hℓ m) : f ∈ W.maps (ι → F) ℓ hℓ m := by
  classical
  have h1 : f = ∑ i, fun y => (ContinuousLinearMap.single ℝ (fun _ : ι => F) i) (f y i) := by
    funext y
    rw [Finset.sum_apply]
    exact (Finset.univ_sum_single (f y)).symm
  rw [h1]
  exact Submodule.sum_mem _ fun i _ => maps_clm (h i) _

variable {B} in
/-- **The tuple of a form of level `m`** is of level `m`. -/
theorem res_mem {hℓ : 2 ≤ ℓ} (h : ξ ∈ B.forms ℓ m) : (fun y => res W F y (ξ y)) ∈ W.free.maps (W.cov.Idx → F) ℓ hℓ m := by
  refine maps_piF fun a => mem_free.2 ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · rw [h.1.zero x hx]; simp
  · obtain ⟨s, hs⟩ := (W.cov.neck_hol ⟨x, hx⟩).exists_polar_nhds (part_near ⟨x, hx⟩)
    refine ⟨W.cov.neck ⟨x, hx⟩, W.cov.neck_hol ⟨x, hx⟩, ?_⟩
    by_cases ha : a = Sum.inr ⟨x, hx⟩
    · subst ha
      refine (forms_end h hx (W.cov.neck_hol ⟨x, hx⟩)).congr (s₁ := s) fun p hp => ?_
      rw [res_apply, (hs p hp).2.1, one_smul]; rfl
    · have h1 := EndClass.const (F := F) (k := ℓ + m) (W.w_pos m x).le 0
      rw [EndClass] at h1
      refine h1.congr (s₁ := s) fun p hp => ?_
      rw [res_apply, (hs p hp).2.2.2 a ha, zero_smul, sub_zero]
  · rcases part_cases a hy with h2 | ⟨h2, h3⟩
    · refine NodedSurface.hloc_congr (NodedSurface.hloc_const (0 : F)) ?_
      filter_upwards [h2] with z hz
      rw [res_apply, hz, zero_smul]
    · exact NodedSurface.hloc_smul (forms_hloc h hy (W.cov.isHol a) h2 (smooth_ds (W.cov.isHol a) h2))
        (Eventually.of_forall fun z => (W.part a).contMDiff z)

/-- **The form of a tuple of level `m`** is of level `m`. -/
theorem ext_mem {hℓ : 2 ≤ ℓ} {u : X.S → W.cov.Idx → F} (hu : u ∈ W.free.maps (W.cov.Idx → F) ℓ hℓ m) :
    (fun y => B.ext y (u y)) ∈ B.forms ℓ m := by
  classical
  let η : W.cov.Idx → X.S → E2 →L[ℝ] F := fun a y => if y ∈ W.pts then 0 else cf a y • B.antiForm (W.cov.ch a) y (u y a)
  have h1 : (fun y => B.ext y (u y)) = ∑ a, η a := by
    funext y
    rw [Finset.sum_apply]
    by_cases hy : y ∈ W.pts
    · simp [ext_pt B hy, η, hy]
    · rw [ext_apply B hy]; simp [η, hy]
  rw [h1]
  refine Submodule.sum_mem _ fun a _ => ?_
  have hv : (fun y => B.P y (u y a)) ∈ W.free.maps F ℓ hℓ m :=
    B.P_coeff.mul_mem (maps_clm hu (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : W.cov.Idx => F) a))
  have hF : B.IsForm (η a) := ⟨fun y hy v => by
    simp only [η, if_neg hy]
    rcases part_cases a hy with h2 | ⟨h2, h3⟩
    · simp [cf, h2.self_of_nhds]
    · simp only [_root_.smul_apply, antiForm_anti B hy (W.cov.isHol a) h2, map_smul, smul_neg], fun y hy => if_pos hy⟩
  refine ⟨hF, fun x hx => ?_, fun y hy => ?_⟩
  · have hN := W.cov.neck_hol ⟨x, hx⟩
    refine ⟨W.cov.neck ⟨x, hx⟩, hN, ?_⟩
    obtain ⟨s, hs⟩ := hN.exists_polar_mem ((EndSystem.eventually_ne_notMem (W := W) x).and (nhdsWithin_le_nhds (part_near ⟨x, hx⟩)))
    by_cases ha : a = Sum.inr ⟨x, hx⟩
    · subst ha
      refine (free_end hv hx hN).congr (s₁ := s) fun p hp => ?_
      obtain ⟨h2, h3, -, h4, -⟩ := hs p hp
      have h5 : W.cov.neck ⟨x, hx⟩ (X.polar (W.cov.neck ⟨x, hx⟩) p) = expPolar p := (W.cov.neck ⟨x, hx⟩).right_inv h2
      simp only [η, if_neg h3, h4, one_smul]
      exact (antiForm_ds B hN ((W.cov.neck ⟨x, hx⟩).map_target h2) (h5.trans_ne (expPolar_ne_zero p)) _).symm
    · have h1 := EndClass.const (F := F) (k := ℓ + m) (W.w_pos m x).le 0
      rw [EndClass] at h1
      refine h1.congr (s₁ := s) fun p hp => ?_
      simp only [η, if_neg (hs p hp).2.1, cf, (hs p hp).2.2.2.2 a ha, zero_div, zero_smul, _root_.zero_apply, sub_zero]
  · have hn := eventually_notMem hy
    rcases part_cases a hy with h2 | ⟨h2, h3⟩
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
      refine ⟨φ, hφ, NodedSurface.hloc_congr (NodedSurface.hloc_const (0 : F)) ?_⟩
      filter_upwards [h2, hn] with z hz hzn
      simp only [η, if_neg hzn, cf, hz, zero_div, zero_smul, _root_.zero_apply]
    · refine hloc_of_ds hF hy (W.cov.isHol a) h2 h3 (NodedSurface.hloc_congr (NodedSurface.hloc_smul ((mem_free.1 hv).2.2 y hy)
        (Eventually.of_forall fun z => smooth_cf a z)) ?_)
      filter_upwards [hn, (W.cov.ch a).open_source.mem_nhds h2, ((W.cov.ch a).continuousAt h2).eventually_ne h3] with z h4 h5 h6
      simp only [η, if_neg h4, _root_.smul_apply, antiForm_ds B (W.cov.isHol a) h5 h6]

/-! ## 6. The sc-Banach space of the forms -/

/-- The image of an sc-projection is an sc-subspace. -/
theorem _root_.SFT.isScSubspace_of_proj {E : ScBanach} (Q : ScOperator E E) (hQ : ∀ v, Q 0 (Q 0 v) = Q 0 v) :
    E.IsScSubspace (LinearMap.ker ((ContinuousLinearMap.id ℝ (E 0) - Q 0 : E 0 →L[ℝ] E 0) : E 0 →ₗ[ℝ] E 0)) := by
  have hm : ∀ {m} (v : E m), v ∈ E.levelSub (LinearMap.ker ((ContinuousLinearMap.id ℝ (E 0) - Q 0 : E 0 →L[ℝ] E 0) : E 0 →ₗ[ℝ] E 0)) m ↔
      Q m v = v := fun {m} v => by
    rw [ScBanach.mem_levelSub]
    change E.toBase m v - Q 0 (E.toBase m v) = 0 ↔ _
    rw [sub_eq_zero, ← Q.toBase_comm]
    exact ⟨fun h => (E.toBase_injective m h).symm, fun h => by rw [h]⟩
  refine ⟨(ContinuousLinearMap.id ℝ (E 0) - Q 0 : E 0 →L[ℝ] E 0).isClosed_ker, fun m v hv => ?_⟩
  have h1 : v ∈ closure (E.smoothLvl m) := E.dense_smooth m v
  have h2 : Q m v ∈ closure (Q m '' E.smoothLvl m) := image_closure_subset_closure_image (Q m).continuous ⟨v, h1, rfl⟩
  rw [(hm v).1 hv] at h2
  refine closure_mono ?_ h2
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨(hm _).2 (E.toBase_injective m ?_), E.mem_smoothLvl_iff.2 fun j => ?_⟩
  · rw [Q.toBase_comm, Q.toBase_comm, hQ]
  · obtain ⟨w', hw'⟩ := E.mem_smoothLvl_iff.1 hw j
    exact ⟨Q j w', by rw [Q.toBase_comm, hw', Q.toBase_comm]⟩

/-- **The projection onto the tuples of forms.** -/
theorem exists_projOp (hℓ : 2 ≤ ℓ) : ∃ Q : ScOperator (W.free.sp (W.cov.Idx → F) ℓ hℓ) (W.free.sp (W.cov.Idx → F) ℓ hℓ),
    ∀ m v y, W.free.ev _ hℓ m y (Q m v) = res W F y (B.ext y (W.free.ev _ hℓ m y v)) := by
  obtain ⟨T, hT⟩ := exists_opTo (E := W.free.sp (W.cov.Idx → F) ℓ hℓ) (W := W.free) (hℓ := hℓ)
    (fun y => (res W F y ∘L B.ext y) ∘L W.free.ev _ hℓ 0 y) fun m v => by
      simp only [ContinuousLinearMap.comp_apply, ev_toBase]; exact res_mem (B.ext_mem (ev_mem v))
  exact ⟨T, fun m v y => by rw [hT, ContinuousLinearMap.comp_apply, ev_toBase]; rfl⟩

variable (ℓ) in
/-- The projection onto the tuples of forms. -/
def projF (hℓ : 2 ≤ ℓ) : ScOperator (W.free.sp (W.cov.Idx → F) ℓ hℓ) (W.free.sp (W.cov.Idx → F) ℓ hℓ) := (B.exists_projOp hℓ).choose

lemma projF_ev (hℓ : 2 ≤ ℓ) (v : (W.free.sp (W.cov.Idx → F) ℓ hℓ) m) (y : X.S) :
    W.free.ev _ hℓ m y (B.projF ℓ hℓ m v) = res W F y (B.ext y (W.free.ev _ hℓ m y v)) := (B.exists_projOp hℓ).choose_spec m v y

lemma projF_proj (hℓ : 2 ≤ ℓ) (v : (W.free.sp (W.cov.Idx → F) ℓ hℓ) 0) : B.projF ℓ hℓ 0 (B.projF ℓ hℓ 0 v) = B.projF ℓ hℓ 0 v :=
  ev_injective fun y => by
    rw [projF_ev, projF_ev, ext_res (B.ext_mem (ev_mem v)).1 y]

/-- The tuples of forms, the image of the projection. -/
def tups (hℓ : 2 ≤ ℓ) : Submodule ℝ ((W.free.sp (W.cov.Idx → F) ℓ hℓ) 0) :=
  LinearMap.ker ((ContinuousLinearMap.id ℝ _ - B.projF ℓ hℓ 0 :
    (W.free.sp (W.cov.Idx → F) ℓ hℓ) 0 →L[ℝ] (W.free.sp (W.cov.Idx → F) ℓ hℓ) 0) :
      (W.free.sp (W.cov.Idx → F) ℓ hℓ) 0 →ₗ[ℝ] (W.free.sp (W.cov.Idx → F) ℓ hℓ) 0)

theorem isScSubspace_tups (hℓ : 2 ≤ ℓ) : (W.free.sp (W.cov.Idx → F) ℓ hℓ).IsScSubspace (B.tups hℓ) :=
  isScSubspace_of_proj (B.projF ℓ hℓ) (B.projF_proj hℓ)

/-- **The sc-Banach space of the forms of type `(0,1)`** with values in the bundle, of class `H^{ℓ+m}_loc` off the points of `W`
and of class `H^{ℓ+m, w_m(x)}` at the points `x` of `W`, on level `m`. -/
def sp (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : ScBanach :=
  (W.free.sp (W.cov.Idx → F) ℓ hℓ).ofSubspace (B.isScSubspace_tups hℓ)

section Elements

variable {hℓ : 2 ≤ ℓ}

/-- The tuple of an element. -/
def tup (hℓ : 2 ≤ ℓ) (m : ℕ) : (B.sp ℓ hℓ) m →L[ℝ] (W.free.sp (W.cov.Idx → F) ℓ hℓ) m :=
  ((W.free.sp (W.cov.Idx → F) ℓ hℓ).levelSub (B.tups hℓ) m).subtypeL

lemma tup_toBase (v : (B.sp ℓ hℓ) m) : B.tup hℓ 0 ((B.sp ℓ hℓ).toBase m v) =
    (W.free.sp (W.cov.Idx → F) ℓ hℓ).toBase m (B.tup hℓ m v) :=
  (W.free.sp (W.cov.Idx → F) ℓ hℓ).ofSubspaceScale_coe_toBase (B.isScSubspace_tups hℓ).isClosed m v

lemma projF_eq (v : (W.free.sp (W.cov.Idx → F) ℓ hℓ) m) :
    v ∈ (W.free.sp (W.cov.Idx → F) ℓ hℓ).levelSub (B.tups hℓ) m ↔ B.projF ℓ hℓ m v = v := by
  rw [ScBanach.mem_levelSub]
  change (W.free.sp (W.cov.Idx → F) ℓ hℓ).toBase m v - B.projF ℓ hℓ 0 ((W.free.sp (W.cov.Idx → F) ℓ hℓ).toBase m v) = 0 ↔ _
  rw [sub_eq_zero, ← (B.projF ℓ hℓ).toBase_comm]
  exact ⟨fun h => ((W.free.sp (W.cov.Idx → F) ℓ hℓ).toBase_injective m h).symm, fun h => by rw [h]⟩

/-- **The value at `y`** of an element of level `m`: a linear map `T_yS → F`. -/
def ev (hℓ : 2 ≤ ℓ) (m : ℕ) (y : X.S) : (B.sp ℓ hℓ) m →L[ℝ] E2 →L[ℝ] F :=
  (B.ext y ∘L W.free.ev _ hℓ m y) ∘L B.tup hℓ m

lemma ev_eq (v : (B.sp ℓ hℓ) m) (y : X.S) : B.ev hℓ m y v = B.ext y (W.free.ev _ hℓ m y (B.tup hℓ m v)) := rfl

/-- The elements of level `m` are forms of level `m`. -/
theorem ev_mem_forms (v : (B.sp ℓ hℓ) m) : (fun y => B.ev hℓ m y v) ∈ B.forms ℓ m := B.ext_mem (ev_mem (B.tup hℓ m v))

/-- The tuple of an element is the tuple of its form. -/
lemma ev_tup (v : (B.sp ℓ hℓ) m) (y : X.S) : W.free.ev _ hℓ m y (B.tup hℓ m v) = res W F y (B.ev hℓ m y v) := by
  have h1 : B.projF ℓ hℓ m (B.tup hℓ m v) = B.tup hℓ m v := (B.projF_eq _).1 v.2
  conv_lhs => rw [← h1, projF_ev]
  rfl

theorem ev_inj {v w : (B.sp ℓ hℓ) m} (h : ∀ y, B.ev hℓ m y v = B.ev hℓ m y w) : v = w :=
  Subtype.ext (EndSystem.ev_injective fun y => (B.ev_tup v y).trans ((congrArg _ (h y)).trans (B.ev_tup w y).symm))

/-- **Every form of level `m`** is given by an element of level `m`. -/
theorem exists_form (h : ξ ∈ B.forms ℓ m) : ∃ v : (B.sp ℓ hℓ) m, ∀ y, B.ev hℓ m y v = ξ y := by
  obtain ⟨w, hw⟩ := EndSystem.exists_ev (res_mem (hℓ := hℓ) h)
  have h1 : B.projF ℓ hℓ m w = w := EndSystem.ev_injective fun y => by rw [projF_ev, hw, ext_res h.1]
  refine ⟨⟨w, (B.projF_eq w).2 h1⟩, fun y => ?_⟩
  change B.ext y (W.free.ev _ hℓ m y w) = _
  rw [hw, ext_res h.1]

theorem ev_base (v : (B.sp ℓ hℓ) m) (y : X.S) : B.ev hℓ 0 y ((B.sp ℓ hℓ).toBase m v) = B.ev hℓ m y v := by
  rw [ev_eq, ev_eq, tup_toBase, EndSystem.ev_toBase]

/-- **The elements of level `m` are the forms of level `m`.** The right side does not depend on the covering and the partition used
in the construction; by `exists_opForm` the topology does not either. -/
def formEquiv (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (m : ℕ) : (B.sp ℓ hℓ) m ≃ₗ[ℝ] B.forms ℓ m :=
  LinearEquiv.ofBijective
    { toFun := fun v => ⟨fun y => B.ev hℓ m y v, B.ev_mem_forms v⟩
      map_add' := fun v w => Subtype.ext (funext fun y => map_add _ v w)
      map_smul' := fun c v => Subtype.ext (funext fun y => map_smul _ c v) }
    ⟨fun v w hvw => B.ev_inj fun y => congrFun (congrArg Subtype.val hvw) y, fun h => by
      obtain ⟨v, hv⟩ := B.exists_form (hℓ := hℓ) h.2
      exact ⟨v, Subtype.ext (funext hv)⟩⟩

theorem formEquiv_apply (v : (B.sp ℓ hℓ) m) (y : X.S) : (B.formEquiv ℓ hℓ m v : X.S → E2 →L[ℝ] F) y = B.ev hℓ m y v := rfl

/-- **Operators into the space of forms.** Let `c_y`, `y ∈ S`, be continuous linear maps on `E₀` with values in the linear maps
`T_yS → F`, such that for every `v` of level `m` the map `y ↦ c_y v` is a form of level `m`. Then `v ↦ (y ↦ c_y v)` is an
sc-operator. -/
theorem exists_opForm {E : ScBanach} (c : X.S → E 0 →L[ℝ] E2 →L[ℝ] F)
    (h : ∀ m (v : E m), (fun y => c y (E.toBase m v)) ∈ B.forms ℓ m) :
    ∃ T : ScOperator E (B.sp ℓ hℓ), ∀ m v y, B.ev hℓ m y (T m v) = c y (E.toBase m v) := by
  have key : ∀ (a b : E2 →L[ℝ] F), (∀ w i, p1wiCo F i (a w) = p1wiCo F i (b w)) → a = b := fun a b hab => by
    ext1 w
    rw [← p1wiCo_sum (a w), ← p1wiCo_sum (b w)]; simp only [hab]
  let L : E2 × Fin (Module.finrank ℝ F) → (E2 →L[ℝ] F) →L[ℝ] ℝ := fun q => p1wiCo F q.2 ∘L ContinuousLinearMap.apply ℝ F q.1
  obtain ⟨T, hT⟩ := exists_scOperator_of_functionals (E := E) (E' := B.sp ℓ hℓ)
    (Λ := fun q : X.S × E2 × Fin (Module.finrank ℝ F) => L q.2 ∘L B.ev hℓ 0 q.1)
    (fun v hv => B.ev_inj fun y => key _ _ fun w i => (hv (y, w, i)).trans (by simp))
    (fun q => L q.2 ∘L c q.1) fun m v => by
      obtain ⟨w, hw⟩ := B.exists_form (hℓ := hℓ) (h m v)
      exact ⟨w, fun q => congrArg (L q.2) ((B.ev_base w q.1).trans (hw q.1))⟩
  refine ⟨T, fun m v y => ?_⟩
  rw [← ev_base, T.toBase_comm]
  exact key _ _ fun w i => hT _ (y, w, i)

end Elements

/-! ## 7. The Cauchy–Riemann operator -/

/-- **The derivative at a point** is continuous on the space of maps of class `H^k`, `k ≥ 3`. -/
theorem exists_dOp (hℓ' : 3 ≤ ℓ) (hy : y ∉ W.pts) : ∃ L : (W.sp F ℓ (by omega)) 0 →L[ℝ] E2 →L[ℝ] F,
    ∀ h, L h = X.d (fun z => W.ev F (by omega) 0 z h) y := by
  have hℓ : 2 ≤ ℓ := by omega
  have hd : ∀ h : (W.sp F ℓ hℓ) 0, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) (fun z => W.ev F hℓ 0 z h) y := fun h =>
    NodedSurface.mdiff_of_hloc (k := ℓ + 0) hℓ' ((EndSystem.eventually_notMem hy).mono fun z hz =>
      EndSystem.hloc_of_mem (EndSystem.ev_mem h) hz)
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
  have key : ∀ v : E2, ∃ L : (W.sp F ℓ hℓ) 0 →L[ℝ] F, ∀ h, L h = X.d (fun z => W.ev F hℓ 0 z h) y v := fun v => by
    let G : ℕ → (W.sp F ℓ hℓ) 0 →L[ℝ] F := fun n =>
      (n : ℝ) • (W.ev F hℓ 0 (φ.symm (φ y + (n : ℝ)⁻¹ • X.dφ φ y v)) - W.ev F hℓ 0 (φ.symm (φ y)))
    have hG : Tendsto (fun n h => G n h) atTop (𝓝 fun h => X.d (fun z => W.ev F hℓ 0 z h) y v) := tendsto_pi_nhds.2 fun h => by
      have h1 := (hφ.d_vec hφ.1 (hd h)).lim (X.dφ φ y v) (c := fun n : ℕ => (n : ℝ)) (l := atTop) (by
        simpa using tendsto_natCast_atTop_atTop (R := ℝ))
      rw [ContinuousLinearMap.comp_apply, hφ.vec_dφ hφ.1] at h1
      exact h1
    exact ⟨continuousLinearMapOfTendsto G hG, fun h => rfl⟩
  choose L hL using key
  let D : (W.sp F ℓ hℓ) 0 →ₗ[ℝ] E2 →L[ℝ] F :=
    { toFun := fun h => X.d (fun z => W.ev F hℓ 0 z h) y
      map_add' := fun h h' => ContinuousLinearMap.ext fun v => by rw [_root_.add_apply, ← hL, ← hL, ← hL, map_add]
      map_smul' := fun c h => ContinuousLinearMap.ext fun v => by
        rw [RingHom.id_apply, _root_.smul_apply, ← hL, ← hL, map_smul] }
  exact ⟨⟨D, continuous_clm_apply.2 fun v => (L v).continuous.congr fun h => hL v h⟩, fun h => rfl⟩

/-- **The form `½ (P ∇h + K ∇h j)`**, for `y` off the points of `W`. -/
def dbar (h : X.S → F) (y : X.S) : E2 →L[ℝ] F :=
  open Classical in if y ∈ W.pts then 0 else (1 / 2 : ℝ) • (B.P y ∘L X.d h y + B.K y ∘L X.d h y ∘L X.j.J y)

lemma dbar_apply (h : X.S → F) (hy : y ∉ W.pts) (v : E2) :
    B.dbar h y v = (1 / 2 : ℝ) • (B.P y (X.d h y v) + B.K y (X.d h y (X.j.J y v))) := by
  rw [dbar, if_neg hy]; rfl

lemma isForm_dbar (h : X.S → F) : B.IsForm (B.dbar h) :=
  ⟨fun y hy v => by
    rw [dbar_apply B h hy, dbar_apply B h hy, J_J, map_smul, map_add, B.K_P y hy, B.K_K y hy, map_neg, map_neg, ← smul_neg]
    congr 1; abel, fun y hy => by rw [dbar, if_pos hy]⟩

/-- **`h ↦ ½ (P ∇h + K ∇h j)` lowers the order of differentiability by `1` and keeps the weights.** -/
theorem dbar_mem (hℓ : 2 ≤ ℓ) {h : X.S → F} (hh : h ∈ W.maps F (ℓ + 1) (by omega) m) : B.dbar h ∈ B.forms ℓ m := by
  have e : ℓ + 1 + m = ℓ + m + 1 := by omega
  have hk : 2 ≤ ℓ + m := by omega
  have hl : ∀ y ∉ W.pts, SobInvHloc (ℓ + m + 1) h y := fun y hy => e ▸ EndSystem.hloc_of_mem hh hy
  refine ⟨B.isForm_dbar h, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    have hn := EndSystem.eventually_ne_notMem (W := W) x
    obtain ⟨h1, h2⟩ := NodedSurface.end_d hk (hn.mono hl) hφ (e ▸ EndSystem.end_of_mem hh hx hφ)
    obtain ⟨s, hs⟩ := hφ.exists_polar_mem hn
    refine ⟨φ, hφ, ((((B.P_coeff.bdd x hx φ hφ).mul_end h1).add ((B.K_coeff.bdd x hx φ hφ).mul_end h2)).clm
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ F)).congr (s₁ := s) fun p hp => ?_⟩
    rw [dbar_apply B h (hs p hp).2]; rfl
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
    have : Nonempty X.S := ⟨y⟩
    have hn := EndSystem.eventually_notMem hy
    have h1 := NodedSurface.hloc_d hk (hn.mono hl) hφ hφ.1 1
    have h2 := NodedSurface.hloc_d hk (hn.mono hl) hφ hφ.1 Complex.I
    have h3 := sobInvHloc_mul (X := X.conn) (hn.mono fun z hz => B.P_coeff.smooth z hz) h1
    have h4 := sobInvHloc_mul (X := X.conn) (hn.mono fun z hz => B.K_coeff.smooth z hz) h2
    have h5 : SobInvHloc (ℓ + m) (fun z => B.P z (X.d h z (X.vec φ z 1)) + B.K z (X.d h z (X.vec φ z Complex.I))) y :=
      SobInvAt.add h3 h4
    refine ⟨φ, hφ, NodedSurface.hloc_congr (NodedSurface.hloc_clm h5 ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ F)) ?_⟩
    filter_upwards [hn, φ.open_source.mem_nhds hφ.1] with z hz hzs
    rw [dbar_apply B h hz, hφ.J_vec hzs, mul_one]; rfl

/-- **The Cauchy–Riemann operator `h ↦ ½ (P ∇h + K ∇h j)` is an sc-operator** from the maps of class `(ℓ + 1 + m, δ_m)`, with the
constants and the conditions of matching at the pairs, to the forms of class `(ℓ + m, δ_m)`. -/
theorem exists_dbarOp (hℓ : 2 ≤ ℓ) : ∃ T : ScOperator (W.sp F (ℓ + 1) (by omega)) (B.sp ℓ hℓ),
    ∀ m v y, B.ev hℓ m y (T m v) = B.dbar (fun z => W.ev F (by omega) m z v) y := by
  classical
  have key : ∀ y : X.S, ∃ L : (W.sp F (ℓ + 1) (by omega)) 0 →L[ℝ] E2 →L[ℝ] F,
      ∀ h, L h = B.dbar (fun z => W.ev F (by omega) 0 z h) y := fun y => by
    by_cases hy : y ∈ W.pts
    · exact ⟨0, fun h => by rw [dbar, if_pos hy]; rfl⟩
    · obtain ⟨D, hD⟩ := exists_dOp (F := F) (ℓ := ℓ + 1) (by omega) hy
      refine ⟨(1 / 2 : ℝ) • (ContinuousLinearMap.compL ℝ E2 F F (B.P y) ∘L D +
        (ContinuousLinearMap.compL ℝ E2 F F (B.K y) ∘L (ContinuousLinearMap.compL ℝ E2 E2 F).flip (X.j.J y)) ∘L D), fun h => ?_⟩
      rw [dbar, if_neg hy, ← hD h]; rfl
  choose L hL using key
  have hv : ∀ m (v : (W.sp F (ℓ + 1) (by omega)) m) y, L y ((W.sp F (ℓ + 1) (by omega)).toBase m v) =
      B.dbar (fun z => W.ev F (by omega) m z v) y := fun m v y => by
    rw [hL]; simp only [EndSystem.ev_toBase]
  obtain ⟨T, hT⟩ := B.exists_opForm (hℓ := hℓ) L fun m v => by
    simp only [hv]; exact B.dbar_mem hℓ (EndSystem.ev_mem v)
  exact ⟨T, fun m v y => by rw [hT, hv]⟩

/-! ## 8. Terms of order zero, and maps of bundles -/

/-- **Terms of order zero**: `A y : F → Λ^{0,1}(T_yS, V_y)`, smooth off the points of `W`; in polar coordinates `A(∂_s)` is bounded with all
derivatives, and at the points of the pairs, where the maps have constants, it decays faster than all weights of the system. -/
structure IsZeroOrder (A : X.S → F →L[ℝ] E2 →L[ℝ] F) : Prop where
  anti : ∀ y ∉ W.pts, ∀ u v, A y u (X.j.J y v) = -B.K y (A y u v)
  smooth : ∀ y ∉ W.pts, ∃ φ, X.IsHolChart φ y ∧
    ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) ∞ (fun z => ContinuousLinearMap.apply ℝ F (X.vec φ z 1) ∘L A z) z
  bdd : ∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧
    BddEnd (fun p => ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L A (X.polar φ p)) ∧
    (x ∉ W.Γ → ∀ k m, P1WiEnd k (W.w m x) fun p => ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L A (X.polar φ p))

/-- **Terms of order zero are sc-operators**, without loss of derivatives. -/
theorem IsZeroOrder.exists_op {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) :
    ∃ T : ScOperator (W.sp F ℓ hℓ) (B.sp ℓ hℓ), ∀ m v, ∀ y ∉ W.pts, B.ev hℓ m y (T m v) = A y (W.ev F hℓ m y v) := by
  classical
  let c : X.S → (W.sp F ℓ hℓ) 0 →L[ℝ] E2 →L[ℝ] F := fun y => if y ∈ W.pts then 0 else A y ∘L W.ev F hℓ 0 y
  have hc : ∀ m (v : (W.sp F ℓ hℓ) m), ∀ y ∉ W.pts, c y ((W.sp F ℓ hℓ).toBase m v) = A y (W.ev F hℓ m y v) := fun m v y hy => by
    simp only [c, if_neg hy, ContinuousLinearMap.comp_apply, EndSystem.ev_toBase]
  obtain ⟨T, hT⟩ := B.exists_opForm (hℓ := hℓ) c fun m v => by
    have hv := EndSystem.ev_mem v
    refine ⟨⟨fun y hy w => ?_, fun y hy => ?_⟩, fun x hx => ?_, fun y hy => ?_⟩
    · rw [hc m v y hy]; exact hA.anti y hy _ _
    · simp only [c, if_pos hy]; rfl
    · obtain ⟨φ, hφ, h1, h2⟩ := hA.bdd x hx
      obtain ⟨s, hs⟩ := hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
      have h3 := h1.mul_end (EndSystem.end_of_mem hv hx hφ)
      refine ⟨φ, hφ, ?_⟩
      by_cases hΓ : x ∈ W.Γ
      · refine h3.congr (s₁ := s) fun p hp => ?_
        beta_reduce
        rw [hc m v _ (hs p hp).2, (mem_maps.1 hv).2.1 x hΓ, sub_zero]; rfl
      · refine (h3.add ((h2 hΓ (ℓ + m) m).clm (ContinuousLinearMap.apply ℝ F (W.ev F hℓ m x v)))).congr (s₁ := s) fun p hp => ?_
        beta_reduce
        rw [hc m v _ (hs p hp).2, map_sub]
        simp only [ContinuousLinearMap.apply_apply, sub_add_cancel]; rfl
    · obtain ⟨φ, hφ, h1⟩ := hA.smooth y hy
      have : Nonempty X.S := ⟨y⟩
      refine ⟨φ, hφ, NodedSurface.hloc_congr (sobInvHloc_mul (X := X.conn) h1 (EndSystem.hloc_of_mem hv hy)) ?_⟩
      filter_upwards [EndSystem.eventually_notMem hy] with z hz
      rw [hc m v z hz]; rfl
  exact ⟨T, fun m v y hy => by rw [hT, hc m v y hy]⟩

/-- The derivative of a function which is smooth near a point, on a coordinate vector field. -/
lemma smooth_d_vec {f : X.S → ℝ} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f) (hφ : X.IsHolChart φ x) (hys : y ∈ φ.source) (c : ℂ) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun z => X.d f z (X.vec φ z c)) y := by
  have h0 : ContDiffAt ℝ ∞ (fun w => f (φ.symm w)) (φ y) :=
    contMDiffAt_iff_contDiffAt.1 ((hf _).comp (φ y) (hφ.smooth_symm _ (φ.map_source hys)))
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ →L[ℝ] ℝ) ∞ (fun z => fderiv ℝ (fun w => f (φ.symm w)) (φ z)) y :=
    (h0.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp y (hφ.smooth y hys)
  refine (h1.clm_apply (contMDiffAt_const (c := c))).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hys] with z hz
  rw [(hφ.d_vec hz ((hf z).mdifferentiableAt (by simp))).fderiv]; rfl

/-- **The commutator of `dbar` with a function `f`**: `u ↦ ½ (df ⊗ P u + (df ∘ j) ⊗ K u)`. -/
def comm (f : X.S → ℝ) (y : X.S) : F →L[ℝ] E2 →L[ℝ] F :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.smulRightL ℝ E2 F (X.d f y) ∘L B.P y +
    ContinuousLinearMap.smulRightL ℝ E2 F (X.d f y ∘L X.j.J y) ∘L B.K y)

lemma comm_apply (f : X.S → ℝ) (y : X.S) (u : F) (v : E2) :
    B.comm f y u v = (1 / 2 : ℝ) • (X.d f y v • B.P y u + X.d f y (X.j.J y v) • B.K y u) := rfl

/-- **The commutator with a smooth function which is constant near the points of `W`** is a term of order zero. -/
theorem isZeroOrder_comm {f : X.S → ℝ} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f) (hn : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, f y = f x) :
    B.IsZeroOrder (B.comm f) := by
  refine ⟨fun y hy u v => ?_, fun y hy => ?_, fun x hx => ?_⟩
  · rw [comm_apply, comm_apply, J_J, map_smul, map_add, map_smul, map_smul, B.K_P y hy, B.K_K y hy, map_neg, ← smul_neg]
    congr 1
    rw [neg_smul, smul_neg, neg_add, neg_neg, add_comm]
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
    refine ⟨φ, hφ, ?_⟩
    filter_upwards [EndSystem.eventually_notMem hy, φ.open_source.eventually_mem hφ.1] with z hz hzs
    have h1 := ((smooth_d_vec hf hφ hzs 1).smul (B.P_coeff.smooth z hz)).add ((smooth_d_vec hf hφ hzs Complex.I).smul (B.K_coeff.smooth z hz))
    refine ((((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (F →L[ℝ] F)).contDiff.contMDiff.contMDiffAt).comp z h1).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hzs] with w hw
    ext1 u
    change B.comm f w u (X.vec φ w 1) = _
    rw [comm_apply, hφ.J_vec hw, mul_one]; rfl
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (eventually_eventually_nhds.2 (hn x hx))
    have h0 : ∀ p : ℝ × ℝ, s ≤ p.1 → (0 : F →L[ℝ] F) =
        ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L B.comm f (X.polar φ p) := fun p hp => by
      have h1 : f =ᶠ[𝓝 (X.polar φ p)] fun _ => f x := (hs p hp).2
      have h2 : X.d f (X.polar φ p) = 0 := by
        rw [NodedSurface.d, h1.mfderiv_eq]; exact mfderiv_const
      ext1 u
      change _ = B.comm f _ u _
      rw [comm_apply, h2]; simp
    refine ⟨φ, hφ, (BddEnd.const 0).congr h0, fun _ k m => ?_⟩
    have h1 := EndClass.const (F := F →L[ℝ] F) (k := k) (W.w_pos m x).le 0
    rw [EndClass] at h1
    exact h1.congr (s₁ := s) fun p hp => by rw [sub_zero]; exact h0 p hp

/-- **The Leibniz rule.** -/
theorem dbar_smul {f : X.S → ℝ} {h : X.S → F} (hy : y ∉ W.pts) (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) f y)
    (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) h y) : B.dbar (fun z => f z • h z) y = f y • B.dbar h y + B.comm f y (h y) := by
  have h1 : ∀ v, X.d (fun z => f z • h z) y v = f y • X.d h y v + X.d f y v • h y := fun v => by
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
    have h2 := (hφ.d_vec hφ.1 hf).smul (hφ.d_vec hφ.1 hh)
    have h3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) (fun z => f z • h z) y := by
      have h4 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ((fun w => f (φ.symm w) • h (φ.symm w)) ∘ φ) y :=
        h2.differentiableAt.mdifferentiableAt.comp y (hφ.2.2 y hφ.1).1
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [φ.open_source.mem_nhds hφ.1] with z hz
      simp only [comp_apply, φ.left_inv hz]
    have h5 := congrArg (fun T : ℂ →L[ℝ] F => T (X.dφ φ y v)) ((hφ.d_vec hφ.1 h3).unique h2)
    simp only [ContinuousLinearMap.comp_apply, hφ.vec_dφ hφ.1, φ.left_inv hφ.1, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply] at h5
    exact h5
  ext1 v
  rw [_root_.add_apply, _root_.smul_apply, dbar_apply B _ hy, dbar_apply B _ hy, comm_apply, h1, h1]
  simp only [map_add, map_smul, smul_add]
  rw [smul_comm (f y), smul_comm (f y)]
  abel

/-- **Complex linear maps of bundles act on the forms**: if `C` is a coefficient with `C K = K' C`, then `ξ ↦ C ξ` is an sc-operator. For
bundles which depend on a parameter this carries the forms with values in one bundle to the forms with values in another one. -/
theorem exists_mapOp {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] (B' : W.EndBundle F')
    {C : X.S → F →L[ℝ] F'} (hC : W.IsCoeff C) (hK : ∀ y ∉ W.pts, ∀ v, C y (B.K y v) = B'.K y (C y v)) (hℓ : 2 ≤ ℓ) :
    ∃ T : ScOperator (B.sp ℓ hℓ) (B'.sp ℓ hℓ), ∀ m v y, B'.ev hℓ m y (T m v) = C y ∘L B.ev hℓ m y v := by
  obtain ⟨T, hT⟩ := B'.exists_opForm (hℓ := hℓ) (fun y => ContinuousLinearMap.compL ℝ E2 F F' (C y) ∘L B.ev hℓ 0 y) fun m v => by
    have hv := B.ev_mem_forms v
    simp only [ContinuousLinearMap.comp_apply, ev_base]
    refine ⟨⟨fun y hy w => ?_, fun y hy => ?_⟩, fun x hx => ?_, fun y hy => ?_⟩
    · change C y (B.ev hℓ m y v (X.j.J y w)) = -B'.K y (C y (B.ev hℓ m y v w))
      rw [hv.1.anti y hy, map_neg, hK y hy]
    · rw [hv.1.zero y hy, map_zero]
    · obtain ⟨φ, h1, h2⟩ := hv.2.1 x hx
      exact ⟨φ, h1, (hC.bdd x hx φ h1).mul_end h2⟩
    · obtain ⟨φ, h1, h2⟩ := hv.2.2 y hy
      have : Nonempty X.S := ⟨y⟩
      exact ⟨φ, h1, NodedSurface.hloc_congr (sobInvHloc_mul (X := X.conn) (M := C)
        ((EndSystem.eventually_notMem hy).mono fun z hz => hC.smooth z hz) h2) (Eventually.of_forall fun _ => rfl)⟩
  exact ⟨T, fun m v y => by rw [hT, ContinuousLinearMap.comp_apply, ev_base]; rfl⟩

/-- **The complex linear map `½ (P' P - K' K)`** from the bundle `(P, K)` to the bundle `(P', K')`. -/
def link (B' : W.EndBundle F) (y : X.S) : F →L[ℝ] F := (1 / 2 : ℝ) • (B'.P y ∘L B.P y + -(B'.K y ∘L B.K y))

lemma link_apply (B' : W.EndBundle F) (y : X.S) (v : F) :
    B.link B' y v = (1 / 2 : ℝ) • (B'.P y (B.P y v) + -B'.K y (B.K y v)) := rfl

theorem link_coeff (B' : W.EndBundle F) : W.IsCoeff (B.link B') :=
  ((B'.P_coeff.comp B.P_coeff).add ((B'.K_coeff.comp B.K_coeff).clm (-ContinuousLinearMap.id ℝ (F →L[ℝ] F)))).clm
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (F →L[ℝ] F))

theorem link_K (B' : W.EndBundle F) (hy : y ∉ W.pts) (v : F) : B.link B' y (B.K y v) = B'.K y (B.link B' y v) := by
  rw [link_apply, link_apply, B.P_K y hy, B.K_K y hy, map_smul, map_add, map_neg, map_neg, B'.K_P y hy, B'.K_K y hy, neg_neg, neg_neg,
    add_comm]

/-- For `V' = V` the map is the projection, so the identity on the bundle. -/
theorem link_self (hy : y ∉ W.pts) (v : F) : B.link B y v = B.P y v := by
  rw [link_apply, B.P_P y hy, B.K_K y hy, neg_neg, ← two_smul ℝ, smul_smul]; norm_num

/-- **The forms with values in `V` are carried to the forms with values in `V'`** by `½ (P' P - K' K)`. -/
theorem exists_linkOp (B' : W.EndBundle F) (hℓ : 2 ≤ ℓ) :
    ∃ T : ScOperator (B.sp ℓ hℓ) (B'.sp ℓ hℓ), ∀ m v y, B'.ev hℓ m y (T m v) = B.link B' y ∘L B.ev hℓ m y v :=
  B.exists_mapOp B' (B.link_coeff B') (fun _ hy v => B.link_K B' hy v) hℓ

/-! ## 9. Examples of bundles -/

/-- A bundle given by smooth maps `P`, `K` on the whole surface. -/
def ofSmooth {P K : X.S → F →L[ℝ] F} (hP : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) ∞ P) (hK : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) ∞ K)
    (h1 : ∀ y v, P y (P y v) = P y v) (h2 : ∀ y v, K y (K y v) = -P y v) (h3 : ∀ y v, P y (K y v) = K y v)
    (h4 : ∀ y v, K y (P y v) = K y v) : W.EndBundle F :=
  ⟨P, K, fun y _ => h1 y, fun y _ => h2 y, fun y _ => h3 y, fun y _ => h4 y, .of_smooth hP, .of_smooth hK⟩

/-- **The trivial bundle** with a constant complex structure `J₀`; the space of its forms is the space of the forms with values in
`(F, J₀)`, and `dbar h = ½ (∇h + J₀ ∇h j)`. -/
def const (W : EndSystem X) (J₀ : F →L[ℝ] F) (h : ∀ v, J₀ (J₀ v) = -v) : W.EndBundle F :=
  ofSmooth (P := fun _ => ContinuousLinearMap.id ℝ F) (K := fun _ => J₀) contMDiff_const contMDiff_const (fun _ _ => rfl) (fun _ => h)
    (fun _ _ => rfl) fun _ _ => rfl

end EndSystem.EndBundle

end SFT
