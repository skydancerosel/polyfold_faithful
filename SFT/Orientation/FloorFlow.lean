import SFT.Orientation.FloorSections
import SFT.Building.IndexOrbitVar
import GWMemoir.General.OrientationStabilizationSlices

/-!
# The linearized operator on `T(a,u) Y`, for a vector field `Y` of the domain

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Theorem 5.63.

Let `(a, u)` be holomorphic and `Y` a smooth vector field on `S` with `∂̄Y = B`. The variation of the map along the flow of `Y` is `T(a,u) Y`.

* **`cr_tanField`**: the linearized operator on `T(a,u) Y` is `T(a,u) ∘ ∂̄Y`.
* **`varForm_eq_cr`**: with the variation `B` of `j` and `∂̄Y = ½ i B` the form of `B` is the operator applied to `T(a,u) Y`.
* `read_factor`: if `Y` vanishes at `x` and `∂̄Y = 0` near `x`, then in polar coordinates `Y = Re w ∂_s + Im w ∂_t` with a function `w` which is holomorphic in `e^{-2π(s+it)}`.
* **`hasLimits_tanField`**: if `Y` vanishes at the punctures and the nodal points and `∂̄Y = 0` near them, then `T(a,u) Y` has the limits `(A Re w, Im w (Φ ∘ q)')` at the punctures. So it is an element of the
  domain of the operator with asymptotic constants (`exists_reps_map`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open EndSystem.EndBundle

/-! ## 1. A computation in `ℂ` -/

/-- **The variation of the Cauchy–Riemann equation along a vector field.** `V` is a solution of `DV c + K DV (i c) = 0`, `g = DV f`. -/
theorem flow_calc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : ℂ → F} {f : ℂ → ℂ} {K : ℂ → F →L[ℝ] F} {K' : ℂ →L[ℝ] F →L[ℝ] F} {f' : ℂ →L[ℝ] ℂ} {z : ℂ}
    (hV : ContDiffAt ℝ ∞ V z) (hf : HasFDerivAt f f' z) (hK : HasFDerivAt K K' z) (h : ∀ᶠ w in 𝓝 z, ∀ c, fderiv ℝ V w c + K w (fderiv ℝ V w (Complex.I * c)) = 0) (c : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ V w (f w)) z c + K z (fderiv ℝ (fun w => fderiv ℝ V w (f w)) z (Complex.I * c)) + K' (f z) (fderiv ℝ V z (Complex.I * c)) =
      fderiv ℝ V z (f' c + Complex.I * f' (Complex.I * c)) := by
  have h1 : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) z) z := ((hV.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hs : IsSymmSndFDerivAt ℝ V z := hV.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have h2 := h1.clm_apply hf
  rw [h2.fderiv]
  -- the derivative of the equation in the direction `f z`
  have h3 : HasFDerivAt (fun w => fderiv ℝ V w c + K w (fderiv ℝ V w (Complex.I * c))) _ z :=
    (h1.clm_apply (hasFDerivAt_const c z)).add (hK.clm_apply (h1.clm_apply (hasFDerivAt_const (Complex.I * c) z)))
  have h4 : HasFDerivAt (fun w => fderiv ℝ V w c + K w (fderiv ℝ V w (Complex.I * c))) (0 : ℂ →L[ℝ] F) z := (hasFDerivAt_const (0 : F) z).congr_of_eventuallyEq (h.mono fun w hw => hw c)
  have h5 := congrArg (fun T : ℂ →L[ℝ] F => T (f z)) (h3.unique h4)
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, _root_.zero_apply, map_zero, zero_add] at h5 ⊢
  -- `K DV w = DV (i w)`
  have h6 : ∀ w, K z (fderiv ℝ V z w) = fderiv ℝ V z (Complex.I * w) := fun w => by
    have := h.self_of_nhds (-(Complex.I * w))
    rw [show Complex.I * -(Complex.I * w) = w by rw [mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg], map_neg] at this
    exact (neg_add_eq_zero.1 this).symm
  have h7 := hs (f z) c
  have h8 := hs (f z) (Complex.I * c)
  rw [h7, h8] at h5
  rw [map_add, h6, map_add]
  rw [← sub_eq_zero, ← h5]
  abel

/-! ## 2. The operator on `T(a,u) Y` -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q}

theorem holChart_of {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) : HolChart X.j φ := ⟨hφ.smooth, hφ.smooth_symm, fun y hy => (hφ.2.2 y hy).2⟩

variable (W a u) in
/-- **`(a, u)` is holomorphic** off the points with weights, in the ambient space. -/
def IsHolAmb : Prop := ∀ y ∉ W.pts, ∀ v, X.d (ambMap Φ a u) y v + 𝒜.A (Φ (u y)) (X.d (ambMap Φ a u) y (X.j.J y v)) = 0

variable (Φ a u) in
/-- **The variation `T(a,u) Y` of the map.** -/
def tanField (Y : X.S → E2) (y : X.S) : ℝ × (ι → ℝ) := X.d (ambMap Φ a u) y (Y y)

variable {𝒜} (h : W.IsSmoothCylMap J.Jtilde a u) (hJ : IsHolAmb W 𝒜 a u) {Y : X.S → E2} (hY : SmoothVectorField Y)

include 𝒜 h in
theorem smooth_ambMap_near {y : X.S} (hy : y ∉ W.pts) : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (ambMap Φ a u) z :=
  (EndSystem.eventually_notMem hy).mono fun z hz => smooth_ambMap 𝒜 (h.smooth z hz).1 (h.smooth z hz).2

/-- `J̃ T(a,u) = T(a,u) j`. -/
theorem IsHolAmb.d_J (hJ : IsHolAmb W 𝒜 a u) {y : X.S} (hy : y ∉ W.pts) (v : E2) : 𝒜.A (Φ (u y)) (X.d (ambMap Φ a u) y v) = X.d (ambMap Φ a u) y (X.j.J y v) := by
  have h1 := hJ y hy (-X.j.J y v)
  rw [map_neg, map_neg, GWMemoir.General.J_J, neg_neg] at h1
  exact (neg_add_eq_zero.1 h1).symm

include hY in
theorem smooth_dφ_field {φ : OpenPartialHomeomorph X.S ℂ} {x y : X.S} (hφ : X.IsHolChart φ x) (hy : y ∈ φ.source) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun z => X.dφ φ z (Y z)) y :=
  contMDiffAt_readVF (holChart_of hφ) hY hy

include 𝒜 h hY in
theorem smooth_tanField {y : X.S} (hy : y ∉ W.pts) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (tanField Φ a u Y) y := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
  refine (EndSystem.EndBundle.Frame.smooth_d_vec' hφ hφ.1 (smooth_ambMap_near (𝒜 := 𝒜) h hy) (smooth_dφ_field hY hφ hφ.1)).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hφ.1] with z hz
  rw [hφ.vec_dφ hz]; rfl

include h in
theorem aP_tanField {y : X.S} (hy : y ∉ W.pts) : 𝒜.aP (Φ (u y)) (tanField Φ a u Y y) = tanField Φ a u Y y :=
  aP_d_ambMap 𝒜 ((h.smooth y hy).1.mdifferentiableAt (by simp)) ((h.smooth y hy).2.mdifferentiableAt (by simp)) _

include hJ hY in
/-- **The linearized operator on `T(a,u) Y` is `T(a,u) ∘ ∂̄Y`.** -/
theorem cr_tanField {B : X.S → E2 →L[ℝ] E2} (hB : IsDbar X.j Y B) {y : X.S} (hy : y ∉ W.pts) (v : E2) :
    (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (tanField Φ a u Y) y v = X.d (ambMap Φ a u) y (B y v) := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
  have hs := φ.open_source.mem_nhds hφ.1
  have hn := EndSystem.eventually_notMem hy
  have hU := smooth_ambMap_near (𝒜 := 𝒜) h hy
  have hg := smooth_tanField (𝒜 := 𝒜) h hY hy
  have hyy : φ.symm (φ y) = y := φ.left_inv hφ.1
  have hsym : Tendsto φ.symm (𝓝 (φ y)) (𝓝 y) := by
    have := φ.continuousAt_symm (φ.map_source hφ.1); rwa [ContinuousAt, hyy] at this
  let V : ℂ → ℝ × (ι → ℝ) := fun z => ambMap Φ a u (φ.symm z)
  let f : ℂ → ℂ := fun z => X.dφ φ (φ.symm z) (Y (φ.symm z))
  let K : ℂ → ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) := fun z => 𝒜.A (Φ (u (φ.symm z)))
  have hV : ContDiffAt ℝ ∞ V (φ y) := contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (φ y) (g := ambMap Φ a u) (by rw [hyy]; exact hU.self_of_nhds) (hφ.smooth_symm _ (φ.map_source hφ.1)))
  have eV : ∀ᶠ z in 𝓝 (φ y), ∀ c, fderiv ℝ V z c = X.d (ambMap Φ a u) (φ.symm z) (X.vec φ (φ.symm z) c) := by
    filter_upwards [hsym.eventually hU, φ.open_target.mem_nhds (φ.map_source hφ.1)] with z hz hz' c
    have h1 := hφ.d_vec (φ.map_target hz') (hz.mdifferentiableAt (by simp))
    rw [φ.right_inv hz'] at h1
    exact congrArg (fun T : ℂ →L[ℝ] ℝ × (ι → ℝ) => T c) h1.fderiv
  have ef : HasFDerivAt f ((X.d (fun z => X.dφ φ z (Y z)) y).comp (X.vec φ y)) (φ y) := hφ.d_vec hφ.1 ((smooth_dφ_field hY hφ hφ.1).mdifferentiableAt (by simp))
  have eK : HasFDerivAt K ((fderiv ℝ 𝒜.A (Φ (u y)) ∘L .snd ℝ ℝ (ι → ℝ)) ∘L ((X.d (ambMap Φ a u) y).comp (X.vec φ y))) (φ y) := by
    have e1 := hφ.d_vec hφ.1 (hU.self_of_nhds.mdifferentiableAt (by simp))
    have e3 : HasFDerivAt 𝒜.A (fderiv ℝ 𝒜.A (Φ (u y))) ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)) (ambMap Φ a u (φ.symm (φ y)))) := by rw [hyy]; exact 𝒜.hasFDerivAt_A _
    exact e3.comp (φ y) ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).hasFDerivAt.comp (φ y) e1)
  have eq : ∀ᶠ w in 𝓝 (φ y), ∀ c, fderiv ℝ V w c + K w (fderiv ℝ V w (Complex.I * c)) = 0 := by
    filter_upwards [eV, hsym.eventually hn, φ.open_target.mem_nhds (φ.map_source hφ.1)] with z e1 e2 e3 c
    rw [e1, e1, ← hφ.J_vec (φ.map_target e3)]
    exact hJ _ e2 _
  have key := flow_calc hV ef eK eq (X.dφ φ y v)
  -- the derivative of the section
  have eg : (fun w => fderiv ℝ V w (f w)) =ᶠ[𝓝 (φ y)] fun w => tanField Φ a u Y (φ.symm w) := by
    filter_upwards [eV, φ.open_target.mem_nhds (φ.map_source hφ.1)] with z e1 e3
    rw [e1]
    simp only [f]
    rw [hφ.vec_dφ (φ.map_target e3)]; rfl
  have dg := (hφ.d_vec hφ.1 (hg.mdifferentiableAt (by simp))).fderiv
  rw [eg.fderiv_eq, dg] at key
  have k1 : ∀ c, fderiv ℝ V (φ y) c = X.d (ambMap Φ a u) y (X.vec φ y c) := fun c => by
    have := eV.self_of_nhds c; rwa [hyy] at this
  simp only [k1, ContinuousLinearMap.comp_apply] at key
  rw [← hφ.dφ_J, hφ.vec_dφ hφ.1, hφ.vec_dφ hφ.1] at key
  have hD : X.d (fun z => X.dφ φ z (Y z)) y v + Complex.I * X.d (fun z => X.dφ φ z (Y z)) y (X.j.J y v) = 2 * X.dφ φ y (B y v) := (hB φ (holChart_of hφ) y hφ.1 v).symm
  rw [hD, show (2 : ℂ) * X.dφ φ y (B y v) = (2 : ℝ) • X.dφ φ y (B y v) by rw [Complex.real_smul]; push_cast; ring, map_smul, map_smul, hφ.vec_dφ hφ.1] at key
  have k2 : f (φ y) = X.dφ φ y (Y y) := by simp only [f]; rw [hyy]
  have k3 : K (φ y) = 𝒜.A (Φ (u y)) := by simp only [K]; rw [hyy]
  rw [k2, k3, hφ.vec_dφ hφ.1] at key
  rw [cr_eq_of_holomorphic 𝒜 h hy (hg.mdifferentiableAt (by simp)) (hn.mono fun z hz => aP_tanField h hz) (hJ y hy), linExpr, 𝒜.dA_apply]
  change (1 / 2 : ℝ) • 𝒜.aP (Φ (u y)) (_ + _ + fderiv ℝ 𝒜.A (Φ (u y)) (X.d (ambMap Φ a u) y (Y y)).2 _) = _
  refine (congrArg (fun w => (1 / 2 : ℝ) • 𝒜.aP (Φ (u y)) w) key).trans ?_
  rw [map_smul, aP_d_ambMap 𝒜 ((h.smooth y hy).1.mdifferentiableAt (by simp)) ((h.smooth y hy).2.mdifferentiableAt (by simp)), smul_smul]
  norm_num

include hJ hY in
/-- **The form of the variation `B` of `j`** is the linearized operator applied to `T(a,u) Y`, if `∂̄Y = ½ i B`. -/
theorem varForm_eq_cr {B : Omega01 X.j} (hB : IsDbar X.j Y ((Complex.I / 2) • B).val) (hB0 : ∀ y ∈ W.pts, B.val y = 0) (y : X.S) : varForm 𝒜 a u B.val y = (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (tanField Φ a u Y) y := by
  by_cases hy : y ∈ W.pts
  · rw [cr_pt _ _ hy, varForm_zero 𝒜 a u (hB0 y hy)]
  have hd : ∀ v, 𝒜.aK (Φ (u y)) (X.d (ambMap Φ a u) y v) = X.d (ambMap Φ a u) y (X.j.J y v) := fun v => by
    rw [𝒜.aK_of (aP_d_ambMap 𝒜 ((h.smooth y hy).1.mdifferentiableAt (by simp)) ((h.smooth y hy).2.mdifferentiableAt (by simp)) v), hJ.d_J hy]
  ext1 v
  rw [cr_tanField h hJ hY hB hy, varForm_of_hol 𝒜 a u (B.anti y) (fun v => (hd v).symm), Omega01.smul_apply]
  change (1 / 2 : ℝ) • 𝒜.aK (Φ (u y)) (X.d (ambMap Φ a u) y (B.val y v)) = _
  rw [hd, ← map_smul]
  refine congrArg _ ?_
  simp

/-! ## 3. The limits of `T(a,u) Y` -/

/-- **The coordinate of a holomorphic vector field at a zero**: `Y = w · ∂_s` for `z = e^{-2π(s+it)}`, with a holomorphic function `w` of `z`. -/
theorem read_factor {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) (hY : SmoothVectorField Y) {B : X.S → E2 →L[ℝ] E2} (hB : IsDbar X.j Y B) (hB0 : ∀ᶠ y in 𝓝 x, B y = 0) (h0 : Y x = 0) :
    ∃ w : ℂ → ℂ, (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ w z) ∧ ∀ᶠ z in 𝓝 0, X.dφ φ (φ.symm z) (Y (φ.symm z)) = -2 * Real.pi * z * w z := by
  let f : ℂ → ℂ := fun z => X.dφ φ (φ.symm z) (Y (φ.symm z))
  have hx0 : φ.symm 0 = x := by rw [← hφ.2.1, φ.left_inv hφ.1]
  have h0t : (0 : ℂ) ∈ φ.target := hφ.2.1 ▸ φ.map_source hφ.1
  have hsym : Tendsto φ.symm (𝓝 0) (𝓝 x) := by
    have := φ.continuousAt_symm h0t; rwa [ContinuousAt, hx0] at this
  have hd : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ f z := by
    filter_upwards [φ.open_target.mem_nhds h0t, hsym.eventually hB0] with z hz hz0
    have hs := φ.map_target hz
    have h1 := hφ.d_vec hs ((smooth_dφ_field hY hφ hs).mdifferentiableAt (by simp))
    rw [φ.right_inv hz] at h1
    set T : ℂ →L[ℝ] ℂ := (X.d (fun z => X.dφ φ z (Y z)) (φ.symm z)).comp (X.vec φ (φ.symm z)) with hT
    have h2 : ∀ c, T c + Complex.I * T (Complex.I * c) = 0 := fun c => by
      have h3 := hB φ (holChart_of hφ) (φ.symm z) hs (X.vec φ (φ.symm z) c)
      rw [hz0, _root_.zero_apply, map_zero, mul_zero, hφ.J_vec hs] at h3
      exact h3.symm
    have h4 : ∀ c, T (Complex.I * c) = Complex.I * T c := fun c => by
      linear_combination -Complex.I * h2 c + T (Complex.I * c) * Complex.I_mul_I
    have h5 : ∀ c, T c = T 1 * c := fun c => by
      have e : c = c.re • (1 : ℂ) + c.im • (Complex.I * 1) := by rw [Complex.real_smul, Complex.real_smul, mul_one, mul_one, mul_comm (c.im : ℂ), mul_comm Complex.I]; exact (Complex.re_add_im c).symm
      conv_lhs => rw [e]
      conv_rhs => rw [e]
      rw [map_add, map_smul, map_smul, h4, Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul]
      ring
    have h6 : HasDerivAt f (T 1) z := by
      rw [hasDerivAt_iff_hasFDerivAt]
      refine hasFDerivAt_of_restrictScalars ℝ h1 (ContinuousLinearMap.ext fun c => ?_)
      change c • T 1 = T c
      rw [h5 c, smul_eq_mul, mul_comm]
    exact h6.differentiableAt
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hd
  have h1 : DifferentiableOn ℂ (dslope f 0) (ball 0 r) := (Complex.differentiableOn_dslope (ball_mem_nhds 0 hr)).2 fun z hz => (hb z hz).differentiableWithinAt
  refine ⟨fun z => -(1 / (2 * Real.pi) : ℂ) * dslope f 0 z, ?_, Eventually.of_forall fun z => ?_⟩
  · filter_upwards [ball_mem_nhds 0 hr] with z hz
    exact ((contDiffAt_const (c := -(1 / (2 * Real.pi) : ℂ))).mul (h1.analyticAt (isOpen_ball.mem_nhds hz)).contDiffAt).restrict_scalars ℝ
  · have f0 : f 0 = 0 := by simp only [f]; rw [hx0, h0, map_zero]
    have h2 : (z - 0) • dslope f 0 z = f z - f 0 := sub_smul_dslope f 0 z
    rw [sub_zero, f0, sub_zero, smul_eq_mul] at h2
    change f z = _
    rw [← h2]
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp

/-- A function which is smooth near `0`, in polar coordinates, tends to its value at `0`. -/
theorem asy_of_germ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {w : ℂ → F} (hw : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ w z) {d : ℕ → ℝ} (h0 : ∀ m, 0 < d m) (h1 : ∀ m, d m < 2 * Real.pi) :
    Asy d (fun p => w (expPolar p)) fun _ => w 0 := by
  refine ⟨bddEnd_polar hw, .const _, fun k m => P1WiEnd.mono (Nat.le_add_right k 2) (end_of_coords (h0 m).le fun L => ?_)⟩
  obtain ⟨b, r, hb, -, he⟩ := exists_smooth_germ hw
  obtain ⟨s₁, hs₁⟩ := eventually_polar he
  refine (end_of_smooth (by omega) (h0 m).le (h1 m) (g := fun q : ℝ × ℂ => L (b q.2 - b 0)) (L.contDiff.comp ((hb.comp contDiff_snd).sub contDiff_const)) (fun _ _ => rfl) fun _ => by rw [sub_self, map_zero]).congr (s₁ := s₁) fun p hp => ?_
  have e1 : b (expPolar p) = w (expPolar p) := hs₁ p hp
  rw [e1, he.self_of_nhds]

include 𝒜 h hY in
/-- **The limit of `T(a,u) Y` at a point with weights**: `Y` is zero there, and holomorphic near this point. -/
theorem end_tanField {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q : ℝ → Q} (h1 : CylEndAt W J.Jtilde a u x φ A c q) {B : X.S → E2 →L[ℝ] E2} (hB : IsDbar X.j Y B) (hB0 : ∀ᶠ y in 𝓝 x, B y = 0) (h0 : Y x = 0) :
    ∃ w : ℂ, ∀ k m, P1WiEnd k (W.w m x) fun p => tanField Φ a u Y (X.polar φ p) - (A * w.re, w.im • deriv (fun t => Φ (q t)) p.2) := by
  obtain ⟨w, hw, hf⟩ := read_factor h1.hol hY hB hB0 h0
  refine ⟨w 0, fun k m => ?_⟩
  have hl := h1.smooth_loop 𝒜
  have hl' : ContDiff ℝ ∞ (deriv fun t => Φ (q t)) := (contDiff_infty_iff_deriv.1 hl).2
  obtain ⟨a1, a2⟩ := h1.asy_deriv 𝒜 (h.eventually x).1 (h.eventually x).2
  have a3 := asy_of_germ hw (d := fun m => W.w m x) (fun m => W.w_pos m x) fun m => W.lt m x
  let G : ℂ × (ℝ × (ι → ℝ)) × (ℝ × (ι → ℝ)) → ℝ × (ι → ℝ) := fun v => v.1.re • v.2.1 + v.1.im • v.2.2
  have hG : ContDiff ℝ ∞ G := ((Complex.reCLM.contDiff.comp contDiff_fst).smul (contDiff_fst.comp contDiff_snd)).add ((Complex.imCLM.contDiff.comp contDiff_fst).smul (contDiff_snd.comp contDiff_snd))
  have key := (a3.prodMk (a1.prodMk a2)).comp_loop (w := fun t => (w 0, (((A, 0) : ℝ × (ι → ℝ)), ((0 : ℝ), deriv (fun t => Φ (q t)) t))))
    (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk hl'))) (fun t => by have := h1.per_deriv (Φ := Φ) t; rw [this]) hG
  obtain ⟨s₁, hs₁⟩ := eventually_polar hf
  obtain ⟨s₂, hs₂⟩ := h1.hol.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
  refine (key.cls k m).congr (s₁ := max s₁ s₂) fun p hp => ?_
  obtain ⟨b1, -⟩ := hs₂ p ((le_max_right _ _).trans hp)
  have b2 := hs₁ p ((le_max_left _ _).trans hp)
  have b3 : X.polar φ p ∈ φ.source := φ.map_target b1
  have b4 : φ (X.polar φ p) = expPolar p := φ.right_inv b1
  have b5 : Y (X.polar φ p) = (w (expPolar p)).re • X.ds φ (X.polar φ p) + (w (expPolar p)).im • X.j.J (X.polar φ p) (X.ds φ (X.polar φ p)) := by
    rw [← h1.hol.vec_dφ b3 (Y (X.polar φ p)), NodedSurface.ds, h1.hol.J_vec b3, ← map_smul, ← map_smul, ← map_add, b4]
    refine congrArg _ (b2.trans ?_)
    rw [Complex.real_smul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im (w (expPolar p))]
    ring
  rw [tanField, b5, map_add, map_smul, map_smul]
  refine congrArg₂ _ rfl ?_
  simp only [G]
  refine Prod.ext ?_ ?_
  · change (w 0).re * A + (w 0).im * 0 = A * (w 0).re; ring
  · change (w 0).re • (0 : ι → ℝ) + _ = _; rw [smul_zero, zero_add]; rfl

include h hY in
/-- **`T(a,u) Y` has limits** in the sense of `HasLimits`, if `Y` is zero at the points with weights and holomorphic near these points. -/
theorem hasLimits_tanField (D : PunctChoice W J a u) {B : X.S → E2 →L[ℝ] E2} (hB : IsDbar X.j Y B) (hB0 : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, B y = 0) (h0 : ∀ x ∈ W.pts, Y x = 0) :
    ∃ c : W.Γ → ℝ × ℝ, HasLimits 𝒜 D c (tanField Φ a u Y) := by
  choose w hw using fun x : W.Γ => end_tanField (𝒜 := 𝒜) h hY (D x).end_ hB (hB0 x (Or.inl x.2)) (h0 x (Or.inl x.2))
  have h2 : ∀ x ∈ W.pts, tanField Φ a u Y x = 0 := fun x hx => by rw [tanField, h0 x hx, map_zero]
  refine ⟨fun x => ((D x).A * (w x).re, (w x).im), ⟨fun y hy => smooth_tanField (𝒜 := 𝒜) h hY hy, fun y hy => aP_tanField h hy, hw, fun x hx hΓ => ?_, fun x y hxy => ?_⟩⟩
  · obtain ⟨φ, c, h1⟩ := h.node x hx hΓ
    obtain ⟨w', hw'⟩ := end_tanField (𝒜 := 𝒜) h hY h1 hB (hB0 x hx) (h0 x hx)
    refine ⟨φ, h1.hol, fun k m => (hw' k m).congr (s₁ := 0) fun p _ => ?_⟩
    have h3 : deriv (fun _ : ℝ => Φ (u x)) p.2 = 0 := deriv_const _ _
    rw [h2 x hx, h3, zero_mul, smul_zero]; rfl
  · rw [h2 x (EndSystem.mem_pts_left W hxy), h2 y (EndSystem.mem_pts_right W hxy)]

end SFT
