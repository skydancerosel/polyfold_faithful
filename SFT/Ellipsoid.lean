import SFT.StableHamiltonianExamples
import SFT.ReebFlow
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The ellipsoid: a contact form on `S³`

An example of Definition 18.1 and Remark 18.2 of Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, on a
closed manifold.  On `S³ ⊂ ℂ² = ℝ⁴` with coordinates `z₁ = x₀ + i x₁`, `z₂ = x₂ + i x₃` and for a number `b ≥ 1` let

  `λ = (x₀ dx₁ - x₁ dx₀ + x₂ dx₃ - x₃ dx₂) / (|z₁|² + b |z₂|²)`.

This is the form of the boundary of an ellipsoid.  Its Reeb vector field is `R(z₁, z₂) = (i z₁, i b z₂)`.

## Main definitions and results

* `S3`: the unit sphere of `ℝ⁴`; `inc q`: the tangent map of the inclusion, `inc_injective`, `exists_inc`.
* `isSmoothField_of_inc`: a vector field on `S³` is smooth if it is smooth as a map to `ℝ⁴`.
* `ellForm b`: the form `λ`; **`isContactForm_ell`**: it is a contact form; `ellSH hb`: the structure `(λ, dλ)`.
* `inc_reeb`: the Reeb vector field.
* `ellCJ hb`: the compatible `J`, multiplication by `i` on `ξ = TS³ ∩ i TS³`.

The periodic orbits are studied in `SFT.EllipsoidOrbits`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology Module Metric
open scoped Manifold RealInnerProductSpace
open Polyfold Polyfold.ManifoldForm

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

namespace SFT

/-! ### `ℝ⁴` -/

/-- `ℝ⁴`. -/
abbrev R4 : Type := EuclideanSpace ℝ (Fin (3 + 1))

/-- `ℝ³`. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere `S³ ⊂ ℝ⁴`. -/
abbrev S3 : Type := sphere (0 : R4) 1

instance : IsManifold 𝓘(ℝ, R3) ∞ S3 := IsManifold.of_le (n := (⊤ : WithTop ℕ∞)) le_top

instance factR4 : Fact (finrank ℝ R4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

namespace Ellipsoid

/-- The coordinate `x_i`. -/
def co (i : Fin (3 + 1)) : R4 →L[ℝ] ℝ := EuclideanSpace.proj i

theorem co_apply (i : Fin (3 + 1)) (x : R4) : co i x = x i := rfl

/-- The linear map with components `l₀, …, l₃`. -/
def mk4 (l₀ l₁ l₂ l₃ : R4 →L[ℝ] ℝ) : R4 →L[ℝ] R4 :=
  ((EuclideanSpace.equiv (Fin (3 + 1)) ℝ).symm : (Fin (3 + 1) → ℝ) →L[ℝ] R4).comp
    (ContinuousLinearMap.pi ![l₀, l₁, l₂, l₃])

section Mk

variable (l₀ l₁ l₂ l₃ : R4 →L[ℝ] ℝ) (x : R4)

@[simp] theorem mk4_0 : mk4 l₀ l₁ l₂ l₃ x 0 = l₀ x := rfl
@[simp] theorem mk4_1 : mk4 l₀ l₁ l₂ l₃ x 1 = l₁ x := rfl
@[simp] theorem mk4_2 : mk4 l₀ l₁ l₂ l₃ x 2 = l₂ x := rfl
@[simp] theorem mk4_3 : mk4 l₀ l₁ l₂ l₃ x 3 = l₃ x := rfl

end Mk

theorem ext4 {x y : R4} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) : x = y := by
  ext i; fin_cases i
  exacts [h0, h1, h2, h3]

theorem inner4 (x y : R4) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- The vector `R̂(x) = (i z₁, i b z₂)`. -/
def Rv (b : ℝ) : R4 →L[ℝ] R4 := mk4 (-co 1) (co 0) (-(b • co 3)) (b • co 2)

/-- The vector `f(x) = (-z̄₂, z̄₁)`, orthogonal to `x` and `i x`. -/
def Fv : R4 →L[ℝ] R4 := mk4 (-co 2) (co 3) (co 0) (-co 1)

/-- The vector `i f(x)`. -/
def Gv : R4 →L[ℝ] R4 := mk4 (-co 3) (-co 2) (co 1) (co 0)

/-- Multiplication by `i`. -/
def Iv : R4 →L[ℝ] R4 := mk4 (-co 1) (co 0) (-co 3) (co 2)

theorem inner_Rv (b : ℝ) (x : R4) : ⟪x, Rv b x⟫ = 0 := by
  rw [inner4]; simp [Rv, co_apply]; ring

theorem inner_Fv (x : R4) : ⟪x, Fv x⟫ = 0 := by
  rw [inner4]; simp [Fv, co_apply]; ring

theorem inner_Gv (x : R4) : ⟪x, Gv x⟫ = 0 := by
  rw [inner4]; simp [Gv, co_apply]; ring

/-! ### The inclusion `S³ → ℝ⁴` -/

/-- The inclusion. -/
def incl (q : S3) : R4 := q

theorem contMDiff_incl : ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, R4) ∞ incl := contMDiff_coe_sphere

/-- **The tangent map of the inclusion**, with plain types. -/
def inc (q : S3) : R3 →L[ℝ] R4 := mfderiv 𝓘(ℝ, R3) 𝓘(ℝ, R4) incl q

theorem hasMFDerivAt_incl (q : S3) : HasMFDerivAt 𝓘(ℝ, R3) 𝓘(ℝ, R4) incl q (inc q) :=
  ((contMDiff_incl q).mdifferentiableAt (by simp)).hasMFDerivAt

theorem inc_injective (q : S3) : Injective (inc q) := injective_mvfderiv_subtypeVal_sphere (E := R4) (n := 3) q

theorem sq_sum (q : S3) : incl q 0 ^ 2 + incl q 1 ^ 2 + incl q 2 ^ 2 + incl q 3 ^ 2 = 1 := by
  have h1 : ‖incl q‖ = 1 := norm_eq_of_mem_sphere q
  have h2 := real_inner_self_eq_norm_sq (incl q)
  rw [h1, inner4] at h2; linarith

theorem range_inc (q : S3) : LinearMap.range (inc q).toLinearMap = (Submodule.span ℝ {incl q})ᗮ :=
  range_mvfderiv_subtypeVal (E := R4) (n := 3) q

theorem inner_inc (q : S3) (v : R3) : ⟪incl q, inc q v⟫ = 0 := by
  have h : inc q v ∈ LinearMap.range (inc q).toLinearMap := ⟨v, rfl⟩
  rw [range_inc] at h
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h

theorem exists_inc {q : S3} {w : R4} (h : ⟪incl q, w⟫ = 0) : ∃ v, inc q v = w := by
  have h : w ∈ LinearMap.range (inc q).toLinearMap := by
    rw [range_inc]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 h
  exact h

/-- The tangent vector of `S³` at `q` given by the vector `w` of `ℝ⁴`. -/
def lift (q : S3) (w : R4) (h : ⟪incl q, w⟫ = 0) : R3 := (exists_inc h).choose

theorem inc_lift (q : S3) (w : R4) (h : ⟪incl q, w⟫ = 0) : inc q (lift q w h) = w := (exists_inc h).choose_spec

/-- **A vector field on `S³` is smooth if it is smooth as a map to `ℝ⁴`.** -/
theorem isSmoothField_of_inc {X : VField R3 S3} {w : R4 → R4} (hw : ContDiff ℝ ∞ w)
    (hX : ∀ q, inc q (X q) = w (incl q)) : IsSmoothField X := fun q y hy => by
  set χ := extChartAt 𝓘(ℝ, R3) q
  let j : R3 → R4 := fun z => incl (χ.symm z)
  have hj : ∀ z ∈ χ.target, ContDiffAt ℝ ∞ j z := fun z hz =>
    (ContMDiffAt.comp z (contMDiff_incl _) ((contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hz))).contDiffAt
  have hD : ∀ z ∈ χ.target, fderiv ℝ j z = (inc (χ.symm z)).comp (frameAt q (χ.symm z)) ∧
      Injective (fderiv ℝ j z) ∧ fderiv ℝ j z (fieldChart X q z) = w (j z) := fun z hz => by
    have hp : χ.symm z ∈ (chartAt R3 q).source := by
      rw [← extChartAt_source 𝓘(ℝ, R3)]; exact χ.map_target hz
    have h1 := hasMFDerivAt_chart_symm (E := R3) hp
    rw [show extChartAt 𝓘(ℝ, R3) q (χ.symm z) = z from χ.right_inv hz] at h1
    have h2 : HasMFDerivAt 𝓘(ℝ, R3) 𝓘(ℝ, R4) j z ((inc (χ.symm z)).comp (frameAt q (χ.symm z)) : R3 →L[ℝ] R4) :=
      HasMFDerivAt.comp z (hasMFDerivAt_incl _) h1
    have h3 : HasFDerivAt j ((inc (χ.symm z)).comp (frameAt q (χ.symm z)) : R3 →L[ℝ] R4) z :=
      hasMFDerivAt_iff_hasFDerivAt.1 h2
    refine ⟨h3.fderiv, ?_, ?_⟩
    · rw [h3.fderiv]
      exact (inc_injective _).comp (LeftInverse.injective (g := coframeAt q (χ.symm z)) (coframeAt_frameAt hp))
    · rw [h3.fderiv]
      change inc _ (frameAt q _ (coframeAt q _ (X (χ.symm z)))) = _
      rw [frameAt_coframeAt hp, hX]
  -- the left inverse `(D* D)⁻¹ D*`
  let T : R3 → R3 →L[ℝ] R3 := fun z => (ContinuousLinearMap.adjoint (fderiv ℝ j z)).comp (fderiv ℝ j z)
  have hT : ∀ z ∈ χ.target, (T z).IsInvertible := fun z hz => by
    have hi : Injective (T z) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h1 : ⟪fderiv ℝ j z v, fderiv ℝ j z v⟫ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        change ⟪T z v, v⟫ = 0
        rw [hv, inner_zero_left]
      exact (injective_iff_map_eq_zero _).1 (hD z hz).2.1 v (inner_self_eq_zero.1 h1)
    exact ⟨(LinearEquiv.ofInjectiveEndo (T z).toLinearMap hi).toContinuousLinearEquiv, by ext; rfl⟩
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ j) y := (hj y hy).fderiv_right (by simp)
  have hda : ContDiffAt ℝ ∞ (fun z => ContinuousLinearMap.adjoint (fderiv ℝ j z)) y :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := R3) (F := R4)).toContinuousLinearEquiv.contDiff.contDiffAt.comp y hd
  have hs : ContDiffAt ℝ ∞ (fun z => (T z).inverse (ContinuousLinearMap.adjoint (fderiv ℝ j z) (w (j z)))) y :=
    ((hT y hy).contDiffAt_map_inverse.comp y (hda.clm_comp hd)).clm_apply
      (hda.clm_apply (hw.contDiffAt.comp y (hj y hy)))
  refine (hs.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, R3)) q).mem_nhds hy] with z hz
  rw [← (hD z hz).2.2]
  exact ((hT z hz).inverse_apply_eq.2 rfl).symm

/-! ### The form -/

/-- `σ_x(v) = x₀ v₁ - x₁ v₀ + x₂ v₃ - x₃ v₂`. -/
def sig (x v : R4) : ℝ := x 0 * v 1 - x 1 * v 0 + x 2 * v 3 - x 3 * v 2

/-- `σ` as a form. -/
def sigForm : Form R4 R4 1 := affineForm 0 ((2 : ℝ) • (wedge (co 0) (co 1) + wedge (co 2) (co 3)))

theorem sigForm_apply (x v : R4) : sigForm x ![v] = sig x v := by
  rw [sigForm, affineForm_apply]
  change (0 : ℝ) + 2⁻¹ * ((2 : ℝ) * (wedge (co 0) (co 1) ![x, v] + wedge (co 2) (co 3) ![x, v])) = _
  rw [wedge_apply, wedge_apply]; simp only [co_apply, sig]; ring

/-- The function `1 / (1 + (b - 1) |z₂|²)`; on `S³` it is `1 / (|z₁|² + b |z₂|²)`. -/
def gf (b : ℝ) (x : R4) : ℝ := (1 + (b - 1) * (x 2 ^ 2 + x 3 ^ 2))⁻¹

variable {b : ℝ}

theorem den_pos (hb : 1 ≤ b) (x : R4) : 0 < 1 + (b - 1) * (x 2 ^ 2 + x 3 ^ 2) := by
  have := mul_nonneg (sub_nonneg.2 hb) (by positivity : 0 ≤ x 2 ^ 2 + x 3 ^ 2)
  linarith

theorem gf_pos (hb : 1 ≤ b) (x : R4) : 0 < gf b x := inv_pos.2 (den_pos hb x)

theorem contDiff_co (i : Fin (3 + 1)) : ContDiff ℝ ∞ fun x : R4 => x i := (co i).contDiff

theorem contDiff_gf (hb : 1 ≤ b) : ContDiff ℝ ∞ (gf b) :=
  (contDiff_const.add (contDiff_const.mul (((contDiff_co 2).pow 2).add ((contDiff_co 3).pow 2)))).inv
    fun x => (den_pos hb x).ne'

theorem fderiv_gf (hb : 1 ≤ b) (x v : R4) :
    fderiv ℝ (gf b) x v = -(gf b x ^ 2 * ((b - 1) * (2 * (x 2 * v 2 + x 3 * v 3)))) := by
  have h2 : HasFDerivAt (fun x : R4 => x 2) (co 2) x := (co 2).hasFDerivAt
  have h3 : HasFDerivAt (fun x : R4 => x 3) (co 3) x := (co 3).hasFDerivAt
  have h4 : HasFDerivAt (fun x : R4 => 1 + (b - 1) * (x 2 ^ 2 + x 3 ^ 2)) _ x :=
    (((h2.pow 2).add (h3.pow 2)).const_mul (b - 1)).const_add 1
  have h : HasFDerivAt (gf b) _ x := (hasDerivAt_inv (den_pos hb x).ne').comp_hasFDerivAt x h4
  refine (congrArg (fun L : R4 →L[ℝ] ℝ => L v) h.fderiv).trans ?_
  simp [co_apply, gf]
  ring

/-- The form `λ` on `ℝ⁴`. -/
def ambForm (b : ℝ) : ManifoldForm 𝓘(ℝ, R4) R4 1 := smulFun (gf b) sigForm

theorem ambForm_apply (x v : R4) : ambForm b x ![v] = gf b x * sig x v := by
  rw [← sigForm_apply]; rfl

theorem isSmooth_ambForm (hb : 1 ≤ b) : ContMDiffForm 𝓘(ℝ, R4) ∞ (ambForm b) :=
  ContMDiffForm.smulFun le_rfl (contDiff_gf hb).contMDiff (isSmoothForm_affineForm _ _)

/-- `dλ` on `ℝ⁴`. -/
def ambD (b : ℝ) (x u v : R4) : ℝ :=
  gf b x * (2 * (u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2)) -
    2 * (b - 1) * gf b x ^ 2 * ((x 2 * u 2 + x 3 * u 3) * sig x v - (x 2 * v 2 + x 3 * v 3) * sig x u)

theorem extDeriv_ambForm (hb : 1 ≤ b) (x u v : R4) : ManifoldForm.extDeriv (ambForm b) x ![u, v] = ambD b x u v := by
  have h1 : ManifoldForm.extDeriv (ambForm b) x ![u, v] = gf b x * ManifoldForm.extDeriv (I := 𝓘(ℝ, R4)) (M := R4)
      sigForm x ![u, v] + (dfun 𝓘(ℝ, R4) (gf b) x u * sigForm x ![v] - dfun 𝓘(ℝ, R4) (gf b) x v * sigForm x ![u]) :=
    extDeriv_smulFun_one (I := 𝓘(ℝ, R4)) (M := R4) (f := gf b) (x := x) (l := sigForm)
    ((contDiff_gf hb).contMDiff.mdifferentiableAt (by simp))
    (ContMDiffForm.of_le (I := 𝓘(ℝ, R4)) (M := R4) (isSmoothForm_affineForm _ _) (by norm_cast)) u v
  have h2 : ManifoldForm.extDeriv (I := 𝓘(ℝ, R4)) (M := R4) sigForm x ![u, v] =
      2 * (u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2) := by
    have h3 := congrFun (dForm_affineForm (0 : R4 →L[ℝ] ℝ)
      ((2 : ℝ) • (wedge (co 0) (co 1) + wedge (co 2) (co 3)))) x
    refine (congrArg (fun w : R4 [⋀^Fin 2]→L[ℝ] ℝ => w ![u, v]) h3).trans ?_
    change (2 : ℝ) * (wedge (co 0) (co 1) ![u, v] + wedge (co 2) (co 3) ![u, v]) = _
    rw [wedge_apply, wedge_apply]; simp only [co_apply]; ring
  have h4 : ∀ w : R4, dfun 𝓘(ℝ, R4) (gf b) x w = -(gf b x ^ 2 * ((b - 1) * (2 * (x 2 * w 2 + x 3 * w 3)))) := fun w => by
    rw [← fderiv_gf hb]
    exact congrArg (fun L : R4 →L[ℝ] ℝ => L w) mfderiv_eq_fderiv
  refine h1.trans ?_
  rw [h2, h4, h4, sigForm_apply, sigForm_apply, ambD]; ring

/-- **The contact form of the ellipsoid** on `S³`. -/
def ellForm (b : ℝ) : Form R3 S3 1 := pull 𝓘(ℝ, R3) 𝓘(ℝ, R4) incl (ambForm b)

theorem ellForm_apply (q : S3) (v : R3) : ellForm b q ![v] = gf b (incl q) * sig (incl q) (inc q v) := by
  rw [← ambForm_apply]
  change ambForm b (incl q) (fun i => inc q (![v] i)) = _
  congr 1; funext i; fin_cases i; rfl

theorem isSmoothForm_ell (hb : 1 ≤ b) : IsSmoothForm (ellForm b) :=
  SFT.ContMDiffForm.pull (J := 𝓘(ℝ, R3)) (N := S3) contMDiff_incl (isSmooth_ambForm hb)

theorem dForm_ell (hb : 1 ≤ b) (q : S3) (u v : R3) :
    dForm (ellForm b) q ![u, v] = ambD b (incl q) (inc q u) (inc q v) := by
  have h1 := extDeriv_pull (J := 𝓘(ℝ, R3)) (N := S3) ((isSmooth_ambForm hb).of_le (by norm_cast)) (contMDiff_incl q)
  rw [← extDeriv_ambForm hb]
  refine (congrArg (fun w : R3 [⋀^Fin 2]→L[ℝ] ℝ => w ![u, v]) h1).trans ?_
  change ManifoldForm.extDeriv (ambForm b) (incl q) (fun i => inc q (![u, v] i)) = _
  congr 1; funext i; fin_cases i <;> rfl

/-! ### The frame of `TS³` -/

/-- `1 / g = |z₁|² + b |z₂|²` on `S³`. -/
theorem gf_mul (hb : 1 ≤ b) (q : S3) :
    gf b (incl q) * (incl q 0 ^ 2 + incl q 1 ^ 2 + b * (incl q 2 ^ 2 + incl q 3 ^ 2)) = 1 := by
  have h1 : incl q 0 ^ 2 + incl q 1 ^ 2 + b * (incl q 2 ^ 2 + incl q 3 ^ 2) =
      1 + (b - 1) * (incl q 2 ^ 2 + incl q 3 ^ 2) := by linear_combination sq_sum q
  rw [h1]; exact inv_mul_cancel₀ (den_pos hb _).ne'

theorem sig_Rv (x : R4) : sig x (Rv b x) = x 0 ^ 2 + x 1 ^ 2 + b * (x 2 ^ 2 + x 3 ^ 2) := by
  simp [sig, Rv, co_apply]; ring

theorem sig_Fv (x : R4) : sig x (Fv x) = 0 := by simp [sig, Fv, co_apply]; ring

theorem sig_Gv (x : R4) : sig x (Gv x) = 0 := by simp [sig, Gv, co_apply]; ring

/-- `i_R dλ = 0` along `S³`. -/
theorem ambD_Rv (hb : 1 ≤ b) (q : S3) {v : R4} (hv : ⟪incl q, v⟫ = 0) : ambD b (incl q) (Rv b (incl q)) v = 0 := by
  have h1 := gf_mul hb q
  have h2 := sq_sum q
  rw [inner4] at hv
  rw [ambD, sig_Rv]
  simp only [Rv, mk4_0, mk4_1, mk4_2, mk4_3, _root_.neg_apply, _root_.smul_apply, co_apply, smul_eq_mul]
  set x := incl q
  linear_combination (-2 * gf b x) * hv + (2 * (b - 1) * gf b x * (x 2 * v 2 + x 3 * v 3)) * h1

theorem ambD_Fv_Gv (q : S3) : ambD b (incl q) (Fv (incl q)) (Gv (incl q)) = 2 * gf b (incl q) := by
  have h2 := sq_sum q
  rw [ambD, sig_Fv, sig_Gv]
  simp only [Fv, Gv, mk4_0, mk4_1, mk4_2, mk4_3, _root_.neg_apply, co_apply]
  linear_combination (2 * gf b (incl q)) * h2

/-- The vector fields `R`, `F`, `G = iF` on `S³`. -/
def Rf (b : ℝ) : VField R3 S3 := fun q => lift q (Rv b (incl q)) (inner_Rv _ _)

/-- The vector field `F`. -/
def Ff : VField R3 S3 := fun q => lift q (Fv (incl q)) (inner_Fv _)

/-- The vector field `G`. -/
def Gf : VField R3 S3 := fun q => lift q (Gv (incl q)) (inner_Gv _)

theorem inc_Rf (q : S3) : inc q (Rf b q) = Rv b (incl q) := inc_lift _ _ _
theorem inc_Ff (q : S3) : inc q (Ff q) = Fv (incl q) := inc_lift _ _ _
theorem inc_Gf (q : S3) : inc q (Gf q) = Gv (incl q) := inc_lift _ _ _

theorem isReebVector_Rf (hb : 1 ≤ b) (q : S3) : IsReebVector (ellForm b q) (dForm (ellForm b) q) (Rf b q) where
  one := by rw [ellForm_apply, inc_Rf, sig_Rv, gf_mul hb]
  ker v := by rw [dForm_ell hb, inc_Rf, ambD_Rv hb q (inner_inc q v)]

theorem ell_Ff (q : S3) : ellForm b q ![Ff q] = 0 := by rw [ellForm_apply, inc_Ff, sig_Fv, mul_zero]

theorem ell_Gf (q : S3) : ellForm b q ![Gf q] = 0 := by rw [ellForm_apply, inc_Gf, sig_Gv, mul_zero]

theorem dell_Ff_Gf (hb : 1 ≤ b) (q : S3) : dForm (ellForm b) q ![Ff q, Gf q] = 2 * gf b (incl q) := by
  rw [dForm_ell hb, inc_Ff, inc_Gf, ambD_Fv_Gv]

/-- **`λ` is a contact form on `S³`.** -/
theorem isContactForm_ell (hb : 1 ≤ b) : IsContactForm 2 (ellForm b) where
  smooth := isSmoothForm_ell hb
  volume q := by
    have hg := gf_pos hb (incl q)
    let e : Fin 1 × Fin 2 → R3 := fun p => if p.2 = 0 then Ff q else (2 * gf b (incl q))⁻¹ • Gf q
    refine lamOmPow_ne_zero_of_symplecticTuple (m := 1) (twoLin_swap _) (r := Rf b q) (e := e)
      ((oneL_apply _ _).trans (isReebVector_Rf hb q).one) (fun p => ?_) (fun i j => ?_) (fun i j c => ?_)
    · obtain ⟨i, c⟩ := p
      change oneL _ _ _ = 0
      fin_cases c
      · exact (oneL_apply _ _).trans (ell_Ff q)
      · change oneL _ _ ((2 * gf b (incl q))⁻¹ • Gf q) = 0
        rw [map_smul, oneL_apply, ell_Gf, smul_zero]
    · rw [if_pos (Subsingleton.elim i j)]
      change twoLin _ (Ff q) ((2 * gf b (incl q))⁻¹ • Gf q) = 1
      rw [map_smul, twoLin_apply, dell_Ff_Gf hb, smul_eq_mul, inv_mul_cancel₀ (by positivity)]
    · rw [Subsingleton.elim i j, twoLin_apply, two_self]

end Ellipsoid

open Ellipsoid

variable {b : ℝ}

/-- **The stable Hamiltonian structure `(λ, dλ)` of the ellipsoid** on the closed manifold `S³`. -/
def ellSH (hb : 1 ≤ b) : StableHamiltonian R3 S3 2 :=
  StableHamiltonian.ofContact (isContactForm_ell hb) (by norm_num) (finrank_euclideanSpace_fin)

namespace Ellipsoid

theorem ellSH_reeb (hb : 1 ≤ b) (q : S3) : (ellSH hb).reeb q = Rf b q :=
  ((ellSH hb).existsUnique_reebAt q).unique ((ellSH hb).reeb_spec q) (isReebVector_Rf hb q)

/-- **The Reeb vector field** `R(z₁, z₂) = (i z₁, i b z₂)`. -/
theorem inc_reeb (hb : 1 ≤ b) (q : S3) : inc q ((ellSH hb).reeb q) = Rv b (incl q) := by
  rw [ellSH_reeb, inc_Rf]

theorem mem_xi_ell (hb : 1 ≤ b) (q : S3) (v : R3) : v ∈ (ellSH hb).xi q ↔ sig (incl q) (inc q v) = 0 := by
  rw [(ellSH hb).mem_xi]
  change ellForm b q ![v] = 0 ↔ _
  rw [ellForm_apply, mul_eq_zero, or_iff_right (gf_pos hb _).ne']

/-- `F` and `G` span `ξ`. -/
theorem xi_frame (hb : 1 ≤ b) (q : S3) {v : R3} (hv : v ∈ (ellSH hb).xi q) :
    v = ⟪Fv (incl q), inc q v⟫ • Ff q + ⟪Gv (incl q), inc q v⟫ • Gf q := by
  have h1 := (mem_xi_ell hb q v).1 hv
  have h2 := inner_inc q v
  have h3 := sq_sum q
  apply inc_injective q
  rw [map_add, map_smul, map_smul, inc_Ff, inc_Gf]
  set w := inc q v
  set x := incl q
  rw [inner4] at h2
  rw [inner4, inner4, sig] at *
  simp only [Fv, Gv, mk4_0, mk4_1, mk4_2, mk4_3, _root_.neg_apply, co_apply]
  refine ext4 ?_ ?_ ?_ ?_ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, mk4_0, mk4_1, mk4_2, mk4_3, _root_.neg_apply, co_apply, smul_eq_mul]
  · linear_combination (-w 0) * h3 + x 0 * h2 - x 1 * h1
  · linear_combination (-w 1) * h3 + x 1 * h2 + x 0 * h1
  · linear_combination (-w 2) * h3 + x 2 * h2 - x 3 * h1
  · linear_combination (-w 3) * h3 + x 3 * h2 + x 2 * h1

theorem isSmoothField_Ff : IsSmoothField Ff := isSmoothField_of_inc Fv.contDiff inc_Ff
theorem isSmoothField_Gf : IsSmoothField Gf := isSmoothField_of_inc Gv.contDiff inc_Gf

theorem dell_Gf_Ff (hb : 1 ≤ b) (q : S3) : dForm (ellForm b) q ![Gf q, Ff q] = -(2 * gf b (incl q)) := by
  rw [two_swap, dell_Ff_Gf hb]

/-- Multiplication by `i` on `ξ`: `F ↦ G`, `G ↦ -F`, `R ↦ 0`. -/
def Jell (b : ℝ) (q : S3) : R3 →L[ℝ] R3 :=
  -((2 * gf b (incl q))⁻¹ • ((twoL R3 (dForm (ellForm b) q) (Gf q)).smulRight (Gf q) +
    (twoL R3 (dForm (ellForm b) q) (Ff q)).smulRight (Ff q)))

theorem Jell_apply (q : S3) (v : R3) : Jell b q v = -((2 * gf b (incl q))⁻¹ •
    (dForm (ellForm b) q ![Gf q, v] • Gf q + dForm (ellForm b) q ![Ff q, v] • Ff q)) := by
  rw [← twoL_apply, ← twoL_apply]; rfl

theorem Jell_comb (hb : 1 ≤ b) (q : S3) (s t : ℝ) : Jell b q (s • Ff q + t • Gf q) = s • Gf q - t • Ff q := by
  have hg := (gf_pos hb (incl q)).ne'
  have h1 : dForm (ellForm b) q ![Gf q, s • Ff q + t • Gf q] = -(2 * gf b (incl q)) * s := by
    rw [← twoL_apply, map_add, map_smul, map_smul, twoL_apply, twoL_apply, dell_Gf_Ff hb, two_self]
    simp only [smul_eq_mul]; ring
  have h2 : dForm (ellForm b) q ![Ff q, s • Ff q + t • Gf q] = 2 * gf b (incl q) * t := by
    rw [← twoL_apply, map_add, map_smul, map_smul, twoL_apply, twoL_apply, dell_Ff_Gf hb, two_self]
    simp only [smul_eq_mul]; ring
  rw [Jell_apply, h1, h2, smul_add, smul_smul, smul_smul]
  rw [show (2 * gf b (incl q))⁻¹ * (-(2 * gf b (incl q)) * s) = -s by field_simp,
    show (2 * gf b (incl q))⁻¹ * (2 * gf b (incl q) * t) = t by field_simp]
  module

theorem dell_comb (hb : 1 ≤ b) (q : S3) (s t s' t' : ℝ) :
    dForm (ellForm b) q ![s • Ff q + t • Gf q, s' • Ff q + t' • Gf q] = 2 * gf b (incl q) * (s * t' - t * s') := by
  rw [← twoL_apply]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, twoL_apply, dell_Ff_Gf hb, dell_Gf_Ff hb,
    two_self, smul_eq_mul]
  ring

theorem comb_mem_xi (hb : 1 ≤ b) (q : S3) (s t : ℝ) : s • Ff q + t • Gf q ∈ (ellSH hb).xi q :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (((ellSH hb).mem_xi).2 (ell_Ff q)))
    (Submodule.smul_mem _ _ (((ellSH hb).mem_xi).2 (ell_Gf q)))

theorem smooth_Jell (hb : 1 ≤ b) (q : S3) :
    ContDiffOn ℝ ∞ (endChart (Jell b) q) (extChartAt 𝓘(ℝ, R3) q).target := by
  set χ := extChartAt 𝓘(ℝ, R3) q
  set W := formChart (dForm (ellForm b)) q
  have hW : ContDiffOn ℝ ∞ W χ.target := (isSmoothForm_ell hb).dForm q
  have hg : ContDiffOn ℝ ∞ (fun z => (2 * gf b (incl (χ.symm z)))⁻¹) χ.target := by
    have h1 : ContDiffOn ℝ ∞ (fun z => incl (χ.symm z)) χ.target :=
      (contMDiff_incl.comp_contMDiffOn (contMDiffOn_extChartAt_symm q)).contDiffOn
    exact (contDiffOn_const.mul ((contDiff_gf hb).comp_contDiffOn h1)).inv fun z _ =>
      (mul_pos two_pos (gf_pos hb _)).ne'
  have hw := (twoL R3).contDiff.comp_contDiffOn hW
  have h : ContDiffOn ℝ ∞ (fun z => -((2 * gf b (incl (χ.symm z)))⁻¹ •
      ((twoL R3 (W z) (fieldChart Gf q z)).smulRight (fieldChart Gf q z) +
        (twoL R3 (W z) (fieldChart Ff q z)).smulRight (fieldChart Ff q z)))) χ.target :=
    (hg.smul (((hw.clm_apply (isSmoothField_Gf q)).smulRight (isSmoothField_Gf q)).add
      ((hw.clm_apply (isSmoothField_Ff q)).smulRight (isSmoothField_Ff q)))).neg
  refine h.congr fun z hz => ?_
  have hp : χ.symm z ∈ (chartAt R3 q).source := by
    rw [← extChartAt_source 𝓘(ℝ, R3)]; exact χ.map_target hz
  have hz' : extChartAt 𝓘(ℝ, R3) q (χ.symm z) = z := χ.right_inv hz
  have hf : ∀ (X : VField R3 S3) (v : R3), W z ![fieldChart X q z, v] =
      dForm (ellForm b) (χ.symm z) ![X (χ.symm z), frameAt q (χ.symm z) v] := fun X v => by
    have h1 := chartForm_two_at (dForm (ellForm b)) hp (fieldChart X q z) v
    have h2 := fieldChart_at X hp
    rw [hz'] at h1 h2
    rw [show W z = formChart (dForm (ellForm b)) q z from rfl, h1, h2, frameAt_coframeAt hp]
  ext1 v
  change coframeAt q (χ.symm z) (Jell b (χ.symm z) (frameAt q (χ.symm z) v)) =
    -((2 * gf b (incl (χ.symm z)))⁻¹ • (twoL R3 (W z) (fieldChart Gf q z) v • fieldChart Gf q z +
      twoL R3 (W z) (fieldChart Ff q z) v • fieldChart Ff q z))
  rw [twoL_apply, twoL_apply, hf, hf, Jell_apply, map_neg, map_smul, map_add, map_smul, map_smul]
  rfl

end Ellipsoid

/-- **The compatible `J`** on the ellipsoid: multiplication by `i` on `ξ`. -/
def ellCJ (hb : 1 ≤ b) : (ellSH hb).CompatibleJ where
  J := Jell b
  smooth := smooth_Jell hb
  reeb q := by
    have h1 : ∀ v, dForm (ellForm b) q ![v, (ellSH hb).reeb q] = 0 := (ellSH hb).om_reeb' q
    rw [Jell_apply, h1, h1]; simp
  mem_xi q v := by
    rw [Jell_apply]
    refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (((ellSH hb).mem_xi).2 (ell_Gf q)))
      (Submodule.smul_mem _ _ (((ellSH hb).mem_xi).2 (ell_Ff q)))
  sq q v hv := by
    rw [xi_frame hb q hv, Jell_comb hb, show ∀ s t : ℝ, s • Gf q - t • Ff q = (-t) • Ff q + s • Gf q from
      fun s t => by module, Jell_comb hb]
    module
  symm q u hu v hv := by
    change dForm (ellForm b) q _ = dForm (ellForm b) q _
    rw [xi_frame hb q hu, xi_frame hb q hv, Jell_comb hb, Jell_comb hb, show ∀ s t : ℝ, s • Gf q - t • Ff q =
      (-t) • Ff q + s • Gf q from fun s t => by module, show ∀ s t : ℝ, s • Gf q - t • Ff q =
      (-t) • Ff q + s • Gf q from fun s t => by module, dell_comb hb, dell_comb hb]
    ring
  pos q v hv hv0 := by
    change 0 < dForm (ellForm b) q _
    have h1 := xi_frame hb q hv
    set s := ⟪Fv (incl q), inc q v⟫
    set t := ⟪Gv (incl q), inc q v⟫
    rw [h1, Jell_comb hb, show s • Gf q - t • Ff q = (-t) • Ff q + s • Gf q by module, dell_comb hb]
    have h2 : 0 < s ^ 2 + t ^ 2 := by
      by_contra h3
      have h4 : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
      have h5 : t = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
      exact hv0 (by rw [h1, h4, h5]; simp)
    have := mul_pos (mul_pos two_pos (gf_pos hb (incl q))) h2
    nlinarith

end SFT
