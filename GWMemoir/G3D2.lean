import GWMemoir.P1Ori27
import Polyfold.Chapter6.KernelPathOrientation
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# The orientation of the kernel after a reflection

2021 book, §6.6, Definition 6.6.16 (the orientation of the kernel of an operator which is onto,
given by an orientation of `DET`).

Let `T₀` be onto, `T₀ p = q`, `α(p) = 1`, `α = 0` on `ker T₀`, and `T₁ = T₀ - 2 α ⊗ q`, which is
`T₀` after the reflection `v ↦ v - 2 α(v) p`.  The two operators have the same kernel.  If
`ker T₀ ≠ 0`, they are joined by the operators `T₀ ∘ R_{-θ}`, `0 ≤ θ ≤ π`, where `R_θ` is a rotation
in a plane which contains `p` and a vector of the kernel; all of them are onto, and `R_π` is a
reflection on the kernel.

* `g3d_ray_map_neg`: an isomorphism with negative determinant reverses the rays of `λ(N)`.
* **`g3d_surjRay_refl`**: for an orientation of `DET`, the orientations of the kernel given by `T₀`
  and `T₁` are opposite.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Module Topology
open Polyfold

noncomputable section

namespace GWMemoir

/-- **An isomorphism with negative determinant reverses the rays of `λ(N)`.** -/
theorem g3d_ray_map_neg {N : Type*} [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    (e : N ≃ₗ[ℝ] N) (he : LinearMap.det (e : N →ₗ[ℝ] N) < 0) (r : Module.Ray ℝ (maxPow N)) :
    Module.Ray.map (maxPowEquiv e) r = -r := by
  obtain ⟨z, hz, rfl⟩ : ∃ z, ∃ hz : z ≠ 0, r = rayOfNeZero ℝ z hz :=
    ⟨r.someVector, r.someVector_ne_zero, r.someVector_ray.symm⟩
  let b := finBasis ℝ N
  obtain ⟨c, rfl⟩ := Polyfold.exists_smul_eq_of_finrank_eq_one (finrank_maxPow (E := N))
    (wedge_basis_ne_zero' b rfl) z
  have h1 : maxPowEquiv e (c • wedge b rfl) = LinearMap.det (e : N →ₗ[ℝ] N) • c • wedge b rfl := by
    have h := b.det_comp (e : N →ₗ[ℝ] N) b
    rw [Basis.det_self, mul_one] at h
    rw [map_smul, maxPowEquiv_wedge, wedge_eq_det_smul' b, smul_comm]
    exact congrArg (fun a : ℝ => a • c • wedge b rfl) h
  rw [Module.Ray.map_apply, neg_rayOfNeZero, ray_eq_iff, h1]
  have h2 : LinearMap.det (e : N →ₗ[ℝ] N) • c • wedge b rfl =
      (-LinearMap.det (e : N →ₗ[ℝ] N)) • -(c • wedge b rfl) := by rw [smul_neg, neg_smul, neg_neg]
  rw [h2]
  exact SameRay.sameRay_pos_smul_left _ (by linarith)

section Refl

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The map `v ↦ v + (a α(v) + b γ(v)) p + (c α(v) + d γ(v)) e`. -/
def g3dPl (α γ : E →L[ℝ] ℝ) (p e : E) (a b c d : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (a • α + b • γ).smulRight p + (c • α + d • γ).smulRight e

lemma g3dPl_apply (α γ : E →L[ℝ] ℝ) (p e : E) (a b c d : ℝ) (v : E) :
    g3dPl α γ p e a b c d v = v + (a * α v + b * γ v) • p + (c * α v + d * γ v) • e := by
  simp [g3dPl]

/-- The rotation of angle `θ` in the plane of `p` and `e`. -/
def g3dRo (α γ : E →L[ℝ] ℝ) (p e : E) (θ : ℝ) : E →L[ℝ] E :=
  g3dPl α γ p e (Real.cos θ - 1) (-Real.sin θ) (Real.sin θ) (Real.cos θ - 1)

variable {α γ : E →L[ℝ] ℝ} {p e : E} (hαp : α p = 1) (hαe : α e = 0) (hγp : γ p = 0) (hγe : γ e = 1)

include hαp hαe hγp hγe in
lemma g3dRo_neg (θ : ℝ) (v : E) : g3dRo α γ p e (-θ) (g3dRo α γ p e θ v) = v := by
  have h1 : α (g3dRo α γ p e θ v) = Real.cos θ * α v - Real.sin θ * γ v := by
    rw [g3dRo, g3dPl_apply]
    simp only [map_add, map_smul, hαp, hαe, smul_eq_mul]
    ring
  have h2 : γ (g3dRo α γ p e θ v) = Real.sin θ * α v + Real.cos θ * γ v := by
    rw [g3dRo, g3dPl_apply]
    simp only [map_add, map_smul, hγp, hγe, smul_eq_mul]
    ring
  rw [g3dRo, g3dPl_apply, h1, h2, Real.cos_neg, Real.sin_neg, g3dRo, g3dPl_apply]
  have h3 := Real.sin_sq_add_cos_sq θ
  set s := Real.sin θ
  set c := Real.cos θ
  have e1 : (c - 1) * (c * α v - s * γ v) + - -s * (s * α v + c * γ v) =
      -((c - 1) * α v + -s * γ v) := by linear_combination (α v) * h3
  have e2 : -s * (c * α v - s * γ v) + (c - 1) * (s * α v + c * γ v) =
      -(s * α v + (c - 1) * γ v) := by linear_combination (γ v) * h3
  rw [e1, e2]
  module

variable {C : Set (E →L[ℝ] F)} {hC : ∀ T ∈ C, T.IsFredholm} (o : LineOrientation (DetOn C hC))
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The orientation of the kernel depends only on the operator. -/
theorem g3d_surjRay_congr {T T' : E →L[ℝ] F} (h : T = T') (hT : T ∈ C) (hT' : T' ∈ C)
    (hs : Surjective T) (hs' : Surjective T') (j : E →L[ℝ] V) (hj : Injective j)
    {N : Submodule ℝ V} (hN : (LinearMap.ker (T : E →ₗ[ℝ] F)).map (j : E →ₗ[ℝ] V) = N)
    (hN' : (LinearMap.ker (T' : E →ₗ[ℝ] F)).map (j : E →ₗ[ℝ] V) = N) :
    surjRay hs j hj hN (o ⟨T, hT⟩) = surjRay hs' j hj hN' (o ⟨T', hT'⟩) := by
  subst h
  rfl

include hαp hαe hγp hγe in
/-- **The orientations of the kernel given by `T₀` and by `T₁ = T₀ - 2 α ⊗ T₀ p` are opposite**, for
`α(p) = 1`, `α = 0` on `ker T₀`, and `e ∈ ker T₀`, `γ(e) = 1`, `γ(p) = 0`. -/
theorem g3d_surjRay_refl {T₀ T₁ : E →L[ℝ] F} (h₀ : T₀ ∈ C) (h₁ : T₁ ∈ C) (hs₀ : Surjective T₀)
    (hs₁ : Surjective T₁) (he : T₀ e = 0) (hα : ∀ v, T₀ v = 0 → α v = 0)
    (hCab : ∀ a b : ℝ, T₀ + (a • α + b • γ).smulRight (T₀ p) ∈ C)
    (hT₁ : ∀ v, T₁ v = T₀ v - (2 * α v) • T₀ p) (j : E →L[ℝ] V) (hj : Injective j)
    {N : Submodule ℝ V} [FiniteDimensional ℝ N]
    (hN₀ : (LinearMap.ker (T₀ : E →ₗ[ℝ] F)).map (j : E →ₗ[ℝ] V) = N)
    (hN₁ : (LinearMap.ker (T₁ : E →ₗ[ℝ] F)).map (j : E →ₗ[ℝ] V) = N) :
    surjRay hs₁ j hj hN₁ (o ⟨T₁, h₁⟩) = -surjRay hs₀ j hj hN₀ (o ⟨T₀, h₀⟩) := by
  let J : ℝ → E →L[ℝ] E := g3dRo α γ p e
  let T : ℝ → E →L[ℝ] F := fun θ => T₀ ∘L J (-θ)
  have hTa : ∀ θ v, T θ v = T₀ v + ((Real.cos θ - 1) * α v + Real.sin θ * γ v) • T₀ p := by
    intro θ v
    change T₀ (g3dRo α γ p e (-θ) v) = _
    rw [g3dRo, g3dPl_apply, map_add, map_add, map_smul, map_smul, he, smul_zero, add_zero,
      Real.cos_neg, Real.sin_neg, neg_neg]
  have hTC : ∀ θ, T θ ∈ C := fun θ => by
    have h := hCab (Real.cos θ - 1) (Real.sin θ)
    have e1 : T₀ + ((Real.cos θ - 1) • α + Real.sin θ • γ).smulRight (T₀ p) = T θ := by
      refine ContinuousLinearMap.ext fun v => ?_
      rw [hTa]
      simp
    rwa [e1] at h
  have hJn : ∀ θ v, J (-θ) (J θ v) = v := g3dRo_neg hαp hαe hγp hγe
  have hJp : ∀ θ v, J θ (J (-θ) v) = v := fun θ v => by
    have := hJn (-θ) v
    rwa [neg_neg] at this
  have hTs : ∀ θ, Surjective (T θ) := fun θ w => by
    obtain ⟨v, hv⟩ := hs₀ w
    exact ⟨J θ v, (congrArg T₀ (hJn θ v)).trans hv⟩
  have hJc : Continuous fun q : ℝ × E => J q.1 q.2 := by
    have : (fun q : ℝ × E => J q.1 q.2) = fun q : ℝ × E =>
        q.2 + ((Real.cos q.1 - 1) * α q.2 + -Real.sin q.1 * γ q.2) • p +
          (Real.sin q.1 * α q.2 + (Real.cos q.1 - 1) * γ q.2) • e :=
      funext fun q => g3dPl_apply _ _ _ _ _ _ _ _ _
    rw [this]
    fun_prop
  have hTc : Continuous T := by
    have e1 : T = fun θ => T₀ + ((Real.cos θ - 1) • α + Real.sin θ • γ).smulRight (T₀ p) := by
      funext θ
      refine ContinuousLinearMap.ext fun v => ?_
      rw [hTa]; simp
    rw [e1]
    have h2 : Continuous fun θ : ℝ => (Real.cos θ - 1) • α + Real.sin θ • γ := by fun_prop
    exact continuous_const.add
      (((ContinuousLinearMap.smulRightL ℝ E F).flip (T₀ p)).continuous.comp h2)
  have hT0 : T 0 = T₀ := ContinuousLinearMap.ext fun v => by rw [hTa]; simp
  have hTπ : T Real.pi = T₁ := ContinuousLinearMap.ext fun v => by
    rw [hTa, hT₁]; simp only [Real.cos_pi, Real.sin_pi, zero_mul, add_zero]; module
  let κ : ∀ θ, LinearMap.ker (T 0 : E →ₗ[ℝ] F) ≃ₗ[ℝ] LinearMap.ker (T θ : E →ₗ[ℝ] F) := fun θ =>
    LinearEquiv.ofLinearMap
      (((J θ : E →ₗ[ℝ] E).comp (Submodule.subtype _)).codRestrict _ fun v => by
        have hv : T₀ v.1 = 0 := (DFunLike.congr_fun hT0 v.1).symm.trans v.2
        change T₀ (J (-θ) (J θ v)) = 0
        rw [hJn, hv])
      (((J (-θ) : E →ₗ[ℝ] E).comp (Submodule.subtype _)).codRestrict _ fun v => by
        have hv : T₀ (J (-θ) v) = 0 := v.2
        exact (DFunLike.congr_fun hT0 _).trans hv)
      (LinearMap.ext fun v => Subtype.ext (hJp θ v))
      (LinearMap.ext fun v => Subtype.ext (hJn θ v))
  have hN0' : (LinearMap.ker (T 0 : E →ₗ[ℝ] F)).map (j : E →ₗ[ℝ] V) = N := by rw [hT0]; exact hN₀
  have hNπ : (LinearMap.ker (T Real.pi : E →ₗ[ℝ] F)).map (j : E →ₗ[ℝ] V) = N := by
    rw [hTπ]; exact hN₁
  have : FiniteDimensional ℝ (LinearMap.ker (T 0 : E →ₗ[ℝ] F)) :=
    LinearEquiv.finiteDimensional (kerEquivOfMap (T 0) j hj hN0').symm
  -- the reflection of the kernel
  have heK : T 0 e = 0 := (DFunLike.congr_fun hT0 e).trans he
  let ek : LinearMap.ker (T 0 : E →ₗ[ℝ] F) := ⟨e, heK⟩
  let γk : Module.Dual ℝ (LinearMap.ker (T 0 : E →ₗ[ℝ] F)) :=
    (-2 : ℝ) • (γ : E →ₗ[ℝ] ℝ).comp (Submodule.subtype _)
  let i₀ := kerEquivOfMap (T 0) j hj hN0'
  let ε : N ≃ₗ[ℝ] N := (i₀.symm.trans (κ Real.pi)).trans (kerEquivOfMap (T Real.pi) j hj hNπ)
  have hε : ∀ v, (ε (i₀ v) : V) = j (J Real.pi v) := fun v => by
    change (kerEquivOfMap (T Real.pi) j hj hNπ (κ Real.pi (i₀.symm (i₀ v))) : V) = _
    rw [LinearEquiv.symm_apply_apply, coe_kerEquivOfMap]
    rfl
  have hεt : (ε : N →ₗ[ℝ] N) =
      ((i₀ : _ →ₗ[ℝ] N) ∘ₗ LinearMap.transvection γk ek) ∘ₗ (i₀.symm : N →ₗ[ℝ] _) := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := i₀.surjective w
    refine Subtype.ext ((hε v).trans ?_)
    have hv : α v = 0 := hα _ ((DFunLike.congr_fun hT0 v.1).symm.trans v.2)
    have h1 : J Real.pi v =
        ((LinearMap.transvection γk ek v : LinearMap.ker (T 0 : E →ₗ[ℝ] F)) : E) := by
      rw [LinearMap.transvection.apply]
      change g3dPl _ _ _ _ _ _ _ _ _ = (v : E) + ((-2 : ℝ) * γ v) • e
      rw [g3dPl_apply, hv, Real.sin_pi, Real.cos_pi]
      module
    rw [h1]
    change _ = (i₀ (LinearMap.transvection γk ek (i₀.symm (i₀ v))) : V)
    rw [LinearEquiv.symm_apply_apply]
    exact (coe_kerEquivOfMap (T 0) j hj hN0' _).symm
  have hdet : LinearMap.det (ε : N →ₗ[ℝ] N) < 0 := by
    rw [hεt, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.transvection.det]
    change 1 + (-2 : ℝ) * γ e < 0
    rw [hγe]; norm_num
  have key := surjRay_of_family o T hTc hTC hTs J hJc 0 κ (fun _ _ => rfl)
    (fun v => by
      change g3dPl _ _ _ _ _ _ _ _ _ = _
      rw [g3dPl_apply, Real.sin_zero, Real.cos_zero]; simp)
    Real.pi j hj hN0' hNπ ε hε
  rw [g3d_ray_map_neg ε hdet] at key
  rw [← g3d_surjRay_congr o hTπ (hTC _) h₁ (hTs _) hs₁ j hj hNπ hN₁, key,
    g3d_surjRay_congr o hT0 (hTC _) h₀ (hTs _) hs₀ j hj hN0' hN₀]

end Refl

end GWMemoir
