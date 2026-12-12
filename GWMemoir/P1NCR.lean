import GWMemoir.P1NFamObj
import GWMemoir.P1HolSec
import GWMemoir.P1SmCR
import GWMemoir.P1KerHol
import GWMemoir.GwIsoScChart

/-!
# The Cauchy–Riemann section of a ghost-bubble chart of `Z_{0,3}(ℙ¹)`: the pointwise section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.3 (p. 8), (4.2) (p. 102)
and the solution set `S(∂̄_J)` of Theorem 1.12 (p. 9), for genus `0`, three marked points,
`Q = ℙ¹ = S²`, `J = jStd`, in the chart `(a, η) ↦ (S_a, M_c ∘ ⊕_a exp_{u₀}(η))` of a stratum
`D_{ij}` (`GWMemoir.P1NFamObj`), `u₀ = (id, e₂)` on `twoSpheres` (`p1NFold`).

## The reduction to the centre map

`∂̄` is equivariant under the holomorphic automorphism `M_c` of the target, on every domain
(`p1nc_dbar_aut`):

  `∂̄(M_c ∘ w) = dM_c ∘ ∂̄ w`.

So over `a = 0`

  `∂̄(M_c ∘ exp_{u₀}(η)) = dM_c ∘ Γ(exp_{u₀} η, u₀) ∘ f_{u₀}(η)`   (**`p1nc_dbar_eq`**),

with `f_{u₀}(η) = Γ⁻¹ ∂̄ exp_{u₀}(η)` the section at the map `u₀` (`p1ncFu`, (4.2)), and over
`a ≠ 0`, on the sphere model of `S_a`,

  `∂̄(M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹) = dM_c ∘ ∂̄(⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹)`
  (**`p1nc_dbar_mapSa`**).

With the fibre over the object of `(a, η)` identified with the fibre at `u₀` by
`(dM_c ∘ Γ)⁻¹ ∘ ·`, the section of the chart does not depend on the centre `c`: all centres and
the three strata share the section at `u₀`, as the smooth chart `Conf₃ × H₀` uses the section at
`u = id` (`GWMemoir.P1SmCR`).

* `p1nc_dbar_zero_iff`: `M_c ∘ w` is holomorphic iff `w` is;
* `p1ncFu_zero`: `f_{u₀}(0) = 0` (`u₀` is holomorphic, `p1nc_dbar_fold`);
* **`p1ncFu_eq_zero_iff`**: where the transports are invertible, `f_{u₀}(η) = 0` iff
  `exp_{u₀}(η)` is holomorphic iff `M_c ∘ exp_{u₀}(η)` is holomorphic;
* `p1nc_dbar_inl`, `p1nc_dbar_inr`: `∂̄` on `twoSpheres` is `∂̄` on each of the two spheres.

## The zeros over `a = 0`

The sections of the chart satisfy `η(σ) = 0` at the stabilization point `σ = e₁` of the main
sphere only, so the zeros over `a = 0` form a family: a holomorphic map of the main sphere near
the identity is a Möbius map `M` with `M(e₁) = e₁`, and the ghost sphere carries the constant
`M(e₂)`.  These are the centres `u_{c'}` with `c'₁ = e₁` (the stable maps of the stratum near
`u₀`, `GWMemoir.P1NodeCentre`):

* **`p1nc_main_eq_aut`**: if `exp_{u₀}(η)` is differentiable and holomorphic on the main sphere,
  takes the values of a holomorphic automorphism `Φ` at `e₀, e₁, e₂` and `Φ⁻¹ ∘ exp_{u₀}(η)` is
  within `1/50` of the identity, then `exp_{u₀}(η) = Φ` on the main sphere;
* **`p1nc_ghost_const`**: for the local addition `p1NLoc`, if `η` is continuous on the ghost
  sphere and `exp_{u₀}(η)` is differentiable and holomorphic on the ghost sphere off the nodal
  point, then `η` is constant on the ghost sphere;
* **`p1nc_zero_eq_centre`**: under both, with matching values at the node,
  `exp_{u₀}(η) = u_{c'}` and `M_c ∘ exp_{u₀}(η) = M_c ∘ u_{c'}`, for `Φ = M_{c'}`;
* **`p1nc_eta_eq_zero`**: if in addition `η` vanishes at `e₀` and at the nodal point of the main
  sphere (and at `σ = e₁`), then `η = 0`: the zero of the section over `a = 0` with the values
  of the centre at the three special points of the main sphere is the centre;
* `p1nc_eta_eq_zero_hyps`: `η = 0` satisfies the hypotheses.

The maps of the chart are of class `H³_loc` away from the nodal points and of class `(3, δ₀)`
at the nodal points; differentiability at every point of the main sphere is a hypothesis of
these statements, as in `GWMemoir.p1_section_eq_zero`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. `∂̄` and holomorphic automorphisms of the target -/

section Aut

variable {m : ℕ} (X : NodalSurface m)

/-- **`∂̄` is equivariant on every domain**: `∂̄(φ ∘ w) = dφ ∘ ∂̄ w` for a holomorphic
automorphism `φ` of `(S², jStd)`. -/
theorem p1nc_dbar_aut (Φ : HolAutS2) (w : X.S → S2) (y : X.S) :
    X.dbar jStd (Φ.φ ∘ w) y = (Φ.d (w y)).comp (X.dbar jStd w y) := by
  have hT : X.Tu (Φ.φ ∘ w) y = (Φ.d (w y)).comp (X.Tu w y) := Φ.mfderiv_comp_left w y
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [NodalSurface.dbar, hT]
  change (1 / 2 : ℝ) • (Φ.d (w y) (X.Tu w y v) + jStdMap (Φ.φ (w y))
      (Φ.d (w y) (X.Tu w y (X.j.J y v)))) =
    Φ.d (w y) ((1 / 2 : ℝ) • (X.Tu w y v + jStdMap (w y) (X.Tu w y (X.j.J y v))))
  rw [show jStdMap (Φ.φ (w y)) (Φ.d (w y) (X.Tu w y (X.j.J y v))) =
      Φ.d (w y) (jStdMap (w y) (X.Tu w y (X.j.J y v))) from Φ.holo _ _,
    ← map_add, ← map_smul]

/-- **`φ ∘ w` is holomorphic iff `w` is**, pointwise. -/
theorem p1nc_dbar_aut_eq_zero_iff (Φ : HolAutS2) (w : X.S → S2) (y : X.S) :
    X.dbar jStd (Φ.φ ∘ w) y = 0 ↔ X.dbar jStd w y = 0 := by
  rw [p1nc_dbar_aut]
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun v => ?_
    have hv := congrArg (fun L : E2 →L[ℝ] E2 => L v) h
    simp only [ContinuousLinearMap.comp_apply] at hv
    rw [← Φ.dinv_d (w y) (X.dbar jStd w y v), hv]
    simp
  · intro h
    rw [h]
    exact ContinuousLinearMap.comp_zero _

/-- **`∂̄(M_c ∘ w) = dM_c ∘ ∂̄ w`** on every domain. -/
theorem p1nc_dbar_mob (c : p1Conf3) (w : X.S → S2) (y : X.S) :
    X.dbar jStd (p1Mob c ∘ w) y = ((p1MobAut c).d (w y)).comp (X.dbar jStd w y) :=
  p1nc_dbar_aut X (p1MobAut c) w y

/-- **`M_c ∘ w` is holomorphic iff `w` is.** -/
theorem p1nc_dbar_zero_iff (c : p1Conf3) (w : X.S → S2) :
    X.dbar jStd (p1Mob c ∘ w) = 0 ↔ X.dbar jStd w = 0 :=
  ⟨fun h => funext fun y => (p1nc_dbar_aut_eq_zero_iff X (p1MobAut c) w y).1 (congrFun h y),
    fun h => funext fun y => (p1nc_dbar_aut_eq_zero_iff X (p1MobAut c) w y).2 (congrFun h y)⟩

end Aut

/-! ## 2. `∂̄` on the two spheres -/

/-- `∂̄` on the main sphere of `twoSpheres` is `∂̄` of the restriction. -/
theorem p1nc_dbar_inl (w : S22 → S2) (y : S2) :
    twoSpheres.dbar jStd w (Sum.inl y : S22) = sphere3.dbar jStd (w ∘ Sum.inl) y := by
  have hT : twoSpheres.Tu w (Sum.inl y : S22) = sphere3.Tu (w ∘ Sum.inl) y :=
    mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) w y
  unfold NodalSurface.dbar
  rw [hT]
  rfl

/-- `∂̄` on the ghost sphere of `twoSpheres` is `∂̄` of the restriction. -/
theorem p1nc_dbar_inr (w : S22 → S2) (y : S2) :
    twoSpheres.dbar jStd w (Sum.inr y : S22) = sphere3.dbar jStd (w ∘ Sum.inr) y := by
  have hT : twoSpheres.Tu w (Sum.inr y : S22) = sphere3.Tu (w ∘ Sum.inr) y :=
    mfderiv_inr (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) w y
  unfold NodalSurface.dbar
  rw [hT]
  rfl

/-- A constant map is holomorphic. -/
theorem p1nc_dbar_const (q : S2) : sphere3.dbar jStd (fun _ : sphere3.S => q) = 0 := by
  funext y
  have hT : sphere3.Tu (E := E2) (fun _ : sphere3.S => q) y = 0 := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun _ : S2 => q) y = 0
    exact mfderiv_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2))
  unfold NodalSurface.dbar
  rw [hT]
  ext v
  simp

/-- **`u₀` is holomorphic**: `∂̄ u₀ = 0`. -/
theorem p1nc_dbar_fold : twoSpheres.dbar jStd p1NFold = 0 := by
  funext x
  rcases x with y | y
  · exact (p1nc_dbar_inl p1NFold y).trans (congrFun dbar_ncMU y)
  · exact (p1nc_dbar_inr p1NFold y).trans (congrFun (p1nc_dbar_const (pt 2)) y)

/-! ## 3. The section at `u₀` -/

section Sec

variable (L : LocalAddition E2 S2)

/-- **The section at the map `u₀`** (Memoir (4.2), p. 102) for a local addition `L` of `S²`:
`f_{u₀}(η)(y) = Γ(ex(u₀(y), η(y)), u₀(y))⁻¹ ∂̄(exp_{u₀}(η))(y)`. -/
def p1ncFu (η : Section E2 twoSpheres) : Form E2 twoSpheres := fun y =>
  Ring.inverse (L.transport jStd (p1NFold y) (η y)) ∘L twoSpheres.dbar jStd (p1NPre L η) y

/-- **`f_{u₀}(0) = 0`.** -/
theorem p1ncFu_zero : p1ncFu L 0 = 0 := by
  funext y
  change Ring.inverse (L.transport jStd (p1NFold y) 0) ∘L
    twoSpheres.dbar jStd (p1NPre L 0) y = 0
  rw [p1NPre_zero, p1nc_dbar_fold]
  exact ContinuousLinearMap.comp_zero _

/-- **`∂̄(M_c ∘ exp_{u₀}(η)) = dM_c ∘ Γ ∘ f_{u₀}(η)`** at every point where the transport
`Γ(ex(u₀(y), η(y)), u₀(y))` is invertible. -/
theorem p1nc_dbar_eq (c : p1Conf3) (η : Section E2 twoSpheres) (y : twoSpheres.S)
    (hU : IsUnit (L.transport jStd (p1NFold y) (η y))) :
    twoSpheres.dbar jStd (p1NMap0 L c η) y =
      ((p1MobAut c).d (p1NPre L η y)).comp
        ((L.transport jStd (p1NFold y) (η y)).comp (p1ncFu L η y)) := by
  rw [p1NMap0, p1nc_dbar_mob]
  congr 1
  set T := L.transport jStd (p1NFold y) (η y)
  change twoSpheres.dbar jStd (p1NPre L η) y =
    T * (Ring.inverse T * twoSpheres.dbar jStd (p1NPre L η) y)
  rw [← mul_assoc, Ring.mul_inverse_cancel T hU, one_mul]

/-- `f_{u₀}(η)(y) = 0` iff `∂̄ exp_{u₀}(η)(y) = 0`, where the transport is invertible. -/
theorem p1ncFu_apply_eq_zero_iff (η : Section E2 twoSpheres) (y : twoSpheres.S)
    (hU : IsUnit (L.transport jStd (p1NFold y) (η y))) :
    p1ncFu L η y = 0 ↔ twoSpheres.dbar jStd (p1NPre L η) y = 0 := by
  set T := L.transport jStd (p1NFold y) (η y)
  constructor
  · intro h
    change Ring.inverse T ∘L twoSpheres.dbar jStd (p1NPre L η) y = 0 at h
    calc twoSpheres.dbar jStd (p1NPre L η) y
        = (T * Ring.inverse T) * twoSpheres.dbar jStd (p1NPre L η) y := by
          rw [Ring.mul_inverse_cancel T hU, one_mul]
      _ = T * (Ring.inverse T ∘L twoSpheres.dbar jStd (p1NPre L η) y) := by
          rw [mul_assoc]; rfl
      _ = 0 := by rw [h, mul_zero]
  · intro h
    change Ring.inverse T ∘L twoSpheres.dbar jStd (p1NPre L η) y = 0
    rw [h]
    exact ContinuousLinearMap.comp_zero _

/-- **The zeros of the section over `a = 0`**: where the transports are invertible, the
following are equivalent: `f_{u₀}(η) = 0`; `exp_{u₀}(η)` is holomorphic; the map
`M_c ∘ exp_{u₀}(η)` of the chart is holomorphic. -/
theorem p1ncFu_eq_zero_iff (c : p1Conf3) (η : Section E2 twoSpheres)
    (hU : ∀ y, IsUnit (L.transport jStd (p1NFold y) (η y))) :
    (p1ncFu L η = 0 ↔ twoSpheres.dbar jStd (p1NPre L η) = 0) ∧
      (p1ncFu L η = 0 ↔ twoSpheres.dbar jStd (p1NMap0 L c η) = 0) := by
  have h1 : p1ncFu L η = 0 ↔ twoSpheres.dbar jStd (p1NPre L η) = 0 :=
    ⟨fun h => funext fun y => (p1ncFu_apply_eq_zero_iff L η y (hU y)).1 (congrFun h y),
      fun h => funext fun y => (p1ncFu_apply_eq_zero_iff L η y (hU y)).2 (congrFun h y)⟩
  exact ⟨h1, h1.trans (p1nc_dbar_zero_iff twoSpheres c (p1NPre L η)).symm⟩

/-- At `η = 0` the transports are the identity, and the three conditions hold. -/
theorem p1ncFu_eq_zero_iff_hyps (c : p1Conf3) :
    (∀ y, IsUnit (L.transport jStd (p1NFold y) ((0 : Section E2 twoSpheres) y))) ∧
      p1ncFu L 0 = 0 ∧ twoSpheres.dbar jStd (p1NMap0 L c 0) = 0 := by
  have hU : ∀ y, IsUnit (L.transport jStd (p1NFold y) ((0 : Section E2 twoSpheres) y)) :=
    fun y => by
      change IsUnit (L.transport jStd (p1NFold y) 0)
      rw [LocalAddition.transport_zero]
      exact isUnit_one
  exact ⟨hU, p1ncFu_zero L, ((p1ncFu_eq_zero_iff L c 0 hU).2).1 (p1ncFu_zero L)⟩

end Sec

/-! ## 4. The maps over `a ≠ 0` -/

section Glued

open Neck (IsCutoff glLength)

/-- **`∂̄` of the map over `a ≠ 0`** on the sphere model of `S_a`:
`∂̄(M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹) = dM_c ∘ ∂̄(⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹)`. -/
theorem p1nc_dbar_mapSa (L : LocalAddition E2 S2) (s : Fin 3) (c : p1Conf3) (β : ℝ → ℝ) (a : ℂ)
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (η : Section E2 twoSpheres)
    (y : (p1NDomSa s a ha0 ha).S) :
    (p1NDomSa s a ha0 ha).dbar jStd (p1NMapSa L c β a η) y =
      ((p1MobAut c).d ((p1NGl β a (p1NPre L η) ∘ nodeSa_mobInv (nodeSa_c a)) y)).comp
        ((p1NDomSa s a ha0 ha).dbar jStd
          (p1NGl β a (p1NPre L η) ∘ nodeSa_mobInv (nodeSa_c a)) y) :=
  p1nc_dbar_mob (p1NDomSa s a ha0 ha) c _ y

/-- **The map over `a ≠ 0` is holomorphic iff `⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹` is**: the zeros of the
section do not depend on the centre `c`. -/
theorem p1nc_dbar_mapSa_zero_iff (L : LocalAddition E2 S2) (s : Fin 3) (c : p1Conf3)
    (β : ℝ → ℝ) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (η : Section E2 twoSpheres) :
    (p1NDomSa s a ha0 ha).dbar jStd (p1NMapSa L c β a η) = 0 ↔
      (p1NDomSa s a ha0 ha).dbar jStd
        (p1NGl β a (p1NPre L η) ∘ nodeSa_mobInv (nodeSa_c a)) = 0 :=
  p1nc_dbar_zero_iff (p1NDomSa s a ha0 ha) c _

end Glued

/-! ## 5. The zeros over `a = 0` -/

section Zeros

/-- `∂̄ h(y) = 0` is `dh_y ∘ j = j ∘ dh_y`. -/
theorem p1nc_holo_at {h : S2 → S2} {y : S2} (hcr : sphere3.dbar jStd h y = 0) (v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y (jStdMap y v) =
      jStdMap (h y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y v) := by
  set T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y with hT
  have h1 : sphere3.dbar jStd h y v = 0 := by rw [hcr]; rfl
  change (1 / 2 : ℝ) • (T v + jStdMap (h y) (T (jStdMap y v))) = 0 at h1
  have h2 : T v + jStdMap (h y) (T (jStdMap y v)) = 0 :=
    (smul_eq_zero.1 h1).resolve_left (by norm_num)
  have hJJ : ∀ (q : S2) (w : E2), jStdMap q (jStdMap q w) = -w := fun q w => by
    have := congrArg (fun L => L w) (jStdMap_sq q)
    simpa using this
  have h3 := congrArg (jStdMap (h y)) h2
  rw [map_add, hJJ, map_zero] at h3
  rw [add_neg_eq_zero] at h3
  exact h3.symm

/-- **The main sphere**: a map `w` of `twoSpheres` which on the main sphere is differentiable
and holomorphic, takes the values of a holomorphic automorphism `Φ` at `e₀, e₁, e₂`, and has
`Φ⁻¹ ∘ w` within `1/50` of the identity, is `Φ` on the main sphere. -/
theorem p1nc_main_eq_aut (Φ : HolAutS2) {w : S22 → S2}
    (hd : ∀ y : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (w ∘ Sum.inl) y)
    (hcr : ∀ y : S2, twoSpheres.dbar jStd w (Sum.inl y : S22) = 0)
    (hc : ∀ y : S2, ‖(Φ.ψ (w (Sum.inl y)) : E3) - (y : E3)‖ < p1HolEps)
    (hfix : ∀ i, w (Sum.inl (pt i)) = Φ.φ (pt i)) (y : S2) : w (Sum.inl y) = Φ.φ y :=
  congrFun (p1_hol_aut_eq Φ (w := w ∘ Sum.inl) hd
    (funext fun y => (p1nc_dbar_inl w y).symm.trans (hcr y)) hc hfix) y

/-- On the ghost sphere, `exp_{u₀}(η) = φ⁻¹ ∘ η` for the local addition `p1NLoc`, `φ` the chart
of `S²` at `e₂`. -/
theorem p1nc_pre_inr (η : Section E2 twoSpheres) (y : S2) :
    p1NPre p1NLoc η (Sum.inr y) =
      (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm (η (Sum.inr y)) := by
  have hs : (pt 2 : S2) ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := mem_extChartAt_source _
  have hc := p1lCen_of_chart_lt hs (by rw [gwIso_extChartAt_self, norm_zero]; exact one_pos)
  change p1NLoc.ex ⟨(pt 2 : S2), η (Sum.inr y)⟩ = _
  rw [p1NLoc_chart hs hc, gwIso_extChartAt_self, zero_add, tangentCoordChange_self hs]

/-- **The ghost sphere**: for the local addition `p1NLoc`, if `η` is continuous on the ghost
sphere and `exp_{u₀}(η)` is differentiable and holomorphic there off the nodal point, then `η`
is constant on the ghost sphere. -/
theorem p1nc_ghost_const {η : Section E2 twoSpheres}
    (hc : Continuous fun y : S2 => η (Sum.inr y))
    (hd : ∀ y : S2, y ≠ pt 2 →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NPre p1NLoc η ∘ Sum.inr) y)
    (hcr : ∀ y : S2, y ≠ pt 2 → twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inr y : S22) = 0)
    (y : S2) : η (Sum.inr y) = η (Sum.inr (pt 2)) := by
  set φ := extChartAt 𝓘(ℝ, E2) (pt 2 : S2) with hφ
  set g : S2 → S2 := p1NPre p1NLoc η ∘ Sum.inr with hg
  set ζ : S2 → E2 := fun y => η (Sum.inr y) with hζ
  have hgy : ∀ y, g y = φ.symm (ζ y) := fun y => p1nc_pre_inr η y
  have hgs : ∀ y, g y ∈ φ.source := fun y => by
    rw [hgy]; exact φ.map_target (by rw [hφ, S2_target]; trivial)
  have hζg : ζ = φ ∘ g := funext fun y => by
    change ζ y = φ (g y)
    rw [hgy]
    exact (φ.right_inv (by rw [hφ, S2_target]; trivial)).symm
  have hφd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ (g y) := fun y =>
    (contMDiffAt_extChartAt' (n := ∞) (by have := hgs y; rwa [hφ, extChartAt_source] at this)
      ).mdifferentiableAt (by simp)
  obtain ⟨b, hb, hJ⟩ := S2DegLin.s2J_rot_const (pt 2 : S2)
  set J₀ : E2 →L[ℝ] E2 := b • s2Rot with hJ₀
  have hJJ : ∀ w, J₀ (J₀ w) = -w := fun w => by
    have h := congrArg (fun L : E2 →L[ℝ] E2 => L w) s2Rot_sq
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply] at h
    simp only [hJ₀, smul_apply, map_smul, smul_smul, h]
    rw [← sq, hb, one_smul]
  have hmd : ∀ y, y ≠ pt 2 → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ζ y := fun y hy => by
    rw [hζg]; exact (hφd y).comp y (hd y hy)
  have hder : ∀ y, y ≠ pt 2 → ∀ w, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ζ y w =
      tangentCoordChange 𝓘(ℝ, E2) (g y) (pt 2 : S2) (g y)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y w) := fun y hy w => by
    have h := mfderiv_comp y (hφd y) (hd y hy)
    rw [← hζg, mfderiv_extChartAt_eq_tcc (pt 2 : S2) (hgs y)] at h
    exact congrArg (fun L : E2 →L[ℝ] E2 => L w) h
  refine eq_const_of_holo_off_pt2 (η := ζ) hc hmd J₀ hJJ (fun y hy w => ?_) y
  have hcr' : sphere3.dbar jStd g y = 0 := (p1nc_dbar_inr (p1NPre p1NLoc η) y).symm.trans (hcr y hy)
  refine (hder y hy (jStdMap y w)).trans ?_
  rw [p1nc_holo_at hcr']
  refine (p1k_tcc_j (hgs y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y w)).trans ?_
  rw [hJ]
  exact congrArg J₀ (hder y hy w).symm

/-- **The zeros over `a = 0` are the centres of the stratum.**  Let `η` have matching values
at the node, and let `c' ∈ Conf₃`.  If `exp_{u₀}(η)` is differentiable and holomorphic on the
main sphere, takes the values `c'ᵢ` at `eᵢ` and `M_{c'}⁻¹ ∘ exp_{u₀}(η)` is within `1/50` of the
identity there, and if on the ghost sphere `η` is continuous and `exp_{u₀}(η)` is differentiable
and holomorphic off the nodal point, then `exp_{u₀}(η) = u_{c'}`, and the map of the chart at
the centre `c` is `M_c ∘ u_{c'}`. -/
theorem p1nc_zero_eq_centre (c c' : p1Conf3) {η : Section E2 twoSpheres}
    (hm : IsMatchingSection twoSpheres η)
    (hd : ∀ y : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NPre p1NLoc η ∘ Sum.inl) y)
    (hcr : ∀ y : S2, twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inl y : S22) = 0)
    (hc : ∀ y : S2, ‖(p1MobInv c' (p1NPre p1NLoc η (Sum.inl y)) : E3) - (y : E3)‖ < p1HolEps)
    (hfix : ∀ i, p1NPre p1NLoc η (Sum.inl (pt i)) = p1Pt c' i)
    (hgc : Continuous fun y : S2 => η (Sum.inr y))
    (hgd : ∀ y : S2, y ≠ pt 2 →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NPre p1NLoc η ∘ Sum.inr) y)
    (hgcr : ∀ y : S2, y ≠ pt 2 →
      twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inr y : S22) = 0) :
    p1NPre p1NLoc η = p1NCentreU c' ∧ p1NMap0 p1NLoc c η = p1Mob c ∘ p1NCentreU c' := by
  have hmain : ∀ y : S2, p1NPre p1NLoc η (Sum.inl y) = p1Mob c' y :=
    p1nc_main_eq_aut (p1MobAut c') hd hcr hc (fun i => by rw [hfix i]; exact (p1Mob_eval c' i).symm)
  have h1 : p1NPre p1NLoc η = p1NCentreU c' := by
    funext x
    rcases x with y | y
    · exact hmain y
    · have hy := p1nc_ghost_const hgc hgd hgcr y
      have e : p1NPre p1NLoc η (Sum.inr y) = p1NPre p1NLoc η (Sum.inr (pt 2)) := by
        change p1NLoc.ex ⟨(pt 2 : S2), η (Sum.inr y)⟩ = p1NLoc.ex ⟨(pt 2 : S2), η (Sum.inr (pt 2))⟩
        rw [hy]
      rw [e, ← p1NPre_matching p1NLoc hm, hmain]
      rfl
  exact ⟨h1, congrArg (fun f : twoSpheres.S → S2 => p1Mob c ∘ f) h1⟩

/-- **The zero with the values of the centre at the special points is the centre.**  Let `η`
have matching values at the node and vanish at `e₀`, at the stabilization point `σ = e₁` and at
the nodal point `e₂` of the main sphere.  If `exp_{u₀}(η)` is differentiable and holomorphic on
the main sphere and within `1/50` of the identity there, and if on the ghost sphere `η` is
continuous and `exp_{u₀}(η)` is differentiable and holomorphic off the nodal point, then
`η = 0`. -/
theorem p1nc_eta_eq_zero {η : Section E2 twoSpheres} (hm : IsMatchingSection twoSpheres η)
    (hz : ∀ i, η (Sum.inl (pt i)) = 0)
    (hd : ∀ y : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NPre p1NLoc η ∘ Sum.inl) y)
    (hcr : ∀ y : S2, twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inl y : S22) = 0)
    (hc : ∀ y : S2, ‖(p1NPre p1NLoc η (Sum.inl y) : E3) - (y : E3)‖ < p1HolEps)
    (hgc : Continuous fun y : S2 => η (Sum.inr y))
    (hgd : ∀ y : S2, y ≠ pt 2 →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NPre p1NLoc η ∘ Sum.inr) y)
    (hgcr : ∀ y : S2, y ≠ pt 2 →
      twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inr y : S22) = 0) : η = 0 := by
  have hid : (p1NPre p1NLoc η ∘ Sum.inl : S2 → S2) = id :=
    p1_hol_eq_id hd (funext fun y => (p1nc_dbar_inl (p1NPre p1NLoc η) y).symm.trans (hcr y)) hc
      (fun i => by
        change p1NLoc.ex ⟨(pt i : S2), η (Sum.inl (pt i))⟩ = pt i
        rw [hz i]; exact p1NLoc.ex_zero (pt i))
  have hinj : ∀ (q : S2) (v : E2), p1NLoc.ex ⟨q, v⟩ = q → v = 0 := fun q v hv => by
    have h := (p1NLoc.embedding q).injective
      (a₁ := ⟨v, by rw [p1NLoc_O]; trivial⟩) (a₂ := ⟨0, p1NLoc.zero_mem q⟩)
      (hv.trans (p1NLoc.ex_zero q).symm)
    exact congrArg Subtype.val h
  funext x
  rcases x with y | y
  · exact hinj y _ (congrFun hid y)
  · have hy := p1nc_ghost_const hgc hgd hgcr y
    have h2 : (η (Sum.inl (pt 2)) : E2) = η (Sum.inr (pt 2)) := hm _ _ rfl
    rw [hy, ← h2, hz 2]
    rfl

/-- **The hypotheses of `p1nc_eta_eq_zero` are satisfiable**: `η = 0`. -/
theorem p1nc_eta_eq_zero_hyps :
    IsMatchingSection twoSpheres (0 : Section E2 twoSpheres) ∧
      (∀ i, (0 : Section E2 twoSpheres) (Sum.inl (pt i)) = 0) ∧
      (∀ y : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NPre p1NLoc 0 ∘ Sum.inl) y) ∧
      (∀ y : S2, twoSpheres.dbar jStd (p1NPre p1NLoc 0) (Sum.inl y : S22) = 0) ∧
      (∀ y : S2, ‖(p1NPre p1NLoc 0 (Sum.inl y) : E3) - (y : E3)‖ < p1HolEps) ∧
      (Continuous fun y : S2 => (0 : Section E2 twoSpheres) (Sum.inr y)) ∧
      (∀ y : S2, y ≠ pt 2 →
        MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NPre p1NLoc 0 ∘ Sum.inr) y) ∧
      ∀ y : S2, y ≠ pt 2 → twoSpheres.dbar jStd (p1NPre p1NLoc 0) (Sum.inr y : S22) = 0 := by
  rw [p1NPre_zero]
  refine ⟨fun _ _ _ => rfl, fun _ => rfl, fun y => mdifferentiableAt_id, fun y => ?_, fun y => ?_,
    continuous_const, fun y _ => mdifferentiableAt_const, fun y _ => ?_⟩
  · exact congrFun p1nc_dbar_fold _
  · change ‖((y : S2) : E3) - (y : E3)‖ < p1HolEps
    rw [sub_self, norm_zero]; exact p1HolEps_pos
  · exact congrFun p1nc_dbar_fold _

end Zeros

end GWMemoir
