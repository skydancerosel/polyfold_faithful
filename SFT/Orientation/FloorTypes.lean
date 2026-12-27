import SFT.Orientation.FloorPoints
import SFT.Orientation.ConstraintNormal
import SFT.Filler.SectionMap

/-!
# The constraints of a chart as constraints of a floor

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11.1 and §18.3.

In a chart near a building every point `z` with a constraint has an equation `eqn (w, l)` with two real components (`ConstraintType`), `w` the value of the map at `z` and `l` the level of the floor. For the points on trivial cylinders it
contains the level, for the other points it does not.

* `ConstraintType.normalL`: the linear map `L_z`; `ConstraintType.normalD_eq`: the derivative of the equation in the direction `(η, r)` is `L_z (η - r (1, 0))`.
* `ConstraintType.normalL_one`: `L_z (1, 0) = 0` for the equations without the level.
* **`PointCon.ofTypes`**: so these constraints have the form of `PointCon`.
* **`PointCon.ofTypes_isTransversal`**: transversality is that the equation has an invertible derivative on `T_zS`, with the level fixed.
* `FloorLevels.single`: the case of one floor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open Filler (cvT cvT_apply)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

namespace ConstraintType

variable {N : ℕ} {φ : Q → RN N} {ℛ : RN N → RN N} (D : ConstraintType (E := E) φ ℛ)

/-- **The linear map `L_z`** of a constraint, at the value `w` and the level `l`. -/
def normalL (w : ℝ × RN N) (l : ℝ) : (ℝ × (Fin N → ℝ)) →L[ℝ] D.tgt := D.normalD w l ∘L .inl ℝ (ℝ × RN N) ℝ ∘L (cvT N : (ℝ × (Fin N → ℝ)) →L[ℝ] ℝ × RN N)

/-- **The derivative of the equation** in the direction `(η, r)` is `L_z (η - r (1, 0))`. -/
theorem normalD_eq {w : ℝ × RN N} (hw : w.2 ∈ D.C.ψ.source) (l : ℝ) (η : ℝ × (Fin N → ℝ)) (r : ℝ) : D.normalD w l (cvT N η, r) = D.normalL w l (η - (r, 0)) := by
  have h1 : (cvT N η, r) = ((cvT N (η - (r, 0)), (0 : ℝ)) : (ℝ × RN N) × ℝ) + r • ((1, 0), 1) := by
    rw [map_sub]
    refine Prod.ext ?_ ?_
    · change cvT N η = cvT N η - cvT N (r, 0) + r • ((1 : ℝ), (0 : RN N))
      have h2 : cvT N (r, 0) = r • ((1 : ℝ), (0 : RN N)) := by
        rw [cvT_apply]; exact Prod.ext (mul_one r).symm ((map_zero _).trans (smul_zero r).symm)
      rw [h2, sub_add_cancel]
    · change r = 0 + r * 1; rw [zero_add, mul_one]
  rw [h1, map_add, map_smul, D.normalD_shift hw, smul_zero, add_zero]; rfl

/-- **`L_z (1, 0) = 0`** for an equation which does not contain the level. -/
theorem normalL_one (h : D.lev = none) {w : ℝ × RN N} (hw : w.2 ∈ D.C.ψ.source) (l : ℝ) : D.normalL w l (1, 0) = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => ((w.1 + s, w.2), l)) (((1 : ℝ), (0 : RN N)), (0 : ℝ)) 0 := (((hasDerivAt_id (0 : ℝ)).const_add w.1).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
  have e0 : ((w.1 + 0, w.2), l) = (w, l) := by rw [add_zero]
  have h0 : HasFDerivAt (fun q : (ℝ × RN N) × ℝ => D.eqn q.1 q.2) (D.normalD w l) ((w.1 + 0, w.2), l) := by rw [e0]; exact D.hasFDerivAt_eqn hw l
  have h2 : HasDerivAt (fun s : ℝ => D.eqn (w.1 + s, w.2) l) (D.normalD w l ((1, 0), 0)) 0 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((w.1 + s, w.2), l)) (l := fun q : (ℝ × RN N) × ℝ => D.eqn q.1 q.2) (0 : ℝ) h0 h1
  have h3 : (fun s : ℝ => D.eqn (w.1 + s, w.2) l) = fun _ => D.eqn w l := funext fun s => by rw [eqn, eqn, D.dev_none h, D.dev_none h]
  rw [h3] at h2
  have h4 := h2.unique (hasDerivAt_const _ _)
  have e : cvT N (1, 0) = ((1 : ℝ), (0 : RN N)) := by rw [cvT_apply]; exact Prod.ext rfl (map_zero _)
  change D.normalD w l (cvT N (1, 0), 0) = 0
  rw [e]; exact h4

end ConstraintType

variable {X : NodedSurface} {W : EndSystem X} {I : Type} [Fintype I] {𝓁 : FloorLevels W I} {P : Type} {N : ℕ} {φ : Q → RN N} {ℛ : RN N → RN N}

/-- **The constraints of a chart** at the points `z_p`, as constraints of the floors. `w_p` is the value of the map at `z_p`, `l_p` the level of its floor. -/
def PointCon.ofTypes (type : P → ConstraintType (E := E) φ ℛ) (pt : P → X.S) (inj : Injective pt) (off : ∀ p, pt p ∉ W.pts) (anchor : ∀ p i, pt p ∉ 𝓁.Υ i) (w : P → ℝ × RN N) (l : P → ℝ) (hw : ∀ p, (w p).2 ∈ (type p).C.ψ.source)
    (hcyl : ∀ p, pt p ∉ 𝓁.cyl → (type p).lev = none) : PointCon 𝓁 (Fin N) P fun p => (type p).tgt where
  pt := pt
  inj := inj
  off := off
  anchor := anchor
  L p := (type p).normalL (w p) (l p)
  inv p hp := (type p).normalL_one (hcyl p hp) (hw p) (l p)

/-- **Transversality**: `T_{z_p}S → N_p` is an isomorphism, if the equation at `z_p`, along the map and with the level fixed, has an invertible derivative. -/
theorem PointCon.ofTypes_isTransversal {type : P → ConstraintType (E := E) φ ℛ} {pt : P → X.S} {inj : Injective pt} {off : ∀ p, pt p ∉ W.pts} {anchor : ∀ p i, pt p ∉ 𝓁.Υ i} {l : P → ℝ} {a : X.S → ℝ} {u : X.S → Q}
    {hw : ∀ p, (a (pt p), φ (u (pt p))).2 ∈ (type p).C.ψ.source} {hcyl : ∀ p, pt p ∉ 𝓁.cyl → (type p).lev = none} (hφ : ∀ p, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN N) (fun y => (a y, φ (u y))) (pt p))
    (h : ∀ p, Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, (type p).tgt) (fun y => (type p).eqn (a y, φ (u y)) (l p)) (pt p))) :
    (PointCon.ofTypes type pt inj off anchor (fun p => (a (pt p), φ (u (pt p)))) l hw hcyl).IsTransversal (fun q => crdN N (φ q)) a u := fun p => by
  let f : X.S → ℝ × RN N := fun y => (a y, φ (u y))
  have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, (ℝ × RN N) × ℝ) (fun y => (f y, l p)) (pt p) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN N) f (pt p) : E2 →L[ℝ] ℝ × RN N).prod 0) := by
    have e1 := (ContinuousLinearMap.inl ℝ (ℝ × RN N) ℝ).hasFDerivAt (x := f (pt p)) |>.add_const ((0 : ℝ × RN N), l p) |>.hasMFDerivAt.comp (pt p) (hφ p).hasMFDerivAt
    refine (e1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_mfderiv ?_
    · exact Prod.ext (add_zero _).symm (zero_add _).symm
    · exact ContinuousLinearMap.ext fun v => rfl
  have h2 := ((type p).hasFDerivAt_eqn (hw p) (l p)).hasMFDerivAt.comp (pt p) h1
  have h3 : ∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, (type p).tgt) (fun y => (type p).eqn (a y, φ (u y)) (l p)) (pt p) : E2 →L[ℝ] (type p).tgt) v = (type p).normalD (f (pt p)) (l p) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN N) f (pt p) : E2 →L[ℝ] ℝ × RN N) v, 0) := fun v =>
    congrArg (fun T : E2 →L[ℝ] (type p).tgt => T v) h2.mfderiv
  -- the map in the coordinates of `ℝᴺ`
  let S : (ℝ × RN N) →L[ℝ] ℝ × (Fin N → ℝ) := ((cvT N).symm : (ℝ × RN N) ≃L[ℝ] ℝ × (Fin N → ℝ))
  have h4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin N → ℝ)) (ambMap (fun q => crdN N (φ q)) a u) (pt p) (S ∘L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN N) f (pt p) : E2 →L[ℝ] ℝ × RN N)) :=
    S.hasFDerivAt.hasMFDerivAt.comp (pt p) (hφ p).hasMFDerivAt
  have h5 : ∀ v, (PointCon.ofTypes type pt inj off anchor (fun p => (a (pt p), φ (u (pt p)))) l hw hcyl).tan (fun q => crdN N (φ q)) a u p v = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, (type p).tgt) (fun y => (type p).eqn (a y, φ (u y)) (l p)) (pt p) : E2 →L[ℝ] (type p).tgt) v := fun v => by
    rw [h3]
    change (type p).normalD (f (pt p)) (l p) (cvT N ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin N → ℝ)) (ambMap (fun q => crdN N (φ q)) a u) (pt p) : E2 →L[ℝ] _) v), 0) = _
    rw [h4.mfderiv]
    change (type p).normalD (f (pt p)) (l p) (cvT N ((cvT N).symm _), 0) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]; rfl
  exact (funext h5 : ⇑((PointCon.ofTypes type pt inj off anchor (fun p => (a (pt p), φ (u (pt p)))) l hw hcyl).tan (fun q => crdN N (φ q)) a u p) = _) ▸ h p

/-- **One floor without trivial cylinders**, with a given set of anchors. -/
def FloorLevels.single (Υ : Finset X.S) (hΥ : Υ.Nonempty) (off : ∀ x ∈ Υ, x ∉ W.pts) : FloorLevels W Unit where
  fl _ := ()
  clopen i := by rw [show (fun _ : X.S => ()) ⁻¹' {i} = univ from eq_univ_of_forall fun _ => rfl]; exact isClopen_univ
  pair _ _ _ := rfl
  Υ _ := Υ
  nonempty _ := hΥ
  floor _ _ _ := rfl
  off _ := off
  cyl := ∅
  cyl_clopen := isClopen_empty
  cyl_pair _ _ _ := Iff.rfl
  cyl_anchor _ _ _ := notMem_empty _

end SFT
