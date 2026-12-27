import SFT.Building.GoodData

/-!
# The derivative of the constraints of a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

In a chart near a building the points `z ∈ Ξ` carry constraints with targets `N_z` of dimension two. At a parameter `p` they are `eqn (ũ (z), ℓ_i (ũ))`, `ℓ_i` the level of the floor of `z` (`BuildingFamily.conFun_xiZero`); they contain neither the parameters `v` of the complex structure nor the gluing parameters.
Here are the two facts about the derivative `e_z η = N_z-derivative of eqn in the direction (η (z), ℓ_i η)` which are used for the orientations.

* `ConstraintType.normalD`: the derivative of `eqn` at `(w, l)`.
* **`ConstraintType.normalD_shift`**: it is zero on the shift, `((1, 0), 1) ↦ 0`, also for the constraints on trivial cylinders, which contain the level.
* **`ConstraintType.normalD_bijective`**: if the map is transversal to the constraint at `z`, with the level fixed, then `T_zS → N_z` is an isomorphism. `ConstraintType.finrank_normal`: `N_z` has dimension two, for both kinds of constraints.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

namespace ConstraintType

variable {N : ℕ} {φ : Q → RN N} {ℛ : RN N → RN N} (D : ConstraintType (E := E) φ ℛ)

/-- **The derivative of the equation of a constraint** at the value `w` and the level `l`. -/
def normalD (w : ℝ × RN N) (l : ℝ) : ((ℝ × RN N) × ℝ) →L[ℝ] D.tgt := fderiv ℝ (fun q : (ℝ × RN N) × ℝ => D.eqn q.1 q.2) (w, l)

theorem hasFDerivAt_eqn {w : ℝ × RN N} (hw : w.2 ∈ D.C.ψ.source) (l : ℝ) : HasFDerivAt (fun q : (ℝ × RN N) × ℝ => D.eqn q.1 q.2) (D.normalD w l) (w, l) :=
  ((D.contDiffAt_eqn (q := (w, l)) hw).differentiableAt (by simp)).hasFDerivAt

/-- **The shift is in the kernel**: `((1, 0), 1) ↦ 0`. -/
theorem normalD_shift {w : ℝ × RN N} (hw : w.2 ∈ D.C.ψ.source) (l : ℝ) : D.normalD w l ((1, 0), 1) = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => ((w.1 + s, w.2), l + s)) (((1 : ℝ), (0 : RN N)), (1 : ℝ)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_add w.1).prodMk (hasDerivAt_const _ _)).prodMk ((hasDerivAt_id (0 : ℝ)).const_add l)
  have e0 : ((w.1 + 0, w.2), l + 0) = (w, l) := by rw [add_zero, add_zero]
  have h0 : HasFDerivAt (fun q : (ℝ × RN N) × ℝ => D.eqn q.1 q.2) (D.normalD w l) ((w.1 + 0, w.2), l + 0) := by rw [e0]; exact D.hasFDerivAt_eqn hw l
  have h2 : HasDerivAt (fun s : ℝ => D.eqn (w.1 + s, w.2) (l + s)) (D.normalD w l ((1, 0), 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((w.1 + s, w.2), l + s)) (l := fun q : (ℝ × RN N) × ℝ => D.eqn q.1 q.2) (0 : ℝ) h0 h1
  have h3 : (fun s : ℝ => D.eqn (w.1 + s, w.2) (l + s)) = fun _ => D.eqn w l := funext fun s => D.eqn_shift w l s
  rw [h3] at h2
  exact h2.unique (hasDerivAt_const _ _)

theorem finrank_normal : Module.finrank ℝ D.tgt = 2 := D.finrank_tgt

/-- **Transversality**: if `f` is differentiable at `x`, with values near the constraint, and `y ↦ eqn (f y) l` has an invertible derivative, then `v ↦ normalD (df v, 0)` is an isomorphism `T_zS → N_z`. -/
theorem normalD_bijective {f : E2 → ℝ × RN N} {x : E2} (hf : DifferentiableAt ℝ f x) (hw : (f x).2 ∈ D.C.ψ.source) (l : ℝ) (h : Bijective (fderiv ℝ (fun y => D.eqn (f y) l) x)) :
    Bijective fun v : E2 => D.normalD (f x) l (fderiv ℝ f x v, 0) := by
  have h1 : HasFDerivAt (fun y => (f y, l)) ((fderiv ℝ f x).prod 0) x := hf.hasFDerivAt.prodMk (hasFDerivAt_const l x)
  have h2 : HasFDerivAt (fun y => D.eqn (f y) l) ((D.normalD (f x) l).comp ((fderiv ℝ f x).prod 0)) x := HasFDerivAt.comp (f := fun y => (f y, l)) (g := fun q : (ℝ × RN N) × ℝ => D.eqn q.1 q.2) x (D.hasFDerivAt_eqn hw l) h1
  rw [h2.fderiv] at h
  exact h

end ConstraintType

end SFT
