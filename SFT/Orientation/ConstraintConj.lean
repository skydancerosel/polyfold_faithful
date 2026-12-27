import SFT.Orientation.ConstraintPoints

/-!
# Change of the parameters and of the values of the constraints

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4.

The orientation `constrOr` of the operator `(v, x) ↦ B v + D x` on `ker e`, `e : V × E → N`, is natural in the space `V` of parameters and in the space `N` of values.

* **`constrOr_conj`**: for isomorphisms `δ : V ≃ V'` and `η : N ≃ N'` with `e' (δ v, x) = η (e (v, x))` and `B' δ = B`, the isomorphism `ker e ≃ ker e'` takes `constrOr` for `(κ, ν)` to `constrOr` for `(δ κ, η ν)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation

variable {E F V V' N N' X X' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] [CompleteSpace N']
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']

variable {e : (V × E) →L[ℝ] N} {e' : (V' × E) →L[ℝ] N'} (c : ConstraintCut e X) (c' : ConstraintCut e' X') {B : V →L[ℝ] F} {B' : V' →L[ℝ] F} {D : FredholmOp E F} (δ : V ≃L[ℝ] V') (η : N ≃L[ℝ] N')

/-- The description of `ker e'` by the space `X` of `ker e`. -/
def conjCut (he : ∀ w : V × E, e' (δ w.1, w.2) = η (e w)) : ConstraintCut e' X where
  toE := (δ.prodCongr (ContinuousLinearEquiv.refl ℝ E)).symm.trans (c.toE.trans (η.prodCongr (ContinuousLinearEquiv.refl ℝ X)))
  fst_eq w := by
    change η (c.toE (δ.symm w.1, w.2)).1 = e' w
    rw [c.fst_eq, ← he]
    exact congrArg e' (Prod.ext (δ.apply_symm_apply w.1) rfl)

variable {δ η}

theorem conjCut_incl (he : ∀ w : V × E, e' (δ w.1, w.2) = η (e w)) (x : X) : (conjCut c δ η he).incl x = (δ (c.incl x).1, (c.incl x).2) := by
  change (δ (c.toE.symm (η.symm 0, x)).1, (c.toE.symm (η.symm 0, x)).2) = _
  rw [map_zero]; rfl

/-- **The isomorphism `ker e ≃ ker e'`**, `(v, x) ↦ (δ v, x)`. -/
def conjE (he : ∀ w : V × E, e' (δ w.1, w.2) = η (e w)) : X ≃L[ℝ] X' := (conjCut c δ η he).change c'

theorem incl_conjE (he : ∀ w : V × E, e' (δ w.1, w.2) = η (e w)) (x : X) : c'.incl (conjE c c' he x) = (δ (c.incl x).1, (c.incl x).2) := by
  rw [conjE, ConstraintCut.incl_change, conjCut_incl]

theorem conjE_op (he : ∀ w : V × E, e' (δ w.1, w.2) = η (e w)) (hB : ∀ v, B' (δ v) = B v) (x : X) : (c'.op B' D).1 (conjE c c' he x) = ContinuousLinearEquiv.refl ℝ F ((c.op B D).1 x) := by
  change plusOp B' D (c'.incl (conjE c c' he x)) = plusOp B D (c.incl x)
  rw [incl_conjE, plusOp_apply, plusOp_apply, hB]

/-- **The orientation is natural in the parameters and in the values of the constraints.** -/
theorem constrOr_conj (he : ∀ w : V × E, e' (δ w.1, w.2) = η (e w)) (hB : ∀ v, B' (δ v) = B v) (hδ : ∀ v, (zK V').1 (δ v) = ContinuousLinearEquiv.refl ℝ PUnit.{1} ((zK V).1 v))
    (hη : ∀ v, (zK N').1 (η v) = ContinuousLinearEquiv.refl ℝ PUnit.{1} ((zK N).1 v)) (κ : Or (zK V)) (ν : Or (zK N)) (o : Or D) :
    conjOr (conjE c c' he) (ContinuousLinearEquiv.refl ℝ F) (conjE_op c c' he hB) (constrOr c B κ ν o) =
      constrOr c' B' (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) hδ κ) (conjOr η (ContinuousLinearEquiv.refl ℝ PUnit.{1}) hη ν) o := by
  let c₁ := conjCut c δ η he
  have h1 : ∀ x, (c₁.op B' D).1 (ContinuousLinearEquiv.refl ℝ X x) = ContinuousLinearEquiv.refl ℝ F ((c.op B D).1 x) := fun x => by
    change plusOp B' D (c₁.incl x) = plusOp B D (c.incl x)
    rw [conjCut_incl, plusOp_apply, plusOp_apply, hB]
  have key : constrOr c₁ B' (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) hδ κ) (conjOr η (ContinuousLinearEquiv.refl ℝ PUnit.{1}) hη ν) o =
      conjOr (ContinuousLinearEquiv.refl ℝ X) (ContinuousLinearEquiv.refl ℝ F) h1 (constrOr c B κ ν o) := by
    refine constrOr_eq_of ?_
    have q1 : ∀ v, (prodOp (zK N') (c₁.op B' D)).1 (η.prodCongr (ContinuousLinearEquiv.refl ℝ X) v) = (ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ F) ((prodOp (zK N) (c.op B D)).1 v) := fun v => Prod.ext rfl (h1 v.2)
    have i : ∀ v, D.1 (ContinuousLinearEquiv.refl ℝ E v) = ContinuousLinearEquiv.refl ℝ F (D.1 v) := fun _ => rfl
    have q2 : ∀ v, (prodOp (zK V') D).1 (δ.prodCongr (ContinuousLinearEquiv.refl ℝ E) v) = (ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ F) ((prodOp (zK V) D).1 v) := fun _ => rfl
    have s1 := conj_sumRay _ _ hη _ _ h1 q1 ν (constrOr c B κ ν o)
    have s2 := conj_sumRay _ _ hδ _ _ i q2 κ o
    rw [conjOr_refl] at s2
    rw [← s1, ← s2, constrOr_spec, ← glue_eq_conjOr (near_of_eq q1), ← glue_eq_conjOr (near_of_eq q2), glue_glue _ _ ((c.near B D).trans (near_of_eq q1)), glue_glue _ _ ((near_of_eq q2).trans (c₁.near B' D))]
    refine glue_congr _ _ (fun w => ?_) (fun _ => rfl) _
    change (η.prodCongr (ContinuousLinearEquiv.refl ℝ X)) (c.toE w) = (η.prodCongr (ContinuousLinearEquiv.refl ℝ X)) (c.toE (δ.symm (δ w.1), w.2))
    rw [δ.symm_apply_apply]
  have h3 := constrOr_change c₁ c' B' (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) hδ κ) (conjOr η (ContinuousLinearEquiv.refl ℝ PUnit.{1}) hη ν) o
  rw [key, conjOr_conjOr_congr h1 (c₁.change_op c' B' D) (conjE_op c c' he hB) (fun _ => rfl) (fun _ => rfl)] at h3
  exact h3

end SFT.Orientation
