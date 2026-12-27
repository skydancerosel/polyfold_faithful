import SFT.Orientation.ConstraintOr

/-!
# Independence of the additional points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §5.10.

A chart of the space of maps near a building uses additional points which make the domain stable; each of them has a constraint of codimension two and gives two more parameters of the domain. This file shows that the orientation `constrOr` does not depend on them.

Let `(V, N, e, B)` be the parameters, the constraints and the variation for the smaller set of points, and `(K × V, M × N, (f, e ∘ Θ), B ∘ snd + D C)` those for the larger set, where

  `Θ ((k, v), x) = (v, x + C (k, v))`.

`K` are the variations which only move the new points, `C (k, v) = Tu · X`, `X` the vector field which moves the new points back, and `f` is the derivative of the new constraints. If `a k = f ((k, 0), - C (k, 0))` is an isomorphism `K ≃ M`, then `Θ` is an isomorphism from the kernel for the larger set to the kernel for the smaller set, and it takes the orientation to the orientation. At the new point `z`, `K = T_zS`, `M = N_z`, and `a` is `± du(z)`; since `dim T_zS = 2`, the sign does not matter for the orientation.

* `sumK κ κ'`: the orientation of `V × V'`; `conjOr_assocK`.
* **`constrOr_points`**: the independence of the additional points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E F V N X X' K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]

theorem conjOr_undo {A : X ≃L[ℝ] X'} {A' : X' ≃L[ℝ] X} {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] {Γ : F ≃L[ℝ] F'} {Γ' : F' ≃L[ℝ] F} {T : FredholmOp X F} {T' : FredholmOp X' F'}
    (h : ∀ v, T'.1 (A v) = Γ (T.1 v)) (h' : ∀ v, T.1 (A' v) = Γ' (T'.1 v)) (hA : ∀ v, A' (A v) = v) (hΓ : ∀ v, Γ' (Γ v) = v) (r : Or T) : conjOr A' Γ' h' (conjOr A Γ h r) = r := by
  have i : ∀ v, T.1 (ContinuousLinearEquiv.refl ℝ X v) = ContinuousLinearEquiv.refl ℝ F (T.1 v) := fun _ => rfl
  rw [conjOr_conjOr_congr h h' i hA hΓ, conjOr_refl]

/-! ## 1. Orientations of products of finite-dimensional spaces -/

/-- `0 × 0 ≃ 0`. -/
def zeroE : (PUnit.{1} × PUnit.{1}) ≃L[ℝ] PUnit.{1} := ContinuousLinearEquiv.equivOfInverse 0 0 (fun _ => rfl) (fun _ => rfl)

theorem sumK_spec' (w : K × V) : (zK (K × V)).1 (ContinuousLinearEquiv.refl ℝ (K × V) w) = zeroE ((prodOp (zK K) (zK V)).1 w) := rfl

/-- **The orientation of `K × V`**, that of `K` first. -/
def sumK (κ : Or (zK K)) (κ' : Or (zK V)) : Or (zK (K × V)) := conjOr (ContinuousLinearEquiv.refl ℝ (K × V)) zeroE sumK_spec' (sumRay κ κ')

variable (F) in
/-- `0 × F ≃ 0 × (0 × F)`. -/
def tgtE : (PUnit.{1} × F) ≃L[ℝ] (PUnit.{1} × (PUnit.{1} × F)) := punitE (PUnit.{1} × F)

theorem assocK_spec (T : FredholmOp X F) (w : (K × V) × X) : (prodOp (zK K) (prodOp (zK V) T)).1 (ContinuousLinearEquiv.prodAssoc ℝ K V X w) = tgtE F ((prodOp (zK (K × V)) T).1 w) := rfl

/-- `sumK κ κ' ⊕ r = κ ⊕ (κ' ⊕ r)`. -/
theorem conjOr_assocK {T : FredholmOp X F} (κ : Or (zK K)) (κ' : Or (zK V)) (r : Or T) :
    conjOr (ContinuousLinearEquiv.prodAssoc ℝ K V X) (tgtE F) (assocK_spec T) (sumRay (sumK κ κ') r) = sumRay κ (sumRay κ' r) := by
  have a : ∀ v, (prodOp (zK K) (prodOp (zK V) T)).1 (ContinuousLinearEquiv.prodAssoc ℝ K V X v) = ContinuousLinearEquiv.prodAssoc ℝ PUnit.{1} PUnit.{1} F ((prodOp (prodOp (zK K) (zK V)) T).1 v) := fun _ => rfl
  have i : ∀ v, T.1 (ContinuousLinearEquiv.refl ℝ X v) = ContinuousLinearEquiv.refl ℝ F (T.1 v) := fun _ => rfl
  have b : ∀ v, (prodOp (zK (K × V)) T).1 ((ContinuousLinearEquiv.refl ℝ (K × V)).prodCongr (ContinuousLinearEquiv.refl ℝ X) v) = zeroE.prodCongr (ContinuousLinearEquiv.refl ℝ F) ((prodOp (prodOp (zK K) (zK V)) T).1 v) := fun _ => rfl
  have h := conj_sumRay _ _ sumK_spec' _ _ i b (sumRay κ κ') r
  rw [conjOr_refl] at h
  rw [sumK, ← h, conjOr_conjOr_congr b (assocK_spec T) a (fun _ => rfl) (fun _ => rfl), sumRay_assoc]

theorem sumK_sgn_left (κ : Or (zK K)) (κ' : Or (zK V)) (n : ℕ) : sumK (sgn n κ) κ' = sgn n (sumK κ κ') := by rw [sumK, sumRay_sgn_left, conjOr_sgn, sumK]
theorem sumK_sgn_right (κ : Or (zK K)) (κ' : Or (zK V)) (n : ℕ) : sumK κ (sgn n κ') = sgn n (sumK κ κ') := by rw [sumK, sumRay_sgn_right, conjOr_sgn, sumK]

/-! ## 2. The additional points -/

section Points

variable (a : K ≃L[ℝ] M) (C : (K × V) →L[ℝ] E) (f : ((K × V) × E) →L[ℝ] M)

/-- `Θ ((k, v), x) = (v, x + C (k, v))`. -/
def moveL : ((K × V) × E) →L[ℝ] (V × E) := (ContinuousLinearMap.snd ℝ K V ∘L .fst ℝ (K × V) E).prod (.snd ℝ (K × V) E + C ∘L .fst ℝ (K × V) E)

theorem moveL_apply (w : (K × V) × E) : moveL C w = (w.1.2, w.2 + C w.1) := rfl

/-- `b v = f ((0, v), - C (0, v))`. -/
def moveB : V →L[ℝ] M := f ∘L ((ContinuousLinearMap.inr ℝ K V).prod (-(C ∘L .inr ℝ K V)))

/-- `m x = f (0, x)`. -/
def moveM : E →L[ℝ] M := f ∘L .inr ℝ (K × V) E

theorem moveB_apply (v : V) : moveB C f v = f ((0, v), -C (0, v)) := rfl

/-- `((k, v), x) ↦ (a k + t (b v + m (x + t C (k, v))), (v, x + t C (k, v)))`, a path of isomorphisms from `a` to `(f, Θ)`. -/
def moveE (t : ℝ) : ((K × V) × E) ≃L[ℝ] (M × (V × E)) :=
  let k := ContinuousLinearMap.fst ℝ K V ∘L ContinuousLinearMap.fst ℝ (K × V) E
  let v := ContinuousLinearMap.snd ℝ K V ∘L ContinuousLinearMap.fst ℝ (K × V) E
  let y := ContinuousLinearMap.snd ℝ (K × V) E + t • (C ∘L ContinuousLinearMap.fst ℝ (K × V) E)
  let μ := ContinuousLinearMap.fst ℝ M (V × E)
  let v' := ContinuousLinearMap.fst ℝ V E ∘L ContinuousLinearMap.snd ℝ M (V × E)
  let y' := ContinuousLinearMap.snd ℝ V E ∘L ContinuousLinearMap.snd ℝ M (V × E)
  let k' := (a.symm : M →L[ℝ] K) ∘L (μ - t • (moveB C f ∘L v' + moveM f ∘L y'))
  ContinuousLinearEquiv.equivOfInverse (((a : K →L[ℝ] M) ∘L k + t • (moveB C f ∘L v + moveM f ∘L y)).prod (v.prod y)) ((k'.prod v').prod (y' - t • (C ∘L (k'.prod v'))))
    (fun w => by
      have h : a.symm (a w.1.1 + t • (moveB C f w.1.2 + moveM f (w.2 + t • C w.1)) - t • (moveB C f w.1.2 + moveM f (w.2 + t • C w.1))) = w.1.1 := by rw [add_sub_cancel_right, a.symm_apply_apply]
      refine Prod.ext (Prod.ext h rfl) ?_
      change w.2 + t • C w.1 - t • C (a.symm (a w.1.1 + t • (moveB C f w.1.2 + moveM f (w.2 + t • C w.1)) - t • (moveB C f w.1.2 + moveM f (w.2 + t • C w.1))), w.1.2) = w.2
      rw [h]; exact add_sub_cancel_right _ _)
    fun w => by
      have h : w.2.2 - t • C (a.symm (w.1 - t • (moveB C f w.2.1 + moveM f w.2.2)), w.2.1) + t • C (a.symm (w.1 - t • (moveB C f w.2.1 + moveM f w.2.2)), w.2.1) = w.2.2 := sub_add_cancel _ _
      refine Prod.ext ?_ (Prod.ext rfl h)
      change a (a.symm (w.1 - t • (moveB C f w.2.1 + moveM f w.2.2))) + t • (moveB C f w.2.1 + moveM f (w.2.2 - t • C (a.symm (w.1 - t • (moveB C f w.2.1 + moveM f w.2.2)), w.2.1) + t • C (a.symm (w.1 - t • (moveB C f w.2.1 + moveM f w.2.2)), w.2.1))) = w.1
      rw [h, a.apply_symm_apply, sub_add_cancel]

theorem moveE_apply (t : ℝ) (w : (K × V) × E) : moveE a C f t w = (a w.1.1 + t • (moveB C f w.1.2 + moveM f (w.2 + t • C w.1)), (w.1.2, w.2 + t • C w.1)) := rfl

theorem moveE_symm_apply (t : ℝ) (w : M × (V × E)) : (moveE a C f t).symm w =
    ((a.symm (w.1 - t • (moveB C f w.2.1 + moveM f w.2.2)), w.2.1), w.2.2 - t • C (a.symm (w.1 - t • (moveB C f w.2.1 + moveM f w.2.2)), w.2.1)) := rfl

variable {a C f}

theorem moveE_one (ha : ∀ k, a k = f ((k, 0), -C (k, 0))) (w : (K × V) × E) : moveE a C f 1 w = (f w, moveL C w) := by
  rw [moveE_apply, moveL_apply, one_smul, one_smul]
  refine Prod.ext ?_ rfl
  change a w.1.1 + (f ((0, w.1.2), -C (0, w.1.2)) + f ((0 : K × V), w.2 + C w.1)) = f w
  rw [ha, ← map_add, ← map_add]
  refine congrArg f (Prod.ext (Prod.ext ?_ ?_) ?_)
  · change w.1.1 + (0 + 0) = w.1.1; rw [add_zero, add_zero]
  · change (0 : V) + (w.1.2 + 0) = w.1.2; rw [zero_add, add_zero]
  · change -C (w.1.1, 0) + (-C (0, w.1.2) + (w.2 + C w.1)) = w.2
    have h : C w.1 = C (w.1.1, 0) + C (0, w.1.2) := by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [h]; abel

variable (a C f) in
theorem continuous_moveE : Continuous fun t : ℝ => (moveE a C f t : ((K × V) × E) →L[ℝ] (M × (V × E))) := by
  have h1 : Continuous fun t : ℝ => ContinuousLinearMap.snd ℝ (K × V) E + t • (C ∘L ContinuousLinearMap.fst ℝ (K × V) E) := continuous_const.add (continuous_id.smul continuous_const)
  exact continuous_prodL (continuous_const.add (continuous_id.smul (continuous_const.add (continuous_const.clm_comp h1)))) (continuous_prodL continuous_const h1)

variable (a C f) in
theorem near_moveE (D : FredholmOp E F) (t : ℝ) : Near (moveE a C f t) (tgtE F) (prodOp (zK (K × V)) D) (prodOp (zK M) (prodOp (zK V) D)) := by
  refine near_of_isCompact ?_
  let g : (K × V) →L[ℝ] (PUnit.{1} × (PUnit.{1} × F)) := .inr ℝ PUnit.{1} (PUnit.{1} × F) ∘L .inr ℝ PUnit.{1} F ∘L D.1 ∘L (t • C)
  have e1 : (prodOp (zK M) (prodOp (zK V) D)).1 ∘L (moveE a C f t : ((K × V) × E) →L[ℝ] (M × (V × E))) - (tgtE F : (PUnit.{1} × F) →L[ℝ] (PUnit.{1} × (PUnit.{1} × F))) ∘L (prodOp (zK (K × V)) D).1 = g ∘L .fst ℝ (K × V) E :=
    ContinuousLinearMap.ext fun w => Prod.ext rfl (Prod.ext rfl (by change D.1 (w.2 + t • C w.1) - D.1 w.2 = D.1 (t • C w.1); rw [map_add, add_sub_cancel_left]))
  rw [e1]
  exact (isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.fst ℝ (K × V) E)).clm_comp g

/-- `(f, Θ)` takes `(κ_K ⊕ κ) ⊕ o` to `μ ⊕ (κ ⊕ o)`, `μ` the image of `κ_K` under `a`. -/
theorem glue_moveE {D : FredholmOp E F} (κ₀ : Or (zK K)) (κ : Or (zK V)) (o : Or D) (h0 : ∀ k, (zK M).1 (a k) = ContinuousLinearEquiv.refl ℝ PUnit.{1} ((zK K).1 k)) :
    glue (near_moveE a C f D 1) (sumRay (sumK κ₀ κ) o) = sumRay (conjOr a (ContinuousLinearEquiv.refl ℝ PUnit.{1}) h0 κ₀) (sumRay κ o) := by
  have c1 : Continuous fun t : I => (moveE a C f t : ((K × V) × E) →L[ℝ] (M × (V × E))) := (continuous_moveE a C f).comp continuous_subtype_val
  have h1 := glue_eq_of_path (T := prodOp (zK (K × V)) D) (S := prodOp (zK M) (prodOp (zK V) D)) (fun t : I => moveE a C f t) (fun _ => tgtE F) c1 continuous_const
    (continuous_iff_continuousAt.2 fun t => continuousAt_symm c1.continuousAt) (fun t => near_moveE a C f D t) (sumRay (sumK κ₀ κ) o)
  refine (h1.symm : glue (near_moveE a C f D 1) _ = _).trans ?_
  have i : ∀ v, (prodOp (zK V) D).1 (ContinuousLinearEquiv.refl ℝ (V × E) v) = ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F) ((prodOp (zK V) D).1 v) := fun _ => rfl
  have p : ∀ v, (prodOp (zK M) (prodOp (zK V) D)).1 (a.prodCongr (ContinuousLinearEquiv.refl ℝ (V × E)) v) = (ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F)) ((prodOp (zK K) (prodOp (zK V) D)).1 v) := fun _ => rfl
  have h2 := conj_sumRay _ _ h0 _ _ i p κ₀ (sumRay κ o)
  rw [conjOr_refl, ← conjOr_assocK, ← glue_eq_conjOr (near_of_eq p), ← glue_eq_conjOr (near_of_eq (assocK_spec D)), glue_glue _ _ ((near_of_eq (assocK_spec D)).trans (near_of_eq p))] at h2
  rw [← h2]
  refine glue_congr _ _ (fun w => ?_) (fun _ => rfl) _
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · change a w.1.1 + (0 : ℝ) • (moveB C f w.1.2 + moveM f (w.2 + (0 : ℝ) • C w.1)) = a w.1.1; rw [zero_smul, add_zero]
  · change w.2 + (0 : ℝ) • C w.1 = w.2; rw [zero_smul, add_zero]

/-! ### The comparison -/

variable {e : (V × E) →L[ℝ] N} {e' : ((K × V) × E) →L[ℝ] (M × N)} (c : ConstraintCut e X) (c' : ConstraintCut e' X') {B : V →L[ℝ] F} {B' : (K × V) →L[ℝ] F} {D : FredholmOp E F}

/-- The description of `ker e'` by the space `X` of `ker e`. -/
def pointsCut (ha : ∀ k, a k = f ((k, 0), -C (k, 0))) (he : ∀ w, e' w = (f w, e (moveL C w))) : ConstraintCut e' X where
  toE := ((moveE a C f 1).trans ((ContinuousLinearEquiv.refl ℝ M).prodCongr c.toE)).trans (ContinuousLinearEquiv.prodAssoc ℝ M N X).symm
  fst_eq w := by
    rw [he]
    change ((moveE a C f 1 w).1, (c.toE (moveE a C f 1 w).2).1) = _
    rw [moveE_one ha, c.fst_eq]

theorem pointsCut_incl (ha : ∀ k, a k = f ((k, 0), -C (k, 0))) (he : ∀ w, e' w = (f w, e (moveL C w))) (x : X) : moveL C ((pointsCut c ha he).incl x) = c.incl x := by
  have h := moveE_one ha ((pointsCut c ha he).incl x)
  have h1 : moveE a C f 1 ((pointsCut c ha he).incl x) = (0, c.incl x) := (moveE a C f 1).apply_symm_apply _
  exact (congrArg Prod.snd (h1.symm.trans h)).symm

theorem plusOp_moveL (hB : ∀ q, B' q = B q.2 + D.1 (C q)) (w : (K × V) × E) : plusOp B D (moveL C w) = plusOp B' D w := by
  rw [plusOp_apply, plusOp_apply, hB, moveL_apply, map_add, add_assoc, add_comm (D.1 w.2)]

/-- **`Θ` as an isomorphism `ker e' ≃ ker e`.** -/
def pointsE (ha : ∀ k, a k = f ((k, 0), -C (k, 0))) (he : ∀ w, e' w = (f w, e (moveL C w))) : X' ≃L[ℝ] X := c'.change (pointsCut c ha he)

theorem incl_pointsE (ha : ∀ k, a k = f ((k, 0), -C (k, 0))) (he : ∀ w, e' w = (f w, e (moveL C w))) (x : X') : c.incl (pointsE c c' ha he x) = moveL C (c'.incl x) := by
  rw [← pointsCut_incl c ha he, pointsE, ConstraintCut.incl_change]

theorem pointsE_op (ha : ∀ k, a k = f ((k, 0), -C (k, 0))) (he : ∀ w, e' w = (f w, e (moveL C w))) (hB : ∀ q, B' q = B q.2 + D.1 (C q)) (x : X') :
    (c.op B D).1 (pointsE c c' ha he x) = ContinuousLinearEquiv.refl ℝ F ((c'.op B' D).1 x) := by
  change plusOp B D (c.incl (pointsE c c' ha he x)) = plusOp B' D (c'.incl x)
  rw [incl_pointsE, plusOp_moveL hB]

/-- **The orientation does not depend on the additional points**: the isomorphism `Θ : ker e' ≃ ker e` takes the orientation `constrOr` for the larger set of points to that for the smaller set.
`κ₀` is an orientation of `K`, and `M` has the orientation which it gets from `a`. There is no condition on the dimensions. -/
theorem constrOr_points (ha : ∀ k, a k = f ((k, 0), -C (k, 0))) (he : ∀ w, e' w = (f w, e (moveL C w))) (hB : ∀ q, B' q = B q.2 + D.1 (C q))
    (h0 : ∀ k, (zK M).1 (a k) = ContinuousLinearEquiv.refl ℝ PUnit.{1} ((zK K).1 k)) (κ₀ : Or (zK K)) (κ : Or (zK V)) (ν : Or (zK N)) (o : Or D) :
    conjOr (pointsE c c' ha he) (ContinuousLinearEquiv.refl ℝ F) (pointsE_op c c' ha he hB) (constrOr c' B' (sumK κ₀ κ) (sumK (conjOr a (ContinuousLinearEquiv.refl ℝ PUnit.{1}) h0 κ₀) ν) o) = constrOr c B κ ν o := by
  let c₁ := pointsCut c ha he
  have h1 : ∀ x, (c₁.op B' D).1 (ContinuousLinearEquiv.refl ℝ X x) = ContinuousLinearEquiv.refl ℝ F ((c.op B D).1 x) := fun x => by
    change plusOp B' D (c₁.incl x) = plusOp B D (c.incl x)
    rw [← plusOp_moveL hB, pointsCut_incl]
  have h2 : ∀ x, (c.op B D).1 (ContinuousLinearEquiv.refl ℝ X x) = ContinuousLinearEquiv.refl ℝ F ((c₁.op B' D).1 x) := fun x => (h1 x).symm
  generalize hμ : conjOr a (ContinuousLinearEquiv.refl ℝ PUnit.{1}) h0 κ₀ = μ
  have key : constrOr c₁ B' (sumK κ₀ κ) (sumK μ ν) o = conjOr (ContinuousLinearEquiv.refl ℝ X) (ContinuousLinearEquiv.refl ℝ F) h1 (constrOr c B κ ν o) := by
    refine constrOr_eq_of ?_
    have n1 := near_of_eq (assocK_spec (K := M) (V := N) (c.op B D))
    have i : ∀ v, (zK (M × N)).1 (ContinuousLinearEquiv.refl ℝ (M × N) v) = ContinuousLinearEquiv.refl ℝ PUnit.{1} ((zK (M × N)).1 v) := fun _ => rfl
    have q1 : ∀ v, (prodOp (zK (M × N)) (c₁.op B' D)).1 ((ContinuousLinearEquiv.refl ℝ (M × N)).prodCongr (ContinuousLinearEquiv.refl ℝ X) v) = (ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ F) ((prodOp (zK (M × N)) (c.op B D)).1 v) := fun v => Prod.ext rfl (h1 v.2)
    have s1 := conj_sumRay _ _ i _ _ h1 q1 (sumK μ ν) (constrOr c B κ ν o)
    rw [conjOr_refl] at s1
    rw [← s1]
    have q2 : ∀ v, (prodOp (zK (M × N)) (c.op B D)).1 ((ContinuousLinearEquiv.refl ℝ (M × N)).prodCongr (ContinuousLinearEquiv.refl ℝ X) v) = (ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ F) ((prodOp (zK (M × N)) (c₁.op B' D)).1 v) := fun v => Prod.ext rfl (h2 v.2)
    refine conjOr_injective _ _ q2 ?_
    rw [conjOr_undo q1 q2 (fun _ => rfl) (fun _ => rfl)]
    refine conjOr_injective _ _ (assocK_spec (c.op B D)) ?_
    rw [conjOr_assocK, constrOr_spec, ← hμ]
    -- both sides are the image of `(κ₀ ⊕ κ) ⊕ o`
    have n2 : Near (ContinuousLinearEquiv.refl ℝ M) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK M) (zK M) := near_id _
    have g1 := glue_sum n2 (c.near B D) (n2.sum (c.near B D)) (conjOr a (ContinuousLinearEquiv.refl ℝ PUnit.{1}) h0 κ₀) (sumRay κ o)
    rw [glue_refl] at g1
    rw [← g1, ← glue_moveE (C := C) (f := f) κ₀ κ o h0, ← glue_eq_conjOr (near_of_eq q2), ← glue_eq_conjOr n1,
      glue_glue _ _ ((near_moveE a C f D 1).trans (n2.sum (c.near B D))), glue_glue _ _ ((c₁.near B' D).trans (near_of_eq q2)), glue_glue _ _ (((c₁.near B' D).trans (near_of_eq q2)).trans n1)]
    exact glue_congr _ _ (fun w => rfl) (fun _ => rfl) _
  have h3 := constrOr_change c' c₁ B' (sumK κ₀ κ) (sumK μ ν) o
  rw [key] at h3
  have h4 := congrArg (conjOr (ContinuousLinearEquiv.refl ℝ X) (ContinuousLinearEquiv.refl ℝ F) h2) h3
  rw [conjOr_undo h1 h2 (fun _ => rfl) (fun _ => rfl),
    conjOr_conjOr_congr (c'.change_op c₁ B' D) h2 (pointsE_op c c' ha he hB) (fun _ => rfl) (fun _ => rfl)] at h4
  exact h4

end Points

end SFT.Orientation
