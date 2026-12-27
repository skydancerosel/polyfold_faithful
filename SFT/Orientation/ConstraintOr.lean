import SFT.Orientation.GlueFamily
import SFT.Orientation.MatchConst

/-!
# The orientation of an operator with variations of the domain and constraints

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §5.10 (orientations of the linearized Cauchy–Riemann operators); Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

`D : E → F` is a Fredholm operator, `V` a finite-dimensional space of parameters of the domain, `B : V → F`, and `e : V × E → N` the derivative of finitely many constraints, a map onto a finite-dimensional space `N`. The operator of a chart is the restriction of
`D⁺ (v, x) = B v + D x` to `ker e`. It is oriented by the rule

  `o(N) ⊕ o(D⁺ | ker e) = o(V) ⊕ o(D)`.

`ker e` is described by an isomorphism `V × E ≃ N × X` with the first component `e`, so that `X` can be the same space for all points of a family.

* `ConstraintCut e X`: such an isomorphism; `ConstraintCut.ofKer`: it exists for `X = ker e`, if `e` is onto.
* `ConstraintCut.op`: the operator `D⁺ | ker e` on `X`, a Fredholm operator.
* **`constrOr`**: its orientation, for orientations `κ` of `V`, `ν` of `N`, `o` of `D`; **`constrOr_spec`**, **`constrOr_eq_of`**: it is the unique orientation with the rule above.
* **`constrOr_change`**: it depends only on `ker e`, not on the isomorphism.
* **`isOrn_constrOr`**: along a continuous family `(D_p, B_p, e_p)` the orientations `constrOr` are continuous; `exists_local_cut`: near a point the kernels `ker e_p` can be described by one space `X` and a continuous family of isomorphisms.

No parity condition is needed for these statements.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E F V N X X' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']

/-! ## 1. The operator -/

/-- **`D⁺ (v, x) = B v + D x`.** -/
def plusOp (B : V →L[ℝ] F) (D : FredholmOp E F) : (V × E) →L[ℝ] F := B ∘L .fst ℝ V E + D.1 ∘L .snd ℝ V E

theorem plusOp_apply (B : V →L[ℝ] F) (D : FredholmOp E F) (w : V × E) : plusOp B D w = B w.1 + D.1 w.2 := rfl

/-- **A description of `ker e` by the space `X`**: an isomorphism `V × E ≃ N × X` with the first component `e`. -/
structure ConstraintCut (e : (V × E) →L[ℝ] N) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  toE : (V × E) ≃L[ℝ] (N × X)
  fst_eq : ∀ w, (toE w).1 = e w

/-- `S` is Fredholm if `0 ⊕ S` is Fredholm, `0 : N → 0`. -/
theorem isFredholm_of_zero_prodMap {S : X →L[ℝ] F} (h : ((0 : N →L[ℝ] PUnit.{1}).prodMap S).IsFredholm) : S.IsFredholm := by
  have e2 : S.prodMap (0 : N →L[ℝ] PUnit.{1}) = (ContinuousLinearEquiv.prodComm ℝ PUnit.{1} F : _ →L[ℝ] _) ∘L ((0 : N →L[ℝ] PUnit.{1}).prodMap S) ∘L (ContinuousLinearEquiv.prodComm ℝ X N : _ →L[ℝ] _) := rfl
  exact isFredholm_of_prodMap (Q := (0 : N →L[ℝ] PUnit.{1})) (e2 ▸ (isFredholm_equiv_comp_equiv h _ _).1)

namespace ConstraintCut

variable {e : (V × E) →L[ℝ] N} (c : ConstraintCut e X) (c' : ConstraintCut e X')

/-- The inclusion `X ≃ ker e ⊆ V × E`. -/
def incl : X →L[ℝ] (V × E) := (c.toE.symm : (N × X) →L[ℝ] (V × E)) ∘L .inr ℝ N X

theorem toE_incl (x : X) : c.toE (c.incl x) = (0, x) := c.toE.apply_symm_apply _

theorem e_incl (x : X) : e (c.incl x) = 0 := by rw [← c.fst_eq, c.toE_incl]

/-- The points of `ker e`. -/
theorem incl_snd {w : V × E} (h : e w = 0) : c.incl (c.toE w).2 = w := c.toE.injective ((c.toE_incl _).trans (Prod.ext (by rw [c.fst_eq, h]) rfl))

theorem range_incl : LinearMap.range (c.incl : X →ₗ[ℝ] V × E) = LinearMap.ker (e : V × E →ₗ[ℝ] N) :=
  le_antisymm (fun w ⟨x, h⟩ => h ▸ c.e_incl x) fun w h => ⟨_, c.incl_snd h⟩

theorem incl_injective : Function.Injective c.incl := fun x y h => by
  have := congrArg c.toE h
  rw [c.toE_incl, c.toE_incl] at this
  exact congrArg Prod.snd this

theorem isCompact_diff (B : V →L[ℝ] F) (D : FredholmOp E F) :
    IsCompactOperator (((0 : N →L[ℝ] PUnit.{1}).prodMap (plusOp B D ∘L c.incl)) ∘L (c.toE : (V × E) →L[ℝ] (N × X)) - (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F) : (PUnit.{1} × F) →L[ℝ] (PUnit.{1} × F)) ∘L (zK V).1.prodMap D.1) := by
  let g₁ : V →L[ℝ] (PUnit.{1} × F) := .inr ℝ PUnit.{1} F ∘L B
  let g₂ : N →L[ℝ] (PUnit.{1} × F) := .inr ℝ PUnit.{1} F ∘L (plusOp B D ∘L (c.toE.symm : (N × X) →L[ℝ] (V × E)) ∘L .inl ℝ N X)
  have h : ((0 : N →L[ℝ] PUnit.{1}).prodMap (plusOp B D ∘L c.incl)) ∘L (c.toE : (V × E) →L[ℝ] (N × X)) - (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F) : (PUnit.{1} × F) →L[ℝ] (PUnit.{1} × F)) ∘L (zK V).1.prodMap D.1 = g₁ ∘L .fst ℝ V E - g₂ ∘L e :=
    ContinuousLinearMap.ext fun w => by
      refine Prod.ext rfl ?_
      change plusOp B D (c.toE.symm (0, (c.toE w).2)) - D.1 w.2 = B w.1 - plusOp B D (c.toE.symm (e w, 0))
      have h1 : c.toE.symm (0, (c.toE w).2) = w - c.toE.symm (e w, 0) := c.toE.injective (by
        rw [map_sub, c.toE.apply_symm_apply, c.toE.apply_symm_apply]
        exact Prod.ext (by change (0 : N) = (c.toE w).1 - e w; rw [c.fst_eq, sub_self]) (sub_zero _).symm)
      rw [h1, map_sub, plusOp_apply]; abel
  rw [h]
  exact ((isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.fst ℝ V E)).clm_comp g₁).sub (((isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.id ℝ N)).comp_clm e).clm_comp g₂)

theorem isFredholm (B : V →L[ℝ] F) (D : FredholmOp E F) : (plusOp B D ∘L c.incl).IsFredholm := by
  refine isFredholm_of_zero_prodMap (N := N) ?_
  have hk : IsCompactOperator ((((0 : N →L[ℝ] PUnit.{1}).prodMap (plusOp B D ∘L c.incl)) ∘L (c.toE : (V × E) →L[ℝ] (N × X)) - (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F) : (PUnit.{1} × F) →L[ℝ] (PUnit.{1} × F)) ∘L (zK V).1.prodMap D.1) ∘L
    (c.toE.symm : (N × X) →L[ℝ] (V × E))) := (c.isCompact_diff B D).comp_clm _
  have h2 := isFredholm_add_isCompactOperator (conjOp c.toE (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F)) (prodOp (zK V) D)).2 hk
  refine (congrArg ContinuousLinearMap.IsFredholm (ContinuousLinearMap.ext fun w => ?_)).mp h2
  obtain ⟨v, rfl⟩ := c.toE.surjective w
  change (conjOp c.toE (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F)) (prodOp (zK V) D)).1 (c.toE v) + (((0 : N →L[ℝ] PUnit.{1}).prodMap (plusOp B D ∘L c.incl)) (c.toE (c.toE.symm (c.toE v))) - (prodOp (zK V) D).1 (c.toE.symm (c.toE v))) = _
  rw [conjOp_spec, ContinuousLinearEquiv.symm_apply_apply]
  exact add_sub_cancel _ _

/-- **The operator `D⁺ | ker e`**, on the space `X ≃ ker e`. -/
def op (B : V →L[ℝ] F) (D : FredholmOp E F) : FredholmOp X F := ⟨plusOp B D ∘L c.incl, c.isFredholm B D⟩

theorem op_apply (B : V →L[ℝ] F) (D : FredholmOp E F) (x : X) : (c.op B D).1 x = plusOp B D (c.incl x) := rfl

/-- `0 ⊕ (D⁺ | ker e)` and `0 ⊕ D` agree up to a compact operator. -/
theorem near (B : V →L[ℝ] F) (D : FredholmOp E F) : Near c.toE (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F)) (prodOp (zK V) D) (prodOp (zK N) (c.op B D)) := near_of_isCompact (c.isCompact_diff B D)

/-- **`ker e` itself**, if `e` is onto. -/
def ofRightInverse (e : (V × E) →L[ℝ] N) (s : N →L[ℝ] (V × E)) (h : ∀ n, e (s n) = n) : ConstraintCut e (LinearMap.ker (e : V × E →ₗ[ℝ] N)) where
  toE := ContinuousLinearEquiv.equivOfInverse (e.prod ((ContinuousLinearMap.id ℝ (V × E) - s ∘L e).codRestrict _ fun w => by change e (w - s (e w)) = 0; rw [map_sub, h, sub_self]))
    (s ∘L .fst ℝ N _ + (LinearMap.ker (e : V × E →ₗ[ℝ] N)).subtypeL ∘L .snd ℝ N _) (fun w => add_sub_cancel (s (e w)) w) fun q => by
      have h0 : e (q.2 : V × E) = 0 := q.2.2
      have h1 : e (s q.1 + q.2) = q.1 := by rw [map_add, h, h0, add_zero]
      refine Prod.ext h1 (Subtype.ext ?_)
      change s q.1 + (q.2 : V × E) - s (e (s q.1 + q.2)) = q.2
      rw [h1, add_sub_cancel_left]
  fst_eq _ := rfl

theorem exists_ofKer (he : Function.Surjective e) : ∃ c : ConstraintCut e (LinearMap.ker (e : V × E →ₗ[ℝ] N)), ∀ x, c.incl x = x := by
  obtain ⟨s, hs⟩ := (e : V × E →ₗ[ℝ] N).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 he)
  refine ⟨ofRightInverse e (LinearMap.toContinuousLinearMap s) fun n => LinearMap.congr_fun hs n, fun x => ?_⟩
  change LinearMap.toContinuousLinearMap s 0 + (x : V × E) = x
  rw [map_zero, zero_add]

/-- The isomorphism of two descriptions of the same kernel. -/
def change : X ≃L[ℝ] X' :=
  ContinuousLinearEquiv.equivOfInverse (.snd ℝ N X' ∘L (c'.toE : (V × E) →L[ℝ] (N × X')) ∘L c.incl) (.snd ℝ N X ∘L (c.toE : (V × E) →L[ℝ] (N × X)) ∘L c'.incl)
    (fun x => by change (c.toE (c'.incl (c'.toE (c.incl x)).2)).2 = x; rw [c'.incl_snd (c.e_incl x), c.toE_incl])
    fun x => by change (c'.toE (c.incl (c.toE (c'.incl x)).2)).2 = x; rw [c.incl_snd (c'.e_incl x), c'.toE_incl]

theorem incl_change (x : X) : c'.incl (c.change c' x) = c.incl x := c'.incl_snd (c.e_incl x)

theorem change_op (B : V →L[ℝ] F) (D : FredholmOp E F) (x : X) : (c'.op B D).1 (c.change c' x) = ContinuousLinearEquiv.refl ℝ F ((c.op B D).1 x) := congrArg (plusOp B D) (c.incl_change c' x)

end ConstraintCut

/-! ## 2. The orientation -/

section Orientation

variable {e : (V × E) →L[ℝ] N} (c : ConstraintCut e X) (c' : ConstraintCut e X') (B : V →L[ℝ] F) {D : FredholmOp E F}

/-- **The orientation of `D⁺ | ker e`**: `ν ⊕ constrOr = κ ⊕ o`, for the orientations `κ` of `V`, `ν` of `N` and `o` of `D`. -/
def constrOr (κ : Or (zK V)) (ν : Or (zK N)) (o : Or D) : Or (c.op B D) := (exists_unique_sumRay_right ν (glue (c.near B D) (sumRay κ o))).choose

theorem constrOr_spec (κ : Or (zK V)) (ν : Or (zK N)) (o : Or D) : sumRay ν (constrOr c B κ ν o) = glue (c.near B D) (sumRay κ o) := (exists_unique_sumRay_right ν (glue (c.near B D) (sumRay κ o))).choose_spec.1

variable {c B} in
/-- **Uniqueness.** -/
theorem constrOr_eq_of {κ : Or (zK V)} {ν : Or (zK N)} {o : Or D} {q : Or (c.op B D)} (h : sumRay ν q = glue (c.near B D) (sumRay κ o)) : constrOr c B κ ν o = q :=
  ((exists_unique_sumRay_right ν (glue (c.near B D) (sumRay κ o))).choose_spec.2 q h).symm

theorem constrOr_sgn (κ : Or (zK V)) (ν : Or (zK N)) (o : Or D) (n : ℕ) : constrOr c B κ ν (sgn n o) = sgn n (constrOr c B κ ν o) := constrOr_eq_of (by rw [sumRay_sgn_right, sumRay_sgn_right, glue_sgn, constrOr_spec])
theorem constrOr_sgn_par (κ : Or (zK V)) (ν : Or (zK N)) (o : Or D) (n : ℕ) : constrOr c B (sgn n κ) ν o = sgn n (constrOr c B κ ν o) := constrOr_eq_of (by rw [sumRay_sgn_right, sumRay_sgn_left, glue_sgn, constrOr_spec])
theorem constrOr_sgn_normal (κ : Or (zK V)) (ν : Or (zK N)) (o : Or D) (n : ℕ) : constrOr c B κ (sgn n ν) o = sgn n (constrOr c B κ ν o) :=
  constrOr_eq_of (by rw [sumRay_sgn_right, sumRay_sgn_left, sgn_sgn, sgn_of_even (Even.add_self n), constrOr_spec])

/-- `(n, x) ↦ (n, φ x + ρ n)`. -/
def shearCut (φ : X ≃L[ℝ] X') (ρ : N →L[ℝ] X') : (N × X) ≃L[ℝ] (N × X') :=
  ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.fst ℝ N X).prod ((φ : X →L[ℝ] X') ∘L .snd ℝ N X + ρ ∘L .fst ℝ N X)) ((ContinuousLinearMap.fst ℝ N X').prod ((φ.symm : X' →L[ℝ] X) ∘L (.snd ℝ N X' - ρ ∘L .fst ℝ N X')))
    (fun v => Prod.ext rfl (by change φ.symm (φ v.2 + ρ v.1 - ρ v.1) = v.2; rw [add_sub_cancel_right, φ.symm_apply_apply]))
    fun v => Prod.ext rfl (by change φ (φ.symm (v.2 - ρ v.1)) + ρ v.1 = v.2; rw [φ.apply_symm_apply, sub_add_cancel])

theorem shearCut_apply (φ : X ≃L[ℝ] X') (ρ : N →L[ℝ] X') (v : N × X) : shearCut φ ρ v = (v.1, φ v.2 + ρ v.1) := rfl

theorem near_shearCut (φ : X ≃L[ℝ] X') (ρ : N →L[ℝ] X') {T : FredholmOp X F} {T' : FredholmOp X' F} (h : ∀ x, T'.1 (φ x) = T.1 x) : Near (shearCut φ ρ) (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F)) (prodOp (zK N) T) (prodOp (zK N) T') := by
  refine near_of_isCompact ?_
  have e1 : (prodOp (zK N) T').1 ∘L (shearCut φ ρ : (N × X) →L[ℝ] (N × X')) - (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F) : (PUnit.{1} × F) →L[ℝ] (PUnit.{1} × F)) ∘L (prodOp (zK N) T).1 = (.inr ℝ PUnit.{1} F ∘L T'.1 ∘L ρ) ∘L .fst ℝ N X :=
    ContinuousLinearMap.ext fun v => Prod.ext rfl (by change T'.1 (φ v.2 + ρ v.1) - T.1 v.2 = T'.1 (ρ v.1); rw [map_add, h, add_sub_cancel_left])
  rw [e1]
  let g : N →L[ℝ] (PUnit.{1} × F) := .inr ℝ PUnit.{1} F ∘L T'.1 ∘L ρ
  exact (isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.fst ℝ N X)).clm_comp g

/-- A shear by a finite-dimensional space does not change orientations. -/
theorem glue_shearCut (φ : X ≃L[ℝ] X') (ρ : N →L[ℝ] X') {T : FredholmOp X F} {T' : FredholmOp X' F} (h : ∀ x, T'.1 (φ x) = ContinuousLinearEquiv.refl ℝ F (T.1 x)) (ν : Or (zK N)) (r : Or T) :
    glue (near_shearCut φ ρ h) (sumRay ν r) = sumRay ν (conjOr φ (ContinuousLinearEquiv.refl ℝ F) h r) := by
  have cs : Continuous fun t : I => (t : ℝ) • ρ := continuous_subtype_val.smul continuous_const
  have c1 : Continuous fun t : I => (shearCut φ ((t : ℝ) • ρ) : (N × X) →L[ℝ] (N × X')) := continuous_prodL continuous_const (continuous_const.add (cs.clm_comp continuous_const))
  have c2 : Continuous fun t : I => ((shearCut φ ((t : ℝ) • ρ)).symm : (N × X') →L[ℝ] (N × X)) := continuous_prodL continuous_const (continuous_const.clm_comp (continuous_const.sub (cs.clm_comp continuous_const)))
  have h1 := glue_eq_of_path (T := prodOp (zK N) T) (S := prodOp (zK N) T') (fun t : I => shearCut φ ((t : ℝ) • ρ)) (fun _ => ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F)) c1 continuous_const c2 (fun t => near_shearCut φ _ h) (sumRay ν r)
  have n0 : ∀ v, (zK N).1 (ContinuousLinearEquiv.refl ℝ N v) = ContinuousLinearEquiv.refl ℝ PUnit.{1} ((zK N).1 v) := fun _ => rfl
  have p0 : ∀ v, (prodOp (zK N) T').1 ((ContinuousLinearEquiv.refl ℝ N).prodCongr φ v) = (ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ F) ((prodOp (zK N) T).1 v) := fun v => Prod.ext rfl (h v.2)
  have h2 := conj_sumRay _ _ n0 _ _ h p0 ν r
  rw [conjOr_refl, ← glue_eq_conjOr (near_of_eq p0)] at h2
  rw [← h2]
  refine (glue_congr _ _ (fun v => ?_) (fun _ => rfl) _).trans (h1.symm.trans (glue_congr _ _ (fun v => ?_) (fun _ => rfl) _))
  · change (v.1, φ v.2 + ρ v.1) = (v.1, φ v.2 + (1 : ℝ) • ρ v.1); rw [one_smul]
  · change (v.1, φ v.2 + (0 : ℝ) • ρ v.1) = (v.1, φ v.2); rw [zero_smul, add_zero]

/-- **The orientation depends only on `ker e`**, not on the isomorphism `V × E ≃ N × X`. -/
theorem constrOr_change (κ : Or (zK V)) (ν : Or (zK N)) (o : Or D) : conjOr (c.change c') (ContinuousLinearEquiv.refl ℝ F) (c.change_op c' B D) (constrOr c B κ ν o) = constrOr c' B κ ν o := by
  refine (constrOr_eq_of ?_).symm
  let ρ : N →L[ℝ] X' := .snd ℝ N X' ∘L (c'.toE : (V × E) →L[ℝ] (N × X')) ∘L (c.toE.symm : (N × X) →L[ℝ] (V × E)) ∘L .inl ℝ N X
  rw [← glue_shearCut (c.change c') ρ (c.change_op c' B D), constrOr_spec, glue_glue _ _ ((c.near B D).trans (near_shearCut _ ρ (c.change_op c' B D)))]
  refine glue_congr _ _ (fun w => ?_) (fun _ => rfl) _
  refine Prod.ext ((c.fst_eq w).trans (c'.fst_eq w).symm) ?_
  have h1 : c.toE.symm (0, (c.toE w).2) + c.toE.symm ((c.toE w).1, 0) = w := by
    rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]; exact c.toE.symm_apply_apply w
  have h2 : c'.toE (c.toE.symm (0, (c.toE w).2)) + c'.toE (c.toE.symm ((c.toE w).1, 0)) = c'.toE w := by rw [← map_add, h1]
  have h3 := congrArg Prod.snd h2
  exact h3

end Orientation

/-! ## 3. Families -/

section Families

variable {P : Type*} [TopologicalSpace P]

theorem Pos.mul_pos {c : LocalDetChart E F} {s s' : ℝ} {S : FredholmOp E F} {r : Or S} (h : Pos c s S r) (h' : Pos c s' S r) : 0 < s * s' := by
  obtain ⟨hS, x, hx, rfl, h1⟩ := h
  have h2 := (pos_ray_iff c s' hS hx).1 h'
  have h3 : 0 < (s * s') * (c.coord S x * c.coord S x) := by linarith [_root_.mul_pos h1 h2, show s * c.coord S x * (s' * c.coord S x) = (s * s') * (c.coord S x * c.coord S x) by ring]
  exact pos_of_mul_pos_left h3 (mul_self_nonneg _)

/-- **Division in a sum**: if `ν ⊕ r_p` is continuous along a family, then `r_p` is. -/
theorem IsOrn.of_sum_left {T : P → FredholmOp X F} (hT : Continuous T) (ν : Or (zK N)) {r : ∀ p, Or (T p)} (h : IsOrn (fun p => prodOp (zK N) (T p)) fun p => sumRay ν (r p)) : IsOrn T r := by
  intro p₀
  let c := localDetChartAt (T p₀)
  let U : Set P := T ⁻¹' c.baseSet
  have hU : U ∈ 𝓝 p₀ := hT.continuousAt.preimage_mem_nhds (c.isOpen_baseSet.mem_nhds (mem_baseSet_localDetChartAt _))
  obtain ⟨s, hs, h0⟩ := _root_.SFT.Orientation.exists_pos c (mem_baseSet_localDetChartAt (T p₀)) (r p₀)
  let q₀ : U := ⟨p₀, mem_of_mem_nhds hU⟩
  have cU : Continuous fun p : U => T p := hT.comp continuous_subtype_val
  have h1 : IsOrn (fun p : U => prodOp (zK N) (T p)) fun p => sumRay ν (posRay c hs p.2) := IsOrn.sum continuous_const cU (isOrn_const ν) (isOrn_posRay c hs fun p : U => p.2)
  have h2 : IsOrn (fun p : U => prodOp (zK N) (T p)) fun p => sumRay ν (r p) := h.comp continuous_subtype_val
  have cS : Continuous fun p : U => prodOp (zK N) (T p) := continuous_prodOp.comp (continuous_const.prodMk cU)
  obtain ⟨c', s₁, hs₁, h3⟩ := h1 q₀
  obtain ⟨s₂, hs₂, h4⟩ := h2.exists_pos cS c' (b₀ := q₀) h3.self_of_nhds.1
  have h5 : 0 < s₁ * s₂ := by
    have h7 : posRay c hs q₀.2 = r p₀ := (h0.eq_posRay hs).symm
    have h6 : Pos c' s₁ (prodOp (zK N) (T p₀)) (sumRay ν (r p₀)) := h7 ▸ h3.self_of_nhds
    exact h6.mul_pos h4.self_of_nhds
  refine ⟨c, s, hs, ?_⟩
  have h8 : ∀ᶠ p : U in 𝓝 q₀, Pos c s (T p) (r p) := by
    filter_upwards [h3, h4] with p a1 a2
    have h9 := pos_unique c' h5 a1 a2
    have h10 : posRay c hs p.2 = r p := (exists_unique_sumRay_right ν (sumRay ν (r p))).unique h9 rfl
    rw [← h10]; exact pos_posRay c hs p.2
  have h11 := (eventually_nhds_subtype_iff U q₀ (fun p => Pos c s (T p) (r p))).1 h8
  rwa [nhdsWithin_eq_nhds.2 hU] at h11

variable {e : P → (V × E) →L[ℝ] N} (c : ∀ p, ConstraintCut (e p) X) {B : P → V →L[ℝ] F} {D : P → FredholmOp E F}

theorem continuous_plusOp (hB : Continuous B) (hD : Continuous D) : Continuous fun p => plusOp (B p) (D p) :=
  (hB.clm_comp continuous_const).add ((continuous_subtype_val.comp hD).clm_comp continuous_const)

theorem ConstraintCut.continuous_op (hc : Continuous fun p => ((c p).toE : (V × E) →L[ℝ] (N × X))) (hB : Continuous B) (hD : Continuous D) : Continuous fun p => (c p).op (B p) (D p) := by
  have h1 : Continuous fun p => ((c p).toE.symm : (N × X) →L[ℝ] (V × E)) := continuous_iff_continuousAt.2 fun p => continuousAt_symm hc.continuousAt
  exact Continuous.subtype_mk ((continuous_plusOp hB hD).clm_comp (h1.clm_comp continuous_const)) _

/-- **The orientations `constrOr` are continuous along a family** `(D_p, B_p, e_p)`, if the isomorphisms `V × E ≃ N × X` are continuous in `p` for the norm. -/
theorem isOrn_constrOr (hc : Continuous fun p => ((c p).toE : (V × E) →L[ℝ] (N × X))) (hB : Continuous B) (hD : Continuous D) (κ : Or (zK V)) (ν : Or (zK N)) {o : ∀ p, Or (D p)} (ho : IsOrn D o) :
    IsOrn (fun p => (c p).op (B p) (D p)) fun p => constrOr (c p) (B p) κ ν (o p) := by
  have h1 := ConstraintCut.continuous_op c hc hB hD
  refine IsOrn.of_sum_left h1 ν ?_
  have h2 : Continuous fun p => prodOp (zK V) (D p) := continuous_prodOp.comp (continuous_const.prodMk hD)
  have h3 := IsOrn.glue h2 (continuous_prodOp.comp (continuous_const (y := zK N) |>.prodMk h1)) hc continuous_const (fun p => (c p).near (B p) (D p)) (IsOrn.sum continuous_const hD (isOrn_const κ) ho)
  refine (funext fun p => constrOr_spec (c p) (B p) κ ν (o p) : (fun p => sumRay ν (constrOr (c p) (B p) κ ν (o p))) = _) ▸ h3

/-- **Local descriptions of the kernels**: if `e_p` is continuous for the norm and `e_{p₀}` is onto, then near `p₀` the kernels `ker e_p` are described by the space `ker e_{p₀}`, with a continuous family of isomorphisms; in particular `e_p` is onto near `p₀`. -/
theorem exists_local_cut (he : Continuous e) (p₀ : P) (h₀ : Function.Surjective (e p₀)) :
    ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧ ∃ c : ∀ p : U, ConstraintCut (e p) (LinearMap.ker (e p₀ : V × E →ₗ[ℝ] N)), Continuous fun p : U => ((c p).toE : (V × E) →L[ℝ] (N × LinearMap.ker (e p₀ : V × E →ₗ[ℝ] N))) := by
  obtain ⟨c₀, -⟩ := ConstraintCut.exists_ofKer h₀
  let π : (V × E) →L[ℝ] LinearMap.ker (e p₀ : V × E →ₗ[ℝ] N) := .snd ℝ N _ ∘L (c₀.toE : (V × E) →L[ℝ] _)
  have hc : Continuous fun p => (e p).prod π := continuous_prodL he continuous_const
  have h1 : (e p₀).prod π = c₀.toE := ContinuousLinearMap.ext fun w => Prod.ext (c₀.fst_eq w).symm rfl
  let W : Set ((V × E) →L[ℝ] (N × LinearMap.ker (e p₀ : V × E →ₗ[ℝ] N))) := Set.range ((↑) : ((V × E) ≃L[ℝ] (N × LinearMap.ker (e p₀ : V × E →ₗ[ℝ] N))) → _)
  have hW : IsOpen W := ContinuousLinearEquiv.isOpen
  refine ⟨(fun p => (e p).prod π) ⁻¹' W, hW.preimage hc, ⟨c₀.toE, h1.symm⟩, fun p => ⟨p.2.choose, fun w => ?_⟩, ?_⟩
  · exact congrArg Prod.fst (DFunLike.congr_fun p.2.choose_spec w)
  · refine (congrArg Continuous (funext fun p => ?_)).mp (hc.comp continuous_subtype_val)
    exact p.2.choose_spec.symm

end Families

end SFT.Orientation
