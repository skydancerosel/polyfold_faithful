import SFT.Orientation.NeckConstants
import SFT.Orientation.ConstraintPoints
import SFT.Orientation.GlueExample

/-!
# Operators with additional columns

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §6.5.

Let `D : E → F` be Fredholm and `B : V → F` linear, `dim V < ∞`. The operator `D^V (v, x) = B v + D x` on `V × E` has the orientation `κ ∧ o`, `κ` an orientation of `V` and `o` one of `D`, by the homotopy `t B`. The space `V` stands before `E`.

* `colsOp B D`, `colsOr B κ o`: the operator and the orientation `κ ∧ o`.
* **`isOrn_colsOr`**: it is continuous in `B` and `D`; so it is the continuation of `κ ⊕ o` along `t B` (`colsOr_homotopy`).
* `colsOr_colsOr`: columns in two steps, `(κ₁ ⊕ κ₂) ∧ o = κ₁ ∧ (κ₂ ∧ o)`.
* **`glue_cols`**: a total gluing map `(A, Γ)` for `T`, `S` gives `(id × A, Γ)` for the operators with any columns `B₁`, `B₂`, and `κ ∧ r ↦ κ ∧ A r`.
* **`glue_cols_tri`**: the same for `(v, x) ↦ (δ v, A x + L v)`, with `δ : V ≃ V'` and any continuous linear `L : V → E'`.
* `glue_cols_constrOr`: the relation with the orientation of the operator on the kernel of constraints.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation

variable {E F E' F' V V' V₁ V₂ N X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [CompleteSpace V₂]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-! ## 1. The operator and its orientation -/

/-- `0 ⊕ D` on `V × E` and `D^V` differ by an operator of finite rank. -/
theorem isCompact_cols (B : V →L[ℝ] F) (D : FredholmOp E F) :
    IsCompactOperator (plusOp B D - (conjOp (ContinuousLinearEquiv.refl ℝ (V × E)) (punitE F).symm (prodOp (zK V) D)).1) := by
  have h : plusOp B D - (conjOp (ContinuousLinearEquiv.refl ℝ (V × E)) (punitE F).symm (prodOp (zK V) D)).1 = B ∘L .fst ℝ V E := ContinuousLinearMap.ext fun w => by
    change B w.1 + D.1 w.2 - D.1 w.2 = B w.1; rw [add_sub_cancel_right]
  rw [h]
  exact (isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.fst ℝ V E)).clm_comp B

theorem isFredholm_cols (B : V →L[ℝ] F) (D : FredholmOp E F) : (plusOp B D).IsFredholm := by
  have h := isFredholm_add_isCompactOperator (conjOp (ContinuousLinearEquiv.refl ℝ (V × E)) (punitE F).symm (prodOp (zK V) D)).2 (isCompact_cols B D)
  rwa [add_sub_cancel] at h

/-- **The operator with the columns `B`**: `D^V (v, x) = B v + D x`. -/
def colsOp (B : V →L[ℝ] F) (D : FredholmOp E F) : FredholmOp (V × E) F := ⟨plusOp B D, isFredholm_cols B D⟩

theorem colsOp_apply (B : V →L[ℝ] F) (D : FredholmOp E F) (w : V × E) : (colsOp B D).1 w = B w.1 + D.1 w.2 := rfl

theorem near_cols (B : V →L[ℝ] F) (D : FredholmOp E F) : Near (ContinuousLinearEquiv.refl ℝ (V × E)) (punitE F).symm (prodOp (zK V) D) (colsOp B D) := isCompact_cols B D

/-- **The orientation `κ ∧ o`** of `D^V`. -/
def colsOr (B : V →L[ℝ] F) {D : FredholmOp E F} (κ : Or (zK V)) (o : Or D) : Or (colsOp B D) := glue (near_cols B D) (sumRay κ o)

variable (B : V →L[ℝ] F) {D : FredholmOp E F}

theorem colsOr_sgn (κ : Or (zK V)) (o : Or D) (n : ℕ) : colsOr B κ (sgn n o) = sgn n (colsOr B κ o) := by rw [colsOr, sumRay_sgn_right, glue_sgn, colsOr]
theorem colsOr_sgn_left (κ : Or (zK V)) (o : Or D) (n : ℕ) : colsOr B (sgn n κ) o = sgn n (colsOr B κ o) := by rw [colsOr, sumRay_sgn_left, glue_sgn, colsOr]

theorem zero_cols_spec (D : FredholmOp E F) (w : V × E) : (colsOp (0 : V →L[ℝ] F) D).1 (ContinuousLinearEquiv.refl ℝ (V × E) w) = (punitE F).symm ((prodOp (zK V) D).1 w) := zero_add _

/-- For the columns `0` it is the sum. -/
theorem colsOr_zero (κ : Or (zK V)) (o : Or D) : colsOr (0 : V →L[ℝ] F) κ o = conjOr (ContinuousLinearEquiv.refl ℝ (V × E)) (punitE F).symm (zero_cols_spec D) (sumRay κ o) := glue_eq_conjOr _ _ _

section Family

variable {P : Type*} [TopologicalSpace P] {Bf : P → V →L[ℝ] F} {Df : P → FredholmOp E F}

theorem continuous_colsOp (hB : Continuous Bf) (hD : Continuous Df) : Continuous fun p => colsOp (Bf p) (Df p) := (continuous_plusOp hB hD).subtype_mk _

/-- **The orientation is continuous** in the columns and in the operator. -/
theorem isOrn_colsOr (hB : Continuous Bf) (hD : Continuous Df) (κ : Or (zK V)) {o : ∀ p, Or (Df p)} (ho : IsOrn Df o) : IsOrn (fun p => colsOp (Bf p) (Df p)) fun p => colsOr (Bf p) κ (o p) :=
  IsOrn.glue (continuous_prodOp.comp (continuous_const.prodMk hD)) (continuous_colsOp hB hD) continuous_const continuous_const (fun p => near_cols (Bf p) (Df p)) (IsOrn.sum continuous_const hD (isOrn_const κ) ho)

end Family

/-- **The homotopy `t B`** carries `κ ⊕ o` to `κ ∧ o`: the orientations `κ ∧ o` of the operators with the columns `t B`, `t ∈ ℝ`, are a continuous family. -/
theorem colsOr_homotopy (κ : Or (zK V)) (o : Or D) : IsOrn (fun t : ℝ => colsOp (t • B) D) fun t => colsOr (t • B) κ o :=
  isOrn_colsOr (continuous_id.smul continuous_const) continuous_const κ (isOrn_const o)

/-! ## 2. Columns in two steps -/

theorem assoc_cols (B₁ : V₁ →L[ℝ] F) (B₂ : V₂ →L[ℝ] F) (D : FredholmOp E F) (w : (V₁ × V₂) × E) :
    (colsOp B₁ (colsOp B₂ D)).1 (ContinuousLinearEquiv.prodAssoc ℝ V₁ V₂ E w) = ContinuousLinearEquiv.refl ℝ F ((colsOp (B₁.coprod B₂) D).1 w) := by
  change B₁ w.1.1 + (B₂ w.1.2 + D.1 w.2) = B₁ w.1.1 + B₂ w.1.2 + D.1 w.2
  rw [add_assoc]

/-- **`(κ₁ ⊕ κ₂) ∧ o = κ₁ ∧ (κ₂ ∧ o)`.** -/
theorem colsOr_colsOr (B₁ : V₁ →L[ℝ] F) (B₂ : V₂ →L[ℝ] F) (κ₁ : Or (zK V₁)) (κ₂ : Or (zK V₂)) (o : Or D) :
    conjOr (ContinuousLinearEquiv.prodAssoc ℝ V₁ V₂ E) (ContinuousLinearEquiv.refl ℝ F) (assoc_cols B₁ B₂ D) (colsOr (B₁.coprod B₂) (sumK κ₁ κ₂) o) = colsOr B₁ κ₁ (colsOr B₂ κ₂ o) := by
  have n1 : Near (ContinuousLinearEquiv.refl ℝ V₁) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK V₁) (zK V₁) := near_id _
  have g1 := glue_sum n1 (near_cols B₂ D) (n1.sum (near_cols B₂ D)) κ₁ (sumRay κ₂ o)
  rw [glue_refl] at g1
  have m1 : Near (ContinuousLinearEquiv.prodAssoc ℝ V₁ V₂ E) (tgtE F) (prodOp (zK (V₁ × V₂)) D) (prodOp (zK V₁) (prodOp (zK V₂) D)) := near_of_eq (assocK_spec D)
  have m2 : Near (ContinuousLinearEquiv.prodAssoc ℝ V₁ V₂ E) (ContinuousLinearEquiv.refl ℝ F) (colsOp (B₁.coprod B₂) D) (colsOp B₁ (colsOp B₂ D)) := near_of_eq (assoc_cols B₁ B₂ D)
  have s1 : sumRay κ₁ (sumRay κ₂ o) = glue m1 (sumRay (sumK κ₁ κ₂) o) := (conjOr_assocK κ₁ κ₂ o).symm.trans (glue_eq_conjOr m1 _ _).symm
  refine (glue_eq_conjOr m2 _ _).symm.trans ?_
  change glue m2 (glue (near_cols (B₁.coprod B₂) D) (sumRay (sumK κ₁ κ₂) o)) = glue (near_cols B₁ (colsOp B₂ D)) (sumRay κ₁ (glue (near_cols B₂ D) (sumRay κ₂ o)))
  have t1 := (m1.trans (n1.sum (near_cols B₂ D))).trans (near_cols B₁ (colsOp B₂ D))
  rw [← g1, s1, glue_glue m1 _ (m1.trans (n1.sum (near_cols B₂ D))), glue_glue _ (near_cols B₁ (colsOp B₂ D)) t1, glue_glue _ m2 ((near_cols (B₁.coprod B₂) D).trans m2)]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

/-! ## 3. Columns and total gluing maps -/

section Glue

variable {T : FredholmOp E F} {S : FredholmOp E' F'} {A : E ≃L[ℝ] E'} {Γ : F ≃L[ℝ] F'}

/-- **A triangular map of operators with columns.** There is no condition on the columns and on `L`. -/
theorem near_cols_tri (δ : V ≃L[ℝ] V') (h : Near A Γ T S) (L : V →L[ℝ] E') (B₁ : V →L[ℝ] F) (B₂ : V' →L[ℝ] F') : Near (triE δ A L) Γ (colsOp B₁ T) (colsOp B₂ S) := by
  refine near_of_isCompact ?_
  have h1 : IsCompactOperator (S.1 ∘L (A : E →L[ℝ] E') - (Γ : F →L[ℝ] F') ∘L T.1) := by
    have h2 : IsCompactOperator ((S.1 - (conjOp A Γ T).1) ∘L (A : E →L[ℝ] E')) := IsCompactOperator.comp_clm h (A : E →L[ℝ] E')
    refine (congrArg (fun f : E →L[ℝ] F' => IsCompactOperator f) (ContinuousLinearMap.ext fun x => ?_)).mp h2
    change S.1 (A x) - (conjOp A Γ T).1 (A x) = S.1 (A x) - Γ (T.1 x)
    rw [conjOp_spec]
  have h3 : (colsOp B₂ S).1 ∘L (triE δ A L : (V × E) →L[ℝ] (V' × E')) - (Γ : F →L[ℝ] F') ∘L (colsOp B₁ T).1 =
      (B₂ ∘L (δ : V →L[ℝ] V') + S.1 ∘L L - (Γ : F →L[ℝ] F') ∘L B₁) ∘L .fst ℝ V E + (S.1 ∘L (A : E →L[ℝ] E') - (Γ : F →L[ℝ] F') ∘L T.1) ∘L .snd ℝ V E := ContinuousLinearMap.ext fun w => by
    change B₂ (δ w.1) + S.1 (A w.2 + L w.1) - Γ (B₁ w.1 + T.1 w.2) = B₂ (δ w.1) + S.1 (L w.1) - Γ (B₁ w.1) + (S.1 (A w.2) - Γ (T.1 w.2))
    rw [map_add, map_add]; abel
  rw [h3]
  exact ((isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.fst ℝ V E)).clm_comp (B₂ ∘L (δ : V →L[ℝ] V') + S.1 ∘L L - (Γ : F →L[ℝ] F') ∘L B₁)).add
    (h1.comp_clm (ContinuousLinearMap.snd ℝ V E))

/-- **Columns and total gluing maps, the triangular form**: `(v, x) ↦ (δ v, A x + L v)` takes `κ ∧ r` to `δ κ ∧ A r`. -/
theorem glue_cols_tri (δ : V ≃L[ℝ] V') (h : Near A Γ T S) (L : V →L[ℝ] E') (B₁ : V →L[ℝ] F) (B₂ : V' →L[ℝ] F') (κ : Or (zK V)) (r : Or T) :
    glue (near_cols_tri δ h L B₁ B₂) (colsOr B₁ κ r) = colsOr B₂ (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) κ) (glue h r) := by
  rw [colsOr, colsOr, ← glue_triangular δ h L κ r, glue_glue _ _ ((near_cols B₁ T).trans (near_cols_tri δ h L B₁ B₂)), glue_glue _ _ ((near_triE δ h L).trans (near_cols B₂ S))]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

theorem near_cols_glue (h : Near A Γ T S) (B₁ : V →L[ℝ] F) (B₂ : V →L[ℝ] F') : Near ((ContinuousLinearEquiv.refl ℝ V).prodCongr A) Γ (colsOp B₁ T) (colsOp B₂ S) := by
  have h1 := near_cols_tri (ContinuousLinearEquiv.refl ℝ V) h 0 B₁ B₂
  have e : triE (ContinuousLinearEquiv.refl ℝ V) A (0 : V →L[ℝ] E') = (ContinuousLinearEquiv.refl ℝ V).prodCongr A := ContinuousLinearEquiv.ext (funext fun v => Prod.ext rfl (add_zero _))
  rwa [e] at h1

/-- **Columns and total gluing maps**: `id_V × A` takes `κ ∧ r` to `κ ∧ A r`, for any columns `B₁`, `B₂`. -/
theorem glue_cols (h : Near A Γ T S) (B₁ : V →L[ℝ] F) (B₂ : V →L[ℝ] F') (κ : Or (zK V)) (r : Or T) : glue (near_cols_glue h B₁ B₂) (colsOr B₁ κ r) = colsOr B₂ κ (glue h r) := by
  have h1 := glue_cols_tri (ContinuousLinearEquiv.refl ℝ V) h 0 B₁ B₂ κ r
  rw [conjOr_refl] at h1
  rw [← h1]
  have e : ∀ v : V × E, (ContinuousLinearEquiv.refl ℝ V).prodCongr A v = triE (ContinuousLinearEquiv.refl ℝ V) A (0 : V →L[ℝ] E') v := fun v => Prod.ext rfl (add_zero (A v.2)).symm
  exact glue_congr _ _ e (fun _ => rfl) _

end Glue

/-! ## 4. Columns and constraints -/

variable {e : (V × E) →L[ℝ] N} (c : ConstraintCut e X)

theorem cpt_cols (D : FredholmOp E F) : Cpt (colsOp B D) (colsOp (0 : V →L[ℝ] F) D) := by
  have e1 : (colsOp (0 : V →L[ℝ] F) D).1 - (colsOp B D).1 = (-B) ∘L .fst ℝ V E := ContinuousLinearMap.ext fun w => by
    change (0 : V →L[ℝ] F) w.1 + D.1 w.2 - (B w.1 + D.1 w.2) = (-B) w.1
    rw [_root_.zero_apply, _root_.neg_apply]; abel
  change IsCompactOperator ((colsOp (0 : V →L[ℝ] F) D).1 - (colsOp B D).1)
  rw [e1]
  exact (isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.fst ℝ V E)).clm_comp (-B)

theorem cols_zero_spec (D : FredholmOp E F) (w : V × E) : (prodOp (zK V) D).1 (ContinuousLinearEquiv.refl ℝ (V × E) w) = punitE F ((colsOp (0 : V →L[ℝ] F) D).1 w) := Prod.ext rfl (zero_add (D.1 w.2)).symm

/-- The operator on `ker e` and the operator with columns. -/
theorem near_cols_cut (D : FredholmOp E F) : Near c.toE (punitE F) (colsOp B D) (prodOp (zK N) (c.op B D)) := by
  have n1 : Near (ContinuousLinearEquiv.refl ℝ (V × E)) (punitE F) (colsOp (0 : V →L[ℝ] F) D) (prodOp (zK V) D) := near_of_eq (cols_zero_spec D)
  have n2 := ((near_refl (cpt_cols B D)).trans n1).trans (c.near B D)
  have e1 : ((ContinuousLinearEquiv.refl ℝ (V × E)).trans (ContinuousLinearEquiv.refl ℝ (V × E))).trans c.toE = c.toE := ContinuousLinearEquiv.ext (funext fun _ => rfl)
  have e2 : ((ContinuousLinearEquiv.refl ℝ F).trans (punitE F)).trans (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F)) = punitE F := ContinuousLinearEquiv.ext (funext fun _ => rfl)
  rwa [e1, e2] at n2

/-- **`ν ⊕ constrOr = κ ∧ o`** under the isomorphism `V × E ≃ N × ker e`. -/
theorem glue_cols_constrOr (κ : Or (zK V)) (ν : Or (zK N)) (o : Or D) : glue (near_cols_cut B c D) (colsOr B κ o) = sumRay ν (constrOr c B κ ν o) := by
  rw [colsOr, constrOr_spec, glue_glue _ _ ((near_cols B D).trans (near_cols_cut B c D))]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

end SFT.Orientation
