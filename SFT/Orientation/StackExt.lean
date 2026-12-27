import SFT.Orientation.FloorForm
import SFT.Orientation.StackOrder
import SFT.Orientation.SurfaceGlue
import SFT.Orientation.SurfaceOr
import SFT.Orientation.NeckCapBlock

/-!
# Two floors with common constants as one operator with columns

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15.

`A₂`, `A₁` are the operators of the upper and of the lower floor on decaying sections, `T₂`, `T₁` the same operators with the constants `K` at the interface as last variable. `D` is the operator on the disjoint union, `D ≅ A₂ ⊕ A₁`, and `K × E → F` the operator with the columns `c`.

* **`glue_stackMatchOr_ext`**: if `K` has even dimension, then the orientation of the matched operator, the upper floor first, is `κ ∧ (o(A₂) ⊕ o(A₁))` on the disjoint union. There is no sign, for all parities of `A₂` and `A₁`.
* `stackMatchOr_ext_tot`: the same followed by a total gluing. **`stackMatchOr_ext_sgZ`**: with the sign of another order of the ends.
* `even_finrank_pi`: a finite product of spaces with complex structures has even dimension.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module Polyfold

noncomputable section

namespace SFT.Orientation

variable {X₁ X₂ Y₁ Y₂ K E F : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {A₁ : FredholmOp X₁ Y₁} {A₂ : FredholmOp X₂ Y₂} {T₁ : FredholmOp (X₁ × K) Y₁} {T₂ : FredholmOp (X₂ × K) Y₂} {D : FredholmOp E F} {α : (X₂ × X₁) ≃L[ℝ] E} {γ : (Y₂ × Y₁) ≃L[ℝ] F}

variable (K) in
/-- `((x₁, x₂), k) ↦ (k, α (x₂, x₁))`. -/
def stackExtE (α : (X₂ × X₁) ≃L[ℝ] E) : ((X₁ × X₂) × K) ≃L[ℝ] (K × E) :=
  (((ContinuousLinearEquiv.prodComm ℝ X₁ X₂).trans α).prodCongr (ContinuousLinearEquiv.refl ℝ K)).trans (ContinuousLinearEquiv.prodComm ℝ E K)

theorem stackExtE_apply (v : (X₁ × X₂) × K) : stackExtE K α v = (v.2, α (v.1.2, v.1.1)) := rfl

theorem par_ext (h : IsExt A₁ T₁) : Even (par T₁ + (par A₁ + finrank ℝ K)) := by
  have := (near_ext h).even_par
  rwa [par_sum, par_zK] at this

theorem near_stackExt (h₁ : IsExt A₁ T₁) (h₂ : IsExt A₂ T₂) (n : Near α γ (prodOp A₂ A₁) D) (c : K →L[ℝ] F) : Near (stackExtE K α) ((ContinuousLinearEquiv.prodComm ℝ Y₁ Y₂).trans γ) (matchOp T₁ T₂) (colsOp c D) := by
  have n1 := (near_ext (isExt_match h₁ h₂)).symm
  have n2 : Near (ContinuousLinearEquiv.prodComm ℝ (X₁ × X₂) K) (ContinuousLinearEquiv.prodComm ℝ (Y₁ × Y₂) PUnit.{1}) (prodOp (prodOp A₁ A₂) (zK K)) (prodOp (zK K) (prodOp A₁ A₂)) := near_of_eq fun _ => rfl
  have n3 : Near (ContinuousLinearEquiv.prodComm ℝ X₁ X₂) (ContinuousLinearEquiv.prodComm ℝ Y₁ Y₂) (prodOp A₁ A₂) (prodOp A₂ A₁) := near_of_eq fun _ => rfl
  exact Near.congr (((n1.trans n2).trans ((near_id (zK K)).sum (n3.trans n))).trans (near_cols c D)) (fun _ => rfl) fun _ => rfl

/-- **Two floors with common constants are the disjoint union with columns.** The orientation of the matched operator, the upper floor first, is `κ ∧ (r₂ ⊕ r₁)`; there is no sign, if `K` has even dimension. -/
theorem glue_stackMatchOr_ext (hK : Even (finrank ℝ K)) (h₁ : IsExt A₁ T₁) (h₂ : IsExt A₂ T₂) (n : Near α γ (prodOp A₂ A₁) D) (c : K →L[ℝ] F) (h : Near (stackExtE K α) ((ContinuousLinearEquiv.prodComm ℝ Y₁ Y₂).trans γ) (matchOp T₁ T₂) (colsOp c D)) (κ : Or (zK K)) (r₂ : Or A₂) (r₁ : Or A₁) :
    glue h (stackMatchOr κ (extOr h₂ r₂ κ) (extOr h₁ r₁ κ)) = colsOr c κ (glue n (sumRay r₂ r₁)) := by
  have s1 : ∀ v, (prodOp A₁ A₂).1 (ContinuousLinearEquiv.prodComm ℝ X₂ X₁ v) = ContinuousLinearEquiv.prodComm ℝ Y₂ Y₁ ((prodOp A₂ A₁).1 v) := fun _ => rfl
  have m1 := near_of_eq s1
  have m2 : Near (ContinuousLinearEquiv.prodComm ℝ K (X₁ × X₂)) (ContinuousLinearEquiv.prodComm ℝ PUnit.{1} (Y₁ × Y₂)) (prodOp (zK K) (prodOp A₁ A₂)) (prodOp (prodOp A₁ A₂) (zK K)) := near_of_eq fun _ => rfl
  have m3 := m2.trans (near_ext (isExt_match h₁ h₂))
  have e1 : sumRay r₁ r₂ = sgn (par A₂ * par A₁) (glue m1 (sumRay r₂ r₁)) := by
    rw [glue_eq_conjOr m1 s1, sumRay_swap s1, sgn_sgn, sgn_of_even (Even.add_self _)]
  have p₁ := par_ext h₁
  have p₂ := par_ext h₂
  have e2 : Even (par T₂ * par T₁ + finrank ℝ K + par A₁ * finrank ℝ K + par A₂ * par A₁) := by
    simp only [Nat.even_add, Nat.even_mul] at p₁ p₂ hK ⊢; tauto
  have e3 : stackMatchOr κ (extOr h₂ r₂ κ) (extOr h₁ r₁ κ) = glue m3 (sumRay κ (glue m1 (sumRay r₂ r₁))) := by
    rw [stackMatchOr, matchOr_ext, sgn_sgn, e1, glue_ext_swap hK (isExt_match h₁ h₂) κ _ m3, extOr, extOr, sumRay_sgn_left, glue_sgn, sgn_sgn, sgn_of_even e2]
  have z := near_id (zK K)
  have g1 := glue_sum z m1 (z.sum m1) κ (sumRay r₂ r₁)
  have g2 := glue_sum z n (z.sum n) κ (sumRay r₂ r₁)
  rw [glue_refl] at g1 g2
  rw [e3, colsOr, ← g1, ← g2, glue_glue _ _ ((z.sum m1).trans m3), glue_glue _ _ (((z.sum m1).trans m3).trans h), glue_glue _ _ ((z.sum n).trans (near_cols c D))]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

variable {G H G₀ H₀ : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
  {S : FredholmOp G H} {S₀ : FredholmOp G₀ H₀} {A : (K × E) ≃L[ℝ] (G × G₀)} {Γ : F ≃L[ℝ] (H × H₀)}

/-- The same followed by a total gluing of the operator on the disjoint union. -/
theorem stackMatchOr_ext_tot (hK : Even (finrank ℝ K)) (h₁ : IsExt A₁ T₁) (h₂ : IsExt A₂ T₂) (n : Near α γ (prodOp A₂ A₁) D) {c : K →L[ℝ] F} (t : Near A Γ (colsOp c D) (prodOp S S₀)) (h₀ : IsIso S₀)
    (q : Near ((stackExtE K α).trans A) (((ContinuousLinearEquiv.prodComm ℝ Y₁ Y₂).trans γ).trans Γ) (matchOp T₁ T₂) (prodOp S S₀)) (κ : Or (zK K)) (r₂ : Or A₂) (r₁ : Or A₁) :
    glue q (stackMatchOr κ (extOr h₂ r₂ κ) (extOr h₁ r₁ κ)) = sumRay (totGlueOr t h₀ (colsOr c κ (glue n (sumRay r₂ r₁)))) (unitOr h₀) := by
  rw [← glue_glue (near_stackExt h₁ h₂ n c) t q, glue_stackMatchOr_ext hK h₁ h₂ n c, sumRay_totGlueOr]

/-- **The sign of the order.** If the orientation `(-1)^m (r₂ ⊕ r₁)` on the disjoint union gives the orientation `r'` of the glued operator, then the matched operator gives `(-1)^m r'`. -/
theorem stackMatchOr_ext_sgZ (hK : Even (finrank ℝ K)) (h₁ : IsExt A₁ T₁) (h₂ : IsExt A₂ T₂) (n : Near α γ (prodOp A₂ A₁) D) {c : K →L[ℝ] F} (t : Near A Γ (colsOp c D) (prodOp S S₀)) (h₀ : IsIso S₀)
    (q : Near ((stackExtE K α).trans A) (((ContinuousLinearEquiv.prodComm ℝ Y₁ Y₂).trans γ).trans Γ) (matchOp T₁ T₂) (prodOp S S₀)) (κ : Or (zK K)) (r₂ : Or A₂) (r₁ : Or A₁) (m : ZMod 2) {r' : Or S} (hr : r' = totGlueOr t h₀ (colsOr c κ (sgZ m (glue n (sumRay r₂ r₁))))) :
    glue q (stackMatchOr κ (extOr h₂ r₂ κ) (extOr h₁ r₁ κ)) = sgZ m (sumRay r' (unitOr h₀)) := by
  rw [stackMatchOr_ext_tot hK h₁ h₂ n t h₀ q, hr, sgZ, sgZ, colsOr_sgn, totGlueOr_sgn, sumRay_sgn_left, sgn_sgn, sgn_of_even (Even.add_self _)]

/-- A finite product of spaces with complex structures has even dimension. -/
theorem even_finrank_pi {n : ℕ} {P : Fin n → Type*} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, FiniteDimensional ℝ (P i)] (j : ∀ i, P i →L[ℝ] P i) (hj : ∀ i v, j i (j i v) = -v) : Even (finrank ℝ (∀ i, P i)) := by
  rw [Module.finrank_pi_fintype]
  refine Finset.even_sum _ fun i _ => ?_
  have : CompleteSpace (P i) := FiniteDimensional.complete ℝ _
  have h2 := even_par_cplx (T := zK (P i)) (hj i) (JF := ContinuousLinearMap.id ℝ PUnit.{1}) (fun _ => rfl) (isCompact_of_comm fun _ => rfl)
  rwa [par_zK] at h2

end SFT.Orientation
