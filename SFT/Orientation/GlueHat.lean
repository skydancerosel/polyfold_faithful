import SFT.Orientation.GlueLaws

/-!
# The gluing of orientations through the total gluing map

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4: the total gluing of a pair of functions at a node or at a periodic orbit is `(⊕ u, ⊖ u) = (β u₁ + (1 - β) u₂, -(1 - β) u₁ + β u₂)`, up to the normalization of the cut-off functions.
The isomorphism `Splice.equiv` of the index excision is `(c u₁ - s u₂, s u₁ + c u₂)`. The two differ by the sign of `u₂` and of the second value.

* `Splice.hat`: `(u₁, u₂) ↦ (c u₁ + s u₂, -s u₁ + c u₂)`, with the inverse `(v, w) ↦ (c v - s w, s v + c w)`.
* **`glue_hat`**: with this map the gluing of orientations has no sign: the sum `r ⊕ r'` is carried over to `glueOr r r' ⊕ (1 ⊗ 1*)`. The sign `(-1)^{ind T₂}` in `spliceOr` is the one which `u₂ ↦ -u₂` produces.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold SFT.Fredholm

noncomputable section

namespace SFT.Orientation

variable {X₁ X₂ X₃ X₀ Y₁ Y₂ Y₃ Y₀ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]

/-- **The total gluing map** `(u₁, u₂) ↦ (c u₁ + s u₂, -s u₁ + c u₂)`. -/
def _root_.SFT.Fredholm.Splice.hat (R : Splice X₁ X₂ X₃ X₀) : (X₁ × X₂) ≃L[ℝ] (X₃ × X₀) := ((flipLast X₁ X₂).trans R.equiv).trans (flipLast X₃ X₀)

theorem _root_.SFT.Fredholm.Splice.hat_apply (R : Splice X₁ X₂ X₃ X₀) (u : X₁ × X₂) : R.hat u = (R.c₁₃ u.1 + R.s₂₃ u.2, R.c₂₀ u.2 - R.s₁₀ u.1) := by
  refine Prod.ext ?_ ?_
  · change R.c₁₃ u.1 - R.s₂₃ (-u.2) = _; rw [map_neg, sub_neg_eq_add]
  · change -(R.s₁₀ u.1 + R.c₂₀ (-u.2)) = _; rw [map_neg, neg_add_rev, neg_neg, sub_eq_add_neg]

theorem _root_.SFT.Fredholm.Splice.hat_symm_apply (R : Splice X₁ X₂ X₃ X₀) (w : X₃ × X₀) : R.hat.symm w = (R.c₃₁ w.1 - R.s₀₁ w.2, R.s₃₂ w.1 + R.c₀₂ w.2) := by
  refine Prod.ext ?_ ?_
  · change R.c₃₁ w.1 + R.s₀₁ (-w.2) = _; rw [map_neg, sub_eq_add_neg]
  · change -(R.c₀₂ (-w.2) - R.s₃₂ w.1) = _; rw [map_neg, neg_sub, sub_neg_eq_add]

variable [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃] [CompleteSpace X₀] [CompleteSpace Y₁] [CompleteSpace Y₂] [CompleteSpace Y₃] [CompleteSpace Y₀]
variable {R : Splice X₁ X₂ X₃ X₀} {R' : Splice Y₁ Y₂ Y₃ Y₀} {T₁ : FredholmOp X₁ Y₁} {T₂ : FredholmOp X₂ Y₂} {T₃ : FredholmOp X₃ Y₃} {T₀ : FredholmOp X₀ Y₀}

theorem flipLast_comm (T : FredholmOp X₁ Y₁) (S : FredholmOp X₂ Y₂) (v : X₁ × X₂) : (prodOp T S).1 (flipLast X₁ X₂ v) = flipLast Y₁ Y₂ ((prodOp T S).1 v) := Prod.ext rfl (map_neg S.1 v.2)

theorem SpliceCpt.near_hat (h : SpliceCpt R R' T₁ T₂ T₃ T₀) : Near R.hat R'.hat (prodOp T₁ T₂) (prodOp T₃ T₀) := ((near_of_eq (flipLast_comm T₁ T₂)).trans h.near).trans (near_of_eq (flipLast_comm T₃ T₀))

/-- **The gluing of orientations through the total gluing map has no sign.** -/
theorem glue_hat (h : SpliceCpt R R' T₁ T₂ T₃ T₀) (h₀ : IsIso T₀) (r : Or T₁) (r' : Or T₂) : glue h.near_hat (sumRay r r') = sumRay (glueOr h h₀ r r') (unitOr h₀) := by
  have e1 := glue_glue (near_of_eq (flipLast_comm T₁ T₂)) h.near ((near_of_eq (flipLast_comm T₁ T₂)).trans h.near) (sumRay r r')
  have e2 := glue_glue ((near_of_eq (flipLast_comm T₁ T₂)).trans h.near) (near_of_eq (flipLast_comm T₃ T₀)) h.near_hat (sumRay r r')
  rw [← e1] at e2
  refine e2.symm.trans ?_
  have a1 : glue (near_of_eq (flipLast_comm T₁ T₂)) (sumRay r r') = sgn (par T₂) (sumRay r r') := (glue_eq_conjOr _ (flipLast_comm T₁ T₂) _).trans (conjOr_neg_right _ r r')
  have a2 : ∀ q, glue (near_of_eq (flipLast_comm T₃ T₀)) (sumRay q (unitOr h₀)) = sumRay q (unitOr h₀) := fun q => (glue_eq_conjOr _ (flipLast_comm T₃ T₀) _).trans ((conjOr_neg_right _ q (unitOr h₀)).trans (by rw [h₀.par]; exact sgn_of_even Even.zero _))
  have a3 : glue h.near (sgn (par T₂) (sumRay r r')) = sumRay (glueOr h h₀ r r') (unitOr h₀) := (glue_sgn _ _ _).trans (sumRay_glueOr h h₀ r r').symm
  rw [a1, a3, a2]

end SFT.Orientation
