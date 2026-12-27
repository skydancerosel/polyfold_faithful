import SFT.Orientation.StackExt
import SFT.Orientation.StrongConj
import SFT.Orientation.FloorSurfForm

/-!
# Two floors with common constants, read by a stabilization of the disjoint union

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The operators of the two floors with the constants at the interface are `T_i (x, k) = A_i x + c_i k`. On the disjoint union the operator is `(k, x) ↦ D x + c k`, with `D` the sum of `A₂`, `A₁`, the upper floor first, and `c` the pair of `c₂`, `c₁`.

* **`colsOp_stackExtE`**: in these coordinates the matched operator is the operator of the disjoint union, without a compact term.
* **`read_stackMatchOr`**: so a stabilization of the disjoint union reads the orientation of the matched operator as `κ ∧ (o(A₂) ⊕ o(A₁))`.
* **`read_glued_stack`**: if a stabilization of the glued operator reads the glued orientation as the stabilization of the disjoint union reads the orientation before the gluing, then it reads the orientation of the glued operator for an order of the ends as the one of the matched operator, up to the sign of this order.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module Polyfold

noncomputable section

namespace SFT.Orientation

variable {X₁ X₂ Y₁ Y₂ E F K C N : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [CompleteSpace C] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N]
  {A₁ : FredholmOp X₁ Y₁} {A₂ : FredholmOp X₂ Y₂} {D : FredholmOp E F} {α : (X₂ × X₁) ≃L[ℝ] E} {γ : (Y₂ × Y₁) ≃L[ℝ] F} {c : K →L[ℝ] F} {c₂ : K →L[ℝ] Y₂} {c₁ : K →L[ℝ] Y₁}

theorem isExt_rowOp (c₂ : K →L[ℝ] Y₂) (A₂ : FredholmOp X₂ Y₂) : IsExt A₂ (rowOp c₂ A₂) := fun x => by rw [rowOp_apply, map_zero, add_zero]

/-- **The matched operator is the operator of the disjoint union** with the columns `c = (c₂, c₁)`, in the coordinates `(k, (x₂, x₁))`. -/
theorem colsOp_stackExtE (hD : ∀ x₂ x₁, D.1 (α (x₂, x₁)) = γ (A₂.1 x₂, A₁.1 x₁)) (hc : ∀ k, c k = γ (c₂ k, c₁ k)) (v : (X₁ × X₂) × K) :
    (colsOp c D).1 (stackExtE K α v) = ((ContinuousLinearEquiv.prodComm ℝ Y₁ Y₂).trans γ) ((matchOp (rowOp c₁ A₁) (rowOp c₂ A₂)).1 v) := by
  obtain ⟨⟨x₁, x₂⟩, k⟩ := v
  have h1 : (matchOp (rowOp c₁ A₁) (rowOp c₂ A₂)).1 ((x₁, x₂), k) = (A₁.1 x₁ + c₁ k, A₂.1 x₂ + c₂ k) := Prod.ext (rowOp_apply c₁ A₁ x₁ k) (rowOp_apply c₂ A₂ x₂ k)
  rw [h1, stackExtE_apply, colsOp_apply, hD, hc]
  change _ = γ (A₂.1 x₂ + c₂ k, A₁.1 x₁ + c₁ k)
  rw [← map_add, Prod.mk_add_mk, add_comm (c₂ k), add_comm (c₁ k)]

variable (hD : ∀ x₂ x₁, D.1 (α (x₂, x₁)) = γ (A₂.1 x₂, A₁.1 x₁)) (hc : ∀ k, c k = γ (c₂ k, c₁ k)) {𝒮 : Stab (K × E) F C N}

include hD in
theorem near_stack : Near α γ (prodOp A₂ A₁) D := near_of_eq fun v => hD v.1 v.2

include hD hc in
/-- The stabilization in the coordinates of the two floors is good. -/
theorem good_pull_stack (h : 𝒮.Good (colsOp c D)) : (𝒮.pull (stackExtE K α) ((ContinuousLinearEquiv.prodComm ℝ Y₁ Y₂).trans γ)).Good (matchOp (rowOp c₁ A₁) (rowOp c₂ A₂)) :=
  (Stab.pull_good_iff (colsOp_stackExtE hD hc)).2 h

include hc in
/-- **The reading of the orientation of the matched operator.** -/
theorem read_stackMatchOr (hK : Even (finrank ℝ K)) (h : 𝒮.Good (colsOp c D)) (h' : (𝒮.pull (stackExtE K α) ((ContinuousLinearEquiv.prodComm ℝ Y₁ Y₂).trans γ)).Good (matchOp (rowOp c₁ A₁) (rowOp c₂ A₂))) (κ : Or (zK K)) (r₂ : Or A₂) (r₁ : Or A₁) :
    Stab.read h' (stackMatchOr κ (extOr (isExt_rowOp c₂ A₂) r₂ κ) (extOr (isExt_rowOp c₁ A₁) r₁ κ)) = Stab.read h (colsOr c κ (glue (near_stack hD) (sumRay r₂ r₁))) := by
  have e := colsOp_stackExtE hD hc
  rw [← Stab.read_pull e h' h, ← glue_eq_conjOr (near_of_eq e) e, glue_stackMatchOr_ext hK (isExt_rowOp c₁ A₁) (isExt_rowOp c₂ A₂) (near_stack hD) c (near_of_eq e)]

variable {G H G₀ H₀ : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
  {S S' : FredholmOp G H} {S₀ : FredholmOp G₀ H₀} {A : (K × E) ≃L[ℝ] (G × G₀)} {Γ : F ≃L[ℝ] (H × H₀)}

include hc in
/-- **The glued operator and the matched operator have the same reading**, up to the sign `z` of the order of the ends. `r'` is the orientation of the glued operator for this order; `t` is the total gluing, `𝒮'` a stabilization on the glued surface which reads each glued orientation as `𝒮` reads the orientation before the gluing. -/
theorem read_glued_stack (hK : Even (finrank ℝ K)) (h : 𝒮.Good (colsOp c D)) (h' : (𝒮.pull (stackExtE K α) ((ContinuousLinearEquiv.prodComm ℝ Y₁ Y₂).trans γ)).Good (matchOp (rowOp c₁ A₁) (rowOp c₂ A₂))) (κ : Or (zK K)) (r₂ : Or A₂) (r₁ : Or A₁)
    {t : Near A Γ (colsOp c D) (prodOp S S₀)} {h₀ : IsIso S₀} (k : Cpt S S') {𝒮' : Stab G H C N} (g : 𝒮'.Good S') (hr : ∀ o, Stab.read g (tr k (totGlueOr t h₀ o)) = Stab.read h o)
    {z : ZMod 2} {m : ℕ} (hm : (m : ZMod 2) = z) {r' : Or S} (e : r' = totGlueOr t h₀ (colsOr c κ (sgZ z (glue (near_stack hD) (sumRay r₂ r₁))))) :
    Stab.read g (sgn m (tr k r')) = Stab.read h' (stackMatchOr κ (extOr (isExt_rowOp c₂ A₂) r₂ κ) (extOr (isExt_rowOp c₁ A₁) r₁ κ)) := by
  rw [read_stackMatchOr hD hc hK h h', ← hr, e, ← hm, sgZ_cast, colsOr_sgn, totGlueOr_sgn, tr_sgn, sgn_sgn, sgn_of_even (Even.add_self m)]

end SFT.Orientation
