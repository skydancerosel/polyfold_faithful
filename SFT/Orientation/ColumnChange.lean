import SFT.Orientation.ConstraintConj
import SFT.Orientation.ConstraintShift
import SFT.Orientation.CutChange

/-!
# Other columns, and the levels for operators which agree up to a compact operator

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

The operator of a floor is `(v, x) ↦ B v + D x` on `ker e`. Along a map which is not a solution the operators in two charts agree only up to terms of finite rank.

* `near_quot`, `glue_quot`: two operators which are compared with a third one.
* `near_columns`, **`constrOr_columns`**: the orientation `constrOr` for the columns `B` is transported to the one for any other columns `B'`; `glue_of_columns`: the same followed by an isomorphism.
* `near_trans`, **`levelOr_near`**: the orientation on the slice `L` of the shifts is natural for isomorphisms which intertwine the operators up to a compact operator, and take the shifts to the shifts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation

/-! ## 0. Two operators which are compared with a third one -/

section Quot

variable {F X Y Y' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y'] {T : FredholmOp X F} {T₁ : FredholmOp Y F} {T₂ : FredholmOp Y' F} {A : X ≃L[ℝ] Y} {B : X ≃L[ℝ] Y'}

theorem near_congr {A' : X ≃L[ℝ] Y} {Γ Γ' : F ≃L[ℝ] F} (h : Near A Γ T T₁) (hA : ∀ v, A v = A' v) (hΓ : ∀ v, Γ v = Γ' v) : Near A' Γ' T T₁ := by
  obtain rfl : A = A' := ContinuousLinearEquiv.ext (funext hA)
  obtain rfl : Γ = Γ' := ContinuousLinearEquiv.ext (funext hΓ)
  exact h

theorem near_quot (h₁ : Near A (ContinuousLinearEquiv.refl ℝ F) T T₁) (h₂ : Near B (ContinuousLinearEquiv.refl ℝ F) T T₂) : Near (A.symm.trans B) (ContinuousLinearEquiv.refl ℝ F) T₁ T₂ :=
  near_congr (h₁.symm.trans h₂) (fun _ => rfl) fun _ => rfl

theorem glue_quot (h₁ : Near A (ContinuousLinearEquiv.refl ℝ F) T T₁) (h₂ : Near B (ContinuousLinearEquiv.refl ℝ F) T T₂) (r : Or T) : glue (near_quot h₁ h₂) (glue h₁ r) = glue h₂ r := by
  rw [glue_glue _ _ (h₁.trans (near_quot h₁ h₂))]
  exact glue_congr (h₁.trans (near_quot h₁ h₂)) h₂ (fun v => congrArg (fun w => B w) (A.symm_apply_apply v)) (fun _ => rfl) r

variable {T₃ : FredholmOp Y' F} {C : Y ≃L[ℝ] Y'}

theorem near_comp (h₁ : Near A (ContinuousLinearEquiv.refl ℝ F) T T₁) (h₂ : Near C (ContinuousLinearEquiv.refl ℝ F) T₁ T₃) : Near (A.trans C) (ContinuousLinearEquiv.refl ℝ F) T T₃ :=
  near_congr (h₁.trans h₂) (fun _ => rfl) fun _ => rfl

theorem glue_comp (h₁ : Near A (ContinuousLinearEquiv.refl ℝ F) T T₁) (h₂ : Near C (ContinuousLinearEquiv.refl ℝ F) T₁ T₃) (r : Or T) : glue (near_comp h₁ h₂) r = glue h₂ (glue h₁ r) := by
  rw [glue_glue _ _ (h₁.trans h₂)]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

end Quot

/-! ## 1. Other columns -/

section Columns

variable {E F V N X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {e : (V × E) →L[ℝ] N} (c : ConstraintCut e X) (B B' : V →L[ℝ] F) (D : FredholmOp E F)

theorem cpt_columns : Cpt (c.op B D) (c.op B' D) := by
  have e1 : (c.op B' D).1 - (c.op B D).1 = (B' - B) ∘L (.fst ℝ V E ∘L c.incl) := ContinuousLinearMap.ext fun x => by
    change B' (c.incl x).1 + D.1 (c.incl x).2 - (B (c.incl x).1 + D.1 (c.incl x).2) = B' (c.incl x).1 - B (c.incl x).1
    abel
  change IsCompactOperator ((c.op B' D).1 - (c.op B D).1)
  rw [e1]
  exact (isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.fst ℝ V E ∘L c.incl)).clm_comp (B' - B)

/-- The operators for two families of columns differ by an operator of finite rank. -/
theorem near_columns : Near (ContinuousLinearEquiv.refl ℝ X) (ContinuousLinearEquiv.refl ℝ F) (c.op B D) (c.op B' D) := near_refl (cpt_columns c B B' D)

variable {D}

/-- **The columns do not matter.** -/
theorem constrOr_columns (κ : Or (zK V)) (ν : Or (zK N)) (o : Or D) : glue (near_columns c B B' D) (constrOr c B κ ν o) = constrOr c B' κ ν o := by
  refine (constrOr_eq_of ?_).symm
  have k0 : Near (ContinuousLinearEquiv.refl ℝ N) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK N) (zK N) := near_of_eq fun _ => rfl
  have k1 : Near ((ContinuousLinearEquiv.refl ℝ N).prodCongr (ContinuousLinearEquiv.refl ℝ X)) ((ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ F)) (prodOp (zK N) (c.op B D)) (prodOp (zK N) (c.op B' D)) := k0.sum (near_columns c B B' D)
  have h1 := glue_sum k0 (near_columns c B B' D) k1 ν (constrOr c B κ ν o)
  rw [glue_refl] at h1
  rw [← h1, constrOr_spec, glue_glue _ _ ((c.near B D).trans k1)]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {S : FredholmOp Y F} {Θ : X ≃L[ℝ] Y}

variable {c B B'} in
/-- An isomorphism which intertwines the operator for the columns `B'` with `S` also intertwines the one for `B`, up to an operator of finite rank. -/
theorem near_of_columns (h : ∀ x, S.1 (Θ x) = ContinuousLinearEquiv.refl ℝ F ((c.op B' D).1 x)) : Near Θ (ContinuousLinearEquiv.refl ℝ F) (c.op B D) S :=
  near_congr ((near_columns c B B' D).trans (near_of_eq h)) (fun _ => rfl) fun _ => rfl

variable {c B B'} in
theorem glue_of_columns (h : ∀ x, S.1 (Θ x) = ContinuousLinearEquiv.refl ℝ F ((c.op B' D).1 x)) (κ : Or (zK V)) (ν : Or (zK N)) (o : Or D) :
    glue (near_of_columns (B := B) h) (constrOr c B κ ν o) = conjOr Θ (ContinuousLinearEquiv.refl ℝ F) h (constrOr c B' κ ν o) := by
  rw [← constrOr_columns c B B', ← glue_eq_conjOr (near_of_eq h) h, glue_glue _ _ ((near_columns c B B' D).trans (near_of_eq h))]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

end Columns

/-! ## 2. The levels -/

section Level

variable {F W X X' L L' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']
  {T : FredholmOp X F} {T' : FredholmOp X' F} (d : ShiftSplit T W L) (d' : ShiftSplit T' W L') (φ : X ≃L[ℝ] X')

/-- The splitting `d'` as a splitting for the operator `φ T φ⁻¹`. -/
def ShiftSplit.conj (hs : ∀ w, φ (d.shift w) = d'.shift w) : ShiftSplit (conjOp φ (ContinuousLinearEquiv.refl ℝ F) T) W L' where
  toE := d'.toE
  zero w := by
    change (conjOp φ (ContinuousLinearEquiv.refl ℝ F) T).1 (d'.shift w) = 0
    rw [← hs, conjOp_spec]
    exact d.zero w

variable (h : Near φ (ContinuousLinearEquiv.refl ℝ F) T T')

include h in
theorem cpt_op_conj (hs : ∀ w, φ (d.shift w) = d'.shift w) : Cpt (d.conj d' φ hs).op d'.op :=
  IsCompactOperator.comp_clm (f := T'.1 - (conjOp φ (ContinuousLinearEquiv.refl ℝ F) T).1) h d'.incl

include h in
/-- The induced isomorphism of the slices intertwines the operators up to a compact operator. -/
theorem near_trans (hs : ∀ w, φ (d.shift w) = d'.shift w) : Near (d.trans d' φ hs) (ContinuousLinearEquiv.refl ℝ F) d.op d'.op := by
  have e : (d.conj d' φ hs).op = conjOp (d.trans d' φ hs) (ContinuousLinearEquiv.refl ℝ F) d.op := eq_conjOp (d.trans d' φ hs) (ContinuousLinearEquiv.refl ℝ F) (d.trans_op (d.conj d' φ hs) φ hs (conjOp_spec φ (ContinuousLinearEquiv.refl ℝ F) T))
  change Cpt (conjOp (d.trans d' φ hs) (ContinuousLinearEquiv.refl ℝ F) d.op) d'.op
  rw [← e]
  exact cpt_op_conj d d' φ h hs

/-- **The orientation on the slice is natural**, for isomorphisms which intertwine the operators up to a compact operator. -/
theorem levelOr_near (hs : ∀ w, φ (d.shift w) = d'.shift w) (τ : Or (zK W)) (r : Or T) : glue (near_trans d d' φ h hs) (levelOr d τ r) = levelOr d' τ (glue h r) := by
  let d₁ := d.conj d' φ hs
  have h1 := levelOr_natural d d₁ φ hs (conjOp_spec φ (ContinuousLinearEquiv.refl ℝ F) T) τ r
  have h2 : glue (near_trans d d' φ h hs) (levelOr d τ r) = tr (cpt_op_conj d d' φ h hs) (levelOr d₁ τ (conjOr φ (ContinuousLinearEquiv.refl ℝ F) (conjOp_spec φ _ T) r)) := by
    rw [← h1]; exact glue_eq _ _ _ _
  rw [h2]
  refine (levelOr_eq_of ?_).symm
  have k0 : Cpt (zK W) (zK W) := Cpt.refl _
  have h3 := tr_sum k0 (cpt_op_conj d d' φ h hs) (k0.sum (cpt_op_conj d d' φ h hs)) τ (levelOr d₁ τ (conjOr φ (ContinuousLinearEquiv.refl ℝ F) (conjOp_spec φ _ T) r))
  rw [tr_self] at h3
  rw [← h3, levelOr_spec]
  exact tr_conj d'.toE (punitE F) d₁.intertwines d'.intertwines h _ _

end Level

end SFT.Orientation
