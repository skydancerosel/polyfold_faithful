import SFT.Orientation.StabLocal
import SFT.Orientation.GlueExample
import SFT.Orbit.OrbitProfile
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Examples for the signs

Small examples for the conventions of Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15, and Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

* **`glueOr_two_lines`**: `T₁ = T₂ = (ℝ → 0)`, glued to `ℝ² → 0`: the orientations `e₁`, `e₂` are glued to `e₁ ∧ e₂`. The glued section of `(x, y)` is `x e₁ + y e₂`; the rotation takes `(x, y)` to `x e₁ - y e₂`, and the sign `(-1)^{ind T₂}` in `spliceOr` compensates this.
* `gluing_parameter_lt`: if the upper floor is moved up by `t > 0`, the gluing parameter `r`, given by `φ(r)` = length of the neck, becomes smaller. So the shift of the upper floor `∂_{a,u}` is an **outward** vector at the boundary `r = 0`.
* `det_shift_outward`: `∂_a = ∂_{a,u} + ∂_{a,v}` and `h = ∂_{a,u}` have the determinant `-1` in the basis `∂_{a,u}`, `∂_{a,v}`; `det_outward_shift`: in the order `h, ∂_a` it is `1`.
* `NeckPert.locPert`: operators changed in a neck of the cylinder satisfy the hypotheses of `LocPert`, with the trivial stabilization of the isomorphism `T₀`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation

/-! ## 1. Two lines -/

/-- The operator `ℝ × ℝ → 0`. -/
def zeroOp₂ : FredholmOp (ℝ × ℝ) PUnit.{1} := ⟨0, isFredholm_of_finiteDimensional _⟩

/-- The cut-off maps for two sections with disjoint supports: `x e₁` and `y e₂`; nothing is left over on the neck. -/
def spliceLines : Splice ℝ ℝ (ℝ × ℝ) PUnit.{1} where
  c₁₃ := ContinuousLinearMap.inl ℝ ℝ ℝ
  s₂₃ := ContinuousLinearMap.inr ℝ ℝ ℝ
  s₁₀ := 0
  c₂₀ := 0
  c₃₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  s₀₁ := 0
  s₃₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  c₀₂ := 0
  one₁ x := add_zero x
  one₂ y := add_zero y
  one₃ z := Prod.ext (add_zero z.1) (zero_add z.2)
  one₀ _ := Subsingleton.elim _ _
  comm₂₁ _ := rfl
  comm₁₂ _ := rfl
  comm₀₃ _ := rfl
  comm₃₀ _ := rfl

/-- The cut-off maps for the values, all in the space `0`. -/
def splicePt : Splice PUnit.{1} PUnit.{1} PUnit.{1} PUnit.{1} where
  c₁₃ := 0
  s₂₃ := 0
  s₁₀ := 0
  c₂₀ := 0
  c₃₁ := 0
  s₀₁ := 0
  s₃₂ := 0
  c₀₂ := 0
  one₁ _ := Subsingleton.elim _ _
  one₂ _ := Subsingleton.elim _ _
  one₃ _ := Subsingleton.elim _ _
  one₀ _ := Subsingleton.elim _ _
  comm₂₁ _ := rfl
  comm₁₂ _ := rfl
  comm₀₃ _ := rfl
  comm₃₀ _ := rfl

/-- The operator `0 → 0`. -/
def ptOp : FredholmOp PUnit.{1} PUnit.{1} := ⟨0, isFredholm_of_finiteDimensional _⟩

theorem isIso_ptOp : IsIso ptOp := ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

theorem spliceCpt_lines : SpliceCpt spliceLines splicePt zeroOp zeroOp zeroOp₂ ptOp :=
  ⟨isCompactOperator_of_eq_zero fun _ => Subsingleton.elim _ _, isCompactOperator_of_eq_zero fun _ => Subsingleton.elim _ _, isCompactOperator_of_eq_zero fun _ => Subsingleton.elim _ _, isCompactOperator_of_eq_zero fun _ => Subsingleton.elim _ _⟩

theorem ker_zeroOp_mem (x : ℝ) : x ∈ Ker zeroOp := Subsingleton.elim _ _
theorem ker_zeroOp₂_mem (x : ℝ × ℝ) : x ∈ Ker zeroOp₂ := Subsingleton.elim _ _

theorem finrank_ker_zeroOp₂ : finrank ℝ (Ker zeroOp₂) = 2 := by
  have : Ker zeroOp₂ = ⊤ := LinearMap.ker_eq_top.2 (LinearMap.ext fun _ => rfl)
  rw [this, finrank_top, finrank_prod, finrank_self]

theorem finrank_coker_zeroOp₂ : finrank ℝ (Coker zeroOp₂) = 0 := by
  have : Subsingleton (Coker zeroOp₂) := Submodule.Quotient.subsingleton_iff.2 (Subsingleton.elim _ _)
  exact finrank_zero_of_subsingleton

/-- The vector `1` of the kernel of `ℝ → 0`. -/
def lineVec : Fin 1 → Ker zeroOp := fun _ => ⟨1, ker_zeroOp_mem 1⟩

/-- The vectors `e₁`, `e₂` of the kernel of `ℝ² → 0`. -/
def planeVec : Fin 2 → Ker zeroOp₂ := ![⟨(1, 0), ker_zeroOp₂_mem _⟩, ⟨(0, 1), ker_zeroOp₂_mem _⟩]

theorem linearIndependent_lineVec : LinearIndependent ℝ lineVec := linearIndependent_unique_iff.2 fun h => one_ne_zero (congrArg Subtype.val h)

theorem linearIndependent_planeVec : LinearIndependent ℝ planeVec := by
  change LinearIndependent ℝ ![(⟨(1, 0), ker_zeroOp₂_mem _⟩ : Ker zeroOp₂), ⟨(0, 1), ker_zeroOp₂_mem _⟩]
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg Subtype.val h
  have h2 : (s • ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) : ℝ × ℝ) = 0 := h1
  have a := congrArg Prod.fst h2
  have b := congrArg Prod.snd h2
  simp at a b
  exact ⟨a, b⟩

theorem vec_ne_zero_of {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {T : FredholmOp E F} {n l : ℕ} {a : Fin n → Ker T} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (Ker T)) {d : Fin l → Coker T}
    (hd : LinearIndependent ℝ d) (hl : l = finrank ℝ (Coker T)) : vec T a hn d hl ≠ 0 :=
  tmul_ne_zero_of_ne_zero ((wedge_ne_zero_iff _).2 ha) (dualVec_ne_zero finrank_maxPow ((wedge_ne_zero_iff _).2 hd))

/-- The orientation `e` of `ℝ → 0`. -/
def lineOr : Or zeroOp := rayOfNeZero ℝ _ (vec_ne_zero_of linearIndependent_lineVec finrank_ker_zeroOp.symm (linearIndependent_empty_type (R := ℝ) (v := (Fin.elim0 : Fin 0 → Coker zeroOp))) finrank_coker_zeroOp.symm)

/-- The orientation `e₁ ∧ e₂` of `ℝ² → 0`. -/
def planeOr : Or zeroOp₂ := rayOfNeZero ℝ _ (vec_ne_zero_of linearIndependent_planeVec finrank_ker_zeroOp₂.symm (linearIndependent_empty_type (R := ℝ) (v := (Fin.elim0 : Fin 0 → Coker zeroOp₂))) finrank_coker_zeroOp₂.symm)

/-- `(x, y) ↦ x e₁ + y e₂`, with the component `0` on the neck. -/
def linesE : (ℝ × ℝ) ≃L[ℝ] ((ℝ × ℝ) × PUnit.{1}) := ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.inl ℝ (ℝ × ℝ) PUnit.{1}) (ContinuousLinearMap.fst ℝ (ℝ × ℝ) PUnit.{1}) (fun _ => rfl) (fun _ => rfl)

/-- **`e₁` and `e₂` are glued to `e₁ ∧ e₂`.** -/
theorem glueOr_two_lines : glueOr spliceCpt_lines isIso_ptOp lineOr lineOr = planeOr := by
  refine glueOr_eq_of _ _ ?_
  -- the change of the sign of the second line
  have d1 : ∀ v, (prodOp zeroOp zeroOp).1 ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ (M := ℝ)) v) = (ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.neg ℝ (M := PUnit.{1})) ((prodOp zeroOp zeroOp).1 v) := fun _ => Subsingleton.elim _ _
  have d2 : ∀ v, (prodOp zeroOp₂ ptOp).1 (spliceLines.equiv v) = splicePt.equiv ((prodOp zeroOp zeroOp).1 v) := fun _ => Subsingleton.elim _ _
  have d3 : ∀ v, (prodOp zeroOp₂ ptOp).1 (linesE v) = splicePt.equiv ((prodOp zeroOp zeroOp).1 v) := fun _ => Subsingleton.elim _ _
  have e1 : glue spliceCpt_lines.near (sumRay lineOr lineOr) = conjOr spliceLines.equiv splicePt.equiv d2 (sumRay lineOr lineOr) := glue_eq_conjOr _ d2 _
  have d4 : ∀ v, (prodOp zeroOp₂ ptOp).1 ((((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ (M := ℝ))).trans linesE) v) = (((ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.neg ℝ (M := PUnit.{1}))).trans splicePt.equiv) ((prodOp zeroOp zeroOp).1 v) := fun _ => Subsingleton.elim _ _
  have e2 : conjOr spliceLines.equiv splicePt.equiv d2 (sumRay lineOr lineOr) = conjOr linesE splicePt.equiv d3 (conjOr _ _ d1 (sumRay lineOr lineOr)) := by
    refine Eq.trans ?_ (conjOr_conjOr _ _ d1 _ _ d3 d4 _).symm
    refine conjOr_congr (fun v => ?_) (fun _ => Subsingleton.elim _ _) _ _ _
    refine Prod.ext (Prod.ext ?_ ?_) (Subsingleton.elim _ _)
    · change v.1 - 0 = v.1; exact sub_zero _
    · change 0 - v.2 = -v.2; exact zero_sub _
  rw [spliceOr, e1, e2, conjOr_neg_right d1, conjOr_sgn, sgn_sgn, sgn_of_even (Even.add_self _)]
  -- the two wedges
  have z : LinearIndependent ℝ (Fin.elim0 : Fin 0 → Coker zeroOp) := linearIndependent_empty_type
  have z₂ : LinearIndependent ℝ (Fin.elim0 : Fin 0 → Coker zeroOp₂) := linearIndependent_empty_type
  have h1 : 1 + 1 = finrank ℝ (Ker (prodOp zeroOp zeroOp)) := by rw [← kerSum_finrank, finrank_ker_zeroOp]
  have h2 : 0 + 0 = finrank ℝ (Coker (prodOp zeroOp zeroOp)) := by rw [← cokerSum_finrank, finrank_coker_zeroOp]
  have h3 : 2 + 0 = finrank ℝ (Ker (prodOp zeroOp₂ ptOp)) := by rw [← kerSum_finrank, finrank_ker_zeroOp₂, ← isIso_ptOp.ker]
  have h4 : 0 + 0 = finrank ℝ (Coker (prodOp zeroOp₂ ptOp)) := by rw [← cokerSum_finrank, finrank_coker_zeroOp₂, ← isIso_ptOp.coker]
  have g1 := vecSum_vec (T := zeroOp) (S := zeroOp) linearIndependent_lineVec finrank_ker_zeroOp.symm z finrank_coker_zeroOp.symm linearIndependent_lineVec finrank_ker_zeroOp.symm z finrank_coker_zeroOp.symm h1 h2
  have g2 := vecSum_vec (T := zeroOp₂) (S := ptOp) linearIndependent_planeVec finrank_ker_zeroOp₂.symm z₂ finrank_coker_zeroOp₂.symm (linearIndependent_empty_type (R := ℝ) (v := (Fin.elim0 : Fin 0 → Ker ptOp))) isIso_ptOp.ker
    (linearIndependent_empty_type (R := ℝ) (v := (Fin.elim0 : Fin 0 → Coker ptOp))) isIso_ptOp.coker h3 h4
  rw [zero_mul, pow_zero, one_smul] at g1 g2
  have li : LinearIndependent ℝ (Fin.append (cokerInl zeroOp.1 zeroOp.1 ∘ (Fin.elim0 : Fin 0 → Coker zeroOp)) (cokerInr zeroOp.1 zeroOp.1 ∘ (Fin.elim0 : Fin 0 → Coker zeroOp))) := by
    have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
    exact linearIndependent_empty_type
  have g3 := conj_vec linesE splicePt.equiv d3 (Fin.append (kerInl zeroOp.1 zeroOp.1 ∘ lineVec) (kerInr zeroOp.1 zeroOp.1 ∘ lineVec)) h1 li h2
  have a1 : sumRay planeOr (unitOr isIso_ptOp) = rayOfNeZero ℝ _ (vecSum_ne_zero (vec_ne_zero_of linearIndependent_planeVec finrank_ker_zeroOp₂.symm z₂ finrank_coker_zeroOp₂.symm) isIso_ptOp.unit_ne_zero) := sumRay_ray _ _
  have n1 := vec_ne_zero_of linearIndependent_lineVec finrank_ker_zeroOp.symm z finrank_coker_zeroOp.symm
  have a2 : sumRay lineOr lineOr = rayOfNeZero ℝ _ (vecSum_ne_zero n1 n1) := sumRay_ray _ _
  rw [a1, a2]
  refine ray_congr (g2.trans (Eq.trans ?_ ((congrArg (conjDetFiber linesE splicePt.equiv d3) g1).trans g3).symm)) _ _
  have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
  refine vec_congr (funext fun i => Subtype.ext ?_) (funext fun i => isEmptyElim i) _ _ _ _
  fin_cases i
  · rfl
  · rfl

/-! ## 2. The outward vector at a broken curve -/

/-- **If the neck becomes longer the gluing parameter becomes smaller**: `φ(r') = φ(r) + t`, `t > 0`. -/
theorem gluing_parameter_lt {r r' t : ℝ} (hr : 0 < r) (hr' : 0 < r') (ht : 0 < t) (h : GWMemoir.Neck.expProfile r' = GWMemoir.Neck.expProfile r + t) : r' < r :=
  (SFT.expProfile_lt_iff hr hr').1 (by rw [h]; linarith)

/-- `∂_a ∧ h` for `h = ∂_{a,u}`. -/
theorem det_shift_outward : Matrix.det !![(1 : ℝ), 1; 1, 0] = -1 := by rw [Matrix.det_fin_two_of]; norm_num

/-- `h ∧ ∂_a = ∂_{a,u} ∧ ∂_{a,v}` for `h = ∂_{a,u}`. -/
theorem det_outward_shift : Matrix.det !![(1 : ℝ), 1; 0, 1] = 1 := by rw [Matrix.det_fin_two_of]; norm_num

/-! ## 3. A neck of a cylinder -/

section Neck

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

/-- The stabilization without parameters and conditions. -/
def noStab (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : Stab E F PUnit.{1} PUnit.{1} := ⟨0, 0⟩

theorem noStab_op (T : FredholmOp E F) : (noStab E F).op T = prodOp T ptOp := Subtype.ext (ContinuousLinearMap.ext fun v => Prod.ext (add_zero (T.1 v.1)) rfl)

theorem noStab_good {T : FredholmOp E F} (h : IsIso T) : (noStab E F).Good T := by
  change IsIso _
  rw [noStab_op]; exact h.sum isIso_ptOp

theorem noStab_unitTr {T S : FredholmOp E F} (h : UnitTr T S) : UnitTr ((noStab E F).op T) ((noStab E F).op S) := by
  rw [noStab_op, noStab_op]; exact h.sum (UnitTr.refl isIso_ptOp)

theorem noStab_G {T : FredholmOp E F} (h : (noStab E F).Good T) {W : F →L[ℝ] E} (hW : ∀ e, W (T.1 e) = e) : Stab.G h = W := ContinuousLinearMap.ext fun f => by
  have e := Stab.T_G h f
  have e' : T.1 (Stab.G h f) = f := (add_zero _).symm.trans e
  rw [← hW (Stab.G h f), e']

/-- **An operator changed in a neck** satisfies the hypotheses of the localization, with the same spaces for the model. -/
theorem NeckPert.locPert {T T₀ : FredholmOp E F} {Q : F →L[ℝ] E} {M : ℝ} {κ : E →L[ℝ] F} {χ : E →L[ℝ] E} {χ' : F →L[ℝ] F} {S : FredholmOp E F} (h : NeckPert T T₀ Q M κ χ χ' S) (hχ : ‖χ‖ ≤ M) :
    LocPert (noStab E F) T T₀ (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ F) M κ χ χ' S := by
  have r : ∀ e, κ (χ e) = κ e := fun e => DFunLike.congr_fun h.right e
  obtain ⟨S₀, s1, s2, W, -, w2, w3⟩ := h.unit
  refine ⟨h.isCompact, fun e => (h.op e).trans (congrArg (T.1 e + ·) (r e).symm), r, fun e => DFunLike.congr_fun h.left e, h.norm_κ, hχ, h.norm_χ', S₀, noStab_good s2.choose_spec.choose, s1, noStab_unitTr s2, ?_⟩
  rw [noStab_G _ w2]; exact w3

end Neck

end SFT.Orientation
