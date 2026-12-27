import SFT.Orientation.ColumnOr
import SFT.Orientation.StackOrder

/-!
# The orientation of an operator with one column over a sum of isomorphisms

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on polyfolds and symplectic field theory* (arXiv 1808.07147).

Let `D : E → F` be an isomorphism and let `B : ℝ → F` be a column. The operator `(t, x) ↦ B t + D x` is onto, and its kernel is the line spanned by `(1, - D⁻¹ B 1)`.

* `isoExp h o`: `0` if `o` is the orientation `1 ⊗ 1*` of the isomorphism, and `1` if it is not; `sumRay_eq_sgn_unitOr`;
* **`colsOr_unitOr`**: `e ∧ (1 ⊗ 1*)` is the orientation of the operator with the column `B` for which a vector of the kernel with a positive first component is positive. The column does not matter;
* **`colsOr_product`**: if `D = (D_u ⊕ D_v) ⊕ D_C` with isomorphisms `D_u`, `D_v`, `D_C`, then `e ∧ ((o_u ⊕ o_v) ⊕ 1 ⊗ 1*)` is the orientation of the kernel by the first component, times the signs of `o_u` and `o_v`;
* **`tr_colsOr_product`**: the same for an operator which is transported along compact perturbations to an operator of this form;
* **`stackOr_two_lines_eq`**: for two operators `ℝ → 0`, the upper one first, the glued orientation is `- (e₁ + e₂) ∧ e₂`: minus the common shift, followed by the shift of the upper floor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]

/-! ## 1. The sign of an orientation of an isomorphism -/

open Classical in
/-- The exponent of the sign of an orientation of an isomorphism. -/
def isoExp {T : FredholmOp E F} (h : IsIso T) (o : Or T) : ℕ := if o = unitOr h then 0 else 1

theorem eq_sgn_unitOr {T : FredholmOp E F} (h : IsIso T) (o : Or T) : o = sgn (isoExp h o) (unitOr h) := by
  unfold isoExp
  split_ifs with h1
  · rw [h1, sgn_of_even Even.zero]
  · exact (eq_or_eq_sgn (unitOr h) o).resolve_left h1

theorem sumRay_eq_sgn_unitOr {T : FredholmOp E₁ F₁} {S : FredholmOp E₂ F₂} (h : IsIso T) (h' : IsIso S) (o : Or T) (o' : Or S) : sumRay o o' = sgn (isoExp h o + isoExp h' o') (unitOr (h.sum h')) := by
  conv_lhs => rw [eq_sgn_unitOr h o, eq_sgn_unitOr h' o']
  rw [sumRay_sgn_left, sumRay_sgn_right, sgn_sgn, sumRay_unitOr h h']

/-! ## 2. One column over an isomorphism -/

variable (B : ℝ →L[ℝ] F) {D : FredholmOp E F}

/-- An isomorphism as a continuous linear equivalence. -/
def IsIso.equiv (h : IsIso D) : E ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective D.1 (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2)

theorem IsIso.equiv_apply (h : IsIso D) (x : E) : h.equiv x = D.1 x := rfl

theorem IsIso.apply_symm (h : IsIso D) (y : F) : D.1 (h.equiv.symm y) = y := h.equiv.apply_symm_apply y

/-- The orientation `1` of the operator `ℝ → 0`. -/
def lineK : Or (zK ℝ) := lineOr

/-- The shear `(t, x) ↦ (t, x - D⁻¹ B t)`. -/
def shearCol (h : IsIso D) : (ℝ × E) ≃L[ℝ] (ℝ × E) := triE (ContinuousLinearEquiv.refl ℝ ℝ) (ContinuousLinearEquiv.refl ℝ E) (-((h.equiv.symm : F →L[ℝ] E) ∘L B))

theorem shearCol_spec (h : IsIso D) (w : ℝ × E) : (colsOp B D).1 (shearCol B h w) = ContinuousLinearEquiv.refl ℝ F ((colsOp (0 : ℝ →L[ℝ] F) D).1 w) := by
  change B w.1 + D.1 (w.2 + -h.equiv.symm (B w.1)) = 0 + D.1 w.2
  rw [map_add, map_neg, h.apply_symm]
  abel

theorem colsOr_eq_conj (h : IsIso D) (κ : Or (zK ℝ)) (o : Or D) : colsOr B κ o = conjOr (shearCol B h) (ContinuousLinearEquiv.refl ℝ F) (shearCol_spec B h) (colsOr 0 κ o) := by
  have h1 := glue_cols_tri (ContinuousLinearEquiv.refl ℝ ℝ) (near_refl (Cpt.refl D)) (-((h.equiv.symm : F →L[ℝ] E) ∘L B)) 0 B κ o
  rw [conjOr_refl, glue_refl] at h1
  rw [← h1]
  exact glue_eq_conjOr _ (shearCol_spec B h) _

theorem finrank_ker_cols (h : IsIso D) : 1 = finrank ℝ (Ker (colsOp B D)) := by
  have e1 := (conjKerEquiv (ContinuousLinearEquiv.refl ℝ (ℝ × E)) (punitE F).symm (zero_cols_spec (V := ℝ) D)).finrank_eq
  have e2 := (conjKerEquiv (shearCol B h) (ContinuousLinearEquiv.refl ℝ F) (shearCol_spec B h)).finrank_eq
  have e3 := kerSum_finrank (zK ℝ) D
  have e4 : finrank ℝ (Ker (zK ℝ)) = 1 := finrank_ker_zeroOp
  rw [e4, ← h.ker] at e3
  exact e3.trans (e1.trans e2)

theorem finrank_coker_cols (h : IsIso D) : 0 = finrank ℝ (Coker (colsOp B D)) := by
  have h1 : LinearMap.range ((colsOp B D).1 : ℝ × E →ₗ[ℝ] F) = ⊤ := LinearMap.range_eq_top.2 fun y => by
    obtain ⟨x, hx⟩ := h.2 y
    exact ⟨(0, x), by change B 0 + D.1 x = y; rw [map_zero, zero_add, hx]⟩
  have : Subsingleton (Coker (colsOp B D)) := Submodule.Quotient.subsingleton_iff.2 h1
  exact finrank_zero_of_subsingleton.symm

/-- The orientation of an operator `T` which is onto, with a one-dimensional kernel, given by a vector `k ≠ 0` of the kernel. -/
def kerLineOr {T : FredholmOp E F} (h1 : 1 = finrank ℝ (Ker T)) (h0 : 0 = finrank ℝ (Coker T)) {k : Ker T} (hk : k ≠ 0) : Or T :=
  rayOfNeZero ℝ (vec T (fun _ : Fin 1 => k) h1 (Fin.elim0 : Fin 0 → Coker T) h0) (vec_ne_zero_of (linearIndependent_unique_iff.2 hk) h1 (linearIndependent_empty_type (R := ℝ)) h0)

theorem vec_smul_line {T : FredholmOp E F} (h1 : 1 = finrank ℝ (Ker T)) (h0 : 0 = finrank ℝ (Coker T)) (c : ℝ) (k : Ker T) :
    vec T (fun _ : Fin 1 => c • k) h1 (Fin.elim0 : Fin 0 → Coker T) h0 = c • vec T (fun _ : Fin 1 => k) h1 (Fin.elim0 : Fin 0 → Coker T) h0 := by
  have h2 : wedge (fun _ : Fin 1 => c • k) h1 = c • wedge (fun _ : Fin 1 => k) h1 := Subtype.ext (by
    simp only [coe_wedge, SetLike.val_smul]
    simpa using (ExteriorAlgebra.ιMulti ℝ 1 (M := Ker T)).map_smul_univ (fun _ => c) fun _ => k)
  unfold vec
  rw [h2]
  rfl

theorem kerLineOr_eq_of_pos {T : FredholmOp E F} (h1 : 1 = finrank ℝ (Ker T)) (h0 : 0 = finrank ℝ (Coker T)) {k k' : Ker T} (hk : k ≠ 0) (hk' : k' ≠ 0) {c : ℝ} (hc : 0 < c) (e : k' = c • k) : kerLineOr h1 h0 hk' = kerLineOr h1 h0 hk := by
  subst e
  have n := vec_ne_zero_of (a := fun _ : Fin 1 => k) (linearIndependent_unique_iff.2 hk) h1 (linearIndependent_empty_type (R := ℝ) (v := (Fin.elim0 : Fin 0 → Coker T))) h0
  exact (ray_congr (vec_smul_line h1 h0 c k) _ (smul_ne_zero hc.ne' n)).trans (ray_pos_smul n hc _)

/-- **One column over an isomorphism**: `e ∧ (1 ⊗ 1*)` is the orientation for which the vectors of the kernel with a positive first component are positive. It does not depend on the column. -/
theorem colsOr_unitOr (h : IsIso D) {k : Ker (colsOp B D)} (hk : 0 < k.1.1) (hk0 : k ≠ 0) : colsOr B lineK (unitOr h) = kerLineOr (finrank_ker_cols B h) (finrank_coker_cols B h) hk0 := by
  -- the vector `(1, 0)` and its image
  have z : LinearIndependent ℝ (Fin.elim0 : Fin 0 → Coker zeroOp) := linearIndependent_empty_type
  have n1 : 1 + 0 = finrank ℝ (Ker (prodOp (zK ℝ) D)) := by
    rw [← kerSum_finrank, ← h.ker]; exact congrArg (· + 0) finrank_ker_zeroOp.symm
  have n2 : 0 + 0 = finrank ℝ (Coker (prodOp (zK ℝ) D)) := by
    rw [← cokerSum_finrank, ← h.coker]; exact congrArg (· + 0) finrank_coker_zeroOp.symm
  have g1 := vecSum_vec (T := zK ℝ) (S := D) linearIndependent_lineVec finrank_ker_zeroOp.symm z finrank_coker_zeroOp.symm (linearIndependent_empty_type (R := ℝ) (v := (Fin.elim0 : Fin 0 → Ker D))) h.ker
    (linearIndependent_empty_type (R := ℝ) (v := (Fin.elim0 : Fin 0 → Coker D))) h.coker n1 n2
  rw [zero_mul, pow_zero, one_smul] at g1
  have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
  have li : LinearIndependent ℝ (Fin.append (cokerInl (zK ℝ).1 D.1 ∘ (Fin.elim0 : Fin 0 → Coker zeroOp)) (cokerInr (zK ℝ).1 D.1 ∘ (Fin.elim0 : Fin 0 → Coker D))) := linearIndependent_empty_type
  have s : ∀ w, (colsOp B D).1 (((ContinuousLinearEquiv.refl ℝ (ℝ × E)).trans (shearCol B h)) w) = ((punitE F).symm.trans (ContinuousLinearEquiv.refl ℝ F)) ((prodOp (zK ℝ) D).1 w) := fun w =>
    (shearCol_spec B h w).trans (congrArg _ (zero_cols_spec D w))
  have g2 := conj_vec _ _ s (Fin.append (kerInl (zK ℝ).1 D.1 ∘ lineVec) (kerInr (zK ℝ).1 D.1 ∘ (Fin.elim0 : Fin 0 → Ker D))) n1 li n2
  have m1 := vec_ne_zero_of linearIndependent_lineVec finrank_ker_zeroOp.symm z finrank_coker_zeroOp.symm
  have a1 : sumRay lineK (unitOr h) = rayOfNeZero ℝ _ (vecSum_ne_zero m1 h.unit_ne_zero) := sumRay_ray _ _
  -- the vector `k₀ = (1, - D⁻¹ B 1)`
  have hk₀ : (colsOp B D).1 (shearCol B h (1, 0)) = 0 := (shearCol_spec B h (1, 0)).trans (by change (0 : F) + D.1 0 = 0; rw [map_zero, zero_add])
  let k₀ : Ker (colsOp B D) := ⟨shearCol B h (1, 0), hk₀⟩
  have e0 : k₀.1.1 = 1 := rfl
  have hk₀0 : k₀ ≠ 0 := fun e => one_ne_zero (e0.symm.trans (congrArg (fun q : Ker (colsOp B D) => q.1.1) e))
  have e1 : k = k.1.1 • k₀ := by
    have h1 : B k.1.1 + D.1 k.1.2 = 0 := k.2
    refine Subtype.ext (Prod.ext (by change k.1.1 = k.1.1 * 1; rw [mul_one]) (h.1 ?_))
    change D.1 k.1.2 = D.1 (k.1.1 • (0 + -h.equiv.symm (B 1)))
    rw [zero_add, map_smul, map_neg, h.apply_symm, smul_neg, ← map_smul, smul_eq_mul, mul_one]
    exact eq_neg_of_add_eq_zero_right h1
  rw [kerLineOr_eq_of_pos _ _ hk₀0 hk0 hk e1, colsOr_eq_conj B h, colsOr_zero, conjOr_conjOr _ _ _ _ _ _ s, a1]
  refine ray_congr (((congrArg (conjDetFiber _ _ s) g1).trans g2).trans ?_) _ _
  refine vec_congr (funext fun i => ?_) (funext fun i => isEmptyElim i) _ _ _ _
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  rfl

/-! ## 3. A sum of isomorphisms -/

/-- **One column over a sum of isomorphisms**: `e ∧ (o_u ⊕ o_v ⊕ (1 ⊗ 1*))` is the orientation of the kernel by the first component, times the signs of `o_u` and `o_v`. -/
theorem colsOr_product {Lu : FredholmOp E F} {Lv : FredholmOp E₁ F₁} {Lc : FredholmOp E₂ F₂} (hu : IsIso Lu) (hv : IsIso Lv) (hc : IsIso Lc) (B : ℝ →L[ℝ] (F × F₁) × F₂) (ou : Or Lu) (ov : Or Lv)
    {k : Ker (colsOp B (prodOp (prodOp Lu Lv) Lc))} (hk : 0 < k.1.1) (hk0 : k ≠ 0) :
    colsOr B lineK (sumRay (sumRay ou ov) (unitOr hc)) = sgn (isoExp hu ou + isoExp hv ov) (kerLineOr (finrank_ker_cols B ((hu.sum hv).sum hc)) (finrank_coker_cols B ((hu.sum hv).sum hc)) hk0) := by
  rw [sumRay_eq_sgn_unitOr hu hv, sumRay_sgn_left, sumRay_unitOr (hu.sum hv) hc, colsOr_sgn, colsOr_unitOr B ((hu.sum hv).sum hc) hk hk0]

/-- **The same after a transport.** Let `T_u`, `T_v`, `T_C` be operators with the orientations `o_u`, `o_v` and `o_C`, let `L_u`, `L_v`, `L_C` be isomorphisms which differ from them by compact operators, and let `o_C` be transported to `1 ⊗ 1*`. Then
the orientation `e ∧ (o_u ⊕ o_v ⊕ o_C)` of `T_u ⊕ T_v ⊕ T_C` with any column is transported to the orientation of the kernel by the first component, times the signs of the transported orientations. The column of the operator at the end is arbitrary. -/
theorem tr_colsOr_product {Tu Lu : FredholmOp E F} {Tv Lv : FredholmOp E₁ F₁} {Tc Lc : FredholmOp E₂ F₂} (hu : IsIso Lu) (hv : IsIso Lv) (hc : IsIso Lc) (cu : Cpt Tu Lu) (cv : Cpt Tv Lv) (cc : Cpt Tc Lc) (B₀ B : ℝ →L[ℝ] (F × F₁) × F₂)
    (ou : Or Tu) (ov : Or Tv) {oc : Or Tc} (hoc : tr cc oc = unitOr hc) (c : Cpt (colsOp B₀ (prodOp (prodOp Tu Tv) Tc)) (colsOp B (prodOp (prodOp Lu Lv) Lc))) {k : Ker (colsOp B (prodOp (prodOp Lu Lv) Lc))} (hk : 0 < k.1.1) (hk0 : k ≠ 0) :
    tr c (colsOr B₀ lineK (sumRay (sumRay ou ov) oc)) =
      sgn (isoExp hu (tr cu ou) + isoExp hv (tr cv ov)) (kerLineOr (finrank_ker_cols B ((hu.sum hv).sum hc)) (finrank_coker_cols B ((hu.sum hv).sum hc)) hk0) := by
  have c1 : Cpt (prodOp Tu Tv) (prodOp Lu Lv) := Cpt.sum cu cv
  have c2 : Cpt (prodOp (prodOp Tu Tv) Tc) (prodOp (prodOp Lu Lv) Lc) := Cpt.sum c1 cc
  have h1 := glue_cols (near_refl c2) B₀ B lineK (sumRay (sumRay ou ov) oc)
  rw [glue_refl_eq_tr c2, tr_sum c1 cc, tr_sum cu cv, hoc, colsOr_product hu hv hc B _ _ hk hk0] at h1
  rw [← h1, ← glue_refl_eq_tr c]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

/-! ## 4. Two lines -/

/-- The vectors `e₁ + e₂` and `e₂`: the common shift, and the shift of the upper floor. -/
def shiftVec : Fin 2 → Ker zeroOp₂ := ![⟨(1, 1), ker_zeroOp₂_mem _⟩, ⟨(0, 1), ker_zeroOp₂_mem _⟩]

/-- `(x, y) ↦ (x, y + t x)`. -/
def shiftE (t : ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := triE (ContinuousLinearEquiv.refl ℝ ℝ) (ContinuousLinearEquiv.refl ℝ ℝ) (t • ContinuousLinearMap.id ℝ ℝ)

theorem shiftE_apply (t : ℝ) (v : ℝ × ℝ) : shiftE t v = (v.1, v.2 + t * v.1) := rfl

theorem linearIndependent_shiftVec : LinearIndependent ℝ shiftVec := by
  change LinearIndependent ℝ ![(⟨(1, 1), ker_zeroOp₂_mem _⟩ : Ker zeroOp₂), ⟨(0, 1), ker_zeroOp₂_mem _⟩]
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h2 : (s • ((1 : ℝ), (1 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) : ℝ × ℝ) = 0 := congrArg Subtype.val h
  have a := congrArg Prod.fst h2
  have b := congrArg Prod.snd h2
  simp at a b
  subst a
  simpa using b

/-- The orientation `(e₁ + e₂) ∧ e₂` of `ℝ² → 0`. -/
def shiftOr : Or zeroOp₂ := rayOfNeZero ℝ _ (vec_ne_zero_of linearIndependent_shiftVec finrank_ker_zeroOp₂.symm (linearIndependent_empty_type (R := ℝ) (v := (Fin.elim0 : Fin 0 → Coker zeroOp₂))) finrank_coker_zeroOp₂.symm)

/-- `(e₁ + e₂) ∧ e₂ = e₁ ∧ e₂`. -/
theorem shiftOr_eq : shiftOr = planeOr := by
  have hs : ∀ (t : I) v, zeroOp₂.1 (shiftE t v) = ContinuousLinearEquiv.refl ℝ PUnit.{1} (zeroOp₂.1 v) := fun _ _ => rfl
  have hA : Continuous fun t : I => (shiftE t : ℝ × ℝ →L[ℝ] ℝ × ℝ) := by
    have : (fun t : I => (shiftE t : ℝ × ℝ →L[ℝ] ℝ × ℝ)) = fun t : I => ContinuousLinearMap.id ℝ (ℝ × ℝ) + (t : ℝ) • (ContinuousLinearMap.inr ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ ℝ ℝ) := funext fun t => ContinuousLinearMap.ext fun v =>
      Prod.ext (by change v.1 = v.1 + (t : ℝ) * 0; ring) rfl
    rw [this]
    exact continuous_const.add (continuous_subtype_val.smul continuous_const)
  have h1 := tr_conj_path (T := zeroOp₂) (fun t => shiftE t) (fun _ => ContinuousLinearEquiv.refl ℝ PUnit.{1}) hA continuous_const (fun _ => zeroOp₂) continuous_const hs (fun _ => Cpt.refl _)
    (fun v => by rw [shiftE_apply]; exact Prod.ext rfl (by change v.2 + 0 * v.1 = v.2; ring)) (fun _ => rfl) planeOr
  rw [tr_self] at h1
  rw [h1]
  have z : LinearIndependent ℝ (Fin.elim0 : Fin 0 → Coker zeroOp₂) := linearIndependent_empty_type
  refine Eq.symm (ray_congr ((conj_vec _ _ (hs 1) planeVec finrank_ker_zeroOp₂.symm z finrank_coker_zeroOp₂.symm).trans ?_) _ _)
  refine vec_congr (funext fun i => Subtype.ext ?_) (funext fun i => i.elim0) _ _ _ _
  fin_cases i
  · change ((1 : ℝ), (0 : ℝ) + 1 * 1) = (1, 1); norm_num
  · change ((0 : ℝ), (1 : ℝ) + 1 * 0) = (0, 1); norm_num

/-- **Two lines**: the glued orientation, with the operator of the upper floor first, is minus the common shift followed by the shift of the upper floor. So the boundary sign of a broken pair of cylinders is `-1`. -/
theorem stackOr_two_lines_eq : stackOr spliceCpt_lines isIso_ptOp lineOr lineOr = sgn 1 shiftOr := by rw [stackOr_two_lines, planeOr'_eq, shiftOr_eq]

end SFT.Orientation
