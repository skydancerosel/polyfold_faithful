import SFT.Orientation.ProductKernel

/-!
# The operator at a face in block form

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (math/0010059), §1.8.

At a building with two nontrivial curves on two floors the tangent space splits into the parameter `h` of the gluing, the variations of the two curves, and the variations over the trivial cylinders. An operator which respects the splitting is a column `h` next to `L_u ⊕ L_v ⊕ L_C`. If `L_u`, `L_v`, `L_C` are isomorphisms, the
kernel is a line on which `h` is a coordinate.

* `conjOr_kerLineOr`: the orientation given by a vector of the kernel, in other coordinates.
* `finrank_ker_block`, `finrank_coker_block`: the dimensions of kernel and cokernel.
* **`tr_block`**: if an orientation is `(-1)^j h ∧ (o_u ⊕ o_v ⊕ o_C)` in the coordinates of the splitting, then on the operator in block form it is `(-1)^j ε_u ε_v` times the ray of the vectors of the kernel with `h > 0`.
* `exists_block_of_triangular`: if the values over the trivial cylinders also depend on the variations of the two curves, other coordinates over the trivial cylinders give the block form; `h` and the variations of the two curves are kept.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation

variable {E F G H E₀ F₀ E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]

/-! ## 1. Other coordinates -/

/-- The orientation given by a vector of the kernel, in other coordinates. -/
theorem conjOr_kerLineOr (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H) {T : FredholmOp E F} {S : FredholmOp G H} (h : ∀ v, S.1 (A v) = Γ (T.1 v)) (h1 : 1 = finrank ℝ (Ker T)) (h0 : 0 = finrank ℝ (Coker T)) (h1' : 1 = finrank ℝ (Ker S)) (h0' : 0 = finrank ℝ (Coker S))
    {k : Ker T} (hk : k ≠ 0) {k' : Ker S} (hk' : k' ≠ 0) (e : k'.1 = A k.1) : conjOr A Γ h (kerLineOr h1 h0 hk) = kerLineOr h1' h0' hk' := by
  refine ray_congr ((conj_vec A Γ h (fun _ : Fin 1 => k) h1 (linearIndependent_empty_type (R := ℝ)) h0).trans ?_) _ _
  exact vec_congr (funext fun _ => Subtype.ext e.symm) (funext fun i => i.elim0) _ _ _ _

/-! ## 2. The block form -/

variable {Tu Lu : FredholmOp E₀ F₀} {Tv Lv : FredholmOp E₁ F₁} {Tc Lc : FredholmOp E₂ F₂} {T S : FredholmOp E F} {a : E ≃L[ℝ] (ℝ × ((E₀ × E₁) × E₂))} {g : F ≃L[ℝ] ((F₀ × F₁) × F₂)} {B : ℝ →L[ℝ] (F₀ × F₁) × F₂}

theorem finrank_ker_block (hu : IsIso Lu) (hv : IsIso Lv) (hc : IsIso Lc) (hS : ∀ x, (colsOp B (prodOp (prodOp Lu Lv) Lc)).1 (a x) = g (S.1 x)) : 1 = finrank ℝ (Ker S) :=
  (finrank_ker_cols B ((hu.sum hv).sum hc)).trans (conjKerEquiv a g hS).finrank_eq.symm

theorem finrank_coker_block (hu : IsIso Lu) (hv : IsIso Lv) (hc : IsIso Lc) (hS : ∀ x, (colsOp B (prodOp (prodOp Lu Lv) Lc)).1 (a x) = g (S.1 x)) : 0 = finrank ℝ (Coker S) :=
  (finrank_coker_cols B ((hu.sum hv).sum hc)).trans (conjCokerEquiv a g hS).finrank_eq.symm

/-- **The orientation of an operator in block form.** Let `(a, g)` take `T` up to a compact operator to a column next to `T_u ⊕ T_v ⊕ T_C`, and the orientation `o` of `T` to `(-1)^j h ∧ (o_u ⊕ o_v ⊕ o_C)`. Let `S` differ from `T` by a compact operator, and let `(a, g)` take `S` to a column next to `L_u ⊕ L_v ⊕ L_C` with isomorphisms
`L_u`, `L_v`, `L_C`, where `o_C` is transported to `1 ⊗ 1*`. Then the orientation of `S` is `(-1)^j ε_u ε_v` times the ray of a vector `k` of the kernel with `h(k) > 0`; `ε_u`, `ε_v` compare the orientations of `L_u`, `L_v` with `1 ⊗ 1*`. -/
theorem tr_block (hu : IsIso Lu) (hv : IsIso Lv) (hc : IsIso Lc) (cu : Cpt Tu Lu) (cv : Cpt Tv Lv) (cc : Cpt Tc Lc) {B₀ : ℝ →L[ℝ] (F₀ × F₁) × F₂} (ou : Or Tu) (ov : Or Tv) {oc : Or Tc} (hoc : tr cc oc = unitOr hc) (cS : Cpt T S)
    (n : Near a g T (colsOp B₀ (prodOp (prodOp Tu Tv) Tc))) {o : Or T} {j : ℕ} (ho : glue n o = sgn j (colsOr B₀ lineK (sumRay (sumRay ou ov) oc))) (hS : ∀ x, (colsOp B (prodOp (prodOp Lu Lv) Lc)).1 (a x) = g (S.1 x))
    (h1 : 1 = finrank ℝ (Ker S)) (h0 : 0 = finrank ℝ (Coker S)) {k : Ker S} (hk : k ≠ 0) (hpos : 0 < (a k.1).1) :
    tr cS o = sgn (j + (isoExp hu (tr cu ou) + isoExp hv (tr cv ov))) (kerLineOr h1 h0 hk) := by
  have c1 : Cpt (prodOp (prodOp Tu Tv) Tc) (prodOp (prodOp Lu Lv) Lc) := Cpt.sum (Cpt.sum cu cv) cc
  have m : Near (ContinuousLinearEquiv.refl ℝ (ℝ × ((E₀ × E₁) × E₂))) (ContinuousLinearEquiv.refl ℝ ((F₀ × F₁) × F₂)) (colsOp B₀ (prodOp (prodOp Tu Tv) Tc)) (colsOp B (prodOp (prodOp Lu Lv) Lc)) := near_cols_glue (near_refl c1) B₀ B
  have c : Cpt (colsOp B₀ (prodOp (prodOp Tu Tv) Tc)) (colsOp B (prodOp (prodOp Lu Lv) Lc)) := m
  let k' : Ker (colsOp B (prodOp (prodOp Lu Lv) Lc)) := ⟨a k.1, (hS k.1).trans ((congrArg g k.2).trans (map_zero g))⟩
  have hk' : k' ≠ 0 := fun e => hpos.ne' (congrArg (fun q : Ker (colsOp B (prodOp (prodOp Lu Lv) Lc)) => q.1.1) e)
  have nS : Near a g S (colsOp B (prodOp (prodOp Lu Lv) Lc)) := near_of_eq hS
  refine glue_injective nS ?_
  rw [← glue_refl_eq_tr cS, glue_glue (near_refl cS) nS ((near_refl cS).trans nS), glue_sgn, glue_eq_conjOr nS hS, conjOr_kerLineOr a g hS h1 h0 (finrank_ker_cols B ((hu.sum hv).sum hc)) (finrank_coker_cols B ((hu.sum hv).sum hc)) hk hk' rfl, ← sgn_sgn,
    ← tr_colsOr_product hu hv hc cu cv cc B₀ B ou ov hoc c hpos hk', ← tr_sgn, ← ho, ← glue_refl_eq_tr c, glue_glue n (near_refl c) (n.trans (near_refl c))]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

/-! ## 3. The triangular form -/

/-- **From the triangular to the block form.** If the values over the trivial cylinders depend also on the variations of the two curves by an operator `R`, and `L_C` is an isomorphism, then in the coordinates `c + L_C⁻¹ R(u, v)` over the trivial cylinders the operator has block form. The parameter `h` and the variations of the two curves
are the same. -/
theorem exists_block_of_triangular (hc : IsIso Lc) (R : (E₀ × E₁) →L[ℝ] F₂) (a : E ≃L[ℝ] (ℝ × ((E₀ × E₁) × E₂))) (hS : ∀ x, g (S.1 x) = B (a x).1 + ((Lu.1 (a x).2.1.1, Lv.1 (a x).2.1.2), R (a x).2.1 + Lc.1 (a x).2.2)) :
    ∃ a' : E ≃L[ℝ] (ℝ × ((E₀ × E₁) × E₂)), (∀ x, (a' x).1 = (a x).1 ∧ (a' x).2.1 = (a x).2.1) ∧ ∀ x, (colsOp B (prodOp (prodOp Lu Lv) Lc)).1 (a' x) = g (S.1 x) := by
  let r : (E₀ × E₁) →L[ℝ] E₂ := (hc.equiv.symm : F₂ →L[ℝ] E₂) ∘L R
  refine ⟨a.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (triE (ContinuousLinearEquiv.refl ℝ (E₀ × E₁)) (ContinuousLinearEquiv.refl ℝ E₂) r)), fun x => ⟨rfl, rfl⟩, fun x => ?_⟩
  rw [hS x]
  change B (a x).1 + ((Lu.1 (a x).2.1.1, Lv.1 (a x).2.1.2), Lc.1 ((a x).2.2 + hc.equiv.symm (R (a x).2.1))) = _
  rw [map_add, hc.apply_symm, add_comm (Lc.1 _)]

end SFT.Orientation
