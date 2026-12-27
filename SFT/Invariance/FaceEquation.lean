import SFT.Orientation.FaceReference

/-!
# The equation between the orientations at a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8.

`IsFaceGluing` is a list of data of the gluing of two floors at the building itself. Its result `IsFaceGluing.glue_eq` is an equation between the three orientations. The equation can be transported along a path of buildings, also from a building to one with nodes, where there are no such data; and it is all that is used for the signs.

* **`IsFaceEquation`**: in the coordinates `a₂`, `g₂` the operator `T` is up to a compact operator a column next to `T_u ⊕ T_v ⊕ T_C`, `T_C` an isomorphism, and its orientation is `(-1)^j h ∧ (o_u ⊕ o_v ⊕ (1 ⊗ 1*))`;
* `IsFaceGluing.isFaceEquation`: the gluing gives the equation;
* `IsFaceEquation.congr`, `IsFaceEquation.cpt`: only the parity of `j` is relevant, and `T`, `T_u`, `T_v` can be changed by compact operators, if the orientations are transported;
* **`IsFaceEquation.tr_frame`**: for operators which are onto with a kernel, the orientation is the frame `(k, a_u, a_v)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module Polyfold Topology SFT.Fredholm

noncomputable section

namespace SFT.Orientation

variable {E F E₀ F₀ E₀' F₀' C₁ D₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀]
  [NormedAddCommGroup E₀'] [NormedSpace ℝ E₀'] [CompleteSpace E₀'] [NormedAddCommGroup F₀'] [NormedSpace ℝ F₀'] [CompleteSpace F₀'] [NormedAddCommGroup C₁] [NormedSpace ℝ C₁] [CompleteSpace C₁] [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [CompleteSpace D₁]
  {a₂ : E ≃L[ℝ] (ℝ × ((E₀ × E₀') × C₁))} {g₂ : F ≃L[ℝ] ((F₀ × F₀') × D₁)} {T T' S : FredholmOp E F} {Tu Tu' Lu : FredholmOp E₀ F₀} {Tv Tv' Lv : FredholmOp E₀' F₀'} {Tc : FredholmOp C₁ D₁} {ic : IsIso Tc}

section Refl

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {a : E ≃L[ℝ] G} {g : F ≃L[ℝ] H} {R R' : FredholmOp G H}

theorem near_trans_refl (h : Near a g T R) (h' : Near (ContinuousLinearEquiv.refl ℝ G) (ContinuousLinearEquiv.refl ℝ H) R R') : Near a g T R' := by
  have h1 := h.trans h'
  rwa [show a.trans (ContinuousLinearEquiv.refl ℝ G) = a from ContinuousLinearEquiv.ext (funext fun _ => rfl), show g.trans (ContinuousLinearEquiv.refl ℝ H) = g from ContinuousLinearEquiv.ext (funext fun _ => rfl)] at h1

theorem near_refl_trans' (h' : Near (ContinuousLinearEquiv.refl ℝ E) (ContinuousLinearEquiv.refl ℝ F) T' T) (h : Near a g T R) : Near a g T' R := h'.trans h

theorem glue_glue_refl (h : Near a g T R) (h' : Near (ContinuousLinearEquiv.refl ℝ G) (ContinuousLinearEquiv.refl ℝ H) R R') (h'' : Near a g T R') (w : Or T) : glue h' (glue h w) = glue h'' w :=
  (glue_glue h h' (h.trans h') w).trans (glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _)

theorem glue_refl_glue (h' : Near (ContinuousLinearEquiv.refl ℝ E) (ContinuousLinearEquiv.refl ℝ F) T T') (h : Near a g T' R) (h'' : Near a g T R) (w : Or T) : glue h (glue h' w) = glue h'' w :=
  (glue_glue h' h (h'.trans h) w).trans (glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _)

end Refl

/-- **The equation between the orientations at a face**: in the coordinates `a₂`, `g₂` the operator `T` is up to a compact operator a column next to `T_u ⊕ T_v ⊕ T_C`, and `w = (-1)^j h ∧ (o_u ⊕ o_v ⊕ (1 ⊗ 1*))`. -/
def IsFaceEquation (a₂ : E ≃L[ℝ] (ℝ × ((E₀ × E₀') × C₁))) (g₂ : F ≃L[ℝ] ((F₀ × F₀') × D₁)) (ic : IsIso Tc) (w : Or T) (ou : Or Tu) (ov : Or Tv) (j : ℕ) : Prop :=
  ∃ (B : ℝ →L[ℝ] (F₀ × F₀') × D₁) (nr : Near a₂ g₂ T (colsOp B (prodOp (prodOp Tu Tv) Tc))), glue nr w = sgn j (colsOr B lineK (sumRay (sumRay ou ov) (unitOr ic)))

/-- **The gluing of the floors gives the equation.** -/
theorem IsFaceGluing.isFaceEquation {w : Or T} {ou : Or Tu} {ov : Or Tv} {j : ℕ} (h : IsFaceGluing (Tc := Tc) a₂ g₂ w ou ov j) (ic : IsIso Tc) : IsFaceEquation a₂ g₂ ic w ou ov j := ⟨0, h.glue_eq ic 0⟩

namespace IsFaceEquation

variable {w : Or T} {ou : Or Tu} {ov : Or Tv} {j : ℕ}

/-- Only the parity of `j` is relevant. -/
theorem congr (h : IsFaceEquation a₂ g₂ ic w ou ov j) {j' : ℕ} (hj : Even (j + j')) : IsFaceEquation a₂ g₂ ic w ou ov j' :=
  h.imp fun _ h => h.imp fun _ h => h.trans (sgn_congr hj _)

/-- **A change of the operators by compact operators**: the equation holds for the transported orientations. -/
theorem cpt (h : IsFaceEquation a₂ g₂ ic w ou ov j) (cT : Cpt T T') (cu : Cpt Tu Tu') (cv : Cpt Tv Tv') : IsFaceEquation a₂ g₂ ic (tr cT w) (tr cu ou) (tr cv ov) j := by
  obtain ⟨B, nr, hr⟩ := h
  have c0 : Cpt (prodOp Tu Tv) (prodOp Tu' Tv') := Cpt.sum cu cv
  have c1 : Cpt (prodOp (prodOp Tu Tv) Tc) (prodOp (prodOp Tu' Tv') Tc) := Cpt.sum c0 (Cpt.refl Tc)
  have m : Near (ContinuousLinearEquiv.refl ℝ (ℝ × ((E₀ × E₀') × C₁))) (ContinuousLinearEquiv.refl ℝ ((F₀ × F₀') × D₁)) (colsOp B (prodOp (prodOp Tu Tv) Tc)) (colsOp B (prodOp (prodOp Tu' Tv') Tc)) := near_cols_glue (near_refl c1) B B
  have n₁ : Near a₂ g₂ T (colsOp B (prodOp (prodOp Tu' Tv') Tc)) := near_trans_refl nr m
  have n : Near a₂ g₂ T' (colsOp B (prodOp (prodOp Tu' Tv') Tc)) := near_refl_trans' (near_refl cT.symm) n₁
  have h1 := glue_cols (near_refl c1) B B lineK (sumRay (sumRay ou ov) (unitOr ic))
  rw [glue_refl_eq_tr c1, tr_sum c0 (Cpt.refl Tc), tr_sum cu cv, tr_self] at h1
  have h2 : glue n₁ w = sgn j (colsOr B lineK (sumRay (sumRay (Orientation.tr cu ou) (Orientation.tr cv ov)) (unitOr ic))) := by
    rw [← glue_glue_refl nr m n₁, hr, glue_sgn, ← h1]
    exact congrArg _ (glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _)
  refine ⟨B, n, ?_⟩
  rw [← h2, ← glue_refl_eq_tr cT]
  exact glue_refl_glue (near_refl cT) n n₁ w

/-- **Operators which are onto with a kernel**, for example at a curve and a block. If `L_u`, `L_v` have the orientations of the frames `a_u`, `a_v` up to `(-1)^{j_u}`, `(-1)^{j_v}`, and `S` is in the coordinates a column next to `L_u ⊕ L_v ⊕ T_C`, then the orientation of `S` is `(-1)^{j + j_u + j_v}` times the frame `(k, a_u, a_v)`, `h(k) > 0`. -/
theorem tr_frame (h : IsFaceEquation a₂ g₂ ic w ou ov j) (su : Function.Surjective Lu.1) (sv : Function.Surjective Lv.1) (cu : Cpt Tu Lu) (cv : Cpt Tv Lv) (cS : Cpt T S) {B : ℝ →L[ℝ] (F₀ × F₀') × D₁}
    (hS : ∀ x, (colsOp B (prodOp (prodOp Lu Lv) Tc)).1 (a₂ x) = g₂ (S.1 x)) (hs : Function.Surjective S.1)
    {nu nv ju jv : ℕ} {au : Fin nu → Ker Lu} (hau : LinearIndependent ℝ au) (hnu : nu = finrank ℝ (Ker Lu)) (hou : tr cu ou = sgn ju (kerOr su hau hnu)) {av : Fin nv → Ker Lv} (hav : LinearIndependent ℝ av) (hnv : nv = finrank ℝ (Ker Lv)) (hov : tr cv ov = sgn jv (kerOr sv hav hnv))
    {b : Fin (1 + (nu + nv)) → Ker S} (hb : LinearIndependent ℝ b) (hm : 1 + (nu + nv) = finrank ℝ (Ker S)) (hpos : 0 < (a₂ (b (Fin.castAdd (nu + nv) 0)).1).1) (e₁ : ∀ i, a₂ (b (Fin.natAdd 1 (Fin.castAdd nv i))).1 = (0, (((au i).1, 0), 0)))
    (e₂ : ∀ i, a₂ (b (Fin.natAdd 1 (Fin.natAdd nu i))).1 = (0, ((0, (av i).1), 0))) : tr cS w = sgn (j + (ju + jv)) (kerOr hs hb hm) := by
  obtain ⟨C, nr, hr⟩ := h
  exact tr_block_frame su sv ic cu cv (Cpt.refl _) (tr_self _ _) cS nr hr hS hs hau hnu hou hav hnv hov hb hm hpos e₁ e₂

end IsFaceEquation

end SFT.Orientation
