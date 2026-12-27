import SFT.Orientation.GluingData
import SFT.Orientation.FaceProduct

/-!
# The orientation at a face from the gluing of two floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §6.6.

The orientation at a building with two floors is obtained in two steps. The gluing of the two floors gives `w = (-1)^{ind L₂ + 1 + m} h ∧ o(L₂) ⊕ o(L₁)`, `IsGluing.orient`. Each floor consists of a curve and of trivial cylinders, whose operators on the slices are isomorphisms. Here both steps are combined.

* **`glue_reference`**: the orientation in coordinates `T_x ≅ ℝ × ((T_u × T_v) × T_C)` which agree with those of the floors up to a positive factor of the parameter, a column, isomorphisms for the cylinders, and off-diagonal terms from the curves to the cylinders (`glue_low`: they do not change the orientation).
* `IsFaceGluing`: all data of the two steps together.
* **`IsFaceGluing.glue_eq`**: the orientation in these coordinates.
* **`IsFaceGluing.tr_frame`**: the version for operators which are onto with a kernel, for example at a curve and a block: the orientation is the frame `(k, a_u, a_v)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

/-! ## Off-diagonal terms -/

section Low

variable {X Y C D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

/-- `(x, c) ↦ (x, c + N x)`. -/
def lowE (N : X →L[ℝ] C) : (X × C) ≃L[ℝ] (X × C) :=
  ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.fst ℝ X C).prod (ContinuousLinearMap.snd ℝ X C + N ∘L ContinuousLinearMap.fst ℝ X C)) ((ContinuousLinearMap.fst ℝ X C).prod (ContinuousLinearMap.snd ℝ X C - N ∘L ContinuousLinearMap.fst ℝ X C))
    (fun v => Prod.ext rfl (add_sub_cancel_right v.2 (N v.1))) fun v => Prod.ext rfl (sub_add_cancel v.2 (N v.1))

theorem lowE_apply (N : X →L[ℝ] C) (v : X × C) : lowE N v = (v.1, v.2 + N v.1) := rfl

theorem lowE_half (N : X →L[ℝ] C) (v : X × C) : lowE N v = lowE ((2 : ℝ)⁻¹ • N) ((ContinuousLinearEquiv.refl ℝ (X × C)).symm (lowE ((2 : ℝ)⁻¹ • N) v)) := by
  refine Prod.ext rfl ?_
  change v.2 + N v.1 = v.2 + (2 : ℝ)⁻¹ • N v.1 + (2 : ℝ)⁻¹ • N v.1
  rw [add_assoc, ← add_smul]; norm_num

/-- Off-diagonal terms `N`, `N'` with `L_C N - N' T` compact give a gluing map from `T ⊕ L_C` to itself. The terms themselves need not be compact. -/
theorem near_low {T : FredholmOp X Y} {Lc : FredholmOp C D} {N : X →L[ℝ] C} {N' : Y →L[ℝ] D} (hN : IsCompactOperator (Lc.1 ∘L N - N' ∘L T.1)) : Near (lowE N) (lowE N') (prodOp T Lc) (prodOp T Lc) := by
  refine near_of_isCompact ?_
  have e : (prodOp T Lc).1 ∘L (lowE N : (X × C) →L[ℝ] (X × C)) - (lowE N' : (Y × D) →L[ℝ] (Y × D)) ∘L (prodOp T Lc).1 = ContinuousLinearMap.inr ℝ Y D ∘L (Lc.1 ∘L N - N' ∘L T.1) ∘L ContinuousLinearMap.fst ℝ X C := ContinuousLinearMap.ext fun v => by
    refine Prod.ext (sub_self (T.1 v.1)) ?_
    change Lc.1 (v.2 + N v.1) - (Lc.1 v.2 + N' (T.1 v.1)) = Lc.1 (N v.1) - N' (T.1 v.1)
    rw [map_add]; abel
  rw [e]
  exact (hN.comp_clm (ContinuousLinearMap.fst ℝ X C)).clm_comp (ContinuousLinearMap.inr ℝ Y D)

/-- **Off-diagonal terms do not change the orientation**: the map is the square of the one with half of the terms. -/
theorem glue_low {T : FredholmOp X Y} {Lc : FredholmOp C D} {N : X →L[ℝ] C} {N' : Y →L[ℝ] D} (hN : IsCompactOperator (Lc.1 ∘L N - N' ∘L T.1)) (r : Or (prodOp T Lc)) : glue (near_low hN) r = r := by
  have h2 : IsCompactOperator (Lc.1 ∘L ((2 : ℝ)⁻¹ • N) - ((2 : ℝ)⁻¹ • N') ∘L T.1) := by
    have e : Lc.1 ∘L ((2 : ℝ)⁻¹ • N) - ((2 : ℝ)⁻¹ • N') ∘L T.1 = (2 : ℝ)⁻¹ • (Lc.1 ∘L N - N' ∘L T.1) := ContinuousLinearMap.ext fun x => by
      change Lc.1 ((2 : ℝ)⁻¹ • N x) - (2 : ℝ)⁻¹ • N' (T.1 x) = (2 : ℝ)⁻¹ • (Lc.1 (N x) - N' (T.1 x))
      rw [map_smul, smul_sub]
    rw [e]; exact hN.smul _
  exact (glue_eq_of_mid (near_id (prodOp T Lc)) (near_low hN) (near_low h2) (lowE_half N) (lowE_half N') r).symm.trans (glue_refl _ r)

end Low

section Reference

variable {E F L₂ F₂ L₁ F₁ E₀ F₀ E₀' F₀' C D C' D' C₁ D₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀]
  [NormedAddCommGroup E₀'] [NormedSpace ℝ E₀'] [CompleteSpace E₀'] [NormedAddCommGroup F₀'] [NormedSpace ℝ F₀'] [CompleteSpace F₀'] [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup C'] [NormedSpace ℝ C'] [CompleteSpace C'] [NormedAddCommGroup D'] [NormedSpace ℝ D'] [CompleteSpace D'] [NormedAddCommGroup C₁] [NormedSpace ℝ C₁] [CompleteSpace C₁] [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [CompleteSpace D₁]
variable {T : FredholmOp E F} {S₂ : FredholmOp L₂ F₂} {S₁ : FredholmOp L₁ F₁} {s : E ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {Au : L₂ ≃L[ℝ] (E₀ × C)} {Gu : F₂ ≃L[ℝ] (F₀ × D)} {Av : L₁ ≃L[ℝ] (E₀' × C')} {Gv : F₁ ≃L[ℝ] (F₀' × D')}
  {Tu : FredholmOp E₀ F₀} {Cu : FredholmOp C D} {Tv : FredholmOp E₀' F₀'} {Cv : FredholmOp C' D'} {Tc : FredholmOp C₁ D₁}

/-- **The orientation in the coordinates at a face.** The coordinates `a₂`, `g₂` have the parameter first, then the two curves, then the cylinders; they agree with those of the floors up to a factor `r > 0`, a column `x₀`, isomorphisms `ac`, `gc` for the cylinders, which take the operators of the cylinders to `T_C`, and off-diagonal terms `N`, `N'` from the curves to the cylinders with `T_C N - N' (T_u ⊕ T_v)` compact (`isCompact_offdiag`). -/
theorem glue_reference (n : Near s sF T (prodOp (zK ℝ) (prodOp S₂ S₁))) (hu : Near Au Gu S₂ (prodOp Tu Cu)) (hv : Near Av Gv S₁ (prodOp Tv Cv)) (iu : IsIso Cu) (iv : IsIso Cv) (ic : IsIso Tc) {w : Or T} {o₂ : Or S₂} {o₁ : Or S₁} {ou : Or Tu} {ov : Or Tv} {e ku kv : ℕ}
    (hw : glue n w = sgn e (sumRay lineK (sumRay o₂ o₁))) (h₂ : glue hu o₂ = sgn ku (sumRay ou (unitOr iu))) (h₁ : glue hv o₁ = sgn kv (sumRay ov (unitOr iv)))
    {a₂ : E ≃L[ℝ] (ℝ × ((E₀ × E₀') × C₁))} {g₂ : F ≃L[ℝ] ((F₀ × F₀') × D₁)} (ac : (C × C') ≃L[ℝ] C₁) (gc : (D × D') ≃L[ℝ] D₁) (hc : ∀ x, Tc.1 (ac x) = gc ((prodOp Cu Cv).1 x)) {N : (E₀ × E₀') →L[ℝ] C₁} {N' : (F₀ × F₀') →L[ℝ] D₁} (hN : IsCompactOperator (Tc.1 ∘L N - N' ∘L (prodOp Tu Tv).1)) {r : ℝ} (hr : 0 < r) (x₀ : (E₀ × E₀') × C₁)
    (ha : ∀ t, a₂ t = (r * (faceE s Au Av t).1, ((faceE s Au Av t).2.1, ac (faceE s Au Av t).2.2 + N (faceE s Au Av t).2.1) + (faceE s Au Av t).1 • x₀)) (hg : ∀ f, g₂ f = ((faceF sF Gu Gv f).1, gc (faceF sF Gu Gv f).2 + N' (faceF sF Gu Gv f).1)) (B : ℝ →L[ℝ] (F₀ × F₀') × D₁) :
    ∃ nr : Near a₂ g₂ T (colsOp B (prodOp (prodOp Tu Tv) Tc)), glue nr w = sgn (e + (ku + kv)) (colsOr B lineK (sumRay (sumRay ou ov) (unitOr ic))) := by
  have m1 := near_of_eq hc
  have m0 := (near_id (prodOp Tu Tv)).sum m1
  have m2 := m0.trans (near_low hN)
  let L : ℝ →L[ℝ] ((E₀ × E₀') × C₁) := (ContinuousLinearMap.id ℝ ℝ).smulRight x₀
  have m3 := near_cols_tri (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')) m2 L 0 B
  have m4 := (near_floors n hu hv 0).trans m3
  have ea : ∀ t, ((faceE s Au Av).trans (triE (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')) (((ContinuousLinearEquiv.refl ℝ (E₀ × E₀')).prodCongr ac).trans (lowE N)) L)) t = a₂ t := fun t => (ha t).symm
  have eg : ∀ f, ((faceF sF Gu Gv).trans (((ContinuousLinearEquiv.refl ℝ (F₀ × F₀')).prodCongr gc).trans (lowE N'))) f = g₂ f := fun f => (hg f).symm
  obtain rfl : _ = a₂ := ContinuousLinearEquiv.ext (funext ea)
  obtain rfl : _ = g₂ := ContinuousLinearEquiv.ext (funext eg)
  refine ⟨m4, ?_⟩
  rw [← glue_glue (near_floors n hu hv 0) m3 m4, glue_floors n hu hv 0 iu iv hw h₂ h₁, glue_sgn, glue_cols_tri _ m2 L 0 B, conjOr_posScale hr, ← glue_glue m0 (near_low hN) m2, glue_low hN, glue_sum (near_id _) m1, glue_refl, glue_eq_conjOr m1 hc, conjOr_unitOr (iu.sum iv) ic hc]

/-- The condition on the off-diagonal terms holds if the coordinates `a₂`, `g₂` themselves give a gluing map to the operator with a column. -/
theorem isCompact_offdiag (n : Near s sF T (prodOp (zK ℝ) (prodOp S₂ S₁))) (hu : Near Au Gu S₂ (prodOp Tu Cu)) (hv : Near Av Gv S₁ (prodOp Tv Cv)) {a₂ : E ≃L[ℝ] (ℝ × ((E₀ × E₀') × C₁))} {g₂ : F ≃L[ℝ] ((F₀ × F₀') × D₁)} (ac : (C × C') ≃L[ℝ] C₁) (gc : (D × D') ≃L[ℝ] D₁)
    {N : (E₀ × E₀') →L[ℝ] C₁} {N' : (F₀ × F₀') →L[ℝ] D₁} {r : ℝ} (x₀ : (E₀ × E₀') × C₁) (ha : ∀ t, a₂ t = (r * (faceE s Au Av t).1, ((faceE s Au Av t).2.1, ac (faceE s Au Av t).2.2 + N (faceE s Au Av t).2.1) + (faceE s Au Av t).1 • x₀))
    (hg : ∀ f, g₂ f = ((faceF sF Gu Gv f).1, gc (faceF sF Gu Gv f).2 + N' (faceF sF Gu Gv f).1)) {B : ℝ →L[ℝ] (F₀ × F₀') × D₁} (nr : Near a₂ g₂ T (colsOp B (prodOp (prodOp Tu Tv) Tc))) : IsCompactOperator (Tc.1 ∘L N - N' ∘L (prodOp Tu Tv).1) := by
  have m := (near_floors n hu hv 0).symm.trans nr
  have h : IsCompactOperator (((colsOp B (prodOp (prodOp Tu Tv) Tc)).1 - (conjOp ((faceE s Au Av).symm.trans a₂) ((faceF sF Gu Gv).symm.trans g₂) (colsOp 0 (prodOp (prodOp Tu Tv) (prodOp Cu Cv)))).1) ∘L ((((faceE s Au Av).symm.trans a₂ : _ ≃L[ℝ] _) : _ →L[ℝ] _) ∘L (ContinuousLinearMap.inr ℝ ℝ ((E₀ × E₀') × (C × C')) ∘L ContinuousLinearMap.inl ℝ (E₀ × E₀') (C × C')))) := IsCompactOperator.comp_clm m _
  have h' := h.clm_comp (ContinuousLinearMap.snd ℝ (F₀ × F₀') D₁)
  rw [← ContinuousLinearMap.coe_comp] at h'
  refine (congrArg (fun f : (E₀ × E₀') →L[ℝ] D₁ => IsCompactOperator f) (ContinuousLinearMap.ext fun x => ?_)).mp h'
  change ((colsOp B (prodOp (prodOp Tu Tv) Tc)).1 (a₂ ((faceE s Au Av).symm (0, (x, 0)))) - (conjOp ((faceE s Au Av).symm.trans a₂) ((faceF sF Gu Gv).symm.trans g₂) (colsOp 0 (prodOp (prodOp Tu Tv) (prodOp Cu Cv)))).1 (((faceE s Au Av).symm.trans a₂) (0, (x, 0)))).2 = Tc.1 (N x) - N' ((prodOp Tu Tv).1 x)
  rw [conjOp_spec, Prod.snd_sub]
  have e1 : a₂ ((faceE s Au Av).symm (0, (x, 0))) = (0, (x, N x)) := by
    rw [ha, ContinuousLinearEquiv.apply_symm_apply]
    refine Prod.ext (mul_zero r) ?_
    change (x, ac 0 + N x) + (0 : ℝ) • x₀ = (x, N x)
    rw [zero_smul, add_zero, map_zero, zero_add]
  have e2 : (colsOp (0 : ℝ →L[ℝ] (F₀ × F₀') × (D × D')) (prodOp (prodOp Tu Tv) (prodOp Cu Cv))).1 (0, (x, 0)) = ((prodOp Tu Tv).1 x, 0) := by
    change (0 : ℝ →L[ℝ] (F₀ × F₀') × (D × D')) 0 + ((prodOp Tu Tv).1 x, (prodOp Cu Cv).1 0) = _
    rw [map_zero, map_zero, zero_add]
  have e3 : (((faceF sF Gu Gv).symm.trans g₂) ((prodOp Tu Tv).1 x, (0 : D × D'))).2 = N' ((prodOp Tu Tv).1 x) := by
    change (g₂ ((faceF sF Gu Gv).symm ((prodOp Tu Tv).1 x, (0 : D × D')))).2 = _
    rw [hg, ContinuousLinearEquiv.apply_symm_apply]
    change gc 0 + N' ((prodOp Tu Tv).1 x) = _
    rw [map_zero, zero_add]
  rw [e1, e2, e3]
  change (B 0 + ((prodOp Tu Tv).1 x, Tc.1 (N x))).2 - _ = _
  rw [map_zero, zero_add]

/-- The parity of the index of a floor is that of its curve, since the operators of the cylinders are isomorphisms. -/
theorem even_par_floor (hu : Near Au Gu S₂ (prodOp Tu Cu)) (iu : IsIso Cu) : Even (par Tu + par S₂) := by
  have h := hu.even_par
  rwa [par_sum, iu.par, add_zero] at h

end Reference

/-! ## All data together -/

section Gluing

variable {E F E₀ F₀ E₀' F₀' C₁ D₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀]
  [NormedAddCommGroup E₀'] [NormedSpace ℝ E₀'] [CompleteSpace E₀'] [NormedAddCommGroup F₀'] [NormedSpace ℝ F₀'] [CompleteSpace F₀'] [NormedAddCommGroup C₁] [NormedSpace ℝ C₁] [CompleteSpace C₁] [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [CompleteSpace D₁]

/-- **The data at a building with two floors.** `T` with the orientation `w` is an operator of the linearization at the building, `T_u`, `T_v` with `o_u`, `o_v` those at the two curves, `T_C` the operator over the cylinders; `a₂`, `g₂` are the coordinates at the building. The orientations of the floors are related to `w` by gluing maps with the relations `IsGluing`; the sign `(-1)^m` is the one of the gluing `Q` of the Cauchy–Riemann operators, and `(-1)^{k_u}`, `(-1)^{k_v}` are the signs of the cylinders. Then `j = 1 + ind T_u + m + k_u + k_v`. -/
inductive IsFaceGluing (a₂ : E ≃L[ℝ] (ℝ × ((E₀ × E₀') × C₁))) (g₂ : F ≃L[ℝ] ((F₀ × F₀') × D₁)) {T : FredholmOp E F} {Tu : FredholmOp E₀ F₀} {Tv : FredholmOp E₀' F₀'} {Tc : FredholmOp C₁ D₁} (w : Or T) (ou : Or Tu) (ov : Or Tv) : ℕ → Prop
  | mk {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ X₂ X₁ L₂ L₁ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
      [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
      [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
      [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
      {G H G₀ H₀ V' N' X' X L R R' : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N']
      [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R']
      {C D C' D' : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [CompleteSpace C'] [NormedAddCommGroup D'] [NormedSpace ℝ D'] [CompleteSpace D']
      -- the floors and the glued surface
      {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ X₂} {c₁ : ConstraintCut e₁ X₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁}
      {s : E ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {S : FredholmOp G H} {Φ : FredholmOp G₀ H₀} {e' : (V' × G) →L[ℝ] N'} {c' : ConstraintCut e' X'} {B' : V' →L[ℝ] H} {Dg : FredholmOp X H} {Df : FredholmOp R R'}
      {A₀ : ((E₁ × E₂) × K) ≃L[ℝ] (G × G₀)} {Γ₀ : (F₁ × F₂) ≃L[ℝ] (H × H₀)} {A : E ≃L[ℝ] (R × G₀)} {Γ : F ≃L[ℝ] (R' × H₀)} {Θ : X' ≃L[ℝ] X} {a : R ≃L[ℝ] L} {g : R' ≃L[ℝ] H} {δ : ((V₂ × V₁) × K) ≃L[ℝ] V'} {δN : (N₂ × N₁) ≃L[ℝ] N'} {lev : X →L[ℝ] ℝ} {v : X × G₀}
      {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁} {d : ShiftSplit Dg ℝ L} {M : PathNear A Γ T (prodOp Df Φ)} {Q : PathNear A₀ Γ₀ (matchOp T₁ T₂) (prodOp S Φ)}
      (h : IsGluing s₂ s₁ d s sF c' M Q Θ a g δ δN lev v) (n : Near s sF T (prodOp (zK ℝ) (prodOp s₂.op s₁.op))) (h₀ : IsIso Φ) (hV : Even (finrank ℝ V₁)) (hN : Even (finrank ℝ N₁))
      -- the orientations
      {κK : Or (zK K)} {κ₂ : Or (zK V₂)} {κ₁ : Or (zK V₁)} {ν₂ : Or (zK N₂)} {ν₁ : Or (zK N₁)} {q₂ : Or T₂} {q₁ : Or T₁} {r : Or S} {m : ℕ} (hQ : Q.map (stackMatchOr κK q₂ q₁) = sgn m (sumRay r (unitOr h₀)))
      (hΘ : Near Θ (ContinuousLinearEquiv.refl ℝ H) (c'.op B' S) Dg) {o : Or Dg} (ho : glue hΘ (constrOr c' B' (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) (sumK (sumK κ₂ κ₁) κK)) (conjOr δN (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δN) (sumK ν₂ ν₁)) r) = o)
      {op : Or Df} (hw : M.map w = sumRay op (unitOr h₀)) (ha : Near a g Df d.op) (hop : glue ha op = levelOr d lineK o)
      -- the curves and the cylinders
      {Au : L₂ ≃L[ℝ] (E₀ × C)} {Gu : F₂ ≃L[ℝ] (F₀ × D)} {Av : L₁ ≃L[ℝ] (E₀' × C')} {Gv : F₁ ≃L[ℝ] (F₀' × D')} {Cu : FredholmOp C D} {Cv : FredholmOp C' D'} (hu : Near Au Gu s₂.op (prodOp Tu Cu)) (hv : Near Av Gv s₁.op (prodOp Tv Cv)) (iu : IsIso Cu) (iv : IsIso Cv) {ku kv : ℕ}
      (h₂ : glue hu (levelOr s₂ lineK (constrOr c₂ B₂ κ₂ ν₂ q₂)) = sgn ku (sumRay ou (unitOr iu))) (h₁ : glue hv (levelOr s₁ lineK (constrOr c₁ B₁ κ₁ ν₁ q₁)) = sgn kv (sumRay ov (unitOr iv)))
      -- the coordinates
      (ac : (C × C') ≃L[ℝ] C₁) (gc : (D × D') ≃L[ℝ] D₁) (hc : ∀ x, Tc.1 (ac x) = gc ((prodOp Cu Cv).1 x)) {N : (E₀ × E₀') →L[ℝ] C₁} {N' : (F₀ × F₀') →L[ℝ] D₁} (hN : IsCompactOperator (Tc.1 ∘L N - N' ∘L (prodOp Tu Tv).1)) {ρ : ℝ} (hρ : 0 < ρ) (x₀ : (E₀ × E₀') × C₁)
      (ha₂ : ∀ t, a₂ t = (ρ * (faceE s Au Av t).1, ((faceE s Au Av t).2.1, ac (faceE s Au Av t).2.2 + N (faceE s Au Av t).2.1) + (faceE s Au Av t).1 • x₀)) (hg₂ : ∀ f, g₂ f = ((faceF sF Gu Gv f).1, gc (faceF sF Gu Gv f).2 + N' (faceF sF Gu Gv f).1)) : IsFaceGluing a₂ g₂ w ou ov (1 + par Tu + m + (ku + kv))

/-- **The orientation at the building** is `(-1)^j h ∧ (o_u ⊕ o_v ⊕ (1 ⊗ 1*))`. -/
theorem IsFaceGluing.glue_eq {a₂ : E ≃L[ℝ] (ℝ × ((E₀ × E₀') × C₁))} {g₂ : F ≃L[ℝ] ((F₀ × F₀') × D₁)} {T : FredholmOp E F} {Tu : FredholmOp E₀ F₀} {Tv : FredholmOp E₀' F₀'} {Tc : FredholmOp C₁ D₁} {w : Or T} {ou : Or Tu} {ov : Or Tv} {j : ℕ} (h : IsFaceGluing (Tc := Tc) a₂ g₂ w ou ov j) (ic : IsIso Tc)
    (B : ℝ →L[ℝ] (F₀ × F₀') × D₁) : ∃ nr : Near a₂ g₂ T (colsOp B (prodOp (prodOp Tu Tv) Tc)), glue nr w = sgn j (colsOr B lineK (sumRay (sumRay ou ov) (unitOr ic))) := by
  obtain ⟨h, n, h₀, hV, hN, hQ, hΘ, ho, hw, ha, hop, hu, hv, iu, iv, h₂, h₁, ac, gc, hc, hNc, hρ, x₀, ha₂, hg₂⟩ := h
  obtain ⟨nr, hr⟩ := glue_reference n hu hv iu iv ic (h.orient n lineK h₀ hV hN hQ hΘ ho hw ha hop) h₂ h₁ ac gc hc hNc hρ x₀ ha₂ hg₂ B
  refine ⟨nr, hr.trans (sgn_congr ?_ _)⟩
  obtain ⟨p, hp⟩ := even_par_floor hu iu
  rw [Nat.even_iff]; omega

/-- **Operators which are onto with a kernel**, for example at a curve and a block. If `L_u`, `L_v` have the orientations of the frames `a_u`, `a_v` up to `(-1)^{j_u}`, `(-1)^{j_v}`, and `S` is in the coordinates a column next to `L_u ⊕ L_v ⊕ T_C`, then the orientation of `S` is `(-1)^{j + j_u + j_v}` times the frame `(k, a_u, a_v)`, `h(k) > 0`. -/
theorem IsFaceGluing.tr_frame {a₂ : E ≃L[ℝ] (ℝ × ((E₀ × E₀') × C₁))} {g₂ : F ≃L[ℝ] ((F₀ × F₀') × D₁)} {T S : FredholmOp E F} {Tu Lu : FredholmOp E₀ F₀} {Tv Lv : FredholmOp E₀' F₀'} {Tc : FredholmOp C₁ D₁} {w : Or T} {ou : Or Tu} {ov : Or Tv} {j : ℕ} (h : IsFaceGluing (Tc := Tc) a₂ g₂ w ou ov j) (ic : IsIso Tc)
    (su : Function.Surjective Lu.1) (sv : Function.Surjective Lv.1) (cu : Cpt Tu Lu) (cv : Cpt Tv Lv) (cS : Cpt T S) {B : ℝ →L[ℝ] (F₀ × F₀') × D₁} (hS : ∀ x, (colsOp B (prodOp (prodOp Lu Lv) Tc)).1 (a₂ x) = g₂ (S.1 x)) (hs : Function.Surjective S.1)
    {nu nv ju jv : ℕ} {au : Fin nu → Ker Lu} (hau : LinearIndependent ℝ au) (hnu : nu = finrank ℝ (Ker Lu)) (hou : tr cu ou = sgn ju (kerOr su hau hnu)) {av : Fin nv → Ker Lv} (hav : LinearIndependent ℝ av) (hnv : nv = finrank ℝ (Ker Lv)) (hov : tr cv ov = sgn jv (kerOr sv hav hnv))
    {b : Fin (1 + (nu + nv)) → Ker S} (hb : LinearIndependent ℝ b) (hm : 1 + (nu + nv) = finrank ℝ (Ker S)) (hpos : 0 < (a₂ (b (Fin.castAdd (nu + nv) 0)).1).1) (e₁ : ∀ i, a₂ (b (Fin.natAdd 1 (Fin.castAdd nv i))).1 = (0, (((au i).1, 0), 0)))
    (e₂ : ∀ i, a₂ (b (Fin.natAdd 1 (Fin.natAdd nu i))).1 = (0, ((0, (av i).1), 0))) : tr cS w = sgn (j + (ju + jv)) (kerOr hs hb hm) := by
  obtain ⟨nr, hr⟩ := h.glue_eq ic 0
  exact tr_block_frame su sv ic cu cv (Cpt.refl _) (tr_self _ _) cS nr hr hS hs hau hnu hou hav hnv hov hb hm hpos e₁ e₂

end Gluing

section Exists

variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ X₂ X₁ L₂ L₁ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
variable {E F G H G₀ H₀ V' N' X' X L R R' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N']
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R']
variable {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ X₂} {c₁ : ConstraintCut e₁ X₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁}
  {T : FredholmOp E F} {s : E ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {S : FredholmOp G H} {Φ : FredholmOp G₀ H₀} {e' : (V' × G) →L[ℝ] N'} {c' : ConstraintCut e' X'} {B' : V' →L[ℝ] H} {D : FredholmOp X H} {Df : FredholmOp R R'}
  {A₀ : ((E₁ × E₂) × K) ≃L[ℝ] (G × G₀)} {Γ₀ : (F₁ × F₂) ≃L[ℝ] (H × H₀)} {A : E ≃L[ℝ] (R × G₀)} {Γ : F ≃L[ℝ] (R' × H₀)} {Θ : X' ≃L[ℝ] X} {a : R ≃L[ℝ] L} {g : R' ≃L[ℝ] H} {δ : ((V₂ × V₁) × K) ≃L[ℝ] V'} {δN : (N₂ × N₁) ≃L[ℝ] N'} {lev : X →L[ℝ] ℝ} {v : X × G₀}
variable {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁} {d : ShiftSplit D ℝ L} {M : PathNear A Γ T (prodOp Df Φ)} {Q : PathNear A₀ Γ₀ (matchOp T₁ T₂) (prodOp S Φ)}
variable {E₀ F₀ E₀' F₀' C C' D₂ D₂' : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [NormedAddCommGroup E₀'] [NormedSpace ℝ E₀'] [CompleteSpace E₀'] [NormedAddCommGroup F₀'] [NormedSpace ℝ F₀'] [CompleteSpace F₀']
  [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [CompleteSpace C'] [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [CompleteSpace D₂] [NormedAddCommGroup D₂'] [NormedSpace ℝ D₂'] [CompleteSpace D₂']
  {Tu : FredholmOp E₀ F₀} {Tv : FredholmOp E₀' F₀'} {Cu : FredholmOp C D₂} {Cv : FredholmOp C' D₂'} {Au : L₂ ≃L[ℝ] (E₀ × C)} {Gu : F₂ ≃L[ℝ] (F₀ × D₂)} {Av : L₁ ≃L[ℝ] (E₀' × C')} {Gv : F₁ ≃L[ℝ] (F₀' × D₂')}

/-- **The data at a face from the gluing of the floors**, in the coordinates of the floors: there are orientations of the operators at the curves for which `IsFaceGluing` holds without signs of the cylinders. -/
theorem IsGluing.exists_isFaceGluing (h : IsGluing s₂ s₁ d s sF c' M Q Θ a g δ δN lev v) (n : Near s sF T (prodOp (zK ℝ) (prodOp s₂.op s₁.op))) (h₀ : IsIso Φ) (hV : Even (finrank ℝ V₁)) (hN : Even (finrank ℝ N₁))
    {κK : Or (zK K)} {κ₂ : Or (zK V₂)} {κ₁ : Or (zK V₁)} {ν₂ : Or (zK N₂)} {ν₁ : Or (zK N₁)} {q₂ : Or T₂} {q₁ : Or T₁} {r : Or S} {m : ℕ} (hQ : Q.map (stackMatchOr κK q₂ q₁) = sgn m (sumRay r (unitOr h₀)))
    (hΘ : Near Θ (ContinuousLinearEquiv.refl ℝ H) (c'.op B' S) D) {o : Or D} (ho : glue hΘ (constrOr c' B' (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) (sumK (sumK κ₂ κ₁) κK)) (conjOr δN (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δN) (sumK ν₂ ν₁)) r) = o)
    {w : Or T} {op : Or Df} (hw : M.map w = sumRay op (unitOr h₀)) (ha : Near a g Df d.op) (hop : glue ha op = levelOr d lineK o) (hu : Near Au Gu s₂.op (prodOp Tu Cu)) (hv : Near Av Gv s₁.op (prodOp Tv Cv)) (iu : IsIso Cu) (iv : IsIso Cv) :
    ∃ (ou : Or Tu) (ov : Or Tv), IsFaceGluing (E₀ := E₀) (F₀ := F₀) (E₀' := E₀') (F₀' := F₀') (C₁ := C × C') (D₁ := D₂ × D₂') (Tc := prodOp Cu Cv) (faceE s Au Av) (faceF sF Gu Gv) w ou ov (1 + par Tu + m + (0 + 0)) := by
  have hc : IsCompactOperator ((prodOp Cu Cv).1 ∘L (0 : (E₀ × E₀') →L[ℝ] (C × C')) - (0 : (F₀ × F₀') →L[ℝ] (D₂ × D₂')) ∘L (prodOp Tu Tv).1) := by
    rw [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, sub_zero]; exact isCompactOperator_zero
  refine ⟨totGlueOr hu iu (levelOr s₂ lineK (constrOr c₂ B₂ κ₂ ν₂ q₂)), totGlueOr hv iv (levelOr s₁ lineK (constrOr c₁ B₁ κ₁ ν₁ q₁)), ?_⟩
  have h₂ := (sumRay_totGlueOr hu iu (levelOr s₂ lineK (constrOr c₂ B₂ κ₂ ν₂ q₂))).symm.trans (sgn_of_even Even.zero _).symm
  have h₁ := (sumRay_totGlueOr hv iv (levelOr s₁ lineK (constrOr c₁ B₁ κ₁ ν₁ q₁))).symm.trans (sgn_of_even Even.zero _).symm
  have ha₂ : ∀ t, faceE s Au Av t = (1 * (faceE s Au Av t).1, ((faceE s Au Av t).2.1, ContinuousLinearEquiv.refl ℝ (C × C') (faceE s Au Av t).2.2 + (0 : (E₀ × E₀') →L[ℝ] (C × C')) (faceE s Au Av t).2.1) + (faceE s Au Av t).1 • (0 : (E₀ × E₀') × (C × C'))) := fun t => by
    generalize faceE s Au Av t = y
    rw [smul_zero, add_zero, one_mul, _root_.zero_apply, add_zero]; rfl
  have hg₂ : ∀ f, faceF sF Gu Gv f = ((faceF sF Gu Gv f).1, ContinuousLinearEquiv.refl ℝ (D₂ × D₂') (faceF sF Gu Gv f).2 + (0 : (F₀ × F₀') →L[ℝ] (D₂ × D₂')) (faceF sF Gu Gv f).1) := fun f => by
    generalize faceF sF Gu Gv f = y
    rw [_root_.zero_apply, add_zero]; rfl
  exact IsFaceGluing.mk h n h₀ hV hN hQ hΘ ho hw ha hop hu hv iu iv h₂ h₁ (ContinuousLinearEquiv.refl ℝ (C × C')) (ContinuousLinearEquiv.refl ℝ (D₂ × D₂')) (fun _ => rfl) hc one_pos 0 ha₂ hg₂

end Exists

end SFT.Orientation
