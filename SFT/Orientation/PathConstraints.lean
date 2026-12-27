import SFT.Orientation.PathGlue
import SFT.Orientation.ConstraintShift
import SFT.Orientation.ColumnOr

/-!
# Constraints and variations under a gluing map along a path

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

The operator of a floor is the restriction of a Cauchy–Riemann operator, with the variations of the complex structure as additional columns, to the kernel of the constraints at the marked points. Let `M → S ⊕ Φ` be the gluing map along a path for the operators without variations and constraints, `T ≅ 0 ⊕ M`
the operator of two floors with separate constants at the interface, the first summand `K` being the differences of the constants. The variations at the glued surface are those of the floors and the parameters of the necks, `V × K ≃ V'`; the constraints are those of the floors, `N ≃ N'`.

* `IsConstrained`: the gluing map of the operators on the kernels of the constraints is the one which `M → S ⊕ Φ` induces, up to any terms `V × K → S ⊕ Φ` in the columns.
* **`IsConstrained.map_constrOr`**: it takes the orientation `constrOr` to `constrOr`; no sign appears. Nothing is assumed about the dimensions of `V`, `K`, `N`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E F E₁ F₁ G H G₀ H₀ X X' V V' N N' K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

variable {T : FredholmOp E F} {M : FredholmOp E₁ F₁} {S : FredholmOp G H} {Φ : FredholmOp G₀ H₀} {J : E ≃L[ℝ] (K × E₁)} {J' : F ≃L[ℝ] (PUnit.{1} × F₁)} {A₀ : E₁ ≃L[ℝ] (G × G₀)} {Γ₀ : F₁ ≃L[ℝ] (H × H₀)}
  {e : (V × E) →L[ℝ] N} {e' : (V' × G) →L[ℝ] N'} (c : ConstraintCut e X) (c' : ConstraintCut e' X') (B : V →L[ℝ] F) (B' : V' →L[ℝ] H) {A' : X ≃L[ℝ] (X' × G₀)} {Γ' : F ≃L[ℝ] (H × H₀)}

/-- **The gluing map `P` on the kernels of the constraints is induced by `Q : M → S ⊕ Φ`.** `δ` takes the variations and the differences of the constants to the variations at the glued surface, `δN` the constraints to the constraints, and `β` are arbitrary additional entries in the columns. -/
structure IsConstrained (J : E ≃L[ℝ] (K × E₁)) (J' : F ≃L[ℝ] (PUnit.{1} × F₁)) (Q : PathNear A₀ Γ₀ M (prodOp S Φ)) (P : PathNear A' Γ' (c.op B T) (prodOp (c'.op B' S) Φ)) (δ : (V × K) ≃L[ℝ] V') (δN : N ≃L[ℝ] N') (β : (V × K) →L[ℝ] (G × G₀)) : Prop where
  /-- The constraints at the glued surface are those of the floors. -/
  con : ∀ v y, e' (δ (v, (J y).1), (A₀ (J y).2).1 + (β (v, (J y).1)).1) = δN (e (v, y))
  /-- The map on the kernels. -/
  incl : ∀ x, c'.incl (A' x).1 = (δ ((c.incl x).1, (J (c.incl x).2).1), (A₀ (J (c.incl x).2).2).1 + (β ((c.incl x).1, (J (c.incl x).2).1)).1)
  rest : ∀ x, (A' x).2 = (A₀ (J (c.incl x).2).2).2 + (β ((c.incl x).1, (J (c.incl x).2).1)).2
  target : ∀ f, Γ' f = Γ₀ (J' f).2
  /-- The operators along the two paths agree up to compact operators. -/
  path : ∀ t, IsCompactOperator fun x : X => (P.path t).1 x - J'.symm (PUnit.unit, (Q.path t).1 (J (c.incl x).2).2)

/-- An operator on `V × E` is compact if it is compact on the kernel of the constraints. -/
theorem isCompact_of_cut {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (R : (V × E) →L[ℝ] Y) (h : IsCompactOperator (R ∘L c.incl)) : IsCompactOperator R := by
  let p : (V × E) →L[ℝ] X := ContinuousLinearMap.snd ℝ N X ∘L (c.toE : (V × E) →L[ℝ] (N × X))
  let l : (V × E) →L[ℝ] N := ContinuousLinearMap.fst ℝ N X ∘L (c.toE : (V × E) →L[ℝ] (N × X))
  let i : N →L[ℝ] (V × E) := (c.toE.symm : (N × X) →L[ℝ] (V × E)) ∘L .inl ℝ N X
  have e1 : R = (R ∘L c.incl) ∘L p + (R ∘L i) ∘L l := ContinuousLinearMap.ext fun w => by
    change R w = R (c.toE.symm (0, (c.toE w).2)) + R (c.toE.symm ((c.toE w).1, 0))
    rw [← map_add, ← map_add, Prod.mk_add_mk, zero_add, add_zero]; exact congrArg R (c.toE.symm_apply_apply w).symm
  rw [e1]
  exact IsCompactOperator.add (h.comp_clm p) ((isCompactOperator_of_locallyCompactSpace_dom l).clm_comp (R ∘L i))

/-- The map `V' × (S ⊕ Φ) → N' × ((S⁺ | ker e') ⊕ Φ)`. -/
theorem near_cut_right (Φ : FredholmOp G₀ H₀) : Near ((ContinuousLinearEquiv.prodAssoc ℝ V' G G₀).symm.trans ((c'.toE.prodCongr (ContinuousLinearEquiv.refl ℝ G₀)).trans (ContinuousLinearEquiv.prodAssoc ℝ N' X' G₀)))
    ((ContinuousLinearEquiv.prodAssoc ℝ PUnit.{1} H H₀).symm.trans (((ContinuousLinearEquiv.refl ℝ (PUnit.{1} × H)).prodCongr (ContinuousLinearEquiv.refl ℝ H₀)).trans (ContinuousLinearEquiv.prodAssoc ℝ PUnit.{1} H H₀)))
    (prodOp (zK V') (prodOp S Φ)) (prodOp (zK N') (prodOp (c'.op B' S) Φ)) := (near_assoc _ _ _).symm.trans (((c'.near B' S).sum (near_id Φ)).trans (near_assoc _ _ _))

theorem glue_cut_right (κ' : Or (zK V')) (ν' : Or (zK N')) (r : Or S) (p : Or Φ) : glue (near_cut_right c' B' Φ) (sumRay κ' (sumRay r p)) = sumRay ν' (sumRay (constrOr c' B' κ' ν' r) p) := by
  rw [← glue_glue (near_assoc _ _ _).symm (((c'.near B' S).sum (near_id Φ)).trans (near_assoc _ _ _)) (near_cut_right c' B' Φ), glue_assoc_symm, ← glue_glue ((c'.near B' S).sum (near_id Φ)) (near_assoc _ _ _), glue_sum (c'.near B' S) (near_id Φ), glue_refl, ← constrOr_spec c' B' κ' ν' r, glue_assoc]

variable {c c' B B'} {Q : PathNear A₀ Γ₀ M (prodOp S Φ)} {P : PathNear A' Γ' (c.op B T) (prodOp (c'.op B' S) Φ)} {δ : (V × K) ≃L[ℝ] V'} {δN : N ≃L[ℝ] N'} {β : (V × K) →L[ℝ] (G × G₀)}

/-- **The orientations of the operators with variations and constraints.** If `T ≅ 0 ⊕ M` takes `q` to `κ_K ⊕ m`, and `Q` takes `m` to `(-1)^n r ⊕ p`, then `P` takes `constrOr κ ν q` to `(-1)^n constrOr κ' ν' r ⊕ p`, where `κ' = κ ⊕ κ_K` and `ν' = ν`. -/
theorem IsConstrained.map_constrOr (hc : IsConstrained c c' B B' J J' Q P δ δN β) (j : Near J J' T (prodOp (zK K) M)) (κ : Or (zK V)) (ν : Or (zK N)) {κK : Or (zK K)} {q : Or T} {m : Or M} (hq : glue j q = sumRay κK m) {r : Or S} {p : Or Φ} {n : ℕ} (hm : Q.map m = sgn n (sumRay r p)) :
    P.map (constrOr c B κ ν q) = sgn n (sumRay (constrOr c' B' (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) (sumK κ κK)) (conjOr δN (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δN) ν) r) p) := by
  let κ' := conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) (sumK κ κK)
  let ν' := conjOr δN (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δN) ν
  -- the first way
  have a1 : Near (δN.prodCongr (ContinuousLinearEquiv.refl ℝ (X' × G₀))) (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (ContinuousLinearEquiv.refl ℝ (H × H₀))) (prodOp (zK N) (prodOp (c'.op B' S) Φ)) (prodOp (zK N') (prodOp (c'.op B' S) Φ)) :=
    (near_of_eq (zK_equiv δN)).sum (near_id _)
  let P1 := ((P.addLeft (zK N)).after a1).before (c.near B T)
  have h1 : P1.map (sumRay κ q) = sumRay ν' (P.map (constrOr c B κ ν q)) := by
    refine (((P.addLeft (zK N)).after a1).map_before (c.near B T) _).trans ?_
    rw [← constrOr_spec c B κ ν q, PathNear.map_after, PathNear.map_addLeft, glue_sum (near_of_eq (zK_equiv δN)) (near_id _), glue_refl, glue_eq_conjOr _ (zK_equiv δN)]
  -- the second way
  have b1 := (near_id (zK V)).sum j
  have b2 := near_of_eq (assocK_spec (K := V) (V := K) M)
  have b3 := near_triE δ (near_id (prodOp S Φ)) β
  let P2 := (((Q.addLeft (zK (V × K))).after b3).after (near_cut_right c' B' Φ)).before (b1.trans b2.symm)
  have h2 : P2.map (sumRay κ q) = sgn n (sumRay ν' (sumRay (constrOr c' B' κ' ν' r) p)) := by
    have e1 : glue (b1.trans b2.symm) (sumRay κ q) = sumRay (sumK κ κK) m := by
      rw [← glue_glue b1 b2.symm (b1.trans b2.symm), glue_sum (near_id (zK V)) j, glue_refl, hq, ← conjOr_assocK, ← glue_eq_conjOr b2, glue_symm_glue]
    refine (PathNear.map_before _ (b1.trans b2.symm) _).trans ?_
    rw [e1, PathNear.map_after, PathNear.map_after, PathNear.map_addLeft, hm, sumRay_sgn_right, glue_sgn, glue_sgn, glue_triangular, glue_refl]
    · exact congrArg (sgn n) (glue_cut_right c' B' κ' ν' r p)
    · exact near_id _
  -- the difference is a shear
  let W1 : (V × E) →L[ℝ] (X' × G₀) := (A' : X →L[ℝ] (X' × G₀)) ∘L .snd ℝ N X ∘L (c.toE : (V × E) →L[ℝ] (N × X))
  let A2 := ((((ContinuousLinearEquiv.refl ℝ V).prodCongr J).trans (ContinuousLinearEquiv.prodAssoc ℝ V K E₁).symm).trans (((ContinuousLinearEquiv.refl ℝ (V × K)).prodCongr A₀).trans (triE δ (ContinuousLinearEquiv.refl ℝ (G × G₀)) β))).trans
    ((ContinuousLinearEquiv.prodAssoc ℝ V' G G₀).symm.trans ((c'.toE.prodCongr (ContinuousLinearEquiv.refl ℝ G₀)).trans (ContinuousLinearEquiv.prodAssoc ℝ N' X' G₀)))
  have hA2 : ∀ w : V × E, A2 w = ((c'.toE (δ (w.1, (J w.2).1), (A₀ (J w.2).2).1 + (β (w.1, (J w.2).1)).1)).1, ((c'.toE (δ (w.1, (J w.2).1), (A₀ (J w.2).2).1 + (β (w.1, (J w.2).1)).1)).2, (A₀ (J w.2).2).2 + (β (w.1, (J w.2).1)).2)) := fun _ => rfl
  let W2 : (V × E) →L[ℝ] (X' × G₀) := .snd ℝ N' (X' × G₀) ∘L (A2 : (V × E) →L[ℝ] (N' × (X' × G₀)))
  have hW : ∀ x, W1 (c.incl x) = W2 (c.incl x) := fun x => by
    have e1 : W1 (c.incl x) = A' x := by change A' (c.toE (c.incl x)).2 = A' x; rw [c.toE_incl]
    have e2 : W2 (c.incl x) = (A2 (c.incl x)).2 := rfl
    rw [e1, e2, hA2, ← hc.incl x, c'.toE_incl, ← hc.rest x]
  let ρ : N' →L[ℝ] (X' × G₀) := (W1 - W2) ∘L (c.toE.symm : (N × X) →L[ℝ] (V × E)) ∘L .inl ℝ N X ∘L (δN.symm : N' →L[ℝ] N)
  have a2 := near_shearCut (N := N') (ContinuousLinearEquiv.refl ℝ (X' × G₀)) ρ (T := prodOp (c'.op B' S) Φ) (T' := prodOp (c'.op B' S) Φ) fun _ => rfl
  have h3 : (P2.after a2).map (sumRay κ q) = P2.map (sumRay κ q) := by
    rw [P2.map_after, h2, glue_sgn, glue_shearCut (N := N') (ContinuousLinearEquiv.refl ℝ (X' × G₀)) ρ (T := prodOp (c'.op B' S) Φ) (T' := prodOp (c'.op B' S) Φ) (fun _ => rfl)]
    exact congrArg (fun z => sgn n (sumRay ν' z)) (conjOr_refl _ _)
  have key : P1.map (sumRay κ q) = (P2.after a2).map (sumRay κ q) := by
    refine PathNear.map_congr _ _ (fun w => ?_) (fun f => ?_) (fun t => ?_) _
    · change (δN (c.toE w).1, A' (c.toE w).2) = ((A2 w).1, (A2 w).2 + ρ (A2 w).1)
      have e1 : (A2 w).1 = δN (c.toE w).1 := by rw [hA2, c.fst_eq, ← hc.con w.1 w.2]; exact c'.fst_eq _
      have e2 : w = c.toE.symm ((c.toE w).1, 0) + c.incl (c.toE w).2 := by
        change w = c.toE.symm ((c.toE w).1, 0) + c.toE.symm (0, (c.toE w).2)
        rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]; exact (c.toE.symm_apply_apply w).symm
      have e3 : ρ (δN (c.toE w).1) = W1 w - W2 w := by
        change (W1 - W2) (c.toE.symm (δN.symm (δN (c.toE w).1), 0)) = (W1 - W2) w
        rw [δN.symm_apply_apply]
        conv_rhs => rw [e2, map_add]
        rw [show (W1 - W2) (c.incl (c.toE w).2) = 0 from sub_eq_zero.2 (hW _), add_zero]
      rw [e1, e3]
      exact Prod.ext rfl (add_sub_cancel (W2 w) (W1 w)).symm
    · exact Prod.ext rfl (hc.target f.2)
    · refine isCompact_of_cut c _ ?_
      refine (congrArg IsCompactOperator (funext fun x => ?_)).mp (((hc.path t).neg).clm_comp (ContinuousLinearMap.inr ℝ PUnit.{1} F))
      have e1 : c.toE.symm.symm (c.incl x) = (0, x) := c.toE_incl x
      change ((PUnit.unit, -((P.path t).1 x - J'.symm (PUnit.unit, (Q.path t).1 (J (c.incl x).2).2))) : PUnit.{1} × F) = (PUnit.unit, J'.symm (PUnit.unit, (Q.path t).1 (J (c.incl x).2).2)) - (PUnit.unit, (P.path t).1 (c.toE.symm.symm (c.incl x)).2)
      rw [e1]
      exact Prod.ext rfl (neg_sub _ _)
  rw [h3, h1, h2, ← sumRay_sgn_right] at key
  exact sumRay_right_cancel key

end SFT.Orientation
