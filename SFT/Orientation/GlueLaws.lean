import SFT.Orientation.Glue

/-!
# The laws of the gluing of orientations

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.1–1.8.2: the gluing of orientations of operators with a common asymptotic operator is associative and has the sign of the indices under exchange.

* `conjOr_neg`: conjugation by `-1` is the sign `(-1)^{ind T}`; `par_add`: the parities of the indices.
* **`glueOr_flip`**: the exchange of the two operators, `glueOr r' r = (-1)^{ind T₁ ind T₂} glueOr r r'`.
* `SpliceAssoc`: the cut-off maps at two different ends commute; **`glueOr_assoc`**: `(r₁ # r₂) # r₃ = r₁ # (r₂ # r₃)`, without a sign.

An example of the hypotheses with two rotations is in `SFT.Orientation.GlueExample`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation

variable {E F E' F' E'' F'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F'] [CompleteSpace E''] [CompleteSpace F'']

/-! ## 1. Signs -/

theorem wedge_neg {M : Type*} [AddCommGroup M] [Module ℝ M] {k : ℕ} (v : Fin k → M) (hk : k = finrank ℝ M) : wedge (fun i => -v i) hk = (-1 : ℝ) ^ k • wedge v hk := by
  apply Subtype.ext
  simp only [coe_wedge, SetLike.val_smul]
  have h := (ExteriorAlgebra.ιMulti ℝ k).map_smul_univ (fun _ : Fin k => (-1 : ℝ)) v
  simp only [neg_one_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem conjDet_neg {T : FredholmOp E F} (e : ∀ v, T.1 (ContinuousLinearEquiv.neg ℝ v) = ContinuousLinearEquiv.neg ℝ (T.1 v)) (x : DetFiber T) : conjDetFiber (ContinuousLinearEquiv.neg ℝ) (ContinuousLinearEquiv.neg ℝ) e x = (-1 : ℝ) ^ par T • x := by
  refine (exists_eq_smul_stdVec T x).elim fun c hx => ?_
  have key : conjDetFiber (ContinuousLinearEquiv.neg ℝ) (ContinuousLinearEquiv.neg ℝ) e (stdVec T) = (-1 : ℝ) ^ par T • stdVec T := by
    refine (conj_vec _ _ e (finBasis ℝ (Ker T)) rfl (finBasis ℝ (Coker T)).linearIndependent rfl).trans ?_
    refine sign_tmul_dualVec (p := finrank ℝ (Ker T)) (q := finrank ℝ (Coker T)) ?_ ?_ rfl
    · exact (wedge_congr (funext fun i => Subtype.ext rfl) _ _).trans (wedge_neg _ rfl)
    · refine (wedge_congr (funext fun i => ?_) _ _).trans (wedge_neg _ rfl)
      simp only [Function.comp_apply]
      generalize finBasis ℝ (Coker T) i = q
      induction q using Submodule.Quotient.induction_on with
      | H y => rfl
  rw [hx, map_smul, key, smul_comm]

/-- **Conjugation by `-1`** is the sign `(-1)^{ind T}`. -/
theorem conjOr_neg {T : FredholmOp E F} (e : ∀ v, T.1 (ContinuousLinearEquiv.neg ℝ v) = ContinuousLinearEquiv.neg ℝ (T.1 v)) (r : Or T) : conjOr (ContinuousLinearEquiv.neg ℝ) (ContinuousLinearEquiv.neg ℝ) e r = sgn (par T) r := by
  induction r using Module.Ray.ind with
  | h x hx =>
    rw [← ray_sign_smul _ hx (smul_ne_zero (negOne_pow_ne _) hx)]
    exact ray_congr (conjDet_neg e x) _ _

theorem even_par_add_index (T : FredholmOp E F) : Even ((par T : ℤ) + fredholmIndex T.1) := by
  refine ⟨finrank ℝ (Ker T), ?_⟩
  change ((finrank ℝ (Ker T) + finrank ℝ (Coker T) : ℕ) : ℤ) + ((finrank ℝ (Ker T) : ℤ) - (finrank ℝ (Coker T) : ℤ)) = _
  push_cast; ring

variable {X₁ X₂ X₃ X₀ Y₁ Y₂ Y₃ Y₀ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃] [CompleteSpace X₀] [CompleteSpace Y₁] [CompleteSpace Y₂] [CompleteSpace Y₃] [CompleteSpace Y₀]

/-- **The parities**: `ind T₁ + ind T₂ = ind T₃ + ind T₀` modulo two. -/
theorem par_add {R : Splice X₁ X₂ X₃ X₀} {R' : Splice Y₁ Y₂ Y₃ Y₀} {T₁ : FredholmOp X₁ Y₁} {T₂ : FredholmOp X₂ Y₂} {T₃ : FredholmOp X₃ Y₃} {T₀ : FredholmOp X₀ Y₀} (h : SpliceCpt R R' T₁ T₂ T₃ T₀) : Even (par T₁ + par T₂ + (par T₃ + par T₀)) := by
  have key := R.index_add R' T₁.2 T₂.2 T₃.2 T₀.2 h.k₁₃ h.k₂₃ h.k₁₀ h.k₂₀
  obtain ⟨a, ha⟩ := even_par_add_index T₁
  obtain ⟨b, hb⟩ := even_par_add_index T₂
  obtain ⟨c, hc⟩ := even_par_add_index T₃
  obtain ⟨d, hd⟩ := even_par_add_index T₀
  have : Even ((par T₁ + par T₂ + (par T₃ + par T₀) : ℕ) : ℤ) := ⟨a + b + c + d - (fredholmIndex T₁.1 + fredholmIndex T₂.1), by push_cast; linarith⟩
  exact_mod_cast this

/-! ## 2. The exchange -/

end SFT.Orientation

namespace SFT.Fredholm.Splice

variable {X₁ X₂ X₃ X₀ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]

/-- The rotation with the two pieces exchanged, `(y, x) ↦ (s y - c x, c y + s x)`. -/
def flip (R : Splice X₁ X₂ X₃ X₀) : Splice X₂ X₁ X₃ X₀ where
  c₁₃ := R.s₂₃
  s₂₃ := R.c₁₃
  s₁₀ := R.c₂₀
  c₂₀ := R.s₁₀
  c₃₁ := R.s₃₂
  s₀₁ := R.c₀₂
  s₃₂ := R.c₃₁
  c₀₂ := R.s₀₁
  one₁ := R.one₂
  one₂ := R.one₁
  one₃ z := (add_comm _ _).trans (R.one₃ z)
  one₀ w := (add_comm _ _).trans (R.one₀ w)
  comm₂₁ := R.comm₁₂
  comm₁₂ := R.comm₂₁
  comm₀₃ w := (R.comm₀₃ w).symm
  comm₃₀ z := (R.comm₃₀ z).symm

end SFT.Fredholm.Splice

namespace SFT.Orientation

variable {E F E' F' E'' F'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F'] [CompleteSpace E''] [CompleteSpace F'']

variable {X₁ X₂ X₃ X₀ Y₁ Y₂ Y₃ Y₀ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃] [CompleteSpace X₀] [CompleteSpace Y₁] [CompleteSpace Y₂] [CompleteSpace Y₃] [CompleteSpace Y₀]

theorem SpliceCpt.flip {R : Splice X₁ X₂ X₃ X₀} {R' : Splice Y₁ Y₂ Y₃ Y₀} {T₁ : FredholmOp X₁ Y₁} {T₂ : FredholmOp X₂ Y₂} {T₃ : FredholmOp X₃ Y₃} {T₀ : FredholmOp X₀ Y₀} (h : SpliceCpt R R' T₁ T₂ T₃ T₀) : SpliceCpt R.flip R'.flip T₂ T₁ T₃ T₀ :=
  ⟨h.k₂₃, h.k₁₃, h.k₂₀, h.k₁₀⟩

/-- Conjugation of a sum by `-1` on the first summand. -/
theorem conjOr_neg_left {T : FredholmOp E F} {S : FredholmOp E' F'} (e : ∀ v, (prodOp T S).1 ((ContinuousLinearEquiv.neg ℝ (M := E)).prodCongr (ContinuousLinearEquiv.refl ℝ E') v) = (ContinuousLinearEquiv.neg ℝ (M := F)).prodCongr (ContinuousLinearEquiv.refl ℝ F') ((prodOp T S).1 v))
    (r : Or T) (r' : Or S) : conjOr _ _ e (sumRay r r') = sgn (par T) (sumRay r r') := by
  have h1 : ∀ v, T.1 (ContinuousLinearEquiv.neg ℝ v) = ContinuousLinearEquiv.neg ℝ (T.1 v) := fun v => map_neg T.1 v
  have h2 : ∀ v, S.1 (ContinuousLinearEquiv.refl ℝ E' v) = ContinuousLinearEquiv.refl ℝ F' (S.1 v) := fun _ => rfl
  exact (conj_sumRay _ _ h1 _ _ h2 e r r').trans ((congrArg₂ sumRay (conjOr_neg h1 r) (conjOr_refl h2 r')).trans (sumRay_sgn_left _ _ _))

/-- Conjugation of a sum by `-1` on the second summand. -/
theorem conjOr_neg_right {T : FredholmOp E F} {S : FredholmOp E' F'} (e : ∀ v, (prodOp T S).1 ((ContinuousLinearEquiv.refl ℝ E).prodCongr (ContinuousLinearEquiv.neg ℝ (M := E')) v) = (ContinuousLinearEquiv.refl ℝ F).prodCongr (ContinuousLinearEquiv.neg ℝ (M := F')) ((prodOp T S).1 v))
    (r : Or T) (r' : Or S) : conjOr _ _ e (sumRay r r') = sgn (par S) (sumRay r r') := by
  have h1 : ∀ v, S.1 (ContinuousLinearEquiv.neg ℝ v) = ContinuousLinearEquiv.neg ℝ (S.1 v) := fun v => map_neg S.1 v
  have h2 : ∀ v, T.1 (ContinuousLinearEquiv.refl ℝ E v) = ContinuousLinearEquiv.refl ℝ F (T.1 v) := fun _ => rfl
  exact (conj_sumRay _ _ h2 _ _ h1 e r r').trans ((congrArg₂ sumRay (conjOr_refl h2 r) (conjOr_neg h1 r')).trans (sumRay_sgn_right _ _ _))

/-- **The exchange of the two glued operators**: the sign `(-1)^{ind T₁ · ind T₂}`. -/
theorem glueOr_flip {R : Splice X₁ X₂ X₃ X₀} {R' : Splice Y₁ Y₂ Y₃ Y₀} {T₁ : FredholmOp X₁ Y₁} {T₂ : FredholmOp X₂ Y₂} {T₃ : FredholmOp X₃ Y₃} {T₀ : FredholmOp X₀ Y₀} (h : SpliceCpt R R' T₁ T₂ T₃ T₀) (h₀ : IsIso T₀) (r : Or T₁) (r' : Or T₂) :
    glueOr h.flip h₀ r' r = sgn (par T₁ * par T₂) (glueOr h h₀ r r') := by
  refine glueOr_eq_of h.flip h₀ ?_
  have s0 : ∀ v, (prodOp T₂ T₁).1 (ContinuousLinearEquiv.prodComm ℝ X₁ X₂ v) = ContinuousLinearEquiv.prodComm ℝ Y₁ Y₂ ((prodOp T₁ T₂).1 v) := fun _ => rfl
  have d0 : ∀ v, (prodOp T₃ T₀).1 ((ContinuousLinearEquiv.neg ℝ (M := X₃)).prodCongr (ContinuousLinearEquiv.refl ℝ X₀) v) = (ContinuousLinearEquiv.neg ℝ (M := Y₃)).prodCongr (ContinuousLinearEquiv.refl ℝ Y₀) ((prodOp T₃ T₀).1 v) := fun v => Prod.ext (map_neg T₃.1 v.1) rfl
  -- the rotation of the exchanged pieces
  have e1 := glue_glue (near_of_eq s0) h.flip.near ((near_of_eq s0).trans h.flip.near) (sumRay r r')
  have e2 := glue_glue h.near (near_of_eq d0) (h.near.trans (near_of_eq d0)) (sumRay r r')
  have e3 : glue ((near_of_eq s0).trans h.flip.near) (sumRay r r') = glue (h.near.trans (near_of_eq d0)) (sumRay r r') := by
    refine glue_congr _ _ (fun v => ?_) (fun v => ?_) _
    · exact Prod.ext (neg_sub (R.c₁₃ v.1) (R.s₂₃ v.2)).symm (add_comm (R.c₂₀ v.2) (R.s₁₀ v.1))
    · exact Prod.ext (neg_sub (R'.c₁₃ v.1) (R'.s₂₃ v.2)).symm (add_comm (R'.c₂₀ v.2) (R'.s₁₀ v.1))
  have e4 : sgn (par T₂) (glue h.near (sumRay r r')) = sumRay (glueOr h h₀ r r') (unitOr h₀) := (sumRay_glueOr h h₀ r r').symm
  have e5 : glue h.near (sumRay r r') = sgn (par T₂) (sumRay (glueOr h h₀ r r') (unitOr h₀)) := by rw [← e4, sgn_sgn, sgn_of_even (Even.add_self _)]
  rw [e3] at e1
  have e6 := e1.trans e2.symm
  rw [glue_eq_conjOr _ s0, glue_eq_conjOr _ d0, sumRay_swap, glue_sgn, e5, conjOr_sgn, conjOr_neg_left, sgn_sgn] at e6
  have e7 : glue h.flip.near (sumRay r' r) = sgn (par T₁ * par T₂ + (par T₂ + par T₃)) (sumRay (glueOr h h₀ r r') (unitOr h₀)) := by rw [← sgn_sgn, ← e6, sgn_sgn, sgn_of_even (Even.add_self _)]
  rw [sumRay_sgn_left, spliceOr, e7, sgn_sgn]
  refine sgn_congr ?_ _
  have hp := par_add h
  rw [h₀.par] at hp
  obtain ⟨a, ha⟩ := hp
  exact ⟨par T₁ * par T₂ + a, by omega⟩

/-! ## 3. Associativity -/

/-- `((x, y), z) ↦ ((x, z), y)`. -/
def permE (E E' E'' : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] : ((E × E') × E'') ≃L[ℝ] ((E × E'') × E') :=
  ((ContinuousLinearEquiv.prodAssoc ℝ E E' E'').trans ((ContinuousLinearEquiv.refl ℝ E).prodCongr (ContinuousLinearEquiv.prodComm ℝ E' E''))).trans (ContinuousLinearEquiv.prodAssoc ℝ E E'' E').symm

/-- The exchange of the last two summands. -/
theorem conjOr_perm {T : FredholmOp E F} {S : FredholmOp E' F'} {R : FredholmOp E'' F''} (h : ∀ v, (prodOp (prodOp T R) S).1 (permE E E' E'' v) = permE F F' F'' ((prodOp (prodOp T S) R).1 v)) (r : Or T) (r' : Or S) (r'' : Or R) :
    conjOr (permE E E' E'') (permE F F' F'') h (sumRay (sumRay r r') r'') = sgn (par S * par R) (sumRay (sumRay r r'') r') := by
  have a1 : ∀ v, (prodOp T (prodOp S R)).1 (ContinuousLinearEquiv.prodAssoc ℝ E E' E'' v) = ContinuousLinearEquiv.prodAssoc ℝ F F' F'' ((prodOp (prodOp T S) R).1 v) := fun _ => rfl
  have a2 : ∀ v, (prodOp T (prodOp R S)).1 (ContinuousLinearEquiv.prodAssoc ℝ E E'' E' v) = ContinuousLinearEquiv.prodAssoc ℝ F F'' F' ((prodOp (prodOp T R) S).1 v) := fun _ => rfl
  have c1 : ∀ v, (prodOp R S).1 (ContinuousLinearEquiv.prodComm ℝ E' E'' v) = ContinuousLinearEquiv.prodComm ℝ F' F'' ((prodOp S R).1 v) := fun _ => rfl
  have i1 : ∀ v, T.1 (ContinuousLinearEquiv.refl ℝ E v) = ContinuousLinearEquiv.refl ℝ F (T.1 v) := fun _ => rfl
  have c2 : ∀ v, (prodOp T (prodOp R S)).1 ((ContinuousLinearEquiv.refl ℝ E).prodCongr (ContinuousLinearEquiv.prodComm ℝ E' E'') v) = (ContinuousLinearEquiv.refl ℝ F).prodCongr (ContinuousLinearEquiv.prodComm ℝ F' F'') ((prodOp T (prodOp S R)).1 v) := fun _ => rfl
  have a3 : ∀ v, (prodOp T (prodOp R S)).1 (((ContinuousLinearEquiv.prodAssoc ℝ E E' E'').trans ((ContinuousLinearEquiv.refl ℝ E).prodCongr (ContinuousLinearEquiv.prodComm ℝ E' E''))) v) =
      ((ContinuousLinearEquiv.prodAssoc ℝ F F' F'').trans ((ContinuousLinearEquiv.refl ℝ F).prodCongr (ContinuousLinearEquiv.prodComm ℝ F' F''))) ((prodOp (prodOp T S) R).1 v) := fun _ => rfl
  have a4 : ∀ v, (prodOp T (prodOp R S)).1 (((permE E E' E'').trans (ContinuousLinearEquiv.prodAssoc ℝ E E'' E')) v) = ((permE F F' F'').trans (ContinuousLinearEquiv.prodAssoc ℝ F F'' F')) ((prodOp (prodOp T S) R).1 v) := fun _ => rfl
  apply conjOr_injective _ _ a2
  have e1 := conjOr_conjOr _ _ h _ _ a2 a4 (sumRay (sumRay r r') r'')
  have e2 := conjOr_conjOr _ _ a1 _ _ c2 a3 (sumRay (sumRay r r') r'')
  have e3 : conjOr _ _ a4 (sumRay (sumRay r r') r'') = conjOr _ _ a3 (sumRay (sumRay r r') r'') := conjOr_congr (fun _ => rfl) (fun _ => rfl) a4 a3 _
  have e4 : conjOr _ _ c2 (sumRay r (sumRay r' r'')) = sgn (par S * par R) (sumRay r (sumRay r'' r')) :=
    (conj_sumRay _ _ i1 _ _ c1 c2 r (sumRay r' r'')).trans ((congrArg₂ sumRay (conjOr_refl i1 r) (sumRay_swap c1 r' r'')).trans (sumRay_sgn_right _ _ _))
  rw [sumRay_assoc a1] at e2
  rw [e1, e3, ← e2, e4, conjOr_sgn, sumRay_assoc a2]

/-- **Cut-off maps at two different ends commute.** `R` cuts at the first end between the pieces `1` and `2`, `Q` at the second end between `12` and `3`, `P` at the second end between `2` and `3`, and `M` at the first end between `1` and
`23`. -/
structure SpliceAssoc {X₁ X₂ X₃ X₁₂ X₂₃ X X₀ X₀' : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [NormedAddCommGroup X₁₂] [NormedSpace ℝ X₁₂]
    [NormedAddCommGroup X₂₃] [NormedSpace ℝ X₂₃] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [NormedAddCommGroup X₀'] [NormedSpace ℝ X₀']
    (R : Splice X₁ X₂ X₁₂ X₀) (Q : Splice X₁₂ X₃ X X₀') (P : Splice X₂ X₃ X₂₃ X₀') (M : Splice X₁ X₂₃ X X₀) : Prop where
  c_c : ∀ x, Q.c₁₃ (R.c₁₃ x) = M.c₁₃ x
  c_s : ∀ y, Q.c₁₃ (R.s₂₃ y) = M.s₂₃ (P.c₁₃ y)
  s_s : ∀ z, Q.s₂₃ z = M.s₂₃ (P.s₂₃ z)
  first₁ : ∀ x, R.s₁₀ x = M.s₁₀ x
  first₂ : ∀ y, R.c₂₀ y = M.c₂₀ (P.c₁₃ y)
  first₃ : ∀ z, M.c₂₀ (P.s₂₃ z) = 0
  second₁ : ∀ x, Q.s₁₀ (R.c₁₃ x) = 0
  second₂ : ∀ y, Q.s₁₀ (R.s₂₃ y) = P.s₁₀ y
  second₃ : ∀ z, Q.c₂₀ z = P.c₂₀ z

section Assoc

variable {X₁₂ X₂₃ X X₀' Y₁₂ Y₂₃ Y Y₀' : Type*} [NormedAddCommGroup X₁₂] [NormedSpace ℝ X₁₂] [NormedAddCommGroup X₂₃] [NormedSpace ℝ X₂₃] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X₀'] [NormedSpace ℝ X₀']
  [NormedAddCommGroup Y₁₂] [NormedSpace ℝ Y₁₂] [NormedAddCommGroup Y₂₃] [NormedSpace ℝ Y₂₃] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y₀'] [NormedSpace ℝ Y₀']
  [CompleteSpace X₁₂] [CompleteSpace X₂₃] [CompleteSpace X] [CompleteSpace X₀'] [CompleteSpace Y₁₂] [CompleteSpace Y₂₃] [CompleteSpace Y] [CompleteSpace Y₀']

/-- The first order of the rotations. -/
def rot₁ (R : Splice X₁ X₂ X₁₂ X₀) (Q : Splice X₁₂ X₃ X X₀') : ((X₁ × X₂) × X₃) ≃L[ℝ] ((X × X₀') × X₀) :=
  ((R.equiv.prodCongr (ContinuousLinearEquiv.refl ℝ X₃)).trans (permE X₁₂ X₀ X₃)).trans (Q.equiv.prodCongr (ContinuousLinearEquiv.refl ℝ X₀))

/-- The second order of the rotations. -/
def rot₂ (P : Splice X₂ X₃ X₂₃ X₀') (M : Splice X₁ X₂₃ X X₀) : ((X₁ × X₂) × X₃) ≃L[ℝ] ((X × X₀) × X₀') :=
  (((ContinuousLinearEquiv.prodAssoc ℝ X₁ X₂ X₃).trans ((ContinuousLinearEquiv.refl ℝ X₁).prodCongr P.equiv)).trans (ContinuousLinearEquiv.prodAssoc ℝ X₁ X₂₃ X₀').symm).trans (M.equiv.prodCongr (ContinuousLinearEquiv.refl ℝ X₀'))

/-- The change of the sign of the last component. -/
def flipLast (E E' : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] : (E × E') ≃L[ℝ] (E × E') := (ContinuousLinearEquiv.refl ℝ E).prodCongr (ContinuousLinearEquiv.neg ℝ)

theorem rot_compare {R : Splice X₁ X₂ X₁₂ X₀} {Q : Splice X₁₂ X₃ X X₀'} {P : Splice X₂ X₃ X₂₃ X₀'} {M : Splice X₁ X₂₃ X X₀} (h : SpliceAssoc R Q P M) (v : (X₁ × X₂) × X₃) :
    permE X X₀ X₀' (rot₂ P M v) = (flipLast X X₀').prodCongr (ContinuousLinearEquiv.refl ℝ X₀) (rot₁ R Q (flipLast (X₁ × X₂) X₃ v)) := by
  obtain ⟨⟨x, y⟩, z⟩ := v
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change M.c₁₃ x - M.s₂₃ (P.c₁₃ y - P.s₂₃ z) = Q.c₁₃ (R.c₁₃ x - R.s₂₃ y) - Q.s₂₃ (-z)
    rw [map_sub, map_sub, map_neg, h.c_c, h.c_s, h.s_s]; abel
  · change P.s₁₀ y + P.c₂₀ z = -(Q.s₁₀ (R.c₁₃ x - R.s₂₃ y) + Q.c₂₀ (-z))
    rw [map_sub, map_neg, h.second₁, h.second₂, h.second₃]; abel
  · change M.s₁₀ x + M.c₂₀ (P.c₁₃ y - P.s₂₃ z) = R.s₁₀ x + R.c₂₀ y
    rw [map_sub, h.first₃, h.first₁, h.first₂, sub_zero]

variable {R : Splice X₁ X₂ X₁₂ X₀} {Q : Splice X₁₂ X₃ X X₀'} {P : Splice X₂ X₃ X₂₃ X₀'} {M : Splice X₁ X₂₃ X X₀} {R' : Splice Y₁ Y₂ Y₁₂ Y₀} {Q' : Splice Y₁₂ Y₃ Y Y₀'} {P' : Splice Y₂ Y₃ Y₂₃ Y₀'} {M' : Splice Y₁ Y₂₃ Y Y₀}
  {T₁ : FredholmOp X₁ Y₁} {T₂ : FredholmOp X₂ Y₂} {T₃ : FredholmOp X₃ Y₃} {T₁₂ : FredholmOp X₁₂ Y₁₂} {T₂₃ : FredholmOp X₂₃ Y₂₃} {T : FredholmOp X Y} {T₀ : FredholmOp X₀ Y₀} {T₀' : FredholmOp X₀' Y₀'}

theorem near_id (S : FredholmOp E F) : Near (ContinuousLinearEquiv.refl ℝ E) (ContinuousLinearEquiv.refl ℝ F) S S := near_of_eq fun _ => rfl

theorem near_perm (T : FredholmOp E F) (S : FredholmOp E' F') (R : FredholmOp E'' F'') : Near (permE E E' E'') (permE F F' F'') (prodOp (prodOp T S) R) (prodOp (prodOp T R) S) := near_of_eq fun _ => rfl

theorem near_rot₁ (hR : SpliceCpt R R' T₁ T₂ T₁₂ T₀) (hQ : SpliceCpt Q Q' T₁₂ T₃ T T₀') : Near (rot₁ R Q) (rot₁ R' Q') (prodOp (prodOp T₁ T₂) T₃) (prodOp (prodOp T T₀') T₀) :=
  ((hR.near.sum (near_id T₃)).trans (near_perm T₁₂ T₀ T₃)).trans (hQ.near.sum (near_id T₀))

theorem near_assoc (T : FredholmOp E F) (S : FredholmOp E' F') (R : FredholmOp E'' F'') : Near (ContinuousLinearEquiv.prodAssoc ℝ E E' E'') (ContinuousLinearEquiv.prodAssoc ℝ F F' F'') (prodOp (prodOp T S) R) (prodOp T (prodOp S R)) := near_of_eq fun _ => rfl

theorem near_assoc_symm (T : FredholmOp E F) (S : FredholmOp E' F') (R : FredholmOp E'' F'') : Near (ContinuousLinearEquiv.prodAssoc ℝ E E' E'').symm (ContinuousLinearEquiv.prodAssoc ℝ F F' F'').symm (prodOp T (prodOp S R)) (prodOp (prodOp T S) R) := near_of_eq fun _ => rfl

theorem near_rot₂ (hP : SpliceCpt P P' T₂ T₃ T₂₃ T₀') (hM : SpliceCpt M M' T₁ T₂₃ T T₀) : Near (rot₂ P M) (rot₂ P' M') (prodOp (prodOp T₁ T₂) T₃) (prodOp (prodOp T T₀) T₀') :=
  (((near_assoc T₁ T₂ T₃).trans ((near_id T₁).sum hP.near)).trans (near_assoc_symm T₁ T₂₃ T₀')).trans (hM.near.sum (near_id T₀'))

theorem glue_id (r : Or T) (h : Near (ContinuousLinearEquiv.refl ℝ X) (ContinuousLinearEquiv.refl ℝ Y) T T) : glue h r = r := glue_refl h r

/-- The first order: `((r₁ # r₂) # r₃) ⊕ 1 ⊕ 1`. -/
theorem glue_rot₁ (hR : SpliceCpt R R' T₁ T₂ T₁₂ T₀) (hQ : SpliceCpt Q Q' T₁₂ T₃ T T₀') (h₀ : IsIso T₀) (h₀' : IsIso T₀') (r₁ : Or T₁) (r₂ : Or T₂) (r₃ : Or T₃) :
    glue (near_rot₁ hR hQ) (sumRay (sumRay r₁ r₂) r₃) = sgn (par T₂ + par T₃) (sumRay (sumRay (glueOr hQ h₀' (glueOr hR h₀ r₁ r₂) r₃) (unitOr h₀')) (unitOr h₀)) := by
  have g1 : glue hR.near (sumRay r₁ r₂) = sgn (par T₂) (sumRay (glueOr hR h₀ r₁ r₂) (unitOr h₀)) := by rw [sumRay_glueOr, spliceOr, sgn_sgn, sgn_of_even (Even.add_self _)]
  have g2 : glue hQ.near (sumRay (glueOr hR h₀ r₁ r₂) r₃) = sgn (par T₃) (sumRay (glueOr hQ h₀' (glueOr hR h₀ r₁ r₂) r₃) (unitOr h₀')) := by rw [sumRay_glueOr, spliceOr, sgn_sgn, sgn_of_even (Even.add_self _)]
  have s1 := glue_sum hR.near (near_id T₃) (hR.near.sum (near_id T₃)) (sumRay r₁ r₂) r₃
  have s2 : glue (near_perm T₁₂ T₀ T₃) (sumRay (sumRay (glueOr hR h₀ r₁ r₂) (unitOr h₀)) r₃) = sumRay (sumRay (glueOr hR h₀ r₁ r₂) r₃) (unitOr h₀) := by
    refine (glue_eq_conjOr _ (fun _ => rfl) _).trans ((conjOr_perm _ _ _ _).trans (sgn_of_even ?_ _))
    rw [h₀.par, zero_mul]; exact Even.zero
  have s3 := glue_sum hQ.near (near_id T₀) (hQ.near.sum (near_id T₀)) (sumRay (glueOr hR h₀ r₁ r₂) r₃) (unitOr h₀)
  rw [glue_refl, g1, sumRay_sgn_left] at s1
  rw [glue_refl, g2, sumRay_sgn_left] at s3
  have t1 := glue_glue (hR.near.sum (near_id T₃)) (near_perm T₁₂ T₀ T₃) ((hR.near.sum (near_id T₃)).trans (near_perm T₁₂ T₀ T₃)) (sumRay (sumRay r₁ r₂) r₃)
  have t2 := glue_glue ((hR.near.sum (near_id T₃)).trans (near_perm T₁₂ T₀ T₃)) (hQ.near.sum (near_id T₀)) (near_rot₁ hR hQ) (sumRay (sumRay r₁ r₂) r₃)
  refine t2.symm.trans ?_
  rw [← t1, s1, glue_sgn, s2, glue_sgn, s3, sgn_sgn]

/-- The second order: `(r₁ # (r₂ # r₃)) ⊕ 1 ⊕ 1`. -/
theorem glue_rot₂ (hP : SpliceCpt P P' T₂ T₃ T₂₃ T₀') (hM : SpliceCpt M M' T₁ T₂₃ T T₀) (h₀ : IsIso T₀) (h₀' : IsIso T₀') (r₁ : Or T₁) (r₂ : Or T₂) (r₃ : Or T₃) :
    glue (near_rot₂ hP hM) (sumRay (sumRay r₁ r₂) r₃) = sgn (par T₃ + par T₂₃) (sumRay (sumRay (glueOr hM h₀ r₁ (glueOr hP h₀' r₂ r₃)) (unitOr h₀)) (unitOr h₀')) := by
  have g1 : glue hP.near (sumRay r₂ r₃) = sgn (par T₃) (sumRay (glueOr hP h₀' r₂ r₃) (unitOr h₀')) := by rw [sumRay_glueOr, spliceOr, sgn_sgn, sgn_of_even (Even.add_self _)]
  have g2 : glue hM.near (sumRay r₁ (glueOr hP h₀' r₂ r₃)) = sgn (par T₂₃) (sumRay (glueOr hM h₀ r₁ (glueOr hP h₀' r₂ r₃)) (unitOr h₀)) := by rw [sumRay_glueOr, spliceOr, sgn_sgn, sgn_of_even (Even.add_self _)]
  have s0 : glue (near_assoc T₁ T₂ T₃) (sumRay (sumRay r₁ r₂) r₃) = sumRay r₁ (sumRay r₂ r₃) := (glue_eq_conjOr _ (fun _ => rfl) _).trans (sumRay_assoc _ _ _ _)
  have s1 := glue_sum (near_id T₁) hP.near ((near_id T₁).sum hP.near) r₁ (sumRay r₂ r₃)
  have s2 : glue (near_assoc_symm T₁ T₂₃ T₀') (sumRay r₁ (sumRay (glueOr hP h₀' r₂ r₃) (unitOr h₀'))) = sumRay (sumRay r₁ (glueOr hP h₀' r₂ r₃)) (unitOr h₀') := by
    have a1 : glue (near_assoc T₁ T₂₃ T₀') (sumRay (sumRay r₁ (glueOr hP h₀' r₂ r₃)) (unitOr h₀')) = sumRay r₁ (sumRay (glueOr hP h₀' r₂ r₃) (unitOr h₀')) := (glue_eq_conjOr _ (fun _ => rfl) _).trans (sumRay_assoc _ _ _ _)
    rw [← a1, glue_glue _ _ ((near_assoc T₁ T₂₃ T₀').trans (near_assoc_symm T₁ T₂₃ T₀'))]
    exact (glue_congr _ (near_id _) (fun _ => rfl) (fun _ => rfl) _).trans (glue_refl _ _)
  have s3 := glue_sum hM.near (near_id T₀') (hM.near.sum (near_id T₀')) (sumRay r₁ (glueOr hP h₀' r₂ r₃)) (unitOr h₀')
  rw [glue_refl, g1, sumRay_sgn_right] at s1
  rw [glue_refl, g2, sumRay_sgn_left] at s3
  have t1 := glue_glue (near_assoc T₁ T₂ T₃) ((near_id T₁).sum hP.near) ((near_assoc T₁ T₂ T₃).trans ((near_id T₁).sum hP.near)) (sumRay (sumRay r₁ r₂) r₃)
  have t2 := glue_glue ((near_assoc T₁ T₂ T₃).trans ((near_id T₁).sum hP.near)) (near_assoc_symm T₁ T₂₃ T₀') (((near_assoc T₁ T₂ T₃).trans ((near_id T₁).sum hP.near)).trans (near_assoc_symm T₁ T₂₃ T₀')) (sumRay (sumRay r₁ r₂) r₃)
  have t3 := glue_glue (((near_assoc T₁ T₂ T₃).trans ((near_id T₁).sum hP.near)).trans (near_assoc_symm T₁ T₂₃ T₀')) (hM.near.sum (near_id T₀')) (near_rot₂ hP hM) (sumRay (sumRay r₁ r₂) r₃)
  refine t3.symm.trans ?_
  rw [← t2, ← t1, s0, s1, glue_sgn, s2, glue_sgn, s3, sgn_sgn]

/-- **Associativity of the gluing of orientations**, without a sign: `(r₁ # r₂) # r₃ = r₁ # (r₂ # r₃)`. -/
theorem glueOr_assoc (hR : SpliceCpt R R' T₁ T₂ T₁₂ T₀) (hQ : SpliceCpt Q Q' T₁₂ T₃ T T₀') (hP : SpliceCpt P P' T₂ T₃ T₂₃ T₀') (hM : SpliceCpt M M' T₁ T₂₃ T T₀) (hX : SpliceAssoc R Q P M) (hY : SpliceAssoc R' Q' P' M')
    (h₀ : IsIso T₀) (h₀' : IsIso T₀') (r₁ : Or T₁) (r₂ : Or T₂) (r₃ : Or T₃) : glueOr hQ h₀' (glueOr hR h₀ r₁ r₂) r₃ = glueOr hM h₀ r₁ (glueOr hP h₀' r₂ r₃) := by
  have k1 := glue_rot₁ hR hQ h₀ h₀' r₁ r₂ r₃
  have k2 := glue_rot₂ hP hM h₀ h₀' r₁ r₂ r₃
  set b := glueOr hQ h₀' (glueOr hR h₀ r₁ r₂) r₃
  set b' := glueOr hM h₀ r₁ (glueOr hP h₀' r₂ r₃)
  have d1 : ∀ v, (prodOp (prodOp T₁ T₂) T₃).1 (flipLast (X₁ × X₂) X₃ v) = flipLast (Y₁ × Y₂) Y₃ ((prodOp (prodOp T₁ T₂) T₃).1 v) := fun v => Prod.ext rfl (map_neg T₃.1 v.2)
  have d2 : ∀ v, (prodOp T T₀').1 (flipLast X X₀' v) = flipLast Y Y₀' ((prodOp T T₀').1 v) := fun v => Prod.ext rfl (map_neg T₀'.1 v.2)
  have n1 := near_of_eq d1
  have n2 := (near_of_eq d2).sum (near_id T₀)
  -- the comparison of the two orders
  have e0 := glue_glue (near_rot₂ hP hM) (near_perm T T₀ T₀') ((near_rot₂ hP hM).trans (near_perm T T₀ T₀')) (sumRay (sumRay r₁ r₂) r₃)
  have e1 := glue_glue n1 (near_rot₁ hR hQ) (n1.trans (near_rot₁ hR hQ)) (sumRay (sumRay r₁ r₂) r₃)
  have e2 := glue_glue (n1.trans (near_rot₁ hR hQ)) n2 ((n1.trans (near_rot₁ hR hQ)).trans n2) (sumRay (sumRay r₁ r₂) r₃)
  have e3 : glue ((near_rot₂ hP hM).trans (near_perm T T₀ T₀')) (sumRay (sumRay r₁ r₂) r₃) = glue ((n1.trans (near_rot₁ hR hQ)).trans n2) (sumRay (sumRay r₁ r₂) r₃) := glue_congr _ _ (rot_compare hX) (rot_compare hY) _
  have f1 : glue n1 (sumRay (sumRay r₁ r₂) r₃) = sgn (par T₃) (sumRay (sumRay r₁ r₂) r₃) := (glue_eq_conjOr n1 d1 _).trans (conjOr_neg_right d1 _ _)
  have f2 : glue n2 (sumRay (sumRay b (unitOr h₀')) (unitOr h₀)) = sumRay (sumRay b (unitOr h₀')) (unitOr h₀) := by
    rw [glue_sum (near_of_eq d2) (near_id T₀) n2, glue_refl]
    refine congrArg (fun q => sumRay q (unitOr h₀)) ((glue_eq_conjOr _ d2 _).trans ((conjOr_neg_right d2 _ _).trans (sgn_of_even ?_ _)))
    rw [h₀'.par]; exact Even.zero
  have f3 : glue (near_perm T T₀ T₀') (sumRay (sumRay b' (unitOr h₀)) (unitOr h₀')) = sumRay (sumRay b' (unitOr h₀')) (unitOr h₀) := by
    refine (glue_eq_conjOr _ (fun _ => rfl) _).trans ((conjOr_perm _ _ _ _).trans (sgn_of_even ?_ _))
    rw [h₀.par, zero_mul]; exact Even.zero
  rw [k2, glue_sgn, f3] at e0
  rw [f1, glue_sgn, k1] at e1
  rw [← e1, glue_sgn, glue_sgn, f2] at e2
  have e4 := e0.trans (e3.trans e2.symm)
  have hp := par_add hP
  rw [h₀'.par] at hp
  rw [sgn_sgn] at e4
  have e5 : sumRay (sumRay b' (unitOr h₀')) (unitOr h₀) = sumRay (sumRay b (unitOr h₀')) (unitOr h₀) := by
    have e6 : sgn (par T₃ + par T₂₃) (sumRay (sumRay b' (unitOr h₀')) (unitOr h₀)) = sgn (par T₃ + par T₂₃) (sumRay (sumRay b (unitOr h₀')) (unitOr h₀)) := by
      refine e4.trans (sgn_congr ?_ _)
      obtain ⟨a, ha⟩ := hp
      exact ⟨a + par T₃, by omega⟩
    have e7 := congrArg (sgn (par T₃ + par T₂₃)) e6
    rwa [sgn_sgn, sgn_sgn, sgn_of_even (Even.add_self _), sgn_of_even (Even.add_self _)] at e7
  have u1 := (exists_unique_sumRay (unitOr h₀) (sumRay (sumRay b (unitOr h₀')) (unitOr h₀))).unique e5 rfl
  exact ((exists_unique_sumRay (unitOr h₀') (sumRay b (unitOr h₀'))).unique u1 rfl).symm

end Assoc

end SFT.Orientation
