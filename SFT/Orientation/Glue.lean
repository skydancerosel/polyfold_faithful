import SFT.Orientation.Transport
import SFT.Fredholm.PuncturedIndexExcision

/-!
# The gluing of orientations of Fredholm operators

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.1 (the gluing of orientations of operators with a common asymptotic operator); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*
(arXiv 1808.07147), §15.

Let `A : E ≃ G`, `Γ : F ≃ H` be isomorphisms, `T : E → F`, `S : G → H` Fredholm operators with `S A - Γ T` compact.

* **`glue h r`**: the orientation of `S` given by the orientation `r` of `T`: conjugation by `A`, `Γ`, then the transport along compact perturbations. `glue_glue`: composition; `glue_sum`: direct sums; `glue_sgn`: signs.
* `unitOr T₀`: the orientation `1 ⊗ 1*` of an isomorphism `T₀`.
* **`spliceOr`**: for the rotation `Splice` of cut-off maps, `X₁ × X₂ ≃ X₃ × X₀`, `(x, y) ↦ (c x - s y, s x + c y)`, the map `Or T₁ × Or T₂ → Or (T₃ ⊕ T₀)`, with the sign `(-1)^{ind T₂}`. The sign is there since `y`
  enters the glued section `c x - s y` with the factor `-1`.
* **`glueOr`**: if `T₀` is an isomorphism, the glued orientation `Or T₁ × Or T₂ → Or T₃`; `glueOr_bijective_left`, `glueOr_sgn_left`, `glueOr_sgn_right`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter

noncomputable section

namespace SFT.Orientation

variable {E F E' F' E'' F'' G H G' H' G'' H'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [NormedAddCommGroup F''] [NormedSpace ℝ F''] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [NormedAddCommGroup H'] [NormedSpace ℝ H']
  [NormedAddCommGroup G''] [NormedSpace ℝ G''] [NormedAddCommGroup H''] [NormedSpace ℝ H'']
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F'] [CompleteSpace E''] [CompleteSpace F''] [CompleteSpace G] [CompleteSpace H] [CompleteSpace G'] [CompleteSpace H'] [CompleteSpace G''] [CompleteSpace H'']

/-! ## 1. Operators intertwined up to compact operators -/

/-- `S A - Γ T` is compact, in the form `S - Γ T A⁻¹` compact. -/
def Near (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H) (T : FredholmOp E F) (S : FredholmOp G H) : Prop := Cpt (conjOp A Γ T) S

theorem near_of_isCompact {A : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] H} {T : FredholmOp E F} {S : FredholmOp G H} (h : IsCompactOperator (S.1 ∘L (A : E →L[ℝ] G) - (Γ : F →L[ℝ] H) ∘L T.1)) : Near A Γ T S := by
  have e : S.1 - (conjOp A Γ T).1 = (S.1 ∘L (A : E →L[ℝ] G) - (Γ : F →L[ℝ] H) ∘L T.1) ∘L (A.symm : G →L[ℝ] E) := ContinuousLinearMap.ext fun w => by
    change S.1 w - Γ (T.1 (A.symm w)) = S.1 (A (A.symm w)) - Γ (T.1 (A.symm w)); rw [A.apply_symm_apply]
  change IsCompactOperator (S.1 - (conjOp A Γ T).1)
  rw [e]
  exact h.comp_clm _

/-- **The gluing map of orientations** `Or T → Or S`, for `S A - Γ T` compact. -/
def glue {A : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] H} {T : FredholmOp E F} {S : FredholmOp G H} (h : Near A Γ T S) (r : Or T) : Or S := tr h (conjOr A Γ (conjOp_spec A Γ T) r)

variable {A : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] H} {T : FredholmOp E F} {S : FredholmOp G H}

theorem glue_eq (h : Near A Γ T S) {T' : FredholmOp G H} (e : ∀ v, T'.1 (A v) = Γ (T.1 v)) (k : Cpt T' S) (r : Or T) : glue h r = tr k (conjOr A Γ e r) := by
  obtain rfl := eq_conjOp A Γ e
  rfl

/-- If `S A = Γ T` the gluing map is the conjugation. -/
theorem glue_eq_conjOr (h : Near A Γ T S) (e : ∀ v, S.1 (A v) = Γ (T.1 v)) (r : Or T) : glue h r = conjOr A Γ e r := (glue_eq h e (Cpt.refl S) r).trans (tr_self _ _)

theorem glue_injective (h : Near A Γ T S) : Function.Injective (glue h) := (tr_injective h).comp (conjOr_injective A Γ _)

theorem glue_sgn (h : Near A Γ T S) (n : ℕ) (r : Or T) : glue h (sgn n r) = sgn n (glue h r) := map_sgn (glue_injective h) n r

theorem glue_congr {A' : E ≃L[ℝ] G} {Γ' : F ≃L[ℝ] H} (h : Near A Γ T S) (h' : Near A' Γ' T S) (hA : ∀ v, A v = A' v) (hΓ : ∀ v, Γ v = Γ' v) (r : Or T) : glue h r = glue h' r := by
  obtain rfl : A = A' := ContinuousLinearEquiv.ext (funext hA)
  obtain rfl : Γ = Γ' := ContinuousLinearEquiv.ext (funext hΓ)
  rfl

theorem near_of_eq (e : ∀ v, S.1 (A v) = Γ (T.1 v)) : Near A Γ T S := by
  obtain rfl := eq_conjOp A Γ e
  exact Cpt.refl _

theorem Near.trans {A' : G ≃L[ℝ] G'} {Γ' : H ≃L[ℝ] H'} {R : FredholmOp G' H'} (h : Near A Γ T S) (h' : Near A' Γ' S R) : Near (A.trans A') (Γ.trans Γ') T R := by
  have k : Cpt (conjOp A' Γ' (conjOp A Γ T)) (conjOp A' Γ' S) := Cpt.conj A' Γ' (conjOp_spec A' Γ' _) (conjOp_spec A' Γ' _) h
  exact k.trans h'

/-- **Composition of gluing maps.** -/
theorem glue_glue {A' : G ≃L[ℝ] G'} {Γ' : H ≃L[ℝ] H'} {R : FredholmOp G' H'} (h : Near A Γ T S) (h' : Near A' Γ' S R) (h'' : Near (A.trans A') (Γ.trans Γ') T R) (r : Or T) : glue h' (glue h r) = glue h'' r := by
  have k : Cpt (conjOp A' Γ' (conjOp A Γ T)) (conjOp A' Γ' S) := Cpt.conj A' Γ' (conjOp_spec A' Γ' _) (conjOp_spec A' Γ' _) h
  have e : ∀ v, (conjOp A' Γ' (conjOp A Γ T)).1 ((A.trans A') v) = (Γ.trans Γ') (T.1 v) := fun v => (conjOp_spec A' Γ' _ (A v)).trans (congrArg Γ' (conjOp_spec A Γ T v))
  unfold glue
  rw [← tr_conj A' Γ' (conjOp_spec A' Γ' (conjOp A Γ T)) (conjOp_spec A' Γ' S) h k, tr_trans k h' h'', conjOr_conjOr A Γ _ A' Γ' _ e]
  rfl

theorem Near.sum {A' : E' ≃L[ℝ] G'} {Γ' : F' ≃L[ℝ] H'} {T' : FredholmOp E' F'} {S' : FredholmOp G' H'} (h : Near A Γ T S) (h' : Near A' Γ' T' S') : Near (A.prodCongr A') (Γ.prodCongr Γ') (prodOp T T') (prodOp S S') := by
  have e : conjOp (A.prodCongr A') (Γ.prodCongr Γ') (prodOp T T') = prodOp (conjOp A Γ T) (conjOp A' Γ' T') := rfl
  change Cpt (conjOp (A.prodCongr A') (Γ.prodCongr Γ') (prodOp T T')) _
  rw [e]
  exact Cpt.sum h h'

/-- **Gluing maps of direct sums.** -/
theorem glue_sum {A' : E' ≃L[ℝ] G'} {Γ' : F' ≃L[ℝ] H'} {T' : FredholmOp E' F'} {S' : FredholmOp G' H'} (h : Near A Γ T S) (h' : Near A' Γ' T' S') (k : Near (A.prodCongr A') (Γ.prodCongr Γ') (prodOp T T') (prodOp S S')) (r : Or T) (r' : Or T') :
    glue k (sumRay r r') = sumRay (glue h r) (glue h' r') := by
  have e : ∀ v, (prodOp (conjOp A Γ T) (conjOp A' Γ' T')).1 (A.prodCongr A' v) = Γ.prodCongr Γ' ((prodOp T T').1 v) := fun v => Prod.ext (conjOp_spec A Γ T v.1) (conjOp_spec A' Γ' T' v.2)
  rw [glue_eq k e (Cpt.sum h h'), conj_sumRay A Γ (conjOp_spec A Γ T) A' Γ' (conjOp_spec A' Γ' T') e, tr_sum h h']
  rfl

/-- The identity glues to the transport. -/
theorem glue_refl (h : Near (ContinuousLinearEquiv.refl ℝ E) (ContinuousLinearEquiv.refl ℝ F) T T) (r : Or T) : glue h r = r := (glue_eq_conjOr h (fun _ => rfl) r).trans (conjOr_refl _ r)

/-! ## 2. The orientation of an isomorphism -/

/-- `T₀` is an isomorphism. -/
def IsIso (T₀ : FredholmOp E F) : Prop := Function.Bijective T₀.1

theorem IsIso.ker {T₀ : FredholmOp E F} (h : IsIso T₀) : 0 = finrank ℝ (Ker T₀) := by
  have : Ker T₀ = ⊥ := LinearMap.ker_eq_bot.2 h.1
  rw [this, finrank_bot]

theorem IsIso.coker {T₀ : FredholmOp E F} (h : IsIso T₀) : 0 = finrank ℝ (Coker T₀) := by
  have h1 : LinearMap.range (T₀.1 : E →ₗ[ℝ] F) = ⊤ := LinearMap.range_eq_top.2 h.2
  have : Subsingleton (Coker T₀) := Submodule.Quotient.subsingleton_iff.2 h1
  exact finrank_zero_of_subsingleton.symm

theorem IsIso.par {T₀ : FredholmOp E F} (h : IsIso T₀) : par T₀ = 0 := by unfold Orientation.par; rw [← h.ker, ← h.coker]

theorem IsIso.unit_ne_zero {T₀ : FredholmOp E F} (h : IsIso T₀) : vec T₀ (Fin.elim0 : Fin 0 → Ker T₀) h.ker (Fin.elim0 : Fin 0 → Coker T₀) h.coker ≠ 0 :=
  tmul_ne_zero_of_ne_zero ((wedge_ne_zero_iff _).2 (linearIndependent_empty_type (R := ℝ))) (dualVec_ne_zero finrank_maxPow ((wedge_ne_zero_iff _).2 (linearIndependent_empty_type (R := ℝ))))

/-- **The orientation `1 ⊗ 1*` of an isomorphism.** -/
def unitOr {T₀ : FredholmOp E F} (h : IsIso T₀) : Or T₀ := rayOfNeZero ℝ _ h.unit_ne_zero

theorem conjOr_unitOr {T₀ : FredholmOp E F} {S₀ : FredholmOp G H} (h : IsIso T₀) (h' : IsIso S₀) (e : ∀ v, S₀.1 (A v) = Γ (T₀.1 v)) : conjOr A Γ e (unitOr h) = unitOr h' := by
  refine ray_congr ((conj_vec A Γ e _ h.ker (linearIndependent_empty_type (R := ℝ)) h.coker).trans ?_) _ _
  exact vec_congr (funext fun i => i.elim0) (funext fun i => i.elim0) _ _ _ _

/-! ## 3. The gluing of two operators at one end -/

variable {X₁ X₂ X₃ X₀ Y₁ Y₂ Y₃ Y₀ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃] [CompleteSpace X₀] [CompleteSpace Y₁] [CompleteSpace Y₂] [CompleteSpace Y₃] [CompleteSpace Y₀]

open SFT.Fredholm

/-- **The operators `T₁`, `T₂` and `T₃`, `T₀` agree with the cut-off maps up to compact operators**, as in `Splice.index_add`. -/
structure SpliceCpt (R : Splice X₁ X₂ X₃ X₀) (R' : Splice Y₁ Y₂ Y₃ Y₀) (T₁ : FredholmOp X₁ Y₁) (T₂ : FredholmOp X₂ Y₂) (T₃ : FredholmOp X₃ Y₃) (T₀ : FredholmOp X₀ Y₀) : Prop where
  k₁₃ : IsCompactOperator (T₃.1.comp R.c₁₃ - R'.c₁₃.comp T₁.1)
  k₂₃ : IsCompactOperator (T₃.1.comp R.s₂₃ - R'.s₂₃.comp T₂.1)
  k₁₀ : IsCompactOperator (T₀.1.comp R.s₁₀ - R'.s₁₀.comp T₁.1)
  k₂₀ : IsCompactOperator (T₀.1.comp R.c₂₀ - R'.c₂₀.comp T₂.1)

variable {R : Splice X₁ X₂ X₃ X₀} {R' : Splice Y₁ Y₂ Y₃ Y₀} {T₁ : FredholmOp X₁ Y₁} {T₂ : FredholmOp X₂ Y₂} {T₃ : FredholmOp X₃ Y₃} {T₀ : FredholmOp X₀ Y₀}

theorem SpliceCpt.near (h : SpliceCpt R R' T₁ T₂ T₃ T₀) : Near R.equiv R'.equiv (prodOp T₁ T₂) (prodOp T₃ T₀) := by
  refine near_of_isCompact ?_
  have a1 := (h.k₁₃.comp_clm (ContinuousLinearMap.fst ℝ X₁ X₂)).sub (h.k₂₃.comp_clm (ContinuousLinearMap.snd ℝ X₁ X₂))
  have a2 := (h.k₁₀.comp_clm (ContinuousLinearMap.fst ℝ X₁ X₂)).add (h.k₂₀.comp_clm (ContinuousLinearMap.snd ℝ X₁ X₂))
  have hK : IsCompactOperator (((T₃.1.comp R.c₁₃ - R'.c₁₃.comp T₁.1).comp (ContinuousLinearMap.fst ℝ X₁ X₂) - (T₃.1.comp R.s₂₃ - R'.s₂₃.comp T₂.1).comp (ContinuousLinearMap.snd ℝ X₁ X₂)).prod
      ((T₀.1.comp R.s₁₀ - R'.s₁₀.comp T₁.1).comp (ContinuousLinearMap.fst ℝ X₁ X₂) + (T₀.1.comp R.c₂₀ - R'.c₂₀.comp T₂.1).comp (ContinuousLinearMap.snd ℝ X₁ X₂))) := by
    obtain ⟨C, hC, hC'⟩ := a1
    obtain ⟨C', hD, hD'⟩ := a2
    exact ⟨C ×ˢ C', hC.prod hD, by filter_upwards [hC', hD'] with x h1 h2 using ⟨h1, h2⟩⟩
  refine cast (congrArg (fun K : X₁ × X₂ →L[ℝ] Y₃ × Y₀ => IsCompactOperator K) (ContinuousLinearMap.ext fun w => ?_)) hK
  refine Prod.ext ?_ ?_
  · change (T₃.1 (R.c₁₃ w.1) - R'.c₁₃ (T₁.1 w.1)) - (T₃.1 (R.s₂₃ w.2) - R'.s₂₃ (T₂.1 w.2)) = T₃.1 (R.c₁₃ w.1 - R.s₂₃ w.2) - (R'.c₁₃ (T₁.1 w.1) - R'.s₂₃ (T₂.1 w.2))
    rw [map_sub]; abel
  · change (T₀.1 (R.s₁₀ w.1) - R'.s₁₀ (T₁.1 w.1)) + (T₀.1 (R.c₂₀ w.2) - R'.c₂₀ (T₂.1 w.2)) = T₀.1 (R.s₁₀ w.1 + R.c₂₀ w.2) - (R'.s₁₀ (T₁.1 w.1) + R'.c₂₀ (T₂.1 w.2))
    rw [map_add]; abel

/-- **The gluing of orientations at one end**, `Or T₁ × Or T₂ → Or (T₃ ⊕ T₀)`: the sum, carried over by the rotation of the cut-off maps, with the sign `(-1)^{ind T₂}`. -/
def spliceOr (h : SpliceCpt R R' T₁ T₂ T₃ T₀) (r : Or T₁) (r' : Or T₂) : Or (prodOp T₃ T₀) := sgn (par T₂) (glue h.near (sumRay r r'))

/-- The orientations of `T₃` and of `T₃ ⊕ T₀`, for an isomorphism `T₀`. -/
theorem exists_unique_sumRay (r₀ : Or T₀) (q : Or (prodOp T₃ T₀)) : ∃! r : Or T₃, sumRay r r₀ = q := by
  have r₁ : Or T₃ := rayOfNeZero ℝ _ (stdVec_ne_zero T₃)
  have inj : ∀ r r' : Or T₃, sumRay r r₀ = sumRay r' r₀ → r = r' := fun r r' h => by
    rcases eq_or_eq_sgn r' r with e | e
    · exact e
    · rw [e, sumRay_sgn_left] at h
      exact absurd h (sgn_one_ne _)
  rcases eq_or_eq_sgn (sumRay r₁ r₀) q with e | e
  · exact ⟨r₁, e.symm, fun r h => inj _ _ (h.trans e)⟩
  · have e1 : sumRay (sgn 1 r₁) r₀ = q := (sumRay_sgn_left 1 r₁ r₀).trans e.symm
    exact ⟨sgn 1 r₁, e1, fun r h => inj _ _ (h.trans e1.symm)⟩

/-- **The glued orientation** `Or T₁ × Or T₂ → Or T₃`, if the operator `T₀` on the cylinder is an isomorphism. -/
def glueOr (h : SpliceCpt R R' T₁ T₂ T₃ T₀) (h₀ : IsIso T₀) (r : Or T₁) (r' : Or T₂) : Or T₃ := (exists_unique_sumRay (unitOr h₀) (spliceOr h r r')).choose

theorem sumRay_glueOr (h : SpliceCpt R R' T₁ T₂ T₃ T₀) (h₀ : IsIso T₀) (r : Or T₁) (r' : Or T₂) : sumRay (glueOr h h₀ r r') (unitOr h₀) = spliceOr h r r' := (exists_unique_sumRay (unitOr h₀) (spliceOr h r r')).choose_spec.1

theorem glueOr_eq_of (h : SpliceCpt R R' T₁ T₂ T₃ T₀) (h₀ : IsIso T₀) {r : Or T₁} {r' : Or T₂} {q : Or T₃} (e : sumRay q (unitOr h₀) = spliceOr h r r') : glueOr h h₀ r r' = q := ((exists_unique_sumRay (unitOr h₀) (spliceOr h r r')).choose_spec.2 q e).symm

theorem glueOr_sgn_left (h : SpliceCpt R R' T₁ T₂ T₃ T₀) (h₀ : IsIso T₀) (n : ℕ) (r : Or T₁) (r' : Or T₂) : glueOr h h₀ (sgn n r) r' = sgn n (glueOr h h₀ r r') := by
  refine glueOr_eq_of h h₀ ?_
  rw [sumRay_sgn_left, sumRay_glueOr, spliceOr, spliceOr, sumRay_sgn_left, glue_sgn, sgn_sgn, sgn_sgn, add_comm]

theorem glueOr_sgn_right (h : SpliceCpt R R' T₁ T₂ T₃ T₀) (h₀ : IsIso T₀) (n : ℕ) (r : Or T₁) (r' : Or T₂) : glueOr h h₀ r (sgn n r') = sgn n (glueOr h h₀ r r') := by
  refine glueOr_eq_of h h₀ ?_
  rw [sumRay_sgn_left, sumRay_glueOr, spliceOr, spliceOr, sumRay_sgn_right, glue_sgn, sgn_sgn, sgn_sgn, add_comm]

/-- For a fixed orientation of `T₂` the gluing is a bijection between the orientations of `T₁` and `T₃`. -/
theorem glueOr_bijective_left (h : SpliceCpt R R' T₁ T₂ T₃ T₀) (h₀ : IsIso T₀) (r' : Or T₂) : Function.Bijective fun r => glueOr h h₀ r r' := by
  refine ⟨fun r s e => ?_, fun q => ?_⟩
  · rcases eq_or_eq_sgn s r with e' | e'
    · exact e'
    · have e2 : glueOr h h₀ r r' = glueOr h h₀ s r' := e
      rw [e', glueOr_sgn_left] at e2
      exact absurd e2 (sgn_one_ne _)
  · have r₁ : Or T₁ := rayOfNeZero ℝ _ (stdVec_ne_zero T₁)
    rcases eq_or_eq_sgn (glueOr h h₀ r₁ r') q with e | e
    · exact ⟨r₁, e.symm⟩
    · exact ⟨sgn 1 r₁, (glueOr_sgn_left h h₀ 1 r₁ r').trans e.symm⟩

end SFT.Orientation
