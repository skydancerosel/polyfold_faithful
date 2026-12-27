import SFT.Orientation.SurfaceGlue
import SFT.Orientation.EndUnion
import SFT.Orientation.CutChange

/-!
# The exchange at a free end and the gluing at the interface

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (coherent orientations and the gluing at the punctures between two levels); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

A total gluing map `A : E ≅ G × G₀` takes the operator `T` on the surfaces with long necks to `S ⊕ S₀`, `S` the operator on the glued surface and `S₀` an isomorphism. At a free end of the surface there is an exchange of the asymptotic loops, `T ⊕ U → T' ⊕ Z`. Its cut-off functions are constant on the necks, so on `G × G₀` it is an exchange `S ⊕ U → S' ⊕ Z`, and the identity on `G₀`.

* **`spliceOr_totGlueOr`**: the exchange at a free end commutes with the total gluing, without a sign.
* **`EndExchange.Glued.tot`**: the total gluing takes the orientation of `T_s` for an order of the free ends to the one of `S_s` for the same order.
* `MatchSplice`: the exchange at a free end of one of two floors, on the matched pairs.
* **`spliceOr_stackMatchOr_lower`**, **`spliceOr_stackMatchOr_upper`**: the exchange at a free end of the lower floor `T₁` commutes with the matching; at a free end of the upper floor there is the sign `(-1)^{ind T₁ (ind U + ind Z)}`.
* **`spliceOr_stackSurfOr_lower`**, **`spliceOr_stackSurfOr_upper`**: the same for the glued orientation on the surface.
* `spliceCpt_match_lower`, `spliceCpt_match_upper`: the operators on the matched pairs agree with this exchange up to compact operators.
* `exists_matchSplice`: the exchange on the matched pairs exists for each exchange on the decaying sections of one floor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module Polyfold Topology SFT.Fredholm

noncomputable section

namespace SFT.Orientation

/-! ## 1. The associativity of the sum, for `glue` -/

section Assoc

variable {E F E' F' E'' F'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [CompleteSpace E''] [NormedAddCommGroup F''] [NormedSpace ℝ F''] [CompleteSpace F'']

theorem glue_assoc (T : FredholmOp E F) (S : FredholmOp E' F') (R : FredholmOp E'' F'') (r : Or T) (r' : Or S) (r'' : Or R) : glue (near_assoc T S R) (sumRay (sumRay r r') r'') = sumRay r (sumRay r' r'') :=
  (glue_eq_conjOr _ (fun _ => rfl) _).trans (sumRay_assoc (fun _ => rfl) r r' r'')

theorem glue_assoc_symm (T : FredholmOp E F) (S : FredholmOp E' F') (R : FredholmOp E'' F'') (r : Or T) (r' : Or S) (r'' : Or R) : glue (near_assoc T S R).symm (sumRay r (sumRay r' r'')) = sumRay (sumRay r r') r'' := by
  rw [← glue_assoc, glue_symm_glue]

variable {X₁ X₂ X₃ X₀ Y₁ Y₂ Y₃ Y₀ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃] [CompleteSpace X₀] [CompleteSpace Y₁] [CompleteSpace Y₂] [CompleteSpace Y₃] [CompleteSpace Y₀]
  {R : Splice X₁ X₂ X₃ X₀} {R' : Splice Y₁ Y₂ Y₃ Y₀} {T₁ : FredholmOp X₁ Y₁} {T₂ : FredholmOp X₂ Y₂} {T₃ : FredholmOp X₃ Y₃} {T₀ : FredholmOp X₀ Y₀}

theorem glue_near_of_spliceOr (h : SpliceCpt R R' T₁ T₂ T₃ T₀) {r : Or T₁} {a : Or T₂} {q : Or (prodOp T₃ T₀)} (e : spliceOr h r a = q) : glue h.near (sumRay r a) = sgn (par T₂) q := by
  rw [← e, spliceOr, sgn_sgn, sgn_of_even (Even.add_self _)]

end Assoc

/-! ## 2. The total gluing -/

section Tot

variable {E F G H G₀ H₀ P Q R W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {A : E ≃L[ℝ] (G × G₀)} {Γ : F ≃L[ℝ] (H × H₀)} {T T' : FredholmOp E F} {S S' : FredholmOp G H} {S₀ : FredholmOp G₀ H₀} {U : FredholmOp P R} {Z : FredholmOp Q W}
  {B : Splice E P E Q} {B' : Splice F R F W} {C : Splice G P G Q} {C' : Splice H R H W}

/-- The orientation is recovered from the glued one. -/
theorem glue_symm_totGlueOr (h : Near A Γ T (prodOp S S₀)) (h₀ : IsIso S₀) (r : Or T) : glue h.symm (sumRay (totGlueOr h h₀ r) (unitOr h₀)) = r := by
  rw [sumRay_totGlueOr, glue_symm_glue]

/-- **The exchange at a free end commutes with the total gluing.** `B` exchanges `T ⊕ U → T' ⊕ Z` before the gluing, `C` exchanges `S ⊕ U → S' ⊕ Z` after it; on `E ≅ G × G₀` the maps `B` are the maps `C` on `G` and the identity on `G₀`. There is no sign, because `S₀` is an isomorphism. -/
theorem spliceOr_totGlueOr (hB : UnionSplice A.symm C B) (hB' : UnionSplice Γ.symm C' B') (h : Near A Γ T (prodOp S S₀)) (h' : Near A Γ T' (prodOp S' S₀)) (h₀ : IsIso S₀) (k : SpliceCpt B B' T U T' Z) (k' : SpliceCpt C C' S U S' Z)
    {r : Or T} {r' : Or T'} {u : Or U} {z : Or Z} (e : spliceOr k r u = sumRay r' z) : spliceOr k' (totGlueOr h h₀ r) u = sumRay (totGlueOr h' h₀ r') z := by
  obtain ⟨q, hq, -⟩ := exists_unique_sumRay z (spliceOr k' (totGlueOr h h₀ r) u)
  have key := spliceOr_union hB hB' k' k h.symm h'.symm (q := unitOr h₀) hq.symm
  rw [glue_symm_totGlueOr, e, h₀.par, sgn_of_even (by simp)] at key
  have e1 : r' = glue h'.symm (sumRay q (unitOr h₀)) := sumRay_left_cancel key
  have e2 : totGlueOr h' h₀ r' = q := totGlueOr_eq_of h' h₀ (glue_injective h'.symm (by rw [glue_symm_glue, ← e1]))
  rw [← hq, e2]

end Tot

/-! ## 3. All free ends -/

namespace EndExchange

variable {ι : Type*} [DecidableEq ι] {E F G H G₀ H₀ : Type*} {P R : ι → Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
  [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)]

/-- **`D'` is obtained from `D` by the total gluing `A`, `Γ`** at places away from the ends of `D`: the ends are the same, `A`, `Γ` take `T_s` to `T'_s ⊕ S₀` up to compact operators, and the cut-off maps are the identity on `G₀`. -/
structure IsTotal (D : EndExchange ι E F P R) (D' : EndExchange ι G H P R) (S₀ : FredholmOp G₀ H₀) (A : E ≃L[ℝ] (G × G₀)) (Γ : F ≃L[ℝ] (H × H₀)) : Prop where
  T : ∀ s, Near A Γ (D.T s) (prodOp (D'.T s) S₀)
  U : ∀ i, D.U i = D'.U i
  Z : ∀ i, D.Z i = D'.Z i
  A : ∀ i, UnionSplice A.symm (D'.A i) (D.A i)
  A' : ∀ i, UnionSplice Γ.symm (D'.A' i) (D.A' i)

variable {D : EndExchange ι E F P R} {D' : EndExchange ι G H P R} {S₀ : FredholmOp G₀ H₀} {A : E ≃L[ℝ] (G × G₀)} {Γ : F ≃L[ℝ] (H × H₀)}

/-- The orientations from which one starts, after the total gluing. -/
def IsTotal.start (h : IsTotal D D' S₀ A Γ) (h₀ : IsIso S₀) (𝔬 : D.Start) : D'.Start := ⟨totGlueOr (h.T ∅) h₀ 𝔬.c, fun i => h.U i ▸ 𝔬.u i, fun i => h.Z i ▸ 𝔬.z i⟩

theorem spliceOr_cast {X Y P Q R W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {B : Splice X P X Q} {B' : Splice Y R Y W} {T T' : FredholmOp X Y} {U U' : FredholmOp P R} {Z Z' : FredholmOp Q W} (hU : U = U') (hZ : Z = Z')
    (k : SpliceCpt B B' T U T' Z) {r : Or T} {r' : Or T'} {u : Or U} {z : Or Z} (e : spliceOr k r u = sumRay r' z) : spliceOr (hU ▸ hZ ▸ k : SpliceCpt B B' T U' T' Z') r (hU ▸ u) = sumRay r' (hZ ▸ z) := by
  subst hU hZ; exact e

/-- **The orientations for an order of the free ends and the total gluing**: the glued operator with the given loops at the ends has the orientation which is obtained from the glued operator with the loops `0`, for the same order of the ends. -/
theorem Glued.tot (h : IsTotal D D' S₀ A Γ) (h₀ : IsIso S₀) {𝔬 : D.Start} {l : List ι} : ∀ {s : Finset ι} {r : Or (D.T s)}, Glued 𝔬 l s r → Glued (h.start h₀ 𝔬) l s (totGlueOr (h.T s) h₀ r) := by
  induction l with
  | nil => rintro s r ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | cons i l ih =>
    rintro s r ⟨s₀, hi, e, r', h1, h2⟩
    exact ⟨s₀, hi, e, _, ih h1, spliceOr_totGlueOr (h.A i) (h.A' i) (h.T s₀) (h.T s) h₀ _ (D'.cpt s₀ s i hi e) (spliceOr_cast (h.U i) (h.Z i) (D.cpt s₀ s i hi e) h2)⟩

end EndExchange

/-! ## 4. The matching of two floors -/

section Match

variable {X₁ X₂ Y₁ Y₂ K P Q R W : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- **The exchange at a free end of one floor, on the matched pairs.** `A` are the cut-off maps on the sections `(x, b)` of the floor, `b` the constants at the interface; they do not change `b`. `M` are the maps on the space `X` of the matched pairs, which is identified by `J : (X₁ × V) × K ≅ X` with the sections `x` of the floor, those of the other floor and the common constants. -/
structure MatchSplice {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X] (J : ((X₁ × V) × K) ≃L[ℝ] X) (A : Splice (X₁ × K) P (X₁ × K) Q) (M : Splice X P X Q) : Prop where
  c : ∀ x v b, M.c₁₃ (J ((x, v), b)) = J (((A.c₁₃ (x, b)).1, v), b)
  s : ∀ p, M.s₂₃ p = J (((A.s₂₃ p).1, 0), 0)
  s' : ∀ x v b, M.s₁₀ (J ((x, v), b)) = A.s₁₀ (x, b)
  c' : ∀ p, M.c₂₀ p = A.c₂₀ p
  c_b : ∀ v, (A.c₁₃ v).2 = v.2
  s_b : ∀ p, (A.s₂₃ p).2 = 0

/-- The cut-off maps on `X₁`, extended by the identity on `V`. -/
def spliceR (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : Splice X₁ P X₂ Q) : Splice (X₁ × V) P (X₂ × V) Q where
  c₁₃ := A.c₁₃.prodMap (.id ℝ V)
  s₂₃ := A.s₂₃.prod 0
  s₁₀ := A.s₁₀.comp (.fst ℝ X₁ V)
  c₂₀ := A.c₂₀
  c₃₁ := A.c₃₁.prodMap (.id ℝ V)
  s₀₁ := A.s₀₁.prod 0
  s₃₂ := A.s₃₂.comp (.fst ℝ X₂ V)
  c₀₂ := A.c₀₂
  one₁ x := Prod.ext (A.one₁ x.1) (add_zero x.2)
  one₂ := A.one₂
  one₃ z := Prod.ext (A.one₃ z.1) (add_zero z.2)
  one₀ := A.one₀
  comm₂₁ y := Prod.ext (A.comm₂₁ y) rfl
  comm₁₂ x := A.comm₁₂ x.1
  comm₀₃ w := Prod.ext (A.comm₀₃ w) rfl
  comm₃₀ z := A.comm₃₀ z.1

/-- **The exchange on the matched pairs exists**: `A` acts on the decaying sections of one floor. -/
theorem exists_matchSplice (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : Splice X₁ P X₁ Q) : MatchSplice (ContinuousLinearEquiv.refl ℝ ((X₁ × V) × K)) (spliceR K A) (spliceR K (spliceR V A)) :=
  ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

variable (X₁ X₂ K) in
/-- `((x₂, x₁), b) ↦ ((x₁, x₂), b)`. -/
def swapK : ((X₂ × X₁) × K) ≃L[ℝ] ((X₁ × X₂) × K) := (ContinuousLinearEquiv.prodComm ℝ X₂ X₁).prodCongr (ContinuousLinearEquiv.refl ℝ K)

variable {T₁ T₁' : FredholmOp (X₁ × K) Y₁} {T₂ T₂' : FredholmOp (X₂ × K) Y₂} {U : FredholmOp P R} {Z : FredholmOp Q W}
  {M : Splice ((X₁ × X₂) × K) P ((X₁ × X₂) × K) Q} {M' : Splice (Y₁ × Y₂) R (Y₁ × Y₂) W}

/-- The operators on the matched pairs agree with the exchange at an end of the lower floor. -/
theorem spliceCpt_match_lower {A : Splice (X₁ × K) P (X₁ × K) Q} {A' : Splice Y₁ R Y₁ W} (hM : MatchSplice (ContinuousLinearEquiv.refl ℝ ((X₁ × X₂) × K)) A M) (hM' : UnionSplice (ContinuousLinearEquiv.refl ℝ (Y₁ × Y₂)) A' M') (h : SpliceCpt A A' T₁ U T₁' Z) : SpliceCpt M M' (matchOp T₁ T₂) U (matchOp T₁' T₂) Z where
  k₁₃ := by
    refine cast (congrArg IsCompactOperator (funext fun ⟨⟨x₁, x₂⟩, b⟩ => ?_)) ((h.k₁₃.comp_clm (((ContinuousLinearMap.fst ℝ X₁ X₂).comp (.fst ℝ (X₁ × X₂) K)).prod (.snd ℝ (X₁ × X₂) K))).clm_comp (ContinuousLinearMap.inl ℝ Y₁ Y₂))
    change ((T₁'.1 (A.c₁₃ (x₁, b)) - A'.c₁₃ (T₁.1 (x₁, b)), 0) : Y₁ × Y₂) = (matchOp T₁' T₂).1 (M.c₁₃ ((x₁, x₂), b)) - M'.c₁₃ (T₁.1 (x₁, b), T₂.1 (x₂, b))
    have e1 : ((A.c₁₃ (x₁, b)).1, b) = A.c₁₃ (x₁, b) := Prod.ext rfl (hM.c_b (x₁, b)).symm
    rw [show M.c₁₃ ((x₁, x₂), b) = (((A.c₁₃ (x₁, b)).1, x₂), b) from hM.c _ _ _, show M'.c₁₃ (T₁.1 (x₁, b), T₂.1 (x₂, b)) = (A'.c₁₃ (T₁.1 (x₁, b)), T₂.1 (x₂, b)) from hM'.c _ _]
    exact Prod.ext (congrArg (fun w => T₁'.1 w - _) e1.symm) (sub_self (T₂.1 (x₂, b))).symm
  k₂₃ := by
    refine cast (congrArg IsCompactOperator (funext fun p => ?_)) (h.k₂₃.clm_comp (ContinuousLinearMap.inl ℝ Y₁ Y₂))
    change ((T₁'.1 (A.s₂₃ p) - A'.s₂₃ (U.1 p), 0) : Y₁ × Y₂) = (matchOp T₁' T₂).1 (M.s₂₃ p) - M'.s₂₃ (U.1 p)
    have e1 : ((A.s₂₃ p).1, 0) = A.s₂₃ p := Prod.ext rfl (hM.s_b _).symm
    rw [show M.s₂₃ p = (((A.s₂₃ p).1, 0), 0) from hM.s _, show M'.s₂₃ (U.1 p) = (A'.s₂₃ (U.1 p), 0) from hM'.s _]
    exact Prod.ext (congrArg (fun w => T₁'.1 w - _) e1.symm) (((congrArg (· - (0 : Y₂)) (map_zero T₂.1)).trans (sub_zero 0)).symm)
  k₁₀ := by
    refine cast (congrArg IsCompactOperator (funext fun ⟨⟨x₁, x₂⟩, b⟩ => ?_)) (h.k₁₀.comp_clm (((ContinuousLinearMap.fst ℝ X₁ X₂).comp (.fst ℝ (X₁ × X₂) K)).prod (.snd ℝ (X₁ × X₂) K)))
    change Z.1 (A.s₁₀ (x₁, b)) - A'.s₁₀ (T₁.1 (x₁, b)) = Z.1 (M.s₁₀ ((x₁, x₂), b)) - M'.s₁₀ (T₁.1 (x₁, b), T₂.1 (x₂, b))
    rw [show M.s₁₀ ((x₁, x₂), b) = A.s₁₀ (x₁, b) from hM.s' _ _ _, show M'.s₁₀ (T₁.1 (x₁, b), T₂.1 (x₂, b)) = A'.s₁₀ (T₁.1 (x₁, b)) from hM'.s' _ _]
  k₂₀ := by
    refine cast (congrArg IsCompactOperator (funext fun p => ?_)) h.k₂₀
    change Z.1 (A.c₂₀ p) - A'.c₂₀ (U.1 p) = Z.1 (M.c₂₀ p) - M'.c₂₀ (U.1 p)
    rw [hM.c', hM'.c']

/-- The operators on the matched pairs agree with the exchange at an end of the upper floor. -/
theorem spliceCpt_match_upper {A : Splice (X₂ × K) P (X₂ × K) Q} {A' : Splice Y₂ R Y₂ W} (hM : MatchSplice (swapK X₁ X₂ K) A M) (hM' : UnionSplice (ContinuousLinearEquiv.prodComm ℝ Y₂ Y₁) A' M') (h : SpliceCpt A A' T₂ U T₂' Z) : SpliceCpt M M' (matchOp T₁ T₂) U (matchOp T₁ T₂') Z where
  k₁₃ := by
    refine cast (congrArg IsCompactOperator (funext fun ⟨⟨x₁, x₂⟩, b⟩ => ?_)) ((h.k₁₃.comp_clm (((ContinuousLinearMap.snd ℝ X₁ X₂).comp (.fst ℝ (X₁ × X₂) K)).prod (.snd ℝ (X₁ × X₂) K))).clm_comp (ContinuousLinearMap.inr ℝ Y₁ Y₂))
    change ((0, T₂'.1 (A.c₁₃ (x₂, b)) - A'.c₁₃ (T₂.1 (x₂, b))) : Y₁ × Y₂) = (matchOp T₁ T₂').1 (M.c₁₃ ((x₁, x₂), b)) - M'.c₁₃ (T₁.1 (x₁, b), T₂.1 (x₂, b))
    have e1 : ((A.c₁₃ (x₂, b)).1, b) = A.c₁₃ (x₂, b) := Prod.ext rfl (hM.c_b (x₂, b)).symm
    rw [show M.c₁₃ ((x₁, x₂), b) = ((x₁, (A.c₁₃ (x₂, b)).1), b) from hM.c _ _ _, show M'.c₁₃ (T₁.1 (x₁, b), T₂.1 (x₂, b)) = (T₁.1 (x₁, b), A'.c₁₃ (T₂.1 (x₂, b))) from hM'.c _ _]
    exact Prod.ext (sub_self (T₁.1 (x₁, b))).symm (congrArg (fun w => T₂'.1 w - _) e1.symm)
  k₂₃ := by
    refine cast (congrArg IsCompactOperator (funext fun p => ?_)) (h.k₂₃.clm_comp (ContinuousLinearMap.inr ℝ Y₁ Y₂))
    change ((0, T₂'.1 (A.s₂₃ p) - A'.s₂₃ (U.1 p)) : Y₁ × Y₂) = (matchOp T₁ T₂').1 (M.s₂₃ p) - M'.s₂₃ (U.1 p)
    have e1 : ((A.s₂₃ p).1, 0) = A.s₂₃ p := Prod.ext rfl (hM.s_b _).symm
    rw [show M.s₂₃ p = ((0, (A.s₂₃ p).1), 0) from hM.s _, show M'.s₂₃ (U.1 p) = (0, A'.s₂₃ (U.1 p)) from hM'.s _]
    exact Prod.ext (((congrArg (· - (0 : Y₁)) (map_zero T₁.1)).trans (sub_zero 0)).symm) (congrArg (fun w => T₂'.1 w - _) e1.symm)
  k₁₀ := by
    refine cast (congrArg IsCompactOperator (funext fun ⟨⟨x₁, x₂⟩, b⟩ => ?_)) (h.k₁₀.comp_clm (((ContinuousLinearMap.snd ℝ X₁ X₂).comp (.fst ℝ (X₁ × X₂) K)).prod (.snd ℝ (X₁ × X₂) K)))
    change Z.1 (A.s₁₀ (x₂, b)) - A'.s₁₀ (T₂.1 (x₂, b)) = Z.1 (M.s₁₀ ((x₁, x₂), b)) - M'.s₁₀ (T₁.1 (x₁, b), T₂.1 (x₂, b))
    rw [show M.s₁₀ ((x₁, x₂), b) = A.s₁₀ (x₂, b) from hM.s' _ _ _, show M'.s₁₀ (T₁.1 (x₁, b), T₂.1 (x₂, b)) = A'.s₁₀ (T₂.1 (x₂, b)) from hM'.s' _ _]
  k₂₀ := by
    refine cast (congrArg IsCompactOperator (funext fun p => ?_)) h.k₂₀
    change Z.1 (A.c₂₀ p) - A'.c₂₀ (U.1 p) = Z.1 (M.c₂₀ p) - M'.c₂₀ (U.1 p)
    rw [hM.c', hM'.c']

/-- **The exchange at a free end of the lower floor** commutes with the matching. -/
theorem spliceOr_stackMatchOr_lower {A : Splice (X₁ × K) P (X₁ × K) Q} {A' : Splice Y₁ R Y₁ W} (hM : MatchSplice (ContinuousLinearEquiv.refl ℝ ((X₁ × X₂) × K)) A M) (hM' : UnionSplice (ContinuousLinearEquiv.refl ℝ (Y₁ × Y₂)) A' M')
    (h : SpliceCpt A A' T₁ U T₁' Z) (k : SpliceCpt M M' (matchOp T₁ T₂) U (matchOp T₁' T₂) Z) (κ : Or (zK K)) (o_u : Or T₂) {o_v : Or T₁} {o_v' : Or T₁'} {u : Or U} {z : Or Z} (e : spliceOr h o_v u = sumRay o_v' z) :
    spliceOr k (stackMatchOr κ o_u o_v) u = sumRay (stackMatchOr κ o_u o_v') z := by
  have a1 := (near_stackDiff T₁ T₂ 0).sum (near_id U)
  have a2 := a1.trans (near_assoc (zK K) (matchOp T₁ T₂) U)
  have a3 := (near_id (zK K)).sum k.near
  have a4 := a2.trans a3
  have b1 := (near_id T₂).sum h.near
  have b2 := (near_assoc T₂ T₁ U).trans b1
  have b3 := b2.trans (near_assoc T₂ T₁' Z).symm
  have b4 := (near_stackDiff T₁' T₂ 0).sum (near_id Z)
  have b5 := b3.trans b4
  have b6 := b5.trans (near_assoc (zK K) (matchOp T₁' T₂) Z)
  have key : glue a4 (sumRay (sumRay o_u o_v) u) = glue b6 (sumRay (sumRay o_u o_v) u) := by
    refine glue_congr _ _ (fun ⟨⟨⟨x₂, b₂⟩, ⟨x₁, b₁⟩⟩, p⟩ => ?_) (fun ⟨⟨y₂, y₁⟩, q⟩ => ?_) _
    · have e1 : A.c₁₃ (x₁, b₁) - A.s₂₃ p = ((A.c₁₃ (x₁, b₁)).1 - (A.s₂₃ p).1, b₁) := Prod.ext rfl (by rw [Prod.snd_sub, hM.c_b, hM.s_b, sub_zero])
      have l1 : stackDiffE X₁ X₂ K 0 ((x₂, b₂), (x₁, b₁)) = (b₂ - b₁, ((x₁, x₂), b₁)) := by rw [stackDiffE_apply, zero_smul, add_zero]
      have r1 : stackDiffE X₁ X₂ K 0 ((x₂, b₂), A.c₁₃ (x₁, b₁) - A.s₂₃ p) = (b₂ - b₁, (((A.c₁₃ (x₁, b₁)).1 - (A.s₂₃ p).1, x₂), b₁)) := by rw [e1, stackDiffE_apply, zero_smul, add_zero]
      change ((stackDiffE X₁ X₂ K 0 ((x₂, b₂), (x₁, b₁))).1, M.equiv ((stackDiffE X₁ X₂ K 0 ((x₂, b₂), (x₁, b₁))).2, p)) =
        ((stackDiffE X₁ X₂ K 0 ((x₂, b₂), A.c₁₃ (x₁, b₁) - A.s₂₃ p)).1, ((stackDiffE X₁ X₂ K 0 ((x₂, b₂), A.c₁₃ (x₁, b₁) - A.s₂₃ p)).2, A.s₁₀ (x₁, b₁) + A.c₂₀ p))
      rw [l1, r1]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · change M.c₁₃ ((x₁, x₂), b₁) - M.s₂₃ p = _
        rw [show M.c₁₃ ((x₁, x₂), b₁) = (((A.c₁₃ (x₁, b₁)).1, x₂), b₁) from hM.c x₁ x₂ b₁, show M.s₂₃ p = (((A.s₂₃ p).1, 0), 0) from hM.s p, Prod.mk_sub_mk, Prod.mk_sub_mk, sub_zero, sub_zero]
      · change M.s₁₀ ((x₁, x₂), b₁) + M.c₂₀ p = _
        rw [show M.s₁₀ ((x₁, x₂), b₁) = A.s₁₀ (x₁, b₁) from hM.s' x₁ x₂ b₁, hM.c']
    · exact Prod.ext rfl (hM'.equiv y₁ y₂ q)
  have e' := glue_near_of_spliceOr h e
  have L : glue a4 (sumRay (sumRay o_u o_v) u) = sumRay κ (glue k.near (sumRay (stackMatchOr κ o_u o_v) u)) := by
    rw [← glue_glue a2 a3 a4, ← glue_glue a1 (near_assoc (zK K) (matchOp T₁ T₂) U) a2, glue_sum (near_stackDiff T₁ T₂ 0) (near_id U) a1, glue_refl, ← stackMatchOr_spec κ, glue_assoc, glue_sum (near_id (zK K)) k.near a3, glue_refl]
  have R : glue b6 (sumRay (sumRay o_u o_v) u) = sumRay κ (sgn (par U) (sumRay (stackMatchOr κ o_u o_v') z)) := by
    rw [← glue_glue b5 (near_assoc (zK K) (matchOp T₁' T₂) Z) b6, ← glue_glue b3 b4 b5, ← glue_glue b2 (near_assoc T₂ T₁' Z).symm b3, ← glue_glue (near_assoc T₂ T₁ U) b1 b2, glue_assoc, glue_sum (near_id T₂) h.near b1, glue_refl, e',
      sumRay_sgn_right, glue_sgn, glue_assoc_symm, glue_sgn, glue_sgn, glue_sum (near_stackDiff T₁' T₂ 0) (near_id Z) b4, glue_refl, ← stackMatchOr_spec κ, glue_assoc, sumRay_sgn_right]
  rw [L, R] at key
  rw [spliceOr, (exists_unique_sumRay_right κ _).unique key rfl, sgn_sgn, sgn_of_even (Even.add_self _)]

/-- **The exchange at a free end of the upper floor** commutes with the matching up to the sign `(-1)^{ind T₁ (ind U + ind Z)}`: the end stands behind the lower floor. -/
theorem spliceOr_stackMatchOr_upper {A : Splice (X₂ × K) P (X₂ × K) Q} {A' : Splice Y₂ R Y₂ W} (hM : MatchSplice (swapK X₁ X₂ K) A M) (hM' : UnionSplice (ContinuousLinearEquiv.prodComm ℝ Y₂ Y₁) A' M')
    (h : SpliceCpt A A' T₂ U T₂' Z) (k : SpliceCpt M M' (matchOp T₁ T₂) U (matchOp T₁ T₂') Z) (κ : Or (zK K)) (o_v : Or T₁) {o_u : Or T₂} {o_u' : Or T₂'} {u : Or U} {z : Or Z} (e : spliceOr h o_u u = sumRay o_u' z) :
    spliceOr k (stackMatchOr κ o_u o_v) u = sgn (par T₁ * (par U + par Z)) (sumRay (stackMatchOr κ o_u' o_v) z) := by
  have a1 := (near_stackDiff T₁ T₂ 1).sum (near_id U)
  have a2 := a1.trans (near_assoc (zK K) (matchOp T₁ T₂) U)
  have a3 := (near_id (zK K)).sum k.near
  have a4 := a2.trans a3
  have b1 := h.near.sum (near_id T₁)
  have b2 := (near_perm T₂ T₁ U).trans b1
  have b3 := b2.trans (near_perm T₂' Z T₁)
  have b4 := (near_stackDiff T₁ T₂' 1).sum (near_id Z)
  have b5 := b3.trans b4
  have b6 := b5.trans (near_assoc (zK K) (matchOp T₁ T₂') Z)
  have key : glue a4 (sumRay (sumRay o_u o_v) u) = glue b6 (sumRay (sumRay o_u o_v) u) := by
    refine glue_congr _ _ (fun ⟨⟨⟨x₂, b₂⟩, ⟨x₁, b₁⟩⟩, p⟩ => ?_) (fun ⟨⟨y₂, y₁⟩, q⟩ => ?_) _
    · have e1 : A.c₁₃ (x₂, b₂) - A.s₂₃ p = ((A.c₁₃ (x₂, b₂)).1 - (A.s₂₃ p).1, b₂) := Prod.ext rfl (by rw [Prod.snd_sub, hM.c_b, hM.s_b, sub_zero])
      have l1 : stackDiffE X₁ X₂ K 1 ((x₂, b₂), (x₁, b₁)) = (b₂ - b₁, ((x₁, x₂), b₂)) := by rw [stackDiffE_apply, one_smul, add_sub_cancel]
      have r1 : stackDiffE X₁ X₂ K 1 (A.c₁₃ (x₂, b₂) - A.s₂₃ p, (x₁, b₁)) = (b₂ - b₁, ((x₁, (A.c₁₃ (x₂, b₂)).1 - (A.s₂₃ p).1), b₂)) := by rw [e1, stackDiffE_apply, one_smul, add_sub_cancel]
      change ((stackDiffE X₁ X₂ K 1 ((x₂, b₂), (x₁, b₁))).1, M.equiv ((stackDiffE X₁ X₂ K 1 ((x₂, b₂), (x₁, b₁))).2, p)) =
        ((stackDiffE X₁ X₂ K 1 (A.c₁₃ (x₂, b₂) - A.s₂₃ p, (x₁, b₁))).1, ((stackDiffE X₁ X₂ K 1 (A.c₁₃ (x₂, b₂) - A.s₂₃ p, (x₁, b₁))).2, A.s₁₀ (x₂, b₂) + A.c₂₀ p))
      rw [l1, r1]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · change M.c₁₃ ((x₁, x₂), b₂) - M.s₂₃ p = _
        rw [show M.c₁₃ ((x₁, x₂), b₂) = ((x₁, (A.c₁₃ (x₂, b₂)).1), b₂) from hM.c x₂ x₁ b₂, show M.s₂₃ p = ((0, (A.s₂₃ p).1), 0) from hM.s p, Prod.mk_sub_mk, Prod.mk_sub_mk, sub_zero, sub_zero]
      · change M.s₁₀ ((x₁, x₂), b₂) + M.c₂₀ p = _
        rw [show M.s₁₀ ((x₁, x₂), b₂) = A.s₁₀ (x₂, b₂) from hM.s' x₂ x₁ b₂, hM.c']
    · exact Prod.ext rfl (hM'.equiv y₂ y₁ q)
  have e' := glue_near_of_spliceOr h e
  have L : glue a4 (sumRay (sumRay o_u o_v) u) = sumRay κ (glue k.near (sumRay (stackMatchOr κ o_u o_v) u)) := by
    rw [← glue_glue a2 a3 a4, ← glue_glue a1 (near_assoc (zK K) (matchOp T₁ T₂) U) a2, glue_sum (near_stackDiff T₁ T₂ 1) (near_id U) a1, glue_refl, ← stackMatchOr_spec κ, glue_assoc, glue_sum (near_id (zK K)) k.near a3, glue_refl]
  have R : glue b6 (sumRay (sumRay o_u o_v) u) = sumRay κ (sgn (par T₁ * par U + (par U + par Z * par T₁)) (sumRay (stackMatchOr κ o_u' o_v) z)) := by
    rw [← glue_glue b5 (near_assoc (zK K) (matchOp T₁ T₂') Z) b6, ← glue_glue b3 b4 b5, ← glue_glue b2 (near_perm T₂' Z T₁) b3, ← glue_glue (near_perm T₂ T₁ U) b1 b2, glue_perm, glue_sgn, glue_sum h.near (near_id T₁) b1, glue_refl, e']
    simp only [sumRay_sgn_left, glue_sgn]
    rw [glue_perm]
    simp only [glue_sgn]
    rw [glue_sum (near_stackDiff T₁ T₂' 1) (near_id Z) b4, glue_refl, ← stackMatchOr_spec κ, glue_assoc, sumRay_sgn_right, sgn_sgn, sgn_sgn]
    exact sgn_congr ⟨par T₁ * par U + (par U + par Z * par T₁), by ring⟩ _
  rw [L, R] at key
  rw [spliceOr, (exists_unique_sumRay_right κ _).unique key rfl, sgn_sgn]
  exact sgn_congr ⟨par U + par T₁ * par U + par Z * par T₁, by ring⟩ _

/-! ## 5. The glued orientation on the surface -/

variable {G H G₀ H₀ : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
  {B : ((X₁ × X₂) × K) ≃L[ℝ] (G × G₀)} {Γ : (Y₁ × Y₂) ≃L[ℝ] (H × H₀)} {S S' : FredholmOp G H} {S₀ : FredholmOp G₀ H₀} {C : Splice G P G Q} {C' : Splice H R H W}

/-- **The exchange at a free end of the lower floor and the glued orientation**: they commute. -/
theorem spliceOr_stackSurfOr_lower {A : Splice (X₁ × K) P (X₁ × K) Q} {A' : Splice Y₁ R Y₁ W} (hM : MatchSplice (ContinuousLinearEquiv.refl ℝ ((X₁ × X₂) × K)) A M) (hM' : UnionSplice (ContinuousLinearEquiv.refl ℝ (Y₁ × Y₂)) A' M')
    (hC : UnionSplice B.symm C M) (hC' : UnionSplice Γ.symm C' M') (n : Near B Γ (matchOp T₁ T₂) (prodOp S S₀)) (n' : Near B Γ (matchOp T₁' T₂) (prodOp S' S₀)) (h₀ : IsIso S₀)
    (h : SpliceCpt A A' T₁ U T₁' Z) (k : SpliceCpt M M' (matchOp T₁ T₂) U (matchOp T₁' T₂) Z) (k' : SpliceCpt C C' S U S' Z) (κ : Or (zK K)) (o_u : Or T₂) {o_v : Or T₁} {o_v' : Or T₁'} {u : Or U} {z : Or Z} (e : spliceOr h o_v u = sumRay o_v' z) :
    spliceOr k' (stackSurfOr n h₀ κ o_u o_v) u = sumRay (stackSurfOr n' h₀ κ o_u o_v') z :=
  spliceOr_totGlueOr hC hC' n n' h₀ k k' (spliceOr_stackMatchOr_lower hM hM' h k κ o_u e)

/-- **The exchange at a free end of the upper floor and the glued orientation**: they commute up to the sign `(-1)^{ind T₁ (ind U + ind Z)}`. -/
theorem spliceOr_stackSurfOr_upper {A : Splice (X₂ × K) P (X₂ × K) Q} {A' : Splice Y₂ R Y₂ W} (hM : MatchSplice (swapK X₁ X₂ K) A M) (hM' : UnionSplice (ContinuousLinearEquiv.prodComm ℝ Y₂ Y₁) A' M')
    (hC : UnionSplice B.symm C M) (hC' : UnionSplice Γ.symm C' M') (n : Near B Γ (matchOp T₁ T₂) (prodOp S S₀)) (n' : Near B Γ (matchOp T₁ T₂') (prodOp S' S₀)) (h₀ : IsIso S₀)
    (h : SpliceCpt A A' T₂ U T₂' Z) (k : SpliceCpt M M' (matchOp T₁ T₂) U (matchOp T₁ T₂') Z) (k' : SpliceCpt C C' S U S' Z) (κ : Or (zK K)) (o_v : Or T₁) {o_u : Or T₂} {o_u' : Or T₂'} {u : Or U} {z : Or Z} (e : spliceOr h o_u u = sumRay o_u' z) :
    spliceOr k' (stackSurfOr n h₀ κ o_u o_v) u = sgn (par T₁ * (par U + par Z)) (sumRay (stackSurfOr n' h₀ κ o_u' o_v) z) := by
  rw [← sumRay_sgn_left]
  unfold stackSurfOr
  rw [← totGlueOr_sgn]
  exact spliceOr_totGlueOr hC hC' n n' h₀ k k' ((spliceOr_stackMatchOr_upper hM hM' h k κ o_v e).trans (sumRay_sgn_left _ _ _).symm)

end Match

end SFT.Orientation
