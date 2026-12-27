import SFT.Orientation.EndExchange

/-!
# The orientation of a disjoint union

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (coherent orientations: the orientation of a disjoint union is the product of the orientations); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

* `UnionSplice B A₁ A`: the cut-off maps `A` on `E ≅ E₁ × E₂` are the maps `A₁` on the first factor.
* `EndExchange.IsUnion D₁ D₂ D B B'`: `D` is the direct sum of `D₁` and `D₂`, with the ends of both.
* **`EndExchange.Glued.union`**: if the ends of `D₁` stand before those of `D₂`, the orientation of the sum is the sum of the orientations.
* **`EndExchange.Glued.union_perm`**: for any other order of the ends the Koszul sign enters.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module Polyfold Topology SFT.Fredholm

noncomputable section

namespace SFT.Orientation

section Step

variable {X₁ X₂ X P Q : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  {Y₁ Y₂ Y R S : Type*} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]

/-- **The cut-off maps `A` on `X ≅ X₁ × X₂` are the maps `A₁` on `X₁`**, and the identity on `X₂`. -/
structure UnionSplice (B : (X₁ × X₂) ≃L[ℝ] X) (A₁ : Splice X₁ P X₁ Q) (A : Splice X P X Q) : Prop where
  c : ∀ x y, A.c₁₃ (B (x, y)) = B (A₁.c₁₃ x, y)
  s : ∀ p, A.s₂₃ p = B (A₁.s₂₃ p, 0)
  s' : ∀ x y, A.s₁₀ (B (x, y)) = A₁.s₁₀ x
  c' : ∀ p, A.c₂₀ p = A₁.c₂₀ p

theorem UnionSplice.equiv {B : (X₁ × X₂) ≃L[ℝ] X} {A₁ : Splice X₁ P X₁ Q} {A : Splice X P X Q} (h : UnionSplice B A₁ A) (x : X₁) (y : X₂) (p : P) :
    A.equiv (B (x, y), p) = (B ((A₁.equiv (x, p)).1, y), (A₁.equiv (x, p)).2) := by
  refine Prod.ext ?_ ?_
  · change A.c₁₃ (B (x, y)) - A.s₂₃ p = B (A₁.c₁₃ x - A₁.s₂₃ p, y)
    rw [h.c, h.s, ← map_sub, Prod.mk_sub_mk, sub_zero]
  · change A.s₁₀ (B (x, y)) + A.c₂₀ p = A₁.s₁₀ x + A₁.c₂₀ p
    rw [h.s', h.c']

variable {B : (X₁ × X₂) ≃L[ℝ] X} {B' : (Y₁ × Y₂) ≃L[ℝ] Y} {A₁ : Splice X₁ P X₁ Q} {A₁' : Splice Y₁ R Y₁ S} {A : Splice X P X Q} {A' : Splice Y R Y S}
  {T T' : FredholmOp X₁ Y₁} {V : FredholmOp X₂ Y₂} {W W' : FredholmOp X Y} {U : FredholmOp P R} {Z : FredholmOp Q S}

/-- The exchange at an end of the first summand. -/
theorem spliceOr_union (hA : UnionSplice B A₁ A) (hA' : UnionSplice B' A₁' A') (h₁ : SpliceCpt A₁ A₁' T U T' Z) (h : SpliceCpt A A' W U W' Z) (n : Near B B' (prodOp T V) W) (n' : Near B B' (prodOp T' V) W')
    {r : Or T} {q : Or V} {u : Or U} {r' : Or T'} {z : Or Z} (e : spliceOr h₁ r u = sumRay r' z) :
    spliceOr h (glue n (sumRay r q)) u = sgn (par U * par V + par Z * par V) (sumRay (glue n' (sumRay r' q)) z) := by
  have m1 := n.sum (near_id U)
  have m2 := h₁.near.sum (near_id V)
  have m3 := n'.sum (near_id Z)
  have a1 := m1.trans h.near
  have b1 := (near_perm T V U).trans m2
  have b2 := b1.trans (near_perm T' Z V)
  have b3 := b2.trans m3
  have k : glue a1 (sumRay (sumRay r q) u) = glue b3 (sumRay (sumRay r q) u) := glue_congr _ _ (fun ⟨⟨x, y⟩, p⟩ => hA.equiv x y p) (fun ⟨⟨x, y⟩, p⟩ => hA'.equiv x y p) _
  have e' : glue h₁.near (sumRay r u) = sgn (par U) (sumRay r' z) := by rw [← e, spliceOr, sgn_sgn, sgn_of_even (Even.add_self _)]
  rw [← glue_glue m1 h.near a1, glue_sum n (near_id U) m1, glue_refl, ← glue_glue b2 m3 b3, ← glue_glue b1 (near_perm T' Z V) b2, ← glue_glue (near_perm T V U) m2 b1, glue_perm, glue_sgn, glue_sum h₁.near (near_id V) m2, glue_refl, e',
    sumRay_sgn_left] at k
  simp only [glue_sgn] at k
  rw [glue_perm, glue_sgn, glue_sum n' (near_id Z) m3, glue_refl] at k
  rw [spliceOr, k, sgn_sgn, sgn_sgn, sgn_sgn]
  exact sgn_congr ⟨par U + par V * par U + par Z * par V, by ring⟩ _

/-- The two summands in the other order. -/
theorem near_swap (n : Near B B' (prodOp T V) W) : Near ((ContinuousLinearEquiv.prodComm ℝ X₂ X₁).trans B) ((ContinuousLinearEquiv.prodComm ℝ Y₂ Y₁).trans B') (prodOp V T) W :=
  (near_of_eq fun _ => rfl : Near (ContinuousLinearEquiv.prodComm ℝ X₂ X₁) (ContinuousLinearEquiv.prodComm ℝ Y₂ Y₁) (prodOp V T) (prodOp T V)).trans n

theorem glue_swap (n : Near B B' (prodOp T V) W) (r : Or T) (q : Or V) : glue (near_swap n) (sumRay q r) = sgn (par V * par T) (glue n (sumRay r q)) := by
  have s0 : ∀ v, (prodOp T V).1 (ContinuousLinearEquiv.prodComm ℝ X₂ X₁ v) = ContinuousLinearEquiv.prodComm ℝ Y₂ Y₁ ((prodOp V T).1 v) := fun _ => rfl
  rw [← glue_glue (near_of_eq s0) n (near_swap n), glue_eq_conjOr _ s0, sumRay_swap, glue_sgn]

end Step

namespace EndExchange

variable {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] {E₁ F₁ E₂ F₂ E F : Type*} {P R : ι₁ ⊕ ι₂ → Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)]

/-- **`D` is the direct sum of `D₁` and `D₂`**, by `B` and `B'`, up to compact operators, with the ends of both. -/
structure IsUnion (D₁ : EndExchange ι₁ E₁ F₁ (fun i => P (.inl i)) fun i => R (.inl i)) (D₂ : EndExchange ι₂ E₂ F₂ (fun i => P (.inr i)) fun i => R (.inr i)) (D : EndExchange (ι₁ ⊕ ι₂) E F P R)
    (B : (E₁ × E₂) ≃L[ℝ] E) (B' : (F₁ × F₂) ≃L[ℝ] F) : Prop where
  T : ∀ s₁ s₂, Near B B' (prodOp (D₁.T s₁) (D₂.T s₂)) (D.T (s₁.disjSum s₂))
  U₁ : ∀ i, D.U (.inl i) = D₁.U i
  U₂ : ∀ i, D.U (.inr i) = D₂.U i
  Z₁ : ∀ i, D.Z (.inl i) = D₁.Z i
  Z₂ : ∀ i, D.Z (.inr i) = D₂.Z i
  A₁ : ∀ i, UnionSplice B (D₁.A i) (D.A (.inl i))
  A₁' : ∀ i, UnionSplice B' (D₁.A' i) (D.A' (.inl i))
  A₂ : ∀ i, UnionSplice ((ContinuousLinearEquiv.prodComm ℝ E₂ E₁).trans B) (D₂.A i) (D.A (.inr i))
  A₂' : ∀ i, UnionSplice ((ContinuousLinearEquiv.prodComm ℝ F₂ F₁).trans B') (D₂.A' i) (D.A' (.inr i))

variable {D₁ : EndExchange ι₁ E₁ F₁ (fun i => P (.inl i)) fun i => R (.inl i)} {D₂ : EndExchange ι₂ E₂ F₂ (fun i => P (.inr i)) fun i => R (.inr i)} {D : EndExchange (ι₁ ⊕ ι₂) E F P R}
  {B : (E₁ × E₂) ≃L[ℝ] E} {B' : (F₁ × F₂) ≃L[ℝ] F}

/-- The orientations from which one starts are those of the summands. -/
structure IsUnion.StartEq (hD : IsUnion D₁ D₂ D B B') (𝔬₁ : D₁.Start) (𝔬₂ : D₂.Start) (𝔬 : D.Start) : Prop where
  c : HEq (glue (hD.T ∅ ∅) (sumRay 𝔬₁.c 𝔬₂.c)) 𝔬.c
  u₁ : ∀ i, HEq (𝔬.u (.inl i)) (𝔬₁.u i)
  u₂ : ∀ i, HEq (𝔬.u (.inr i)) (𝔬₂.u i)
  z₁ : ∀ i, HEq (𝔬.z (.inl i)) (𝔬₁.z i)
  z₂ : ∀ i, HEq (𝔬.z (.inr i)) (𝔬₂.z i)

theorem insert_inl (i : ι₁) (s₁ : Finset ι₁) (s₂ : Finset ι₂) : insert (Sum.inl i) (s₁.disjSum s₂) = (insert i s₁).disjSum s₂ := by
  ext x; cases x <;> simp

theorem insert_inr (i : ι₂) (s₁ : Finset ι₁) (s₂ : Finset ι₂) : insert (Sum.inr i) (s₁.disjSum s₂) = s₁.disjSum (insert i s₂) := by
  ext x; cases x <;> simp

section Step

variable {ι : Type*} [DecidableEq ι] {P R : ι → Type*} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)] [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] [∀ i, CompleteSpace (R i)]
  {D : EndExchange ι E F P R} {𝔬 : D.Start}

/-- One more end, with the operators of the end given by equations. -/
theorem Glued.cons {i : ι} {l : List ι} {s₀ s : Finset ι} {r' : Or (D.T s₀)} (h : Glued 𝔬 l s₀ r') (hi : i ∉ s₀) (e : insert i s₀ = s) {U Z : FredholmOp (P i) (R i)} (hU : D.U i = U) (hZ : D.Z i = Z) {u : Or U} {z : Or Z} (hu : HEq (𝔬.u i) u) (hz : HEq (𝔬.z i) z)
    {r : Or (D.T s)} (h1 : ∀ k : SpliceCpt (D.A i) (D.A' i) (D.T s₀) U (D.T s) Z, spliceOr k r' u = sumRay r z) : Glued 𝔬 (i :: l) s r := by
  subst hU hZ
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq hz
  exact ⟨s₀, hi, e, r', h, h1 _⟩

end Step

variable {𝔬₁ : D₁.Start} {𝔬₂ : D₂.Start} {𝔬 : D.Start}

/-- **The orientation of a disjoint union.** If the ends of `D₁` come first and then those of `D₂`, the orientation of the sum is the sum of the orientations. (In `Glued` the last end stands first.) The operator `D₂` with the loops `0` has even index. -/
theorem Glued.union (hD : IsUnion D₁ D₂ D B B') (hs : hD.StartEq 𝔬₁ 𝔬₂ 𝔬) (hev : Even (par (D₂.T ∅))) {l₁ : List ι₁} {l₂ : List ι₂} {s₁ : Finset ι₁} {s₂ : Finset ι₂} {r₁ : Or (D₁.T s₁)} {r₂ : Or (D₂.T s₂)}
    (h₁ : Glued 𝔬₁ l₁ s₁ r₁) (h₂ : Glued 𝔬₂ l₂ s₂ r₂) : Glued 𝔬 (l₂.map Sum.inr ++ l₁.map Sum.inl) (s₁.disjSum s₂) (glue (hD.T s₁ s₂) (sumRay r₁ r₂)) := by
  induction l₂ generalizing s₂ with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h₂
    induction l₁ generalizing s₁ with
    | nil =>
      obtain ⟨rfl, rfl⟩ := h₁
      refine ⟨rfl, ?_⟩
      exact (eq_of_heq hs.c).symm
    | cons i l ih =>
      obtain ⟨s₀, hi, rfl, r', h, h1⟩ := h₁
      refine (ih h).cons (i := Sum.inl i) (by simpa using hi) (insert_inl i s₀ ∅) (hD.U₁ i) (hD.Z₁ i) (hs.u₁ i) (hs.z₁ i) fun k => ?_
      rw [spliceOr_union (hD.A₁ i) (hD.A₁' i) (D₁.cpt _ _ i hi rfl) k (hD.T _ _) (hD.T _ _) h1]
      exact sgn_of_even ((hev.mul_left _).add (hev.mul_left _)) _
  | cons i l ih =>
    obtain ⟨s₀, hi, rfl, r', h, h1⟩ := h₂
    refine (ih h).cons (i := Sum.inr i) (by simpa using hi) (insert_inr i s₁ s₀) (hD.U₂ i) (hD.Z₂ i) (hs.u₂ i) (hs.z₂ i) fun k => ?_
    have c := D₂.cpt _ _ i hi rfl
    have e := spliceOr_union (hD.A₂ i) (hD.A₂' i) c k (near_swap (hD.T _ _)) (near_swap (hD.T _ _)) (q := r₁) h1
    rw [glue_swap (hD.T s₁ s₀), glue_swap (hD.T s₁ (insert i s₀)), sumRay_sgn_left, spliceOr_sgn_left] at e
    have e' := congrArg (sgn (par (D₂.T s₀) * par (D₁.T s₁))) e
    rw [sgn_sgn, sgn_of_even (Even.add_self _), sgn_sgn, sgn_sgn] at e'
    rw [e']
    refine sgn_of_even ?_ _
    obtain ⟨a, ha⟩ := par_add c
    exact ⟨a * par (D₁.T s₁), by linear_combination (par (D₁.T s₁)) * ha⟩

/-- **The orientation of a disjoint union for any order of the ends.** -/
theorem Glued.union_perm (hD : IsUnion D₁ D₂ D B B') (hs : hD.StartEq 𝔬₁ 𝔬₂ 𝔬) (hev : Even (par (D₂.T ∅))) {l₁ : List ι₁} {l₂ : List ι₂} {s₁ : Finset ι₁} {s₂ : Finset ι₂} {r₁ : Or (D₁.T s₁)} {r₂ : Or (D₂.T s₂)}
    (h₁ : Glued 𝔬₁ l₁ s₁ r₁) (h₂ : Glued 𝔬₂ l₂ s₂ r₂) {l : List (ι₁ ⊕ ι₂)} (hl : (l₂.map Sum.inr ++ l₁.map Sum.inl).Perm l) :
    Glued 𝔬 l (s₁.disjSum s₂) (sgZ (Weyl.koszulExp D.pr (l₂.map Sum.inr ++ l₁.map Sum.inl) l) (glue (hD.T s₁ s₂) (sumRay r₁ r₂))) := (Glued.union hD hs hev h₁ h₂).perm hl

end EndExchange

end SFT.Orientation
