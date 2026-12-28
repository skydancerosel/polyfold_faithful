import SFT.Algebra.MarkedWords

/-!
# The letters of closed forms

For a finite family of closed forms `Θ_i`, `i ∈ τ`, the algebra has graded commuting letters `t_i` with the parity of `Θ_i` (Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, arXiv math/0010059, 2.2). Here `t_i` is a letter of the type `p` with covering number `1` and weight `1`, whose partner `q` never occurs. So there are no contractions with `t_i`, and the condition on the supports gives power series in `t`.

* `Vars.withForms V τ odd`: the letters of `V` and the letters `t_i`.
* `tWord w`: the product `t^w`; **`tWord_of_mem_splits`**: `t^w = ± t^{w''} t^{w'}` for a splitting; **`tWord_mul_word`**: `t^w` commutes in the graded sense with the words in the letters of `V`.
* **`wordT_mul_wordT`**: the product of two words `q^N p^P t^w`, as a sum over the matchings of the letters of `V`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function

variable {O τ : Type*}

open Classical in
/-- The parity of a form. -/
def formPar (odd : τ → Prop) (i : τ) : ZMod 2 := if odd i then 1 else 0

/-- **The letters of `V` and the letters `t_i`.** -/
def Vars.withForms (V : Vars O) (τ : Type*) [Finite τ] (odd : τ → Prop) : Vars (O ⊕ τ) where
  κ := Sum.elim V.κ fun _ => 1
  κ_pos := by rintro (o | i); exacts [V.κ_pos o, one_pos]
  odd := Sum.elim V.odd odd
  T := Sum.elim V.T fun _ => 1
  T_pos := by rintro (o | i); exacts [V.T_pos o, one_pos]
  finite_le C := (((V.finite_le C).image Sum.inl).union (Set.finite_range Sum.inr)).subset (by
    rintro (o | i) h
    exacts [Or.inl ⟨o, h, rfl⟩, Or.inr ⟨i, rfl⟩])

variable (V : Vars O) [Finite τ] (odd : τ → Prop)

theorem isIncl_withForms : IsIncl V (V.withForms τ odd) Sum.inl := ⟨Sum.inl_injective, fun _ => rfl, fun _ => Iff.rfl⟩

theorem lpar_inr : lpar (V.withForms τ odd) (Sum.inr : τ → O ⊕ τ) = formPar odd := by
  classical
  funext i
  exact if_congr Iff.rfl rfl rfl

/-- The product `t^w`. -/
def tWord (w : List τ) : W (V.withForms τ odd) := pProd (V.withForms τ odd) Sum.inr w

theorem tWord_append (w w' : List τ) : tWord V odd (w ++ w') = tWord V odd w * tWord V odd w' := pProd_append _ _ _

theorem tWord_cons (i : τ) (w : List τ) : tWord V odd (i :: w) = W.p (V.withForms τ odd) (Sum.inr i) * tWord V odd w := pProd_cons _ _ _

variable {V odd}

theorem tWord_comm (w w' : List τ) : tWord V odd w * tWord V odd w' = χ (wpar (formPar odd) w * wpar (formPar odd) w') • (tWord V odd w' * tWord V odd w) := by
  have h := pProd_mul_pProd (V := V.withForms τ odd) Sum.inr w w'
  rwa [lpar_inr] at h

/-- **`t^w` for a splitting of `w`.** -/
theorem tWord_of_mem_splits {w : List τ} {s : List τ × List τ × ZMod 2} (h : s ∈ splits (formPar odd) w) :
    tWord V odd w = χ s.2.2 • (tWord V odd s.2.1 * tWord V odd s.1) := by
  induction w generalizing s with
  | nil => obtain rfl := List.mem_singleton.1 h; simp [tWord]
  | cons x w ih =>
    rcases List.mem_append.1 h with h | h
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      have h1 := p_mul_pProd (V := V.withForms τ odd) Sum.inr x t.2.1
      rw [lpar_inr] at h1
      change W.p _ (Sum.inr x) * tWord V odd t.2.1 = _ • (tWord V odd t.2.1 * _) at h1
      rw [tWord_cons, ih ht, tWord_cons, mul_smul_comm, ← mul_assoc, h1, smul_mul_assoc, smul_smul, ← χ_add, mul_assoc]
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      rw [tWord_cons, ih ht, tWord_cons, mul_smul_comm, mul_assoc]

/-- The same splitting, in the order `w' w''`. -/
theorem tWord_append_of_mem_splits {w : List τ} {s : List τ × List τ × ZMod 2} (h : s ∈ splits (formPar odd) w) :
    tWord V odd (s.1 ++ s.2.1) = χ (s.2.2 + wpar (formPar odd) s.1 * wpar (formPar odd) s.2.1) • tWord V odd w := by
  rw [tWord_of_mem_splits h, tWord_append, tWord_comm, smul_smul, ← χ_add, add_right_comm, two_eq_zero', zero_add]

/-- `t_i` commutes in the graded sense with the words in the letters of `V`. -/
theorem t_mul_word (i : τ) (N P : List O) : W.p (V.withForms τ odd) (Sum.inr i) * word (V.withForms τ odd) (N.map Sum.inl) (P.map Sum.inl) =
    χ (formPar odd i * (parity V N + parity V P)) • (word (V.withForms τ odd) (N.map Sum.inl) (P.map Sum.inl) * W.p (V.withForms τ odd) (Sum.inr i)) := by
  have hi := isIncl_withForms V odd
  have hπ : (V.withForms τ odd).π (Sum.inr i) = formPar odd i := congrFun (lpar_inr V odd) i
  have h1 : ∀ N : List O, W.p (V.withForms τ odd) (Sum.inr i) * ((N.map Sum.inl).map (W.q (V.withForms τ odd))).prod =
      χ (formPar odd i * parity V N) • (((N.map Sum.inl).map (W.q (V.withForms τ odd))).prod * W.p (V.withForms τ odd) (Sum.inr i)) := by
    intro N
    induction N with
    | nil => simp [parity]
    | cons o N ih =>
      have h := W.p_mul_q_of_ne (V := V.withForms τ odd) (o := Sum.inr i) (o' := Sum.inl o) (by simp)
      rw [sgn_eq_χ, hπ, hi.π_eq] at h
      rw [List.map_cons, List.map_cons, List.prod_cons, ← mul_assoc, h, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, ← χ_add, mul_assoc, show parity V (o :: N) = V.π o + parity V N by simp [parity], mul_add]
  have h2 : ∀ P : List O, W.p (V.withForms τ odd) (Sum.inr i) * ((P.map Sum.inl).map (W.p (V.withForms τ odd))).prod =
      χ (formPar odd i * parity V P) • (((P.map Sum.inl).map (W.p (V.withForms τ odd))).prod * W.p (V.withForms τ odd) (Sum.inr i)) := by
    intro P
    induction P with
    | nil => simp [parity]
    | cons o P ih =>
      have h := W.pp (V := V.withForms τ odd) (Sum.inr i) (Sum.inl o)
      rw [sgn_eq_χ, hπ, hi.π_eq] at h
      rw [List.map_cons, List.map_cons, List.prod_cons, ← mul_assoc, h, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, ← χ_add, mul_assoc, show parity V (o :: P) = V.π o + parity V P by simp [parity], mul_add]
  rw [word, ← mul_assoc, h1, smul_mul_assoc, mul_assoc, h2, mul_smul_comm, smul_smul, ← χ_add, mul_add, mul_assoc]

/-- **`t^w` commutes in the graded sense with the words in the letters of `V`.** -/
theorem tWord_mul_word (w : List τ) (N P : List O) : tWord V odd w * word (V.withForms τ odd) (N.map Sum.inl) (P.map Sum.inl) =
    χ (wpar (formPar odd) w * (parity V N + parity V P)) • (word (V.withForms τ odd) (N.map Sum.inl) (P.map Sum.inl) * tWord V odd w) := by
  induction w with
  | nil => simp [tWord]
  | cons i w ih =>
    rw [tWord_cons, mul_assoc, ih, mul_smul_comm, ← mul_assoc, t_mul_word, smul_mul_assoc, smul_smul, ← χ_add, mul_assoc, wpar_cons]
    congr 2; ring

variable (V odd) in
/-- The word `q^N p^P t^w ħ^h T^A`. -/
def markedWord (N P : List O) (w : List τ) (h : ℤ) (A : ℝ) : W (V.withForms τ odd) :=
  wordT (V.withForms τ odd) (N.map Sum.inl) (P.map Sum.inl ++ w.map Sum.inr) h A

theorem markedWord_eq (N P : List O) (w : List τ) (h : ℤ) (A : ℝ) :
    markedWord V odd N P w h A = word (V.withForms τ odd) (N.map Sum.inl) (P.map Sum.inl) * tWord V odd w * mon (V.withForms τ odd) ⟨0, 0, h, A⟩ := by
  have h1 : tWord V odd w = ((w.map Sum.inr).map (W.p (V.withForms τ odd))).prod := by rw [tWord, pProd, List.map_map]; rfl
  rw [markedWord, wordT, word, word, h1, List.map_append, List.prod_append]
  simp only [mul_assoc]

theorem markedWord_congr {w w' : List τ} {s : ℚ} (hs : tWord V odd w = s • tWord V odd w') (N P : List O) (h : ℤ) (A : ℝ) :
    markedWord V odd N P w h A = s • markedWord V odd N P w' h A := by
  rw [markedWord_eq, markedWord_eq, hs, mul_smul_comm, smul_mul_assoc]

/-- **The product of two words** `q^N p^P t^w`: only the letters of `V` are contracted. -/
theorem wordT_mul_wordT (Nv Pv Nu Pu : List O) (w w' : List τ) (h h' : ℤ) (A A' : ℝ) :
    markedWord V odd Nv Pv w h A * markedWord V odd Nu Pu w' h' A' = χ (wpar (formPar odd) w * (parity V Nu + parity V Pu)) •
      ∑ M : PMatch Pv Nu, (M.wsign Nv Pu V * ∏ i : M.dom, (V.κ (Pv.get i.1) : ℚ)) •
        markedWord V odd (M.restN ++ Nv) (Pu ++ M.restP) (w ++ w') (h + h' + M.dom.card) (A + A') := by
  set V' := V.withForms τ odd
  set a := word V' (Nv.map Sum.inl) (Pv.map Sum.inl)
  set b := word V' (Nu.map Sum.inl) (Pu.map Sum.inl)
  have e1 : markedWord V odd Nv Pv w h A * markedWord V odd Nu Pu w' h' A' = χ (wpar (formPar odd) w * (parity V Nu + parity V Pu)) • (a * b * (tWord V odd (w ++ w') * mon V' ⟨0, 0, h + h', A + A'⟩)) := by
    rw [markedWord_eq, markedWord_eq]
    calc a * tWord V odd w * mon V' ⟨0, 0, h, A⟩ * (b * tWord V odd w' * mon V' ⟨0, 0, h', A'⟩)
        = a * tWord V odd w * (mon V' ⟨0, 0, h, A⟩ * (b * tWord V odd w')) * mon V' ⟨0, 0, h', A'⟩ := by simp only [mul_assoc]
      _ = a * (tWord V odd w * b) * tWord V odd w' * (mon V' ⟨0, 0, h, A⟩ * mon V' ⟨0, 0, h', A'⟩) := by rw [mon_central]; simp only [mul_assoc]
      _ = _ := by
        rw [tWord_mul_word, mon_central_mul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, tWord_append]
        simp only [mul_assoc]
        rfl
  rw [e1, wick_incl (isIncl_withForms V odd), Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [smul_mul_assoc, markedWord_eq, Pieces.ħ_pow_eq, mon_central, mul_assoc, ← mul_assoc (mon V' _) (tWord V odd _), mon_central, mul_assoc (tWord V odd _), mon_central_mul, zero_add,
    add_comm (M.dom.card : ℤ), mul_assoc]

end SFT.Weyl
