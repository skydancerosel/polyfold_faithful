import SFT.Algebra.Wick

/-!
# The coefficients of unordered words

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2. The coefficients of an element of `W V` are taken at the monomials with ordered letters. This file describes them by words in any order.

* `wordT V N P h A`: the word `q_N p_P ħ^h T^A`.
* **`wordT_apply`**: the coefficient of a monomial in an unordered word is `0` or `± 1`; `ordExp` is the exponent of the sign. `word_ne_zero_iff`: a word is `0` exactly if an odd letter is repeated.
* **`word_perm`**: words with rearranged ends differ by the Koszul sign.
* **`coeffWord N P h A f`**: the coefficient of `f` with respect to the word `q_N p_P ħ^h T^A`. `coeffWord_self`, `coeffWord_perm`, `coeffWord_of_ne`, `W.ext_coeffWord`: it is characterized without the choice of an order of the letters.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

variable {O : Type*} {V : Vars O}

variable (V) in
/-- The exponent of the sign which brings a list of letters into the fixed order. -/
def ordExp : List O → ZMod 2
  | [] => 0
  | a :: l => inv (V.par (Finsupp.single a 1)) (V.par (cnt l)) + ordExp l

theorem cnt_append (l l' : List O) : cnt (l ++ l') = cnt l + cnt l' := by simp [cnt]
theorem cnt_perm {l l' : List O} (h : l.Perm l') : cnt l = cnt l' := (h.map _).sum_eq

theorem prod_q_eq (l : List O) : (l.map (W.q V)).prod = χ (ordExp V l) • mon V ⟨cnt l, 0, 0, 0⟩ := by
  induction l with
  | nil => simp [ordExp]; rfl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, mul_smul_comm]
    unfold W.q
    rw [mon_mul_mon fun _ => Or.inl rfl, cnt_cons, ordExp, smul_smul, ← χ_add, add_comm (ordExp V l)]
    simp only [map_zero, inv_zero_left, inv_zero_right, add_zero]
    congr 2
    ext <;> simp

theorem prod_p_eq (l : List O) : (l.map (W.p V)).prod = χ (ordExp V l) • mon V ⟨0, cnt l, 0, 0⟩ := by
  induction l with
  | nil => simp [ordExp]; rfl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, mul_smul_comm]
    unfold W.p
    rw [mon_mul_mon fun _ => Or.inr rfl, cnt_cons, ordExp, smul_smul, ← χ_add, add_comm (ordExp V l)]
    simp only [map_zero, inv_zero_left, inv_zero_right, add_zero, zero_add]
    congr 2
    ext <;> simp

variable (V) in
/-- The word `q_N p_P ħ^h T^A`. -/
def wordT (N P : List O) (h : ℤ) (A : ℝ) : W V := word V N P * mon V ⟨0, 0, h, A⟩

theorem wordT_zero (N P : List O) : wordT V N P 0 0 = word V N P := mul_one _

/-- An unordered word is `±` a monomial. -/
theorem wordT_eq (N P : List O) (h : ℤ) (A : ℝ) : wordT V N P h A = χ (ordExp V N + ordExp V P) • mon V ⟨cnt N, cnt P, h, A⟩ := by
  rw [wordT, word, prod_q_eq, prod_p_eq, smul_mul_smul_comm, ← χ_add, smul_mul_assoc, mon_mul_mon fun _ => Or.inl rfl, smul_mul_assoc, mon_mul_mon fun _ => Or.inr rfl]
  simp only [map_zero, inv_zero_left, inv_zero_right, add_zero, χ_zero, one_smul]
  congr 2
  ext <;> simp

open Classical in
/-- **The coefficients of an unordered word**: `0` or `± 1`. -/
theorem wordT_apply (N P : List O) (h : ℤ) (A : ℝ) (m : Mon O) : (wordT V N P h A).1 m =
    if m = ⟨cnt N, cnt P, h, A⟩ ∧ (⟨cnt N, cnt P, h, A⟩ : Mon O).IsReduced V then χ (ordExp V N + ordExp V P) else 0 := by
  rw [wordT_eq]
  change χ _ * (mon V _).1 m = _
  rw [mon_apply]; split_ifs <;> simp

theorem wordT_ne_zero_iff (N P : List O) (h : ℤ) (A : ℝ) : wordT V N P h A ≠ 0 ↔ (⟨cnt N, cnt P, h, A⟩ : Mon O).IsReduced V := by
  classical
  constructor
  · intro h1
    by_contra h2
    exact h1 (by rw [wordT_eq, mon_of_not_reduced h2, smul_zero])
  · intro h1 h2
    have h3 := congrFun (congrArg Subtype.val h2) ⟨cnt N, cnt P, h, A⟩
    rw [wordT_apply, if_pos ⟨rfl, h1⟩] at h3
    exact χ_ne_zero _ h3

/-- A word is different from `0` exactly if no odd letter is repeated in `N` or in `P`. -/
theorem word_ne_zero_iff [DecidableEq O] (N P : List O) : word V N P ≠ 0 ↔ ∀ o, V.odd o → N.count o ≤ 1 ∧ P.count o ≤ 1 := by
  have hc : ∀ (l : List O) o, cnt l o = l.count o := by
    intro l o
    induction l with
    | nil => rfl
    | cons a l ih => rw [cnt_cons, Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply, add_comm]; simp
  rw [← wordT_zero, wordT_ne_zero_iff]
  simp only [Mon.IsReduced, hc]

/-! ## 1. Rearrangement -/

variable {L : Type*} {ℓ : L → O}

theorem qProd_perm {a b : List L} (h : a.Perm b) (ha : a.Nodup) : qProd V ℓ a = χ (koszulExp (lpar V ℓ) a b) • qProd V ℓ b := by
  obtain ⟨ρ, hρ⟩ := exists_rank a
  rw [koszulExp_eq _ ρ h ha hρ]
  induction h with
  | nil => simp
  | @cons x s t h ih =>
    rw [qProd_cons, qProd_cons, ih (List.nodup_cons.1 ha).2 fun x hx y hy => hρ x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy), mul_smul_comm]
    congr 2
    rw [invs_cons, invs_cons, cr_perm _ ρ x h]
    linear_combination (norm := (ring_nf; reduce_mod_char))
  | swap x y s =>
    have hne : ρ y ≠ ρ x := fun h => (List.nodup_cons.1 ha).1 (hρ y (by simp) x (by simp) h ▸ List.mem_cons_self)
    have h1 := cr_swap (lpar V ℓ) ρ y [x] (by simpa using hne)
    simp only [cross_cons_left, cross_nil_left, add_zero, wpar_cons, wpar_nil, cr_cons, cr_nil] at h1
    rw [qProd_cons, qProd_cons, qProd_cons, qProd_cons, ← mul_assoc, W.qq, smul_mul_assoc, mul_assoc, sgn_eq_χ]
    congr 2
    simp only [invs_cons, cr_cons]
    change lpar V ℓ y * lpar V ℓ x = _
    linear_combination (norm := (ring_nf; reduce_mod_char)) -h1
  | @trans s t u h h' ih ih' =>
    have m : ∀ {x}, x ∈ t → x ∈ s := fun hx => h.symm.subset hx
    rw [ih ha hρ, ih' (h.nodup_iff.1 ha) fun a ha b hb => hρ a (m ha) b (m hb), smul_smul, ← χ_add]
    congr 2
    linear_combination (norm := (ring_nf; reduce_mod_char))

theorem pProd_perm {a b : List L} (h : a.Perm b) (ha : a.Nodup) : pProd V ℓ a = χ (koszulExp (lpar V ℓ) a b) • pProd V ℓ b := by
  obtain ⟨ρ, hρ⟩ := exists_rank a
  rw [koszulExp_eq _ ρ h ha hρ]
  induction h with
  | nil => simp
  | @cons x s t h ih =>
    rw [pProd_cons, pProd_cons, ih (List.nodup_cons.1 ha).2 fun x hx y hy => hρ x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy), mul_smul_comm]
    congr 2
    rw [invs_cons, invs_cons, cr_perm _ ρ x h]
    linear_combination (norm := (ring_nf; reduce_mod_char))
  | swap x y s =>
    have hne : ρ y ≠ ρ x := fun h => (List.nodup_cons.1 ha).1 (hρ y (by simp) x (by simp) h ▸ List.mem_cons_self)
    have h1 := cr_swap (lpar V ℓ) ρ y [x] (by simpa using hne)
    simp only [cross_cons_left, cross_nil_left, add_zero, wpar_cons, wpar_nil, cr_cons, cr_nil] at h1
    rw [pProd_cons, pProd_cons, pProd_cons, pProd_cons, ← mul_assoc, W.pp, smul_mul_assoc, mul_assoc, sgn_eq_χ]
    congr 2
    simp only [invs_cons, cr_cons]
    change lpar V ℓ y * lpar V ℓ x = _
    linear_combination (norm := (ring_nf; reduce_mod_char)) -h1
  | @trans s t u h h' ih ih' =>
    have m : ∀ {x}, x ∈ t → x ∈ s := fun hx => h.symm.subset hx
    rw [ih ha hρ, ih' (h.nodup_iff.1 ha) fun a ha b hb => hρ a (m ha) b (m hb), smul_smul, ← χ_add]
    congr 2
    linear_combination (norm := (ring_nf; reduce_mod_char))

/-- **Words with rearranged ends** differ by the Koszul sign which brings `P N` into the order `P' N'`. -/
theorem word_perm {N N' P P' : List L} (hN : N.Perm N') (hP : P.Perm P') (hn : (P ++ N).Nodup) :
    word V (N.map ℓ) (P.map ℓ) = koszul (fun x => V.odd (ℓ x)) (P ++ N) (P' ++ N') • word V (N'.map ℓ) (P'.map ℓ) := by
  obtain ⟨nP, nN, -⟩ := List.nodup_append.1 hn
  have h1 : koszulExp (lpar V ℓ) (P ++ N) (P' ++ N') = koszulExp (lpar V ℓ) N N' + koszulExp (lpar V ℓ) P P' := by
    have a := koszulExp_append (lpar V ℓ) [] N hP (by simpa using hn)
    have b := koszulExp_append (lpar V ℓ) P' [] hN (by simpa using (hP.append_right N).nodup_iff.1 hn)
    simp only [List.nil_append, List.append_nil] at a b
    rw [koszulExp_trans _ (hP.append_right N) (hN.append_left P') hn, a, b, add_comm]
  have hq : ∀ l : List L, ((l.map ℓ).map (W.q V)).prod = qProd V ℓ l := fun l => by rw [qProd, List.map_map]; rfl
  have hp : ∀ l : List L, ((l.map ℓ).map (W.p V)).prod = pProd V ℓ l := fun l => by rw [pProd, List.map_map]; rfl
  rw [koszul_lpar, h1, word, word, hq, hq, hp, hp, qProd_perm hN nN, pProd_perm hP nP, smul_mul_smul_comm, ← χ_add]

/-! ## 2. The coefficient with respect to a word -/

/-- **The coefficient of `f` with respect to the word `q_N p_P ħ^h T^A`.** -/
def coeffWord (N P : List O) (h : ℤ) (A : ℝ) (f : W V) : ℚ := χ (ordExp V N + ordExp V P) * f.1 ⟨cnt N, cnt P, h, A⟩

/-- The coefficient of the word itself. -/
theorem coeffWord_self {N P : List O} (h : ℤ) (A : ℝ) (hr : word V N P ≠ 0) : coeffWord N P h A (wordT V N P h A) = 1 := by
  classical
  rw [← wordT_zero, wordT_ne_zero_iff] at hr
  rw [coeffWord, wordT_apply, if_pos ⟨rfl, hr⟩, χ_mul_self]

/-- The coefficients of the words with other ends or other exponents are `0`. -/
theorem coeffWord_of_ne {N P N' P' : List O} {h h' : ℤ} {A A' : ℝ} (hne : (⟨cnt N, cnt P, h, A⟩ : Mon O) ≠ ⟨cnt N', cnt P', h', A'⟩) :
    coeffWord N P h A (wordT V N' P' h' A') = 0 := by
  classical
  rw [coeffWord, wordT_apply, if_neg fun h => hne h.1, mul_zero]

/-- **The coefficients with respect to rearranged words** differ by the Koszul sign. -/
theorem coeffWord_perm {N N' P P' : List L} (hN : N.Perm N') (hP : P.Perm P') (hn : (P ++ N).Nodup) (h : ℤ) (A : ℝ) (f : W V) :
    coeffWord (N.map ℓ) (P.map ℓ) h A f = koszul (fun x => V.odd (ℓ x)) (P ++ N) (P' ++ N') * coeffWord (N'.map ℓ) (P'.map ℓ) h A f := by
  classical
  have e1 : cnt (N.map ℓ) = cnt (N'.map ℓ) := cnt_perm (hN.map ℓ)
  have e2 : cnt (P.map ℓ) = cnt (P'.map ℓ) := cnt_perm (hP.map ℓ)
  by_cases hr : (⟨cnt (N'.map ℓ), cnt (P'.map ℓ), h, A⟩ : Mon O).IsReduced V
  · have h1 := congrArg (fun w : W V => (w * mon V ⟨0, 0, h, A⟩).1 ⟨cnt (N'.map ℓ), cnt (P'.map ℓ), h, A⟩) (word_perm (V := V) (ℓ := ℓ) hN hP hn)
    simp only [smul_mul_assoc] at h1
    change (wordT V _ _ h A).1 _ = _ * (wordT V _ _ h A).1 _ at h1
    rw [wordT_apply, wordT_apply, e1, e2, if_pos ⟨rfl, hr⟩, if_pos ⟨rfl, hr⟩] at h1
    rw [coeffWord, coeffWord, e1, e2, h1, mul_assoc]
  · have h0 : f.1 ⟨cnt (N'.map ℓ), cnt (P'.map ℓ), h, A⟩ = 0 := by
      by_contra h1; exact hr (W.isReduced f h1)
    rw [coeffWord, coeffWord, e1, e2, h0]; simp

/-- **An element is determined by its coefficients with respect to words.** -/
theorem W.ext_coeffWord {f f' : W V} (H : ∀ N P h A, coeffWord N P h A f = coeffWord N P h A f') : f = f' := by
  refine W.ext fun m => ?_
  obtain ⟨N, -, hN⟩ := exists_ordered m.q
  obtain ⟨P, -, hP⟩ := exists_ordered m.p
  have := mul_left_cancel₀ (χ_ne_zero _) (H N P m.h m.A)
  rwa [hN, hP] at this

end SFT.Weyl
