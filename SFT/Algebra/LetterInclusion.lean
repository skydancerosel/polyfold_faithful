import SFT.Algebra.BoundaryAlgebra

/-!
# More letters

Let `V'` be a set of letters which contains the letters of `V`. The words in the letters of `V` satisfy the same formulas in the algebra of `V'`.

* **`wick_incl`**: Wick's theorem for words in the letters of `V`, in the algebra of `V'`; the matchings, the signs and the covering numbers are those of `V`.
* **`exists_sign`**: the monomials are ordered words, and the orders of the letters of `V` and `V'` are not related; for each monomial there is one sign which compares the coefficients of all words in the two algebras.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function

variable {O O' : Type*} {V : Vars O} {V' : Vars O'} {e : O → O'}

/-- The letters of `V` are letters of `V'`, with the same covering numbers and parities. -/
structure IsIncl (V : Vars O) (V' : Vars O') (e : O → O') : Prop where
  inj : Injective e
  κ : ∀ o, V'.κ (e o) = V.κ o
  odd : ∀ o, V'.odd (e o) ↔ V.odd o

namespace IsIncl

variable (hi : IsIncl V V' e)
include hi

theorem π_eq (o : O) : V'.π (e o) = V.π o := by
  classical exact if_congr (hi.odd o) rfl rfl

theorem parity_map (l : List O) : parity V' (l.map e) = parity V l := by
  unfold parity wpar
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun o _ => hi.π_eq o)

theorem lpar_comp {L : Type*} (ℓ : L → O) : lpar V' (e ∘ ℓ) = lpar V ℓ := funext fun x => hi.π_eq (ℓ x)

theorem matchings_comp {L : Type*} (ℓ : L → O) (A N : List L) : matchings (e ∘ ℓ) A N = matchings ℓ A N := by
  classical
  induction A generalizing N with
  | nil => rfl
  | cons a A ih =>
    have h : ∀ b, decide (e (ℓ a) = e (ℓ b)) = decide (ℓ a = ℓ b) := fun b => decide_eq_decide.2 hi.inj.eq_iff
    simp only [matchings, ih, comp_apply, h]

end IsIncl

/-- The sum over the lists of pairs is the sum over the partial matchings of positions, with values in any additive group. -/
theorem sum_matchings' {M : Type*} [AddCommMonoid M] {Nv Pv Nu Pu : List O} (F : List (Pos Nv Pv Nu Pu × Pos Nv Pv Nu Pu) → M) :
    ((matchings (posL Nv Pv Nu Pu) (lPv Nv Pv Nu Pu) (lNu Nv Pv Nu Pu)).map F).sum = ∑ e : PMatch Pv Nu, F e.lpairs := by
  classical
  have hn := nodup_labels Nv Pv Nu Pu
  have hP : (lPv Nv Pv Nu Pu).Nodup := (List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1 hn).1).1).2.1
  have hN : (lNu Nv Pv Nu Pu).Nodup := (List.nodup_append.1 (List.nodup_append.1 hn).1).2.1
  rw [← List.sum_toFinset F (nodup_matchings hP hN)]
  symm
  refine Finset.sum_bij (fun e _ => e.lpairs) (fun e _ => ?_) (fun e _ e' _ h => lpairs_injective h) (fun r hr => ?_) fun _ _ => rfl
  · exact List.mem_toFinset.2 ((mem_matchings hP).2 e.isMatching)
  · obtain ⟨e, he⟩ := exists_pmatch ((mem_matchings hP).1 (List.mem_toFinset.1 hr))
    exact ⟨e, Finset.mem_univ _, he⟩

/-- **Wick's theorem** for words in the letters of `V`, in the algebra of `V'`. -/
theorem wick_incl (hi : IsIncl V V' e) (Nv Pv Nu Pu : List O) :
    word V' (Nv.map e) (Pv.map e) * word V' (Nu.map e) (Pu.map e) = ∑ M : PMatch Pv Nu,
      (M.wsign Nv Pu V * ∏ i : M.dom, (V.κ (Pv.get i.1) : ℚ)) •
        (W.ħ V' ^ M.dom.card * word V' ((M.restN ++ Nv).map e) ((Pu ++ M.restP).map e)) := by
  have h := wick_labels (V := V') (ℓ := e ∘ posL Nv Pv Nu Pu) _ _ _ _ (nodup_labels Nv Pv Nu Pu)
  rw [hi.matchings_comp, sum_matchings'] at h
  have e1 : ∀ {n : ℕ} (l : List (Fin n)) (φ : Fin n → Pos Nv Pv Nu Pu), qProd V' (e ∘ posL Nv Pv Nu Pu) (l.map φ) = (((l.map fun i => posL Nv Pv Nu Pu (φ i)).map e).map (W.q V')).prod := by
    intro n l φ; rw [qProd, List.map_map, List.map_map, List.map_map]; rfl
  have e2 : ∀ {n : ℕ} (l : List (Fin n)) (φ : Fin n → Pos Nv Pv Nu Pu), pProd V' (e ∘ posL Nv Pv Nu Pu) (l.map φ) = (((l.map fun i => posL Nv Pv Nu Pu (φ i)).map e).map (W.p V')).prod := by
    intro n l φ; rw [pProd, List.map_map, List.map_map, List.map_map]; rfl
  have q1 : qProd V' (e ∘ posL Nv Pv Nu Pu) (lNv Nv Pv Nu Pu) = ((Nv.map e).map (W.q V')).prod := by
    rw [lNv, e1]; exact congrArg (fun l => ((List.map e l).map (W.q V')).prod) (List.map_get_finRange Nv)
  have q2 : pProd V' (e ∘ posL Nv Pv Nu Pu) (lPv Nv Pv Nu Pu) = ((Pv.map e).map (W.p V')).prod := by
    rw [lPv, e2]; exact congrArg (fun l => ((List.map e l).map (W.p V')).prod) (List.map_get_finRange Pv)
  have q3 : qProd V' (e ∘ posL Nv Pv Nu Pu) (lNu Nv Pv Nu Pu) = ((Nu.map e).map (W.q V')).prod := by
    rw [lNu, e1]; exact congrArg (fun l => ((List.map e l).map (W.q V')).prod) (List.map_get_finRange Nu)
  have q4 : pProd V' (e ∘ posL Nv Pv Nu Pu) (lPu Nv Pv Nu Pu) = ((Pu.map e).map (W.p V')).prod := by
    rw [lPu, e2]; exact congrArg (fun l => ((List.map e l).map (W.p V')).prod) (List.map_get_finRange Pu)
  rw [q1, q2, q3, q4] at h
  refine h.trans (Finset.sum_congr rfl fun M _ => ?_)
  have k1 : kap V' (e ∘ posL Nv Pv Nu Pu) M.lpairs = ∏ i : M.dom, (V.κ (Pv.get i.1) : ℚ) := by
    rw [← M.prod_pairs fun i => (V.κ (Pv.get i) : ℚ), kap, PMatch.lpairs, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun z _ => ?_)
    exact congrArg Nat.cast (hi.κ _)
  have k2 : (M.lpairs (Nv := Nv) (Pu := Pu)).length = M.dom.card := by rw [PMatch.lpairs, List.length_map, M.length_pairs]
  have k3 : wickExp V' (e ∘ posL Nv Pv Nu Pu) = wickExp V (posL Nv Pv Nu Pu) := by unfold wickExp; rw [hi.lpar_comp]
  rw [k1, k2, k3, M.wsign_eq, M.freeOf_lNu, M.freeOf_lPv, qProd_append, pProd_append, q1, q4, e1, e2]
  simp only [word, List.map_append, List.prod_append]
  rfl

/-! ## The signs of the monomials -/

theorem cnt_map (l : List O) : cnt (l.map e) = (cnt l).mapDomain e := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, cnt_cons, cnt_cons, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]

theorem cnt_apply [DecidableEq O] (l : List O) (o : O) : cnt l o = l.count o := by
  induction l with
  | nil => simp
  | cons a l ih => rw [cnt_cons, Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply, add_comm]; simp

theorem perm_of_cnt {l l' : List O} (h : cnt l = cnt l') : l.Perm l' := by
  classical
  exact List.perm_iff_count.2 fun o => by rw [← cnt_apply, ← cnt_apply, h]

theorem exists_cnt (N : O →₀ ℕ) : ∃ l : List O, cnt l = N := let ⟨l, _, h⟩ := exists_ordered N; ⟨l, h⟩

theorem inv_letter (a b : O) : inv (V.par (Finsupp.single a 1)) (V.par (Finsupp.single b 1)) = open Classical in if letterLT b a then V.π a * V.π b else 0 := by
  classical
  rw [Vars.par_single, Vars.par_single, inv_single]; rfl

theorem inv_letter_add (a b : O) : inv (V.par (Finsupp.single a 1)) (V.par (Finsupp.single b 1)) + inv (V.par (Finsupp.single b 1)) (V.par (Finsupp.single a 1)) =
    open Classical in if a = b then 0 else V.π a * V.π b := by
  classical
  rw [inv_letter, inv_letter]
  rcases letterLT_trichotomy a b with h | h | h
  · rw [if_neg (letterLT_asymm h), if_pos h, if_neg fun h' : a = b => letterLT_irrefl b (h' ▸ h)]; ring
  · subst h; simp [letterLT_irrefl]
  · rw [if_neg (letterLT_asymm h), if_pos h, if_neg fun h' : a = b => letterLT_irrefl b (h' ▸ h)]; ring

/-- A permutation changes the signs of a word in the two algebras by the same factor. -/
theorem ordExp_perm (hi : IsIncl V V' e) (t : List O') {l l' : List O} (h : l.Perm l') :
    ordExp V' (l.map e ++ t) + ordExp V l = ordExp V' (l'.map e ++ t) + ordExp V l' := by
  classical
  induction h with
  | nil => rfl
  | @cons a l l' h ih =>
    simp only [List.map_cons, List.cons_append, ordExp, cnt_append, cnt_perm h, cnt_perm (h.map e)]
    linear_combination ih
  | swap a b l =>
    have h1 := inv_letter_add (V := V) a b
    have h2 := inv_letter_add (V := V') (e a) (e b)
    rw [hi.π_eq, hi.π_eq] at h2
    simp only [hi.inj.eq_iff] at h2
    rw [← h1] at h2
    simp only [List.map_cons, List.cons_append, ordExp, cnt_cons, map_add, inv_add_right]
    linear_combination (norm := (ring_nf; reduce_mod_char)) h2
  | trans _ _ h1 h2 => exact h1.trans h2

/-- **One sign compares the coefficients of all words in the two algebras.** The word `t` stands at the right end. -/
theorem exists_sign (hi : IsIncl V V' e) (t : List O') (q p : O →₀ ℕ)
    (hr : (⟨q, p, 0, 0⟩ : Mon O).IsReduced V ↔ (⟨q.mapDomain e, p.mapDomain e + cnt t, 0, 0⟩ : Mon O').IsReduced V') :
    ∃ s : ZMod 2, ∀ (N P : List O) (h h' : ℤ) (A A' : ℝ), (wordT V' (N.map e) (P.map e ++ t) h A).1 ⟨q.mapDomain e, p.mapDomain e + cnt t, h', A'⟩ =
      χ s * (wordT V N P h A).1 ⟨q, p, h', A'⟩ := by
  classical
  obtain ⟨N₀, rfl⟩ := exists_cnt q
  obtain ⟨P₀, rfl⟩ := exists_cnt p
  refine ⟨ordExp V' (N₀.map e ++ []) + ordExp V N₀ + (ordExp V' (P₀.map e ++ t) + ordExp V P₀), fun N P h h' A A' => ?_⟩
  rw [wordT_apply, wordT_apply]
  simp only [cnt_append, cnt_map, Mon.mk.injEq, add_left_inj, (Finsupp.mapDomain_injective hi.inj).eq_iff]
  by_cases h1 : cnt N₀ = cnt N ∧ cnt P₀ = cnt P ∧ h' = h ∧ A' = A
  · obtain ⟨h2, h3, rfl, rfl⟩ := h1
    rw [← h2, ← h3]
    simp only [true_and, and_true]
    by_cases h4 : (⟨cnt N₀, cnt P₀, 0, 0⟩ : Mon O).IsReduced V
    · rw [if_pos (show (⟨cnt N₀, cnt P₀, h', A'⟩ : Mon O).IsReduced V from h4),
        if_pos (show (⟨(cnt N₀).mapDomain e, (cnt P₀).mapDomain e + cnt t, h', A'⟩ : Mon O').IsReduced V' from hr.1 h4), ← χ_add]
      have a1 := ordExp_perm hi [] (perm_of_cnt h2)
      have a2 := ordExp_perm hi t (perm_of_cnt h3)
      simp only [List.append_nil] at a1 ⊢
      congr 1
      rw [a1, a2]
      linear_combination (norm := (ring_nf; reduce_mod_char))
    · rw [if_neg (show ¬ (⟨cnt N₀, cnt P₀, h', A'⟩ : Mon O).IsReduced V from h4),
        if_neg (show ¬ (⟨(cnt N₀).mapDomain e, (cnt P₀).mapDomain e + cnt t, h', A'⟩ : Mon O').IsReduced V' from fun h => h4 (hr.2 h)), mul_zero]
  · rw [if_neg fun h => h1 h.1, if_neg fun h => h1 h.1, mul_zero]

end SFT.Weyl
