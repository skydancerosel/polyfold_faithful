import SFT.Algebra.WickLabels

/-!
# Wick's theorem for the completed Weyl algebra

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2.

* `word V N P`: the word `q_{N₁} ⋯ q_{N_s} p_{P₁} ⋯ p_{P_r}` for lists of letters.
* `koszul odd src dst`: the Koszul sign as `(-1)` to the number of the inversions; `koszul_eq`: it agrees with `koszulExp`.
* `PMatch A N`: the partial matchings of the *positions* of two lists, with equal letters. `PMatch.wsign`, `PMatch.ksign`: the signs in the algebra and at a boundary point.
* **`wick`**: the product of two words is the sum over the partial matchings.
* **`PMatch.wsign_eq_ksign`**: `(-1)^{b(N_v) + b(N_u)} W(M) = -K(M)` for odd words.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function

/-! ## 1. The sign as a number of inversions -/

open Classical in
/-- **The Koszul sign** which brings the word `src` into the order `dst`. -/
def koszul {L : Type*} (odd : L → Prop) (src dst : List L) : ℚ :=
  (-1) ^ (((List.finRange src.length ×ˢ List.finRange src.length).filter fun p =>
    p.1 < p.2 ∧ odd (src.get p.1) ∧ odd (src.get p.2) ∧ dst.idxOf (src.get p.2) < dst.idxOf (src.get p.1)).length)

theorem χ_natCast (n : ℕ) : χ (n : ZMod 2) = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, χ_add, ih, χ_one, pow_succ]

theorem length_filter_eq_sum {α : Type*} (l : List α) (q : α → Prop) [DecidablePred q] :
    ((l.filter fun x => q x).length : ZMod 2) = (l.map fun x => if q x then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : q a
    · rw [List.filter_cons_of_pos (by simpa using h)]; simp [h, ih, add_comm]
    · rw [List.filter_cons_of_neg (by simpa using h)]; simp [h, ih]

theorem sum_product_list {α β : Type*} (l : List α) (l' : List β) (f : α × β → ZMod 2) :
    ((l ×ˢ l').map f).sum = (l.map fun a => (l'.map fun b => f (a, b)).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.product_cons, List.map_append, List.sum_append, ih, List.map_map]; rfl

open Classical in
theorem invs_eq_sum {L : Type*} (odd : L → Prop) (ρ : L → ℕ) (s : List L) : invs (fun x => if odd x then 1 else 0) ρ s =
    ∑ i : Fin s.length, ∑ j : Fin s.length, if i < j ∧ odd (s.get i) ∧ odd (s.get j) ∧ ρ (s.get j) < ρ (s.get i) then (1 : ZMod 2) else 0 := by
  induction s with
  | nil => simp
  | cons x s ih =>
    have h1 : cr (fun x => if odd x then (1 : ZMod 2) else 0) ρ x s =
        ∑ j : Fin s.length, if odd x ∧ odd (s.get j) ∧ ρ (s.get j) < ρ x then (1 : ZMod 2) else 0 := by
      have h2 : s = (List.finRange s.length).map s.get := (List.map_get_finRange s).symm
      rw [Fin.sum_univ_def]
      conv_lhs => rw [h2]
      rw [cr, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
      simp only [Function.comp]
      by_cases a : odd x <;> by_cases b : odd (s.get j) <;> simp only [a, b, true_and, false_and, if_true, if_false, mul_one, mul_zero, ite_self]
    rw [invs_cons, ih, h1]
    change _ = ∑ i : Fin (s.length + 1), ∑ j : Fin (s.length + 1), _
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ (n := s.length)]
    simp [Fin.succ_lt_succ_iff, Fin.succ_pos]

open Classical in
theorem koszul_eq {L : Type*} (odd : L → Prop) (src dst : List L) :
    koszul odd src dst = χ (koszulExp (fun x => if odd x then 1 else 0) src dst) := by
  unfold koszul koszulExp
  have h0 := length_filter_eq_sum (List.finRange src.length ×ˢ List.finRange src.length) fun p =>
    p.1 < p.2 ∧ odd (src.get p.1) ∧ odd (src.get p.2) ∧ dst.idxOf (src.get p.2) < dst.idxOf (src.get p.1)
  rw [sum_product_list] at h0
  have h := invs_eq_sum odd (fun x => dst.idxOf x) src
  simp only [Fin.sum_univ_def] at h
  rw [← χ_natCast, h0, h]

variable {O : Type*} {V : Vars O}

theorem koszul_lpar {L : Type*} (ℓ : L → O) (src dst : List L) : koszul (fun x => V.odd (ℓ x)) src dst = χ (koszulExp (lpar V ℓ) src dst) := by
  classical
  rw [koszul_eq]; congr!

/-! ## 2. Partial matchings of positions -/

variable (V) in
/-- The word `q_{N₁} ⋯ q_{N_s} p_{P₁} ⋯ p_{P_r}`. -/
def word (N P : List O) : W V := (N.map (W.q V)).prod * (P.map (W.p V)).prod

/-- A partial matching of the positions of two lists, with equal letters. -/
@[ext] structure PMatch (P N : List O) where
  dom : Finset (Fin P.length)
  f : dom ↪ Fin N.length
  eq : ∀ i, P.get i.1 = N.get (f i)

namespace PMatch

variable {A N : List O} (e : PMatch A N)

theorem ext' {e e' : PMatch A N} (h : ∀ i j, (∃ hi : i ∈ e.dom, e.f ⟨i, hi⟩ = j) ↔ ∃ hi : i ∈ e'.dom, e'.f ⟨i, hi⟩ = j) : e = e' := by
  obtain ⟨d, f, h1⟩ := e
  obtain ⟨d', f', h2⟩ := e'
  have hd : d = d' := by
    ext i
    exact ⟨fun hi => ((h i _).1 ⟨hi, rfl⟩).1, fun hi => ((h i _).2 ⟨hi, rfl⟩).1⟩
  subst hd
  have hf : f = f' := by
    ext ⟨i, hi⟩
    obtain ⟨_, h3⟩ := (h i _).1 ⟨hi, rfl⟩
    exact congrArg Fin.val h3.symm
  subst hf; rfl

instance : Finite (PMatch A N) := by
  classical
  refine Finite.of_injective (fun e : PMatch A N => {z : Fin A.length × Fin N.length | ∃ hi : z.1 ∈ e.dom, e.f ⟨z.1, hi⟩ = z.2}) fun e e' h => ext' fun i j => ?_
  exact Set.ext_iff.1 h (i, j)

instance : Fintype (PMatch A N) := Fintype.ofFinite _

open Classical in
/-- The pairs of positions, in the order of the first list. -/
def pairs : List (Fin A.length × Fin N.length) :=
  (List.finRange A.length).filterMap fun i => if h : i ∈ e.dom then some (i, e.f ⟨i, h⟩) else none

open Classical in
/-- The positions of the first list which are not matched. -/
def freeP : List (Fin A.length) := (List.finRange A.length).filter fun i => i ∉ e.dom
open Classical in
/-- The positions of the second list which are not matched. -/
def freeN : List (Fin N.length) := (List.finRange N.length).filter fun j => j ∉ Set.range e.f

/-- The letters of the first list which are not matched. -/
def restP : List O := e.freeP.map A.get
/-- The letters of the second list which are not matched. -/
def restN : List O := e.freeN.map N.get

variable {e} in
theorem mem_pairs {i : Fin A.length} {j : Fin N.length} : (i, j) ∈ e.pairs ↔ ∃ hi : i ∈ e.dom, e.f ⟨i, hi⟩ = j := by
  classical
  simp only [pairs, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i', h⟩
    split_ifs at h with hi
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨hi, h⟩
  · rintro ⟨hi, h⟩
    exact ⟨i, by rw [dif_pos hi, h]⟩

open Classical in
theorem pairs_map_fst : e.pairs.map Prod.fst = (List.finRange A.length).filter fun i => i ∈ e.dom := by
  unfold pairs
  induction List.finRange A.length with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i ∈ e.dom
    · rw [List.filterMap_cons_some (by rw [dif_pos h]), List.filter_cons_of_pos (by simpa using h), List.map_cons, ih]
    · rw [List.filterMap_cons_none (by rw [dif_neg h]), List.filter_cons_of_neg (by simpa using h), ih]

theorem mem_fst {i : Fin A.length} : i ∈ e.pairs.map Prod.fst ↔ i ∈ e.dom := by
  classical
  rw [pairs_map_fst]; simp

theorem mem_snd {j : Fin N.length} : j ∈ e.pairs.map Prod.snd ↔ j ∈ Set.range e.f := by
  constructor
  · intro h
    obtain ⟨⟨i, j'⟩, h1, rfl⟩ := List.mem_map.1 h
    obtain ⟨hi, h2⟩ := mem_pairs.1 h1
    exact ⟨_, h2⟩
  · rintro ⟨⟨i, hi⟩, rfl⟩
    exact List.mem_map.2 ⟨(i, _), mem_pairs.2 ⟨hi, rfl⟩, rfl⟩

/-- The pairs are a matching of the lists of all positions. -/
theorem nodup_pairs_snd : (e.pairs.map Prod.snd).Nodup := by
  classical
  have h1 : (e.pairs.map Prod.fst).Nodup := by rw [pairs_map_fst]; exact (List.nodup_finRange _).filter _
  refine (List.nodup_map_iff_inj_on (List.Nodup.of_map _ h1)).2 ?_
  rintro ⟨i, j⟩ h ⟨i', j'⟩ h' (rfl : j = j')
  obtain ⟨hi, h2⟩ := mem_pairs.1 h
  obtain ⟨hi', h3⟩ := mem_pairs.1 h'
  have := e.f.injective (h2.trans h3.symm)
  simp only [Subtype.mk.injEq] at this
  rw [this]

theorem length_pairs : e.pairs.length = e.dom.card := by
  classical
  rw [← List.length_map (f := Prod.fst), pairs_map_fst, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1; ext i; simp

theorem prod_pairs (F : Fin A.length → ℚ) : (e.pairs.map fun z => F z.1).prod = ∏ i : e.dom, F i.1 := by
  classical
  have : (e.pairs.map fun z => F z.1) = (e.pairs.map Prod.fst).map F := by rw [List.map_map]; rfl
  rw [this, pairs_map_fst, ← List.prod_toFinset _ ((List.nodup_finRange _).filter _), Finset.prod_coe_sort e.dom F]
  exact Finset.prod_congr (by ext i; simp) fun _ _ => rfl

end PMatch

theorem pairs_unique {α β : Type*} {A : List α} (hA : A.Nodup) {r r' : List (α × β)} (h : (r.map Prod.fst).Sublist A) (h' : (r'.map Prod.fst).Sublist A)
    (hm : ∀ z, z ∈ r ↔ z ∈ r') : r = r' := by
  induction A generalizing r r' with
  | nil => rw [List.map_eq_nil_iff.1 (List.sublist_nil.1 h), List.map_eq_nil_iff.1 (List.sublist_nil.1 h')]
  | cons a A ih =>
    obtain ⟨ha, hA'⟩ := List.nodup_cons.1 hA
    have key : ∀ {r r' : List (α × β)}, (r.map Prod.fst).Sublist A → (r'.map Prod.fst).Sublist (a :: A) → (∀ z, z ∈ r ↔ z ∈ r') → (r'.map Prod.fst).Sublist A := by
      intro r r' h h' hm
      rcases List.sublist_cons_iff.1 h' with h1 | ⟨s, h1, -⟩
      · exact h1
      · obtain ⟨z, hz, hza⟩ := List.mem_map.1 (h1 ▸ List.mem_cons_self : a ∈ r'.map Prod.fst)
        exact absurd (h.subset (List.mem_map.2 ⟨z, (hm z).2 hz, hza⟩)) ha
    rcases List.sublist_cons_iff.1 h with h1 | ⟨s, h1, h2⟩
    · exact ih hA' h1 (key h1 h' hm) hm
    · rcases List.sublist_cons_iff.1 h' with h3 | ⟨s', h3, h4⟩
      · exact ih hA' (key h3 h fun z => (hm z).symm) h3 hm
      · cases r with
        | nil => simp at h1
        | cons z r =>
          cases r' with
          | nil => simp at h3
          | cons z' r' =>
            simp only [List.map_cons, List.cons.injEq] at h1 h3
            obtain ⟨h5, rfl⟩ := h1
            obtain ⟨h6, rfl⟩ := h3
            have n1 : ∀ y ∈ r, y.1 ≠ a := fun y hy he => ha (he ▸ h2.subset (List.mem_map_of_mem hy))
            have n2 : ∀ y ∈ r', y.1 ≠ a := fun y hy he => ha (he ▸ h4.subset (List.mem_map_of_mem hy))
            have hz : z = z' := by
              rcases List.mem_cons.1 ((hm z).1 List.mem_cons_self) with h | h
              · exact h
              · exact absurd h5 (n2 z h)
            subst hz
            rw [ih hA' h2 h4 fun y => ⟨fun hy => ?_, fun hy => ?_⟩]
            · rcases List.mem_cons.1 ((hm y).1 (List.mem_cons_of_mem _ hy)) with h | h
              · exact absurd (h ▸ h5) (n1 y hy)
              · exact h
            · rcases List.mem_cons.1 ((hm y).2 (List.mem_cons_of_mem _ hy)) with h | h
              · exact absurd (h ▸ h5) (n2 y hy)
              · exact h

/-! ## 3. The labels of the four lists of ends -/

/-- The positions of four lists. -/
abbrev Pos (Nv Pv Nu Pu : List O) : Type := (Fin Nv.length ⊕ Fin Pv.length) ⊕ (Fin Nu.length ⊕ Fin Pu.length)

section
variable (Nv Pv Nu Pu : List O)

/-- The letter at a position. -/
def posL : Pos Nv Pv Nu Pu → O := Sum.elim (Sum.elim Nv.get Pv.get) (Sum.elim Nu.get Pu.get)

def lNv : List (Pos Nv Pv Nu Pu) := (List.finRange _).map fun i => Sum.inl (Sum.inl i)
def lPv : List (Pos Nv Pv Nu Pu) := (List.finRange _).map fun i => Sum.inl (Sum.inr i)
def lNu : List (Pos Nv Pv Nu Pu) := (List.finRange _).map fun i => Sum.inr (Sum.inl i)
def lPu : List (Pos Nv Pv Nu Pu) := (List.finRange _).map fun i => Sum.inr (Sum.inr i)

theorem nodup_labels : (lNv Nv Pv Nu Pu ++ lPv Nv Pv Nu Pu ++ lNu Nv Pv Nu Pu ++ lPu Nv Pv Nu Pu).Nodup := by
  have h : ∀ {α : Type} {n : ℕ} (f : Fin n → α), Injective f → ((List.finRange n).map f).Nodup := fun f hf => (List.nodup_finRange _).map hf
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨List.nodup_append.2 ⟨h _ ?_, h _ ?_, ?_⟩, h _ ?_, ?_⟩, h _ ?_, ?_⟩
  all_goals first
    | (intro a b h; simpa using h)
    | (intro a ha b hb; simp only [lNv, lPv, lNu, lPu, List.mem_append, List.mem_map] at ha hb; aesop)

variable {Nv Pv Nu Pu}

/-- The pairs of positions as pairs of labels. -/
def PMatch.lpairs (e : PMatch Pv Nu) : List (Pos Nv Pv Nu Pu × Pos Nv Pv Nu Pu) := e.pairs.map fun z => (Sum.inl (Sum.inr z.1), Sum.inr (Sum.inl z.2))

variable (Nv Pu) in
/-- **The sign `W(M)` in the Weyl algebra**: it brings the positions `N_v P_v N_u P_u` into the order (pairs `z⁺ z⁻`) `N_u' N_v P_u P_v'`. -/
def PMatch.wsign (V : Vars O) (e : PMatch Pv Nu) : ℚ :=
  koszul (fun x => V.odd (posL Nv Pv Nu Pu x)) (lNv Nv Pv Nu Pu ++ lPv Nv Pv Nu Pu ++ lNu Nv Pv Nu Pu ++ lPu Nv Pv Nu Pu)
    ((e.pairs.flatMap fun z => [Sum.inl (Sum.inr z.1), Sum.inr (Sum.inl z.2)]) ++ e.freeN.map (fun j => Sum.inr (Sum.inl j)) ++ lNv Nv Pv Nu Pu ++
      lPu Nv Pv Nu Pu ++ e.freeP.map fun i => Sum.inl (Sum.inr i))

variable (Nv Pu) in
/-- **The sign `K(M)` at a boundary point**: it brings the positions `P_u N_u P_v N_v` into the order (pairs `z⁻ z⁺`) `P_u P_v' N_u' N_v`. -/
def PMatch.ksign (V : Vars O) (e : PMatch Pv Nu) : ℚ :=
  koszul (fun x => V.odd (posL Nv Pv Nu Pu x)) (lPu Nv Pv Nu Pu ++ lNu Nv Pv Nu Pu ++ lPv Nv Pv Nu Pu ++ lNv Nv Pv Nu Pu)
    ((e.pairs.flatMap fun z => [Sum.inr (Sum.inl z.2), Sum.inl (Sum.inr z.1)]) ++ lPu Nv Pv Nu Pu ++ e.freeP.map (fun i => Sum.inl (Sum.inr i)) ++
      e.freeN.map (fun j => Sum.inr (Sum.inl j)) ++ lNv Nv Pv Nu Pu)

theorem PMatch.freeOf_lNu (e : PMatch Pv Nu) :
    freeOf (lNu Nv Pv Nu Pu) (e.lpairs.map Prod.snd) = e.freeN.map fun j => Sum.inr (Sum.inl j) := by
  classical
  unfold freeOf lNu PMatch.freeN
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun j _ => ?_
  have : (Sum.inr (Sum.inl j) : Pos Nv Pv Nu Pu) ∈ e.lpairs.map Prod.snd ↔ j ∈ Set.range e.f := by
    rw [← e.mem_snd, PMatch.lpairs, List.map_map]; simp
  simp only [Function.comp, this]

theorem PMatch.freeOf_lPv (e : PMatch Pv Nu) :
    freeOf (lPv Nv Pv Nu Pu) (e.lpairs.map Prod.fst) = e.freeP.map fun i => Sum.inl (Sum.inr i) := by
  classical
  unfold freeOf lPv PMatch.freeP
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun i _ => ?_
  have : (Sum.inl (Sum.inr i) : Pos Nv Pv Nu Pu) ∈ e.lpairs.map Prod.fst ↔ i ∈ e.dom := by
    rw [← e.mem_fst, PMatch.lpairs, List.map_map]; simp
  simp only [Function.comp, this]

theorem PMatch.isMatching (e : PMatch Pv Nu) : IsMatching (posL Nv Pv Nu Pu) (lPv Nv Pv Nu Pu) (lNu Nv Pv Nu Pu) e.lpairs := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : e.lpairs.map Prod.fst = (e.pairs.map Prod.fst).map fun i => (Sum.inl (Sum.inr i) : Pos Nv Pv Nu Pu) := by
      rw [PMatch.lpairs, List.map_map, List.map_map]; rfl
    rw [this, e.pairs_map_fst]
    exact List.filter_sublist.map _
  · have : e.lpairs.map Prod.snd = (e.pairs.map Prod.snd).map fun i => (Sum.inr (Sum.inl i) : Pos Nv Pv Nu Pu) := by
      rw [PMatch.lpairs, List.map_map, List.map_map]; rfl
    rw [this]
    exact e.nodup_pairs_snd.map fun a b h => by simpa using h
  · intro z hz
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
    exact List.mem_map_of_mem (List.mem_finRange _)
  · intro z hz
    obtain ⟨⟨i, j⟩, hy, rfl⟩ := List.mem_map.1 hz
    obtain ⟨hi, rfl⟩ := PMatch.mem_pairs.1 hy
    exact e.eq ⟨i, hi⟩

theorem pairWord_lpairs (e : PMatch Pv Nu) :
    pairWord (e.lpairs (Nv := Nv) (Pu := Pu)) = e.pairs.flatMap fun z => [Sum.inl (Sum.inr z.1), Sum.inr (Sum.inl z.2)] := by
  rw [pairWord, PMatch.lpairs, List.flatMap_map]

theorem pairWord_lpairs_swap (e : PMatch Pv Nu) :
    pairWord ((e.lpairs (Nv := Nv) (Pu := Pu)).map Prod.swap) = e.pairs.flatMap fun z => [Sum.inr (Sum.inl z.2), Sum.inl (Sum.inr z.1)] := by
  rw [pairWord, PMatch.lpairs, List.map_map, List.flatMap_map]; rfl

theorem PMatch.wsign_eq (e : PMatch Pv Nu) : e.wsign Nv Pu V =
    χ (wickExp V (posL Nv Pv Nu Pu) (lNv Nv Pv Nu Pu) (lPv Nv Pv Nu Pu) (lNu Nv Pv Nu Pu) (lPu Nv Pv Nu Pu) e.lpairs) := by
  rw [PMatch.wsign, koszul_lpar, wickExp, pairWord_lpairs, e.freeOf_lNu, e.freeOf_lPv]

theorem PMatch.ksign_eq (e : PMatch Pv Nu) : e.ksign Nv Pu V =
    χ (faceExp V (posL Nv Pv Nu Pu) (lNv Nv Pv Nu Pu) (lPv Nv Pv Nu Pu) (lNu Nv Pv Nu Pu) (lPu Nv Pv Nu Pu) e.lpairs) := by
  rw [PMatch.ksign, koszul_lpar, faceExp, pairWord_lpairs_swap, e.freeOf_lNu, e.freeOf_lPv]

theorem exists_pmatch {r : List (Pos Nv Pv Nu Pu × Pos Nv Pv Nu Pu)} (h : IsMatching (posL Nv Pv Nu Pu) (lPv Nv Pv Nu Pu) (lNu Nv Pv Nu Pu) r) :
    ∃ e : PMatch Pv Nu, e.lpairs = r := by
  classical
  have hP : (lPv Nv Pv Nu Pu).Nodup := (List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1 (nodup_labels Nv Pv Nu Pu)).1).1).2.1
  have n1 := h.fst.nodup hP
  let e : PMatch Pv Nu :=
    { dom := Finset.univ.filter fun i => ∃ j, ((Sum.inl (Sum.inr i), Sum.inr (Sum.inl j)) : Pos Nv Pv Nu Pu × Pos Nv Pv Nu Pu) ∈ r
      f := ⟨fun i => (Finset.mem_filter.1 i.2).2.choose, fun i i' hii => by
        have a := (Finset.mem_filter.1 i.2).2.choose_spec
        have b := (Finset.mem_filter.1 i'.2).2.choose_spec
        simp only at hii
        rw [hii] at a
        have := List.inj_on_of_nodup_map h.snd a b rfl
        simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, and_true] at this
        exact Subtype.ext this⟩
      eq := fun i => h.letter _ (Finset.mem_filter.1 i.2).2.choose_spec }
  refine ⟨e, pairs_unique hP e.isMatching.fst h.fst fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · obtain ⟨⟨i, j⟩, hy, rfl⟩ := List.mem_map.1 hz
    obtain ⟨hi, rfl⟩ := PMatch.mem_pairs.1 hy
    exact (Finset.mem_filter.1 hi).2.choose_spec
  · obtain ⟨i, -, hi⟩ := List.mem_map.1 (h.fst.subset (List.mem_map_of_mem hz))
    obtain ⟨j, -, hj⟩ := List.mem_map.1 (h.mem z hz)
    have hzz : z = (Sum.inl (Sum.inr i), Sum.inr (Sum.inl j)) := Prod.ext hi.symm hj.symm
    have hd : i ∈ e.dom := Finset.mem_filter.2 ⟨Finset.mem_univ _, j, by rw [← hzz]; exact hz⟩
    have h2 := (Finset.mem_filter.1 hd).2.choose_spec
    have hz' : ((Sum.inl (Sum.inr i), Sum.inr (Sum.inl j)) : Pos Nv Pv Nu Pu × Pos Nv Pv Nu Pu) ∈ r := by rw [← hzz]; exact hz
    have h3 : e.f ⟨i, hd⟩ = j :=
      Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd (List.inj_on_of_nodup_map n1 h2 hz' rfl)))
    exact List.mem_map.2 ⟨(i, j), PMatch.mem_pairs.2 ⟨hd, h3⟩, hzz.symm⟩

theorem lpairs_injective : Injective (PMatch.lpairs (Nv := Nv) (Pv := Pv) (Nu := Nu) (Pu := Pu)) := by
  intro e e' h
  have h1 : e.pairs = e'.pairs := by
    refine List.map_injective_iff.2 (fun a b hab => ?_) h
    simpa [Prod.ext_iff] using hab
  exact PMatch.ext' fun i j => by rw [← PMatch.mem_pairs, ← PMatch.mem_pairs, h1]

/-- The sum over the lists of pairs is the sum over the partial matchings of positions. -/
theorem sum_matchings (F : List (Pos Nv Pv Nu Pu × Pos Nv Pv Nu Pu) → W V) :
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

end

/-- **Wick's theorem** for two normally ordered words with arbitrary lists of letters: the sum over the partial matchings of the positions of `P_v` with the positions of `N_u`. -/
theorem wick (Nv Pv Nu Pu : List O) : word V Nv Pv * word V Nu Pu = ∑ e : PMatch Pv Nu,
    (e.wsign Nv Pu V * ∏ i : e.dom, (V.κ (Pv.get i.1) : ℚ)) • (W.ħ V ^ e.dom.card * word V (e.restN ++ Nv) (Pu ++ e.restP)) := by
  have h := wick_labels (V := V) (ℓ := posL Nv Pv Nu Pu) _ _ _ _ (nodup_labels Nv Pv Nu Pu)
  rw [sum_matchings] at h
  have e1 : ∀ {n : ℕ} (l : List (Fin n)) (φ : Fin n → Pos Nv Pv Nu Pu), qProd V (posL Nv Pv Nu Pu) (l.map φ) = ((l.map fun i => posL Nv Pv Nu Pu (φ i)).map (W.q V)).prod := by
    intro n l φ; rw [qProd, List.map_map, List.map_map]; rfl
  have e2 : ∀ {n : ℕ} (l : List (Fin n)) (φ : Fin n → Pos Nv Pv Nu Pu), pProd V (posL Nv Pv Nu Pu) (l.map φ) = ((l.map fun i => posL Nv Pv Nu Pu (φ i)).map (W.p V)).prod := by
    intro n l φ; rw [pProd, List.map_map, List.map_map]; rfl
  have q1 : qProd V (posL Nv Pv Nu Pu) (lNv Nv Pv Nu Pu) = (Nv.map (W.q V)).prod := by
    rw [lNv, e1]; exact congrArg (fun l => (List.map (W.q V) l).prod) (List.map_get_finRange Nv)
  have q2 : pProd V (posL Nv Pv Nu Pu) (lPv Nv Pv Nu Pu) = (Pv.map (W.p V)).prod := by
    rw [lPv, e2]; exact congrArg (fun l => (List.map (W.p V) l).prod) (List.map_get_finRange Pv)
  have q3 : qProd V (posL Nv Pv Nu Pu) (lNu Nv Pv Nu Pu) = (Nu.map (W.q V)).prod := by
    rw [lNu, e1]; exact congrArg (fun l => (List.map (W.q V) l).prod) (List.map_get_finRange Nu)
  have q4 : pProd V (posL Nv Pv Nu Pu) (lPu Nv Pv Nu Pu) = (Pu.map (W.p V)).prod := by
    rw [lPu, e2]; exact congrArg (fun l => (List.map (W.p V) l).prod) (List.map_get_finRange Pu)
  rw [q1, q2, q3, q4] at h
  refine h.trans (Finset.sum_congr rfl fun e _ => ?_)
  have k1 : kap V (posL Nv Pv Nu Pu) e.lpairs = ∏ i : e.dom, (V.κ (Pv.get i.1) : ℚ) := by
    rw [← e.prod_pairs fun i => (V.κ (Pv.get i) : ℚ), kap, PMatch.lpairs, List.map_map]; rfl
  have k2 : (e.lpairs (Nv := Nv) (Pu := Pu)).length = e.dom.card := by rw [PMatch.lpairs, List.length_map, e.length_pairs]
  rw [k1, k2, e.wsign_eq, e.freeOf_lNu, e.freeOf_lPv, qProd_append, pProd_append, q1, q4, e1, e2]
  simp only [word, List.map_append, List.prod_append]
  rfl

/-- The parity of a list of letters. -/
def parity (V : Vars O) (l : List O) : ZMod 2 := wpar V.π l

theorem wpar_pos {Nv Pv Nu Pu : List O} {n : ℕ} (l : List (Fin n)) (φ : Fin n → Pos Nv Pv Nu Pu) :
    wpar (lpar V (posL Nv Pv Nu Pu)) (l.map φ) = parity V (l.map fun i => posL Nv Pv Nu Pu (φ i)) := by
  rw [wpar, parity, wpar, List.map_map, List.map_map]; rfl

/-- **The sign in the algebra and the sign at a boundary point**: `(-1)^{b(N_v) + b(N_u)} W(M) = -K(M)`, if both words are odd. -/
theorem PMatch.wsign_eq_ksign {Nv Pv Nu Pu : List O} (e : PMatch Pv Nu) (hu : parity V Pu + parity V Nu = 1) (hv : parity V Pv + parity V Nv = 1) :
    χ (parity V Nv) * χ (parity V Nu) * e.wsign Nv Pu V = -e.ksign Nv Pu V := by
  have p1 : wpar (lpar V (posL Nv Pv Nu Pu)) (lNv Nv Pv Nu Pu) = parity V Nv := (wpar_pos _ _).trans (congrArg (parity V) (List.map_get_finRange Nv))
  have p2 : wpar (lpar V (posL Nv Pv Nu Pu)) (lPv Nv Pv Nu Pu) = parity V Pv := (wpar_pos _ _).trans (congrArg (parity V) (List.map_get_finRange Pv))
  have p3 : wpar (lpar V (posL Nv Pv Nu Pu)) (lNu Nv Pv Nu Pu) = parity V Nu := (wpar_pos _ _).trans (congrArg (parity V) (List.map_get_finRange Nu))
  have p4 : wpar (lpar V (posL Nv Pv Nu Pu)) (lPu Nv Pv Nu Pu) = parity V Pu := (wpar_pos _ _).trans (congrArg (parity V) (List.map_get_finRange Pu))
  have h := wickExp_eq_faceExp (nodup_labels Nv Pv Nu Pu) (e.isMatching (Nv := Nv) (Pu := Pu)) (V := V) (by rw [p4, p3, hu]) (by rw [p2, p1, hv])
  rw [p1, p3] at h
  rw [e.wsign_eq, e.ksign_eq, ← χ_add, ← χ_add, h, χ_add, χ_one, neg_one_mul]

end SFT.Weyl
