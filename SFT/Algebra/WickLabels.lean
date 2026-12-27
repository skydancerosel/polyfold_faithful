import SFT.Algebra.Koszul
import SFT.Algebra.WeylRelations
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Module
import Mathlib.Tactic.ReduceModChar

/-!
# Wick's theorem for words with labelled letters

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2: the product of two monomials of the Weyl algebra is the sum over the ways to contract variables `p_γ` of the left factor with variables `q_γ` of the right factor. Each contraction gives a factor `κ_γ ħ`.

The ends are labels `x : L` with letters `ℓ x`; different labels can have the same letter. A partial matching is the list `r` of its pairs `(z⁺, z⁻)`, in the order of the left word.

* `matchings ℓ P N`: the partial matchings of the words `P`, `N`, and `IsMatching`, `mem_matchings`, `nodup_matchings`.
* `freeOf`: the letters of a word which are not contracted; `pairWord r = z₁⁺ z₁⁻ z₂⁺ z₂⁻ …`.
* `prod_p_mul_prod_q`: `p^P q^N = ∑_r ± ∏ κ ħ^{|r|} q^{N'} p^{P'}`.
* **`wick_labels`**: the product `q^{N_v} p^{P_v} · q^{N_u} p^{P_u}` for arbitrary words; the sign brings `N_v P_v N_u P_u` into the order (pairs) `N_u' N_v P_u P_v'`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

variable {O : Type*} {V : Vars O} {L : Type*} (ℓ : L → O)

open Classical in
/-- The parity of a letter. -/
def Vars.π (V : Vars O) (o : O) : ZMod 2 := if V.odd o then 1 else 0

theorem sgn_eq_χ (o o' : O) : sgn V o o' = χ (V.π o * V.π o') := by
  unfold sgn Vars.π
  by_cases a : V.odd o <;> by_cases b : V.odd o' <;> simp [a, b]

variable (V) in
/-- The product of the variables `q` of a word. -/
def qProd (l : List L) : W V := (l.map fun x => W.q V (ℓ x)).prod
variable (V) in
/-- The product of the variables `p` of a word. -/
def pProd (l : List L) : W V := (l.map fun x => W.p V (ℓ x)).prod

@[simp] theorem qProd_nil : qProd V ℓ [] = 1 := rfl
@[simp] theorem pProd_nil : pProd V ℓ [] = 1 := rfl
@[simp] theorem qProd_cons (x : L) (l : List L) : qProd V ℓ (x :: l) = W.q V (ℓ x) * qProd V ℓ l := by simp [qProd]
@[simp] theorem pProd_cons (x : L) (l : List L) : pProd V ℓ (x :: l) = W.p V (ℓ x) * pProd V ℓ l := by simp [pProd]
theorem qProd_append (s t : List L) : qProd V ℓ (s ++ t) = qProd V ℓ s * qProd V ℓ t := by simp [qProd]
theorem pProd_append (s t : List L) : pProd V ℓ (s ++ t) = pProd V ℓ s * pProd V ℓ t := by simp [pProd]

variable (V) in
/-- The parity of a label. -/
def lpar (x : L) : ZMod 2 := V.π (ℓ x)

/-- The exchange of `q_a` with a word. -/
theorem q_mul_qProd (a : L) (l : List L) : W.q V (ℓ a) * qProd V ℓ l = χ (lpar V ℓ a * wpar (lpar V ℓ) l) • (qProd V ℓ l * W.q V (ℓ a)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [qProd_cons, ← mul_assoc, W.qq, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, sgn_eq_χ, ← χ_add, wpar_cons, mul_add, mul_assoc]
    rfl

theorem p_mul_pProd (a : L) (l : List L) : W.p V (ℓ a) * pProd V ℓ l = χ (lpar V ℓ a * wpar (lpar V ℓ) l) • (pProd V ℓ l * W.p V (ℓ a)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [pProd_cons, ← mul_assoc, W.pp, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, sgn_eq_χ, ← χ_add, wpar_cons, mul_add, mul_assoc]
    rfl

/-- The exchange of two words in `q`. -/
theorem qProd_mul_qProd (s t : List L) : qProd V ℓ s * qProd V ℓ t = χ (wpar (lpar V ℓ) s * wpar (lpar V ℓ) t) • (qProd V ℓ t * qProd V ℓ s) := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [qProd_cons, mul_assoc, ih, mul_smul_comm, ← mul_assoc, q_mul_qProd, smul_mul_assoc, smul_smul, ← χ_add, wpar_cons, add_mul, mul_assoc, add_comm]

/-- The exchange of two words in `p`. -/
theorem pProd_mul_pProd (s t : List L) : pProd V ℓ s * pProd V ℓ t = χ (wpar (lpar V ℓ) s * wpar (lpar V ℓ) t) • (pProd V ℓ t * pProd V ℓ s) := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [pProd_cons, mul_assoc, ih, mul_smul_comm, ← mul_assoc, p_mul_pProd, smul_mul_assoc, smul_smul, ← χ_add, wpar_cons, add_mul, mul_assoc, add_comm]

/-! ## 1. One variable `p` and a word in `q` -/

open Classical in
theorem p_mul_qProd (a : L) (M : List L) (hM : M.Nodup) : W.p V (ℓ a) * qProd V ℓ M = χ (lpar V ℓ a * wpar (lpar V ℓ) M) • (qProd V ℓ M * W.p V (ℓ a)) +
    ((M.filter fun b => ℓ a = ℓ b).map fun b => (χ (koszulExp (lpar V ℓ) M (b :: M.erase b)) * V.κ (ℓ a)) • (W.ħ V * qProd V ℓ (M.erase b))).sum := by
  induction M with
  | nil => simp
  | cons c M ih =>
    obtain ⟨hc, hM'⟩ := List.nodup_cons.1 hM
    have e1 : ((M.filter fun b => ℓ a = ℓ b).map fun b => (χ (koszulExp (lpar V ℓ) (c :: M) (b :: (c :: M).erase b)) * V.κ (ℓ a)) • (W.ħ V * qProd V ℓ ((c :: M).erase b))) =
        (M.filter fun b => ℓ a = ℓ b).map fun b => sgn V (ℓ a) (ℓ c) • (W.q V (ℓ c) * ((χ (koszulExp (lpar V ℓ) M (b :: M.erase b)) * V.κ (ℓ a)) • (W.ħ V * qProd V ℓ (M.erase b)))) := by
      refine List.map_congr_left fun b hb => ?_
      obtain ⟨hb1, hb2⟩ := List.mem_filter.1 hb
      have hb2 : ℓ a = ℓ b := by simpa using hb2
      have hcb : c ≠ b := fun h => hc (h ▸ hb1)
      have hp : M.Perm (b :: M.erase b) := List.perm_cons_erase hb1
      have hn1 : (c :: b :: M.erase b).Nodup := (hp.cons c).nodup_iff.1 hM
      have e2 : (c :: M).erase b = c :: M.erase b := List.erase_cons_tail (by simpa using hcb)
      have e3 : koszulExp (lpar V ℓ) (c :: M) (c :: b :: M.erase b) = koszulExp (lpar V ℓ) M (b :: M.erase b) := by
        simpa using koszulExp_append (lpar V ℓ) [c] [] hp (by simpa using hM)
      have e4 : koszulExp (lpar V ℓ) (c :: b :: M.erase b) (b :: c :: M.erase b) = lpar V ℓ c * lpar V ℓ b := by
        have h1 := koszulExp_append (lpar V ℓ) [] (M.erase b) (a := [c, b]) (b := [b, c]) (List.Perm.swap _ _ _) (by simpa using hn1)
        have h2 := koszulExp_swap (lpar V ℓ) (a := [c]) (b := [b]) (by simpa using hcb)
        simp only [List.nil_append, List.cons_append, wpar_cons, wpar_nil, add_zero] at h1 h2
        rw [h1, h2]
      rw [e2, koszulExp_trans (lpar V ℓ) (hp.cons c) (List.Perm.swap _ _ _) hM, e3, e4, χ_add, sgn_eq_χ, qProd_cons, mul_smul_comm, smul_smul,
        ← mul_assoc, (W.ħ_comm (W.q V (ℓ c))).eq, mul_assoc]
      congr 1
      · rw [hb2, lpar, lpar, mul_comm (V.π (ℓ b))]; ring
      · rw [mul_assoc]
    have e5 : ∀ l : List L, ∀ f : L → W V, (l.map fun b => sgn V (ℓ a) (ℓ c) • (W.q V (ℓ c) * f b)).sum = sgn V (ℓ a) (ℓ c) • (W.q V (ℓ c) * (l.map f).sum) := by
      intro l f
      rw [← List.sum_map_mul_left, List.smul_sum, List.map_map]; rfl
    have hs : sgn V (ℓ a) (ℓ c) * χ (lpar V ℓ a * wpar (lpar V ℓ) M) = χ (lpar V ℓ a * wpar (lpar V ℓ) (c :: M)) := by
      rw [sgn_eq_χ, ← χ_add, wpar_cons, mul_add]; rfl
    by_cases h : ℓ a = ℓ c
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, e1, e5, List.erase_cons_head, koszulExp_self _ hM, qProd_cons, ← mul_assoc]
      rw [show W.p V (ℓ a) * W.q V (ℓ c) = sgn V (ℓ a) (ℓ c) • (W.q V (ℓ c) * W.p V (ℓ a)) + (V.κ (ℓ a) : ℚ) • W.ħ V by rw [← h]; exact W.p_mul_q_self _]
      rw [add_mul, smul_mul_assoc, mul_assoc, ih hM', mul_add, smul_add, mul_smul_comm, smul_smul, hs, smul_mul_assoc, χ_zero, one_mul, mul_assoc]
      abel
    · rw [List.filter_cons_of_neg (by simpa using h), e1, e5, qProd_cons, ← mul_assoc, W.p_mul_q_of_ne h, smul_mul_assoc, mul_assoc, ih hM', mul_add, smul_add,
        mul_smul_comm, smul_smul, hs, mul_assoc]

/-! ## 2. Partial matchings -/

open Classical in
/-- The letters of `M` which do not occur in `u`. -/
def freeOf (M u : List L) : List L := M.filter fun x => x ∉ u

/-- The word `z₁⁺ z₁⁻ z₂⁺ z₂⁻ …` of the pairs. -/
def pairWord (r : List (L × L)) : List L := r.flatMap fun z => [z.1, z.2]

@[simp] theorem pairWord_nil : pairWord ([] : List (L × L)) = [] := rfl
@[simp] theorem pairWord_cons (z : L × L) (r : List (L × L)) : pairWord (z :: r) = z.1 :: z.2 :: pairWord r := by simp [pairWord]

open Classical in
/-- The partial matchings of the words `A` and `N`: lists of pairs of labels with the same letter. -/
def matchings : List L → List L → List (List (L × L))
  | [], _ => [[]]
  | a :: A, N => (matchings A N).flatMap fun r => r :: ((freeOf N (r.map Prod.snd)).filter fun b => ℓ a = ℓ b).map fun b => (a, b) :: r

/-- The lists of pairs which are partial matchings. -/
structure IsMatching (A N : List L) (r : List (L × L)) : Prop where
  fst : (r.map Prod.fst).Sublist A
  snd : (r.map Prod.snd).Nodup
  mem : ∀ z ∈ r, z.2 ∈ N
  letter : ∀ z ∈ r, ℓ z.1 = ℓ z.2

variable {ℓ}

theorem mem_freeOf {M u : List L} {x : L} : x ∈ freeOf M u ↔ x ∈ M ∧ x ∉ u := by simp [freeOf]

theorem mem_matchings {A N : List L} (hA : A.Nodup) {r : List (L × L)} : r ∈ matchings ℓ A N ↔ IsMatching ℓ A N r := by
  induction A generalizing r with
  | nil =>
    simp only [matchings, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨by simp, by simp, by simp, by simp⟩
    · intro h; simpa using h.fst
  | cons a A ih =>
    obtain ⟨ha, hA'⟩ := List.nodup_cons.1 hA
    simp only [matchings, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_filter, mem_freeOf]
    constructor
    · rintro ⟨r', h, rfl | ⟨b, ⟨⟨hb1, hb2⟩, hb3⟩, rfl⟩⟩
      · have h1 := (ih hA').1 h
        exact ⟨h1.fst.cons _, h1.snd, h1.mem, h1.letter⟩
      · have h1 := (ih hA').1 h
        refine ⟨by simpa using h1.fst, by simpa using ⟨by simpa using hb2, h1.snd⟩, ?_, ?_⟩
        · rintro z (_ | ⟨_, hz⟩); exacts [hb1, h1.mem z hz]
        · rintro z (_ | ⟨_, hz⟩); exacts [by simpa using hb3, h1.letter z hz]
    · intro h
      rcases List.sublist_cons_iff.1 h.fst with h1 | ⟨s, h1, h2⟩
      · exact ⟨r, (ih hA').2 ⟨h1, h.snd, h.mem, h.letter⟩, Or.inl rfl⟩
      · cases r with
        | nil => simp at h1
        | cons z r =>
          simp only [List.map_cons, List.cons.injEq] at h1
          obtain ⟨h3, rfl⟩ := h1
          have h4 : z.2 ∉ r.map Prod.snd ∧ (r.map Prod.snd).Nodup := by simpa using h.snd
          refine ⟨r, (ih hA').2 ⟨h2, h4.2, fun y hy => h.mem y (List.mem_cons_of_mem _ hy), fun y hy => h.letter y (List.mem_cons_of_mem _ hy)⟩,
            Or.inr ⟨z.2, ⟨⟨h.mem z List.mem_cons_self, by simpa using h4.1⟩, by simpa [← h3] using h.letter z List.mem_cons_self⟩, by rw [← h3]⟩⟩

theorem nodup_matchings {A N : List L} (hA : A.Nodup) (hN : N.Nodup) : (matchings ℓ A N).Nodup := by
  classical
  induction A with
  | nil => simp [matchings]
  | cons a A ih =>
    obtain ⟨ha, hA'⟩ := List.nodup_cons.1 hA
    have hn : ∀ r ∈ matchings ℓ A N, ∀ b, (a, b) ∉ r := fun r hr b h =>
      ha (((mem_matchings hA').1 hr).fst.subset (List.mem_map_of_mem (f := Prod.fst) h))
    rw [matchings, List.nodup_flatMap]
    refine ⟨fun r hr => List.nodup_cons.2 ⟨?_, ?_⟩, (ih hA').pairwise_of_forall_ne fun r hr r' hr' hne => ?_⟩
    · simp only [List.mem_map, not_exists, not_and]
      intro b _ h
      exact hn r hr b (h ▸ List.mem_cons_self)
    · exact ((hN.filter _).filter _).map fun b b' h => by simpa using h
    · intro s hs hs'
      simp only [List.mem_cons, List.mem_map] at hs hs'
      rcases hs with rfl | ⟨b, -, rfl⟩ <;> rcases hs' with h | ⟨b', -, h⟩
      · exact hne h
      · exact hn _ hr b' (h ▸ List.mem_cons_self)
      · exact hn _ hr' b (h ▸ List.mem_cons_self)
      · exact hne (List.cons.inj h).2.symm

theorem freeOf_perm {M u : List L} (hM : M.Nodup) (hu : u.Nodup) (h : u ⊆ M) : (u ++ freeOf M u).Perm M := by
  classical
  have h1 : (M.filter fun x => x ∈ u).Perm u :=
    (List.perm_ext_iff_of_nodup (hM.filter _) hu).2 fun x => by simpa using fun hx => h hx
  refine (h1.symm.append_right _).trans ?_
  have := List.filter_append_perm (fun x => decide (x ∈ u)) M
  simpa [freeOf] using this

theorem pairWord_perm (r : List (L × L)) : (pairWord r).Perm (r.map Prod.fst ++ r.map Prod.snd) := by
  induction r with
  | nil => simp
  | cons z r ih =>
    rw [pairWord_cons, List.map_cons, List.map_cons, List.cons_append]
    exact ((ih.cons z.2).trans List.perm_middle.symm).cons z.1

/-- The uncontracted letters and the pairs are all letters. -/
theorem IsMatching.perm {A N : List L} {r : List (L × L)} (h : IsMatching ℓ A N r) (hn : (A ++ N).Nodup) :
    (pairWord r ++ freeOf N (r.map Prod.snd) ++ freeOf A (r.map Prod.fst)).Perm (A ++ N) := by
  obtain ⟨hA, hN, -⟩ := List.nodup_append.1 hn
  have h1 := freeOf_perm hA (h.fst.nodup hA) h.fst.subset
  have h2 := freeOf_perm hN h.snd fun x hx => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx; exact h.mem z hz
  have h3 := h1.append h2
  refine List.Perm.trans ?_ h3
  refine ((pairWord_perm r).append_right _ |>.append_right _).trans ?_
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  abel

variable (V) in
theorem wpar_pairWord {r : List (L × L)} (h : ∀ z ∈ r, ℓ z.1 = ℓ z.2) : wpar (lpar V ℓ) (pairWord r) = 0 := by
  induction r with
  | nil => simp
  | cons z r ih =>
    rw [pairWord_cons, wpar_cons, wpar_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy), add_zero, lpar, lpar, h z List.mem_cons_self, zmod_two_self]

open Classical in
theorem freeOf_cons_right {M u : List L} (hM : M.Nodup) (b : L) : freeOf M (b :: u) = (freeOf M u).erase b := by
  classical
  rw [freeOf, freeOf, (hM.filter _).erase_eq_filter, List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  by_cases h1 : x = b <;> by_cases h2 : x ∈ u <;> simp [h1, h2]

theorem freeOf_cons_left_of_mem {M u : List L} {a : L} (h : a ∈ u) : freeOf (a :: M) u = freeOf M u := by
  classical
  exact List.filter_cons_of_neg (by simpa using h)

theorem freeOf_cons_left_of_notMem {M u : List L} {a : L} (h : a ∉ u) : freeOf (a :: M) u = a :: freeOf M u := by
  classical
  exact List.filter_cons_of_pos (by simpa using h)

theorem freeOf_cons_of_notMem {M u : List L} {a : L} (h : a ∉ M) : freeOf M (a :: u) = freeOf M u := by
  classical
  refine List.filter_congr fun x hx => ?_
  have : x ≠ a := fun h' => h (h' ▸ hx)
  simp [this]

/-! ## 3. The product `p^A q^N` -/

variable (V) (ℓ)

/-- The product of the covering numbers of the pairs. -/
def kap (r : List (L × L)) : ℚ := (r.map fun z => (V.κ (ℓ z.1) : ℚ)).prod

/-- The term of a partial matching in `p^A q^N`. -/
def wickTerm (A N : List L) (r : List (L × L)) : W V :=
  (χ (koszulExp (lpar V ℓ) (A ++ N) (pairWord r ++ freeOf N (r.map Prod.snd) ++ freeOf A (r.map Prod.fst))) * kap V ℓ r) •
    (W.ħ V ^ r.length * (qProd V ℓ (freeOf N (r.map Prod.snd)) * pProd V ℓ (freeOf A (r.map Prod.fst))))

variable {V} {ℓ}

theorem koszulExp_none {a : L} {K F R S : List L} (hF : wpar (lpar V ℓ) F = 0) (h : (F ++ R ++ S).Perm K) (hn : (a :: K).Nodup) :
    koszulExp (lpar V ℓ) (a :: K) (F ++ R ++ a :: S) = koszulExp (lpar V ℓ) K (F ++ R ++ S) + lpar V ℓ a * wpar (lpar V ℓ) R := by
  obtain ⟨ρ, hρ⟩ := exists_rank (a :: K)
  obtain ⟨ha, hK⟩ := List.nodup_cons.1 hn
  have hp : (a :: K).Perm (F ++ R ++ a :: S) := (h.symm.cons a).trans List.perm_middle.symm
  have hne : ∀ X : List L, X ⊆ F ++ R ++ S → ∀ y ∈ X, ρ a ≠ ρ y := fun X hX y hy he =>
    ha (hρ a List.mem_cons_self y (List.mem_cons_of_mem _ (h.subset (hX hy))) he ▸ h.subset (hX hy))
  rw [koszulExp_eq _ ρ hp hn hρ, koszulExp_eq _ ρ h.symm hK fun x hx y hy => hρ x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)]
  have h1 := cr_swap (lpar V ℓ) ρ a F (hne F (by intro x hx; simp [hx]))
  have h2 := cr_swap (lpar V ℓ) ρ a R (hne R (by intro x hx; simp [hx]))
  have h3 : ∀ X, cross (lpar V ℓ) ρ X (a :: S) = cross (lpar V ℓ) ρ X [a] + cross (lpar V ℓ) ρ X S := fun X => cross_append_right _ _ X [a] S
  rw [hF, mul_zero] at h1
  rw [invs_cons, ← cr_perm (lpar V ℓ) ρ a h]
  simp only [invs_append, cross_append_left, h3, invs_cons, cr_append]
  linear_combination h1 + h2 + zmod_two_self (cr (lpar V ℓ) ρ a S)

theorem koszulExp_some {a b : L} {K F R R' S : List L} (hF : wpar (lpar V ℓ) F = 0) (h : (F ++ R ++ S).Perm K) (hn : (a :: K).Nodup)
    (hR : R.Perm (b :: R')) :
    koszulExp (lpar V ℓ) (a :: K) (a :: b :: F ++ R' ++ S) = koszulExp (lpar V ℓ) K (F ++ R ++ S) + koszulExp (lpar V ℓ) R (b :: R') := by
  obtain ⟨ρ, hρ⟩ := exists_rank (a :: K)
  obtain ⟨ha, hK⟩ := List.nodup_cons.1 hn
  have hp1 : K.Perm (b :: F ++ R' ++ S) := h.symm.trans (((hR.append_left F).trans List.perm_middle).append_right S)
  have hρ' : ∀ x ∈ K, ∀ y ∈ K, ρ x = ρ y → x = y := fun x hx y hy => hρ x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
  have hRK : ∀ x ∈ R, x ∈ K := fun x hx => h.subset (by simp [hx])
  have hFRS := h.nodup_iff.2 hK
  have hRn : R.Nodup := (List.nodup_append.1 (List.nodup_append.1 hFRS).1).2.1
  rw [List.cons_append, List.cons_append, koszulExp_eq _ ρ (hp1.cons a) hn hρ, koszulExp_eq _ ρ h.symm hK hρ', koszulExp_eq _ ρ hR hRn fun x hx y hy => hρ' x (hRK x hx) y (hRK y hy)]
  have hbR : b ∈ R := hR.symm.subset List.mem_cons_self
  have h1 := cr_swap (lpar V ℓ) ρ b F fun y hy he => by
    have := hρ' b (hRK b hbR) y (h.subset (by simp [hy])) he
    exact List.disjoint_of_nodup_append (List.nodup_append.1 hFRS).1 hy (this ▸ hbR)
  rw [hF, mul_zero] at h1
  have h3 : ∀ X, cross (lpar V ℓ) ρ X (b :: R') = cross (lpar V ℓ) ρ X [b] + cross (lpar V ℓ) ρ X R' := fun X => cross_append_right _ _ X [b] R'
  rw [invs_cons, invs_cons, ← cr_perm (lpar V ℓ) ρ a hp1]
  simp only [List.cons_append, invs_append, cross_append_left, cross_perm (lpar V ℓ) ρ (List.Perm.refl F) hR, cross_perm (lpar V ℓ) ρ hR (List.Perm.refl S), h3, cross_cons_left,
    invs_cons, cr_append]
  linear_combination h1 + zmod_two_self (cr (lpar V ℓ) ρ a K) - zmod_two_self (cross (lpar V ℓ) ρ F [b]) - zmod_two_self (invs (lpar V ℓ) ρ R)

theorem sum_map_flatMap {α β M : Type*} [AddMonoid M] (l : List α) (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

/-- **Wick's theorem for `p^A q^N`.** -/
theorem prod_p_mul_prod_q (A N : List L) (hn : (A ++ N).Nodup) : pProd V ℓ A * qProd V ℓ N = ((matchings ℓ A N).map (wickTerm V ℓ A N)).sum := by
  classical
  induction A with
  | nil =>
    simp [matchings, wickTerm, kap, freeOf, koszulExp_self (lpar V ℓ) (by simpa using hn : N.Nodup)]
  | cons a A ih =>
    obtain ⟨ha, hn'⟩ := List.nodup_cons.1 (by simpa using hn : (a :: (A ++ N)).Nodup)
    obtain ⟨hA, hN, hd⟩ := List.nodup_append.1 hn'
    have haA : a ∉ A := fun h => ha (List.mem_append_left _ h)
    rw [pProd_cons, mul_assoc, ih hn', ← List.sum_map_mul_left, matchings, sum_map_flatMap]
    congr 1
    refine List.map_congr_left fun r hr => ?_
    have hm := (mem_matchings hA).1 hr
    have hp := hm.perm hn'
    have har : a ∉ r.map Prod.fst := fun h => haA (hm.fst.subset h)
    set R := freeOf N (r.map Prod.snd) with hR
    set S := freeOf A (r.map Prod.fst) with hS
    have hRn : R.Nodup := hN.filter _
    have hF := wpar_pairWord V hm.letter
    have e1 : wickTerm V ℓ (a :: A) N r = (χ (koszulExp (lpar V ℓ) (A ++ N) (pairWord r ++ R ++ S)) * kap V ℓ r * χ (lpar V ℓ a * wpar (lpar V ℓ) R)) •
        (W.ħ V ^ r.length * (qProd V ℓ R * (W.p V (ℓ a) * pProd V ℓ S))) := by
      rw [wickTerm, freeOf_cons_left_of_notMem har, ← hR, ← hS, List.cons_append, koszulExp_none hF hp (by simpa using hn), χ_add, pProd_cons]
      congr 1; ring
    have e2 : ∀ b ∈ R.filter fun b => ℓ a = ℓ b, wickTerm V ℓ (a :: A) N ((a, b) :: r) =
        (χ (koszulExp (lpar V ℓ) (A ++ N) (pairWord r ++ R ++ S)) * kap V ℓ r) • (W.ħ V ^ r.length *
          (((χ (koszulExp (lpar V ℓ) R (b :: R.erase b)) * V.κ (ℓ a)) • (W.ħ V * qProd V ℓ (R.erase b))) * pProd V ℓ S)) := by
      intro b hb
      have hbR := (List.mem_filter.1 hb).1
      rw [wickTerm, List.map_cons, List.map_cons, freeOf_cons_left_of_mem List.mem_cons_self, freeOf_cons_of_notMem haA, freeOf_cons_right hN, ← hR, ← hS, pairWord_cons,
        List.cons_append, koszulExp_some hF hp (by simpa using hn) (List.perm_cons_erase hbR), χ_add, smul_mul_assoc, mul_smul_comm, smul_smul, List.length_cons, pow_succ]
      simp only [mul_assoc]
      congr 1
      simp only [kap, List.map_cons, List.prod_cons]; ring
    rw [List.map_cons, List.sum_cons, List.map_map, e1]
    have e3 : ((R.filter fun b => ℓ a = ℓ b).map (wickTerm V ℓ (a :: A) N ∘ fun b => (a, b) :: r)) = (R.filter fun b => ℓ a = ℓ b).map fun b =>
        (χ (koszulExp (lpar V ℓ) (A ++ N) (pairWord r ++ R ++ S)) * kap V ℓ r) • (W.ħ V ^ r.length *
          (((χ (koszulExp (lpar V ℓ) R (b :: R.erase b)) * V.κ (ℓ a)) • (W.ħ V * qProd V ℓ (R.erase b))) * pProd V ℓ S)) := List.map_congr_left e2
    have e4 : ∀ (l : List L) (f : L → W V) (c : ℚ) (x y : W V), (l.map fun b => c • (x * (f b * y))).sum = c • (x * ((l.map f).sum * y)) := by
      intro l f c x y
      rw [← List.sum_map_mul_right, ← List.sum_map_mul_left, List.smul_sum, List.map_map]; rfl
    rw [e3, e4, wickTerm, mul_smul_comm, ← mul_assoc, ← ((W.ħ_comm (W.p V (ℓ a))).pow_left r.length).eq, mul_assoc, ← mul_assoc (W.p V (ℓ a)), p_mul_qProd ℓ a R hRn, add_mul, mul_add,
      smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← hR, ← hS]
    simp only [mul_assoc]

/-! ## 4. The product of two normally ordered words -/

variable (V) (ℓ)

/-- **The sign of a partial matching** in the Weyl algebra: it brings `N_v P_v N_u P_u` into the order (pairs `z⁺ z⁻`) `N_u' N_v P_u P_v'`. -/
def wickExp (Nv Pv Nu Pu : List L) (r : List (L × L)) : ZMod 2 :=
  koszulExp (lpar V ℓ) (Nv ++ Pv ++ Nu ++ Pu) (pairWord r ++ freeOf Nu (r.map Prod.snd) ++ Nv ++ Pu ++ freeOf Pv (r.map Prod.fst))

/-- The sign of the same partial matching at a boundary point: it brings `P_u N_u P_v N_v` into the order (pairs `z⁻ z⁺`) `P_u P_v' N_u' N_v`. -/
def faceExp (Nv Pv Nu Pu : List L) (r : List (L × L)) : ZMod 2 :=
  koszulExp (lpar V ℓ) (Pu ++ Nu ++ Pv ++ Nv) (pairWord (r.map Prod.swap) ++ Pu ++ freeOf Pv (r.map Prod.fst) ++ freeOf Nu (r.map Prod.snd) ++ Nv)

variable {V} {ℓ}

theorem ne_of_rank {ρ : L → ℕ} {a X Y : List L} (hρ : ∀ x ∈ a, ∀ y ∈ a, ρ x = ρ y → x = y) (hX : X ⊆ a) (hY : Y ⊆ a) (h : List.Disjoint X Y) :
    ∀ x ∈ X, ∀ y ∈ Y, ρ x ≠ ρ y := fun x hx y hy he => h hx (hρ x (hX hx) y (hY hy) he ▸ hy)

theorem IsMatching.fst_subset {A N : List L} {r : List (L × L)} (h : IsMatching ℓ A N r) : r.map Prod.fst ⊆ A := h.fst.subset
theorem IsMatching.snd_subset {A N : List L} {r : List (L × L)} (h : IsMatching ℓ A N r) : r.map Prod.snd ⊆ N := fun x hx => by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx; exact h.mem z hz

theorem freeOf_subset (M u : List L) : freeOf M u ⊆ M := fun _ hx => (mem_freeOf.1 hx).1

theorem pairWord_subset {A N : List L} {r : List (L × L)} (h : IsMatching ℓ A N r) : pairWord r ⊆ A ++ N := fun x hx => by
  rcases List.mem_append.1 ((pairWord_perm r).subset hx) with h1 | h1
  · exact List.mem_append_left _ (h.fst_subset h1)
  · exact List.mem_append_right _ (h.snd_subset h1)

theorem wickExp_eq {Nv Pv Nu Pu : List L} (hn : (Nv ++ Pv ++ Nu ++ Pu).Nodup) {r : List (L × L)} (h : IsMatching ℓ Pv Nu r) :
    wickExp V ℓ Nv Pv Nu Pu r = koszulExp (lpar V ℓ) (Pv ++ Nu) (pairWord r ++ freeOf Nu (r.map Prod.snd) ++ freeOf Pv (r.map Prod.fst)) +
      wpar (lpar V ℓ) Nv * wpar (lpar V ℓ) (freeOf Nu (r.map Prod.snd)) + wpar (lpar V ℓ) (freeOf Pv (r.map Prod.fst)) * wpar (lpar V ℓ) Pu := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_rank (Nv ++ Pv ++ Nu ++ Pu)
  have hF := wpar_pairWord V h.letter
  have hFs := pairWord_subset h
  have hRs := freeOf_subset Nu (r.map Prod.snd)
  have hSs := freeOf_subset Pv (r.map Prod.fst)
  have hn1 : (Pv ++ Nu).Nodup := hn.sublist (by simp only [List.append_assoc]; exact (((List.sublist_append_left Nu Pu).append_left Pv)).trans (List.sublist_append_right _ _))
  have hp := h.perm hn1
  unfold wickExp
  set F := pairWord r
  set R := freeOf Nu (r.map Prod.snd)
  set S := freeOf Pv (r.map Prod.fst)
  have hperm : (Nv ++ Pv ++ Nu ++ Pu).Perm (F ++ R ++ Nv ++ Pu ++ S) := by
    have h1 := (hp.symm.append_left Nv).append_right Pu
    rw [← Multiset.coe_eq_coe] at h1 ⊢
    simp only [← Multiset.coe_add] at h1 ⊢
    rw [show (Nv : Multiset L) + Pv + Nu + Pu = Nv + (Pv + Nu) + Pu by abel, h1]; abel
  have d1 : List.Disjoint Nv (Pv ++ Nu) := by
    rw [List.append_assoc, List.append_assoc] at hn
    exact fun x hx hy => (List.disjoint_of_nodup_append hn) hx (by simp only [List.mem_append] at hy ⊢; tauto)
  have d2 : List.Disjoint (Pv ++ Nu) Pu := fun x hx hy => (List.disjoint_of_nodup_append hn) (by simp only [List.mem_append] at hx ⊢; tauto) hy
  have s0 : Nv ⊆ Nv ++ Pv ++ Nu ++ Pu := fun x hx => by simp [hx]
  have s1 : Pv ++ Nu ⊆ Nv ++ Pv ++ Nu ++ Pu := fun x hx => by simp only [List.mem_append] at hx ⊢; tauto
  have s2 : Pu ⊆ Nv ++ Pv ++ Nu ++ Pu := fun x hx => by simp [hx]
  have tR : R ⊆ Pv ++ Nu := fun x hx => List.mem_append_right _ (hRs hx)
  have tS : S ⊆ Pv ++ Nu := fun x hx => List.mem_append_left _ (hSs hx)
  rw [koszulExp_eq _ ρ hperm hn hρ, koszulExp_eq _ ρ hp.symm hn1 fun x hx y hy => hρ x (s1 hx) y (s1 hy)]
  have c1 := cross_swap (lpar V ℓ) ρ Nv F (ne_of_rank hρ s0 (fun x hx => s1 (hFs hx)) fun x hx hy => d1 hx (hFs hy))
  have c2 := cross_swap (lpar V ℓ) ρ Nv R (ne_of_rank hρ s0 (fun x hx => s1 (tR hx)) fun x hx hy => d1 hx (tR hy))
  have c3 := cross_swap (lpar V ℓ) ρ S Pu (ne_of_rank hρ (fun x hx => s1 (tS hx)) s2 fun x hx hy => d2 (tS hx) hy)
  have e1 : cross (lpar V ℓ) ρ Nv (Pv ++ Nu) = cross (lpar V ℓ) ρ Nv (F ++ R ++ S) := cross_perm _ _ (List.Perm.refl _) hp.symm
  have e2 : cross (lpar V ℓ) ρ (Pv ++ Nu) Pu = cross (lpar V ℓ) ρ (F ++ R ++ S) Pu := cross_perm _ _ hp.symm (List.Perm.refl _)
  rw [hF, mul_zero] at c1
  simp only [invs_append, cross_append_left, cross_append_right] at e1 e2 ⊢
  linear_combination (norm := (ring_nf; reduce_mod_char)) c1 + c2 + c3 + e1 + e2

/-- **Wick's theorem** for the product of two normally ordered words with arbitrary letters: the sum over the partial matchings of the ends `P_v` of the left factor with the ends `N_u` of the right factor. -/
theorem wick_labels (Nv Pv Nu Pu : List L) (hn : (Nv ++ Pv ++ Nu ++ Pu).Nodup) :
    (qProd V ℓ Nv * pProd V ℓ Pv) * (qProd V ℓ Nu * pProd V ℓ Pu) = ((matchings ℓ Pv Nu).map fun r =>
      (χ (wickExp V ℓ Nv Pv Nu Pu r) * kap V ℓ r) •
        (W.ħ V ^ r.length * (qProd V ℓ (freeOf Nu (r.map Prod.snd) ++ Nv) * pProd V ℓ (Pu ++ freeOf Pv (r.map Prod.fst))))).sum := by
  have hn1 : (Pv ++ Nu).Nodup := hn.sublist (by simp only [List.append_assoc]; exact (((List.sublist_append_left Nu Pu).append_left Pv)).trans (List.sublist_append_right _ _))
  have e : (qProd V ℓ Nv * pProd V ℓ Pv) * (qProd V ℓ Nu * pProd V ℓ Pu) = qProd V ℓ Nv * (pProd V ℓ Pv * qProd V ℓ Nu) * pProd V ℓ Pu := by simp only [mul_assoc]
  rw [e, prod_p_mul_prod_q Pv Nu hn1, ← List.sum_map_mul_left, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun r hr => ?_
  have h := (mem_matchings (List.nodup_append.1 hn1).1).1 hr
  rw [wickExp_eq hn h, wickTerm, mul_smul_comm, smul_mul_assoc]
  set R := freeOf Nu (r.map Prod.snd)
  set S := freeOf Pv (r.map Prod.fst)
  have e1 : qProd V ℓ Nv * (W.ħ V ^ r.length * (qProd V ℓ R * pProd V ℓ S)) * pProd V ℓ Pu =
      W.ħ V ^ r.length * ((qProd V ℓ Nv * qProd V ℓ R) * (pProd V ℓ S * pProd V ℓ Pu)) := by
    rw [← mul_assoc (qProd V ℓ Nv), ← ((W.ħ_comm (qProd V ℓ Nv)).pow_left r.length).eq]; simp only [mul_assoc]
  rw [e1, qProd_mul_qProd ℓ Nv R, pProd_mul_pProd ℓ S Pu, smul_mul_smul_comm, mul_smul_comm, smul_smul, ← qProd_append, ← pProd_append, χ_add, χ_add]
  congr 1; ring

/-! ## 5. The two signs -/

theorem pairWord_swap_perm (r : List (L × L)) : (pairWord (r.map Prod.swap)).Perm (pairWord r) := by
  induction r with
  | nil => simp
  | cons z r ih =>
    rw [List.map_cons, pairWord_cons, pairWord_cons]
    exact ((ih.cons z.1).cons z.2).trans (List.Perm.swap _ _ _)

theorem invs_pairWord_swap (ρ : L → ℕ) {r : List (L × L)} (h : ∀ z ∈ r, ℓ z.1 = ℓ z.2) (hρ : ∀ z ∈ r, ρ z.1 ≠ ρ z.2) :
    invs (lpar V ℓ) ρ (pairWord r) + invs (lpar V ℓ) ρ (pairWord (r.map Prod.swap)) = wpar (lpar V ℓ) (r.map Prod.fst) := by
  induction r with
  | nil => simp
  | cons z r ih =>
    have h1 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) fun y hy => hρ y (List.mem_cons_of_mem _ hy)
    have h2 := cr_swap (lpar V ℓ) ρ z.1 [z.2] (by simpa using hρ z List.mem_cons_self)
    have h3 : lpar V ℓ z.2 = lpar V ℓ z.1 := by rw [lpar, lpar, h z List.mem_cons_self]
    simp only [cross_cons_left, cross_nil_left, add_zero, wpar_cons, wpar_nil, cr_cons, cr_nil, h3, zmod_two_mul_self] at h2
    simp only [List.map_cons, pairWord_cons, invs_cons, cr_cons, Prod.fst_swap, Prod.snd_swap, wpar_cons, ← h1, cr_perm (lpar V ℓ) ρ _ (pairWord_swap_perm r), h3, zmod_two_mul_self]
    linear_combination (norm := (ring_nf; reduce_mod_char)) h2

/-- **The two signs agree up to the sign `-(-1)^{b(N_v) + b(N_u)}`**, if both words are odd. -/
theorem wickExp_eq_faceExp {Nv Pv Nu Pu : List L} (hn : (Nv ++ Pv ++ Nu ++ Pu).Nodup) {r : List (L × L)} (h : IsMatching ℓ Pv Nu r)
    (hu : wpar (lpar V ℓ) Pu + wpar (lpar V ℓ) Nu = 1) (hv : wpar (lpar V ℓ) Pv + wpar (lpar V ℓ) Nv = 1) :
    wpar (lpar V ℓ) Nv + wpar (lpar V ℓ) Nu + wickExp V ℓ Nv Pv Nu Pu r = 1 + faceExp V ℓ Nv Pv Nu Pu r := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_rank (Nv ++ Pv ++ Nu ++ Pu)
  have hF := wpar_pairWord V h.letter
  have hFs := pairWord_subset h
  have hRs := freeOf_subset Nu (r.map Prod.snd)
  have hSs := freeOf_subset Pv (r.map Prod.fst)
  have hsub : (Pv ++ Nu).Sublist (Nv ++ Pv ++ Nu ++ Pu) := by
    simp only [List.append_assoc]; exact (((List.sublist_append_left Nu Pu).append_left Pv)).trans (List.sublist_append_right _ _)
  have hn1 : (Pv ++ Nu).Nodup := hn.sublist hsub
  obtain ⟨hPn, hNn, hPN⟩ := List.nodup_append.1 hn1
  have hp := h.perm hn1
  have hswap := pairWord_swap_perm r
  have hFF := invs_pairWord_swap (V := V) ρ h.letter fun z hz => ne_of_rank hρ (fun x hx => hsub.subset (List.mem_append_left _ hx))
    (fun x hx => hsub.subset (List.mem_append_right _ hx)) (List.disjoint_of_nodup_append hn1) z.1 (h.fst_subset (List.mem_map_of_mem hz)) z.2 (h.mem z hz)
  have wS := wpar_perm (lpar V ℓ) (freeOf_perm hPn (h.fst.nodup hPn) h.fst_subset)
  have wR := wpar_perm (lpar V ℓ) (freeOf_perm hNn h.snd h.snd_subset)
  have wz : wpar (lpar V ℓ) (r.map Prod.snd) = wpar (lpar V ℓ) (r.map Prod.fst) := by
    unfold wpar
    rw [List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun z hz => by simp only [Function.comp, lpar, h.letter z hz])
  rw [wpar_append] at wS wR
  rw [wz] at wR
  unfold wickExp faceExp
  set F := pairWord r
  set F' := pairWord (r.map Prod.swap)
  set R := freeOf Nu (r.map Prod.snd)
  set S := freeOf Pv (r.map Prod.fst)
  have hperm : (Nv ++ Pv ++ Nu ++ Pu).Perm (F ++ R ++ Nv ++ Pu ++ S) := by
    have h1 := (hp.symm.append_left Nv).append_right Pu
    rw [← Multiset.coe_eq_coe] at h1 ⊢
    simp only [← Multiset.coe_add] at h1 ⊢
    rw [show (Nv : Multiset L) + Pv + Nu + Pu = Nv + (Pv + Nu) + Pu by abel, h1]; abel
  have hsrc : (Nv ++ Pv ++ Nu ++ Pu).Perm (Pu ++ Nu ++ Pv ++ Nv) := by
    rw [← Multiset.coe_eq_coe]; simp only [← Multiset.coe_add]; abel
  have hdst : (F ++ R ++ Nv ++ Pu ++ S).Perm (F' ++ Pu ++ S ++ R ++ Nv) := by
    have h1 := hswap
    rw [← Multiset.coe_eq_coe] at h1 ⊢
    simp only [← Multiset.coe_add] at h1 ⊢
    rw [h1]; abel
  have a0 : Nv ⊆ Nv ++ Pv ++ Nu ++ Pu := fun x hx => by simp [hx]
  have a1 : Pv ⊆ Nv ++ Pv ++ Nu ++ Pu := fun x hx => by simp [hx]
  have a2 : Nu ⊆ Nv ++ Pv ++ Nu ++ Pu := fun x hx => by simp [hx]
  have a3 : Pu ⊆ Nv ++ Pv ++ Nu ++ Pu := fun x hx => by simp [hx]
  obtain ⟨hn3, -, g3⟩ := List.nodup_append.1 hn
  obtain ⟨hn2, -, g2⟩ := List.nodup_append.1 hn3
  obtain ⟨-, -, g1⟩ := List.nodup_append.1 hn2
  have dj : ∀ {X Y : List L}, (∀ x ∈ X, ∀ y ∈ Y, x ≠ y) → List.Disjoint X Y := fun h x hx hy => h x hx x hy rfl
  have dNP : List.Disjoint Nv Pv := dj g1
  have dNN : List.Disjoint Nv Nu := dj fun x hx => g2 x (by simp [hx])
  have dPN : List.Disjoint Pv Nu := dj fun x hx => g2 x (by simp [hx])
  have dNU : List.Disjoint Nv Pu := dj fun x hx => g3 x (by simp [hx])
  have dPU : List.Disjoint Pv Pu := dj fun x hx => g3 x (by simp [hx])
  have dUU : List.Disjoint Nu Pu := dj fun x hx => g3 x (by simp [hx])
  have k1 := cross_swap (lpar V ℓ) ρ Nv Pv (ne_of_rank hρ a0 a1 dNP)
  have k2 := cross_swap (lpar V ℓ) ρ Nv Nu (ne_of_rank hρ a0 a2 dNN)
  have k3 := cross_swap (lpar V ℓ) ρ Nv Pu (ne_of_rank hρ a0 a3 dNU)
  have k4 := cross_swap (lpar V ℓ) ρ Pv Nu (ne_of_rank hρ a1 a2 dPN)
  have k5 := cross_swap (lpar V ℓ) ρ Pv Pu (ne_of_rank hρ a1 a3 dPU)
  have k6 := cross_swap (lpar V ℓ) ρ Nu Pu (ne_of_rank hρ a2 a3 dUU)
  have k7 := cross_swap (lpar V ℓ) ρ R Pu (ne_of_rank hρ (fun x hx => a2 (hRs hx)) a3 fun x hx hy => dUU (hRs hx) hy)
  have k8 := cross_swap (lpar V ℓ) ρ R S (ne_of_rank hρ (fun x hx => a2 (hRs hx)) (fun x hx => a1 (hSs hx)) fun x hx hy => dPN (hSs hy) (hRs hx))
  have k9 := cross_swap (lpar V ℓ) ρ Nv S (ne_of_rank hρ a0 (fun x hx => a1 (hSs hx)) fun x hx hy => dNP hx (hSs hy))
  have cF : ∀ X, cross (lpar V ℓ) ρ F' X = cross (lpar V ℓ) ρ F X := fun X => cross_perm _ _ hswap (List.Perm.refl _)
  rw [koszulExp_eq _ ρ hperm hn hρ, koszulExp_eq _ ρ (hsrc.symm.trans (hperm.trans hdst)) (hsrc.nodup_iff.1 hn) fun x hx y hy =>
    hρ x (hsrc.symm.subset hx) y (hsrc.symm.subset hy)]
  simp only [invs_append, cross_append_left, cF]
  -- the parities of the blocks
  have key : ∀ n p m u z R S : ZMod 2, u + m = 1 → p + n = 1 → z + S = p → z + R = m →
      n + m + (n * p + n * m + n * u + p * m + p * u + m * u) + z + (R * u + R * S + n * u + n * S) = 1 := by decide
  have key' := key _ _ _ _ _ _ _ hu hv wS wR
  linear_combination (norm := (ring_nf; reduce_mod_char)) key' + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k3 + k9 + hFF

end SFT.Weyl
