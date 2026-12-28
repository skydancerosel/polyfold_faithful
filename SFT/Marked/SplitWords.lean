import SFT.Marked.AltWord
import SFT.Algebra.MarkedWords
import SFT.Algebra.MarkedLetters

/-!
# The splittings of a word of forms as sums over the sets of places

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, arXiv math/0010059, 2.2. A word `w` of forms at the marked points is distributed on the two floors of a building. In the algebra the
distributions are the list `splits π w`; for the forms they are the colourings of the places of `w`, with the sign `shuffleExp`. Here the two are compared, for degrees `d i` with the parities `π i`.

* `placeColour S`: the colouring of the places for a set `S` of places on the lower floor.
* `subword_eq_map`: the subword of a colour is the restriction of the word to the places of that colour.
* `shuffleExp_eq_sum`: the exponent of the shuffle sign as a sum over pairs of places.
* **`sum_splits_colouring`**, **`sum_splits_finset`**: the sum over `splits π w` is the sum over the colourings, and over the sets `S` of places, with `restrictWord w S` on the lower floor.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace SFT.Weyl

variable {τ : Type*}

/-- The subword of the letters at the places of the colour `b`. -/
theorem subword_eq_map : ∀ (w : List τ) (c : Fin w.length → Bool) (b : Bool), subword w c b = ((List.finRange w.length).filter fun i => c i = b).map w.get
  | [], _, _ => rfl
  | x :: w, c, b => by
    have h : (List.finRange (x :: w).length) = 0 :: (List.finRange w.length).map Fin.succ := List.finRange_succ
    rw [h, List.filter_cons, List.filter_map, subword, subword_eq_map w]
    by_cases h0 : c 0 = b
    · simp only [h0, if_true, decide_true, List.map_cons, List.map_map]; rfl
    · simp only [h0, if_false, decide_false, Bool.false_eq_true, List.map_map]; rfl

/-- The length of the subword. -/
theorem length_subword (w : List τ) (c : Fin w.length → Bool) (b : Bool) : (subword w c b).length = (Finset.univ.filter fun i => c i = b).card := by
  rw [subword_eq_map, List.length_map, ← Fintype.card_coe, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), Fintype.card_coe]
  congr 1
  ext i; simp

/-- **The exponent of the shuffle sign** is the sum of `d a * d b` over the places `a < b`, `a` of the colour `false` (lower floor), `b` of the colour `true` (upper floor). -/
theorem shuffleExp_eq_sum (d : τ → ℕ) : ∀ (w : List τ) (c : Fin w.length → Bool),
    shuffleExp d w c = ∑ a, ∑ b, if a < b ∧ c a = false ∧ c b = true then d (w.get a) * d (w.get b) else 0
  | [], _ => rfl
  | x :: w, c => by
    have hs : ∀ (w : List τ) (c : Fin w.length → Bool), wordDeg d (subword w c true) = ∑ b, if c b = true then d (w.get b) else 0 := by
      intro w
      induction w with
      | nil => intro c; rfl
      | cons y w ih =>
        intro c
        refine Eq.trans ?_ (Fin.sum_univ_succ (n := w.length) fun b : Fin (w.length + 1) => if c b = true then d ((y :: w).get b) else 0).symm
        have := ih fun j => c j.succ
        rw [subword]
        by_cases h : c 0 = true
        · rw [if_pos h, wordDeg_cons, this]; exact congrArg₂ (· + ·) (if_pos h).symm rfl
        · rw [if_neg h, this]; exact (zero_add _).symm.trans (congrArg₂ (· + ·) (if_neg h).symm rfl)
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := w.length) fun a : Fin (w.length + 1) => ∑ b : Fin (w.length + 1), if a < b ∧ c a = false ∧ c b = true then d ((x :: w).get a) * d ((x :: w).get b) else 0).symm
    rw [shuffleExp, shuffleExp_eq_sum d w, hs]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun a _ => ?_)
    · refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
      by_cases h : c 0 = true
      · simp [h]
      · have h' : c 0 = false := by simpa using h
        simp only [h', lt_self_iff_false, false_and, if_false, zero_add, reduceCtorEq, Fin.succ_pos, true_and, Finset.mul_sum, mul_ite, mul_zero]; rfl
    · refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
      simp only [Fin.not_lt_zero, false_and, if_false, zero_add, Fin.succ_lt_succ_iff]; rfl

variable {π : τ → ZMod 2} {d : τ → ℕ}

theorem wpar_eq_wordDeg (hd : ∀ i, π i = d i) (w : List τ) : wpar π w = (wordDeg d w : ZMod 2) := by
  induction w with
  | nil => simp
  | cons x w ih => rw [wpar_cons, wordDeg_cons, Nat.cast_add, hd, ih]

/-- **The splittings of a word are the colourings of its places**: the colour `false` is the lower floor `v`, the colour `true` the upper floor `u`; the sign brings `w` into the order `w'' w'`, the letters of `u` first. -/
theorem sum_splits_colouring {M : Type*} [AddCommMonoid M] (hd : ∀ i, π i = d i) : ∀ (w : List τ) (F : List τ → List τ → ZMod 2 → M),
    ((splits π w).map fun s => F s.1 s.2.1 s.2.2).sum = ∑ c : Fin w.length → Bool, F (subword w c false) (subword w c true) (shuffleExp d w c)
  | [], F => by
    refine Eq.trans ?_ (Fintype.sum_unique (ι := Fin 0 → Bool) fun c => F (subword [] c false) (subword [] c true) (shuffleExp d [] c)).symm
    simp [splits, subword, shuffleExp]
  | x :: w, F => by
    refine Eq.trans ?_ (Equiv.sum_comp (Fin.consEquiv fun _ : Fin (w.length + 1) => Bool) fun c : Fin (w.length + 1) → Bool =>
      F (subword (x :: w) c false) (subword (x :: w) c true) (shuffleExp d (x :: w) c))
    rw [splits, List.map_append, List.sum_append, List.map_map, List.map_map, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine (sum_splits_colouring hd w fun a b ε => F a (x :: b) ε).trans (Finset.sum_congr rfl fun c _ => ?_)
      change _ = F (subword w c false) (x :: subword w c true) ((0 + shuffleExp d w c : ℕ) : ZMod 2)
      rw [zero_add]
    · refine (sum_splits_colouring hd w fun a b ε => F (x :: a) b (ε + π x * wpar π b)).trans (Finset.sum_congr rfl fun c _ => ?_)
      change _ = F (x :: subword w c false) (subword w c true) ((d x * wordDeg d (subword w c true) + shuffleExp d w c : ℕ) : ZMod 2)
      rw [wpar_eq_wordDeg hd, hd, Nat.cast_add, Nat.cast_mul, add_comm]

/-- The colouring for a set `S` of places: the places in `S` lie on the lower floor. -/
def placeColour {r : ℕ} (S : Finset (Fin r)) (i : Fin r) : Bool := decide (i ∉ S)

/-- **The restriction of a word to a set of places.** -/
def restrictWord (w : List τ) (S : Finset (Fin w.length)) : List τ := ((List.finRange w.length).filter fun i => i ∈ S).map w.get

theorem subword_placeColour_false (w : List τ) (S : Finset (Fin w.length)) : subword w (placeColour S) false = restrictWord w S := by
  rw [subword_eq_map, restrictWord]
  exact congrArg _ (List.filter_congr fun i _ => by simp [placeColour])

theorem subword_placeColour_true (w : List τ) (S : Finset (Fin w.length)) : subword w (placeColour S) true = restrictWord w Sᶜ := by
  rw [subword_eq_map, restrictWord]
  exact congrArg _ (List.filter_congr fun i _ => by simp [placeColour])

theorem length_restrictWord (w : List τ) (S : Finset (Fin w.length)) : (restrictWord w S).length = S.card := by
  rw [← subword_placeColour_false, length_subword]; congr 1; ext i; simp [placeColour]

/-- The exponent `ε(S)`, for the places `S` on the lower floor. -/
theorem shuffleExp_placeColour (w : List τ) (S : Finset (Fin w.length)) :
    shuffleExp d w (placeColour S) = ∑ a ∈ S, ∑ b ∈ Sᶜ, if a < b then d (w.get a) * d (w.get b) else 0 := by
  rw [shuffleExp_eq_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have h2 : ∑ a ∈ Finset.univ.filter (· ∉ S), ∑ b, (if a < b ∧ placeColour S a = false ∧ placeColour S b = true then d (w.get a) * d (w.get b) else 0) = 0 :=
    Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => if_neg fun h => (Finset.mem_filter.1 ha).2 (by simpa [placeColour] using h.2.1)
  rw [h2, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Sᶜ)]
  have h3 : ∑ b ∈ Finset.univ.filter (· ∉ Sᶜ), (if a < b ∧ placeColour S a = false ∧ placeColour S b = true then d (w.get a) * d (w.get b) else 0) = 0 :=
    Finset.sum_eq_zero fun b hb => if_neg fun h => (Finset.mem_filter.1 hb).2 (by simpa [placeColour] using h.2.2)
  rw [h3, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun b hb => if_congr ?_ rfl rfl
  have hb' : b ∉ S := Finset.mem_compl.1 hb
  simp [placeColour, ha, hb']

/-- **The splittings of a word are the sets of places**: `restrictWord w S` on the lower floor, `restrictWord w Sᶜ` on the upper floor. -/
theorem sum_splits_finset {M : Type*} [AddCommMonoid M] (hd : ∀ i, π i = d i) (w : List τ) (F : List τ → List τ → ZMod 2 → M) :
    ((splits π w).map fun s => F s.1 s.2.1 s.2.2).sum = ∑ S : Finset (Fin w.length), F (restrictWord w S) (restrictWord w Sᶜ) (shuffleExp d w (placeColour S)) := by
  let e : Finset (Fin w.length) ≃ (Fin w.length → Bool) := ⟨placeColour, fun c => Finset.univ.filter fun i => c i = false, fun S => by ext i; simp [placeColour], fun c => by funext i; simp [placeColour]⟩
  rw [sum_splits_colouring hd, ← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun S _ => by
    change F (subword w (placeColour S) false) (subword w (placeColour S) true) _ = _
    rw [subword_placeColour_false, subword_placeColour_true]; rfl

end SFT.Weyl
