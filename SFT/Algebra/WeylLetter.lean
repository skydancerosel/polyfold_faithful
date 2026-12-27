import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# The Weyl algebra of one letter

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2: for a periodic orbit there are two variables `q`, `p` of the same parity with the relation `p q ∓ q p = κ ħ`. In this file `ħ = 1`, because the exponent of `ħ` can be found from the exponents of `q` and `p`. The index `(a, b)` stands for `q^a p^b`.

* `evenC`: `q^a p^b · q^{a'} p^{b'} = ∑_k k! C(b,k) C(a',k) q^{a+a'-k} p^{b+b'-k}`, the constants of an even letter for `κ = 1`; `evenC_assoc` is the associative law. It is proved by the action `q ↦ X·`, `p ↦ d/dX` on polynomials, which is faithful.
* `oddC`: the constants of an odd letter for `κ = 1`, with the basis `1, q, p, q p` and `p q = 1 - q p`; `oddC_assoc`.
* **`letterC κ odd`**: the constants for the relation with `κ`; **`letterC_assoc`**.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Finset Polynomial

/-- The number of contractions in the term `l` of the product `i j`. -/
def contr (i j l : ℕ × ℕ) : ℕ := i.2 + j.2 - l.2

/-- The condition that `l` arises from `i`, `j` by contractions. -/
def IsContr (i j l : ℕ × ℕ) : Prop := l.1 + contr i j l = i.1 + j.1 ∧ l.2 ≤ i.2 + j.2

instance (i j l : ℕ × ℕ) : Decidable (IsContr i j l) := inferInstanceAs (Decidable (_ ∧ _))

theorem IsContr.le {i j l : ℕ × ℕ} (h : IsContr i j l) : l ≤ i + j :=
  ⟨by have := h.1; simp only [Prod.fst_add]; omega, h.2⟩

/-! ## 1. An even letter -/

/-- The structure constants of an even letter, `κ = 1`. -/
def evenC (i j l : ℕ × ℕ) : ℚ :=
  if IsContr i j l then ((contr i j l).factorial * i.2.choose (contr i j l) * j.1.choose (contr i j l) : ℕ) else 0

/-- A sum with the structure constants as a sum over the number of contractions. -/
theorem sum_evenC {M : Type*} [AddCommGroup M] [Module ℚ M] (i j : ℕ × ℕ) (F : ℕ × ℕ → M) :
    ∑ l ∈ Iic (i + j), evenC i j l • F l =
      ∑ k ∈ range (i.2 + 1), ((k.factorial * i.2.choose k * j.1.choose k : ℕ) : ℚ) • F (i.1 + j.1 - k, i.2 + j.2 - k) := by
  refine sum_bij_ne_zero (fun l _ _ => contr i j l) ?_ ?_ ?_ ?_
  · intro l _ hl
    have h1 : evenC i j l ≠ 0 := left_ne_zero_of_smul hl
    rw [evenC] at h1
    split_ifs at h1 with h
    · rw [mem_range]
      by_contra hk
      exact h1 (by rw [Nat.choose_eq_zero_of_lt (by omega : i.2 < contr i j l)]; simp)
    · exact absurd rfl h1
  · intro l _ hl l' _ hl' he
    have h1 : IsContr i j l := by by_contra h; exact hl (by simp [evenC, h])
    have h2 : IsContr i j l' := by by_contra h; exact hl' (by simp [evenC, h])
    unfold IsContr contr at *
    exact Prod.ext (by omega) (by omega)
  · intro k hk hne
    have h1 : ((k.factorial * i.2.choose k * j.1.choose k : ℕ) : ℚ) ≠ 0 := left_ne_zero_of_smul hne
    have hk1 : k ≤ i.2 := by simpa [Nat.lt_succ_iff] using hk
    have hk2 : k ≤ j.1 := by
      by_contra h
      exact h1 (by rw [Nat.choose_eq_zero_of_lt (by omega : j.1 < k)]; simp)
    have hc : contr i j (i.1 + j.1 - k, i.2 + j.2 - k) = k := by simp only [contr]; omega
    have hI : IsContr i j (i.1 + j.1 - k, i.2 + j.2 - k) := by
      refine ⟨by rw [hc]; simp only; omega, by simp only; omega⟩
    refine ⟨(i.1 + j.1 - k, i.2 + j.2 - k), mem_Iic.2 hI.le, ?_, hc⟩
    rw [evenC, if_pos hI, hc]; exact hne
  · intro l _ hl
    have h1 : IsContr i j l := by by_contra h; exact hl (by simp [evenC, h])
    have h2 : l = (i.1 + j.1 - contr i j l, i.2 + j.2 - contr i j l) := by
      unfold IsContr contr at *
      exact Prod.ext (by simp only; omega) (by simp only; omega)
    rw [evenC, if_pos h1, ← h2]

/-- The operator `X^a (d/dX)^b` on polynomials. -/
def opE (i : ℕ × ℕ) (f : ℚ[X]) : ℚ[X] := X ^ i.1 * derivative^[i.2] f

theorem opE_opE (i j : ℕ × ℕ) (f : ℚ[X]) : opE i (opE j f) = ∑ l ∈ Iic (i + j), evenC i j l • opE l f := by
  rw [sum_evenC i j fun l => opE l f]
  simp only [opE]
  rw [iterate_derivative_mul, mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hk1 : k ≤ i.2 := by simpa [Nat.lt_succ_iff] using hk
  have e1 : i.2 - (i.2 + 1 - 1 - k) = k := by omega
  have e2 : i.2 + 1 - 1 - k = i.2 - k := by omega
  rw [e1, e2, ← Function.iterate_add_apply, iterate_derivative_X_pow_eq_smul, Nat.choose_symm hk1]
  rcases le_or_gt k j.1 with h | h
  · rw [show i.2 + j.2 - k = i.2 - k + j.2 by omega, show i.1 + j.1 - k = i.1 + (j.1 - k) by omega, pow_add,
      Nat.descFactorial_eq_factorial_mul_choose]
    simp only [nsmul_eq_mul, smul_eq_C_mul, Nat.cast_mul, map_mul, map_natCast]
    ring
  · simp [Nat.choose_eq_zero_of_lt h, Nat.descFactorial_eq_zero_iff_lt.2 h]

/-- The operators `X^a (d/dX)^b` are linearly independent. -/
theorem opE_indep (S : Finset (ℕ × ℕ)) (u : ℕ × ℕ → ℚ) (h : ∀ f, ∑ l ∈ S, u l • opE l f = 0) : ∀ l ∈ S, u l = 0 := by
  suffices H : ∀ b, ∀ l ∈ S, l.2 = b → u l = 0 from fun l hl => H _ l hl rfl
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro l hl hb
    have h1 := congrArg (fun P => P.coeff l.1) (h (X ^ b))
    simp only [finsetSum_coeff, coeff_smul, coeff_zero, smul_eq_mul] at h1
    rw [sum_eq_single l] at h1
    · have h2 : (opE l (X ^ b) : ℚ[X]).coeff l.1 = b.factorial := by
        simp [opE, hb, iterate_derivative_X_pow_eq_smul, Nat.descFactorial_self, coeff_X_pow]
      rw [h2] at h1
      exact (mul_eq_zero.1 h1).resolve_right (by exact_mod_cast b.factorial_ne_zero)
    · intro m hm hml
      rcases lt_trichotomy m.2 b with hlt | heq | hgt
      · rw [ih m.2 hlt m hm rfl, zero_mul]
      · have h3 : m.1 ≠ l.1 := fun h4 => hml (Prod.ext h4 (heq.trans hb.symm))
        simp [opE, heq, iterate_derivative_X_pow_eq_smul, Nat.descFactorial_self, coeff_X_pow, h3.symm]
      · simp [opE, iterate_derivative_X_pow_eq_smul, Nat.descFactorial_eq_zero_iff_lt.2 hgt]
    · exact fun h => absurd hl h

theorem evenC_eq_zero {i j l : ℕ × ℕ} (h : ¬ l ≤ i + j) : evenC i j l = 0 :=
  if_neg fun h' => h h'.le

/-- **The associative law for an even letter.** -/
theorem evenC_assoc (i j k n : ℕ × ℕ) :
    ∑ m ∈ Iic (i + j), evenC i j m * evenC m k n = ∑ m ∈ Iic (j + k), evenC j k m * evenC i m n := by
  have ext1 : ∀ (a b c : ℕ × ℕ) (f : ℚ[X]), a + b ≤ c →
      ∑ l ∈ Iic (a + b), evenC a b l • opE l f = ∑ l ∈ Iic c, evenC a b l • opE l f := fun a b c f hc =>
    sum_subset (Iic_subset_Iic.2 hc) fun l _ hl => by rw [evenC_eq_zero (by simpa using hl), zero_smul]
  by_cases hn : n ∈ Iic (i + j + k)
  · rw [← sub_eq_zero]
    refine opE_indep (Iic (i + j + k)) (fun n => ∑ m ∈ Iic (i + j), evenC i j m * evenC m k n -
      ∑ m ∈ Iic (j + k), evenC j k m * evenC i m n) (fun f => ?_) n hn
    have hL : opE i (opE j (opE k f)) = ∑ n ∈ Iic (i + j + k), (∑ m ∈ Iic (i + j), evenC i j m * evenC m k n) • opE n f := by
      rw [opE_opE]
      simp only [sum_smul]
      rw [sum_comm]
      refine sum_congr rfl fun m hm => ?_
      rw [opE_opE, ext1 m k (i + j + k) f (add_le_add_left (mem_Iic.1 hm) k), smul_sum]
      exact sum_congr rfl fun l _ => smul_smul _ _ _
    have hR : opE i (opE j (opE k f)) = ∑ n ∈ Iic (i + j + k), (∑ m ∈ Iic (j + k), evenC j k m * evenC i m n) • opE n f := by
      have hlin : ∀ (s : Finset (ℕ × ℕ)) (u : ℕ × ℕ → ℚ) (g : ℕ × ℕ → ℚ[X]), opE i (∑ m ∈ s, u m • g m) = ∑ m ∈ s, u m • opE i (g m) := by
        intro s u g
        simp only [opE, iterate_derivative_sum, iterate_derivative_smul, mul_sum, mul_smul_comm]
      rw [opE_opE j k, hlin]
      simp only [sum_smul]
      rw [sum_comm]
      refine sum_congr rfl fun m hm => ?_
      rw [opE_opE, ext1 i m (i + j + k) f (by rw [add_assoc]; exact add_le_add_right (mem_Iic.1 hm) i), smul_sum]
      exact sum_congr rfl fun l _ => smul_smul _ _ _
    simp only [sub_smul, sum_sub_distrib]
    rw [← hL, ← hR, sub_self]
  · rw [mem_Iic] at hn
    rw [sum_eq_zero, sum_eq_zero]
    · intro m hm
      rw [evenC_eq_zero (i := i) (j := m), mul_zero]
      exact fun h => hn (h.trans (by rw [add_assoc]; exact add_le_add_right (mem_Iic.1 hm) i))
    · intro m hm
      rw [evenC_eq_zero (i := m) (j := k), mul_zero]
      exact fun h => hn (h.trans (add_le_add_left (mem_Iic.1 hm) k))

/-! ## 2. An odd letter -/

/-- The structure constants of an odd letter, `κ = 1`: the terms of `q^a p^b · q^{a'} p^{b'}` with `0` and `1` contractions, all exponents at most `1`. -/
def oddC (i j l : ℕ × ℕ) : ℤ :=
  if i ≤ (1, 1) ∧ j ≤ (1, 1) ∧ l ≤ (1, 1) ∧ IsContr i j l then
    if contr i j l = 0 then (-1) ^ (i.2 * j.1) else if contr i j l = 1 then i.2 * j.1 else 0
  else 0

theorem oddC_eq_zero {i j l : ℕ × ℕ} (h : ¬ l ≤ i + j) : oddC i j l = 0 :=
  if_neg fun h' => h h'.2.2.2.le

theorem oddC_assoc_aux : ∀ i ∈ Iic ((1, 1) : ℕ × ℕ), ∀ j ∈ Iic ((1, 1) : ℕ × ℕ), ∀ k ∈ Iic ((1, 1) : ℕ × ℕ), ∀ n ∈ Iic ((1, 1) : ℕ × ℕ),
    ∑ m ∈ Iic ((1, 1) : ℕ × ℕ), oddC i j m * oddC m k n = ∑ m ∈ Iic ((1, 1) : ℕ × ℕ), oddC j k m * oddC i m n := by
  decide +kernel

/-- **The associative law for an odd letter.** -/
theorem oddC_assoc (i j k n : ℕ × ℕ) :
    ∑ m ∈ Iic (i + j), oddC i j m * oddC m k n = ∑ m ∈ Iic (j + k), oddC j k m * oddC i m n := by
  have e1 : ∑ m ∈ Iic (i + j), oddC i j m * oddC m k n = ∑ m ∈ Iic ((1, 1) : ℕ × ℕ), oddC i j m * oddC m k n := by
    refine sum_congr_of_eq_on_inter (fun m _ h => ?_) (fun m _ h => ?_) fun _ _ _ => rfl
    · rw [oddC, if_neg (fun h' => h (mem_Iic.2 h'.2.2.1)), zero_mul]
    · rw [oddC_eq_zero (by simpa using h), zero_mul]
  have e2 : ∑ m ∈ Iic (j + k), oddC j k m * oddC i m n = ∑ m ∈ Iic ((1, 1) : ℕ × ℕ), oddC j k m * oddC i m n := by
    refine sum_congr_of_eq_on_inter (fun m _ h => ?_) (fun m _ h => ?_) fun _ _ _ => rfl
    · rw [oddC, if_neg (fun h' => h (mem_Iic.2 h'.2.2.1)), zero_mul]
    · rw [oddC_eq_zero (by simpa using h), zero_mul]
  rw [e1, e2]
  by_cases h : i ≤ (1, 1) ∧ j ≤ (1, 1) ∧ k ≤ (1, 1) ∧ n ≤ (1, 1)
  · exact oddC_assoc_aux i (mem_Iic.2 h.1) j (mem_Iic.2 h.2.1) k (mem_Iic.2 h.2.2.1) n (mem_Iic.2 h.2.2.2)
  · rw [sum_eq_zero, sum_eq_zero]
    · intro m _
      by_contra hne
      have h1 := left_ne_zero_of_mul hne
      have h2 := right_ne_zero_of_mul hne
      unfold oddC at h1 h2
      split_ifs at h1 h2 <;> first | exact h1 rfl | exact h2 rfl | tauto
    · intro m _
      by_contra hne
      have h1 := left_ne_zero_of_mul hne
      have h2 := right_ne_zero_of_mul hne
      unfold oddC at h1 h2
      split_ifs at h1 h2 <;> first | exact h1 rfl | exact h2 rfl | tauto

/-! ## 3. A letter with a covering number -/

open Classical in
/-- **The structure constants of one letter** for `p q ∓ q p = κ`. -/
def letterC (κ : ℕ) (odd : Prop) (i j l : ℕ × ℕ) : ℚ :=
  (κ : ℚ) ^ contr i j l * if odd then (oddC i j l : ℚ) else evenC i j l

variable {κ : ℕ} {odd : Prop} {i j l : ℕ × ℕ}

theorem letterC_isContr (h : letterC κ odd i j l ≠ 0) : IsContr i j l := by
  by_contra h'
  apply h
  unfold letterC
  split_ifs
  · rw [oddC, if_neg fun h => h' h.2.2.2]; simp
  · rw [evenC, if_neg h']; simp

/-- The number of contractions is at most the exponent of `p` on the left and of `q` on the right. -/
theorem letterC_contr_le (h : letterC κ odd i j l ≠ 0) : contr i j l ≤ i.2 ∧ contr i j l ≤ j.1 := by
  have h1 := right_ne_zero_of_mul h
  split_ifs at h1 with ho
  · rw [Int.cast_ne_zero] at h1
    unfold oddC at h1
    split_ifs at h1 with h2 h3 h4
    · omega
    · have h5 := left_ne_zero_of_mul h1
      have h6 := right_ne_zero_of_mul h1
      constructor <;> omega
    · exact absurd rfl h1
    · exact absurd rfl h1
  · unfold evenC at h1
    split_ifs at h1 with h2
    · rw [Nat.cast_ne_zero] at h1
      constructor
      · by_contra h3; exact h1 (by rw [Nat.choose_eq_zero_of_lt (by omega : i.2 < contr i j l)]; simp)
      · by_contra h3; exact h1 (by rw [Nat.choose_eq_zero_of_lt (by omega : j.1 < contr i j l)]; simp)
    · exact absurd rfl h1

theorem letterC_reduced (ho : odd) (h : letterC κ odd i j l ≠ 0) : i ≤ (1, 1) ∧ j ≤ (1, 1) ∧ l ≤ (1, 1) := by
  have h1 := right_ne_zero_of_mul h
  rw [if_pos ho, Int.cast_ne_zero] at h1
  by_contra h'
  exact h1 (if_neg fun h2 => h' ⟨h2.1, h2.2.1, h2.2.2.1⟩)

theorem letterC_eq_zero (h : ¬ l ≤ i + j) : letterC κ odd i j l = 0 := by
  by_contra h'
  exact h (letterC_isContr h').le

/-- **The associative law for one letter.** -/
theorem letterC_assoc (κ : ℕ) (odd : Prop) (i j k n : ℕ × ℕ) :
    ∑ m ∈ Iic (i + j), letterC κ odd i j m * letterC κ odd m k n =
      ∑ m ∈ Iic (j + k), letterC κ odd j k m * letterC κ odd i m n := by
  classical
  let d : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℚ := fun i j l => if odd then (oddC i j l : ℚ) else evenC i j l
  have hd : ∀ i j l, d i j l ≠ 0 → l.2 ≤ i.2 + j.2 := by
    intro i j l h
    by_contra h'
    refine h ?_
    have h2 : ¬ l ≤ i + j := fun h3 => h' h3.2
    simp only [d]
    rw [oddC_eq_zero h2, evenC_eq_zero h2]; simp
  have e1 : ∀ m, letterC κ odd i j m * letterC κ odd m k n = (κ : ℚ) ^ (i.2 + j.2 + k.2 - n.2) * (d i j m * d m k n) := by
    intro m
    change (κ : ℚ) ^ contr i j m * d i j m * ((κ : ℚ) ^ contr m k n * d m k n) = _
    by_cases h1 : d i j m = 0
    · simp [h1]
    by_cases h2 : d m k n = 0
    · simp [h2]
    have := hd _ _ _ h1; have := hd _ _ _ h2
    rw [show i.2 + j.2 + k.2 - n.2 = contr i j m + contr m k n by unfold contr; omega, pow_add]; ring
  have e2 : ∀ m, letterC κ odd j k m * letterC κ odd i m n = (κ : ℚ) ^ (i.2 + j.2 + k.2 - n.2) * (d j k m * d i m n) := by
    intro m
    change (κ : ℚ) ^ contr j k m * d j k m * ((κ : ℚ) ^ contr i m n * d i m n) = _
    by_cases h1 : d j k m = 0
    · simp [h1]
    by_cases h2 : d i m n = 0
    · simp [h2]
    have := hd _ _ _ h1; have := hd _ _ _ h2
    rw [show i.2 + j.2 + k.2 - n.2 = contr j k m + contr i m n by unfold contr; omega, pow_add]; ring
  simp only [e1, e2, ← mul_sum]
  congr 1
  by_cases ho : odd
  · simp only [d, if_pos ho]
    exact_mod_cast oddC_assoc i j k n
  · simp only [d, if_neg ho]
    exact evenC_assoc i j k n

/-- Without contraction: `q^a p^b · q^{a'} p^{b'}` for `b = 0` or `a' = 0`. -/
theorem letterC_of_noContr (h : i.2 = 0 ∨ j.1 = 0) (hr : odd → i + j ≤ (1, 1)) :
    letterC κ odd i j l = if l = i + j then 1 else 0 := by
  classical
  split_ifs with hl
  · subst hl
    have hc : contr i j (i + j) = 0 := by simp [contr]
    have hI : IsContr i j (i + j) := by simp [IsContr, hc]
    unfold letterC
    rw [hc]
    split_ifs with ho
    · have h2 := hr ho
      have h3 : i ≤ (1, 1) := le_trans le_self_add h2
      have h4 : j ≤ (1, 1) := le_trans le_add_self h2
      rw [oddC, if_pos ⟨h3, h4, h2, hI⟩, if_pos hc]
      rcases h with h | h <;> simp [h]
    · rw [evenC, if_pos hI, hc]; simp
  · by_contra hne
    have h1 := letterC_isContr hne
    have h2 := letterC_contr_le hne
    refine hl ?_
    have hc : contr i j l = 0 := by omega
    unfold IsContr at h1
    rw [hc] at h1
    unfold contr at hc
    exact Prod.ext (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)

theorem letterC_zero_left (hr : odd → j ≤ (1, 1)) : letterC κ odd 0 j l = if l = j then 1 else 0 := by
  rw [letterC_of_noContr (Or.inl rfl) (by simpa using hr), zero_add]

theorem letterC_zero_right (hr : odd → i ≤ (1, 1)) : letterC κ odd i 0 l = if l = i then 1 else 0 := by
  rw [letterC_of_noContr (Or.inr rfl) (by simpa using hr), add_zero]

/-- `p · q = κ + q p` for an even, `κ - q p` for an odd letter. -/
theorem letterC_pq (κ : ℕ) (odd : Prop) [Decidable odd] (l : ℕ × ℕ) : letterC κ odd (0, 1) (1, 0) l =
    if l = 0 then (κ : ℚ) else if l = (1, 1) then (if odd then -1 else 1) else 0 := by
  classical
  split_ifs with h1 h2 h3
  · subst h1; unfold letterC; split_ifs <;> simp [oddC, evenC, contr, IsContr, Prod.le_def]
  · subst h2; simp [letterC, h3, oddC, contr, IsContr]
  · subst h2; simp [letterC, h3, evenC, contr, IsContr]
  · by_contra hne
    have h4 := letterC_isContr hne
    have h5 := letterC_contr_le hne
    unfold IsContr contr at *
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h1 h2
    simp only at h4 h5
    omega

end SFT.Weyl
