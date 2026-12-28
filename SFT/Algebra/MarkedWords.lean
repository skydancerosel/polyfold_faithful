import SFT.Algebra.LetterInclusion
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Tactic.FieldSimp

/-!
# Words of closed forms and their splittings

The marked points of a curve carry a word `w` of closed forms. If the curve breaks into two floors, the marked points are distributed over the floors, so `w` is split into two subwords in all possible ways.

* `splits π w`: the triples `(w', w'', ε)` of a subword `w'`, the complementary subword `w''`, and the exponent `ε` of the sign which brings `w` into the order `w'' w'`; there are `2^r` of them.
* `tri π w`: the number `k (k - 1) / 2` modulo `2`, where `k` is the number of odd letters of `w` (**`tri_eq`**).
* **`sum_splits_cnt`**: a sum over the splittings of `w` is `a!` times the sum over the pairs `b + b' = a` with the weights `1/(b! b'!)`, where `a` counts the letters of `w`. So no binomial coefficients occur in the relation for the integrals if the generating series has the factors `1/a!`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function

variable {τ : Type*} (π : τ → ZMod 2)

/-- **The splittings** `(w', w'', ε)` of a word: `ε` is the exponent of the sign which brings `w` into the order `w'' w'`. -/
def splits : List τ → List (List τ × List τ × ZMod 2)
  | [] => [([], [], 0)]
  | x :: w => (splits w).map (fun s => (x :: s.1, s.2.1, s.2.2 + π x * wpar π s.2.1)) ++ (splits w).map fun s => (s.1, x :: s.2.1, s.2.2)

/-- The number `k (k - 1) / 2` modulo `2`, for the number `k` of the odd letters. -/
def tri : List τ → ZMod 2
  | [] => 0
  | x :: w => tri w + π x * wpar π w

@[simp] theorem splits_nil : splits π [] = [([], [], 0)] := rfl
@[simp] theorem tri_nil : tri π [] = 0 := rfl

/-- `tri` is `k (k - 1) / 2`. -/
theorem tri_eq (w : List τ) : tri π w = (((w.countP fun x => π x = 1).choose 2 : ℕ) : ZMod 2) := by
  have h : ∀ w : List τ, wpar π w = ((w.countP fun x => π x = 1 : ℕ) : ZMod 2) := by
    intro w
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [wpar_cons, ih, List.countP_cons]
      by_cases hx : π x = 1
      · simp [hx, add_comm]
      · have h0 : π x = 0 := by revert hx; generalize π x = a; revert a; decide
        simp [h0]
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [tri, ih, h, List.countP_cons]
    by_cases hx : π x = 1
    · simp only [hx, decide_true, if_true, one_mul, Nat.choose_succ_succ' _ 1, Nat.choose_one_right, Nat.cast_add]; ring
    · have h0 : π x = 0 := by revert hx; generalize π x = a; revert a; decide
      simp [h0]

theorem tri_perm {w w' : List τ} (h : w.Perm w') : tri π w = tri π w' := by rw [tri_eq, tri_eq, h.countP_eq]

/-- The letters, the parities and the numbers `k (k - 1) / 2` of a splitting. -/
theorem of_mem_splits {w : List τ} {s : List τ × List τ × ZMod 2} (h : s ∈ splits π w) :
    cnt s.1 + cnt s.2.1 = cnt w ∧ wpar π s.1 + wpar π s.2.1 = wpar π w ∧ tri π s.1 + tri π s.2.1 + wpar π s.1 * wpar π s.2.1 = tri π w := by
  induction w generalizing s with
  | nil => obtain rfl := List.mem_singleton.1 h; simp
  | cons x w ih =>
    rcases List.mem_append.1 h with h | h
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      obtain ⟨h1, h2, h3⟩ := ih ht
      refine ⟨by rw [cnt_cons, cnt_cons, ← h1, add_assoc], by rw [wpar_cons, wpar_cons, ← h2, add_assoc], ?_⟩
      simp only [tri, wpar_cons, ← h3, ← h2]; ring
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      obtain ⟨h1, h2, h3⟩ := ih ht
      refine ⟨by simp only [cnt_cons, ← h1]; abel, by simp only [wpar_cons, ← h2]; ring, ?_⟩
      simp only [tri, wpar_cons, ← h3, ← h2]; ring

/-- The exchange of the two floors. -/
theorem sum_splits_swap {M : Type*} [AddCommMonoid M] (w : List τ) (F : List τ → List τ → ZMod 2 → M) :
    ((splits π w).map fun s => F s.1 s.2.1 s.2.2).sum = ((splits π w).map fun s => F s.2.1 s.1 (s.2.2 + wpar π s.1 * wpar π s.2.1)).sum := by
  induction w generalizing F with
  | nil => simp
  | cons x w ih =>
    simp only [splits, List.map_append, List.sum_append, List.map_map]
    rw [add_comm]
    have h1 := ih fun a b ε => F a (x :: b) ε
    have h2 := ih fun a b ε => F (x :: a) b (ε + π x * wpar π b)
    refine congrArg₂ (· + ·) (h1.trans ?_) (h2.trans ?_)
    · refine congrArg List.sum (List.map_congr_left fun s _ => congrArg (F _ _) ?_)
      simp only [wpar_cons]
      linear_combination (norm := (ring_nf; reduce_mod_char))
    · refine congrArg List.sum (List.map_congr_left fun s _ => congrArg (F _ _) ?_)
      simp only [wpar_cons]
      ring

/-! ## The factorials -/

variable (𝕜 : Type*) [Field 𝕜]

/-- The product `a!` of the factorials. -/
def fac (a : τ →₀ ℕ) : 𝕜 := a.prod fun _ k => (k.factorial : 𝕜)

@[simp] theorem fac_zero : fac 𝕜 (0 : τ →₀ ℕ) = 1 := Finsupp.prod_zero_index

theorem fac_add (x : τ) (a : τ →₀ ℕ) : fac 𝕜 (Finsupp.single x 1 + a) = (a x + 1) * fac 𝕜 a := by
  classical
  have h := fun b : τ →₀ ℕ => Finsupp.mul_prod_erase' b x (fun _ k => (k.factorial : 𝕜)) fun _ => by simp
  unfold fac
  rw [← h, ← h a, Finsupp.erase_add, Finsupp.erase_single, zero_add, Finsupp.add_apply, Finsupp.single_eq_same, add_comm 1, Nat.factorial_succ]
  push_cast; ring

theorem fac_ne_zero [CharZero 𝕜] (a : τ →₀ ℕ) : fac 𝕜 a ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)

variable {𝕜} [CharZero 𝕜]

open Classical in
/-- **A sum over the splittings of a word**, for a function which depends only on the numbers of the letters. -/
theorem sum_splits_cnt (w : List τ) (φ : (τ →₀ ℕ) → (τ →₀ ℕ) → 𝕜) :
    ((splits π w).map fun s => φ (cnt s.1) (cnt s.2.1)).sum = fac 𝕜 (cnt w) * ∑ b ∈ Finset.antidiagonal (cnt w), φ b.1 b.2 / (fac 𝕜 b.1 * fac 𝕜 b.2) := by
  induction w generalizing φ with
  | nil => simp
  | cons x w ih =>
    simp only [splits, List.map_append, List.sum_append, List.map_map, comp_def, cnt_cons]
    rw [ih fun a b => φ (Finsupp.single x 1 + a) b, ih fun a b => φ a (Finsupp.single x 1 + b), fac_add]
    set a := cnt w
    set δ : τ →₀ ℕ := Finsupp.single x 1
    have hx : δ x = 1 := Finsupp.single_eq_same
    -- the pairs with a letter `x` in the first, or in the second part
    have h1 : ∑ b ∈ Finset.antidiagonal (δ + a), (b.1 x : 𝕜) * (φ b.1 b.2 / (fac 𝕜 b.1 * fac 𝕜 b.2)) =
        ∑ b ∈ Finset.antidiagonal a, φ (δ + b.1) b.2 / (fac 𝕜 b.1 * fac 𝕜 b.2) := by
      symm
      refine Finset.sum_of_injOn (fun b => (δ + b.1, b.2)) (fun b _ b' _ h => ?_) (fun b hb => ?_) (fun b hb hn => ?_) fun b _ => ?_
      · simp only [Prod.mk.injEq, add_right_inj] at h; exact Prod.ext h.1 h.2
      · simp only [Finset.mem_coe, Finset.mem_antidiagonal] at hb ⊢
        rw [← hb, add_assoc]
      · by_cases h0 : b.1 x = 0
        · simp [h0]
        · refine absurd ⟨(b.1 - δ, b.2), ?_, ?_⟩ hn
          · have hle : δ ≤ b.1 := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0)
            simp only [Finset.mem_coe, Finset.mem_antidiagonal] at hb ⊢
            rw [← add_right_inj δ, ← add_assoc, add_tsub_cancel_of_le hle, hb]
          · have hle : δ ≤ b.1 := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0)
            exact Prod.ext (add_tsub_cancel_of_le hle) rfl
      · simp only [fac_add, δ, Finsupp.add_apply, Finsupp.single_eq_same]
        have e1 := fac_ne_zero 𝕜 b.1
        have e2 := fac_ne_zero 𝕜 b.2
        have e3 : (b.1 x : 𝕜) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
        push_cast
        field_simp
        try ring
    have h2 : ∑ b ∈ Finset.antidiagonal (δ + a), (b.2 x : 𝕜) * (φ b.1 b.2 / (fac 𝕜 b.1 * fac 𝕜 b.2)) =
        ∑ b ∈ Finset.antidiagonal a, φ b.1 (δ + b.2) / (fac 𝕜 b.1 * fac 𝕜 b.2) := by
      symm
      refine Finset.sum_of_injOn (fun b => (b.1, δ + b.2)) (fun b _ b' _ h => ?_) (fun b hb => ?_) (fun b hb hn => ?_) fun b _ => ?_
      · simp only [Prod.mk.injEq, add_right_inj] at h; exact Prod.ext h.1 h.2
      · simp only [Finset.mem_coe, Finset.mem_antidiagonal] at hb ⊢
        rw [← hb]; abel
      · by_cases h0 : b.2 x = 0
        · simp [h0]
        · have hle : δ ≤ b.2 := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0)
          refine absurd ⟨(b.1, b.2 - δ), ?_, ?_⟩ hn
          · simp only [Finset.mem_coe, Finset.mem_antidiagonal] at hb ⊢
            rw [← add_right_inj δ, add_left_comm, add_tsub_cancel_of_le hle, hb]
          · exact Prod.ext rfl (add_tsub_cancel_of_le hle)
      · simp only [fac_add, δ, Finsupp.add_apply, Finsupp.single_eq_same]
        have e1 := fac_ne_zero 𝕜 b.1
        have e2 := fac_ne_zero 𝕜 b.2
        have e3 : (b.2 x : 𝕜) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
        push_cast
        field_simp
        try ring
    have h3 : ((a x : 𝕜) + 1) * ∑ b ∈ Finset.antidiagonal (δ + a), φ b.1 b.2 / (fac 𝕜 b.1 * fac 𝕜 b.2) =
        (∑ b ∈ Finset.antidiagonal a, φ (δ + b.1) b.2 / (fac 𝕜 b.1 * fac 𝕜 b.2)) + ∑ b ∈ Finset.antidiagonal a, φ b.1 (δ + b.2) / (fac 𝕜 b.1 * fac 𝕜 b.2) := by
      rw [← h1, ← h2, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have h4 := congrArg (fun f : τ →₀ ℕ => (f x : 𝕜)) (Finset.mem_antidiagonal.1 hb)
      simp only [Finsupp.add_apply, hx, Nat.cast_add, Nat.cast_one] at h4
      rw [← add_mul, h4]; ring
    rw [mul_right_comm, h3]; ring

end SFT.Weyl
