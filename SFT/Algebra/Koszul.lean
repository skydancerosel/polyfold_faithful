import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Koszul signs of rearrangements

The signs which occur when words in odd and even letters are rearranged; they are used for the products of the monomials of the Weyl algebra of Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2.

The letters are labels `x : L` with a parity `π x : ZMod 2`. All signs are given by their exponents in `ZMod 2`.

* `wpar π l`: the parity of a word.
* `cross π ρ s t`, `invs π ρ l`: the number of pairs of odd letters which stand in the opposite order of the ranks `ρ`.
* **`koszulExp π src dst`**: the exponent of the sign which brings the word `src` into the order `dst`.
* **`koszulExp_eq`**: `koszulExp π a b = invs π ρ a + invs π ρ b` for every injective rank function `ρ`. With it all rules for signs become computations with `invs_append` and `cross_swap`.
* `koszulExp_trans`, `koszulExp_self`, `koszulExp_comm`, `koszulExp_swap`, `koszulExp_map`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

variable {L : Type*} (π : L → ZMod 2) (ρ : L → ℕ)

/-- The parity of a word. -/
def wpar (l : List L) : ZMod 2 := (l.map π).sum

@[simp] theorem wpar_nil : wpar π [] = 0 := rfl
@[simp] theorem wpar_cons (x : L) (l : List L) : wpar π (x :: l) = π x + wpar π l := by simp [wpar]
@[simp] theorem wpar_append (s t : List L) : wpar π (s ++ t) = wpar π s + wpar π t := by simp [wpar]
theorem wpar_perm {s t : List L} (h : s.Perm t) : wpar π s = wpar π t := (h.map π).sum_eq

/-- The number of pairs `x`, `y ∈ t` of odd letters with `ρ y < ρ x`. -/
def cr (x : L) (t : List L) : ZMod 2 := (t.map fun y => if ρ y < ρ x then π x * π y else 0).sum

@[simp] theorem cr_nil (x : L) : cr π ρ x [] = 0 := rfl
@[simp] theorem cr_cons (x y : L) (t : List L) : cr π ρ x (y :: t) = (if ρ y < ρ x then π x * π y else 0) + cr π ρ x t := by simp [cr]
@[simp] theorem cr_append (x : L) (s t : List L) : cr π ρ x (s ++ t) = cr π ρ x s + cr π ρ x t := by simp [cr]
theorem cr_perm (x : L) {s t : List L} (h : s.Perm t) : cr π ρ x s = cr π ρ x t := (h.map _).sum_eq

/-- The number of pairs `x ∈ s`, `y ∈ t` of odd letters with `ρ y < ρ x`. -/
def cross (s t : List L) : ZMod 2 := (s.map fun x => cr π ρ x t).sum

@[simp] theorem cross_nil_left (t : List L) : cross π ρ [] t = 0 := rfl
@[simp] theorem cross_nil_right (s : List L) : cross π ρ s [] = 0 := by simp [cross]
@[simp] theorem cross_cons_left (x : L) (s t : List L) : cross π ρ (x :: s) t = cr π ρ x t + cross π ρ s t := by simp [cross]
@[simp] theorem cross_append_left (s s' t : List L) : cross π ρ (s ++ s') t = cross π ρ s t + cross π ρ s' t := by simp [cross]
@[simp] theorem cross_append_right (s t t' : List L) : cross π ρ s (t ++ t') = cross π ρ s t + cross π ρ s t' := by
  induction s with
  | nil => simp
  | cons x s ih => simp only [cross_cons_left, cr_append, ih]; ring
theorem cross_perm {s s' t t' : List L} (h : s.Perm s') (h' : t.Perm t') : cross π ρ s t = cross π ρ s' t' := by
  unfold cross
  rw [(h.map _).sum_eq]
  exact congrArg List.sum (List.map_congr_left fun x _ => cr_perm π ρ x h')

/-- The number of pairs of odd letters which stand in the opposite order. -/
def invs : List L → ZMod 2
  | [] => 0
  | x :: s => cr π ρ x s + invs s

@[simp] theorem invs_nil : invs π ρ [] = 0 := rfl
@[simp] theorem invs_cons (x : L) (s : List L) : invs π ρ (x :: s) = cr π ρ x s + invs π ρ s := rfl
theorem invs_append (s t : List L) : invs π ρ (s ++ t) = invs π ρ s + invs π ρ t + cross π ρ s t := by
  induction s with
  | nil => simp
  | cons x s ih => simp only [List.cons_append, invs_cons, cr_append, ih, cross_cons_left]; ring

theorem zmod_two_self (a : ZMod 2) : a + a = 0 := by revert a; decide
theorem zmod_two_mul_self (a : ZMod 2) : a * a = a := by revert a; decide

/-- The exchange of a letter with a word. -/
theorem cr_swap (x : L) (t : List L) (h : ∀ y ∈ t, ρ x ≠ ρ y) : cr π ρ x t + cross π ρ t [x] = π x * wpar π t := by
  induction t with
  | nil => simp
  | cons y t ih =>
    have h1 := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    have h2 := h y List.mem_cons_self
    simp only [cr_cons, cross_cons_left, cr_nil, add_zero, wpar_cons, mul_add, ← h1]
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · rw [if_neg (by omega), if_pos h3]; ring
    · rw [if_pos h3, if_neg (by omega)]; ring

/-- **The exchange of two words.** -/
theorem cross_swap (s t : List L) (h : ∀ x ∈ s, ∀ y ∈ t, ρ x ≠ ρ y) : cross π ρ s t + cross π ρ t s = wpar π s * wpar π t := by
  induction s with
  | nil => simp
  | cons x s ih =>
    have h1 := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    have h2 := cr_swap π ρ x t (h x List.mem_cons_self)
    have h3 : cross π ρ t (x :: s) = cross π ρ t [x] + cross π ρ t s := cross_append_right π ρ t [x] s
    rw [cross_cons_left, h3, wpar_cons, add_mul, ← h1, ← h2]; ring

/-- For a rearrangement the change of the number of inversions does not depend on the ranks. -/
theorem invs_add_perm {s t : List L} (h : s.Perm t) (hs : s.Nodup) (ρ ρ' : L → ℕ) (hρ : ∀ x ∈ s, ∀ y ∈ s, ρ x = ρ y → x = y)
    (hρ' : ∀ x ∈ s, ∀ y ∈ s, ρ' x = ρ' y → x = y) : invs π ρ s + invs π ρ t = invs π ρ' s + invs π ρ' t := by
  induction h with
  | nil => rfl
  | @cons x s t h ih =>
    have h1 := ih (List.nodup_cons.1 hs).2 (fun a ha b hb => hρ a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      fun a ha b hb => hρ' a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    simp only [invs_cons, cr_perm π ρ x h, cr_perm π ρ' x h]
    linear_combination h1 + zmod_two_self (cr π ρ x t) - zmod_two_self (cr π ρ' x t)
  | swap x y s =>
    have hne : y ≠ x := fun h => (List.nodup_cons.1 hs).1 (h ▸ List.mem_cons_self)
    have key : ∀ ρ : L → ℕ, ρ y ≠ ρ x → invs π ρ (y :: x :: s) + invs π ρ (x :: y :: s) = π x * π y := by
      intro ρ h
      have h1 := cr_swap π ρ y [x] (by simpa using h)
      simp only [cross_cons_left, cross_nil_left, add_zero, wpar_cons, wpar_nil, cr_cons, cr_nil] at h1
      simp only [invs_cons, cr_cons]
      linear_combination h1 + zmod_two_self (cr π ρ y s) + zmod_two_self (cr π ρ x s) + zmod_two_self (invs π ρ s)
    rw [key ρ fun h => hne (hρ y (by simp) x (by simp) h), key ρ' fun h => hne (hρ' y (by simp) x (by simp) h)]
  | @trans s t u h h' ih ih' =>
    have m : ∀ {x}, x ∈ t → x ∈ s := fun hx => h.symm.subset hx
    have h1 := ih hs hρ hρ'
    have h2 := ih' (h.nodup_iff.1 hs) (fun a ha b hb => hρ a (m ha) b (m hb)) fun a ha b hb => hρ' a (m ha) b (m hb)
    linear_combination h1 + h2 - zmod_two_self (invs π ρ t) + zmod_two_self (invs π ρ' t)

open Classical in
/-- **The exponent of the Koszul sign** which brings the word `src` into the order `dst`. -/
def koszulExp (src dst : List L) : ZMod 2 := invs π (fun x => dst.idxOf x) src

theorem invs_eq_zero (s : List L) (h : s.Pairwise fun x y => ρ x ≤ ρ y) : invs π ρ s = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have h1 := List.pairwise_cons.1 h
    rw [invs_cons, ih h1.2, add_zero, cr, List.map_congr_left (g := fun _ => 0) fun y hy => if_neg (not_lt.2 (h1.1 y hy))]
    simp

@[simp] theorem koszulExp_self {l : List L} (h : l.Nodup) : koszulExp π l l = 0 := by
  classical
  refine invs_eq_zero _ _ _ (List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_)
  exact le_of_eq_of_le (h.idxOf_getElem i hi) (le_of_le_of_eq hij.le (h.idxOf_getElem j hj).symm)

/-- **The exponent of the sign, for any ranks.** -/
theorem koszulExp_eq {a b : List L} (h : a.Perm b) (ha : a.Nodup) (hρ : ∀ x ∈ a, ∀ y ∈ a, ρ x = ρ y → x = y) :
    koszulExp π a b = invs π ρ a + invs π ρ b := by
  classical
  have h1 := invs_add_perm π h ha (fun x => b.idxOf x) ρ (fun x hx y _ hxy => (List.idxOf_inj (h.subset hx)).1 hxy) hρ
  have h2 : invs π (fun x => b.idxOf x) b = 0 := koszulExp_self π (h.nodup_iff.1 ha)
  rw [h2, add_zero] at h1
  rw [← h1]; unfold koszulExp; congr!

/-- A rank function for the letters of a word. -/
theorem exists_rank (a : List L) : ∃ ρ : L → ℕ, ∀ x ∈ a, ∀ y ∈ a, ρ x = ρ y → x = y := by
  classical
  exact ⟨fun x => a.idxOf x, fun x hx y _ hxy => (List.idxOf_inj hx).1 hxy⟩

theorem koszulExp_trans {a b c : List L} (h : a.Perm b) (h' : b.Perm c) (ha : a.Nodup) :
    koszulExp π a c = koszulExp π a b + koszulExp π b c := by
  obtain ⟨ρ, hρ⟩ := exists_rank a
  have hb : ∀ x ∈ b, ∀ y ∈ b, ρ x = ρ y → x = y := fun x hx y hy => hρ x (h.symm.subset hx) y (h.symm.subset hy)
  rw [koszulExp_eq π ρ (h.trans h') ha hρ, koszulExp_eq π ρ h ha hρ, koszulExp_eq π ρ h' (h.nodup_iff.1 ha) hb]
  linear_combination -zmod_two_self (invs π ρ b)

theorem koszulExp_comm {a b : List L} (h : a.Perm b) (ha : a.Nodup) : koszulExp π a b = koszulExp π b a := by
  obtain ⟨ρ, hρ⟩ := exists_rank a
  have hb : ∀ x ∈ b, ∀ y ∈ b, ρ x = ρ y → x = y := fun x hx y hy => hρ x (h.symm.subset hx) y (h.symm.subset hy)
  rw [koszulExp_eq π ρ h ha hρ, koszulExp_eq π ρ h.symm (h.nodup_iff.1 ha) hb, add_comm]

/-- The exchange of two words. -/
theorem koszulExp_swap {a b : List L} (h : (a ++ b).Nodup) : koszulExp π (a ++ b) (b ++ a) = wpar π a * wpar π b := by
  obtain ⟨ρ, hρ⟩ := exists_rank (a ++ b)
  rw [koszulExp_eq π ρ List.perm_append_comm h hρ, invs_append, invs_append, ← cross_swap π ρ a b]
  · linear_combination zmod_two_self (invs π ρ a) + zmod_two_self (invs π ρ b)
  · intro x hx y hy hxy
    exact List.disjoint_of_nodup_append h hx (hρ x (List.mem_append_left _ hx) y (List.mem_append_right _ hy) hxy ▸ hy)

/-- Letters before and after do not matter. -/
theorem koszulExp_append (s t : List L) {a b : List L} (h : a.Perm b) (hn : (s ++ a ++ t).Nodup) :
    koszulExp π (s ++ a ++ t) (s ++ b ++ t) = koszulExp π a b := by
  obtain ⟨ρ, hρ⟩ := exists_rank (s ++ a ++ t)
  have ha : a.Nodup := (List.nodup_append.1 (List.nodup_append.1 hn).1).2.1
  rw [koszulExp_eq π ρ ((h.append_left s).append_right t) hn hρ, koszulExp_eq π ρ h ha fun x hx y hy => hρ x (by simp [hx]) y (by simp [hy])]
  simp only [invs_append, cross_append_left, cross_perm π ρ h (List.Perm.refl t), cross_perm π ρ (List.Perm.refl s) h]
  linear_combination zmod_two_self (invs π ρ s) + zmod_two_self (invs π ρ t) + zmod_two_self (cross π ρ s b) + zmod_two_self (cross π ρ s t) + zmod_two_self (cross π ρ b t)

theorem invs_map {M : Type*} (φ : M → L) (l : List M) : invs π ρ (l.map φ) = invs (fun x => π (φ x)) (fun x => ρ (φ x)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, invs_cons, invs_cons, ih, cr, cr, List.map_map]; rfl

/-- The sign does not depend on the names of the letters. -/
theorem koszulExp_map {M : Type*} (φ : M → L) {a b : List M} (h : a.Perm b) (ha : (a.map φ).Nodup) :
    koszulExp π (a.map φ) (b.map φ) = koszulExp (fun x => π (φ x)) a b := by
  obtain ⟨ρ, hρ⟩ := exists_rank (a.map φ)
  rw [koszulExp_eq π ρ (h.map φ) ha hρ, invs_map, invs_map,
    ← koszulExp_eq _ (fun x => ρ (φ x)) h (List.Nodup.of_map φ ha) fun x hx y hy hxy =>
      List.inj_on_of_nodup_map ha hx hy (hρ _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy) hxy)]

end SFT.Weyl
