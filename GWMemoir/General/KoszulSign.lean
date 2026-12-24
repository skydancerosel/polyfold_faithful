import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# The Koszul sign of a permutation

The sign by which a super-symmetric multilinear map changes under a permutation `σ` of its arguments: for arguments of degrees
`d₁, …, d_m`, written in the order `σ(1), …, σ(m)`, it is the product of `(-1)^{d_a d_b}` over all pairs `{a, b}` whose order is changed.

## Main definitions and results

* **`koszulSign`**: the sign `ε(σ; d₁, …, d_m)`;
* `koszulSign_one`, **`koszulSign_mul`**: `ε(1; d) = 1`, `ε(σ τ; d) = ε(σ; d) ε(τ; d ∘ σ)`;
* `koszulSign_swap`: the exchange of `i` and `i + 1` has the sign `(-1)^{d_i d_{i+1}}`;
* `koszulSign_of_even`: for even degrees the sign is `1`;
* `perm_induction`: every permutation is a product of exchanges of neighbours.
-/

set_option autoImplicit false

open Finset Equiv

noncomputable section

namespace GWMemoir.General

variable {m : ℕ}

/-- The pair `{i, j}` is inverted by `σ`. -/
def IsInverted (σ : Perm (Fin m)) (i j : Fin m) : Prop := (i < j ∧ σ j < σ i) ∨ (j < i ∧ σ i < σ j)

open Classical in
/-- The factor of the pair of places `{i, j}`: `(-1)^{d_{σ(i)} d_{σ(j)}}` if the pair is inverted, and `1` otherwise. -/
def koszulFactor (σ : Perm (Fin m)) (d : Fin m → ℕ) (i j : Fin m) : ℝ :=
  if IsInverted σ i j then (-1) ^ (d (σ i) * d (σ j)) else 1

/-- **The Koszul sign** `ε(σ; d₁, …, d_m)`: the product of `(-1)^{d_{σ(i)} d_{σ(j)}}` over the pairs `i < j` with `σ(i) > σ(j)`. -/
def koszulSign (σ : Perm (Fin m)) (d : Fin m → ℕ) : ℝ :=
  ∏ p ∈ (univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2, koszulFactor σ d p.1 p.2

theorem koszulFactor_comm (σ : Perm (Fin m)) (d : Fin m → ℕ) (i j : Fin m) : koszulFactor σ d i j = koszulFactor σ d j i := by
  unfold koszulFactor
  have h : IsInverted σ i j ↔ IsInverted σ j i := or_comm
  by_cases h1 : IsInverted σ i j
  · rw [if_pos h1, if_pos (h.1 h1), mul_comm]
  · rw [if_neg h1, if_neg fun h2 => h1 (h.2 h2)]

/-- The factors of a product of two permutations. -/
theorem koszulFactor_mul (σ τ : Perm (Fin m)) (d : Fin m → ℕ) {i j : Fin m} (hij : i ≠ j) :
    koszulFactor (σ * τ) d i j = koszulFactor σ d (τ i) (τ j) * koszulFactor τ (fun k => d (σ k)) i j := by
  have h1 : τ i ≠ τ j := fun h => hij (τ.injective h)
  have h2 : σ (τ i) ≠ σ (τ j) := fun h => h1 (σ.injective h)
  have h3 : ((-1 : ℝ) ^ (d (σ (τ i)) * d (σ (τ j)))) * (-1) ^ (d (σ (τ i)) * d (σ (τ j))) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  unfold koszulFactor IsInverted
  simp only [Perm.mul_apply]
  rcases lt_or_gt_of_ne hij with a | a <;> rcases lt_or_gt_of_ne h1 with b | b <;> rcases lt_or_gt_of_ne h2 with c | c <;>
    simp [a, b, c, a.not_gt, b.not_gt, c.not_gt, h3]

/-- The pair `{τ i, τ j}` in its order. -/
private def sortPair (τ : Perm (Fin m)) (p : Fin m × Fin m) : Fin m × Fin m :=
  if τ p.1 < τ p.2 then (τ p.1, τ p.2) else (τ p.2, τ p.1)

/-- The product may be taken over the pairs `{τ(i), τ(j)}`. -/
theorem prod_koszulFactor (σ τ : Perm (Fin m)) (d : Fin m → ℕ) :
    ∏ p ∈ (univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2), koszulFactor σ d (τ p.1) (τ p.2) = koszulSign σ d := by
  have key : ∀ (τ : Perm (Fin m)) (p : Fin m × Fin m), p.1 < p.2 → (sortPair τ p).1 < (sortPair τ p).2 := fun τ p hp => by
    unfold sortPair
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.1 h) fun e => hp.ne' (τ.injective e)
  have inv : ∀ (τ : Perm (Fin m)) (p : Fin m × Fin m), p.1 < p.2 → sortPair τ⁻¹ (sortPair τ p) = p := fun τ p hp => by
    unfold sortPair
    split_ifs with h h' h' <;> simp_all [hp.not_gt]
  refine Finset.prod_nbij' (sortPair τ) (sortPair τ⁻¹) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) fun p hp => ?_
  · simpa using key τ p (by simpa using hp)
  · simpa using key τ⁻¹ p (by simpa using hp)
  · exact inv τ p (by simpa using hp)
  · simpa using inv τ⁻¹ p (by simpa using hp)
  · unfold sortPair
    split_ifs
    · rfl
    · exact koszulFactor_comm _ _ _ _

/-- **The Koszul sign of a product**: `ε(σ τ; d) = ε(σ; d) ε(τ; d ∘ σ)`. -/
theorem koszulSign_mul (σ τ : Perm (Fin m)) (d : Fin m → ℕ) :
    koszulSign (σ * τ) d = koszulSign σ d * koszulSign τ fun k => d (σ k) := by
  rw [← prod_koszulFactor σ τ d, koszulSign, koszulSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp => koszulFactor_mul σ τ d (by simpa using hp : p.1 < p.2).ne

@[simp] theorem koszulSign_one (d : Fin m → ℕ) : koszulSign (1 : Perm (Fin m)) d = 1 :=
  Finset.prod_eq_one fun p hp => by
    have h : p.1 < p.2 := by simpa using hp
    simp [koszulFactor, IsInverted, h, h.not_gt]

/-- The sign of an exchange of neighbours. -/
theorem koszulSign_swap (i : ℕ) (hi : i + 1 < m) (d : Fin m → ℕ) :
    koszulSign (swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) d = (-1) ^ (d ⟨i, by omega⟩ * d ⟨i + 1, hi⟩) := by
  unfold koszulSign
  rw [Finset.prod_eq_single ((⟨i, by omega⟩ : Fin m), (⟨i + 1, hi⟩ : Fin m))]
  · simp [koszulFactor, IsInverted, mul_comm]
  · rintro ⟨a, b⟩ hp hne
    have h : a < b := by simpa using hp
    refine if_neg fun h' => ?_
    rcases h' with ⟨-, h'⟩ | ⟨h', -⟩
    · simp only [swap_apply_def, Fin.lt_def, Fin.ext_iff, ne_eq, Prod.mk.injEq] at h h' hne
      split_ifs at h' <;> simp_all <;> omega
    · exact lt_asymm h h'
  · intro h; simp at h

/-- For even degrees the Koszul sign is `1`. -/
theorem koszulSign_of_even {σ : Perm (Fin m)} {d : Fin m → ℕ} (h : ∀ i, Even (d i)) : koszulSign σ d = 1 :=
  Finset.prod_eq_one fun p _ => by
    unfold koszulFactor
    split_ifs
    · exact ((h _).mul_right _).neg_one_pow
    · rfl

/-- **Induction over the exchanges of neighbours.** -/
theorem perm_induction {P : Perm (Fin m) → Prop} (h1 : P 1)
    (h : ∀ (i : ℕ) (hi : i + 1 < m) (τ : Perm (Fin m)), P τ → P (swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ * τ)) (σ : Perm (Fin m)) : P σ := by
  rcases m with _ | n
  · rwa [Subsingleton.elim σ 1]
  · have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]; trivial
    induction hσ using Submonoid.closure_induction_left with
    | one => exact h1
    | mul_left x hx y _ hy =>
      obtain ⟨i, rfl⟩ := hx
      exact h i.1 (by omega) y hy

end GWMemoir.General
