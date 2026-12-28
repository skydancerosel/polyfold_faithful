import SFT.OverField.UnionClasses
import SFT.OverField.BlockExample

/-!
# The product formula for each class in the example

For the family of planes `exConn` and their unions `exUnions` the formula `IsUnionCount` holds, where the union of a plane and of `j` planes is the member `j + 1`. The integrals are not zero, and the unions have isomorphic components.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function MarkedPieces
open scoped NNReal

/-- The integral over a plane and `j` planes. -/
theorem unionInt_exUnions (K : ℝ≥0) (r : ℝ) (j : ℕ) (w : List Unit) : unionInt (exConn K r) (exUnions K r) w ((), j) = if w.length = j + 1 then ((j : ℝ) + 1) * r ^ (j + 1) else 0 := by
  have e : ∀ s ∈ splits (formPar evenForm) w, (χ s.2.2 : ℝ) * (exConn K r).c () s.1 * (exUnions K r).c j s.2.1 = (if w.length = j + 1 then r ^ (j + 1) else 0) * if s.1.length = 1 then 1 else 0 := fun s hs => by
    obtain ⟨g1, g2⟩ := mem_splits_length hs
    change _ * (if s.1.length = 1 then r else 0) * (if s.2.1.length = j then r ^ j else 0) = _
    rw [g2]
    by_cases a1 : s.1.length = 1
    · by_cases a3 : s.2.1.length = j
      · have a4 : w.length = j + 1 := by omega
        simp [a1, a3, a4, pow_succ']
      · have a4 : w.length ≠ j + 1 := by omega
        simp [a3, a4]
    · simp [a1]
  unfold unionInt
  rw [List.map_congr_left e, List.sum_map_mul_left, sum_splits_one]
  split_ifs with h
  · rw [h]; push_cast; ring
  · rw [zero_mul]

theorem unionSign_exUnions (K : ℝ≥0) (r : ℝ) (j : ℕ) : unionSign (exConn K r) (exUnions K r) () j (j + 1) = 1 := by
  unfold unionSign permSign
  have h : (exUnions K r).P j ++ (exConn K r).P () = (exUnions K r).P (j + 1) := List.replicate_succ'.symm
  rw [h]
  change χ (parity evenOdd [] * parity evenOdd [false]) * χ (ordExp evenOdd ([] ++ []) + _ + (ordExp evenOdd [] + _)) = 1
  rw [show parity evenOdd [] = 0 by simp [parity], zero_mul, χ_zero, one_mul, List.append_nil, χ_add, χ_mul_self]

/-- **The formula for each class holds in the example.** -/
theorem exUnions_isUnionCount (K : ℝ≥0) (r : ℝ) : IsUnionCount (exConn K r) (exUnions K r) id (fun _ j => j + 1) fun x y => unionSign (exConn K r) (exUnions K r) x y (y + 1) where
  num _ _ _ _ _ _ := rfl
  coef m x y := unionCoef_eq (List.Perm.refl _) (List.Perm.of_eq List.replicate_succ'.symm) (by change (-((y + 1 : ℕ) : ℤ)) = -1 + -(y : ℤ); push_cast; ring) (by change ((y + 1 : ℕ) : ℝ) = 1 + (y : ℝ); push_cast; ring) m
  count j y w hy _ _ := by
    classical
    obtain rfl : y = j + 1 := hy
    refine Eq.trans ?_ (finsum_eq_single _ ((), j) fun p hp => if_neg fun h => hp (Prod.ext rfl (Nat.add_right_cancel h))).symm
    rw [if_pos rfl, unionSign_exUnions, Rat.cast_one, one_mul, unionInt_exUnions]
    change ((j : ℝ) + 1) * (if w.length = j + 1 then r ^ (j + 1) else 0) = _
    split_ifs <;> simp

/-- The product formula for unions, again, from the formula for each class. -/
theorem exUnions_union' (K : ℝ≥0) (r : ℝ) : UnionIdentity (exConn K r) (exUnions K r) id := (exUnions_isUnionCount K r).unionIdentity

end SFT.Weyl
