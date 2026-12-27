import SFT.Orientation.PairExchange
import SFT.Orientation.EndExchange

/-!
# The sign for two pairs at an interface

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 and §2.2 (the variables of the orbits have parities, and the count of the glued surfaces uses the products in the Weyl algebra).

Two floors are glued at two interface pairs. The order of the ends is: the negative ends `y₁, y₂` of the upper floor, then the positive ends `x₁, x₂` of the lower floor. The passage to the pairs `(y₁ x₁)(y₂ x₂)` has the sign `(-1)^{|y₂| |x₁|}`:

* `koszulExp_two_pairs`: the exponent for the word; for two pairs of odd orbits it is `1` (`koszulExp_two_odd`), for one pair `0` (`koszulExp_one_pair`).
* `koszulExp_pairList_two`: the same for the lists of the neck law, in which the last end stands first.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Orientation

variable {L : Type*} (π : L → ZMod 2)

/-- **The passage from `y₁ y₂ x₁ x₂` to `(y₁ x₁)(y₂ x₂)`.** -/
theorem koszulExp_two_pairs {y₁ y₂ x₁ x₂ : L} (h : [y₁, y₂, x₁, x₂].Nodup) : Weyl.koszulExp π [y₁, y₂, x₁, x₂] [y₁, x₁, y₂, x₂] = π y₂ * π x₁ := by
  have h1 : ([y₂] ++ [x₁]).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at h
    simp only [List.singleton_append, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    exact h.2.1.1
  have e1 := Weyl.koszulExp_append π [y₁] [x₂] (a := [y₂] ++ [x₁]) (b := [x₁] ++ [y₂]) List.perm_append_comm (by simpa using h)
  have e2 := Weyl.koszulExp_swap π h1
  rw [Weyl.wpar_cons, Weyl.wpar_nil, Weyl.wpar_cons, Weyl.wpar_nil, add_zero, add_zero] at e2
  exact e1.trans e2

/-- **Two pairs of odd orbits give the sign `-1`.** -/
theorem koszulExp_two_odd {y₁ y₂ x₁ x₂ : L} (h : [y₁, y₂, x₁, x₂].Nodup) (hy : π y₂ = 1) (hx : π x₁ = 1) : Weyl.koszulExp π [y₁, y₂, x₁, x₂] [y₁, x₁, y₂, x₂] = 1 := by
  rw [koszulExp_two_pairs π h, hy, hx, mul_one]

/-- One pair gives no sign, for every parity. -/
theorem koszulExp_one_pair {y x : L} (h : [y, x].Nodup) : Weyl.koszulExp π [y, x] [y, x] = 0 := Weyl.koszulExp_self π h

/-- **The sign in the neck law for two pairs**: `x b i` is the end of the pair `i`, positive for `b = true` and then on the lower floor, negative for `b = false` and then on the upper floor; the last end stands first. -/
theorem koszulExp_pairList_two (x : Bool → Fin 2 → L) (hx : ∀ b i b' i', x b i = x b' i' → b = b' ∧ i = i') :
    Weyl.koszulExp π [x true 1, x true 0, x false 1, x false 0] (pairList x) = π (x true 0) * π (x false 1) := by
  refine koszulExp_two_pairs π ?_
  have n : ∀ b i b' i', (b, i) ≠ (b', i') → x b i ≠ x b' i' := fun b i b' i' h e => h (Prod.ext (hx _ _ _ _ e).1 (hx _ _ _ _ e).2)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨n _ _ _ _ (by decide), n _ _ _ _ (by decide), n _ _ _ _ (by decide)⟩, ⟨n _ _ _ _ (by decide), n _ _ _ _ (by decide)⟩, n _ _ _ _ (by decide)⟩

end SFT.Orientation
