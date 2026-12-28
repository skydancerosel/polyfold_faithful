import SFT.Algebra.MarkedPieces

/-!
# An example of a Hamiltonian with closed forms

One odd orbit and one even form. There is one class of curves, with one positive end; the integral is `1` without marked points and a real number `r` with one marked point. So `H(t) = ħ⁻¹ (p + r p t)`. The integrals satisfy the conditions of `MarkedPieces`, the boundary identity holds, and for `r ≠ 0` the coefficient of `p t` is not zero; `r` need not be rational.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function MarkedPieces

/-- One odd orbit. -/
def oneOdd : Vars Unit := ⟨fun _ => 1, fun _ => one_pos, fun _ => True, fun _ => 1, fun _ => one_pos, fun _ => Set.toFinite _⟩

/-- The integrals of the example. -/
def exInt (r : ℝ) : List Unit → ℝ
  | [] => 1
  | [_] => r
  | _ :: _ :: _ => 0

theorem exInt_two (r : ℝ) : ∀ w : List Unit, 2 ≤ w.length → exInt r w = 0
  | [], h => absurd h (by simp)
  | [_], h => absurd h (by simp)
  | _ :: _ :: _, _ => rfl

/-- **The example.** -/
def exMarked (r : ℝ) : MarkedPieces oneOdd (fun _ : Unit => False) ℝ Unit where
  N _ := []
  P _ := [()]
  g _ := 0
  A _ := 0
  c _ w := exInt r w
  swap _ l i j l' := by
    rw [exInt_two r (l ++ i :: j :: l') (by simp; omega), mul_zero]
  par _ w _ := by
    have h : formPar (fun _ : Unit => False) = fun _ => 0 := funext fun _ => if_neg not_false
    simp [parity, Vars.π, oneOdd, wpar, h]
  bdd := ⟨0, fun _ _ _ => by simp⟩
  finite _ := Set.toFinite _

/-- The boundary identity holds: there are no negative ends, so there is no face. -/
theorem exMarked_boundary (r : ℝ) : (exMarked r).Boundary := fun m w _ => finsum_eq_zero_of_forall_eq_zero fun vu => by
  classical
  have h : (exMarked r).faceSum m vu = 0 := Finset.sum_eq_zero fun M hM => by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hM).2.1
    exact (Nat.not_lt_zero _ (M.f ⟨i, hi⟩).2).elim
  rw [h, Rat.cast_zero, mul_zero]

theorem exMarked_H_mul_H (r : ℝ) : (exMarked r).H * (exMarked r).H = 0 := (exMarked r).H_mul_H (exMarked_boundary r)

/-- The coefficient of `p t` is `± r`. -/
theorem exMarked_coeff (r : ℝ) : ∃ z : ZMod 2, (exMarked r).H.1 (withT ⟨0, Finsupp.single () 1, -1, 0⟩ (Finsupp.single () 1)) = (χ z : ℝ) * r := by
  classical
  set a : Unit →₀ ℕ := Finsupp.single () 1
  set n : Mon (Unit ⊕ Unit) := withT ⟨0, Finsupp.single () 1, -1, 0⟩ a
  have hw : wd a = [()] := List.perm_singleton.1 (perm_of_cnt (by rw [cnt_wd]; simp [a]))
  have hf : fac ℝ a = 1 := by simp [fac, a]
  have h1 : (exMarked r).H.1 n = (exMarked r).coef ((), a) * (((exMarked r).term ((), a)).1 n : ℝ) := by
    rw [H_apply]
    refine finsum_eq_single _ _ fun i hi => ?_
    by_contra h
    obtain ⟨-, h2, -⟩ := (exMarked r).term_ne (Rat.cast_ne_zero.1 (right_ne_zero_of_mul h))
    rw [withT_cnt] at h2
    have h3 := congrArg (fun n : Mon (Unit ⊕ Unit) => n.p.comapDomain Sum.inr Sum.inr_injective.injOn) h2
    simp only [n, withT_inr, cnt_wd] at h3
    exact hi (Prod.ext rfl h3.symm)
  by_cases hr : r = 0
  · refine ⟨0, h1.trans ?_⟩
    have : (exMarked r).c () (wd a) = 0 := by rw [hw]; exact hr
    simp only [coef, this]
    rw [hr]; simp
  have hc : (exMarked r).c () (wd a) = r := by rw [hw]; rfl
  have h2 : (exMarked r).term ((), a) = (exMarked r).mword () (wd a) := if_neg (by rw [hc]; exact hr)
  have hred : n.IsReduced (oneOdd.withForms Unit fun _ => False) := by
    have h := isReduced_withT (V := oneOdd) (odd := fun _ : Unit => False) (m := ⟨0, Finsupp.single () 1, -1, 0⟩) (w := [()])
    rw [show cnt [()] = a by simp [a]] at h
    exact h.2 ⟨fun o _ => ⟨Nat.zero_le _, by simp⟩, fun _ h => h.elim⟩
  have h4 : n = ⟨cnt (([] : List Unit).map Sum.inl), cnt (([()] : List Unit).map Sum.inl ++ (wd a).map Sum.inr), (0 : ℤ) - 1, 0⟩ := by
    rw [withT_cnt, cnt_wd]; simp [n]
  have h3 : ∃ s, ((exMarked r).mword () (wd a)).1 n = χ s := ⟨_, by
    change (wordT _ _ _ _ _).1 n = _
    rw [wordT_apply]
    exact if_pos ⟨h4, h4 ▸ hred⟩⟩
  obtain ⟨s, hs⟩ := h3
  refine ⟨(exMarked r).sg () (wd a) + s, ?_⟩
  rw [h1, h2, hs, coef, hc, hf, χ_add]
  push_cast; ring

end SFT.Weyl
