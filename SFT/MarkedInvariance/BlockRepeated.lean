import SFT.MarkedInvariance.BlockJoinCount
import SFT.Invariance.BlockCount

/-!
# Floors with a repeated odd orbit, for classes which are not connected

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.2 and 2.4. If an odd orbit occurs twice at the ends of one sign of a floor, its variable occurs twice in the word of the ends, and the word is zero. Here the floors need not be connected, and the empty matching is included.

* **`ClassIntegrals.sum_faceWeight_inv_eq_zero`**: the sum of the weights of all matchings for which the joined buildings have the invariant `i` is zero, if the word of the ends of `a` or of `a'` is zero.
* **`ClassIntegrals.sum_faceWeight_inv_eq_zero_of_not_goodEnds`**: the same with the condition `GoodEnds` for the ends.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Set Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] [CompactSpace Q] {τ : Type*}

namespace ClassIntegrals

variable {hN : H.IsNondegenerate} {par : orbits H → ZMod 2} {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (I : ClassIntegrals hN par odd 𝕜)

open Classical in
/-- **A repeated odd orbit gives zero**: if the word of the ends of the class `a` or of the class `a'` is zero in the Weyl algebra, the sum of the weights of all matchings with the invariant `i` is zero. The empty matching is included. -/
theorem sum_faceWeight_inv_eq_zero (a a' : BClass H) (i : Invariants H) (h : Weyl.word (vars hN par) (I.LN a) (I.LP a) = 0 ∨ Weyl.word (vars hN par) (I.LN a') (I.LP a') = 0) :
    ∑ M : Weyl.PMatch (I.LP a) (I.LN a') with I.joinInv a a' M = i, I.faceWeight a a' M = 0 := by
  by_cases h0 : ∃ M₀ : Weyl.PMatch (I.LP a) (I.LN a'), I.joinInv a a' M₀ = i
  swap
  · exact Finset.sum_eq_zero fun M hM => absurd ⟨M, (Finset.mem_filter.1 hM).2⟩ h0
  obtain ⟨M₀, rfl⟩ := h0
  set W := vars hN par
  let mo : Weyl.PMatch (I.LP a) (I.LN a') → Weyl.Mon (Good H) := fun M => ⟨Weyl.cnt (M.restN ++ I.LN a), Weyl.cnt (I.LP a' ++ M.restP), 0 + 0 + M.dom.card, 0 + 0⟩
  have hcnt : ∀ l l' : List (Good H), ((l.map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = (l'.map fun g => some g.1 : List (OrbitsStar H)) ↔ Weyl.cnt l = Weyl.cnt l' := fun l l' => by
    rw [(Building.RigidCount.coe_eq_toMultiset (l := l')).2 rfl]; exact Building.RigidCount.coe_eq_toMultiset
  have hiff : ∀ M, mo M = mo M₀ ↔ I.joinInv a a' M = I.joinInv a a' M₀ := fun M => by
    constructor
    · intro e
      exact Prod.ext rfl (Prod.ext ((hcnt _ _).2 (congrArg Weyl.Mon.q e)) ((hcnt _ _).2 (congrArg Weyl.Mon.p e)))
    · intro e
      have h2 := (hcnt _ _).1 (congrArg (fun c : Invariants H => c.2.1) e)
      have e3 : (((I.LP a' ++ M.restP).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = ((I.LP a' ++ M₀.restP).map fun g => some g.1 : List (OrbitsStar H)) := congrArg (fun c : Invariants H => c.2.2) e
      have h3 := (hcnt _ _).1 e3
      have h4 := congrArg Multiset.card e3
      simp only [Multiset.coe_card, List.length_map, List.length_append] at h4
      have h5 := M.length_restP
      have h6 := M₀.length_restP
      refine Weyl.Mon.ext h2 h3 ?_ rfl
      change (0 + 0 + M.dom.card : ℤ) = 0 + 0 + M₀.dom.card
      omega
  -- the parity of the free ends is fixed
  have hpar : ∀ M, mo M = mo M₀ → Weyl.parity W M.restP = Weyl.parity W M₀.restP := fun M e => by
    have h3 := (hcnt _ _).2 (congrArg Weyl.Mon.p e : Weyl.cnt (I.LP a' ++ M.restP) = Weyl.cnt (I.LP a' ++ M₀.restP))
    have h4 := (List.map_perm_map_iff fun g g' h => Subtype.ext (Option.some.inj h)).1 (Multiset.coe_eq_coe.1 h3)
    have h5 : Weyl.parity W (I.LP a' ++ M.restP) = Weyl.parity W (I.LP a' ++ M₀.restP) := Weyl.wpar_perm _ h4
    rw [Weyl.Pieces.parity_append, Weyl.Pieces.parity_append] at h5
    exact add_left_cancel h5
  set C : ℚ := Weyl.χ (Weyl.parity W (I.LN a) * Weyl.parity W (I.LN a') + Weyl.parity W (I.LP a) * Weyl.parity W (I.LP a') +
    (Weyl.parity W (I.LP a) + Weyl.parity W M₀.restP) * (Weyl.parity W (I.LN a) + Weyl.parity W (I.LP a) + Weyl.parity W (I.LN a') + Weyl.parity W (I.LP a'))) with hC
  have hmul := Weyl.wordT_mul (V := W) (I.LN a) (I.LP a) (I.LN a') (I.LP a') 0 0 0 0
  have h1 : Weyl.wordT W (I.LN a) (I.LP a) 0 0 * Weyl.wordT W (I.LN a') (I.LP a') 0 0 = 0 := by
    rw [Weyl.wordT_zero, Weyl.wordT_zero]
    rcases h with h | h <;> rw [h]
    · exact zero_mul _
    · exact mul_zero _
  have h2 := congrArg (fun x : Weyl.W W => x.1 (mo M₀)) (hmul.symm.trans h1)
  have h3 : ∑ M : Weyl.PMatch (I.LP a) (I.LN a'), (M.wsign (I.LN a) (I.LP a') W * ∏ i : M.dom, (W.κ ((I.LP a).get i.1) : ℚ)) *
      (Weyl.wordT W (M.restN ++ I.LN a) (I.LP a' ++ M.restP) (0 + 0 + M.dom.card) (0 + 0)).1 (mo M₀) = 0 := by
    refine Eq.trans ?_ h2
    rw [Weyl.MarkedPieces.apply_sum]; rfl
  have h4 : C * ∑ M : Weyl.PMatch (I.LP a) (I.LN a') with I.joinInv a a' M = I.joinInv a a' M₀, I.faceWeight a a' M = 0 := by
    rw [← h3, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [Weyl.Pieces.wordT_apply_eq]
    refine (if_congr (hiff M).symm rfl rfl).trans ?_
    by_cases hM : mo M = mo M₀
    · rw [if_pos hM, if_pos hM, M.wsign_eq_ksign_mul, hpar M hM, faceWeight, endSign, ← hM]
      change C * (_ * _ * _) = C * _ * _ * _
      ring
    · rw [if_neg hM]; exact (mul_eq_zero_of_right _ (if_neg hM)).symm
  exact (mul_eq_zero.1 h4).resolve_left (Weyl.χ_ne_zero _)

open Classical in
/-- **Classes with a repeated odd orbit do not contribute.** If all ends of `a` and `a'` are good orbits, and the ends of `a` or of `a'` contain an odd orbit twice with the same sign, the sum of the weights is zero. -/
theorem sum_faceWeight_inv_eq_zero_of_not_goodEnds (a a' : BClass H) (i : Invariants H) (h1 : AllGood a.1.2.2.1) (h2 : AllGood a.1.2.2.2) (h3 : AllGood a'.1.2.2.1) (h4 : AllGood a'.1.2.2.2)
    (h : ¬ ((GoodEnds par a.1.2.2.1 ∧ GoodEnds par a.1.2.2.2) ∧ GoodEnds par a'.1.2.2.1 ∧ GoodEnds par a'.1.2.2.2)) :
    ∑ M : Weyl.PMatch (I.LP a) (I.LN a') with I.joinInv a a' M = i, I.faceWeight a a' M = 0 := by
  refine I.sum_faceWeight_inv_eq_zero a a' i ?_
  by_contra hne
  push Not at hne
  have key : ∀ c : BClass H, AllGood c.1.2.2.1 → AllGood c.1.2.2.2 → Weyl.word (vars hN par) (I.LN c) (I.LP c) ≠ 0 → GoodEnds par c.1.2.2.1 ∧ GoodEnds par c.1.2.2.2 := fun c c1 c2 hc => by
    rw [← Weyl.wordT_zero, Weyl.wordT_ne_zero_iff] at hc
    have e1 := ((Building.RigidCount.coe_eq_toMultiset (l := I.LN c)).2 rfl).symm.trans (I.coe_L _ c1)
    have e2 := ((Building.RigidCount.coe_eq_toMultiset (l := I.LP c)).2 rfl).symm.trans (I.coe_L _ c2)
    rw [← e1, ← e2]
    exact ⟨goodEnds_of (hN := hN) fun g hg => (hc g hg).1, goodEnds_of (hN := hN) fun g hg => (hc g hg).2⟩
  exact h ⟨key a h1 h2 hne.1, key a' h3 h4 hne.2⟩

end ClassIntegrals

end SFT
