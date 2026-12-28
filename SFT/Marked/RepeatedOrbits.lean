import SFT.Marked.ClassPieces
import SFT.Algebra.MarkedZero

/-!
# Faces along curves with a repeated odd orbit

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, arXiv math/0010059, 1.8 and 2.2. In the word `q^N p^P` of the ends of a curve the variable of an odd orbit occurs at most once; if it occurs twice, the word is zero. For a face with
two floors this means: if an odd orbit occurs twice among the positive ends, or twice among the negative ends, of one floor, the weights of the matchings with a fixed joined class cancel. (Exchange the two ends.)

* `Weyl.wickExp_eq_faceExp_add`, `Weyl.PMatch.wsign_eq_ksign_mul`: the relation between the sign `W(M)` in the Weyl algebra and the sign `K(M)` at a boundary point, for words of any parity.
* **`ClassIntegrals.sum_faceWeight_eq_zero`**: the sum of `faceWeight` over the matchings `M ≠ ∅` with the joined class `b` is zero, if the ends of `a` or of `a'` contain an odd orbit twice with the same sign.
* `ClassIntegrals.sum_faceWeight_eq_zero_of_not_goodEnds`: the same with the condition `GoodEnds` for the ends.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Set Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

namespace Weyl

variable {O : Type*} {V : Vars O}

section Labels

variable {L : Type*} {ℓ : L → O}

/-- **The two signs for words of any parity.** With `n, p, m, u` the parities of `N_v, P_v, N_u, P_u` and `z` the parity of the matched ends, `W(M) = K(M) + n m + p u + z (n + p + m + u)`. -/
theorem wickExp_eq_faceExp_add {Nv Pv Nu Pu : List L} (hn : (Nv ++ Pv ++ Nu ++ Pu).Nodup) {r : List (L × L)} (h : IsMatching ℓ Pv Nu r) :
    wickExp V ℓ Nv Pv Nu Pu r = faceExp V ℓ Nv Pv Nu Pu r + (wpar (lpar V ℓ) Nv * wpar (lpar V ℓ) Nu + wpar (lpar V ℓ) Pv * wpar (lpar V ℓ) Pu +
      wpar (lpar V ℓ) (r.map Prod.fst) * (wpar (lpar V ℓ) Nv + wpar (lpar V ℓ) Pv + wpar (lpar V ℓ) Nu + wpar (lpar V ℓ) Pu)) := by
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
  have key : ∀ n p m u z R S : ZMod 2, z + S = p → z + R = m →
      (n * p + n * m + n * u + p * m + p * u + m * u) + z + (R * u + R * S + n * u + n * S) = n * m + p * u + z * (n + p + m + u) := by decide
  have key' := key (wpar (lpar V ℓ) Nv) _ _ (wpar (lpar V ℓ) Pu) _ _ _ wS wR
  linear_combination (norm := (ring_nf; reduce_mod_char)) key' + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k3 + k9 + hFF

end Labels

/-- `W(M) = ± K(M)`; the sign depends on the lists of the ends and on the parity of the matched ends. -/
theorem PMatch.wsign_eq_ksign_mul {Nv Pv Nu Pu : List O} (e : PMatch Pv Nu) :
    e.wsign Nv Pu V = χ (parity V Nv * parity V Nu + parity V Pv * parity V Pu + (parity V Pv + parity V e.restP) * (parity V Nv + parity V Pv + parity V Nu + parity V Pu)) * e.ksign Nv Pu V := by
  have p1 : wpar (lpar V (posL Nv Pv Nu Pu)) (lNv Nv Pv Nu Pu) = parity V Nv := (wpar_pos _ _).trans (congrArg (parity V) (List.map_get_finRange Nv))
  have p2 : wpar (lpar V (posL Nv Pv Nu Pu)) (lPv Nv Pv Nu Pu) = parity V Pv := (wpar_pos _ _).trans (congrArg (parity V) (List.map_get_finRange Pv))
  have p3 : wpar (lpar V (posL Nv Pv Nu Pu)) (lNu Nv Pv Nu Pu) = parity V Nu := (wpar_pos _ _).trans (congrArg (parity V) (List.map_get_finRange Nu))
  have p4 : wpar (lpar V (posL Nv Pv Nu Pu)) (lPu Nv Pv Nu Pu) = parity V Pu := (wpar_pos _ _).trans (congrArg (parity V) (List.map_get_finRange Pu))
  have hn := nodup_labels Nv Pv Nu Pu
  have hM := e.isMatching (Nv := Nv) (Pu := Pu)
  have h := wickExp_eq_faceExp_add hn hM (V := V)
  have hPn : (lPv Nv Pv Nu Pu).Nodup := (List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1 hn).1).1).2.1
  have p5 := wpar_perm (lpar V (posL Nv Pv Nu Pu)) (freeOf_perm hPn (hM.fst.nodup hPn) hM.fst_subset)
  have p6 : wpar (lpar V (posL Nv Pv Nu Pu)) (freeOf (lPv Nv Pv Nu Pu) ((e.lpairs (Nv := Nv) (Pu := Pu)).map Prod.fst)) = parity V e.restP := by
    rw [e.freeOf_lPv]; exact wpar_pos _ _
  rw [wpar_append, p6, p2] at p5
  have p7 : wpar (lpar V (posL Nv Pv Nu Pu)) ((e.lpairs (Nv := Nv) (Pu := Pu)).map Prod.fst) = parity V Pv + parity V e.restP := by
    rw [← p5, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [p1, p2, p3, p4, p7] at h
  rw [e.wsign_eq, e.ksign_eq, h, χ_add, mul_comm]

end Weyl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] [CompactSpace Q] {τ : Type*}

namespace ClassIntegrals

variable {hN : H.IsNondegenerate} {par : orbits H → ZMod 2} {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (I : ClassIntegrals hN par odd 𝕜)

open Classical in
/-- **A repeated odd orbit gives zero.** If the word of the ends of the class `a` or of the class `a'` is zero in the Weyl algebra (an odd orbit occurs twice among the ends of one sign), the sum of the weights of the matchings `M ≠ ∅` with the joined class `b` is zero. -/
theorem sum_faceWeight_eq_zero (a a' b : BClass H) (h : Weyl.word (vars hN par) (I.LN a) (I.LP a) = 0 ∨ Weyl.word (vars hN par) (I.LN a') (I.LP a') = 0) :
    ∑ M : Weyl.PMatch (I.LP a) (I.LN a') with M.dom.Nonempty ∧ I.joinCls a a' M = b, I.faceWeight a a' M = 0 := by
  by_cases h0 : ∃ M₀ : Weyl.PMatch (I.LP a) (I.LN a'), M₀.dom.Nonempty ∧ I.joinCls a a' M₀ = b
  swap
  · exact Finset.sum_eq_zero fun M hM => absurd ⟨M, (Finset.mem_filter.1 hM).2⟩ h0
  obtain ⟨M₀, hne, rfl⟩ := h0
  set W := vars hN par
  let mo : Weyl.PMatch (I.LP a) (I.LN a') → Weyl.Mon (Good H) := fun M => ⟨Weyl.cnt (M.restN ++ I.LN a), Weyl.cnt (I.LP a' ++ M.restP), 0 + 0 + M.dom.card, 0 + 0⟩
  have hiff : ∀ M, mo M = mo M₀ ↔ M.dom.Nonempty ∧ I.joinCls a a' M = I.joinCls a a' M₀ := fun M => by
    constructor
    · intro e
      have e1 : Weyl.cnt (M.restN ++ I.LN a) = Weyl.cnt (M₀.restN ++ I.LN a) := congrArg Weyl.Mon.q e
      have e2 : Weyl.cnt (I.LP a' ++ M.restP) = Weyl.cnt (I.LP a' ++ M₀.restP) := congrArg Weyl.Mon.p e
      have e3 : (0 + 0 + M.dom.card : ℤ) = 0 + 0 + M₀.dom.card := congrArg Weyl.Mon.h e
      have e4 : M.dom.card = M₀.dom.card := by omega
      refine ⟨Finset.card_pos.1 (e4 ▸ Finset.card_pos.2 hne), Prod.ext (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ ?_))) rfl⟩
      · change ({_ + (M.dom.card : ℤ) - 1} : Multiset ℤ) = {_ + (M₀.dom.card : ℤ) - 1}; rw [e4]
      · exact (Building.RigidCount.coe_eq_toMultiset.2 e1).trans (Building.RigidCount.coe_eq_toMultiset.2 rfl).symm
      · exact (Building.RigidCount.coe_eq_toMultiset.2 e2).trans (Building.RigidCount.coe_eq_toMultiset.2 rfl).symm
    · rintro ⟨-, e⟩
      have h1 : ({a.1.1.sum + a'.1.1.sum + M.dom.card - 1} : Multiset ℤ) = {a.1.1.sum + a'.1.1.sum + M₀.dom.card - 1} := congrArg (fun c : BClass H => c.1.1) e
      have h2 := Building.RigidCount.coe_eq_toMultiset.1 ((congrArg (fun c : BClass H => c.1.2.2.1) e).trans (Building.RigidCount.coe_eq_toMultiset.2 rfl))
      have h3 := Building.RigidCount.coe_eq_toMultiset.1 ((congrArg (fun c : BClass H => c.1.2.2.2) e).trans (Building.RigidCount.coe_eq_toMultiset.2 rfl))
      have h4 := Multiset.singleton_inj.1 h1
      refine Weyl.Mon.ext h2 h3 ?_ rfl
      change (0 + 0 + M.dom.card : ℤ) = 0 + 0 + M₀.dom.card
      omega
  -- the parity of the free ends is fixed
  have hpar : ∀ M, mo M = mo M₀ → Weyl.parity W M.restP = Weyl.parity W M₀.restP := fun M e => by
    have e2 : Weyl.cnt (I.LP a' ++ M.restP) = Weyl.cnt (I.LP a' ++ M₀.restP) := congrArg Weyl.Mon.p e
    have h3 := (Building.RigidCount.coe_eq_toMultiset.2 e2).trans (Building.RigidCount.coe_eq_toMultiset.2 rfl).symm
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
  have h4 : C * ∑ M : Weyl.PMatch (I.LP a) (I.LN a') with M.dom.Nonempty ∧ I.joinCls a a' M = I.joinCls a a' M₀, I.faceWeight a a' M = 0 := by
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
/-- **Classes with a repeated odd orbit do not contribute to a face.** If all ends of `a` and `a'` are good orbits, and the ends of `a` or of `a'` contain an odd orbit twice with the same sign, the sum of the weights is zero. -/
theorem sum_faceWeight_eq_zero_of_not_goodEnds (a a' b : BClass H) (h1 : AllGood a.1.2.2.1) (h2 : AllGood a.1.2.2.2) (h3 : AllGood a'.1.2.2.1) (h4 : AllGood a'.1.2.2.2)
    (h : ¬ ((GoodEnds par a.1.2.2.1 ∧ GoodEnds par a.1.2.2.2) ∧ GoodEnds par a'.1.2.2.1 ∧ GoodEnds par a'.1.2.2.2)) :
    ∑ M : Weyl.PMatch (I.LP a) (I.LN a') with M.dom.Nonempty ∧ I.joinCls a a' M = b, I.faceWeight a a' M = 0 := by
  refine I.sum_faceWeight_eq_zero a a' b ?_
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
