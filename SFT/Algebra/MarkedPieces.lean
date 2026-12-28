import SFT.Algebra.MarkedLetters
import SFT.Algebra.FaceSign
import SFT.Algebra.CoefficientField
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.List

/-!
# The Hamiltonian with closed forms: `H(t) H(t) = 0`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, arXiv math/0010059, 2.2. Let `Θ_i`, `i ∈ τ`, be finitely many closed forms. For a class `x` of curves with the negative ends `N_x`, the positive ends `P_x`, genus `g_x`, area `A_x`, and for a word `w` of forms let `c(x, w)` be the integral of `Ω_w`, the sum over all distributions of the letters of `w` over the marked points. Then

`H(t) = ∑_x ∑_a (1/a!) (-1)^{|N| |P| + |N| + k (k - 1) / 2} c(x, w_a) q^N p^P t^{w_a} ħ^{g - 1} T^A`,

where `a` runs over the multi-indices, `w_a` is a word with the letters `a`, and `k` is the number of its odd letters. The product `c(x, w) t^w` depends only on `a` (`perm_sign`), and `r! / a!` words have the letters `a`; so this is the sum over all words `w` of length `r` with the factor `1/r!`.

* `MarkedPieces`: the ends, the genus, the area and the integrals, with coefficients in a field `𝕜` of characteristic `0`; the index set stands for classes of curves with chosen lists of ends.
* `MarkedPieces.H`, `isOdd_H`: `H(t)` and its parity.
* `MarkedPieces.Boundary`: for each type of the free ends and each word `w` the sum of `(-1)^{ind u} ε(w', w'') c(v, w') c(u, w'') K(M) ∏ κ` over the pairs `(v, u)`, `v` below `u`, the splittings of `w` into `w'` on `v` and `w''` on `u`, and the matchings `M ≠ ∅` is zero. `ε` is the sign which brings `w` into the order `w'' w'`, `K(M)` the sign at a boundary point, `ind u = 1 + |w''|` modulo `2`.
* **`MarkedPieces.H_mul_H_iff`**: this is equivalent to `H(t) H(t) = 0`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function

variable {O τ : Type*}

/-- **A family of classes of curves with marked points.** `c x w` is the integral over the class `x` for the word `w` of closed forms. -/
structure MarkedPieces (V : Vars O) (odd : τ → Prop) (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] (X : Type*) where
  /-- the letters of the negative ends -/
  N : X → List O
  /-- the letters of the positive ends -/
  P : X → List O
  /-- the genus -/
  g : X → ℤ
  /-- the area -/
  A : X → ℝ
  /-- the integral for a word of forms -/
  c : X → List τ → 𝕜
  /-- the forms commute in the graded sense -/
  swap : ∀ x l i j l', c x (l ++ i :: j :: l') = (χ (formPar odd i * formPar odd j) : 𝕜) * c x (l ++ j :: i :: l')
  /-- the degree of the form is the dimension -/
  par : ∀ x w, c x w ≠ 0 → parity V (P x) + parity V (N x) = 1 + wpar (formPar odd) w
  bdd : ∃ b : ℝ, ∀ x w, c x w ≠ 0 → b ≤ g x ∧ b ≤ A x
  finite : ∀ C : ℝ, {x | ∃ w, c x w ≠ 0 ∧ ((P x).map V.T).sum + w.length + g x + A x ≤ C}.Finite

/-- A word of forms with given numbers of the letters. -/
def wd (a : τ →₀ ℕ) : List τ := (exists_cnt a).choose

@[simp] theorem cnt_wd (a : τ →₀ ℕ) : cnt (wd a) = a := (exists_cnt a).choose_spec

namespace MarkedPieces

variable {V : Vars O} [Finite τ] {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {X : Type*} (S : MarkedPieces V odd 𝕜 X)

/-! ## 1. The generating series -/

/-- The exponent `|N| |P| + |N| + k (k - 1) / 2` of the sign in `H(t)`. -/
def sg (x : X) (w : List τ) : ZMod 2 := parity V (S.N x) * parity V (S.P x) + parity V (S.N x) + tri (formPar odd) w

/-- The word `q^N p^P t^w ħ^{g-1} T^A`. -/
def mword (x : X) (w : List τ) : W (V.withForms τ odd) := markedWord V odd (S.N x) (S.P x) w (S.g x - 1) (S.A x)

open Classical in
/-- The words with a coefficient which is not zero. -/
def term (i : X × (τ →₀ ℕ)) : W (V.withForms τ odd) := if S.c i.1 (wd i.2) = 0 then 0 else S.mword i.1 (wd i.2)

/-- The coefficient of a word. -/
def coef (i : X × (τ →₀ ℕ)) : 𝕜 := (χ (S.sg i.1 (wd i.2)) : 𝕜) * S.c i.1 (wd i.2) / fac 𝕜 i.2

theorem act_word (P : List O) (w : List τ) : (V.withForms τ odd).act (cnt (P.map Sum.inl ++ w.map Sum.inr)) = (P.map V.T).sum + w.length := by
  rw [act_cnt, List.map_append, List.sum_append, List.map_map, List.map_map]
  congr 1
  change (w.map fun _ => (1 : ℝ)).sum = _
  simp

theorem term_ne {i : X × (τ →₀ ℕ)} {m : Mon (O ⊕ τ)} (h : (S.term i).1 m ≠ 0) : S.c i.1 (wd i.2) ≠ 0 ∧
    m = ⟨cnt ((S.N i.1).map Sum.inl), cnt ((S.P i.1).map Sum.inl ++ (wd i.2).map Sum.inr), S.g i.1 - 1, S.A i.1⟩ ∧ m.IsReduced (V.withForms τ odd) := by
  classical
  unfold term at h
  split_ifs at h with h1
  · exact absurd rfl h
  · refine ⟨h1, ?_, W.isReduced _ h⟩
    rw [mword, markedWord, wordT_apply] at h
    by_contra h3
    exact h (if_neg fun h4 => h3 h4.1)

/-- The contributions can be summed. -/
theorem locFin : LocFin (D := (V.withForms τ odd).data) S.term := by
  obtain ⟨b, hb⟩ := S.bdd
  let typ : X × (τ →₀ ℕ) → Mon (O ⊕ τ) := fun i => ⟨cnt ((S.N i.1).map Sum.inl), cnt ((S.P i.1).map Sum.inl ++ (wd i.2).map Sum.inr), S.g i.1 - 1, S.A i.1⟩
  have hv : ∀ i, (V.withForms τ odd).val (typ i) = ((S.P i.1).map V.T).sum + (wd i.2).length + S.g i.1 + S.A i.1 - 1 := fun i => by
    simp only [Vars.val, typ, act_word]; push_cast; ring
  have hf : ∀ C : ℝ, {i : X × (τ →₀ ℕ) | S.c i.1 (wd i.2) ≠ 0 ∧ (V.withForms τ odd).val (typ i) ≤ C}.Finite := by
    intro C
    obtain ⟨n, hn⟩ := exists_nat_ge (C + 1 - 2 * b)
    refine ((S.finite (C + 1)).prod ((List.finite_length_le τ n).image cnt)).subset ?_
    rintro ⟨x, a⟩ ⟨h1, h2⟩
    rw [hv] at h2
    refine ⟨⟨wd a, h1, by simp only at h2; linarith⟩, wd a, ?_, cnt_wd a⟩
    obtain ⟨h3, h4⟩ := hb x _ h1
    have h5 := sumT_nonneg (V := V) (S.P x)
    simp only at h2
    have : ((wd a).length : ℝ) ≤ n := by linarith
    exact_mod_cast this
  refine ⟨⟨{m | m.IsReduced (V.withForms τ odd) ∧ ∃ i, S.c i.1 (wd i.2) ≠ 0 ∧ m = typ i}, ⟨fun m hm => hm.1, ⟨b - 1, ?_⟩, fun C => ?_⟩, fun i m hm => ?_⟩, fun m => ?_⟩
  · rintro m ⟨-, i, hi, rfl⟩
    have := hb _ _ hi
    refine ⟨?_, by change b - 1 ≤ S.A i.1; linarith⟩
    change b - 1 ≤ ((S.g i.1 - 1 : ℤ) : ℝ); push_cast; linarith
  · refine ((hf C).image typ).subset ?_
    rintro m ⟨⟨-, i, hi, rfl⟩, hC⟩
    exact ⟨i, ⟨hi, hC⟩, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := S.term_ne hm
    exact ⟨h3, i, h1, h2⟩
  · refine (hf ((V.withForms τ odd).val m)).subset fun i hi => ?_
    obtain ⟨h1, h2, -⟩ := S.term_ne hi
    exact ⟨h1, by rw [h2]⟩

/-- **The Hamiltonian `H(t)`.** -/
def H : (V.withForms τ odd).data.over 𝕜 := wsum S.coef S.term S.locFin

theorem H_apply (m : Mon (O ⊕ τ)) : S.H.1 m = ∑ᶠ i, S.coef i * ((S.term i).1 m : 𝕜) := rfl

theorem parity_withForms (N P : List O) (w : List τ) (h : ℤ) (A : ℝ) :
    (V.withForms τ odd).mpar ⟨cnt (N.map Sum.inl), cnt (P.map Sum.inl ++ w.map Sum.inr), h, A⟩ = parity V N + parity V P + wpar (formPar odd) w := by
  have hw : parity (V.withForms τ odd) (w.map Sum.inr) = wpar (formPar odd) w := by
    rw [parity, wpar, List.map_map, ← lpar_inr V odd]; rfl
  rw [mpar_cnt, Pieces.parity_append, (isIncl_withForms V odd).parity_map, (isIncl_withForms V odd).parity_map, hw, add_assoc]

/-- **`H(t)` is odd**: all its monomials have odd parity. -/
theorem isOdd_H (m : Mon (O ⊕ τ)) (h : S.H.1 m ≠ 0) : (V.withForms τ odd).mpar m = 1 := by
  obtain ⟨i, hi⟩ := not_forall.1 fun h' => h (finsum_eq_zero_of_forall_eq_zero h')
  obtain ⟨h1, h2, -⟩ := S.term_ne (Rat.cast_ne_zero.1 (right_ne_zero_of_mul hi))
  rw [h2, parity_withForms, add_comm (parity V _), S.par _ _ h1, add_assoc, two_eq_zero', add_zero]

/-! ## 2. The boundary identity -/

/-- The type of the join of `v` (below) and `u` (above) along `M`. -/
def joinMon (v u : X) (M : PMatch (S.P v) (S.N u)) : Mon O :=
  ⟨cnt (M.restN ++ S.N v), cnt (S.P u ++ M.restP), S.g v + S.g u + M.dom.card - 2, S.A v + S.A u⟩

/-- The sign and the angles at a matching, with the coefficient of the word of the free ends. -/
def matchWeight (m : Mon O) (v u : X) (M : PMatch (S.P v) (S.N u)) : ℚ :=
  M.ksign (S.N v) (S.P u) V * (∏ i : M.dom, (V.κ ((S.P v).get i.1) : ℚ)) * (word V (M.restN ++ S.N v) (S.P u ++ M.restP)).1 ⟨m.q, m.p, 0, 0⟩

open Classical in
/-- **The faces of type `m`**: the sum over the matchings `M ≠ ∅` of the ends `P_v` with the ends `N_u`. -/
def faceSum (m : Mon O) (vu : X × X) : ℚ :=
  ∑ M : PMatch (S.P vu.1) (S.N vu.2) with M.dom.Nonempty ∧ S.joinMon vu.1 vu.2 M = m, S.matchWeight m vu.1 vu.2 M

/-- **The integrals over the two floors**: the sum over the splittings of `w` into `w'` on `v` and `w''` on `u` of `(-1)^{ind u} ε(w', w'') c(v, w') c(u, w'')`, where `ind u = 1 + |w''|`. -/
def floorSum (w : List τ) (vu : X × X) : 𝕜 :=
  ((splits (formPar odd) w).map fun s => (χ (s.2.2 + (1 + wpar (formPar odd) s.2.1)) : 𝕜) * S.c vu.1 s.1 * S.c vu.2 s.2.1).sum

/-- A word without a repeated odd letter; for the other words `t^w = 0`. -/
def IsFree (odd : τ → Prop) (w : List τ) : Prop := ∀ i, odd i → cnt w i ≤ 1

/-- **The boundary identity.** -/
def Boundary : Prop := ∀ (m : Mon O) (w : List τ), IsFree odd w → ∑ᶠ vu : X × X, S.floorSum w vu * (S.faceSum m vu : 𝕜) = 0

open Classical in
/-- The part of the empty matching. -/
def freeSum (m : Mon O) (vu : X × X) : ℚ := if S.joinMon vu.1 vu.2 (Pieces.emptyMatch _ _) = m then S.matchWeight m vu.1 vu.2 (Pieces.emptyMatch _ _) else 0

omit [Finite τ] in
open Classical in
theorem faceSum_add_freeSum (m : Mon O) (v u : X) : S.faceSum m (v, u) + S.freeSum m (v, u) = ∑ M : PMatch (S.P v) (S.N u) with S.joinMon v u M = m, S.matchWeight m v u M := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun M => S.joinMon v u M = m) fun M => M.dom.Nonempty, Finset.filter_filter, Finset.filter_filter]
  refine congrArg₂ (· + ·) (by rw [faceSum]; simp only [and_comm]) ?_
  have hem : ¬ (Pieces.emptyMatch (S.P v) (S.N u)).dom.Nonempty := Finset.not_nonempty_empty
  unfold freeSum
  split_ifs with h
  · symm
    rw [Finset.sum_eq_single (Pieces.emptyMatch _ _)]
    · exact fun M hM hne => absurd (Pieces.eq_emptyMatch (Finset.mem_filter.1 hM).2.2) hne
    · exact fun h' => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hem⟩) h'
  · refine (Finset.sum_eq_zero fun M hM => ?_).symm
    obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hM
    exact absurd (Pieces.eq_emptyMatch h4 ▸ h3) h

omit [Finite τ] in
theorem joinMon_empty_swap (v u : X) : S.joinMon v u (Pieces.emptyMatch _ _) = S.joinMon u v (Pieces.emptyMatch _ _) := by
  simp only [joinMon, Pieces.emptyMatch_restN, Pieces.emptyMatch_restP]
  ext1
  · exact cnt_perm List.perm_append_comm
  · exact cnt_perm List.perm_append_comm
  · simp only [Pieces.emptyMatch, Finset.card_empty]; ring
  · simp only; ring

omit [Finite τ] in
theorem freeSum_swap (m : Mon O) (v u : X) : S.freeSum m (u, v) =
    χ ((parity V (S.P v) + parity V (S.N v)) * (parity V (S.P u) + parity V (S.N u))) * S.freeSum m (v, u) := by
  classical
  have hP : ∀ x y, ∏ i : (Pieces.emptyMatch (S.P x) (S.N y)).dom, (V.κ ((S.P x).get i.1) : ℚ) = 1 := fun x y =>
    Finset.prod_eq_one fun i _ => absurd i.2 (Finset.notMem_empty _)
  unfold freeSum
  simp only [S.joinMon_empty_swap u v]
  split_ifs
  · unfold matchWeight
    rw [hP, hP, Pieces.emptyMatch_ksign, Pieces.emptyMatch_ksign]
    simp only [Pieces.emptyMatch_restN, Pieces.emptyMatch_restP]
    have h1 := congrArg (fun f : W V => f.1 ⟨m.q, m.p, 0, 0⟩) (Pieces.word_append_comm (V := V) (S.N v) (S.N u) (S.P v) (S.P u))
    change _ = χ _ * _ at h1
    rw [h1, mul_one, mul_one, ← mul_assoc, ← mul_assoc, ← χ_add, ← χ_add]
    congr 2
    linear_combination (norm := (ring_nf; reduce_mod_char))
  · rw [mul_zero]

omit [Finite τ] in
/-- The parts without contraction cancel. -/
theorem floorSum_freeSum_swap (m : Mon O) (w : List τ) (v u : X) :
    S.floorSum w (u, v) * (S.freeSum m (u, v) : 𝕜) = -(S.floorSum w (v, u) * (S.freeSum m (v, u) : 𝕜)) := by
  rw [S.freeSum_swap m v u]
  unfold floorSum
  rw [sum_splits_swap (formPar odd) w fun a b ε => (χ (ε + (1 + wpar (formPar odd) b)) : 𝕜) * S.c u a * S.c v b, ← neg_mul, neg_eq_neg_one_mul (List.sum _),
    ← List.sum_map_mul_left, ← List.sum_map_mul_right, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  by_cases h1 : S.c v s.1 = 0
  · simp [h1]
  by_cases h2 : S.c u s.2.1 = 0
  · simp [h2]
  rw [S.par _ _ h1, S.par _ _ h2]
  have h3 : ∀ e a b : ZMod 2, e + a * b + (1 + a) + (1 + a) * (1 + b) = 1 + (e + (1 + b)) := by decide
  have h4 := congrArg χ (h3 s.2.2 (wpar (formPar odd) s.1) (wpar (formPar odd) s.2.1))
  rw [χ_add _ ((1 + _) * _), χ_add 1, χ_one] at h4
  have h5 := congrArg (Rat.cast : ℚ → 𝕜) h4
  push_cast at h5 ⊢
  linear_combination (S.c v s.1 * S.c u s.2.1 * (S.freeSum m (v, u) : 𝕜)) * h5

omit [Finite τ] in
theorem finite_words (w : List τ) (C : ℝ) : {x | S.c x w ≠ 0 ∧ ((S.P x).map V.T).sum + S.g x + S.A x ≤ C}.Finite :=
  (S.finite (C + w.length)).subset fun x hx => ⟨w, hx.1, by linarith [hx.2]⟩

omit [Finite τ] in
/-- **For each type and each word only finitely many pairs contribute.** -/
theorem pairs_finite (m : Mon O) (w : List τ) : {vu : X × X | S.floorSum w vu ≠ 0 ∧ ∃ M, S.joinMon vu.1 vu.2 M = m}.Finite := by
  obtain ⟨b, hb⟩ := S.bdd
  have key : ∀ w' w'' : List τ, {vu : X × X | S.c vu.1 w' ≠ 0 ∧ S.c vu.2 w'' ≠ 0 ∧ ∃ M, S.joinMon vu.1 vu.2 M = m}.Finite := by
    intro w' w''
    have hu := S.finite_words w'' (V.act m.p + (m.h + 2 - b) + (m.A - b))
    refine (hu.biUnion fun u _ => (S.finite_words w' (V.act m.p + ((S.N u).map V.T).sum + (m.h + 2 - S.g u) + (m.A - S.A u))).prod (Set.finite_singleton u)).subset ?_
    rintro ⟨v, u⟩ ⟨h1, h2, M, rfl⟩
    obtain ⟨b1, b2⟩ := hb v _ h1
    have e1 : V.act (S.joinMon v u M).p = ((S.P u).map V.T).sum + (M.restP.map V.T).sum := by
      simp only [joinMon]; rw [act_cnt, List.map_append, List.sum_append]
    have e2 : ((S.joinMon v u M).h : ℝ) = S.g v + S.g u + M.dom.card - 2 := by simp only [joinMon]; push_cast; ring
    have e3 : (S.joinMon v u M).A = S.A v + S.A u := rfl
    have e4 : (0 : ℝ) ≤ M.dom.card := Nat.cast_nonneg _
    have e5 := Pieces.sumT_split (V := V) M
    have e6 := sumT_nonneg (V := V) M.restP
    have e7 := sumT_nonneg (V := V) (S.P u)
    refine Set.mem_biUnion (x := u) ⟨h2, ?_⟩ ⟨⟨h1, ?_⟩, rfl⟩
    · rw [e1, e2, e3]; linarith
    · simp only; rw [e1, e2, e3]; linarith
  refine ((List.finite_toSet (splits (formPar odd) w)).biUnion fun s _ => key s.1 s.2.1).subset ?_
  rintro vu ⟨h1, h2⟩
  obtain ⟨y, hy, hne⟩ := List.exists_mem_ne_zero_of_sum_ne_zero h1
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
  exact Set.mem_biUnion (x := s) hs ⟨right_ne_zero_of_mul (left_ne_zero_of_mul hne), right_ne_zero_of_mul hne, h2⟩

omit [Finite τ] in
/-- The sum over all pairs is the sum over the faces. -/
theorem finsum_faces (m : Mon O) (w : List τ) : ∑ᶠ vu : X × X, S.floorSum w vu * ((S.faceSum m vu + S.freeSum m vu : ℚ) : 𝕜) =
    ∑ᶠ vu : X × X, S.floorSum w vu * (S.faceSum m vu : 𝕜) := by
  classical
  have hF : (support fun vu => S.floorSum w vu * (S.faceSum m vu : 𝕜)).Finite := (S.pairs_finite m w).subset fun vu h => by
    obtain ⟨M, hM, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Rat.cast_ne_zero.1 (right_ne_zero_of_mul h))
    exact ⟨left_ne_zero_of_mul h, M, (Finset.mem_filter.1 hM).2.2⟩
  have hE : (support fun vu => S.floorSum w vu * (S.freeSum m vu : 𝕜)).Finite := (S.pairs_finite m w).subset fun vu h => by
    refine ⟨left_ne_zero_of_mul h, Pieces.emptyMatch _ _, ?_⟩
    by_contra h1
    exact right_ne_zero_of_mul h (by rw [freeSum, if_neg h1, Rat.cast_zero])
  have h3 : ∑ᶠ vu, S.floorSum w vu * (S.freeSum m vu : 𝕜) = 0 := by
    have h4 := (finsum_comp_equiv (Equiv.prodComm X X) (f := fun vu => S.floorSum w vu * (S.freeSum m vu : 𝕜))).symm
    have h5 : ∀ vu : X × X, S.floorSum w (Equiv.prodComm X X vu) * (S.freeSum m (Equiv.prodComm X X vu) : 𝕜) = -(S.floorSum w vu * (S.freeSum m vu : 𝕜)) :=
      fun vu => S.floorSum_freeSum_swap m w vu.1 vu.2
    simp only [h5, finsum_neg_distrib] at h4
    exact self_eq_neg.1 h4
  simp only [Rat.cast_add, mul_add]
  rw [finsum_add_distrib hF hE, h3, add_zero]

/-! ## 3. The coefficients of `H(t) H(t)` -/

/-- The monomial `m t^a`. -/
def withT (m : Mon O) (a : τ →₀ ℕ) : Mon (O ⊕ τ) := ⟨m.q.mapDomain Sum.inl, m.p.mapDomain Sum.inl + a.mapDomain Sum.inr, m.h, m.A⟩

omit [Finite τ] in
theorem withT_inr (m : Mon O) (a : τ →₀ ℕ) : (withT m a).p.comapDomain Sum.inr Sum.inr_injective.injOn = a := by
  ext i
  rw [Finsupp.comapDomain_apply, withT, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add]

omit [Finite τ] in
theorem withT_cnt (N P : List O) (w : List τ) (h : ℤ) (A : ℝ) :
    (⟨cnt (N.map Sum.inl), cnt (P.map Sum.inl ++ w.map Sum.inr), h, A⟩ : Mon (O ⊕ τ)) = withT ⟨cnt N, cnt P, h, A⟩ (cnt w) := by
  rw [cnt_append, cnt_map, cnt_map, cnt_map]; rfl

theorem isReduced_withT {m : Mon O} {w : List τ} : (withT m (cnt w)).IsReduced (V.withForms τ odd) ↔ m.IsReduced V ∧ IsFree odd w := by
  have h1 : ∀ o, (withT m (cnt w)).q (Sum.inl o) = m.q o := fun o => Finsupp.mapDomain_apply Sum.inl_injective _ _
  have h2 : ∀ i, (withT m (cnt w)).q (Sum.inr i) = 0 := fun i => Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  have h3 : ∀ o, (withT m (cnt w)).p (Sum.inl o) = m.p o := fun o => by
    rw [withT, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
  have h4 : ∀ i, (withT m (cnt w)).p (Sum.inr i) = cnt w i := fun i => by
    rw [withT, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add]
  constructor
  · intro h
    refine ⟨fun o ho => ?_, fun i hi => ?_⟩
    · have := h (Sum.inl o) ho; rwa [h1, h3] at this
    · have := h (Sum.inr i) hi; rw [h4] at this; exact this.2
  · rintro ⟨h, h'⟩ (o | i) ho
    · rw [h1, h3]; exact h o ho
    · rw [h2, h4]; exact ⟨Nat.zero_le _, h' i ho⟩

/-- A permutation of a word changes the integral and `t^w` by the same sign. -/
theorem perm_sign (x : X) {w w' : List τ} (h : w.Perm w') : ∀ l : List τ, ∃ s : ZMod 2, S.c x (l ++ w) = (χ s : 𝕜) * S.c x (l ++ w') ∧ tWord V odd w = χ s • tWord V odd w' := by
  induction h with
  | nil => exact fun l => ⟨0, by simp, by simp⟩
  | @cons i w w' h ih =>
    intro l
    obtain ⟨s, h1, h2⟩ := ih (l ++ [i])
    refine ⟨s, by simpa using h1, ?_⟩
    rw [tWord_cons, tWord_cons, h2, mul_smul_comm]
  | swap i j w =>
    intro l
    refine ⟨formPar odd j * formPar odd i, S.swap x l j i w, ?_⟩
    have h1 := tWord_comm (V := V) (odd := odd) [j] [i]
    simp only [wpar_cons, wpar_nil, add_zero] at h1
    have h2 := congrArg (· * tWord V odd w) h1
    simpa only [smul_mul_assoc, ← tWord_append, List.append_assoc, List.cons_append, List.nil_append] using h2
  | trans _ _ ih1 ih2 =>
    intro l
    obtain ⟨s, h1, h2⟩ := ih1 l
    obtain ⟨s', h3, h4⟩ := ih2 l
    refine ⟨s + s', ?_, ?_⟩
    · rw [h1, h3, χ_add]; push_cast; ring
    · rw [h2, h4, smul_smul, χ_add]

/-- The contribution of two classes and two words to a coefficient. -/
def pairCoef (n : Mon (O ⊕ τ)) (v u : X) (w' w'' : List τ) : 𝕜 :=
  (χ (S.sg v w' + S.sg u w'') : 𝕜) * S.c v w' * S.c u w'' * ((S.mword v w' * S.mword u w'').1 n : 𝕜)

/-- It depends only on the numbers of the letters. -/
theorem pairCoef_perm (n : Mon (O ⊕ τ)) (v u : X) {a a' b b' : List τ} (h : a.Perm a') (h' : b.Perm b') : S.pairCoef n v u a b = S.pairCoef n v u a' b' := by
  obtain ⟨s, h1, h2⟩ := S.perm_sign v h []
  obtain ⟨t, h3, h4⟩ := S.perm_sign u h' []
  simp only [List.nil_append] at h1 h3
  have e1 : S.mword v a = χ s • S.mword v a' := markedWord_congr h2 _ _ _ _
  have e2 : S.mword u b = χ t • S.mword u b' := markedWord_congr h4 _ _ _ _
  have e3 : ((S.mword v a * S.mword u b).1 n) = χ s * χ t * (S.mword v a' * S.mword u b').1 n := by
    rw [e1, e2, smul_mul_smul_comm]; rfl
  have e4 := congrArg (Rat.cast : ℚ → 𝕜) (χ_mul_self s)
  have e5 := congrArg (Rat.cast : ℚ → 𝕜) (χ_mul_self t)
  unfold pairCoef sg
  rw [h1, h3, e3, tri_perm _ h, tri_perm _ h']
  push_cast at e4 e5 ⊢
  linear_combination (χ (parity V (S.N v) * parity V (S.P v) + parity V (S.N v) + tri (formPar odd) a' + (parity V (S.N u) * parity V (S.P u) + parity V (S.N u) + tri (formPar odd) b')) : 𝕜) *
    S.c v a' * S.c u b' * ((S.mword v a' * S.mword u b').1 n : 𝕜) * ((χ t : 𝕜) * (χ t : 𝕜) * e4 + e5)

/-- The product of the words of two classes. -/
theorem mword_mul_mword (v u : X) (w' w'' : List τ) : S.mword v w' * S.mword u w'' = χ (wpar (formPar odd) w' * (parity V (S.N u) + parity V (S.P u))) •
    ∑ M : PMatch (S.P v) (S.N u), (M.wsign (S.N v) (S.P u) V * ∏ i : M.dom, (V.κ ((S.P v).get i.1) : ℚ)) •
      markedWord V odd (M.restN ++ S.N v) (S.P u ++ M.restP) (w' ++ w'') (S.g v + S.g u + M.dom.card - 2) (S.A v + S.A u) := by
  rw [mword, mword, wordT_mul_wordT]
  congr 1
  refine Finset.sum_congr rfl fun M _ => ?_
  congr 2; ring

theorem apply_sum {ι : Type*} (s : Finset ι) (F : ι → W V) (n : Mon O) : (∑ i ∈ s, F i).1 n = ∑ i ∈ s, (F i).1 n := by
  rw [Submodule.coe_sum, Finset.sum_apply]

/-- The monomials which occur in a product. -/
theorem exists_of_ne {n : Mon (O ⊕ τ)} {v u : X} {w' w'' : List τ} (h : (S.mword v w' * S.mword u w'').1 n ≠ 0) :
    ∃ m : Mon O, n = withT m (cnt w' + cnt w'') := by
  classical
  rw [mword_mul_mword] at h
  change χ _ * (∑ M, _ : W _).1 n ≠ 0 at h
  rw [apply_sum] at h
  obtain ⟨M, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have h2 : (markedWord V odd (M.restN ++ S.N v) (S.P u ++ M.restP) (w' ++ w'') (S.g v + S.g u + M.dom.card - 2) (S.A v + S.A u)).1 n ≠ 0 := right_ne_zero_of_mul h1
  rw [markedWord, wordT_apply] at h2
  by_contra h3
  rw [withT_cnt, cnt_append w' w''] at h2
  exact h2 (if_neg fun h4 => h3 ⟨_, h4.1⟩)

/-- **The coefficients of `H(t) H(t)`**, as a sum over the splittings of a word. -/
theorem H_mul_H_withT (m : Mon O) (w : List τ) : (S.H * S.H).1 (withT m (cnt w)) =
    ∑ᶠ vu : X × X, ((splits (formPar odd) w).map fun s => S.pairCoef (withT m (cnt w)) vu.1 vu.2 s.1 s.2.1).sum / fac 𝕜 (cnt w) := by
  classical
  set n := withT m (cnt w)
  have h1 : (S.H * S.H).1 n = ∑ᶠ p : (X × (τ →₀ ℕ)) × (X × (τ →₀ ℕ)), S.pairCoef n p.1.1 p.2.1 (wd p.1.2) (wd p.2.2) / (fac 𝕜 p.1.2 * fac 𝕜 p.2.2) := by
    refine (wsum_mul_wsum_apply S.coef S.coef S.locFin S.locFin n).trans (finsum_congr fun p => ?_)
    by_cases hv : S.c p.1.1 (wd p.1.2) = 0
    · simp [coef, pairCoef, hv]
    by_cases hu : S.c p.2.1 (wd p.2.2) = 0
    · simp [coef, pairCoef, hu]
    have e1 : S.term p.1 = S.mword p.1.1 (wd p.1.2) := if_neg hv
    have e2 : S.term p.2 = S.mword p.2.1 (wd p.2.2) := if_neg hu
    change _ * _ * (((S.term p.1 * S.term p.2 : W _).1 n : ℚ) : 𝕜) = _
    rw [e1, e2, coef, coef, pairCoef, χ_add]
    push_cast; ring
  have hfin : (support fun p : (X × (τ →₀ ℕ)) × (X × (τ →₀ ℕ)) => S.pairCoef n p.1.1 p.2.1 (wd p.1.2) (wd p.2.2) / (fac 𝕜 p.1.2 * fac 𝕜 p.2.2)).Finite := by
    refine (mul_pairs_finite S.locFin S.locFin n).subset fun p hp => ?_
    have h2 : S.pairCoef n p.1.1 p.2.1 (wd p.1.2) (wd p.2.2) ≠ 0 := fun h => hp (by simp only [h, zero_div])
    have hu : S.c p.2.1 (wd p.2.2) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h2)
    have hv : S.c p.1.1 (wd p.1.2) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h2))
    have e1 : S.term p.1 = S.mword p.1.1 (wd p.1.2) := if_neg hv
    have e2 : S.term p.2 = S.mword p.2.1 (wd p.2.2) := if_neg hu
    change (S.term p.1 * S.term p.2 : W _).1 n ≠ 0
    rw [e1, e2]
    exact Rat.cast_ne_zero.1 (right_ne_zero_of_mul h2)
  let e := Equiv.prodProdProdComm X X (τ →₀ ℕ) (τ →₀ ℕ)
  rw [h1, ← finsum_comp_equiv e, finsum_curry _ (hfin.preimage e.injective.injOn)]
  refine finsum_congr fun vu => ?_
  have h2 : ∀ s ∈ splits (formPar odd) w, S.pairCoef n vu.1 vu.2 s.1 s.2.1 = S.pairCoef n vu.1 vu.2 (wd (cnt s.1)) (wd (cnt s.2.1)) := fun s _ =>
    S.pairCoef_perm n vu.1 vu.2 (perm_of_cnt (cnt_wd _).symm) (perm_of_cnt (cnt_wd _).symm)
  rw [List.map_congr_left h2, sum_splits_cnt (formPar odd) w fun a b => S.pairCoef n vu.1 vu.2 (wd a) (wd b), mul_div_cancel_left₀ _ (fac_ne_zero 𝕜 _)]
  refine finsum_eq_sum_of_support_subset _ fun b hb => ?_
  have h3 : S.pairCoef n vu.1 vu.2 (wd b.1) (wd b.2) ≠ 0 := fun h => hb (by
    change S.pairCoef n vu.1 vu.2 (wd b.1) (wd b.2) / _ = 0
    rw [h, zero_div])
  obtain ⟨m', hm'⟩ := S.exists_of_ne (Rat.cast_ne_zero.1 (right_ne_zero_of_mul h3))
  rw [cnt_wd, cnt_wd] at hm'
  have h4 := congrArg (fun n : Mon (O ⊕ τ) => n.p.comapDomain Sum.inr Sum.inr_injective.injOn) hm'
  simp only [n, withT_inr] at h4
  exact Finset.mem_coe.2 (Finset.mem_antidiagonal.2 h4.symm)

/-- **The contribution of two classes**: up to one sign for `m` and `w`, it is the sum over the splittings and the matchings with the signs at the boundary. -/
theorem exists_sum_pairCoef (m : Mon O) {w : List τ} (hw : IsFree odd w) : ∃ z : ZMod 2, ∀ v u : X,
    ((splits (formPar odd) w).map fun s => S.pairCoef (withT m (cnt w)) v u s.1 s.2.1).sum = (χ z : 𝕜) * (S.floorSum w (v, u) * ((S.faceSum m (v, u) + S.freeSum m (v, u) : ℚ) : 𝕜)) := by
  classical
  have hcw : cnt (w.map (Sum.inr : τ → O ⊕ τ)) = (cnt w).mapDomain Sum.inr := cnt_map w
  obtain ⟨z, hz⟩ := exists_sign (isIncl_withForms V odd) (w.map Sum.inr) m.q m.p (by
    rw [hcw]
    exact ⟨fun h => (isReduced_withT (m := ⟨m.q, m.p, 0, 0⟩)).2 ⟨h, hw⟩, fun h => ((isReduced_withT (m := ⟨m.q, m.p, 0, 0⟩)).1 h).1⟩)
  obtain ⟨N₀, hN⟩ := exists_cnt m.q
  obtain ⟨P₀, hP⟩ := exists_cnt m.p
  refine ⟨z + tri (formPar odd) w + (parity V N₀ * parity V P₀ + parity V N₀), fun v u => ?_⟩
  -- the product for one splitting
  have h1 : ∀ s ∈ splits (formPar odd) w, (S.mword v s.1 * S.mword u s.2.1).1 (withT m (cnt w)) =
      χ (wpar (formPar odd) s.1 * (parity V (S.N u) + parity V (S.P u))) * χ (s.2.2 + wpar (formPar odd) s.1 * wpar (formPar odd) s.2.1) * χ z *
        ∑ M : PMatch (S.P v) (S.N u) with S.joinMon v u M = m, M.wsign (S.N v) (S.P u) V * (∏ i : M.dom, (V.κ ((S.P v).get i.1) : ℚ)) *
          (word V (M.restN ++ S.N v) (S.P u ++ M.restP)).1 ⟨m.q, m.p, 0, 0⟩ := by
    intro s hs
    rw [mword_mul_mword]
    change χ _ * (∑ M, _ : W _).1 _ = _
    rw [apply_sum, mul_assoc (χ _), mul_assoc (χ _)]
    congr 1
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [markedWord_congr (tWord_append_of_mem_splits hs)]
    change (_ * _) * (χ _ * (markedWord V odd _ _ w _ _).1 _) = _
    have h2 := hz (M.restN ++ S.N v) (S.P u ++ M.restP) (S.g v + S.g u + M.dom.card - 2) m.h (S.A v + S.A u) m.A
    rw [hcw] at h2
    change (markedWord V odd (M.restN ++ S.N v) (S.P u ++ M.restP) w (S.g v + S.g u + M.dom.card - 2) (S.A v + S.A u)).1 (withT m (cnt w)) = _ at h2
    rw [h2, Pieces.wordT_apply_eq]
    change _ * (_ * (_ * (if S.joinMon v u M = m then _ else 0))) = _
    split_ifs
    · ring
    · simp
  rw [S.faceSum_add_freeSum, floorSum, ← mul_assoc, ← List.sum_map_mul_left, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
  by_cases hv : S.c v s.1 = 0
  · simp [pairCoef, hv]
  by_cases hu : S.c u s.2.1 = 0
  · simp [pairCoef, hu]
  have pv := S.par _ _ hv
  have pu := S.par _ _ hu
  obtain ⟨-, -, ht⟩ := of_mem_splits (formPar odd) hs
  -- the signs
  have h3 : χ (S.sg v s.1 + S.sg u s.2.1) * (S.mword v s.1 * S.mword u s.2.1).1 (withT m (cnt w)) =
      χ (z + tri (formPar odd) w + (parity V N₀ * parity V P₀ + parity V N₀)) * χ (s.2.2 + (1 + wpar (formPar odd) s.2.1)) *
        ∑ M : PMatch (S.P v) (S.N u) with S.joinMon v u M = m, S.matchWeight m v u M := by
    rw [h1 s hs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    have h4 := (Finset.mem_filter.1 hM).2
    have k1 : parity V (M.restN ++ S.N v) = parity V N₀ := wpar_perm _ (perm_of_cnt ((congrArg Mon.q h4).trans hN.symm))
    have k2 : parity V (S.P u ++ M.restP) = parity V P₀ := wpar_perm _ (perm_of_cnt ((congrArg Mon.p h4).trans hP.symm))
    have h5 := M.wsign_ksign (V := V) (Nv := S.N v) (Pu := S.P u)
    rw [k1, k2, pv, pu] at h5
    unfold matchWeight sg
    rw [add_comm (parity V (S.N u)), pu]
    have h6 : χ (parity V (S.N v) * parity V (S.P v) + parity V (S.N v) + tri (formPar odd) s.1 + (parity V (S.N u) * parity V (S.P u) + parity V (S.N u) + tri (formPar odd) s.2.1)) *
        (χ (wpar (formPar odd) s.1 * (1 + wpar (formPar odd) s.2.1)) * χ (s.2.2 + wpar (formPar odd) s.1 * wpar (formPar odd) s.2.1) * χ z) =
        χ (z + tri (formPar odd) w + (s.2.2 + (1 + wpar (formPar odd) s.2.1)) + (1 + wpar (formPar odd) s.1) * (1 + wpar (formPar odd) s.2.1)) *
          (χ (parity V (S.N v) * parity V (S.P v) + parity V (S.N v)) * χ (parity V (S.N u) * parity V (S.P u) + parity V (S.N u))) := by
      simp only [← χ_add]
      congr 1
      rw [← ht]
      linear_combination (norm := (ring_nf; reduce_mod_char))
    have h7 : χ (z + tri (formPar odd) w + (parity V N₀ * parity V P₀ + parity V N₀)) * χ (s.2.2 + (1 + wpar (formPar odd) s.2.1)) =
        χ (z + tri (formPar odd) w + (s.2.2 + (1 + wpar (formPar odd) s.2.1)) + (1 + wpar (formPar odd) s.1) * (1 + wpar (formPar odd) s.2.1)) *
          (χ ((1 + wpar (formPar odd) s.1) * (1 + wpar (formPar odd) s.2.1)) * χ (parity V N₀ * parity V P₀ + parity V N₀)) := by
      simp only [← χ_add]
      congr 1
      linear_combination (norm := (ring_nf; reduce_mod_char))
    set κM := ∏ i : M.dom, (V.κ ((S.P v).get i.1) : ℚ)
    set wM := (word V (M.restN ++ S.N v) (S.P u ++ M.restP)).1 ⟨m.q, m.p, 0, 0⟩
    linear_combination (M.wsign (S.N v) (S.P u) V * κM * wM) * h6 - (M.ksign (S.N v) (S.P u) V * κM * wM) * h7 +
      χ (z + tri (formPar odd) w + (s.2.2 + (1 + wpar (formPar odd) s.2.1)) + (1 + wpar (formPar odd) s.1) * (1 + wpar (formPar odd) s.2.1)) * κM * wM * h5
  have h8 := congrArg (Rat.cast : ℚ → 𝕜) h3
  push_cast at h8
  unfold pairCoef
  push_cast
  linear_combination (S.c v s.1 * S.c u s.2.1) * h8

/-- **The coefficients of `H(t) H(t)`** are, up to a sign and the factor `1/a!`, the sums over the faces. -/
theorem H_mul_H_apply (m : Mon O) {w : List τ} (hw : IsFree odd w) : ∃ z : ZMod 2, (S.H * S.H).1 (withT m (cnt w)) =
    (χ z : 𝕜) / fac 𝕜 (cnt w) * ∑ᶠ vu : X × X, S.floorSum w vu * (S.faceSum m vu : 𝕜) := by
  obtain ⟨z, hz⟩ := S.exists_sum_pairCoef m hw
  refine ⟨z, ?_⟩
  rw [H_mul_H_withT, ← S.finsum_faces, ← smul_eq_mul, smul_finsum]
  refine finsum_congr fun vu => ?_
  rw [hz vu.1 vu.2, smul_eq_mul]; ring

/-- **`H(t) H(t) = 0` is equivalent to the boundary identity.** -/
theorem H_mul_H_iff : S.H * S.H = 0 ↔ S.Boundary := by
  constructor
  · intro h m w hw
    obtain ⟨z, hz⟩ := S.H_mul_H_apply m hw
    rw [h] at hz
    exact (mul_eq_zero.1 hz.symm).resolve_left (div_ne_zero (Rat.cast_ne_zero.2 (χ_ne_zero z)) (fac_ne_zero 𝕜 _))
  · intro h
    refine Subtype.ext (funext fun n => ?_)
    by_contra hne
    have hr : n.IsReduced (V.withForms τ odd) := (S.H * S.H).2.1 n hne
    obtain ⟨p, hp⟩ := not_forall.1 fun h' => hne ((wsum_mul_wsum_apply S.coef S.coef S.locFin S.locFin n).trans (finsum_eq_zero_of_forall_eq_zero h'))
    have hp1 : (S.term p.1 * S.term p.2 : W _).1 n ≠ 0 := Rat.cast_ne_zero.1 (right_ne_zero_of_mul hp)
    have e : ∀ i, S.term i ≠ 0 → S.term i = S.mword i.1 (wd i.2) := fun i hi => by
      classical
      unfold term at hi ⊢
      split_ifs at hi ⊢ with h0
      · exact absurd rfl hi
      · rfl
    rw [e p.1 fun h0 => hp1 (by rw [h0, zero_mul]; rfl), e p.2 fun h0 => hp1 (by rw [h0, mul_zero]; rfl)] at hp1
    obtain ⟨m, rfl⟩ := S.exists_of_ne hp1
    rw [← cnt_append] at hr hne
    obtain ⟨z, hz⟩ := S.H_mul_H_apply m (isReduced_withT.1 hr).2
    exact hne (by rw [hz, h m _ (isReduced_withT.1 hr).2, mul_zero]; rfl)

theorem H_mul_H (h : S.Boundary) : S.H * S.H = 0 := S.H_mul_H_iff.2 h

end MarkedPieces

end SFT.Weyl
