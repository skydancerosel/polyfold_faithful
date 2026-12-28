import SFT.Marked.SecondCompletion
import SFT.Invariance.BlockAlgebra

/-!
# Families of curves and of blocks with closed forms, and `H⁻(t) U(t) = U(t) H⁺(t)`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, arXiv math/0010059, 2.2, 2.3 and 2.5. This file has the algebra of the series with marked points in the second completion, for the curves of a symplectization and for the blocks of a cobordism together.

* `MarkedFam V K odd 𝕜 a X`: a family of words `q^N p^P` with integrals `c(x, w)` for the words `w` of closed forms, where `|N| + |P| + |w| = a` modulo `2`. For the rigid curves of a symplectization `a = 1`, for the blocks `a = 0`. A block stands for all components in the level without shift, and it need not be connected.
* `MarkedFam.sum`: the series `∑_x ∑_a (1/a!) (-1)^{|N| |P| + |N| + k (k - 1) / 2} c(x, w_a) q^N p^P t^{w_a} ħ^h T^A`, with the same sign for curves and for blocks; `k` is the number of the odd letters of `w_a`. For blocks the integrals are those of the form `Ω_w` with the orientation in which the form of the zero-dimensional condition, if there is one, stands in front.
* `MarkedPieces.toFam`, **`MarkedPieces.toFam_sum`**: the Hamiltonian `H(t)` is such a series.
* **`MarkedFam.sum_mul_sum_apply`**: the coefficients of the product of two series, up to one sign which depends only on the monomial and on the letters `t`, are the sums over the pairs, the splittings of the word into `w'` below and `w''` above, and *all* partial matchings, the empty one included, with the sign `ε(w', w'') (-1)^{a (b + |w''|)}`, where `a` belongs to the lower and `b` to the upper family.
* **`BlockBoundaryT`**, **`blockBoundaryT_iff`**: `H⁻(t) U(t) = U(t) H⁺(t)` is equivalent to the identity `∑ (-1)^{|w''|} ε c(v, w') c(β, w'') K(M) ∏ κ = ∑ ε c(β, w') c(u, w'') K(M) ∏ κ` for each type of the free ends and each word.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function MarkedPieces
open scoped NNReal

variable {O τ : Type*}

/-- **A family of words with integrals of closed forms.** The words `q^N p^P t^w` with `c(x, w) ≠ 0` have the parity `a`. -/
structure MarkedFam (V : Vars O) (K : ℝ≥0) (odd : τ → Prop) (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] (a : ZMod 2) (X : Type*) where
  /-- the letters of the negative ends -/
  N : X → List O
  /-- the letters of the positive ends -/
  P : X → List O
  /-- the exponent of `ħ` -/
  h : X → ℤ
  /-- the area -/
  A : X → ℝ
  /-- the integral for a word of forms -/
  c : X → List τ → 𝕜
  /-- the forms commute in the graded sense -/
  swap : ∀ x l i j l', c x (l ++ i :: j :: l') = (χ (formPar odd i * formPar odd j) : 𝕜) * c x (l ++ j :: i :: l')
  /-- the parity -/
  par : ∀ x w, c x w ≠ 0 → parity V (P x) + parity V (N x) = a + wpar (formPar odd) w
  /-- the bound of the periods at the negative ends -/
  period : ∃ b : ℝ, ∀ x w, c x w ≠ 0 → -b ≤ A x ∧ ((N x).map V.T).sum ≤ ((P x).map V.T).sum + K * A x + b
  finite : ∀ C : ℝ, {x | ∃ w, c x w ≠ 0 ∧ ((P x).map V.T).sum + w.length ≤ C ∧ A x ≤ C ∧ ((2 * h x + (N x).length + (P x).length + w.length : ℤ) : ℝ) ≤ C}.Finite

/-- A permutation of a word changes the integral and `t^w` by the same sign. -/
theorem perm_sign_of_swap {V : Vars O} [Finite τ] {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {c : List τ → 𝕜}
    (swap : ∀ l i j l', c (l ++ i :: j :: l') = (χ (formPar odd i * formPar odd j) : 𝕜) * c (l ++ j :: i :: l')) {w w' : List τ} (h : w.Perm w') :
    ∀ l : List τ, ∃ s : ZMod 2, c (l ++ w) = (χ s : 𝕜) * c (l ++ w') ∧ tWord V odd w = χ s • tWord V odd w' := by
  induction h with
  | nil => exact fun l => ⟨0, by simp, by simp⟩
  | @cons i w w' h ih =>
    intro l
    obtain ⟨s, h1, h2⟩ := ih (l ++ [i])
    refine ⟨s, by simpa using h1, ?_⟩
    rw [tWord_cons, tWord_cons, h2, mul_smul_comm]
  | swap i j w =>
    intro l
    refine ⟨formPar odd j * formPar odd i, swap l j i w, ?_⟩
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

/-! ## 1. The sign of a type -/

/-- One sign compares the coefficients of the words with `t^w` and without it. -/
theorem exists_wordSign (V : Vars O) [Finite τ] (odd : τ → Prop) (m : Mon O) {w : List τ} (hw : IsFree odd w) : ∃ z : ZMod 2, ∀ (N P : List O) (h : ℤ) (A : ℝ),
    (markedWord V odd N P w h A).1 (withT m (cnt w)) = χ z * (wordT V N P h A).1 m := by
  have hcw : cnt (w.map (Sum.inr : τ → O ⊕ τ)) = (cnt w).mapDomain Sum.inr := cnt_map w
  obtain ⟨z, hz⟩ := exists_sign (isIncl_withForms V odd) (w.map Sum.inr) m.q m.p (by
    rw [hcw]
    exact ⟨fun h => (isReduced_withT (m := ⟨m.q, m.p, 0, 0⟩)).2 ⟨h, hw⟩, fun h => ((isReduced_withT (m := ⟨m.q, m.p, 0, 0⟩)).1 h).1⟩)
  refine ⟨z, fun N P h A => ?_⟩
  have h2 := hz N P h m.h A m.A
  rw [hcw] at h2
  exact h2

/-- The three identities of signs which are used for one matching. -/
theorem sign_step {x1 x2 x3 z t ab cd l1 l2 ws ks κ wM : ℚ} (h5 : ab * ws = cd * ks) (h6 : x1 * (x2 * x3 * z) = t * ab) (h7 : l1 * l2 = t * cd) :
    x1 * (x2 * x3 * z * (ws * κ * wM)) = l1 * l2 * (ks * κ * wM) := by
  linear_combination (ws * κ * wM) * h6 - (ks * κ * wM) * h7 + t * κ * wM * h5

/-- The exponents in the first identity. -/
theorem sign_exp_one (a b nv pv nu pu t1 t2 w1 w2 e z : ZMod 2) : nv * pv + nv + t1 + (nu * pu + nu + t2) + (w1 * (b + w2) + (e + w1 * w2) + z) =
    z + (t1 + t2 + w1 * w2) + (e + a * (b + w2)) + (a + w1) * (b + w2) + (nv * pv + nv + (nu * pu + nu)) := by
  linear_combination (norm := (ring_nf; reduce_mod_char))

/-- The exponents in the second identity. -/
theorem sign_exp_two (a b w1 w2 e z t x : ZMod 2) : z + t + x + (e + a * (b + w2)) = z + t + (e + a * (b + w2)) + (a + w1) * (b + w2) + ((a + w1) * (b + w2) + x) := by
  linear_combination (norm := (ring_nf; reduce_mod_char))

variable (V : Vars O) [Finite τ] (odd : τ → Prop) in
open Classical in
/-- The exponent of the sign between a coefficient of a product and the sum over the faces. It depends only on the monomial and on the word. -/
def coefSign (m : Mon O) (w : List τ) : ZMod 2 :=
  (if h : IsFree odd w then (exists_wordSign V odd m h).choose else 0) + tri (formPar odd) w + (tot (V.par m.q) * tot (V.par m.p) + tot (V.par m.q))

namespace MarkedFam

variable {V : Vars O} {K : ℝ≥0} [Finite τ] {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {a b a' b' : ZMod 2} {X Y X' Y' : Type*}
  (F : MarkedFam V K odd 𝕜 a X) (G : MarkedFam V K odd 𝕜 b Y)

/-! ## 2. The series -/

/-- The exponent `|N| |P| + |N| + k (k - 1) / 2` of the sign. -/
def sg (x : X) (w : List τ) : ZMod 2 := parity V (F.N x) * parity V (F.P x) + parity V (F.N x) + tri (formPar odd) w

/-- The word `q^N p^P t^w ħ^h T^A`. -/
def mword (x : X) (w : List τ) : W (V.withForms τ odd) := markedWord V odd (F.N x) (F.P x) w (F.h x) (F.A x)

/-- The type of a member with a word of forms. -/
def typ (x : X) (w : List τ) : Mon (O ⊕ τ) := withT ⟨cnt (F.N x), cnt (F.P x), F.h x, F.A x⟩ (cnt w)

open Classical in
/-- The words with a coefficient which is not zero. -/
def term (i : X × (τ →₀ ℕ)) : hatSub (V.withForms τ odd) K := if F.c i.1 (wd i.2) = 0 then 0 else ⟨F.mword i.1 (wd i.2), wordT_mem_hatSub _ _ _ _⟩

/-- The coefficient of a word. -/
def coef (i : X × (τ →₀ ℕ)) : 𝕜 := (χ (F.sg i.1 (wd i.2)) : 𝕜) * F.c i.1 (wd i.2) / fac 𝕜 i.2

theorem term_ne {i : X × (τ →₀ ℕ)} {m : Mon (O ⊕ τ)} (h : (F.term i).1.1 m ≠ 0) : F.c i.1 (wd i.2) ≠ 0 ∧ m = F.typ i.1 (wd i.2) ∧ m.IsReduced (V.withForms τ odd) := by
  classical
  unfold term at h
  split_ifs at h with h1
  · exact absurd rfl h
  · refine ⟨h1, ?_, W.isReduced _ h⟩
    change (markedWord _ _ _ _ _ _ _).1 m ≠ 0 at h
    rw [markedWord, wordT_apply] at h
    rw [typ, ← withT_cnt]
    by_contra h3
    exact h (if_neg fun h4 => h3 h4.1)

theorem act_p_typ (x : X) (w : List τ) : (V.withForms τ odd).act (F.typ x w).p = ((F.P x).map V.T).sum + w.length := by
  rw [typ, ← withT_cnt]; exact MarkedPieces.act_word _ _

theorem act_q_typ (x : X) (w : List τ) : (V.withForms τ odd).act (F.typ x w).q = ((F.N x).map V.T).sum := by
  rw [typ, ← withT_cnt]
  change (V.withForms τ odd).act (cnt _) = _
  rw [act_cnt, List.map_map]; rfl

omit [Finite τ] in
theorem nu_typ (x : X) (w : List τ) : (F.typ x w).nu = 2 * F.h x + (F.N x).length + (F.P x).length + w.length := by
  rw [typ, ← withT_cnt]
  change 2 * F.h x + ((cnt _).degree : ℤ) + ((cnt _).degree : ℤ) = _
  rw [degree_cnt, degree_cnt, List.length_append, List.length_map, List.length_map, List.length_map]
  push_cast; ring

theorem finite_typ (C : ℝ) : {i : X × (τ →₀ ℕ) | F.c i.1 (wd i.2) ≠ 0 ∧ (V.withForms τ odd).act (F.typ i.1 (wd i.2)).p ≤ C ∧ (F.typ i.1 (wd i.2)).A ≤ C ∧ ((F.typ i.1 (wd i.2)).nu : ℝ) ≤ C}.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_ge C
  refine ((F.finite C).prod ((List.finite_length_le τ n).image cnt)).subset ?_
  rintro ⟨x, e⟩ ⟨h1, h2, h3, h4⟩
  rw [act_p_typ] at h2
  rw [nu_typ] at h4
  have h5 := sumT_nonneg (V := V) (F.P x)
  refine ⟨⟨wd e, h1, h2, h3, h4⟩, wd e, ?_, cnt_wd e⟩
  have : ((wd e).length : ℝ) ≤ n := by simp only at h2; linarith
  exact_mod_cast this

/-- The members can be summed. -/
theorem locFin : LocFin (D := (V.withForms τ odd).dataHat K) fun i => toHat _ K (F.term i) := by
  obtain ⟨b, hb⟩ := F.period
  refine ⟨⟨{m | m.IsReduced (V.withForms τ odd) ∧ ∃ i : X × (τ →₀ ℕ), F.c i.1 (wd i.2) ≠ 0 ∧ m = F.typ i.1 (wd i.2)}, ⟨fun m hm => hm.1, ⟨b, ?_⟩, fun C => ?_⟩, fun x m hm => ?_⟩, fun m => ?_⟩
  · rintro m ⟨-, i, hi, rfl⟩
    obtain ⟨h1, h2⟩ := hb _ _ hi
    refine ⟨h1, ?_⟩
    rw [act_q_typ, act_p_typ]
    change _ ≤ _ + K * F.A i.1 + b
    have : (0 : ℝ) ≤ (wd i.2).length := Nat.cast_nonneg _
    linarith
  · refine ((F.finite_typ C).image fun i => F.typ i.1 (wd i.2)).subset ?_
    rintro m ⟨⟨-, i, hi, rfl⟩, h⟩
    exact ⟨i, ⟨hi, h⟩, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := F.term_ne hm
    exact ⟨h3, x, h1, h2⟩
  · refine (F.finite_typ (max ((V.withForms τ odd).act m.p) (max m.A m.nu))).subset fun i hi => ?_
    obtain ⟨h1, h2, -⟩ := F.term_ne hi
    refine ⟨h1, ?_⟩
    rw [← h2]
    exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩

/-- **The generating series** of a family. -/
def sum : (V.withForms τ odd).HatOver K 𝕜 := wsum F.coef (fun i => toHat _ K (F.term i)) F.locFin

theorem sum_apply (m : Mon (O ⊕ τ)) : F.sum.1 m = ∑ᶠ i, F.coef i * ((F.term i).1.1 m : 𝕜) := rfl

theorem exists_of_sum_ne {m : Mon (O ⊕ τ)} (h : F.sum.1 m ≠ 0) : ∃ x w, F.c x w ≠ 0 ∧ m = F.typ x w ∧ m.IsReduced (V.withForms τ odd) := by
  obtain ⟨i, hi⟩ := not_forall.1 fun h' => h (finsum_eq_zero_of_forall_eq_zero h')
  exact ⟨i.1, wd i.2, F.term_ne (Rat.cast_ne_zero.1 (right_ne_zero_of_mul hi))⟩

theorem mpar_typ (x : X) (w : List τ) : (V.withForms τ odd).mpar (F.typ x w) = parity V (F.N x) + parity V (F.P x) + wpar (formPar odd) w := by
  rw [typ, ← withT_cnt]; exact parity_withForms _ _ _ _ _

/-- The monomials of the series have the parity `a`. -/
theorem mpar_sum (m : Mon (O ⊕ τ)) (h : F.sum.1 m ≠ 0) : (V.withForms τ odd).mpar m = a := by
  obtain ⟨x, w, h1, rfl, -⟩ := F.exists_of_sum_ne h
  rw [mpar_typ, add_comm (parity V _), F.par x w h1, add_assoc, two_eq_zero', add_zero]

theorem grade_sum : HatOver.grade F.sum = (χ a : 𝕜) • F.sum := HatOver.grade_of_parity F.mpar_sum

/-- The partners of the letters `t_i` do not occur. -/
theorem sum_mem_noPartner : F.sum ∈ noPartner (V.withForms τ odd) K 𝕜 (Set.range Sum.inr) := by
  rintro m h _ ⟨i, rfl⟩
  obtain ⟨x, w, -, rfl, -⟩ := F.exists_of_sum_ne h
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)

/-! ## 3. Pairs -/

/-- The type of the join of `v` (below) and `u` (above) along `M`. -/
def joinMon (v : X) (u : Y) (M : PMatch (F.P v) (G.N u)) : Mon O :=
  ⟨cnt (M.restN ++ F.N v), cnt (G.P u ++ M.restP), F.h v + G.h u + M.dom.card, F.A v + G.A u⟩

/-- The sign and the angles at a matching, with the coefficient of the word of the free ends. -/
def matchWeight (m : Mon O) (v : X) (u : Y) (M : PMatch (F.P v) (G.N u)) : ℚ :=
  M.ksign (F.N v) (G.P u) V * (∏ i : M.dom, (V.κ ((F.P v).get i.1) : ℚ)) * (word V (M.restN ++ F.N v) (G.P u ++ M.restP)).1 ⟨m.q, m.p, 0, 0⟩

open Classical in
/-- **The joins of type `m`**: the sum over all partial matchings of the ends `P_v` with the ends `N_u`, the empty one included. -/
def joinSum (m : Mon O) (vu : X × Y) : ℚ :=
  ∑ M : PMatch (F.P vu.1) (G.N vu.2) with F.joinMon G vu.1 vu.2 M = m, F.matchWeight G m vu.1 vu.2 M

/-- The sum over the splittings of `w` into `w'` on `v` and `w''` on `u` of `(-1)^{a (b + |w''|)} ε(w', w'') c(v, w') c(u, w'')`. -/
def floorSum (w : List τ) (vu : X × Y) : 𝕜 :=
  ((splits (formPar odd) w).map fun s => (χ (s.2.2 + a * (b + wpar (formPar odd) s.2.1)) : 𝕜) * F.c vu.1 s.1 * G.c vu.2 s.2.1).sum

/-- The contribution of two members and two words to a coefficient. -/
def pairCoef (n : Mon (O ⊕ τ)) (v : X) (u : Y) (w' w'' : List τ) : 𝕜 :=
  (χ (F.sg v w' + G.sg u w'') : 𝕜) * F.c v w' * G.c u w'' * ((F.mword v w' * G.mword u w'').1 n : 𝕜)

/-- It depends only on the numbers of the letters. -/
theorem pairCoef_perm (n : Mon (O ⊕ τ)) (v : X) (u : Y) {l l' r r' : List τ} (h : l.Perm l') (h' : r.Perm r') : F.pairCoef G n v u l r = F.pairCoef G n v u l' r' := by
  obtain ⟨s, h1, h2⟩ := perm_sign_of_swap (V := V) (F.swap v) h []
  obtain ⟨t, h3, h4⟩ := perm_sign_of_swap (V := V) (G.swap u) h' []
  simp only [List.nil_append] at h1 h3
  have e1 : F.mword v l = χ s • F.mword v l' := markedWord_congr h2 _ _ _ _
  have e2 : G.mword u r = χ t • G.mword u r' := markedWord_congr h4 _ _ _ _
  have e3 : ((F.mword v l * G.mword u r).1 n) = χ s * χ t * (F.mword v l' * G.mword u r').1 n := by
    rw [e1, e2, smul_mul_smul_comm]; rfl
  have e4 := congrArg (Rat.cast : ℚ → 𝕜) (χ_mul_self s)
  have e5 := congrArg (Rat.cast : ℚ → 𝕜) (χ_mul_self t)
  unfold pairCoef sg
  rw [h1, h3, e3, tri_perm _ h, tri_perm _ h']
  push_cast at e4 e5 ⊢
  linear_combination (χ (parity V (F.N v) * parity V (F.P v) + parity V (F.N v) + tri (formPar odd) l' + (parity V (G.N u) * parity V (G.P u) + parity V (G.N u) + tri (formPar odd) r')) : 𝕜) *
    F.c v l' * G.c u r' * ((F.mword v l' * G.mword u r').1 n : 𝕜) * ((χ t : 𝕜) * (χ t : 𝕜) * e4 + e5)

/-- The product of the words of two members. -/
theorem mword_mul_mword (v : X) (u : Y) (w' w'' : List τ) : F.mword v w' * G.mword u w'' = χ (wpar (formPar odd) w' * (parity V (G.N u) + parity V (G.P u))) •
    ∑ M : PMatch (F.P v) (G.N u), (M.wsign (F.N v) (G.P u) V * ∏ i : M.dom, (V.κ ((F.P v).get i.1) : ℚ)) •
      markedWord V odd (M.restN ++ F.N v) (G.P u ++ M.restP) (w' ++ w'') (F.h v + G.h u + M.dom.card) (F.A v + G.A u) := by
  rw [mword, mword, wordT_mul_wordT]

/-- The monomials which occur in a product. -/
theorem exists_of_ne {n : Mon (O ⊕ τ)} {v : X} {u : Y} {w' w'' : List τ} (h : (F.mword v w' * G.mword u w'').1 n ≠ 0) :
    ∃ m : Mon O, n = withT m (cnt w' + cnt w'') := by
  classical
  rw [mword_mul_mword] at h
  change χ _ * (∑ M, _ : W _).1 n ≠ 0 at h
  rw [apply_sum] at h
  obtain ⟨M, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have h2 : (markedWord V odd (M.restN ++ F.N v) (G.P u ++ M.restP) (w' ++ w'') (F.h v + G.h u + M.dom.card) (F.A v + G.A u)).1 n ≠ 0 := right_ne_zero_of_mul h1
  rw [markedWord, wordT_apply] at h2
  by_contra h3
  rw [withT_cnt, cnt_append w' w''] at h2
  exact h2 (if_neg fun h4 => h3 ⟨_, h4.1⟩)

theorem term_eq {x : X} {e : τ →₀ ℕ} (h : F.c x (wd e) ≠ 0) : (F.term (x, e)).1 = F.mword x (wd e) := by
  unfold term
  rw [if_neg h]

/-! ## 4. The coefficients of a product -/

/-- The coefficients of a product, as a sum over the splittings of a word. -/
theorem sum_mul_sum_withT (m : Mon O) (w : List τ) : (F.sum * G.sum).1 (withT m (cnt w)) =
    ∑ᶠ vu : X × Y, ((splits (formPar odd) w).map fun s => F.pairCoef G (withT m (cnt w)) vu.1 vu.2 s.1 s.2.1).sum / fac 𝕜 (cnt w) := by
  classical
  set n := withT m (cnt w)
  have h1 : (F.sum * G.sum).1 n = ∑ᶠ p : (X × (τ →₀ ℕ)) × (Y × (τ →₀ ℕ)), F.pairCoef G n p.1.1 p.2.1 (wd p.1.2) (wd p.2.2) / (fac 𝕜 p.1.2 * fac 𝕜 p.2.2) := by
    refine (wsum_mul_wsum_apply F.coef G.coef F.locFin G.locFin n).trans (finsum_congr fun p => ?_)
    by_cases hv : F.c p.1.1 (wd p.1.2) = 0
    · simp [coef, pairCoef, hv]
    by_cases hu : G.c p.2.1 (wd p.2.2) = 0
    · simp [coef, pairCoef, hu]
    change _ * _ * ((((F.term p.1).1 * (G.term p.2).1 : W _).1 n : ℚ) : 𝕜) = _
    rw [F.term_eq hv, G.term_eq hu, coef, coef, pairCoef, χ_add]
    push_cast; ring
  have hfin : (support fun p : (X × (τ →₀ ℕ)) × (Y × (τ →₀ ℕ)) => F.pairCoef G n p.1.1 p.2.1 (wd p.1.2) (wd p.2.2) / (fac 𝕜 p.1.2 * fac 𝕜 p.2.2)).Finite := by
    refine (mul_pairs_finite F.locFin G.locFin n).subset fun p hp => ?_
    have h2 : F.pairCoef G n p.1.1 p.2.1 (wd p.1.2) (wd p.2.2) ≠ 0 := fun h => hp (by simp only [h, zero_div])
    have hu : G.c p.2.1 (wd p.2.2) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h2)
    have hv : F.c p.1.1 (wd p.1.2) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h2))
    change ((F.term p.1).1 * (G.term p.2).1 : W _).1 n ≠ 0
    rw [F.term_eq hv, G.term_eq hu]
    exact Rat.cast_ne_zero.1 (right_ne_zero_of_mul h2)
  let e := Equiv.prodProdProdComm X Y (τ →₀ ℕ) (τ →₀ ℕ)
  rw [h1, ← finsum_comp_equiv e, finsum_curry _ (hfin.preimage e.injective.injOn)]
  refine finsum_congr fun vu => ?_
  have h2 : ∀ s ∈ splits (formPar odd) w, F.pairCoef G n vu.1 vu.2 s.1 s.2.1 = F.pairCoef G n vu.1 vu.2 (wd (cnt s.1)) (wd (cnt s.2.1)) := fun s _ =>
    F.pairCoef_perm G n vu.1 vu.2 (perm_of_cnt (cnt_wd _).symm) (perm_of_cnt (cnt_wd _).symm)
  rw [List.map_congr_left h2, sum_splits_cnt (formPar odd) w fun a b => F.pairCoef G n vu.1 vu.2 (wd a) (wd b), mul_div_cancel_left₀ _ (fac_ne_zero 𝕜 _)]
  refine finsum_eq_sum_of_support_subset _ fun b hb => ?_
  have h3 : F.pairCoef G n vu.1 vu.2 (wd b.1) (wd b.2) ≠ 0 := fun h => hb (by
    change F.pairCoef G n vu.1 vu.2 (wd b.1) (wd b.2) / _ = 0
    rw [h, zero_div])
  obtain ⟨m', hm'⟩ := F.exists_of_ne G (Rat.cast_ne_zero.1 (right_ne_zero_of_mul h3))
  rw [cnt_wd, cnt_wd] at hm'
  have h4 := congrArg (fun n : Mon (O ⊕ τ) => n.p.comapDomain Sum.inr Sum.inr_injective.injOn) hm'
  simp only [n, withT_inr] at h4
  exact Finset.mem_coe.2 (Finset.mem_antidiagonal.2 h4.symm)

/-- **The contribution of two members.** -/
theorem sum_pairCoef (m : Mon O) {w : List τ} (hw : IsFree odd w) (v : X) (u : Y) :
    ((splits (formPar odd) w).map fun s => F.pairCoef G (withT m (cnt w)) v u s.1 s.2.1).sum = (χ (coefSign V odd m w) : 𝕜) * (F.floorSum G w (v, u) * (F.joinSum G m (v, u) : 𝕜)) := by
  classical
  have hz := (exists_wordSign V odd m hw).choose_spec
  have hcs : coefSign V odd m w = (exists_wordSign V odd m hw).choose + tri (formPar odd) w + (tot (V.par m.q) * tot (V.par m.p) + tot (V.par m.q)) := by
    rw [coefSign, dif_pos hw]
  rw [hcs]
  set z := (exists_wordSign V odd m hw).choose
  set n' := tot (V.par m.q)
  set p' := tot (V.par m.p)
  -- the product for one splitting
  have h1 : ∀ s ∈ splits (formPar odd) w, (F.mword v s.1 * G.mword u s.2.1).1 (withT m (cnt w)) =
      χ (wpar (formPar odd) s.1 * (parity V (G.N u) + parity V (G.P u))) * χ (s.2.2 + wpar (formPar odd) s.1 * wpar (formPar odd) s.2.1) * χ z *
        ∑ M : PMatch (F.P v) (G.N u) with F.joinMon G v u M = m, M.wsign (F.N v) (G.P u) V * (∏ i : M.dom, (V.κ ((F.P v).get i.1) : ℚ)) *
          (word V (M.restN ++ F.N v) (G.P u ++ M.restP)).1 ⟨m.q, m.p, 0, 0⟩ := by
    intro s hs
    rw [mword_mul_mword]
    change χ _ * (∑ M, _ : W _).1 _ = _
    rw [apply_sum, mul_assoc (χ _), mul_assoc (χ _)]
    congr 1
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [markedWord_congr (tWord_append_of_mem_splits hs)]
    change (_ * _) * (χ _ * (markedWord V odd _ _ w _ _).1 _) = _
    rw [hz, Pieces.wordT_apply_eq]
    change _ * (_ * (_ * (if F.joinMon G v u M = m then _ else 0))) = _
    split_ifs
    · ring
    · simp
  rw [joinSum, floorSum, ← mul_assoc, ← List.sum_map_mul_left, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
  by_cases hv : F.c v s.1 = 0
  · simp [pairCoef, hv]
  by_cases hu : G.c u s.2.1 = 0
  · simp [pairCoef, hu]
  have pv := F.par _ _ hv
  have pu := G.par _ _ hu
  obtain ⟨-, -, ht⟩ := of_mem_splits (formPar odd) hs
  -- the signs
  have h3 : χ (F.sg v s.1 + G.sg u s.2.1) * (F.mword v s.1 * G.mword u s.2.1).1 (withT m (cnt w)) =
      χ (z + tri (formPar odd) w + (n' * p' + n')) * χ (s.2.2 + a * (b + wpar (formPar odd) s.2.1)) *
        ∑ M : PMatch (F.P v) (G.N u) with F.joinMon G v u M = m, F.matchWeight G m v u M := by
    rw [h1 s hs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    have h4 := (Finset.mem_filter.1 hM).2
    have q1 : m.q = cnt (M.restN ++ F.N v) := by rw [← h4]; rfl
    have q2 : m.p = cnt (G.P u ++ M.restP) := by rw [← h4]; rfl
    have k1 : parity V (M.restN ++ F.N v) = n' := by rw [← tot_par_cnt, ← q1]
    have k2 : parity V (G.P u ++ M.restP) = p' := by rw [← tot_par_cnt, ← q2]
    have h5 := M.wsign_ksign (V := V) (Nv := F.N v) (Pu := G.P u)
    rw [k1, k2, pv, pu] at h5
    unfold matchWeight sg
    rw [add_comm (parity V (G.N u)), pu]
    refine sign_step h5 ?_ ?_ (t := χ (z + tri (formPar odd) w + (s.2.2 + a * (b + wpar (formPar odd) s.2.1)) + (a + wpar (formPar odd) s.1) * (b + wpar (formPar odd) s.2.1)))
    · rw [← χ_add, ← χ_add, ← χ_add, ← χ_add, ← χ_add, ← ht]
      exact congrArg χ (sign_exp_one _ _ _ _ _ _ _ _ _ _ _ _)
    · rw [← χ_add, ← χ_add, ← χ_add]
      exact congrArg χ (sign_exp_two _ _ _ _ _ _ _ _)
  have h8 := congrArg (Rat.cast : ℚ → 𝕜) h3
  push_cast at h8
  unfold pairCoef
  push_cast
  linear_combination (F.c v s.1 * G.c u s.2.1) * h8

/-- **The coefficients of the product of two series** are, up to a sign and the factor `1/a!`, the sums over the pairs, the splittings and the partial matchings. -/
theorem sum_mul_sum_apply (m : Mon O) {w : List τ} (hw : IsFree odd w) : (F.sum * G.sum).1 (withT m (cnt w)) =
    (χ (coefSign V odd m w) : 𝕜) / fac 𝕜 (cnt w) * ∑ᶠ vu : X × Y, F.floorSum G w vu * (F.joinSum G m vu : 𝕜) := by
  rw [sum_mul_sum_withT, ← smul_eq_mul, smul_finsum]
  refine finsum_congr fun vu => ?_
  rw [F.sum_pairCoef G m hw vu.1 vu.2, smul_eq_mul]; ring

/-- For each type and each word only finitely many pairs contribute. -/
theorem pairs_finite (m : Mon O) {w : List τ} (hw : IsFree odd w) : (support fun vu : X × Y => F.floorSum G w vu * (F.joinSum G m vu : 𝕜)).Finite := by
  have h1 := mul_pairs_finite F.locFin G.locFin (withT m (cnt w))
  refine (h1.image fun p => (p.1.1, p.2.1)).subset fun vu h => ?_
  have h2 : ((splits (formPar odd) w).map fun s => F.pairCoef G (withT m (cnt w)) vu.1 vu.2 s.1 s.2.1).sum ≠ 0 := by
    rw [F.sum_pairCoef G m hw]
    exact mul_ne_zero (Rat.cast_ne_zero.2 (χ_ne_zero _)) h
  obtain ⟨y, hy, hne⟩ := List.exists_mem_ne_zero_of_sum_ne_zero h2
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy
  rw [F.pairCoef_perm G _ vu.1 vu.2 (perm_of_cnt (cnt_wd _).symm) (perm_of_cnt (cnt_wd _).symm)] at hne
  have hu : G.c vu.2 (wd (cnt s.2.1)) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hv : F.c vu.1 (wd (cnt s.1)) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
  refine ⟨((vu.1, cnt s.1), (vu.2, cnt s.2.1)), ?_, rfl⟩
  change ((F.term (vu.1, cnt s.1)).1 * (G.term (vu.2, cnt s.2.1)).1 : W _).1 _ ≠ 0
  rw [F.term_eq hv, G.term_eq hu]
  exact Rat.cast_ne_zero.1 (right_ne_zero_of_mul hne)

/-- The monomials of a product. -/
theorem exists_of_mul_ne {n : Mon (O ⊕ τ)} (h : (F.sum * G.sum).1 n ≠ 0) : ∃ (m : Mon O) (w : List τ), IsFree odd w ∧ n = withT m (cnt w) := by
  have hr := HatOver.isReduced _ h
  obtain ⟨p, hp⟩ := not_forall.1 fun h' => h ((wsum_mul_wsum_apply F.coef G.coef F.locFin G.locFin n).trans (finsum_eq_zero_of_forall_eq_zero h'))
  have hp1 : ((F.term p.1).1 * (G.term p.2).1 : W _).1 n ≠ 0 := Rat.cast_ne_zero.1 (right_ne_zero_of_mul hp)
  have hv : F.c p.1.1 (wd p.1.2) ≠ 0 := fun h0 => left_ne_zero_of_mul (left_ne_zero_of_mul hp) (by rw [coef, h0, mul_zero, zero_div])
  have hu : G.c p.2.1 (wd p.2.2) ≠ 0 := fun h0 => right_ne_zero_of_mul (left_ne_zero_of_mul hp) (by rw [coef, h0, mul_zero, zero_div])
  rw [F.term_eq hv, G.term_eq hu] at hp1
  obtain ⟨m, rfl⟩ := F.exists_of_ne G hp1
  rw [← cnt_append] at hr ⊢
  exact ⟨m, _, (isReduced_withT.1 hr).2, rfl⟩

/-- **Two products are equal** if and only if for each type and each word the sums over the pairs are equal. -/
theorem sum_mul_sum_eq_iff (F' : MarkedFam V K odd 𝕜 a' X') (G' : MarkedFam V K odd 𝕜 b' Y') : F.sum * G.sum = F'.sum * G'.sum ↔
    ∀ (m : Mon O) (w : List τ), IsFree odd w → ∑ᶠ vu : X × Y, F.floorSum G w vu * (F.joinSum G m vu : 𝕜) = ∑ᶠ vu : X' × Y', F'.floorSum G' w vu * (F'.joinSum G' m vu : 𝕜) := by
  constructor
  · intro h m w hw
    have h1 := F.sum_mul_sum_apply G m hw
    rw [h, F'.sum_mul_sum_apply G' m hw] at h1
    exact (mul_left_cancel₀ (div_ne_zero (Rat.cast_ne_zero.2 (χ_ne_zero _)) (fac_ne_zero 𝕜 _)) h1).symm
  · intro h
    refine HatOver.ext fun n => ?_
    by_cases hn : ∃ (m : Mon O) (w : List τ), IsFree odd w ∧ n = withT m (cnt w)
    · obtain ⟨m, w, hw, rfl⟩ := hn
      rw [F.sum_mul_sum_apply G m hw, F'.sum_mul_sum_apply G' m hw, h m w hw]
    · rw [by_contra fun h1 => hn (F.exists_of_mul_ne G h1), by_contra fun h1 => hn (F'.exists_of_mul_ne G' h1)]

end MarkedFam

/-! ## 5. The Hamiltonian with closed forms -/

variable {V : Vars O} {K : ℝ≥0} {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {X Y X' : Type*}

namespace MarkedPieces

/-- The periods at the negative ends are bounded by those at the positive ends and the area. -/
def PeriodBound (S : MarkedPieces V odd 𝕜 X) (K : ℝ≥0) : Prop := ∃ b : ℝ, ∀ x w, S.c x w ≠ 0 → ((S.N x).map V.T).sum ≤ ((S.P x).map V.T).sum + K * S.A x + b

/-- **The classes of rigid curves as a family of odd words.** -/
def toFam (S : MarkedPieces V odd 𝕜 X) (hS : S.PeriodBound K) : MarkedFam V K odd 𝕜 1 X where
  N := S.N
  P := S.P
  h x := S.g x - 1
  A := S.A
  c := S.c
  swap := S.swap
  par := S.par
  period := by
    obtain ⟨e, he⟩ := S.bdd
    obtain ⟨b, hb⟩ := hS
    refine ⟨max b (-e), fun x w hx => ⟨?_, ?_⟩⟩
    · linarith [(he x w hx).2, le_max_right b (-e)]
    · linarith [hb x w hx, le_max_left b (-e)]
  finite C := by
    refine (S.finite (C + (C / 2 + 1) + C)).subset fun x ⟨w, h1, h2, h3, h4⟩ => ⟨w, h1, ?_⟩
    push_cast at h4
    have h5 : (0 : ℝ) ≤ (S.N x).length := Nat.cast_nonneg _
    have h6 : (0 : ℝ) ≤ (S.P x).length := Nat.cast_nonneg _
    have h7 : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    linarith

variable [Finite τ]

/-- **The series of this family is the Hamiltonian `H(t)`**: the coefficients are the same. -/
theorem toFam_sum (S : MarkedPieces V odd 𝕜 X) (hS : S.PeriodBound K) : (S.toFam hS).sum.1 = S.H.1 := by
  classical
  funext m
  rw [H_apply, MarkedFam.sum_apply]
  refine finsum_congr fun i => ?_
  by_cases h : S.c i.1 (wd i.2) = 0
  · have h1 : S.coef i = 0 := by rw [coef, h, mul_zero, zero_div]
    have h2 : (S.toFam hS).coef i = 0 := h1
    rw [h1, h2, zero_mul, zero_mul]
  · have h1 : S.term i = S.mword i.1 (wd i.2) := if_neg h
    have h2 : ((S.toFam hS).term i).1 = S.mword i.1 (wd i.2) := (S.toFam hS).term_eq (x := i.1) (e := i.2) h
    rw [h1, h2]; rfl

/-- `H(t) H(t) = 0` holds in the second completion too. -/
theorem toFam_sq (S : MarkedPieces V odd 𝕜 X) (hS : S.PeriodBound K) (h : S.Boundary) : (S.toFam hS).sum * (S.toFam hS).sum = 0 := HatOver.ext fun n => by
  have h1 := congrArg (fun f : (V.withForms τ odd).data.over 𝕜 => f.1 n) (S.H_mul_H h)
  rw [HatOver.mul_apply, S.toFam_sum hS]
  exact h1

end MarkedPieces

/-! ## 6. The identity with one block -/

section Blocks

variable [Finite τ] (F : MarkedFam V K odd 𝕜 1 X) (B : MarkedFam V K odd 𝕜 0 Y) (F' : MarkedFam V K odd 𝕜 1 X')

/-- The integrals over a rigid curve `v` below and a block `β` above: the sum over the splittings of `w` into `w'` on `v` and `w''` on `β` of `(-1)^{|w''|} ε(w', w'') c(v, w') c(β, w'')`. -/
def lowerInt (w : List τ) (x : X × Y) : 𝕜 :=
  ((splits (formPar odd) w).map fun s => (χ (s.2.2 + wpar (formPar odd) s.2.1) : 𝕜) * F.c x.1 s.1 * B.c x.2 s.2.1).sum

/-- The integrals over a block `β` below and a rigid curve `u` above: the sum over the splittings of `w` into `w'` on `β` and `w''` on `u` of `ε(w', w'') c(β, w') c(u, w'')`. -/
def upperInt (w : List τ) (x : Y × X') : 𝕜 :=
  ((splits (formPar odd) w).map fun s => (χ s.2.2 : 𝕜) * B.c x.1 s.1 * F'.c x.2 s.2.1).sum

/-- **The identity with one block and closed forms**: for each type `m` of the free ends and each word `w` without a repeated odd letter, the pairs (rigid curve below, block above) and the pairs (block below, rigid curve above), with all partial matchings, have the same sum. -/
def BlockBoundaryT : Prop := ∀ (m : Mon O) (w : List τ), IsFree odd w →
  ∑ᶠ x : X × Y, lowerInt F B w x * (F.joinSum B m x : 𝕜) = ∑ᶠ x : Y × X', upperInt B F' w x * (B.joinSum F' m x : 𝕜)

/-- **The identity with one block is equivalent to `H⁻(t) U(t) = U(t) H⁺(t)`.** -/
theorem blockBoundaryT_iff : F.sum * B.sum = B.sum * F'.sum ↔ BlockBoundaryT F B F' := by
  have h1 : ∀ w x, F.floorSum B w x = lowerInt F B w x := fun w x => by
    unfold MarkedFam.floorSum lowerInt
    simp only [one_mul, zero_add]
  have h2 : ∀ w x, B.floorSum F' w x = upperInt B F' w x := fun w x => by
    unfold MarkedFam.floorSum upperInt
    simp only [zero_mul, add_zero]
  rw [MarkedFam.sum_mul_sum_eq_iff]
  simp only [h1, h2]
  rfl

end Blocks

end SFT.Weyl
