import SFT.Algebra.CompletedSum
import SFT.Algebra.WeylDerivation
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# From the boundary identity to `H H = 0`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2: the Hamiltonian `H` is the generating series of the numbers of rigid holomorphic curves, and `H H = 0` follows from the description of the boundaries of the one-dimensional moduli spaces. This file contains the algebraic part of the argument, for an abstract set of rigid pieces.

* **`Pieces V X`**: for each `x : X` the letters of the negative and the positive ends, the genus, the area and a rational weight, with the finiteness which is needed for the generating series.
* **`Pieces.H`**: the generating series `∑_x c_x (-1)^{b(N_x)} q^{N_x} p^{P_x} ħ^{g_x - 1} T^{A_x}`; `Pieces.H_apply`.
* `Pieces.joinMon v u M`: the type of the curve which arises when `v` (below) and `u` (above) are joined along the partial matching `M`.
* **`Pieces.Boundary`**: for each type the signed weights of the pairs `(v, u)` with a partial matching `M ≠ ∅` have the sum `0`.
* `Pieces.pairs_finite`: for each type only finitely many pairs contribute.
* **`Pieces.H_mul_H`**: `Boundary → H H = 0`, and **`Pieces.H_mul_H_iff`**: the two are equivalent. `Pieces.D_D`: `[H, ·]` is then a differential.
* `sum_angles`: the sum over the angles at the matched ends; it is `0` if one of them is bad.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function

variable {O : Type*}

/-- **A family of rigid pieces**: the ends, the genus, the area and the weight of each piece. The weights stand for the signed counts divided by the numbers of automorphisms. -/
structure Pieces (V : Vars O) (X : Type*) where
  /-- the letters of the negative ends -/
  N : X → List O
  /-- the letters of the positive ends -/
  P : X → List O
  /-- the genus -/
  g : X → ℤ
  /-- the area -/
  A : X → ℝ
  /-- the weight -/
  c : X → ℚ
  odd : ∀ x, c x ≠ 0 → parity V (P x) + parity V (N x) = 1
  bdd : ∃ b : ℝ, ∀ x, c x ≠ 0 → b ≤ g x ∧ b ≤ A x
  finite : ∀ C : ℝ, {x | c x ≠ 0 ∧ ((P x).map V.T).sum + g x + A x ≤ C}.Finite

variable {V : Vars O}

theorem act_cnt (l : List O) : V.act (cnt l) = (l.map V.T).sum := by
  induction l with
  | nil => simp [Vars.act]
  | cons a l ih => rw [cnt_cons, V.act_add, ih, List.map_cons, List.sum_cons]; simp [Vars.act]

theorem sumT_nonneg (l : List O) : 0 ≤ (l.map V.T).sum := by rw [← act_cnt]; exact V.act_nonneg _

namespace Pieces

variable {X : Type*} (S : Pieces V X)

/-! ## 1. The generating series -/

/-- The type of a piece. -/
def typ (x : X) : Mon O := ⟨cnt (S.N x), cnt (S.P x), S.g x - 1, S.A x⟩

/-- The contribution of a piece: `c (-1)^{b(N)} q^N p^P ħ^{g-1} T^A`. -/
def term (x : X) : W V := (S.c x * χ (parity V (S.N x))) • wordT V (S.N x) (S.P x) (S.g x - 1) (S.A x)

theorem term_ne {x : X} {m : Mon O} (h : (S.term x).1 m ≠ 0) : S.c x ≠ 0 ∧ m = S.typ x ∧ m.IsReduced V := by
  classical
  have h1 : S.c x * χ (parity V (S.N x)) * (wordT V (S.N x) (S.P x) (S.g x - 1) (S.A x)).1 m ≠ 0 := h
  refine ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h1), ?_, W.isReduced _ (right_ne_zero_of_mul h1)⟩
  have h2 := right_ne_zero_of_mul h1
  rw [wordT_apply] at h2
  by_contra h3
  exact h2 (if_neg fun h4 => h3 h4.1)

theorem val_typ (x : X) : V.val (S.typ x) = ((S.P x).map V.T).sum + S.g x + S.A x - 1 := by
  rw [Vars.val, typ, act_cnt]; push_cast; ring

/-- The contributions can be summed. -/
theorem locFin : LocFin (D := V.data) S.term := by
  obtain ⟨b, hb⟩ := S.bdd
  refine ⟨⟨{m | m.IsReduced V ∧ ∃ x, S.c x ≠ 0 ∧ m = S.typ x}, ⟨fun m hm => hm.1, ⟨b - 1, ?_⟩, fun C => ?_⟩, fun x m hm => ?_⟩, fun m => ?_⟩
  · rintro m ⟨-, x, hx, rfl⟩
    have := hb x hx
    refine ⟨?_, by change b - 1 ≤ S.A x; linarith⟩
    change b - 1 ≤ ((S.g x - 1 : ℤ) : ℝ); push_cast; linarith
  · refine ((S.finite (C + 1)).image S.typ).subset ?_
    rintro m ⟨⟨-, x, hx, rfl⟩, hC⟩
    rw [val_typ] at hC
    exact ⟨x, ⟨hx, by linarith⟩, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := S.term_ne hm
    exact ⟨h3, x, h1, h2⟩
  · refine (S.finite (V.val m + 1)).subset fun x hx => ?_
    obtain ⟨h1, h2, -⟩ := S.term_ne hx
    exact ⟨h1, by rw [h2, val_typ]; linarith⟩

/-- **The generating series** `H = ∑_x c_x (-1)^{b(N_x)} q^{N_x} p^{P_x} ħ^{g_x - 1} T^{A_x}`. -/
def H : W V := csum (D := V.data) S.term S.locFin

theorem H_apply (m : Mon O) : S.H.1 m = ∑ᶠ x, (S.term x).1 m := rfl

theorem isOdd_H : W.IsOdd S.H := by
  refine W.ext fun m => ?_
  change χ (V.mpar m) * S.H.1 m = -(S.H.1 m)
  by_cases h : S.H.1 m = 0
  · simp [h]
  · obtain ⟨x, hx⟩ := not_forall.1 fun h' => h (finsum_eq_zero_of_forall_eq_zero h')
    obtain ⟨h1, h2, -⟩ := S.term_ne hx
    rw [h2, typ, mpar_cnt, add_comm, S.odd x h1, χ_one, neg_one_mul]

/-! ## 2. The boundary identity -/

variable (v u : X)

/-- The type of the join of `v` (below) and `u` (above) along `M`: the free ends, the genus `g_v + g_u + |M| - 1` and the area. -/
def joinMon (M : PMatch (S.P v) (S.N u)) : Mon O :=
  ⟨cnt (M.restN ++ S.N v), cnt (S.P u ++ M.restP), S.g v + S.g u + M.dom.card - 2, S.A v + S.A u⟩

/-- The signed weight of a boundary point: the weights of the pieces, the sign, and the number of the angles. -/
def bdWeight (M : PMatch (S.P v) (S.N u)) : ℚ :=
  S.c v * S.c u * (-1) * M.ksign (S.N v) (S.P u) V * ∏ i : M.dom, (V.κ ((S.P v).get i.1) : ℚ)

open Classical in
/-- **The boundary identity**: for each type `m` the signed weights of the joins of two pieces along a partial matching `M ≠ ∅`, with the words of the free ends, have the sum `0`. -/
def Boundary : Prop := ∀ m : Mon O, ∑ᶠ vu : X × X,
  ∑ M : PMatch (S.P vu.1) (S.N vu.2) with M.dom.Nonempty ∧ S.joinMon vu.1 vu.2 M = m,
    S.bdWeight vu.1 vu.2 M • word V (M.restN ++ S.N vu.1) (S.P vu.2 ++ M.restP) = 0

variable {v u}

/-- The matched letters. -/
theorem sumT_split {A B : List O} (M : PMatch A B) : (A.map V.T).sum ≤ (M.restP.map V.T).sum + (B.map V.T).sum := by
  classical
  have h1 : (A.map V.T).sum = ∑ i : Fin A.length, V.T (A.get i) := by
    rw [Fin.sum_univ_def]; conv_lhs => rw [← List.map_get_finRange A, List.map_map]
    rfl
  have h2 : (B.map V.T).sum = ∑ i : Fin B.length, V.T (B.get i) := by
    rw [Fin.sum_univ_def]; conv_lhs => rw [← List.map_get_finRange B, List.map_map]
    rfl
  have h3 : (M.restP.map V.T).sum = ∑ i ∈ Finset.univ.filter fun i => i ∉ M.dom, V.T (A.get i) := by
    rw [PMatch.restP, List.map_map, PMatch.freeP, ← List.sum_toFinset _ ((List.nodup_finRange _).filter _)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have h4 : ∑ i ∈ M.dom, V.T (A.get i) ≤ ∑ j : Fin B.length, V.T (B.get j) := by
    rw [← Finset.sum_coe_sort M.dom fun i => V.T (A.get i)]
    calc ∑ i : M.dom, V.T (A.get i) = ∑ i : M.dom, V.T (B.get (M.f i)) := Finset.sum_congr rfl fun i _ => by rw [M.eq i]
      _ = ∑ j ∈ Finset.univ.map M.f, V.T (B.get j) := (Finset.sum_map _ M.f fun j => V.T (B.get j)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => (V.T_pos _).le
  rw [h1, h2, h3, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∉ M.dom)]
  refine add_le_add_right (le_trans (le_of_eq ?_) h4) _
  exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl

/-- **For each type only finitely many pairs of pieces have a join of this type.** -/
theorem pairs_finite (m : Mon O) : {vu : X × X | S.c vu.1 ≠ 0 ∧ S.c vu.2 ≠ 0 ∧ ∃ M, S.joinMon vu.1 vu.2 M = m}.Finite := by
  obtain ⟨b, hb⟩ := S.bdd
  have hu := S.finite (V.act m.p + (m.h + 2 - b) + (m.A - b))
  refine (hu.biUnion fun u _ => (S.finite (V.act m.p + ((S.N u).map V.T).sum + (m.h + 2 - S.g u) + (m.A - S.A u))).prod (Set.finite_singleton u)).subset ?_
  rintro ⟨v, u⟩ ⟨h1, h2, M, rfl⟩
  obtain ⟨b1, b2⟩ := hb v h1
  have e1 : V.act (S.joinMon v u M).p = ((S.P u).map V.T).sum + (M.restP.map V.T).sum := by
    simp only [joinMon]; rw [act_cnt, List.map_append, List.sum_append]
  have e2 : ((S.joinMon v u M).h : ℝ) = S.g v + S.g u + M.dom.card - 2 := by simp only [joinMon]; push_cast; ring
  have e3 : (S.joinMon v u M).A = S.A v + S.A u := rfl
  have e4 : (0 : ℝ) ≤ M.dom.card := Nat.cast_nonneg _
  have e5 := sumT_split (V := V) M
  have e6 := sumT_nonneg (V := V) M.restP
  have e7 := sumT_nonneg (V := V) (S.P u)
  refine Set.mem_biUnion (x := u) ⟨h2, ?_⟩ ⟨⟨h1, ?_⟩, rfl⟩
  · rw [e1, e2, e3]; linarith
  · simp only; rw [e1, e2, e3]; linarith

/-! ## 3. The product of two contributions -/

theorem ħ_pow_eq (k : ℕ) : W.ħ V ^ k = mon V ⟨0, 0, k, 0⟩ := by
  rw [mon_ħ_zpow, zpow_natCast, Units.val_pow_eq_pow_val]; rfl

/-- **The product of the contributions of two pieces** is the sum over all partial matchings, the empty one included. -/
theorem term_mul_term (v u : X) : S.term v * S.term u = ∑ M : PMatch (S.P v) (S.N u),
    S.bdWeight v u M • wordT V (M.restN ++ S.N v) (S.P u ++ M.restP) (S.g v + S.g u + M.dom.card - 2) (S.A v + S.A u) := by
  by_cases hv : S.c v = 0
  · simp [term, bdWeight, hv]
  by_cases hu : S.c u = 0
  · simp [term, bdWeight, hu]
  have e1 : wordT V (S.N v) (S.P v) (S.g v - 1) (S.A v) * wordT V (S.N u) (S.P u) (S.g u - 1) (S.A u) =
      word V (S.N v) (S.P v) * word V (S.N u) (S.P u) * mon V ⟨0, 0, S.g v - 1 + (S.g u - 1), S.A v + S.A u⟩ := by
    rw [wordT, wordT, ← mon_central_mul, mul_assoc, ← mul_assoc (mon V _), mon_central (S.g v - 1) (S.A v) (word V (S.N u) (S.P u))]
    simp only [mul_assoc]
  rw [term, term, smul_mul_smul_comm, e1, wick, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  have h := M.wsign_eq_ksign (S.odd u hu) (S.odd v hv)
  have e2 : W.ħ V ^ M.dom.card * word V (M.restN ++ S.N v) (S.P u ++ M.restP) * mon V ⟨0, 0, S.g v - 1 + (S.g u - 1), S.A v + S.A u⟩ =
      wordT V (M.restN ++ S.N v) (S.P u ++ M.restP) (S.g v + S.g u + M.dom.card - 2) (S.A v + S.A u) := by
    rw [ħ_pow_eq, mon_central, mul_assoc, mon_central_mul, wordT, zero_add]
    congr 3; ring
  rw [smul_mul_assoc, e2, smul_smul]
  congr 1
  rw [bdWeight]
  linear_combination (S.c v * S.c u * ∏ i : M.dom, (V.κ ((S.P v).get i.1) : ℚ)) * h

open Classical in
theorem wordT_apply_eq (N P : List O) (h : ℤ) (A : ℝ) (m : Mon O) :
    (wordT V N P h A).1 m = if (⟨cnt N, cnt P, h, A⟩ : Mon O) = m then (word V N P).1 ⟨m.q, m.p, 0, 0⟩ else 0 := by
  have hr : ∀ h A, (⟨cnt N, cnt P, h, A⟩ : Mon O).IsReduced V ↔ (⟨cnt N, cnt P, 0, 0⟩ : Mon O).IsReduced V := fun _ _ => Iff.rfl
  rw [← wordT_zero, wordT_apply, wordT_apply, hr h A]
  by_cases h1 : m = ⟨cnt N, cnt P, h, A⟩
  · subst h1; simp
  · rw [if_neg fun h => h1 h.1, if_neg (Ne.symm h1)]

open Classical in
/-- The coefficients of the product of two contributions. -/
theorem term_mul_term_apply (v u : X) (m : Mon O) : (S.term v * S.term u).1 m =
    ∑ M : PMatch (S.P v) (S.N u) with S.joinMon v u M = m, S.bdWeight v u M * (word V (M.restN ++ S.N v) (S.P u ++ M.restP)).1 ⟨m.q, m.p, 0, 0⟩ := by
  rw [term_mul_term, Finset.sum_filter]
  have h : ∀ (s : Finset (PMatch (S.P v) (S.N u))) (F : PMatch (S.P v) (S.N u) → W V), (∑ M ∈ s, F M).1 m = ∑ M ∈ s, (F M).1 m := by
    intro s F
    rw [Submodule.coe_sum, Finset.sum_apply]
  rw [h]
  refine Finset.sum_congr rfl fun M _ => ?_
  change _ * (wordT V _ _ _ _).1 m = _
  rw [wordT_apply_eq]
  change _ * (if S.joinMon v u M = m then _ else 0) = _
  split_ifs <;> simp

/-! ## 4. The terms without contraction -/

/-- The empty matching. -/
def emptyMatch (A B : List O) : PMatch A B := ⟨∅, ⟨fun i => absurd i.2 (Finset.notMem_empty _), fun i => absurd i.2 (Finset.notMem_empty _)⟩, fun i => absurd i.2 (Finset.notMem_empty _)⟩

theorem eq_emptyMatch {A B : List O} {M : PMatch A B} (h : ¬ M.dom.Nonempty) : M = emptyMatch A B := by
  have h0 : M.dom = ∅ := Finset.not_nonempty_iff_eq_empty.1 h
  exact PMatch.ext' fun i j => ⟨fun ⟨hi, _⟩ => absurd (h0 ▸ hi) (Finset.notMem_empty _), fun ⟨hi, _⟩ => absurd hi (Finset.notMem_empty _)⟩

theorem emptyMatch_restP (A B : List O) : (emptyMatch A B).restP = A := by
  classical
  have : (emptyMatch A B).freeP = List.finRange A.length := List.filter_eq_self.2 fun i _ => by simp [emptyMatch]
  rw [PMatch.restP, this, List.map_get_finRange]

theorem emptyMatch_freeN (A B : List O) : (emptyMatch A B).freeN = List.finRange B.length := by
  classical
  refine List.filter_eq_self.2 fun i _ => ?_
  simp only [decide_eq_true_eq, Set.mem_range, not_exists]
  exact fun x => absurd x.2 (Finset.notMem_empty _)

theorem emptyMatch_restN (A B : List O) : (emptyMatch A B).restN = B := by
  rw [PMatch.restN, emptyMatch_freeN, List.map_get_finRange]

theorem emptyMatch_pairs (A B : List O) : (emptyMatch A B).pairs = [] := by
  rw [← List.length_eq_zero_iff, PMatch.length_pairs]; rfl

theorem emptyMatch_ksign (Nv Pv Nu Pu : List O) : (emptyMatch Pv Nu).ksign Nv Pu V = χ (parity V Nu * parity V Pv) := by
  have hn := nodup_labels Nv Pv Nu Pu
  have hperm : (lNv Nv Pv Nu Pu ++ lPv Nv Pv Nu Pu ++ lNu Nv Pv Nu Pu ++ lPu Nv Pv Nu Pu).Perm (lPu Nv Pv Nu Pu ++ (lNu Nv Pv Nu Pu ++ lPv Nv Pv Nu Pu) ++ lNv Nv Pv Nu Pu) := by
    rw [← Multiset.coe_eq_coe]; simp only [← Multiset.coe_add]; abel
  have hn' := hperm.nodup_iff.1 hn
  have h1 := koszulExp_append (lpar V (posL Nv Pv Nu Pu)) (lPu Nv Pv Nu Pu) (lNv Nv Pv Nu Pu) (List.perm_append_comm (l₁ := lNu Nv Pv Nu Pu) (l₂ := lPv Nv Pv Nu Pu)) hn'
  have h2 := koszulExp_swap (lpar V (posL Nv Pv Nu Pu)) (a := lNu Nv Pv Nu Pu) (b := lPv Nv Pv Nu Pu) (List.nodup_append.1 (List.nodup_append.1 hn').1).2.1
  have p2 : wpar (lpar V (posL Nv Pv Nu Pu)) (lPv Nv Pv Nu Pu) = parity V Pv := (wpar_pos _ _).trans (congrArg (parity V) (List.map_get_finRange Pv))
  have p3 : wpar (lpar V (posL Nv Pv Nu Pu)) (lNu Nv Pv Nu Pu) = parity V Nu := (wpar_pos _ _).trans (congrArg (parity V) (List.map_get_finRange Nu))
  have hP : (emptyMatch Pv Nu).freeP = List.finRange Pv.length := by
    classical
    exact List.filter_eq_self.2 fun i _ => by simp [emptyMatch]
  rw [PMatch.ksign, koszul_lpar, emptyMatch_pairs, emptyMatch_freeN, hP, ← p2, ← p3, ← h2, ← h1]
  simp only [List.flatMap_nil, List.nil_append, List.append_assoc]
  rfl

theorem parity_append (l l' : List O) : parity V (l ++ l') = parity V l + parity V l' := wpar_append _ _ _

/-- The exchange of two words. -/
theorem word_append_comm (N N' P P' : List O) : word V (N ++ N') (P ++ P') = χ (parity V N * parity V N' + parity V P * parity V P') • word V (N' ++ N) (P' ++ P) := by
  have hq : ∀ l : List O, (l.map (W.q V)).prod = qProd V id l := fun _ => rfl
  have hp : ∀ l : List O, (l.map (W.p V)).prod = pProd V id l := fun _ => rfl
  simp only [word, hq, hp, qProd_append, pProd_append]
  rw [qProd_mul_qProd id N N', pProd_mul_pProd id P P', smul_mul_smul_comm, ← χ_add]
  rfl

/-- The terms without contraction for `(v, u)` and `(u, v)` cancel, since both pieces are odd. -/
theorem empty_swap (v u : X) : S.bdWeight v u (emptyMatch _ _) • word V (S.N u ++ S.N v) (S.P u ++ S.P v) =
    -(S.bdWeight u v (emptyMatch _ _) • word V (S.N v ++ S.N u) (S.P v ++ S.P u)) := by
  by_cases hv : S.c v = 0
  · simp [bdWeight, hv]
  by_cases hu : S.c u = 0
  · simp [bdWeight, hu]
  have h1 := S.odd v hv
  have h2 := S.odd u hu
  have hP : ∀ x y, ∏ i : (emptyMatch (S.P x) (S.N y)).dom, (V.κ ((S.P x).get i.1) : ℚ) = 1 := fun x y =>
    Finset.prod_eq_one fun i _ => absurd i.2 (Finset.notMem_empty _)
  rw [word_append_comm, smul_smul, ← neg_smul]
  congr 1
  rw [bdWeight, bdWeight, hP, hP, emptyMatch_ksign, emptyMatch_ksign]
  have key : ∀ a b c d : ZMod 2, a + b = 1 → c + d = 1 → d * a + (d * b + c * a) = 1 + b * c := by decide
  have h3 := congrArg χ (key _ _ _ _ h1 h2)
  rw [χ_add, χ_add 1, χ_one] at h3
  linear_combination (-(S.c v * S.c u)) * h3

theorem joinMon_empty_swap (v u : X) : S.joinMon v u (emptyMatch _ _) = S.joinMon u v (emptyMatch _ _) := by
  simp only [joinMon, emptyMatch_restN, emptyMatch_restP]
  ext1
  · exact cnt_perm List.perm_append_comm
  · exact cnt_perm List.perm_append_comm
  · simp only [emptyMatch, Finset.card_empty]; ring
  · simp only; ring

/-! ## 5. The theorem -/

/-- The evaluation of a coefficient. -/
def coeffHom (m : Mon O) : W V →+ ℚ := { toFun := fun f => f.1 m, map_zero' := rfl, map_add' := fun _ _ => rfl }

open Classical in
/-- The part of the boundary sum which belongs to a pair. -/
def bdSum (m : Mon O) (vu : X × X) : W V := ∑ M : PMatch (S.P vu.1) (S.N vu.2) with M.dom.Nonempty ∧ S.joinMon vu.1 vu.2 M = m,
    S.bdWeight vu.1 vu.2 M • word V (M.restN ++ S.N vu.1) (S.P vu.2 ++ M.restP)

theorem bdSum_support (m : Mon O) : (support (S.bdSum m)).Finite := by
  classical
  refine (S.pairs_finite m).subset fun vu h => ?_
  obtain ⟨M, hM, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : S.bdWeight vu.1 vu.2 M ≠ 0 := left_ne_zero_of_smul hne
  refine ⟨fun h => h1 (by simp [bdWeight, h]), fun h => h1 (by simp [bdWeight, h]), M, (Finset.mem_filter.1 hM).2.2⟩

/-- **The coefficients of `H H`** are the coefficients of the boundary sums. -/
theorem H_mul_H_apply (m : Mon O) : (S.H * S.H).1 m = (∑ᶠ vu, S.bdSum m vu).1 ⟨m.q, m.p, 0, 0⟩ := by
  classical
  have h1 : (S.H * S.H).1 m = ∑ᶠ vu : X × X, (S.term vu.1 * S.term vu.2).1 m := csum_mul_csum_apply (D := V.data) S.locFin S.locFin m
  let Z : X × X → ℚ := fun vu => if S.joinMon vu.1 vu.2 (emptyMatch _ _) = m then
    (S.bdWeight vu.1 vu.2 (emptyMatch _ _) • word V (S.N vu.2 ++ S.N vu.1) (S.P vu.2 ++ S.P vu.1)).1 ⟨m.q, m.p, 0, 0⟩ else 0
  have hZ : (support Z).Finite := by
    refine (S.pairs_finite m).subset fun vu h => ?_
    have h2 : S.joinMon vu.1 vu.2 (emptyMatch _ _) = m := by by_contra h3; exact h (if_neg h3)
    have h3 : S.bdWeight vu.1 vu.2 (emptyMatch _ _) ≠ 0 := fun h4 => h (by simp only [Z, h4, zero_smul]; exact ite_self _)
    exact ⟨fun h => h3 (by simp [bdWeight, h]), fun h => h3 (by simp [bdWeight, h]), _, h2⟩
  have hB : (support fun vu => (S.bdSum m vu).1 ⟨m.q, m.p, 0, 0⟩).Finite := (S.bdSum_support m).subset fun vu h h' => h (by simp only [h']; rfl)
  have h2 : ∀ vu : X × X, (S.term vu.1 * S.term vu.2).1 m = (S.bdSum m vu).1 ⟨m.q, m.p, 0, 0⟩ + Z vu := by
    intro vu
    have e1 : (S.bdSum m vu).1 ⟨m.q, m.p, 0, 0⟩ = ∑ M : PMatch (S.P vu.1) (S.N vu.2) with M.dom.Nonempty ∧ S.joinMon vu.1 vu.2 M = m,
        S.bdWeight vu.1 vu.2 M * (word V (M.restN ++ S.N vu.1) (S.P vu.2 ++ M.restP)).1 ⟨m.q, m.p, 0, 0⟩ :=
      map_sum (coeffHom (V := V) ⟨m.q, m.p, 0, 0⟩) _ _
    have e2 : Z vu = ∑ M : PMatch (S.P vu.1) (S.N vu.2) with ¬ M.dom.Nonempty ∧ S.joinMon vu.1 vu.2 M = m,
        S.bdWeight vu.1 vu.2 M * (word V (M.restN ++ S.N vu.1) (S.P vu.2 ++ M.restP)).1 ⟨m.q, m.p, 0, 0⟩ := by
      have hem : ¬ (emptyMatch (S.P vu.1) (S.N vu.2)).dom.Nonempty := Finset.not_nonempty_empty
      by_cases h : S.joinMon vu.1 vu.2 (emptyMatch _ _) = m
      · rw [Finset.sum_eq_single (emptyMatch _ _)]
        · simp only [Z, if_pos h, emptyMatch_restN, emptyMatch_restP]; rfl
        · intro M hM hne
          exact absurd (eq_emptyMatch (Finset.mem_filter.1 hM).2.1) hne
        · intro h'
          exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hem, h⟩) h'
      · simp only [Z, if_neg h]
        refine (Finset.sum_eq_zero fun M hM => ?_).symm
        obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hM
        exact absurd (eq_emptyMatch h3 ▸ h4) h
    rw [term_mul_term_apply, e1, e2, ← Finset.sum_filter_add_sum_filter_not _ fun M => M.dom.Nonempty, Finset.filter_filter, Finset.filter_filter]
    simp only [and_comm]
  have h3 : ∑ᶠ vu, Z vu = 0 := by
    have h4 : ∑ᶠ vu : X × X, Z vu = ∑ᶠ vu : X × X, Z vu.swap := (finsum_comp_equiv (Equiv.prodComm X X)).symm
    have h5 : ∀ vu : X × X, Z vu.swap = -Z vu := by
      rintro ⟨v, u⟩
      simp only [Z, Prod.swap, S.joinMon_empty_swap u v, S.empty_swap u v]
      split_ifs
      · rfl
      · simp
    simp only [h5, finsum_neg_distrib] at h4
    linarith
  rw [h1, finsum_congr h2, finsum_add_distrib hB hZ, h3, add_zero]
  exact ((coeffHom (V := V) ⟨m.q, m.p, 0, 0⟩).map_finsum (S.bdSum_support m)).symm

/-- **The boundary identity implies `H H = 0`.** -/
theorem H_mul_H (h : S.Boundary) : S.H * S.H = 0 := W.ext fun m => by
  rw [H_mul_H_apply, show ∑ᶠ vu, S.bdSum m vu = 0 from h m]; rfl

/-- **The boundary identity is equivalent to `H H = 0`.** -/
theorem H_mul_H_iff : S.H * S.H = 0 ↔ S.Boundary := by
  classical
  refine ⟨fun h m => ?_, S.H_mul_H⟩
  change ∑ᶠ vu, S.bdSum m vu = 0
  refine W.ext fun k => ?_
  by_cases hk : k = ⟨m.q, m.p, 0, 0⟩
  · rw [hk, ← H_mul_H_apply, h]; rfl
  · refine ((coeffHom (V := V) k).map_finsum (S.bdSum_support m)).trans (finsum_eq_zero_of_forall_eq_zero fun vu => ?_)
    refine (map_sum (coeffHom (V := V) k) _ _).trans (Finset.sum_eq_zero fun M hM => ?_)
    obtain ⟨-, -, h2⟩ := Finset.mem_filter.1 hM
    change _ * (word V _ _).1 k = 0
    rw [← wordT_zero, wordT_apply, if_neg, mul_zero]
    rintro ⟨h3, -⟩
    exact hk (by rw [h3, ← h2]; rfl)

/-- The graded commutator with `H` is a differential. -/
theorem D_D (h : S.Boundary) (f : W V) : W.D S.H (W.D S.H f) = 0 := W.D_D S.isOdd_H (S.H_mul_H h) f

end Pieces

/-! ## 6. The sum over the angles -/

theorem sum_neg_one_pow_fin (n : ℕ) (h : Even n) : ∑ a : Fin n, (-1 : ℚ) ^ (a : ℕ) = 0 := by
  rw [← Finset.sum_range fun a => (-1 : ℚ) ^ a, neg_one_geom_sum, if_pos h]

open Classical in
/-- **The sum over the angles at the matched ends**: a rotation by one step changes the sign at a bad letter and nothing at a good one, so the sum is `∏ κ` if all letters are good, and `0` otherwise. -/
theorem sum_angles {ι : Type*} [Fintype ι] (κ : ι → ℕ) (bad : ι → Prop) (h : ∀ i, bad i → Even (κ i)) :
    ∑ a : ∀ i, Fin (κ i), ∏ i, (if bad i then (-1 : ℚ) ^ (a i : ℕ) else 1) = ∏ i, if bad i then 0 else (κ i : ℚ) := by
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun i => (Finset.univ : Finset (Fin (κ i)))) fun i a => if bad i then (-1 : ℚ) ^ (a : ℕ) else 1]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : bad i
  · simp only [if_pos hi]; exact sum_neg_one_pow_fin _ (h i hi)
  · simp [if_neg hi]

end SFT.Weyl
