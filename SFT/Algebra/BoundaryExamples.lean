import SFT.Algebra.BoundaryAlgebra
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Examples for the boundary identity

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2. A test of `Pieces.Boundary` and `Pieces.H_mul_H` with contributions which are not `0`.

* `cylinders`: pieces of genus `0` with one positive end `p x` and one negative end `n x`; `bdSum_cylinders`: their boundary sums.
* **`square`**: four cylinders `a → b₁`, `a → b₂`, `b₁ → c`, `b₂ → c` with `κ(b₁) = 2`, `κ(b₂) = 3`, `b₁`, `b₂` odd. The two broken cylinders from `a` to `c` have the weights `-6` and `+6`. `square_boundary`: the boundary identity; `square_H_mul_H`; `square_H_ne_zero`; `square_term_ne_zero`: the single products are not `0`.
* `not_boundary`: with another weight the identity does not hold, and `H H ≠ 0`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function

variable {O : Type*} {V : Vars O}

/-- The matching of two lists with one letter. -/
def fullMatch {a b : O} (h : a = b) : PMatch [a] [b] :=
  ⟨Finset.univ, ⟨fun i => i.1, fun _ _ h => Subtype.ext h⟩, fun i => by
    obtain ⟨⟨i, hi⟩, -⟩ := i
    obtain rfl : i = 0 := by simpa using hi
    exact h⟩

theorem eq_fullMatch {a b : O} {M : PMatch [a] [b]} (h : M.dom.Nonempty) : ∃ h : a = b, M = fullMatch h := by
  obtain ⟨i, hi⟩ := h
  have h1 := M.eq ⟨i, hi⟩
  have one : ∀ {c : O} (i j : Fin [c].length), i = j := fun i j => Fin.ext (by have := i.2; have := j.2; simp only [List.length_singleton] at *; omega)
  have val : ∀ {c : O} (i : Fin [c].length), [c].get i = c := fun {c} i => congrArg [c].get (one i ⟨0, by simp⟩)
  have hab : a = b := (val i).symm.trans (h1.trans (val _))
  refine ⟨hab, PMatch.ext' fun k l => ⟨fun _ => ⟨Finset.mem_univ _, one _ _⟩, fun _ => ⟨one i k ▸ hi, one _ _⟩⟩⟩

open Classical in
theorem sum_single {M : Type*} [AddCommMonoid M] {a b : O} (F : PMatch [a] [b] → M) (R : PMatch [a] [b] → Prop) :
    (∑ e : PMatch [a] [b] with e.dom.Nonempty ∧ R e, F e) = if h : a = b then (if R (fullMatch h) then F (fullMatch h) else 0) else 0 := by
  split_ifs with h hR
  · refine Finset.sum_eq_single_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨⟨0, by simp⟩, Finset.mem_univ _⟩, hR⟩) fun e he hne => ?_
    obtain ⟨h', h2⟩ := eq_fullMatch (Finset.mem_filter.1 he).2.1
    exact absurd h2 hne
  · refine Finset.sum_eq_zero fun e he => ?_
    obtain ⟨h', rfl⟩ := eq_fullMatch (Finset.mem_filter.1 he).2.1
    exact absurd (Finset.mem_filter.1 he).2.2 hR
  · refine Finset.sum_eq_zero fun e he => ?_
    obtain ⟨h', -⟩ := eq_fullMatch (Finset.mem_filter.1 he).2.1
    exact absurd h' h

theorem fullMatch_freeP {a b : O} (h : a = b) : (fullMatch h).freeP = [] := by
  classical
  refine List.filter_eq_nil_iff.2 fun i _ => ?_
  simp only [decide_eq_true_eq, not_not]
  exact Finset.mem_univ i

theorem fullMatch_restP {a b : O} (h : a = b) : (fullMatch h).restP = [] := by rw [PMatch.restP, fullMatch_freeP, List.map_nil]

theorem fullMatch_freeN {a b : O} (h : a = b) : (fullMatch h).freeN = [] := by
  classical
  refine List.filter_eq_nil_iff.2 fun j _ => ?_
  simp only [decide_eq_true_eq, not_not]
  exact ⟨⟨j, Finset.mem_univ _⟩, rfl⟩

theorem fullMatch_restN {a b : O} (h : a = b) : (fullMatch h).restN = [] := by rw [PMatch.restN, fullMatch_freeN, List.map_nil]

/-- The sign of the join of two cylinders is `+1`. -/
theorem fullMatch_ksign {a b : O} (h : a = b) (Nv Pu : List O) : (fullMatch h).ksign Nv Pu V = 1 := by
  have hn := nodup_labels Nv [a] [b] Pu
  have hperm : (lNv Nv [a] [b] Pu ++ lPv Nv [a] [b] Pu ++ lNu Nv [a] [b] Pu ++ lPu Nv [a] [b] Pu).Perm
      ([] ++ (lPu Nv [a] [b] Pu ++ (lNu Nv [a] [b] Pu ++ lPv Nv [a] [b] Pu)) ++ lNv Nv [a] [b] Pu) := by
    rw [← Multiset.coe_eq_coe]; simp only [← Multiset.coe_add, List.nil_append]; abel
  have hn' := hperm.nodup_iff.1 hn
  have h1 := koszulExp_append (lpar V (posL Nv [a] [b] Pu)) [] (lNv Nv [a] [b] Pu)
    (List.perm_append_comm (l₁ := lPu Nv [a] [b] Pu) (l₂ := lNu Nv [a] [b] Pu ++ lPv Nv [a] [b] Pu)) hn'
  have h2 := koszulExp_swap (lpar V (posL Nv [a] [b] Pu)) (a := lPu Nv [a] [b] Pu) (b := lNu Nv [a] [b] Pu ++ lPv Nv [a] [b] Pu)
    (List.nodup_append.1 (List.nodup_append.1 hn').1).2.1
  have p2 : wpar (lpar V (posL Nv [a] [b] Pu)) (lNu Nv [a] [b] Pu ++ lPv Nv [a] [b] Pu) = 0 := by
    have e1 : lNu Nv [a] [b] Pu = [Sum.inr (Sum.inl ⟨0, by simp⟩)] := rfl
    have e2 : lPv Nv [a] [b] Pu = [Sum.inl (Sum.inr ⟨0, by simp⟩)] := rfl
    rw [wpar_append, e1, e2, wpar_cons, wpar_cons, wpar_nil, add_zero, add_zero]
    change V.π b + V.π a = 0
    rw [h, zmod_two_self]
  have hp : (fullMatch h).pairs = [(⟨0, by simp⟩, ⟨0, by simp⟩)] := by
    classical
    change (List.finRange 1).filterMap _ = _
    rfl
  rw [p2, mul_zero] at h2
  rw [h2] at h1
  rw [PMatch.ksign, koszul_lpar, hp, fullMatch_freeN, fullMatch_freeP, ← χ_zero, ← h1]
  simp only [List.map_nil, List.append_nil, List.nil_append, List.append_assoc]
  rfl

/-! ## 1. Cylinders -/

/-- Pieces of genus `0` and area `0` with one positive and one negative end. -/
def cylinders {X : Type*} [Finite X] (n p : X → O) (c : X → ℚ) (h : ∀ x, V.π (p x) + V.π (n x) = 1) : Pieces V X where
  N x := [n x]
  P x := [p x]
  g _ := 0
  A _ := 0
  c := c
  odd x _ := by simpa [parity] using h x
  bdd := ⟨0, fun _ _ => by simp⟩
  finite _ := Set.toFinite _

variable {X : Type*} [Finite X] (n p : X → O) (c : X → ℚ) (h : ∀ x, V.π (p x) + V.π (n x) = 1)

open Classical in
/-- The boundary sums of cylinders: one point with the weight `-c_v c_u κ` for each broken cylinder (with its `κ` angles). -/
theorem bdSum_cylinders (m : Mon O) (v u : X) : (cylinders n p c h).bdSum m (v, u) =
    if p v = n u ∧ (⟨cnt [n v], cnt [p u], -1, 0⟩ : Mon O) = m then (-(c v * c u * V.κ (p v))) • word V [n v] [p u] else 0 := by
  have h0 := sum_single (a := p v) (b := n u) (fun M => (cylinders n p c h).bdWeight v u M • word V (M.restN ++ [n v]) ([p u] ++ M.restP))
    fun M => (cylinders n p c h).joinMon v u M = m
  refine h0.trans ?_
  by_cases h1 : p v = n u
  · rw [dif_pos h1]
    have e1 : (cylinders n p c h).joinMon v u (fullMatch h1) = ⟨cnt [n v], cnt [p u], -1, 0⟩ := by
      change (⟨cnt ((fullMatch h1).restN ++ [n v]), cnt ([p u] ++ (fullMatch h1).restP), (0 : ℤ) + 0 + (1 : ℕ) - 2, (0 : ℝ) + 0⟩ : Mon O) = _
      rw [fullMatch_restN, fullMatch_restP]
      ext1 <;> simp
    have e2 : (cylinders n p c h).bdWeight v u (fullMatch h1) = -(c v * c u * V.κ (p v)) := by
      have e3 : ∏ i : (fullMatch h1).dom, (V.κ ([p v].get i.1) : ℚ) = V.κ (p v) :=
        (Finset.prod_coe_sort Finset.univ fun i : Fin [p v].length => (V.κ ([p v].get i) : ℚ)).trans (Fin.prod_univ_one _)
      change c v * c u * (-1) * (fullMatch h1).ksign [n v] [p u] V * ∏ i : (fullMatch h1).dom, (V.κ ([p v].get i.1) : ℚ) = _
      rw [e3, fullMatch_ksign]; ring
    rw [e1, e2, fullMatch_restN, fullMatch_restP]
    simp [h1]
  · rw [dif_neg h1, if_neg fun h => h1 h.1]

/-! ## 2. A square of cylinders -/

/-- Four letters `a, b₁, b₂, c`; `b₁`, `b₂` are odd and have the covering numbers `2`, `3`. -/
def squareVars : Vars (Fin 4) where
  κ := ![1, 2, 3, 1]
  κ_pos o := by fin_cases o <;> simp
  odd o := o = 1 ∨ o = 2
  T _ := 1
  T_pos _ := one_pos
  finite_le _ := Set.toFinite _

theorem square_π (o : Fin 4) : squareVars.π o = ![0, 1, 1, 0] o := by
  unfold Vars.π squareVars
  fin_cases o <;> simp

theorem square_odd (x : Fin 4) : squareVars.π (![0, 0, 1, 2] x) + squareVars.π (![1, 2, 3, 3] x) = 1 := by
  rw [square_π, square_π]; fin_cases x <;> simp

/-- The cylinders `a → b₁`, `a → b₂`, `b₁ → c`, `b₂ → c` with the weights `1, 1, 3, t`. -/
def square (t : ℚ) : Pieces squareVars (Fin 4) := cylinders (V := squareVars) ![1, 2, 3, 3] ![0, 0, 1, 2] ![1, 1, 3, t] square_odd

open Classical in
/-- The boundary sum: the two broken cylinders have the weights `-1 · 3 · 2` and `-1 · t · 3`. -/
theorem square_sum (t : ℚ) (m : Mon (Fin 4)) : ∑ᶠ vu, (square t).bdSum m vu =
    if (⟨cnt [3], cnt [0], -1, 0⟩ : Mon (Fin 4)) = m then (-6 - 3 * t) • word squareVars [3] [0] else 0 := by
  have h := fun v u => bdSum_cylinders (V := squareVars) ![1, 2, 3, 3] ![0, 0, 1, 2] ![1, 1, 3, t] square_odd m v u
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  simp only [square, h, Fin.sum_univ_four]
  by_cases hm : (⟨cnt [3], cnt [0], -1, 0⟩ : Mon (Fin 4)) = m
  · have k1 : squareVars.κ 1 = 2 := rfl
    have k2 : squareVars.κ 2 = 3 := rfl
    simp [-cnt_cons, -cnt_nil, hm, k1, k2]
    module
  · simp [-cnt_cons, -cnt_nil, hm]

/-- **The boundary identity holds for the square** with the weight `t = -2`: the contributions `-6` and `+6` cancel. -/
theorem square_boundary : (square (-2)).Boundary := fun m => by
  refine (square_sum (-2) m).trans ?_
  norm_num

/-- `H H = 0` for the square. -/
theorem square_H_mul_H : (square (-2)).H * (square (-2)).H = 0 := (square (-2)).H_mul_H square_boundary

theorem square_word_ne_zero : word squareVars [3] [0] ≠ 0 := by
  rw [word_ne_zero_iff]
  intro o _
  constructor <;> exact (List.count_le_length).trans (by simp)

/-- With another weight the boundary identity does not hold, and `H H ≠ 0`. -/
theorem not_boundary {t : ℚ} (ht : t ≠ -2) : (square t).H * (square t).H ≠ 0 := by
  classical
  rw [ne_eq, Pieces.H_mul_H_iff]
  intro h
  have h1 := (square_sum t ⟨cnt [3], cnt [0], -1, 0⟩).symm.trans (h _)
  rw [if_pos rfl, smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact ht (by linarith)
  · exact square_word_ne_zero h1

/-- The series `H` of the square is not `0`. -/
theorem square_H_ne_zero : (square (-2)).H ≠ 0 := by
  classical
  intro h
  have h1 : (square (-2)).H.1 ⟨cnt [1], cnt [0], -1, 0⟩ = 0 := by rw [h]; rfl
  rw [Pieces.H_apply, finsum_eq_single _ (0 : Fin 4)] at h1
  · have h2 : ((square (-2)).term 0).1 ⟨cnt [1], cnt [0], -1, 0⟩ = (1 * χ (parity squareVars [1])) * (wordT squareVars [1] [0] (0 - 1) 0).1 ⟨cnt [1], cnt [0], -1, 0⟩ := rfl
    have hr : (⟨cnt [1], cnt [0], 0 - 1, 0⟩ : Mon (Fin 4)).IsReduced squareVars := by
      intro o _
      simp only [cnt_cons, cnt_nil, add_zero, Finsupp.single_apply]
      constructor <;> split_ifs <;> omega
    rw [h2, wordT_apply, if_pos ⟨by simp, hr⟩, one_mul] at h1
    exact mul_ne_zero (χ_ne_zero _) (χ_ne_zero _) h1
  · intro x hx
    by_contra h2
    have h3 := congrArg Mon.q ((square (-2)).term_ne h2).2.1
    have h4 : cnt [(1 : Fin 4)] = cnt [![1, 2, 3, 3] x] := h3
    simp only [cnt_cons, cnt_nil, add_zero] at h4
    have h5 : (1 : Fin 4) = ![1, 2, 3, 3] x := Finsupp.single_left_injective one_ne_zero h4
    revert h5 hx; fin_cases x <;> simp

end SFT.Weyl
