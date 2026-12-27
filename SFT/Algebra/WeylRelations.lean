import SFT.Algebra.WeylAlgebra
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Abel

/-!
# The relations of the completed Weyl algebra

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2: `[p_γ, q_γ] = κ_γ ħ`, and all other graded commutators of the variables vanish.

* `W.q`, `W.p`, `W.ħ`, `W.T`: the variables as elements of `W V`; `mon V m`: the monomial `m`.
* `W.mul_apply`: the coefficients of a product, as finite sums.
* **`W.pq`**, **`W.qq`**, **`W.pp`**, **`W.sq_odd`**: the relations. `sgn V o o'` is `-1` if both letters are odd, and `1` otherwise.
* `W.ħ_comm`, `W.T_comm`: `ħ` and `T^A` are central; `W.T_zero`, `W.T_add`; `W.ħ_mul_ħinv`: `ħ` is invertible.
* **`mon_eq_prod`**, `exists_ordered`: the basis elements are the ordered products of the variables.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Finset Function

variable {O : Type*} (V : Vars O)

/-- The monomial `m` as an element of the algebra; it is `0` if an odd letter has an exponent greater than `1`. -/
def mon (m : Mon O) : W V := V.data.basis m

variable {V}

open Classical in
theorem mon_apply (m n : Mon O) : (mon V m).1 n = if n = m ∧ m.IsReduced V then 1 else 0 := by
  by_cases h : m.IsReduced V
  · by_cases hn : n = m
    · rw [if_pos ⟨hn, h⟩]; exact (ProductData.basis_apply (D := V.data) h n).trans (if_pos hn)
    · rw [if_neg fun h' => hn h'.1]; exact (ProductData.basis_apply (D := V.data) h n).trans (if_neg hn)
  · rw [if_neg fun h' => h h'.2]
    exact congrFun (congrArg Subtype.val (ProductData.basis_of_notMem (D := V.data) h)) n

theorem mon_of_not_reduced {m : Mon O} (h : ¬ m.IsReduced V) : mon V m = 0 := ProductData.basis_of_notMem (D := V.data) h

theorem one_eq_mon : (1 : W V) = mon V 0 := rfl

theorem W.ext {f g : W V} (h : ∀ n, f.1 n = g.1 n) : f = g := Subtype.ext (funext h)

/-- The coefficients of a product. -/
theorem W.mul_apply (f g : W V) (n : Mon O) : (f * g).1 n = ∑ᶠ p : Mon O × Mon O, f.1 p.1 * g.1 p.2 * V.c p.1 p.2 n := rfl

/-- The sum for a coefficient of a product is finite. -/
theorem W.mul_apply_finite (f g : W V) (n : Mon O) : (support fun p : Mon O × Mon O => f.1 p.1 * g.1 p.2 * V.c p.1 p.2 n).Finite :=
  ProductData.mul_support_finite (D := V.data) f.2 g.2 n

theorem W.isReduced (f : W V) {m : Mon O} (h : f.1 m ≠ 0) : m.IsReduced V := f.2.1 m h

theorem mon_mul_mon_apply (m m' n : Mon O) : (mon V m * mon V m').1 n = V.c m m' n := by
  by_cases h : m.IsReduced V
  · by_cases h' : m'.IsReduced V
    · exact ProductData.basis_mul_basis_apply (D := V.data) h h' n
    · rw [mon_of_not_reduced h', mul_zero]
      by_contra hne
      exact h' (Vars.reduced_of_c (Ne.symm hne)).2.1
  · rw [mon_of_not_reduced h, zero_mul]
    by_contra hne
    exact h (Vars.reduced_of_c (Ne.symm hne)).1

/-- The product of two monomials without contractions. -/
theorem mon_mul_mon {m m' : Mon O} (h : ∀ o, m.p o = 0 ∨ m'.q o = 0) : mon V m * mon V m' =
    χ (inv (V.par m.q) (V.par m'.q) + inv (V.par m.p) (V.par m'.p) + inv (V.par m.p) (V.par m'.q) + inv (V.par m'.q) (V.par m.p)) •
      mon V (m + m') := by
  classical
  refine W.ext fun n => ?_
  rw [mon_mul_mon_apply, Vars.c_of_noContr h]
  change _ = χ _ * (mon V (m + m')).1 n
  rw [mon_apply]
  split_ifs <;> simp

variable (V)

/-- The variable `q_o`. -/
def W.q (o : O) : W V := mon V ⟨Finsupp.single o 1, 0, 0, 0⟩
/-- The variable `p_o`. -/
def W.p (o : O) : W V := mon V ⟨0, Finsupp.single o 1, 0, 0⟩
/-- The variable `ħ`. -/
def W.ħ : W V := mon V ⟨0, 0, 1, 0⟩
/-- The inverse of `ħ`. -/
def W.ħinv : W V := mon V ⟨0, 0, -1, 0⟩
/-- The power `T^A`. -/
def W.T (A : ℝ) : W V := mon V ⟨0, 0, 0, A⟩

open Classical in
/-- The sign for the exchange of two letters. -/
def sgn (o o' : O) : ℚ := if V.odd o ∧ V.odd o' then -1 else 1

theorem sgn_comm (o o' : O) : sgn V o o' = sgn V o' o := by
  unfold sgn; by_cases a : V.odd o <;> by_cases b : V.odd o' <;> simp [a, b]
theorem sgn_mul_self (o o' : O) : sgn V o o' * sgn V o o' = 1 := by unfold sgn; split_ifs <;> norm_num

variable {V}

theorem isReduced_single_q (o : O) : (⟨Finsupp.single o 1, 0, 0, 0⟩ : Mon O).IsReduced V := by
  classical
  exact fun o' _ => ⟨by simp only [Finsupp.single_apply]; split_ifs <;> omega, by simp⟩

/-- The exchange of two different letters. -/
theorem χ_inv_single {o o' : O} (h : o ≠ o') :
    χ (inv (V.par (Finsupp.single o 1)) (V.par (Finsupp.single o' 1)) + inv (V.par (Finsupp.single o' 1)) (V.par (Finsupp.single o 1))) = sgn V o o' := by
  classical
  rw [V.par_single, V.par_single, inv_single, inv_single]
  unfold sgn
  rcases letterLT_trichotomy o o' with h1 | h1 | h1
  · by_cases a : V.odd o <;> by_cases b : V.odd o' <;> simp [h1, letterLT_asymm h1, a, b]
  · exact absurd h1 h
  · by_cases a : V.odd o <;> by_cases b : V.odd o' <;> simp [h1, letterLT_asymm h1, a, b]

theorem inv_par_single_self (o : O) : inv (V.par (Finsupp.single o 1)) (V.par (Finsupp.single o 1)) = 0 := by
  classical
  rw [V.par_single, inv_single, if_neg (letterLT_irrefl o)]

theorem smul_smul_of_mul {M : Type*} [AddCommGroup M] [Module ℚ M] {a b c : ℚ} (x : M) (h : a = b * c) : a • x = b • c • x := by
  rw [smul_smul, h]

/-- **The squares of the odd letters are `0`.** -/
theorem W.sq_odd (o : O) (h : V.odd o) : W.q V o * W.q V o = 0 ∧ W.p V o * W.p V o = 0 := by
  constructor
  · unfold W.q
    rw [mon_mul_mon fun _ => Or.inl rfl, mon_of_not_reduced, smul_zero]
    intro h'; have := (h' o h).1; simp at this
  · unfold W.p
    rw [mon_mul_mon fun _ => Or.inr rfl, mon_of_not_reduced, smul_zero]
    intro h'; have := (h' o h).2; simp at this

theorem W.qq (o o' : O) : W.q V o * W.q V o' = sgn V o o' • (W.q V o' * W.q V o) := by
  by_cases h : o = o'
  · subst h
    by_cases ho : V.odd o
    · rw [(W.sq_odd o ho).1, smul_zero]
    · simp [sgn, ho]
  · unfold W.q
    rw [mon_mul_mon fun _ => Or.inl rfl, mon_mul_mon fun _ => Or.inl rfl, Mon.add_comm', ← χ_inv_single h]
    refine smul_smul_of_mul _ ?_
    simp only [map_zero, inv_zero_left, inv_zero_right, add_zero, χ_add]
    rw [mul_assoc, χ_mul_self, mul_one]

theorem W.pp (o o' : O) : W.p V o * W.p V o' = sgn V o o' • (W.p V o' * W.p V o) := by
  by_cases h : o = o'
  · subst h
    by_cases ho : V.odd o
    · rw [(W.sq_odd o ho).2, smul_zero]
    · simp [sgn, ho]
  · unfold W.p
    rw [mon_mul_mon fun _ => Or.inr rfl, mon_mul_mon fun _ => Or.inr rfl, Mon.add_comm', ← χ_inv_single h]
    refine smul_smul_of_mul _ ?_
    simp only [map_zero, inv_zero_left, inv_zero_right, add_zero, zero_add, χ_add]
    rw [mul_assoc, χ_mul_self, mul_one]

/-- `q^N · p^P` for two letters is the monomial. -/
theorem W.q_mul_p (o o' : O) : W.q V o * W.p V o' = mon V ⟨Finsupp.single o 1, Finsupp.single o' 1, 0, 0⟩ := by
  unfold W.q W.p
  rw [mon_mul_mon fun _ => Or.inl rfl]
  simp only [map_zero, inv_zero_left, inv_zero_right, add_zero, χ_zero, one_smul]
  congr 1
  ext <;> simp

theorem isReduced_ħ : (⟨0, 0, 1, 0⟩ : Mon O).IsReduced V := fun _ _ => by simp

/-- The coefficients of `p_o q_o`. -/
theorem c_pq (o : O) (n : Mon O) : V.c ⟨0, Finsupp.single o 1, 0, 0⟩ ⟨Finsupp.single o 1, 0, 0, 0⟩ n =
    open Classical in if n = ⟨0, 0, 1, 0⟩ then (V.κ o : ℚ) else if n = ⟨Finsupp.single o 1, Finsupp.single o 1, 0, 0⟩ then sgn V o o else 0 := by
  classical
  split_ifs with h1 h2
  · subst h1
    have hL : V.L (⟨0, Finsupp.single o 1, 0, 0⟩ : Mon O).x (⟨Finsupp.single o 1, 0, 0, 0⟩ : Mon O).x (⟨0, 0, 1, 0⟩ : Mon O).x = V.κ o := by
      refine (finprod_eq_single _ o fun o' ho' => ?_).trans ?_
      · simp only [Mon.x_apply, Finsupp.single_eq_of_ne ho']
        exact letterC_zero _ _
      · simp only [Mon.x_apply, Finsupp.single_eq_same]
        exact (letterC_pq _ _ _).trans (if_pos rfl)
    unfold Vars.c
    rw [if_pos (Prod.ext (by simp [Mon.deg]) (by simp [Mon.deg])), hL]
    simp [Vars.sgnExp, inv_par_single_self]
  · subst h2
    have hL : V.L (⟨0, Finsupp.single o 1, 0, 0⟩ : Mon O).x (⟨Finsupp.single o 1, 0, 0, 0⟩ : Mon O).x
        (⟨Finsupp.single o 1, Finsupp.single o 1, 0, 0⟩ : Mon O).x = sgn V o o := by
      refine (finprod_eq_single _ o fun o' ho' => ?_).trans ?_
      · simp only [Mon.x_apply, Finsupp.single_eq_of_ne ho']
        exact letterC_zero _ _
      · simp only [Mon.x_apply, Finsupp.single_eq_same]
        rw [Finsupp.coe_zero, Pi.zero_apply, letterC_pq, if_neg (by simp), if_pos rfl]
        simp [sgn]
    unfold Vars.c
    rw [if_pos (Prod.ext (by simp [Mon.deg]) (by simp [Mon.deg])), hL]
    simp [Vars.sgnExp, inv_par_single_self]
  · by_contra hne
    obtain ⟨Z, e1, e2, e3, e4, e5, e6⟩ := Vars.exists_contraction hne
    simp only [zero_add, add_zero] at e1 e2 e3 e5 e6
    have hZ : Z = Finsupp.single o (Z o) := by
      ext o'
      by_cases h : o = o'
      · subst h; simp
      · have := e3 o'; rw [Finsupp.single_eq_of_ne (Ne.symm h)] at this ⊢; omega
    have hZ1 : Z o ≤ 1 := by simpa using e3 o
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hZ1 with h | h
    · rw [h, Finsupp.single_zero] at hZ
      subst hZ
      exact h2 (Mon.ext (by simpa using e1) (by simpa using e2) (by simpa using e5) e6)
    · rw [h] at hZ
      subst hZ
      exact h1 (Mon.ext (by simpa using e1) (by simpa using e2) (by simpa using e5) e6)

open Classical in
/-- **The relation `[p_γ, q_γ] = κ_γ ħ`** for the graded commutator; `p_γ` and `q_γ'` commute in the graded sense for `γ ≠ γ'`. -/
theorem W.pq (o o' : O) : W.p V o * W.q V o' - sgn V o o' • (W.q V o' * W.p V o) = if o = o' then (V.κ o : ℚ) • W.ħ V else 0 := by
  rw [W.q_mul_p]
  split_ifs with h
  · subst h
    refine W.ext fun n => ?_
    change (W.p V o * W.q V o).1 n - sgn V o o * (mon V _).1 n = V.κ o * (mon V _).1 n
    unfold W.p W.q
    rw [mon_mul_mon_apply, c_pq, mon_apply, mon_apply]
    have hr : (⟨Finsupp.single o 1, Finsupp.single o 1, 0, 0⟩ : Mon O).IsReduced V := fun o' _ => by
      simp only [Finsupp.single_apply]; split_ifs <;> simp
    by_cases h1 : n = ⟨0, 0, 1, 0⟩
    · have h2 : n ≠ ⟨Finsupp.single o 1, Finsupp.single o 1, 0, 0⟩ := by rw [h1]; simp
      rw [if_pos h1, if_neg fun h => h2 h.1, if_pos ⟨h1, isReduced_ħ⟩]; ring
    · rw [if_neg h1, if_neg (c := n = _ ∧ Mon.IsReduced V ⟨0, 0, 1, 0⟩) fun h => h1 h.1]
      by_cases h2 : n = ⟨Finsupp.single o 1, Finsupp.single o 1, 0, 0⟩
      · rw [if_pos h2, if_pos ⟨h2, hr⟩]; ring
      · rw [if_neg h2, if_neg fun h => h2 h.1]; ring
  · unfold W.p W.q
    rw [mon_mul_mon, ← χ_inv_single h, sub_eq_zero]
    · simp only [map_zero, inv_zero_left, inv_zero_right, zero_add]
      congr 2
      ext <;> simp
    · intro a
      simp only [Finsupp.single_apply]
      by_cases h1 : o = a
      · right; rw [if_neg]; rintro rfl; exact h h1
      · left; rw [if_neg h1]

/-- `p_o q_o = ± q_o p_o + κ_o ħ`. -/
theorem W.p_mul_q_self (o : O) : W.p V o * W.q V o = sgn V o o • (W.q V o * W.p V o) + (V.κ o : ℚ) • W.ħ V := by
  classical
  have := W.pq (V := V) o o
  rw [if_pos rfl] at this
  rw [← this]; abel

theorem W.p_mul_q_of_ne {o o' : O} (h : o ≠ o') : W.p V o * W.q V o' = sgn V o o' • (W.q V o' * W.p V o) := by
  classical
  have := W.pq (V := V) o o'
  rwa [if_neg h, sub_eq_zero] at this

/-! ## The central elements -/

/-- The structure constants with a monomial `ħ^g T^A`. -/
theorem c_central (g : ℤ) (A : ℝ) (m n : Mon O) : V.c ⟨0, 0, g, A⟩ m n = V.c m ⟨0, 0, g, A⟩ n := by
  classical
  rw [Vars.c_of_noContr fun _ => Or.inl rfl, Vars.c_of_noContr fun _ => Or.inr rfl, Mon.add_comm']
  simp

/-- The monomials `ħ^g T^A` are central. -/
theorem mon_central (g : ℤ) (A : ℝ) (f : W V) : mon V ⟨0, 0, g, A⟩ * f = f * mon V ⟨0, 0, g, A⟩ := by
  have hr : (⟨0, 0, g, A⟩ : Mon O).IsReduced V := fun _ _ => by simp
  refine W.ext fun n => ?_
  refine (ProductData.basis_mul_apply (D := V.data) hr f n).trans (Eq.trans ?_ (ProductData.mul_basis_apply (D := V.data) hr f n).symm)
  exact finsum_congr fun m => congrArg (f.1 m * ·) (c_central g A m n)

theorem mon_central_mul (g g' : ℤ) (A A' : ℝ) : mon V ⟨0, 0, g, A⟩ * mon V ⟨0, 0, g', A'⟩ = mon V ⟨0, 0, g + g', A + A'⟩ := by
  rw [mon_mul_mon fun _ => Or.inl rfl]
  simp only [map_zero, inv_zero_left, add_zero, χ_zero, one_smul]
  congr 1

/-- **`ħ` is central.** -/
theorem W.ħ_comm (f : W V) : Commute (W.ħ V) f := mon_central 1 0 f
theorem W.ħinv_comm (f : W V) : Commute (W.ħinv V) f := mon_central (-1) 0 f
/-- **`T^A` is central.** -/
theorem W.T_comm (A : ℝ) (f : W V) : Commute (W.T V A) f := mon_central 0 A f

@[simp] theorem W.T_zero : W.T V 0 = 1 := rfl
theorem W.T_add (A B : ℝ) : W.T V (A + B) = W.T V A * W.T V B := by
  unfold W.T; rw [mon_central_mul, add_zero]
theorem W.ħ_mul_ħinv : W.ħ V * W.ħinv V = 1 := by
  unfold W.ħ W.ħinv; rw [mon_central_mul, one_eq_mon]; congr 1; ext <;> simp
theorem W.ħinv_mul_ħ : W.ħinv V * W.ħ V = 1 := by rw [W.ħinv_comm, W.ħ_mul_ħinv]

/-- The variables are not `0`. -/
theorem W.q_ne_zero (o : O) : W.q V o ≠ 0 := by
  classical
  intro h
  have h1 := congrFun (congrArg Subtype.val h) ⟨Finsupp.single o 1, 0, 0, 0⟩
  unfold W.q at h1
  rw [mon_apply, if_pos ⟨rfl, isReduced_single_q o⟩] at h1
  exact one_ne_zero h1

theorem W.ħ_ne_zero : W.ħ V ≠ 0 := by
  classical
  intro h
  have h1 := congrFun (congrArg Subtype.val h) ⟨0, 0, 1, 0⟩
  unfold W.ħ at h1
  rw [mon_apply, if_pos ⟨rfl, isReduced_ħ⟩] at h1
  exact one_ne_zero h1

/-! ## The monomials as products of the variables -/

/-- `ħ` as a unit. -/
def W.ħu (V : Vars O) : (W V)ˣ := ⟨W.ħ V, W.ħinv V, W.ħ_mul_ħinv, W.ħinv_mul_ħ⟩

theorem mon_ħ_zpow (g : ℤ) : mon V ⟨0, 0, g, 0⟩ = ((W.ħu V ^ g : (W V)ˣ) : W V) := by
  induction g using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [zpow_add_one, Units.val_mul, ← ih]; change _ = _ * W.ħ V; unfold W.ħ; rw [mon_central_mul, add_zero]
  | pred n ih => rw [zpow_sub_one, Units.val_mul, ← ih]; change _ = _ * W.ħinv V; unfold W.ħinv; rw [mon_central_mul, add_zero]; rfl

/-- The exponents of a list of letters. -/
def cnt (l : List O) : O →₀ ℕ := (l.map fun o => Finsupp.single o 1).sum

@[simp] theorem cnt_nil : cnt ([] : List O) = 0 := rfl
@[simp] theorem cnt_cons (o : O) (l : List O) : cnt (o :: l) = Finsupp.single o 1 + cnt l := by simp [cnt]

/-- A list of letters in the fixed order, with repetitions. -/
def Ordered (l : List O) : Prop := l.Pairwise fun a b => ¬ letterLT b a

theorem inv_cnt_eq_zero (a : O) (l : List O) (h : ∀ b ∈ l, ¬ letterLT b a) :
    inv (V.par (Finsupp.single a 1)) (V.par (cnt l)) = 0 := by
  classical
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [cnt_cons, map_add, inv_add_right, ih fun c hc => h c (List.mem_cons_of_mem _ hc), V.par_single, V.par_single, inv_single,
      if_neg (h b List.mem_cons_self), add_zero]

theorem prod_q (l : List O) (h : Ordered l) : (l.map (W.q V)).prod = mon V ⟨cnt l, 0, 0, 0⟩ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h' := List.pairwise_cons.1 h
    rw [List.map_cons, List.prod_cons, ih h'.2]
    unfold W.q
    rw [mon_mul_mon fun _ => Or.inl rfl, cnt_cons]
    simp only [map_zero, inv_zero_left, inv_zero_right, add_zero, inv_cnt_eq_zero a l h'.1, χ_zero, one_smul]
    congr 1
    ext <;> simp

theorem prod_p (l : List O) (h : Ordered l) : (l.map (W.p V)).prod = mon V ⟨0, cnt l, 0, 0⟩ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h' := List.pairwise_cons.1 h
    rw [List.map_cons, List.prod_cons, ih h'.2]
    unfold W.p
    rw [mon_mul_mon fun _ => Or.inr rfl, cnt_cons]
    simp only [map_zero, inv_zero_left, inv_zero_right, add_zero, inv_cnt_eq_zero a l h'.1, χ_zero, one_smul]
    congr 1
    ext <;> simp

/-- **The basis elements are the monomials `q^N p^P ħ^g T^A`**, with the letters of `q^N` and of `p^P` in the fixed order. -/
theorem mon_eq_prod (l l' : List O) (h : Ordered l) (h' : Ordered l') (g : ℤ) (A : ℝ) :
    mon V ⟨cnt l, cnt l', g, A⟩ = (l.map (W.q V)).prod * (l'.map (W.p V)).prod * ((W.ħu V ^ g : (W V)ˣ) : W V) * W.T V A := by
  rw [prod_q l h, prod_p l' h', ← mon_ħ_zpow]
  unfold W.T
  rw [mon_mul_mon fun _ => Or.inl rfl, mul_assoc, mon_central_mul, smul_mul_assoc, mon_mul_mon fun _ => Or.inr rfl]
  simp only [map_zero, inv_zero_left, inv_zero_right, add_zero, χ_zero, one_smul]
  congr 1
  ext <;> simp

/-- Each exponent comes from an ordered list. -/
theorem exists_ordered (N : O →₀ ℕ) : ∃ l : List O, Ordered l ∧ cnt l = N := by
  classical
  let r : O → O → Prop := fun a b => ¬ letterLT b a
  have : Std.Total r := ⟨fun a b => by
    by_contra h
    simp only [r, not_or, not_not] at h
    exact letterLT_asymm h.1 h.2⟩
  have : IsTrans O r := ⟨fun a b c h1 h2 h3 => by
    rcases letterLT_trichotomy a b with h | h | h
    · exact h2 (letterLT_trans h3 h)
    · exact h2 (h ▸ h3)
    · exact h1 h⟩
  have hc : ∀ l : List O, cnt l = Multiset.toFinsupp (l : Multiset O) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => rw [cnt_cons, ih, ← Multiset.cons_coe, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]
  refine ⟨(Finsupp.toMultiset N).toList.insertionSort r, List.pairwise_insertionSort r _, ?_⟩
  rw [hc, Multiset.coe_eq_coe.2 (List.perm_insertionSort r _), Multiset.coe_toList, Finsupp.toMultiset_toFinsupp]

end SFT.Weyl
