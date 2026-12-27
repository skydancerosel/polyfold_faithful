import SFT.Algebra.CompletedAlgebra
import SFT.Algebra.WeylLetter
import Mathlib.Data.Finset.Finsupp
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.LinearCombination

/-!
# The completed Weyl algebra of symplectic field theory

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2. The letters are the good periodic orbits, each with a covering number `κ`, a parity and a period. The variables are `q_γ`, `p_γ` with the parity of `γ`, and `ħ`; here the group ring is replaced by the powers `T^A`, `A ∈ ℝ`, which record the area.

* `Vars O`: the letters; `Mon O`: the monomials `q^N p^P ħ^g T^A`. The products `q^N`, `p^P` are taken in a fixed order of the letters.
* `IsSupp`: the condition on the supports of the series: `g` and `A` are bounded below, and for each `C` only finitely many monomials have `T(P) + g + A ≤ C`; the exponents of odd letters are at most `1`.
* `Vars.c`: the structure constants, a sign times the product of the constants of the letters.
* `Vars.c_assoc`: the associative law of the structure constants. A contraction does not change the parity of a monomial, so it follows from the case of one letter and from the bilinearity of the sign.
* **`W V`** with **`Ring (W V)`** and **`Algebra ℚ (W V)`**; `mul_apply'`: each coefficient of a product is a finite sum.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Finset Function

/-- The letters: covering numbers, parities, periods. -/
structure Vars (O : Type*) where
  κ : O → ℕ
  κ_pos : ∀ o, 0 < κ o
  odd : O → Prop
  T : O → ℝ
  T_pos : ∀ o, 0 < T o
  finite_le : ∀ C, {o | T o ≤ C}.Finite

/-- The monomial `q^N p^P ħ^h T^A`. -/
@[ext] structure Mon (O : Type*) where
  q : O →₀ ℕ
  p : O →₀ ℕ
  h : ℤ
  A : ℝ

variable {O : Type*}

instance : Add (Mon O) := ⟨fun m n => ⟨m.q + n.q, m.p + n.p, m.h + n.h, m.A + n.A⟩⟩
instance : Zero (Mon O) := ⟨⟨0, 0, 0, 0⟩⟩

@[simp] theorem Mon.add_q (m n : Mon O) : (m + n).q = m.q + n.q := rfl
@[simp] theorem Mon.add_p (m n : Mon O) : (m + n).p = m.p + n.p := rfl
@[simp] theorem Mon.add_h (m n : Mon O) : (m + n).h = m.h + n.h := rfl
@[simp] theorem Mon.add_A (m n : Mon O) : (m + n).A = m.A + n.A := rfl
@[simp] theorem Mon.zero_q : (0 : Mon O).q = 0 := rfl
@[simp] theorem Mon.zero_p : (0 : Mon O).p = 0 := rfl
@[simp] theorem Mon.zero_h : (0 : Mon O).h = 0 := rfl
@[simp] theorem Mon.zero_A : (0 : Mon O).A = 0 := rfl

theorem Mon.zero_add' (m : Mon O) : 0 + m = m := by ext <;> simp
theorem Mon.add_zero' (m : Mon O) : m + 0 = m := by ext <;> simp
theorem Mon.add_comm' (m n : Mon O) : m + n = n + m := by
  ext <;> simp [add_comm]

variable (V : Vars O)

/-- The sum of the periods. -/
def Vars.act (a : O →₀ ℕ) : ℝ := a.sum fun o k => k * V.T o

/-- The exponents of the odd letters are at most `1`. -/
def Mon.IsReduced (m : Mon O) : Prop := ∀ o, V.odd o → m.q o ≤ 1 ∧ m.p o ≤ 1

theorem Vars.act_add (a b : O →₀ ℕ) : V.act (a + b) = V.act a + V.act b :=
  Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)

theorem Vars.act_nonneg (a : O →₀ ℕ) : 0 ≤ V.act a :=
  Finset.sum_nonneg fun o _ => mul_nonneg (Nat.cast_nonneg _) (V.T_pos o).le

/-! ## 1. The sign -/

/-- The sign `(-1)^a`. -/
def χ (a : ZMod 2) : ℚ := if a = 0 then 1 else -1

@[simp] theorem χ_zero : χ 0 = 1 := if_pos rfl
@[simp] theorem χ_one : χ 1 = -1 := if_neg (by decide)
theorem χ_add (a b : ZMod 2) : χ (a + b) = χ a * χ b := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) b with rfl | rfl <;> simp [h]
theorem χ_ne_zero (a : ZMod 2) : χ a ≠ 0 := by unfold χ; split_ifs <;> norm_num
theorem χ_mul_self (a : ZMod 2) : χ a * χ a = 1 := by unfold χ; split_ifs <;> norm_num

theorem two_eq_zero' (a : ZMod 2) : a + a = 0 := by revert a; decide

/-- The fixed order of the letters. -/
def letterLT (o o' : O) : Prop := WellOrderingRel o o'

theorem letterLT_irrefl (o : O) : ¬ letterLT o o := irrefl_of WellOrderingRel o
theorem letterLT_asymm {o o' : O} (h : letterLT o o') : ¬ letterLT o' o := asymm_of WellOrderingRel h
theorem letterLT_trichotomy (o o' : O) : letterLT o o' ∨ o = o' ∨ letterLT o' o := trichotomous_of WellOrderingRel o o'
theorem letterLT_trans {o o' o'' : O} (h : letterLT o o') (h' : letterLT o' o'') : letterLT o o'' := trans_of WellOrderingRel h h'

open Classical in
/-- The number of pairs in the opposite order: `∑_{o' < o} a_o b_{o'}`. -/
def inv (a b : O →₀ ZMod 2) : ZMod 2 := a.sum fun o s => b.sum fun o' t => if letterLT o' o then s * t else 0

theorem inv_add_left (a a' b : O →₀ ZMod 2) : inv (a + a') b = inv a b + inv a' b := by
  classical
  refine Finsupp.sum_add_index' (fun o => ?_) fun o s s' => ?_
  · simp [Finsupp.sum]
  · rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun o' _ => by split_ifs <;> ring

theorem inv_add_right (a b b' : O →₀ ZMod 2) : inv a (b + b') = inv a b + inv a b' := by
  classical
  unfold inv
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun o _ => Finsupp.sum_add_index' (by simp) fun o' s s' => ?_
  split_ifs <;> ring

@[simp] theorem inv_zero_left (b : O →₀ ZMod 2) : inv 0 b = 0 := Finsupp.sum_zero_index
@[simp] theorem inv_zero_right (a : O →₀ ZMod 2) : inv a 0 = 0 := by simp [inv]

open Classical in
theorem inv_single (o o' : O) (s t : ZMod 2) :
    inv (Finsupp.single o s) (Finsupp.single o' t) = if letterLT o' o then s * t else 0 := by
  unfold inv
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp
  · simp

open Classical in
/-- The parities of the exponents at the odd letters. -/
def Vars.par : (O →₀ ℕ) →+ (O →₀ ZMod 2) :=
  (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom (ZMod 2))).comp (Finsupp.filterAddHom V.odd)

open Classical in
theorem Vars.par_apply (a : O →₀ ℕ) (o : O) : V.par a o = if V.odd o then (a o : ZMod 2) else 0 := by
  simp only [par, AddMonoidHom.comp_apply, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply]
  change ((Finsupp.filter V.odd a o : ℕ) : ZMod 2) = _
  rw [Finsupp.filter_apply]; split_ifs <;> simp

open Classical in
theorem Vars.par_single (o : O) : V.par (Finsupp.single o 1) = Finsupp.single o (if V.odd o then 1 else 0) := by
  ext o'
  rw [par_apply]
  by_cases h : o = o'
  · subst h; simp
  · simp [h]

/-- The sign exponent of the product of `m`, `m'` for the term `n`: the letters of `m` and `m'` are brought into the order of the letters, and `q` before `p`. -/
def Vars.sgnExp (m m' n : Mon O) : ZMod 2 :=
  inv (V.par m.q + V.par m.p) (V.par m'.q + V.par m'.p) + inv (V.par m.q) (V.par m.p) + inv (V.par m'.q) (V.par m'.p) +
    inv (V.par n.q) (V.par n.p)

/-! ## 2. The product over the letters -/

/-- The exponents at the letters. -/
def Mon.x (m : Mon O) : O →₀ ℕ × ℕ := Finsupp.zipWith Prod.mk rfl m.q m.p

@[simp] theorem Mon.x_apply (m : Mon O) (o : O) : m.x o = (m.q o, m.p o) := Finsupp.zipWith_apply

theorem Mon.x_eq {m n : Mon O} : m.x = n.x ↔ m.q = n.q ∧ m.p = n.p := by
  simp only [Finsupp.ext_iff, x_apply, Prod.mk.injEq, forall_and]

/-- The product of the structure constants of the letters. -/
def Vars.L (x y z : O →₀ ℕ × ℕ) : ℚ := ∏ᶠ o, letterC (V.κ o) (V.odd o) (x o) (y o) (z o)

theorem letterC_zero (κ : ℕ) (odd : Prop) : letterC κ odd 0 0 0 = 1 := by
  rw [letterC_zero_left (fun _ => zero_le), if_pos rfl]

variable {V}

theorem Vars.L_eq_prod {x y z : O →₀ ℕ × ℕ} {S : Finset O} (hx : x.support ⊆ S) (hy : y.support ⊆ S) (hz : z.support ⊆ S) :
    V.L x y z = ∏ o ∈ S, letterC (V.κ o) (V.odd o) (x o) (y o) (z o) := by
  refine finprod_eq_prod_of_mulSupport_subset _ fun o ho => ?_
  by_contra h
  refine ho ?_
  have h' : o ∉ S := h
  simp only
  rw [Finsupp.notMem_support_iff.1 fun h1 => h' (hx h1), Finsupp.notMem_support_iff.1 fun h1 => h' (hy h1),
    Finsupp.notMem_support_iff.1 fun h1 => h' (hz h1), letterC_zero]

theorem Vars.L_ne_zero {x y z : O →₀ ℕ × ℕ} (h : V.L x y z ≠ 0) (o : O) :
    letterC (V.κ o) (V.odd o) (x o) (y o) (z o) ≠ 0 := by
  classical
  rw [V.L_eq_prod (S := insert o (x.support ∪ y.support ∪ z.support)) (by intro a; simp; tauto) (by intro a; simp; tauto)
    (by intro a; simp; tauto)] at h
  exact Finset.prod_ne_zero_iff.1 h o (mem_insert_self _ _)

theorem sum_finsupp_prod (S : Finset O) (t : O → Finset (ℕ × ℕ)) (f : O → ℕ × ℕ → ℚ) :
    ∑ z ∈ S.finsupp t, ∏ o ∈ S, f o (z o) = ∏ o ∈ S, ∑ i ∈ t o, f o i := by
  classical
  rw [Finset.prod_sum, Finset.finsupp, Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.prod_attach S]
  refine Finset.prod_congr rfl fun o _ => ?_
  simp [Finsupp.indicator_apply]

/-- **The associative law for the products over the letters.** -/
theorem Vars.L_assoc (x y w u : O →₀ ℕ × ℕ) :
    ∑ᶠ z, V.L x y z * V.L z w u = ∑ᶠ z, V.L y w z * V.L x z u := by
  classical
  set S := x.support ∪ y.support ∪ w.support ∪ u.support with hS
  have hx : x.support ⊆ S := by intro a; simp [hS]; tauto
  have hy : y.support ⊆ S := by intro a; simp [hS]; tauto
  have hw : w.support ⊆ S := by intro a; simp [hS]; tauto
  have hu : u.support ⊆ S := by intro a; simp only [hS, mem_union]; tauto
  have key : ∀ {a b z : O →₀ ℕ × ℕ}, a.support ⊆ S → b.support ⊆ S → V.L a b z ≠ 0 → z ∈ S.finsupp fun o => Iic (a o + b o) := by
    intro a b z ha hb h
    have h1 := fun o => (letterC_isContr (L_ne_zero h o)).le
    refine mem_finsupp_iff.2 ⟨fun o ho => ?_, fun o _ => mem_Iic.2 (h1 o)⟩
    by_contra ho'
    have h2 := h1 o
    rw [Finsupp.notMem_support_iff.1 fun h => ho' (ha h), Finsupp.notMem_support_iff.1 fun h => ho' (hb h), add_zero] at h2
    exact (Finsupp.mem_support_iff.1 ho) (le_antisymm h2 zero_le)
  rw [finsum_eq_sum_of_support_subset _ (s := S.finsupp fun o => Iic (x o + y o)) fun z hz => key hx hy (left_ne_zero_of_mul hz),
    finsum_eq_sum_of_support_subset _ (s := S.finsupp fun o => Iic (y o + w o)) fun z hz => key hy hw (left_ne_zero_of_mul hz)]
  calc _ = ∑ z ∈ S.finsupp fun o => Iic (x o + y o), ∏ o ∈ S, letterC (V.κ o) (V.odd o) (x o) (y o) (z o) * letterC (V.κ o) (V.odd o) (z o) (w o) (u o) :=
        Finset.sum_congr rfl fun z hz => by
          have hz' := (mem_finsupp_iff.1 hz).1
          rw [L_eq_prod hx hy hz', L_eq_prod hz' hw hu, ← Finset.prod_mul_distrib]
    _ = ∏ o ∈ S, ∑ i ∈ Iic (x o + y o), letterC (V.κ o) (V.odd o) (x o) (y o) i * letterC (V.κ o) (V.odd o) i (w o) (u o) :=
        sum_finsupp_prod S _ fun o i => letterC (V.κ o) (V.odd o) (x o) (y o) i * letterC (V.κ o) (V.odd o) i (w o) (u o)
    _ = ∏ o ∈ S, ∑ i ∈ Iic (y o + w o), letterC (V.κ o) (V.odd o) (y o) (w o) i * letterC (V.κ o) (V.odd o) (x o) i (u o) :=
        Finset.prod_congr rfl fun o _ => letterC_assoc _ _ _ _ _ _
    _ = ∑ z ∈ S.finsupp fun o => Iic (y o + w o), ∏ o ∈ S, letterC (V.κ o) (V.odd o) (y o) (w o) (z o) * letterC (V.κ o) (V.odd o) (x o) (z o) (u o) :=
        (sum_finsupp_prod S _ fun o i => letterC (V.κ o) (V.odd o) (y o) (w o) i * letterC (V.κ o) (V.odd o) (x o) i (u o)).symm
    _ = _ := Finset.sum_congr rfl fun z hz => by
          have hz' := (mem_finsupp_iff.1 hz).1
          rw [L_eq_prod hy hw hz', L_eq_prod hx hz' hu, ← Finset.prod_mul_distrib]

/-! ## 3. The structure constants -/

variable (V)

/-- `h + |P|`, `A`: they are additive for each term of a product, since a contraction replaces one `p` by one `ħ`. -/
def Mon.deg (m : Mon O) : ℤ × ℝ := (m.h + m.p.degree, m.A)

/-- A monomial is given by the exponents at the letters and by `Mon.deg`. -/
def Mon.equiv : (O →₀ ℕ × ℕ) × (ℤ × ℝ) ≃ Mon O where
  toFun t := ⟨t.1.mapRange Prod.fst rfl, t.1.mapRange Prod.snd rfl, t.2.1 - (t.1.mapRange Prod.snd rfl).degree, t.2.2⟩
  invFun m := (m.x, m.deg)
  left_inv t := by
    refine Prod.ext (Finsupp.ext fun o => ?_) (Prod.ext ?_ rfl)
    · simp
    · simp [Mon.deg]
  right_inv m := by
    have h1 : m.x.mapRange Prod.fst rfl = m.q := by ext o; simp
    have h2 : m.x.mapRange Prod.snd rfl = m.p := by ext o; simp
    simp only [h1, h2]
    ext <;> simp [Mon.deg]

@[simp] theorem Mon.x_equiv (t : (O →₀ ℕ × ℕ) × (ℤ × ℝ)) : (Mon.equiv t).x = t.1 := congrArg Prod.fst (Mon.equiv.symm_apply_apply t)
@[simp] theorem Mon.deg_equiv (t : (O →₀ ℕ × ℕ) × (ℤ × ℝ)) : (Mon.equiv t).deg = t.2 := congrArg Prod.snd (Mon.equiv.symm_apply_apply t)

theorem Mon.ext' {m n : Mon O} (h : m.x = n.x) (h' : m.deg = n.deg) : m = n := Mon.equiv.symm.injective (Prod.ext h h')

theorem Mon.deg_add (m n : Mon O) : (m + n).deg = m.deg + n.deg := by
  refine Prod.ext ?_ rfl
  simp only [deg, add_h, add_p, map_add, Prod.fst_add]; push_cast; ring

open Classical in
/-- **The structure constants**: the coefficient of the monomial `n` in the product `m m'`. -/
def Vars.c (m m' n : Mon O) : ℚ := if n.deg = m.deg + m'.deg then χ (V.sgnExp m m' n) * V.L m.x m'.x n.x else 0

variable {V}

theorem Vars.c_ne_zero {m m' n : Mon O} (h : V.c m m' n ≠ 0) : n.deg = m.deg + m'.deg ∧ V.L m.x m'.x n.x ≠ 0 := by
  unfold c at h
  split_ifs at h with h1
  · exact ⟨h1, right_ne_zero_of_mul h⟩
  · exact absurd rfl h

/-- A contraction does not change the parities. -/
theorem Vars.par_of_L {m m' n : Mon O} (h : V.L m.x m'.x n.x ≠ 0) :
    V.par n.q + V.par n.p = (V.par m.q + V.par m.p) + (V.par m'.q + V.par m'.p) := by
  classical
  ext o
  have h1 := letterC_isContr (L_ne_zero h o)
  simp only [Finsupp.add_apply, par_apply]
  split_ifs
  · simp only [Mon.x_apply, IsContr, contr] at h1
    have h2 : n.q o + n.p o + 2 * (m.p o + m'.p o - n.p o) = m.q o + m.p o + (m'.q o + m'.p o) := by omega
    have h3 := congrArg (Nat.cast : ℕ → ZMod 2) h2
    push_cast at h3
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero] at h3
    exact h3
  · simp

theorem finsum_deg (s : ℤ × ℝ) (G : (O →₀ ℕ × ℕ) → ℚ) [∀ m : Mon O, Decidable (m.deg = s)] :
    ∑ᶠ m : Mon O, (if m.deg = s then G m.x else 0) = ∑ᶠ z, G z := by
  have hi : Injective fun z : O →₀ ℕ × ℕ => Mon.equiv (z, s) := fun a b h => congrArg Prod.fst (Mon.equiv.injective h)
  rw [ProductData.finsum_eq_mem_of_support (s := Set.range fun z : O →₀ ℕ × ℕ => Mon.equiv (z, s)), finsum_mem_range hi]
  · exact finsum_congr fun z => by simp
  · intro m hm
    by_cases h : m.deg = s
    · exact ⟨m.x, Mon.ext' (by simp) (by simp [h])⟩
    · exact absurd (if_neg h) hm

/-- **The associative law of the structure constants.** -/
theorem Vars.c_assoc (i j k n : Mon O) : ∑ᶠ m, V.c i j m * V.c m k n = ∑ᶠ m, V.c j k m * V.c i m n := by
  classical
  let a : Mon O → O →₀ ZMod 2 := fun m => V.par m.q + V.par m.p
  let v : Mon O → ZMod 2 := fun m => inv (V.par m.q) (V.par m.p)
  let τ : ZMod 2 := inv (a i) (a j) + inv (a i) (a k) + inv (a j) (a k) + v i + v j + v k + v n
  have hs : ∀ m m' n, V.sgnExp m m' n = inv (a m) (a m') + v m + v m' + v n := fun _ _ _ => rfl
  have eL : ∀ m, V.c i j m * V.c m k n = if m.deg = i.deg + j.deg then
      (if n.deg = i.deg + j.deg + k.deg then χ τ * (V.L i.x j.x m.x * V.L m.x k.x n.x) else 0) else 0 := by
    intro m
    unfold c
    by_cases h1 : m.deg = i.deg + j.deg
    · rw [if_pos h1, if_pos h1, h1]
      by_cases h2 : n.deg = i.deg + j.deg + k.deg
      · rw [if_pos h2, if_pos h2]
        by_cases h3 : V.L i.x j.x m.x = 0
        · simp [h3]
        · have h4 : a m = a i + a j := par_of_L h3
          have h5 : τ = V.sgnExp i j m + V.sgnExp m k n := by
            rw [hs, hs, h4, inv_add_left (a i)]
            linear_combination -(two_eq_zero' (v m))
          rw [h5, χ_add]; ring
      · rw [if_neg h2, if_neg h2, mul_zero]
    · rw [if_neg h1, if_neg h1, zero_mul]
  have eR : ∀ m, V.c j k m * V.c i m n = if m.deg = j.deg + k.deg then
      (if n.deg = i.deg + j.deg + k.deg then χ τ * (V.L j.x k.x m.x * V.L i.x m.x n.x) else 0) else 0 := by
    intro m
    unfold c
    by_cases h1 : m.deg = j.deg + k.deg
    · rw [if_pos h1, if_pos h1, h1, ← add_assoc]
      by_cases h2 : n.deg = i.deg + j.deg + k.deg
      · rw [if_pos h2, if_pos h2]
        by_cases h3 : V.L j.x k.x m.x = 0
        · simp [h3]
        · have h4 : a m = a j + a k := par_of_L h3
          have h5 : τ = V.sgnExp j k m + V.sgnExp i m n := by
            rw [hs, hs, h4, inv_add_right (a i)]
            linear_combination -(two_eq_zero' (v m))
          rw [h5, χ_add]; ring
      · rw [if_neg h2, if_neg h2, mul_zero]
    · rw [if_neg h1, if_neg h1, zero_mul]
  simp only [eL, eR]
  rw [finsum_deg (i.deg + j.deg) fun z => if n.deg = i.deg + j.deg + k.deg then χ τ * (V.L i.x j.x z * V.L z k.x n.x) else 0,
    finsum_deg (j.deg + k.deg) fun z => if n.deg = i.deg + j.deg + k.deg then χ τ * (V.L j.x k.x z * V.L i.x z n.x) else 0]
  by_cases h2 : n.deg = i.deg + j.deg + k.deg
  · simp only [if_pos h2, ← smul_eq_mul (χ τ)]
    rw [← smul_finsum, ← smul_finsum, L_assoc]
  · simp only [if_neg h2]

/-- A term of a product comes from a contraction `Z`. -/
theorem Vars.exists_contraction {m m' n : Mon O} (h : V.c m m' n ≠ 0) : ∃ Z : O →₀ ℕ,
    n.q + Z = m.q + m'.q ∧ n.p + Z = m.p + m'.p ∧ Z ≤ m.p ∧ Z ≤ m'.q ∧ n.h = m.h + m'.h + Z.degree ∧ n.A = m.A + m'.A := by
  obtain ⟨h1, h2⟩ := c_ne_zero h
  have h3 := fun o => letterC_isContr (L_ne_zero h2 o)
  have h4 := fun o => letterC_contr_le (L_ne_zero h2 o)
  simp only [Mon.x_apply, IsContr, contr] at h3 h4
  have h5 : n.p + (m.p + m'.p - n.p) = m.p + m'.p := by
    ext o; have := h3 o; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
  refine ⟨m.p + m'.p - n.p, ?_, h5, fun o => ?_, fun o => ?_, ?_, congrArg Prod.snd h1⟩
  · ext o; have := h3 o; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
  · have := h4 o; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
  · have := h4 o; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
  · have h6 := congrArg Prod.fst h1
    have h7 := congrArg (fun a : O →₀ ℕ => (a.degree : ℤ)) h5
    simp only [map_add, Nat.cast_add, Mon.deg, Prod.fst_add] at h6 h7
    linarith

theorem Vars.reduced_of_c {m m' n : Mon O} (h : V.c m m' n ≠ 0) : m.IsReduced V ∧ m'.IsReduced V ∧ n.IsReduced V := by
  have h2 := fun o ho => letterC_reduced ho (L_ne_zero (c_ne_zero h).2 o)
  simp only [Mon.x_apply, Prod.mk_le_mk] at h2
  exact ⟨fun o ho => (h2 o ho).1, fun o ho => (h2 o ho).2.1, fun o ho => (h2 o ho).2.2⟩

theorem Vars.c_finite (m m' : Mon O) : {n | V.c m m' n ≠ 0}.Finite := by
  classical
  refine ((Set.finite_Icc 0 m.p).image fun Z => (⟨m.q + m'.q - Z, m.p + m'.p - Z, m.h + m'.h + Z.degree, m.A + m'.A⟩ : Mon O)).subset ?_
  intro n hn
  obtain ⟨Z, h1, h2, h3, -, h5, h6⟩ := exists_contraction hn
  refine ⟨Z, ⟨zero_le, h3⟩, ?_⟩
  ext1
  · simp only [← h1, add_tsub_cancel_right]
  · simp only [← h2, add_tsub_cancel_right]
  · exact h5.symm
  · exact h6.symm

/-- The product without contractions. -/
theorem Vars.c_of_noContr {m m' : Mon O} (h : ∀ o, m.p o = 0 ∨ m'.q o = 0) (n : Mon O) :
    V.c m m' n = open Classical in if n = m + m' ∧ (m + m').IsReduced V then
      χ (inv (V.par m.q) (V.par m'.q) + inv (V.par m.p) (V.par m'.p) + inv (V.par m.p) (V.par m'.q) + inv (V.par m'.q) (V.par m.p)) else 0 := by
  classical
  split_ifs with hn
  · obtain ⟨rfl, hr⟩ := hn
    have h1 : V.L m.x m'.x (m + m').x = 1 := by
      refine finprod_eq_one_of_forall_eq_one fun o => ?_
      rw [letterC_of_noContr (by simpa using h o), if_pos]
      · simp
      · intro ho; simpa [Prod.le_def] using hr o ho
    unfold c
    rw [if_pos (Mon.deg_add m m'), h1, mul_one]
    congr 1
    simp only [sgnExp, Mon.add_q, Mon.add_p, map_add, inv_add_left, inv_add_right]
    linear_combination two_eq_zero' (inv (V.par m.q) (V.par m.p)) + two_eq_zero' (inv (V.par m'.q) (V.par m'.p)) + two_eq_zero' (inv (V.par m.q) (V.par m'.p))
  · by_contra hne
    apply hn
    obtain ⟨Z, h1, h2, h3, h4, h5, h6⟩ := exists_contraction hne
    have hZ : Z = 0 := by
      ext o
      have := h3 o; have := h4 o
      rcases h o with h | h <;> simp only [Finsupp.coe_zero, Pi.zero_apply] <;> omega
    subst hZ
    have h7 : n = m + m' := Mon.ext (by simpa using h1) (by simpa using h2) (by simpa using h5) h6
    exact ⟨h7, h7 ▸ (reduced_of_c hne).2.2⟩

/-! ## 4. The admissible supports -/

variable (V)

/-- The value `T(P) + h + A` of a monomial. -/
def Vars.val (m : Mon O) : ℝ := V.act m.p + m.h + m.A

/-- The admissible sets of monomials. -/
def Vars.Adm (s : Set (Mon O)) : Prop :=
  (∀ m ∈ s, m.IsReduced V) ∧ (∃ c : ℝ, ∀ m ∈ s, c ≤ m.h ∧ c ≤ m.A) ∧ ∀ C : ℝ, {m | m ∈ s ∧ V.val m ≤ C}.Finite

/-- **The condition on the support of a series.** -/
def IsSupp (f : Mon O → ℚ) : Prop :=
  (∀ m, f m ≠ 0 → m.IsReduced V) ∧ (∃ c : ℝ, ∀ m, f m ≠ 0 → c ≤ m.h ∧ c ≤ m.A) ∧ ∀ C : ℝ, {m | f m ≠ 0 ∧ V.act m.p + m.h + m.A ≤ C}.Finite

variable {V}

/-- The main finiteness: below a given value only finitely many pairs of monomials contribute to a product. -/
theorem Vars.pairs_finite {s t : Set (Mon O)} (hs : V.Adm s) (ht : V.Adm t) (C : ℝ) :
    {p : Mon O × Mon O | p.1 ∈ s ∧ p.2 ∈ t ∧ ∃ n, V.c p.1 p.2 n ≠ 0 ∧ V.val n ≤ C}.Finite := by
  obtain ⟨-, ⟨a, ha⟩, hs⟩ := hs
  obtain ⟨-, ⟨b, hb⟩, ht⟩ := ht
  refine ((ht (C - 2 * a)).biUnion fun m' _ => (hs (C + V.act m'.q - 2 * b)).prod (Set.finite_singleton m')).subset ?_
  rintro ⟨m, m'⟩ ⟨h1, h2, n, h3, h4⟩
  obtain ⟨Z, -, e2, e3, e4, e5, e6⟩ := exists_contraction h3
  have f1 := congrArg V.act e2
  rw [V.act_add, V.act_add] at f1
  have f2 : V.act Z ≤ V.act m.p := by
    rw [← add_tsub_cancel_of_le e3, V.act_add]; linarith [V.act_nonneg (m.p - Z)]
  have f3 : V.act Z ≤ V.act m'.q := by
    rw [← add_tsub_cancel_of_le e4, V.act_add]; linarith [V.act_nonneg (m'.q - Z)]
  have f4 : (n.h : ℝ) = m.h + m'.h + Z.degree := by exact_mod_cast e5
  have f5 : (0 : ℝ) ≤ Z.degree := Nat.cast_nonneg _
  obtain ⟨g1, g2⟩ := ha m h1
  obtain ⟨g3, g4⟩ := hb m' h2
  have f6 := V.act_nonneg m'.p
  unfold val at h4
  refine Set.mem_biUnion (x := m') ⟨h2, ?_⟩ ⟨⟨h1, ?_⟩, rfl⟩
  · unfold val; linarith
  · unfold val; simp only; linarith

variable (V)

/-- **The data of the completed Weyl algebra.** -/
def Vars.data : ProductData (Mon O) where
  c := V.c
  one := 0
  red := {m | m.IsReduced V}
  Adm := V.Adm
  adm_empty := ⟨by simp, ⟨0, by simp⟩, by simp⟩
  adm_mono h ht := ⟨fun m hm => ht.1 m (h hm), ht.2.1.imp fun c hc m hm => hc m (h hm), fun C => (ht.2.2 C).subset fun m hm => ⟨h hm.1, hm.2⟩⟩
  adm_union := by
    rintro s t ⟨h1, ⟨a, ha⟩, h3⟩ ⟨k1, ⟨b, hb⟩, k3⟩
    refine ⟨fun m hm => hm.elim (h1 m) (k1 m), ⟨min a b, fun m hm => ?_⟩, fun C => ((h3 C).union (k3 C)).subset ?_⟩
    · rcases hm with hm | hm
      · exact ⟨(min_le_left _ _).trans (ha m hm).1, (min_le_left _ _).trans (ha m hm).2⟩
      · exact ⟨(min_le_right _ _).trans (hb m hm).1, (min_le_right _ _).trans (hb m hm).2⟩
    · rintro m ⟨hm | hm, h⟩
      · exact Or.inl ⟨hm, h⟩
      · exact Or.inr ⟨hm, h⟩
  adm_singleton {m} hm := by
    refine ⟨fun _ h => h ▸ hm, ⟨min m.h m.A, ?_⟩, fun C => (Set.finite_singleton m).subset fun _ h => h.1⟩
    rintro _ rfl
    exact ⟨min_le_left _ _, min_le_right _ _⟩
  one_mem := fun _ _ => by simp
  adm_red h := h.1
  row_finite := Vars.c_finite
  pair_finite hs ht n := (Vars.pairs_finite hs ht (V.val n)).subset fun _ hp => ⟨hp.1, hp.2.1, n, hp.2.2, le_rfl⟩
  adm_mul := by
    intro s t hs ht
    refine ⟨?_, ?_, fun C => ?_⟩
    · rintro n ⟨m, -, m', -, h⟩
      exact (Vars.reduced_of_c h).2.2
    · obtain ⟨-, ⟨a, ha⟩, -⟩ := hs
      obtain ⟨-, ⟨b, hb⟩, -⟩ := ht
      refine ⟨a + b, ?_⟩
      rintro n ⟨m, hm, m', hm', h⟩
      obtain ⟨Z, -, -, -, -, e5, e6⟩ := Vars.exists_contraction h
      have f4 : (n.h : ℝ) = m.h + m'.h + Z.degree := by exact_mod_cast e5
      have f5 : (0 : ℝ) ≤ Z.degree := Nat.cast_nonneg _
      obtain ⟨g1, g2⟩ := ha m hm
      obtain ⟨g3, g4⟩ := hb m' hm'
      constructor <;> linarith
    · refine ((Vars.pairs_finite hs ht C).biUnion fun p _ => Vars.c_finite (V := V) p.1 p.2).subset ?_
      rintro n ⟨⟨m, hm, m', hm', h⟩, hC⟩
      exact Set.mem_biUnion (x := (m, m')) ⟨hm, hm', n, h, hC⟩ h
  assoc := Vars.c_assoc
  one_c m hm n := by
    rw [Vars.c_of_noContr (fun o => Or.inl rfl)]
    rw [Mon.zero_add']
    have hm' : m.IsReduced V := hm
    by_cases h : n = m
    · rw [if_pos ⟨h, hm'⟩, if_pos h]; simp
    · rw [if_neg fun h' => h h'.1, if_neg h]
  c_one m hm n := by
    rw [Vars.c_of_noContr (fun o => Or.inr rfl)]
    rw [Mon.add_zero']
    have hm' : m.IsReduced V := hm
    by_cases h : n = m
    · rw [if_pos ⟨h, hm'⟩, if_pos h]; simp
    · rw [if_neg fun h' => h h'.1, if_neg h]

/-- **The completed Weyl algebra** of the letters `V`: the series of the monomials `q^N p^P ħ^h T^A` with the condition `IsSupp`. -/
def W : Submodule ℚ (Mon O → ℚ) := V.data.completion

theorem mem_W {f : Mon O → ℚ} : f ∈ W V ↔ IsSupp V f := Iff.rfl

/-- **The completed Weyl algebra is a ring.** -/
instance : Ring (W V) := inferInstanceAs (Ring V.data.completion)
instance : Algebra ℚ (W V) := inferInstanceAs (Algebra ℚ V.data.completion)

end SFT.Weyl
