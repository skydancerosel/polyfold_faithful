import SFT.Invariance.Scalars

/-!
# The powers of `ħ` in the Weyl algebra, and the graded commutator

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2. The Weyl algebra there contains the powers `ħ^g`, `g ≥ 0`, and the Hamiltonian is `ħ⁻¹` times an element of it. In the algebra `W V` of `SFT/Algebra/WeylAlgebra.lean`, in which the Hamiltonian lies, the variable `ħ` is invertible. This file has the subspaces of `W V` which are given by the powers of `ħ`.

* `W.hGe V k`: the series with the powers `ħ^h`, `h ≥ k`, only. `W.hGe_mul`: the product of series in `hGe j` and `hGe k` lies in `hGe (j + k)`.
* **`Vars.c_swap`**: the part without contractions of the product of two monomials is graded-commutative.
* `gcomm π f g`: the graded commutator. **`W.gcomm_mem`**: for series in `hGe j` and `hGe k` it lies in `hGe (j + k + 1)`.
* **`WPos V`**: the subalgebra `W₊` of the series with the powers `ħ^g`, `g ≥ 0`, only. It contains `q`, `p`, `ħ` and the powers `T^A`, but not `ħ⁻¹`. **`W.ħinv_gcomm_mem`**: `ħ⁻¹ [f, g]` lies in `W₊` for `f`, `g` in `W₊`.
* **`Pieces.H_mem_hGe`**: the generating series of pieces of genus `g ≥ 0` lies in `ħ⁻¹ W₊`. `W.D_mem_WPos`: the graded commutator with an odd element of `ħ⁻¹ W₊` maps `W₊` to itself.
* `WHatPos V K` and `WHat.ħinv_gcomm_mem`: the same in the second completion `WHat V K` of `SFT/Invariance/CompletedHat.lean`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function
open scoped NNReal

variable {O : Type*} {V : Vars O}

/-! ## 1. The subspaces -/

variable (V) in
/-- **The series with the powers `ħ^h`, `h ≥ k`, only.** -/
def W.hGe (k : ℤ) : Submodule ℚ (W V) where
  carrier := {f | ∀ m, f.1 m ≠ 0 → k ≤ m.h}
  add_mem' {f g} hf hg m hm := by
    by_contra h
    exact hm ((congrArg₂ (· + ·) (not_not.1 (mt (hf m) h)) (not_not.1 (mt (hg m) h))).trans (add_zero _))
  zero_mem' _ hm := absurd rfl hm
  smul_mem' a f hf m hm := hf m (right_ne_zero_of_mul (a := a) hm)

theorem W.mem_hGe {k : ℤ} {f : W V} : f ∈ W.hGe V k ↔ ∀ m, f.1 m ≠ 0 → k ≤ m.h := Iff.rfl

theorem W.hGe_anti {j k : ℤ} (h : j ≤ k) : W.hGe V k ≤ W.hGe V j := fun _ hf m hm => h.trans (hf m hm)

theorem mon_mem_hGe {m : Mon O} {k : ℤ} (h : k ≤ m.h) : mon V m ∈ W.hGe V k := fun n hn => by
  classical
  rw [mon_apply] at hn
  exact (ite_ne_right_iff.1 hn).1.1 ▸ h

/-- **The powers of `ħ` in a product.** -/
theorem W.hGe_mul {j k : ℤ} {f g : W V} (hf : f ∈ W.hGe V j) (hg : g ∈ W.hGe V k) : f * g ∈ W.hGe V (j + k) := fun n hn => by
  obtain ⟨m, hm, m', hm', hc⟩ := ProductData.support_mulFun_subset (D := V.data) f.1 g.1 hn
  obtain ⟨Z, -, -, -, -, h, -⟩ := Vars.exists_contraction hc
  have h1 := hf m hm
  have h2 := hg m' hm'
  have h3 : (0 : ℤ) ≤ Z.degree := Int.natCast_nonneg _
  omega

theorem W.grade_mem_hGe {k : ℤ} {f : W V} (hf : f ∈ W.hGe V k) : W.grade f ∈ W.hGe V k := fun m hm => hf m (right_ne_zero_of_mul (a := χ (V.mpar m)) hm)

/-! ## 2. The part without contractions -/

theorem W.grade_mon (m : Mon O) : W.grade (mon V m) = χ (V.mpar m) • mon V m := by
  classical
  refine W.ext fun n => ?_
  change χ (V.mpar n) * (mon V m).1 n = χ (V.mpar m) * (mon V m).1 n
  rw [mon_apply]
  split_ifs with h
  · rw [h.1]
  · rw [mul_zero, mul_zero]

/-- The variables `q_o` (for `false`) and `p_o` (for `true`). -/
private def var (V : Vars O) (x : Bool × O) : W V := if x.1 then W.p V x.2 else W.q V x.2

private theorem var_mem (x : Bool × O) : var V x ∈ W.hGe V 0 := by
  unfold var; split_ifs <;> exact mon_mem_hGe le_rfl

private theorem word_mem (l : List (Bool × O)) : (l.map (var V)).prod ∈ W.hGe V 0 := by
  induction l with
  | nil => exact mon_mem_hGe le_rfl
  | cons x l ih => rw [List.map_cons, List.prod_cons]; exact W.hGe_mul (var_mem x) ih

private theorem sgn_eq (o o' : O) : sgn V o o' = χ (V.π o * V.π o') := by
  unfold sgn Vars.π; by_cases h : V.odd o <;> by_cases h' : V.odd o' <;> simp [h, h']

/-- Two variables commute up to `ħ`. -/
private theorem var_var (x y : Bool × O) : var V x * var V y - χ (V.π x.2 * V.π y.2) • (var V y * var V x) ∈ W.hGe V 1 := by
  classical
  have hp : ∀ o o' : O, (if o = o' then (V.κ o : ℚ) • W.ħ V else 0) ∈ W.hGe V 1 := fun o o' => by
    split_ifs
    · exact (W.hGe V 1).smul_mem _ (mon_mem_hGe le_rfl)
    · exact zero_mem _
  obtain ⟨_ | _, o⟩ := x <;> obtain ⟨_ | _, o'⟩ := y <;> simp only [var, if_true, Bool.false_eq_true, if_false, ← sgn_eq]
  · rw [W.qq, sub_self]; exact zero_mem _
  · have h := (W.hGe V 1).smul_mem (-sgn V o o') (hp o' o)
    rw [← W.pq o' o, sgn_comm V o' o, smul_sub, smul_smul, neg_mul, sgn_mul_self, neg_smul, neg_smul, one_smul, sub_neg_eq_add, neg_add_eq_sub] at h
    exact h
  · rw [W.pq]; exact hp o o'
  · rw [W.pp, sub_self]; exact zero_mem _

private theorem wpar_cons' (x : Bool × O) (l : List (Bool × O)) : ((x :: l).map fun y => V.π y.2).sum = V.π x.2 + (l.map fun y => V.π y.2).sum := by simp

private theorem var_word (x : Bool × O) (l : List (Bool × O)) :
    var V x * (l.map (var V)).prod - χ (V.π x.2 * (l.map fun y => V.π y.2).sum) • ((l.map (var V)).prod * var V x) ∈ W.hGe V 1 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.prod_cons, wpar_cons', mul_add, χ_add]
    set w := (l.map (var V)).prod
    have h1 := W.hGe_mul (var_var (V := V) x y) (word_mem (V := V) l)
    have h2 := (W.hGe V 1).smul_mem (χ (V.π x.2 * V.π y.2)) (W.hGe_mul (var_mem (V := V) y) ih)
    rw [add_zero] at h1
    convert (W.hGe V 1).add_mem h1 h2 using 1
    simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    abel

private theorem word_word (l l' : List (Bool × O)) :
    (l.map (var V)).prod * (l'.map (var V)).prod - χ ((l.map fun y => V.π y.2).sum * (l'.map fun y => V.π y.2).sum) • ((l'.map (var V)).prod * (l.map (var V)).prod) ∈ W.hGe V 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, wpar_cons', add_mul, χ_add]
    set w := (l.map (var V)).prod
    set w' := (l'.map (var V)).prod
    have h1 := W.hGe_mul (var_mem (V := V) x) ih
    have h2 := (W.hGe V 1).smul_mem (χ ((l.map fun y => V.π y.2).sum * (l'.map fun y => V.π y.2).sum)) (W.hGe_mul (var_word (V := V) x l') (word_mem (V := V) l))
    convert (W.hGe V 1).add_mem h1 h2 using 1
    simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    rw [mul_comm (χ ((l.map fun y => V.π y.2).sum * _))]
    abel

/-- A monomial is a word in the variables times a power of `ħ` and of `T`. -/
private theorem exists_word (m : Mon O) : ∃ l : List (Bool × O), mon V m = (l.map (var V)).prod * mon V ⟨0, 0, m.h, m.A⟩ ∧ (l.map fun y => V.π y.2).sum = V.mpar m := by
  obtain ⟨a, ha, ha'⟩ := exists_ordered m.q
  obtain ⟨b, hb, hb'⟩ := exists_ordered m.p
  refine ⟨a.map (Prod.mk false) ++ b.map (Prod.mk true), ?_, ?_⟩
  · have h := mon_eq_prod (V := V) a b ha hb m.h m.A
    rw [ha', hb', ← mon_ħ_zpow, mul_assoc] at h
    unfold W.T at h
    rw [mon_central_mul, add_zero, zero_add] at h
    refine h.trans ?_
    rw [List.map_append, List.prod_append, List.map_map, List.map_map]
    rfl
  · have h := mpar_cnt (V := V) a b m.h m.A
    rw [ha', hb'] at h
    rw [show m = ⟨m.q, m.p, m.h, m.A⟩ from rfl, h, List.map_append, List.sum_append, List.map_map, List.map_map]
    rfl

/-- The graded commutator of two monomials. -/
theorem mon_mul_mon_sub_mem (m m' : Mon O) : mon V m * mon V m' - χ (V.mpar m * V.mpar m') • (mon V m' * mon V m) ∈ W.hGe V (m.h + m'.h + 1) := by
  obtain ⟨l, h1, h2⟩ := exists_word (V := V) m
  obtain ⟨l', h1', h2'⟩ := exists_word (V := V) m'
  have h3 : (⟨0, 0, m.h, m.A⟩ : Mon O).h + (⟨0, 0, m'.h, m'.A⟩ : Mon O).h + 1 = m.h + m'.h + 1 := rfl
  have h := W.hGe_mul (word_word (V := V) l l') (W.hGe_mul (mon_mem_hGe (V := V) (m := ⟨0, 0, m.h, m.A⟩) le_rfl) (mon_mem_hGe (V := V) (m := ⟨0, 0, m'.h, m'.A⟩) le_rfl))
  rw [h2, h2'] at h
  rw [h1, h1']
  have c := mon_central (V := V) m.h m.A
  have c' := mon_central (V := V) m'.h m'.A
  generalize (l.map (var V)).prod = w at h ⊢
  generalize (l'.map (var V)).prod = w' at h ⊢
  generalize mon V ⟨0, 0, m.h, m.A⟩ = z at h c ⊢
  generalize mon V ⟨0, 0, m'.h, m'.A⟩ = z' at h c' ⊢
  convert h using 1
  · exact congrArg (W.hGe V) (add_comm _ _)
  · rw [sub_mul, smul_mul_assoc]
    congr 1
    · simp only [mul_assoc]; rw [← mul_assoc z, c, mul_assoc]
    · congr 1; simp only [mul_assoc]; rw [← mul_assoc z', c', mul_assoc, c' z]

/-- **The part without contractions of the product of two monomials is graded-commutative.** The terms of `m m'` with the exponent `h + h'` of `ħ` are those without contractions. -/
theorem Vars.c_swap {m m' n : Mon O} (h : n.h ≤ m.h + m'.h) : V.c m m' n = χ (V.mpar m * V.mpar m') * V.c m' m n := by
  by_contra hne
  refine absurd (mon_mul_mon_sub_mem (V := V) m m' n fun h0 => hne ?_) (by omega)
  rw [← mon_mul_mon_apply, ← mon_mul_mon_apply]
  exact sub_eq_zero.1 h0

/-! ## 3. The graded commutator -/

/-- **The graded commutator** in a `ℚ`-algebra with a parity `σ`. For homogeneous `f`, `g` it is `f g - (-1)^{|f||g|} g f` (`gcomm_of_homogeneous`), and it is bilinear: `f = f₀ + f₁` with the even part `f₀ = (f + σ f)/2` and the odd part `f₁ = (f - σ f)/2`, and `[f, g] = f g - g f₀ - σ(g) f₁`. -/
def gcomm {A : Type*} [Ring A] [Algebra ℚ A] (π : Parity A) (f g : A) : A := f * g - g * ((1 / 2 : ℚ) • (f + π.σ f)) - π.σ g * ((1 / 2 : ℚ) • (f - π.σ f))

section gcomm

variable {A : Type*} [Ring A] [Algebra ℚ A] {π : Parity A}

/-- For odd `f` the graded commutator is `f g - (-1)^{|g|} g f`. -/
theorem gcomm_of_odd {f : A} (h : π.σ f = -f) (g : A) : gcomm π f g = f * g - π.σ g * f := by
  rw [gcomm, h, add_neg_cancel, smul_zero, mul_zero, sub_zero, sub_neg_eq_add, ← two_smul ℚ f, smul_smul]
  norm_num

theorem gcomm_of_homogeneous {f g : A} {a b : ZMod 2} (hf : π.σ f = χ a • f) (hg : π.σ g = χ b • g) : gcomm π f g = f * g - χ (a * b) • (g * f) := by
  rw [gcomm, hf, hg]
  obtain rfl | rfl := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a
  · simp only [χ_zero, one_smul, zero_mul, sub_self, smul_zero, mul_zero, sub_zero, ← two_smul ℚ f, smul_smul]; norm_num
  · simp only [χ_one, neg_smul, one_smul, one_mul, add_neg_cancel, smul_zero, mul_zero, sub_zero, sub_neg_eq_add, ← two_smul ℚ f, smul_smul]; norm_num

end gcomm

variable (V) in
/-- **The parity of `W V`.** -/
def parityW : Parity (W V) where
  σ :=
    { toFun := W.grade
      map_one' := W.grade_one
      map_mul' := W.grade_mul
      map_zero' := map_zero _
      map_add' := map_add _ }
  invol := W.grade_grade

theorem parityW_σ (f : W V) : (parityW V).σ f = W.grade f := rfl

/-- The graded commutator with an odd element is the differential `W.D`. -/
theorem W.gcomm_eq_D {f : W V} (h : W.IsOdd f) (g : W V) : gcomm (parityW V) f g = W.D f g := gcomm_of_odd (π := parityW V) h g

/-- The coefficients of the graded commutator, in each completion with the structure constants of `V`. -/
theorem gcomm_coeff (D : ProductData (Mon O)) (hD : D.c = V.c) {f g f' g' : D.completion} (hf : ∀ m, f'.1 m = χ (V.mpar m) * f.1 m) (hg : ∀ m, g'.1 m = χ (V.mpar m) * g.1 m) (n : Mon O) :
    (f * g - g * ((1 / 2 : ℚ) • (f + f')) - g' * ((1 / 2 : ℚ) • (f - f'))).1 n = ∑ᶠ p : Mon O × Mon O, f.1 p.1 * g.1 p.2 * (V.c p.1 p.2 n - χ (V.mpar p.1 * V.mpar p.2) * V.c p.2 p.1 n) := by
  have fin : ∀ u v : D.completion, (support fun p : Mon O × Mon O => u.1 p.1 * v.1 p.2 * V.c p.1 p.2 n).Finite := fun u v => hD ▸ D.mul_support_finite u.2 v.2 n
  have e : ∀ u v : D.completion, (u * v).1 n = ∑ᶠ p : Mon O × Mon O, u.1 p.1 * v.1 p.2 * V.c p.1 p.2 n := fun u v => by rw [ProductData.mul_apply, hD]
  have e' : ∀ u v : D.completion, (u * v).1 n = ∑ᶠ p : Mon O × Mon O, u.1 p.2 * v.1 p.1 * V.c p.2 p.1 n := fun u v =>
    (e u v).trans (finsum_comp_equiv (Equiv.prodComm (Mon O) (Mon O))).symm
  have fin' : ∀ u v : D.completion, (support fun p : Mon O × Mon O => u.1 p.2 * v.1 p.1 * V.c p.2 p.1 n).Finite := fun u v =>
    (fin u v).preimage (f := Prod.swap) Prod.swap_injective.injOn
  change (f * g).1 n - (g * _).1 n - (g' * _).1 n = _
  rw [e, e', e', ← finsum_sub_distrib (fin f g) (fin' _ _), ← finsum_sub_distrib (((fin f g).union (fin' _ _)).subset (support_sub _ _)) (fin' _ _)]
  refine finsum_congr fun p => ?_
  change _ - g.1 p.2 * ((1 / 2) * (f.1 p.1 + f'.1 p.1)) * _ - g'.1 p.2 * ((1 / 2) * (f.1 p.1 - f'.1 p.1)) * _ = _
  rw [hf, hg]
  obtain h | h := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (V.mpar p.1) <;> rw [h]
  · simp only [χ_zero, zero_mul]; ring
  · simp only [χ_one, one_mul]; ring

/-- The sum in `gcomm_coeff` is `0` for the low powers of `ħ`. -/
theorem gcomm_coeff_eq_zero {j k : ℤ} {f g : Mon O → ℚ} (hf : ∀ m, f m ≠ 0 → j ≤ m.h) (hg : ∀ m, g m ≠ 0 → k ≤ m.h) {n : Mon O} (hn : ¬ j + k + 1 ≤ n.h) :
    ∑ᶠ p : Mon O × Mon O, f p.1 * g p.2 * (V.c p.1 p.2 n - χ (V.mpar p.1 * V.mpar p.2) * V.c p.2 p.1 n) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
  by_cases h1 : f p.1 = 0
  · rw [h1, zero_mul, zero_mul]
  by_cases h2 : g p.2 = 0
  · rw [h2, mul_zero, zero_mul]
  have h3 := hf _ h1
  have h4 := hg _ h2
  rw [Vars.c_swap (by omega), sub_self, mul_zero]

/-- **The graded commutator has one more power of `ħ`.** -/
theorem W.gcomm_mem {j k : ℤ} {f g : W V} (hf : f ∈ W.hGe V j) (hg : g ∈ W.hGe V k) : gcomm (parityW V) f g ∈ W.hGe V (j + k + 1) := fun n hn => by
  by_contra h
  exact hn ((gcomm_coeff V.data rfl (fun _ => rfl) (fun _ => rfl) n).trans (gcomm_coeff_eq_zero hf hg h))

/-! ## 4. The algebra `W₊` -/

variable (V) in
/-- **The algebra `W₊`**: the series in `q`, `p`, `ħ` and the powers of `T` which contain only the powers `ħ^g` with `g ≥ 0`. In this algebra `ħ` is not invertible. -/
def WPos : Subalgebra ℚ (W V) where
  carrier := W.hGe V 0
  mul_mem' hf hg := W.hGe_mul hf hg
  add_mem' hf hg := (W.hGe V 0).add_mem hf hg
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (W.hGe V 0).smul_mem r (mon_mem_hGe le_rfl)

theorem mem_WPos {f : W V} : f ∈ WPos V ↔ ∀ m, f.1 m ≠ 0 → 0 ≤ m.h := Iff.rfl

theorem W.q_mem_WPos (o : O) : W.q V o ∈ WPos V := mon_mem_hGe le_rfl
theorem W.p_mem_WPos (o : O) : W.p V o ∈ WPos V := mon_mem_hGe le_rfl
theorem W.T_mem_WPos (A : ℝ) : W.T V A ∈ WPos V := mon_mem_hGe le_rfl
theorem W.ħ_mem_WPos : W.ħ V ∈ WPos V := mon_mem_hGe zero_le_one

/-- **`ħ` is not invertible in `W₊`.** -/
theorem W.ħinv_notMem_WPos : W.ħinv V ∉ WPos V := fun h => by
  classical
  refine absurd (h ⟨0, 0, -1, 0⟩ ?_) (show ¬ (0 : ℤ) ≤ -1 by omega)
  unfold W.ħinv
  rw [mon_apply, if_pos ⟨rfl, fun _ _ => by simp⟩]
  exact one_ne_zero

theorem W.grade_mem_WPos {f : W V} (hf : f ∈ WPos V) : W.grade f ∈ WPos V := W.grade_mem_hGe hf

/-- Multiplication by `ħ⁻¹` lowers the powers of `ħ` by one. -/
theorem W.ħinv_mul_mem {k : ℤ} {f : W V} (hf : f ∈ W.hGe V (k + 1)) : W.ħinv V * f ∈ W.hGe V k := by
  have h := W.hGe_mul (mon_mem_hGe (V := V) (m := ⟨0, 0, -1, 0⟩) le_rfl) hf
  rwa [show (⟨0, 0, -1, 0⟩ : Mon O).h + (k + 1) = k by change -1 + (k + 1) = k; ring] at h

/-- The elements of `ħ W₊` are the series with powers `ħ^g`, `g ≥ 1`, only. -/
theorem W.mem_hGe_one_iff {f : W V} : f ∈ W.hGe V 1 ↔ ∃ g ∈ WPos V, f = W.ħ V * g :=
  ⟨fun h => ⟨W.ħinv V * f, W.ħinv_mul_mem h, by rw [← mul_assoc, W.ħ_mul_ħinv, one_mul]⟩, by rintro ⟨g, hg, rfl⟩; exact W.hGe_mul (mon_mem_hGe (V := V) (m := ⟨0, 0, 1, 0⟩) le_rfl) hg⟩

/-- **The graded commutator of two elements of `W₊` lies in `ħ W₊`**: `ħ⁻¹ [f, g]` is an element of `W₊`. -/
theorem W.ħinv_gcomm_mem {f g : W V} (hf : f ∈ WPos V) (hg : g ∈ WPos V) : W.ħinv V * gcomm (parityW V) f g ∈ WPos V := W.ħinv_mul_mem (k := 0) (W.gcomm_mem hf hg)

/-- **An odd element of `ħ⁻¹ W₊` acts on `W₊` by the graded commutator.** -/
theorem W.D_mem_WPos {H f : W V} (h : W.IsOdd H) (hH : H ∈ W.hGe V (-1)) (hf : f ∈ WPos V) : W.D H f ∈ WPos V := by
  rw [← W.gcomm_eq_D h]; exact W.gcomm_mem hH hf

/-- An element of `ħ⁻¹ W₊`. -/
theorem W.mem_hGe_neg_one_iff {f : W V} : f ∈ W.hGe V (-1) ↔ ∃ g ∈ WPos V, f = W.ħinv V * g :=
  ⟨fun h => ⟨W.ħ V * f, W.hGe_mul (mon_mem_hGe (V := V) (m := ⟨0, 0, 1, 0⟩) le_rfl) h, by rw [← mul_assoc, W.ħinv_mul_ħ, one_mul]⟩, by rintro ⟨g, hg, rfl⟩; exact W.hGe_mul (mon_mem_hGe (V := V) (m := ⟨0, 0, -1, 0⟩) le_rfl) hg⟩

theorem W.ħ_mul_mem_iff {f : W V} : W.ħ V * f ∈ WPos V ↔ f ∈ W.hGe V (-1) :=
  ⟨fun h => W.mem_hGe_neg_one_iff.2 ⟨_, h, by rw [← mul_assoc, W.ħinv_mul_ħ, one_mul]⟩, fun h => W.hGe_mul (mon_mem_hGe (V := V) (m := ⟨0, 0, 1, 0⟩) le_rfl) h⟩

/-- **The generating series `H` of pieces of genus `g ≥ 0` lies in `ħ⁻¹ W₊`.** -/
theorem Pieces.H_mem_hGe {X : Type*} (S : Pieces V X) (hg : ∀ x, S.c x ≠ 0 → 0 ≤ S.g x) : S.H ∈ W.hGe V (-1) := fun m hm => by
  obtain ⟨x, hx⟩ := not_forall.1 fun h' => hm (finsum_eq_zero_of_forall_eq_zero h')
  obtain ⟨h1, h2, -⟩ := S.term_ne hx
  rw [h2]
  have := hg x h1
  change -1 ≤ S.g x - 1
  omega

/-! ## 5. The second completion -/

variable {K : ℝ≥0}

variable (V K) in
/-- **The series of the second completion with the powers `ħ^h`, `h ≥ k`, only.** -/
def WHat.hGe (k : ℤ) : Submodule ℚ (WHat V K) where
  carrier := {f | ∀ m, f.1 m ≠ 0 → k ≤ m.h}
  add_mem' {f g} hf hg m hm := by
    by_contra h
    exact hm ((congrArg₂ (· + ·) (not_not.1 (mt (hf m) h)) (not_not.1 (mt (hg m) h))).trans (add_zero _))
  zero_mem' _ hm := absurd rfl hm
  smul_mem' a f hf m hm := hf m (right_ne_zero_of_mul (a := a) hm)

theorem WHat.mem_hGe {k : ℤ} {f : WHat V K} : f ∈ WHat.hGe V K k ↔ ∀ m, f.1 m ≠ 0 → k ≤ m.h := Iff.rfl

theorem WHat.hGe_anti {j k : ℤ} (h : j ≤ k) : WHat.hGe V K k ≤ WHat.hGe V K j := fun _ hf m hm => h.trans (hf m hm)

theorem WHat.hGe_mul {j k : ℤ} {f g : WHat V K} (hf : f ∈ WHat.hGe V K j) (hg : g ∈ WHat.hGe V K k) : f * g ∈ WHat.hGe V K (j + k) := fun n hn => by
  obtain ⟨m, m', h1, h2, Z, -, -, -, -, h, -⟩ := WHat.exists_of_mul_ne hn
  have := hf m h1
  have := hg m' h2
  have : (0 : ℤ) ≤ Z.degree := Int.natCast_nonneg _
  omega

/-- The series which lie in both completions have the same powers of `ħ` in both. -/
theorem toHat_mem_hGe {k : ℤ} {f : hatSub V K} : toHat V K f ∈ WHat.hGe V K k ↔ f.1 ∈ W.hGe V k := Iff.rfl

theorem WHat.grade_mem_hGe {k : ℤ} {f : WHat V K} (hf : f ∈ WHat.hGe V K k) : (parityHat V K).σ f ∈ WHat.hGe V K k := fun m hm => hf m (right_ne_zero_of_mul (a := χ (V.mpar m)) hm)

/-- **The graded commutator has one more power of `ħ`**, in the second completion. -/
theorem WHat.gcomm_mem {j k : ℤ} {f g : WHat V K} (hf : f ∈ WHat.hGe V K j) (hg : g ∈ WHat.hGe V K k) : gcomm (parityHat V K) f g ∈ WHat.hGe V K (j + k + 1) := fun n hn => by
  by_contra h
  exact hn ((gcomm_coeff (V.dataHat K) rfl (fun _ => rfl) (fun _ => rfl) n).trans (gcomm_coeff_eq_zero hf hg h))

theorem hT_eq_toHat (h : ℤ) (A : ℝ) : WHat.hT V K h A = toHat V K ⟨mon V ⟨0, 0, h, A⟩, mon_mem_hatSub _⟩ := by
  classical
  have hr : (⟨0, 0, h, A⟩ : Mon O).IsReduced V := fun _ _ => by simp
  refine WHat.ext fun n => ((V.dataHat K).basis_apply hr n).trans ?_
  rw [toHat_val]
  change _ = (mon V _).1 n
  rw [mon_apply]
  exact if_congr (and_iff_left hr).symm rfl rfl

theorem WHat.hT_mul (h h' : ℤ) (A A' : ℝ) : WHat.hT V K h A * WHat.hT V K h' A' = WHat.hT V K (h + h') (A + A') := by
  rw [hT_eq_toHat, hT_eq_toHat, hT_eq_toHat, ← map_mul]
  refine congrArg _ (Subtype.ext ?_)
  change mon V _ * mon V _ = mon V _
  rw [mon_central_mul]

theorem WHat.hT_zero : WHat.hT V K 0 0 = 1 := rfl

theorem WHat.hT_mem_hGe (h : ℤ) (A : ℝ) : WHat.hT V K h A ∈ WHat.hGe V K h := by
  rw [hT_eq_toHat, toHat_mem_hGe]; exact mon_mem_hGe le_rfl

variable (V K) in
/-- **The algebra `W₊` in the second completion**: the series with the powers `ħ^g`, `g ≥ 0`, only. -/
def WHatPos : Subalgebra ℚ (WHat V K) where
  carrier := WHat.hGe V K 0
  mul_mem' hf hg := WHat.hGe_mul hf hg
  add_mem' hf hg := (WHat.hGe V K 0).add_mem hf hg
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one, ← WHat.hT_zero]
    exact (WHat.hGe V K 0).smul_mem r (WHat.hT_mem_hGe 0 0)

theorem mem_WHatPos {f : WHat V K} : f ∈ WHatPos V K ↔ ∀ m, f.1 m ≠ 0 → 0 ≤ m.h := Iff.rfl

theorem WHat.ħinv_mul_mem {k : ℤ} {f : WHat V K} (hf : f ∈ WHat.hGe V K (k + 1)) : WHat.hT V K (-1) 0 * f ∈ WHat.hGe V K k := by
  have h := WHat.hGe_mul (WHat.hT_mem_hGe (-1) 0) hf
  rwa [show -1 + (k + 1) = k by ring] at h

theorem WHat.ħ_mul_mem_iff {f : WHat V K} : WHat.hT V K 1 0 * f ∈ WHatPos V K ↔ f ∈ WHat.hGe V K (-1) := by
  refine ⟨fun h => ?_, fun h => WHat.hGe_mul (WHat.hT_mem_hGe 1 0) h⟩
  have h1 := WHat.ħinv_mul_mem (k := -1) h
  rwa [← mul_assoc, WHat.hT_mul, show (-1 : ℤ) + 1 = 0 by ring, add_zero, WHat.hT_zero, one_mul] at h1

/-- **The graded commutator of two elements of `W₊` lies in `ħ W₊`**, in the second completion. -/
theorem WHat.ħinv_gcomm_mem {f g : WHat V K} (hf : f ∈ WHatPos V K) (hg : g ∈ WHatPos V K) : WHat.hT V K (-1) 0 * gcomm (parityHat V K) f g ∈ WHatPos V K := WHat.ħinv_mul_mem (k := 0) (WHat.gcomm_mem hf hg)

end SFT.Weyl
