import SFT.Hamiltonian.HbarPowers
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# The normally ordered product

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2, 2.3. The curves in a cobordism, connected or not, are counted by the exponential of the count `F` of the connected ones. In this exponential no ends are glued: it is the exponential for the normally ordered product, not for the product of the Weyl algebra. This file has this product on the second completion `WHat V K` of `SFT/Invariance/CompletedHat.lean`.

* `Conv`: dominated convergence of series; `Conv.mul`: the product is continuous for it; `conv_restr`: a series is the limit of its finite parts.
* `Vars.cNorm`: the structure constants without contractions, that is the terms of the lowest order in `ħ`. `Vars.cNorm_assoc`: the associative law, which follows from the one of the full product.
* **`WHat.nprod`**: the normally ordered product. `WHat.mul_eq_nprod`: it is the full product if no contraction is possible. **`WHat.mul_sub_nprod_mem`**: in general the difference has one more power of `ħ`. **`WHat.nprod_comm`**: it is graded-commutative, so even series commute with all series (`WHat.Par.nprod_comm`).
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

noncomputable section

namespace SFT.Weyl

open Function Filter
open scoped NNReal

/-! ## 1. Dominated convergence of series -/

section Conv

variable {I : Type*} {D : ProductData I} {ι : Type*}

/-- **Dominated convergence**: the supports lie in one admissible set, and each coefficient is eventually equal to that of the limit. -/
structure Conv (l : Filter ι) (u : ι → D.completion) (x : D.completion) : Prop where
  supp : ∃ S, D.Adm S ∧ ∀ i, support (u i).1 ⊆ S
  ev : ∀ m, ∀ᶠ i in l, (u i).1 m = x.1 m

variable {l : Filter ι} {u v : ι → D.completion} {x y : D.completion}

theorem Conv.const (x : D.completion) : Conv l (fun _ : ι => x) x := ⟨⟨support x.1, x.2, fun _ => subset_rfl⟩, fun _ => Eventually.of_forall fun _ => rfl⟩

theorem Conv.sub (hu : Conv l u x) (hv : Conv l v y) : Conv l (fun i => u i - v i) (x - y) := by
  obtain ⟨⟨S, hS, h1⟩, h2⟩ := hu
  obtain ⟨⟨T, hT, k1⟩, k2⟩ := hv
  refine ⟨⟨S ∪ T, D.adm_union hS hT, fun i => (support_sub (u i).1 (v i).1).trans (Set.union_subset_union (h1 i) (k1 i))⟩, fun m => ?_⟩
  filter_upwards [h2 m, k2 m] with i a b
  exact congrArg₂ (· - ·) a b

/-- **The product is continuous for dominated convergence.** -/
theorem Conv.mul (hu : Conv l u x) (hv : Conv l v y) : Conv l (fun i => u i * v i) (x * y) := by
  obtain ⟨⟨S, hS, h1⟩, h2⟩ := hu
  obtain ⟨⟨T, hT, k1⟩, k2⟩ := hv
  refine ⟨⟨_, D.adm_mul hS hT, fun i n hn => ?_⟩, fun n => ?_⟩
  · obtain ⟨a, ha, b, hb, h⟩ := ProductData.support_mulFun_subset (D := D) (u i).1 (v i).1 hn
    exact ⟨a, h1 i ha, b, k1 i hb, h⟩
  · have hQ := D.pair_finite (D.adm_union hS x.2) (D.adm_union hT y.2) n
    have e : ∀ᶠ i in l, ∀ p ∈ hQ.toFinset, (u i).1 p.1 = x.1 p.1 ∧ (v i).1 p.2 = y.1 p.2 :=
      (Filter.eventually_all_finset _).2 fun p _ => (h2 p.1).and (k2 p.2)
    filter_upwards [e] with i hi
    rw [ProductData.mul_apply, ProductData.mul_apply]
    refine finsum_congr fun p => ?_
    by_cases hp : p ∈ hQ.toFinset
    · rw [(hi p hp).1, (hi p hp).2]
    · have h3 : ¬ (p.1 ∈ S ∪ support x.1 ∧ p.2 ∈ T ∪ support y.1 ∧ D.c p.1 p.2 n ≠ 0) := fun h => hp (hQ.mem_toFinset.2 h)
      by_cases c0 : D.c p.1 p.2 n = 0
      · rw [c0, mul_zero, mul_zero]
      by_cases a0 : p.1 ∈ S ∪ support x.1
      · have b0 : p.2 ∉ T ∪ support y.1 := fun h => h3 ⟨a0, h, c0⟩
        rw [notMem_support.1 fun h => b0 (Or.inl (k1 i h)), notMem_support.1 fun h => b0 (Or.inr h), mul_zero, mul_zero]
      · rw [notMem_support.1 fun h => a0 (Or.inl (h1 i h)), notMem_support.1 fun h => a0 (Or.inr h)]; simp only [zero_mul]

/-- The part of a series with the indices in a set. -/
def restr (s : Set I) (x : D.completion) : D.completion := by
  classical exact ⟨s.indicator x.1, D.adm_mono (by rw [Set.support_indicator]; exact Set.inter_subset_right) x.2⟩

theorem restr_of_mem {s : Set I} (x : D.completion) {m : I} (h : m ∈ s) : (restr s x).1 m = x.1 m := Set.indicator_of_mem h _
theorem restr_of_notMem {s : Set I} (x : D.completion) {m : I} (h : m ∉ s) : (restr s x).1 m = 0 := Set.indicator_of_notMem h _

theorem restr_ne {s : Set I} {x : D.completion} {m : I} (h : (restr s x).1 m ≠ 0) : m ∈ s ∧ x.1 m ≠ 0 := by
  have h1 : m ∈ s := by by_contra h1; exact h (restr_of_notMem x h1)
  exact ⟨h1, restr_of_mem x h1 ▸ h⟩

/-- **A series is the limit of its finite parts.** -/
theorem conv_restr (x : D.completion) : Conv atTop (fun s : Finset I => restr (s : Set I) x) x := by
  refine ⟨⟨support x.1, x.2, fun s m hm => ?_⟩, fun m => ?_⟩
  · exact (restr_ne hm).2
  · filter_upwards [eventually_ge_atTop {m}] with s hs
    exact restr_of_mem x (Finset.mem_coe.2 (hs (Finset.mem_singleton_self m)))

theorem coeff_sum {α : Type*} (s : Finset α) (f : α → D.completion) (m : I) : (∑ i ∈ s, f i).1 m = ∑ i ∈ s, (f i).1 m := by
  rw [Submodule.coe_sum, Finset.sum_apply]

theorem restr_eq_sum (s : Finset I) (x : D.completion) : restr (s : Set I) x = ∑ m ∈ s, x.1 m • D.basis m := by
  classical
  refine Subtype.ext (funext fun n => ?_)
  rw [coeff_sum]
  have h : ∀ m ∈ s, (x.1 m • D.basis m).1 n = if n = m then x.1 m else 0 := fun m _ => by
    change x.1 m * (D.basis m).1 n = _
    by_cases hm : m ∈ D.red
    · rw [ProductData.basis_apply hm, mul_ite, mul_one, mul_zero]
    · rw [not_not.1 fun h : x.1 m ≠ 0 => hm (D.adm_red x.2 h), zero_mul, ite_self]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  split_ifs with h1
  · exact restr_of_mem x (Finset.mem_coe.2 h1)
  · exact restr_of_notMem x fun h2 => h1 (Finset.mem_coe.1 h2)

end Conv

/-! ## 2. The product without contractions -/

variable {O : Type*} (V : Vars O) (K : ℝ≥0)

/-- **The structure constants of the product without contractions**: the terms of `m m'` with the exponent `h + h'` of `ħ`. -/
def Vars.cNorm (m m' n : Mon O) : ℚ := if n.h = m.h + m'.h then V.c m m' n else 0

variable {V K}

theorem Vars.cNorm_ne {m m' n : Mon O} (h : V.cNorm m m' n ≠ 0) : n.h = m.h + m'.h ∧ V.c m m' n ≠ 0 := ite_ne_right_iff.1 h

theorem Vars.cNorm_eq {m m' n : Mon O} (h : (V.dataHat K).c m m' n ≠ 0 → n.h = m.h + m'.h) : V.cNorm m m' n = (V.dataHat K).c m m' n := by
  by_cases h0 : V.c m m' n = 0
  · rw [cNorm, h0, ite_self]; exact h0.symm
  · exact if_pos (h h0)

theorem Vars.c_le {m m' n : Mon O} (h : V.c m m' n ≠ 0) : m.h + m'.h ≤ n.h := by
  obtain ⟨Z, -, -, -, -, h, -⟩ := Vars.exists_contraction h
  have : (0 : ℤ) ≤ Z.degree := Int.natCast_nonneg _
  omega

/-- The associative law, from the one of the full product: it is the lowest order in `ħ`. -/
theorem Vars.cNorm_assoc (i j k n : Mon O) : ∑ᶠ m, V.cNorm i j m * V.cNorm m k n = ∑ᶠ m, V.cNorm j k m * V.cNorm i m n := by
  by_cases h : n.h = i.h + j.h + k.h
  · have e1 : ∀ m, V.cNorm i j m * V.cNorm m k n = V.c i j m * V.c m k n := fun m => by
      by_cases h0 : V.c i j m * V.c m k n = 0
      · unfold cNorm; split_ifs <;> simp [h0]
      · have a := c_le (left_ne_zero_of_mul h0)
        have b := c_le (right_ne_zero_of_mul h0)
        rw [cNorm, cNorm, if_pos (by omega), if_pos (by omega)]
    have e2 : ∀ m, V.cNorm j k m * V.cNorm i m n = V.c j k m * V.c i m n := fun m => by
      by_cases h0 : V.c j k m * V.c i m n = 0
      · unfold cNorm; split_ifs <;> simp [h0]
      · have a := c_le (left_ne_zero_of_mul h0)
        have b := c_le (right_ne_zero_of_mul h0)
        rw [cNorm, cNorm, if_pos (by omega), if_pos (by omega)]
    rw [finsum_congr e1, finsum_congr e2, c_assoc]
  · rw [finsum_eq_zero_of_forall_eq_zero fun m => ?_, finsum_eq_zero_of_forall_eq_zero fun m => ?_]
    · by_contra h0
      have a := (cNorm_ne (left_ne_zero_of_mul h0)).1
      have b := (cNorm_ne (right_ne_zero_of_mul h0)).1
      omega
    · by_contra h0
      have a := (cNorm_ne (left_ne_zero_of_mul h0)).1
      have b := (cNorm_ne (right_ne_zero_of_mul h0)).1
      omega

variable (V K)

/-- **The data of the product without contractions**, on the series of the second completion. -/
def Vars.dataNorm : ProductData (Mon O) where
  c := V.cNorm
  one := 0
  red := {m | m.IsReduced V}
  Adm := V.AdmHat K
  adm_empty := (V.dataHat K).adm_empty
  adm_mono := (V.dataHat K).adm_mono
  adm_union := (V.dataHat K).adm_union
  adm_singleton := (V.dataHat K).adm_singleton
  one_mem := (V.dataHat K).one_mem
  adm_red := (V.dataHat K).adm_red
  row_finite m m' := (Vars.c_finite m m').subset fun _ h => (Vars.cNorm_ne h).2
  pair_finite hs ht n := ((V.dataHat K).pair_finite hs ht n).subset fun _ h => ⟨h.1, h.2.1, (Vars.cNorm_ne h.2.2).2⟩
  adm_mul hs ht := (V.dataHat K).adm_mono (by rintro n ⟨i, hi, j, hj, h⟩; exact ⟨i, hi, j, hj, (Vars.cNorm_ne h).2⟩) ((V.dataHat K).adm_mul hs ht)
  assoc := Vars.cNorm_assoc
  one_c m hm n := (Vars.cNorm_eq fun h => by
    have h1 := h
    replace h1 := ne_of_eq_of_ne ((V.dataHat K).one_c m hm n).symm h1
    obtain rfl : n = m := by by_contra h2; exact h1 (if_neg h2)
    exact (zero_add _).symm).trans ((V.dataHat K).one_c m hm n)
  c_one m hm n := (Vars.cNorm_eq fun h => by
    have h1 := h
    replace h1 := ne_of_eq_of_ne ((V.dataHat K).c_one m hm n).symm h1
    obtain rfl : n = m := by by_contra h2; exact h1 (if_neg h2)
    exact (add_zero _).symm).trans ((V.dataHat K).c_one m hm n)

/-- The series of the second completion with the product without contractions. -/
abbrev WNorm : Submodule ℚ (Mon O → ℚ) := (V.dataNorm K).completion

/-- The two algebras have the same elements. -/
def toNorm : WHat V K ≃ₗ[ℚ] WNorm V K where
  toFun f := ⟨f.1, f.2⟩
  invFun f := ⟨f.1, f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {V K}

/-- **The normally ordered product** `:f g:`: the terms of `f g` without contractions. -/
def WHat.nprod (f g : WHat V K) : WHat V K := (toNorm V K).symm (toNorm V K f * toNorm V K g)

namespace WHat

theorem nprod_apply (f g : WHat V K) (n : Mon O) : (nprod f g).1 n = ∑ᶠ p : Mon O × Mon O, f.1 p.1 * g.1 p.2 * V.cNorm p.1 p.2 n := rfl

theorem toNorm_nprod (f g : WHat V K) : toNorm V K (nprod f g) = toNorm V K f * toNorm V K g := rfl

theorem nprod_assoc (f g h : WHat V K) : nprod (nprod f g) h = nprod f (nprod g h) := (toNorm V K).injective (mul_assoc (toNorm V K f) (toNorm V K g) (toNorm V K h))

theorem toNorm_one : toNorm V K 1 = 1 := by
  classical
  refine Subtype.ext (funext fun n => ?_)
  change (1 : WHat V K).1 n = _
  rw [WHat.one_apply]
  exact (ProductData.basis_apply (V.dataNorm K).one_mem n).symm

theorem one_nprod (f : WHat V K) : nprod 1 f = f := (toNorm V K).injective (by rw [toNorm_nprod, toNorm_one, one_mul])
theorem nprod_one (f : WHat V K) : nprod f 1 = f := (toNorm V K).injective (by rw [toNorm_nprod, toNorm_one, mul_one])

/-- A monomial of a normally ordered product is the sum of monomials of the factors. -/
theorem exists_of_nprod_ne {f g : WHat V K} {n : Mon O} (h : (nprod f g).1 n ≠ 0) : ∃ m m', f.1 m ≠ 0 ∧ g.1 m' ≠ 0 ∧ n.h = m.h + m'.h ∧ Contr m m' n := by
  obtain ⟨m, hm, m', hm', hc⟩ := ProductData.support_mulFun_subset (D := V.dataNorm K) f.1 g.1 h
  exact ⟨m, m', hm, hm', (Vars.cNorm_ne hc).1, Vars.exists_contraction (Vars.cNorm_ne hc).2⟩

theorem hGe_nprod {j k : ℤ} {f g : WHat V K} (hf : f ∈ WHat.hGe V K j) (hg : g ∈ WHat.hGe V K k) : nprod f g ∈ WHat.hGe V K (j + k) := fun n hn => by
  obtain ⟨m, m', h1, h2, h, -⟩ := exists_of_nprod_ne hn
  have := hf m h1
  have := hg m' h2
  omega

/-- **Without possible contractions the two products agree.** -/
theorem mul_eq_nprod {f g : WHat V K} (h : (∀ m, f.1 m ≠ 0 → m.p = 0) ∨ ∀ m, g.1 m ≠ 0 → m.q = 0) : f * g = nprod f g := WHat.ext fun n => by
  rw [WHat.mul_apply, nprod_apply]
  refine finsum_congr fun p => ?_
  by_cases h1 : f.1 p.1 = 0
  · rw [h1, zero_mul, zero_mul, zero_mul]
  by_cases h2 : g.1 p.2 = 0
  · rw [h2, mul_zero, zero_mul, zero_mul]
  by_cases h3 : V.c p.1 p.2 n = 0
  · rw [Vars.cNorm, h3, ite_self]
  obtain ⟨Z, -, -, hp, hq, e, -⟩ := Vars.exists_contraction h3
  have hZ : Z = 0 := by
    rcases h with h | h
    · exact le_antisymm (hp.trans (h _ h1).le) zero_le
    · exact le_antisymm (hq.trans (h _ h2).le) zero_le
  rw [Vars.cNorm, if_pos (by rw [e, hZ]; simp)]

/-- **The difference of the two products has one more power of `ħ`.** -/
theorem mul_sub_nprod_mem {j k : ℤ} {f g : WHat V K} (hf : f ∈ WHat.hGe V K j) (hg : g ∈ WHat.hGe V K k) : f * g - nprod f g ∈ WHat.hGe V K (j + k + 1) := fun n hn => by
  by_contra h
  refine hn (sub_eq_zero.2 ?_)
  rw [WHat.mul_apply, nprod_apply]
  refine finsum_congr fun p => ?_
  by_cases h1 : f.1 p.1 = 0
  · rw [h1, zero_mul, zero_mul, zero_mul]
  by_cases h2 : g.1 p.2 = 0
  · rw [h2, mul_zero, zero_mul, zero_mul]
  by_cases h3 : V.c p.1 p.2 n = 0
  · rw [Vars.cNorm, h3, ite_self]
  have := hf _ h1
  have := hg _ h2
  have := Vars.c_le h3
  rw [Vars.cNorm, if_pos (by omega)]

/-! ## 3. The parity -/

variable (V K) in
/-- `f ↦ (-1)^{a |f|} f`. -/
def gr (a : ZMod 2) : WHat V K →+* WHat V K := if a = 0 then RingHom.id _ else (parityHat V K).σ

theorem gr_apply (a : ZMod 2) (f : WHat V K) (m : Mon O) : (gr V K a f).1 m = χ (a * V.mpar m) * f.1 m := by
  obtain rfl | rfl := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a
  · rw [gr, if_pos rfl, zero_mul, χ_zero, one_mul]; rfl
  · rw [gr, if_neg (by decide), one_mul]; rfl

theorem gr_zero (f : WHat V K) : WHat.gr V K 0 f = f := WHat.ext fun m => by
  rw [gr_apply, zero_mul, χ_zero, one_mul]

theorem gr_gr (a b : ZMod 2) (f : WHat V K) : gr V K a (gr V K b f) = gr V K b (gr V K a f) := WHat.ext fun m => by
  simp only [gr_apply]; ring

theorem gr_self (a : ZMod 2) (f : WHat V K) : gr V K a (gr V K a f) = f := WHat.ext fun m => by
  rw [gr_apply, gr_apply, ← mul_assoc, χ_mul_self, one_mul]

theorem gr_ne {a : ZMod 2} {f : WHat V K} {m : Mon O} (h : (gr V K a f).1 m ≠ 0) : f.1 m ≠ 0 := by
  rw [gr_apply] at h; exact right_ne_zero_of_mul h

/-- `g` is homogeneous of the parity `a`. -/
def Par (a : ZMod 2) (g : WHat V K) : Prop := ∀ m, g.1 m ≠ 0 → V.mpar m = a

theorem Par.gr {a : ZMod 2} {g : WHat V K} (h : Par a g) (b : ZMod 2) : gr V K b g = χ (b * a) • g := WHat.ext fun m => by
  rw [gr_apply]
  change _ = χ (b * a) * g.1 m
  by_cases h0 : g.1 m = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [h m h0]

theorem par_of_grade_eq {g : WHat V K} (h : WHat.grade g = g) : Par 0 g := fun m hm => by
  have h1 := congrArg (fun f : WHat V K => f.1 m) h
  change χ (V.mpar m) * g.1 m = g.1 m at h1
  obtain e | e := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (V.mpar m)
  · exact e
  · rw [e, χ_one] at h1
    exact absurd (by linarith) hm

/-- **The normally ordered product is graded-commutative.** -/
theorem nprod_comm {a : ZMod 2} {g : WHat V K} (h : Par a g) (f : WHat V K) : nprod g f = nprod (gr V K a f) g := WHat.ext fun n => by
  rw [nprod_apply, nprod_apply, ← finsum_comp_equiv (Equiv.prodComm (Mon O) (Mon O))]
  refine finsum_congr fun p => ?_
  change g.1 p.2 * f.1 p.1 * V.cNorm p.2 p.1 n = (WHat.gr V K a f).1 p.1 * g.1 p.2 * V.cNorm p.1 p.2 n
  rw [gr_apply]
  by_cases h1 : g.1 p.2 = 0
  · rw [h1]; ring
  rw [← h _ h1, Vars.cNorm, Vars.cNorm, add_comm p.2.h]
  split_ifs with e
  · rw [Vars.c_swap (show n.h ≤ p.2.h + p.1.h by omega)]; ring
  · ring

theorem Par.nprod_comm {g : WHat V K} (h : Par 0 g) (f : WHat V K) : nprod g f = nprod f g := by
  rw [WHat.nprod_comm h, gr_zero]

end WHat
end SFT.Weyl
