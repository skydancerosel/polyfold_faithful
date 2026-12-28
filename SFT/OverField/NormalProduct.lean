import SFT.OverField.Powers

/-!
# The normally ordered product for series with coefficients in a field

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2, 2.3. The curves in a cobordism, connected or not, are counted by the exponential of the count `F` of the connected ones. In this exponential no ends are glued: it is the exponential for the normally ordered product, not for the product of the Weyl algebra. This file has this product on the series `V.HatOver K 𝕜` with coefficients in a field `𝕜` of characteristic `0`, which are needed for the variables `t_i` of closed forms. The structure constants are those of `SFT/Invariance/NormalProduct.lean`.

* `ConvOver`: dominated convergence of series; `ConvOver.mul`: the product is continuous for it; `conv_restrOver`: a series is the limit of its finite parts.
* **`HatOver.nprod`**: the normally ordered product. `HatOver.mul_eq_nprod`: it is the full product if no contraction is possible. **`HatOver.mul_sub_nprod_mem`**: in general the difference has one more power of `ħ`. **`HatOver.nprod_comm`**: it is graded-commutative, so even series commute with all series (`HatOver.Par.nprod_comm`).
* `HasNoQ.nprod`: letters `q_o` which do not occur in the factors do not occur in the normally ordered product.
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

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {I : Type*} {D : ProductData I} {ι : Type*}

/-- **Dominated convergence**: the supports lie in one admissible set, and each coefficient is eventually equal to that of the limit. -/
structure ConvOver (l : Filter ι) (u : ι → D.over 𝕜) (x : D.over 𝕜) : Prop where
  supp : ∃ S, D.Adm S ∧ ∀ i, support (u i).1 ⊆ S
  ev : ∀ m, ∀ᶠ i in l, (u i).1 m = x.1 m

variable {l : Filter ι} {u v : ι → D.over 𝕜} {x y : D.over 𝕜}

theorem ConvOver.const (x : D.over 𝕜) : ConvOver l (fun _ : ι => x) x := ⟨⟨support x.1, x.2, fun _ => subset_rfl⟩, fun _ => Eventually.of_forall fun _ => rfl⟩

theorem ConvOver.sub (hu : ConvOver l u x) (hv : ConvOver l v y) : ConvOver l (fun i => u i - v i) (x - y) := by
  obtain ⟨⟨S, hS, h1⟩, h2⟩ := hu
  obtain ⟨⟨T, hT, k1⟩, k2⟩ := hv
  refine ⟨⟨S ∪ T, D.adm_union hS hT, fun i => (support_sub (u i).1 (v i).1).trans (Set.union_subset_union (h1 i) (k1 i))⟩, fun m => ?_⟩
  filter_upwards [h2 m, k2 m] with i a b
  exact congrArg₂ (· - ·) a b

/-- **The product is continuous for dominated convergence.** -/
theorem ConvOver.mul (hu : ConvOver l u x) (hv : ConvOver l v y) : ConvOver l (fun i => u i * v i) (x * y) := by
  obtain ⟨⟨S, hS, h1⟩, h2⟩ := hu
  obtain ⟨⟨T, hT, k1⟩, k2⟩ := hv
  refine ⟨⟨_, D.adm_mul hS hT, fun i n hn => ?_⟩, fun n => ?_⟩
  · obtain ⟨a, ha, b, hb, h⟩ := ProductData.support_mulOver_subset (D := D) (u i).1 (v i).1 hn
    exact ⟨a, h1 i ha, b, k1 i hb, h⟩
  · have hQ := D.pair_finite (D.adm_union hS x.2) (D.adm_union hT y.2) n
    have e : ∀ᶠ i in l, ∀ p ∈ hQ.toFinset, (u i).1 p.1 = x.1 p.1 ∧ (v i).1 p.2 = y.1 p.2 :=
      (Filter.eventually_all_finset _).2 fun p _ => (h2 p.1).and (k2 p.2)
    filter_upwards [e] with i hi
    rw [ProductData.over_mul_apply, ProductData.over_mul_apply]
    refine finsum_congr fun p => ?_
    by_cases hp : p ∈ hQ.toFinset
    · rw [(hi p hp).1, (hi p hp).2]
    · have h3 : ¬ (p.1 ∈ S ∪ support x.1 ∧ p.2 ∈ T ∪ support y.1 ∧ D.c p.1 p.2 n ≠ 0) := fun h => hp (hQ.mem_toFinset.2 h)
      by_cases c0 : D.c p.1 p.2 n = 0
      · rw [c0, Rat.cast_zero, mul_zero, mul_zero]
      by_cases a0 : p.1 ∈ S ∪ support x.1
      · have b0 : p.2 ∉ T ∪ support y.1 := fun h => h3 ⟨a0, h, c0⟩
        rw [notMem_support.1 fun h => b0 (Or.inl (k1 i h)), notMem_support.1 fun h => b0 (Or.inr h), mul_zero, mul_zero]
      · rw [notMem_support.1 fun h => a0 (Or.inl (h1 i h)), notMem_support.1 fun h => a0 (Or.inr h)]; simp only [zero_mul]

/-- The part of a series with the indices in a set. -/
def restrOver (s : Set I) (x : D.over 𝕜) : D.over 𝕜 := by
  classical exact ⟨s.indicator x.1, D.adm_mono (by rw [Set.support_indicator]; exact Set.inter_subset_right) x.2⟩

theorem restrOver_of_mem {s : Set I} (x : D.over 𝕜) {m : I} (h : m ∈ s) : (restrOver s x).1 m = x.1 m := Set.indicator_of_mem h _
theorem restrOver_of_notMem {s : Set I} (x : D.over 𝕜) {m : I} (h : m ∉ s) : (restrOver s x).1 m = 0 := Set.indicator_of_notMem h _

theorem restrOver_ne {s : Set I} {x : D.over 𝕜} {m : I} (h : (restrOver s x).1 m ≠ 0) : m ∈ s ∧ x.1 m ≠ 0 := by
  have h1 : m ∈ s := by by_contra h1; exact h (restrOver_of_notMem x h1)
  exact ⟨h1, restrOver_of_mem x h1 ▸ h⟩

/-- **A series is the limit of its finite parts.** -/
theorem conv_restrOver (x : D.over 𝕜) : ConvOver atTop (fun s : Finset I => restrOver (s : Set I) x) x := by
  refine ⟨⟨support x.1, x.2, fun s m hm => ?_⟩, fun m => ?_⟩
  · exact (restrOver_ne hm).2
  · filter_upwards [eventually_ge_atTop {m}] with s hs
    exact restrOver_of_mem x (Finset.mem_coe.2 (hs (Finset.mem_singleton_self m)))

theorem coeff_sum_over {α : Type*} (s : Finset α) (f : α → D.over 𝕜) (m : I) : (∑ i ∈ s, f i).1 m = ∑ i ∈ s, (f i).1 m := by
  rw [Submodule.coe_sum, Finset.sum_apply]

theorem restrOver_eq_sum (s : Finset I) (x : D.over 𝕜) : restrOver (s : Set I) x = ∑ m ∈ s, x.1 m • D.cast 𝕜 (D.basis m) := by
  classical
  refine Subtype.ext (funext fun n => ?_)
  rw [coeff_sum_over]
  have h : ∀ m ∈ s, (x.1 m • D.cast 𝕜 (D.basis m)).1 n = if n = m then x.1 m else 0 := fun m _ => by
    change x.1 m * (D.cast 𝕜 (D.basis m)).1 n = _
    by_cases hm : m ∈ D.red
    · rw [ProductData.cast_apply, ProductData.basis_apply hm]; split_ifs <;> simp
    · rw [not_not.1 fun h : x.1 m ≠ 0 => hm (D.adm_red x.2 h), zero_mul, ite_self]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  split_ifs with h1
  · exact restrOver_of_mem x (Finset.mem_coe.2 h1)
  · exact restrOver_of_notMem x fun h2 => h1 (Finset.mem_coe.1 h2)

end Conv

/-! ## 2. The product without contractions -/

variable {O : Type*} (V : Vars O) (K : ℝ≥0) (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]

/-- The series of the second completion with the product without contractions. -/
abbrev Vars.NormOver := (V.dataNorm K).over 𝕜

/-- The two algebras have the same elements. -/
def toNormOver : V.HatOver K 𝕜 ≃ₗ[𝕜] V.NormOver K 𝕜 where
  toFun f := ⟨f.1, f.2⟩
  invFun f := ⟨f.1, f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {V K 𝕜}

/-- **The normally ordered product** `:f g:`: the terms of `f g` without contractions. -/
def HatOver.nprod (f g : V.HatOver K 𝕜) : V.HatOver K 𝕜 := (toNormOver V K 𝕜).symm (toNormOver V K 𝕜 f * toNormOver V K 𝕜 g)

namespace HatOver

theorem nprod_apply (f g : V.HatOver K 𝕜) (n : Mon O) : (nprod f g).1 n = ∑ᶠ p : Mon O × Mon O, f.1 p.1 * g.1 p.2 * (V.cNorm p.1 p.2 n : 𝕜) := rfl

theorem toNorm_nprod (f g : V.HatOver K 𝕜) : toNormOver V K 𝕜 (nprod f g) = toNormOver V K 𝕜 f * toNormOver V K 𝕜 g := rfl

theorem nprod_assoc (f g h : V.HatOver K 𝕜) : nprod (nprod f g) h = nprod f (nprod g h) := (toNormOver V K 𝕜).injective (mul_assoc (toNormOver V K 𝕜 f) (toNormOver V K 𝕜 g) (toNormOver V K 𝕜 h))

theorem toNorm_one : toNormOver V K 𝕜 1 = 1 := by
  classical
  refine Subtype.ext (funext fun n => ?_)
  change (1 : V.HatOver K 𝕜).1 n = _
  rw [HatOver.one_apply]
  change _ = ((V.dataNorm K).cast 𝕜 1).1 n
  rw [ProductData.cast_apply]
  refine Eq.trans ?_ (congrArg (Rat.cast : ℚ → 𝕜) (ProductData.basis_apply (V.dataNorm K).one_mem n)).symm
  split_ifs with h1 h2 h2
  · exact Rat.cast_one.symm
  · exact absurd h1 h2
  · exact absurd h2 h1
  · exact Rat.cast_zero.symm

theorem one_nprod (f : V.HatOver K 𝕜) : nprod 1 f = f := (toNormOver V K 𝕜).injective (by rw [toNorm_nprod, toNorm_one, one_mul])
theorem nprod_one (f : V.HatOver K 𝕜) : nprod f 1 = f := (toNormOver V K 𝕜).injective (by rw [toNorm_nprod, toNorm_one, mul_one])

/-- A monomial of a normally ordered product is the sum of monomials of the factors. -/
theorem exists_of_nprod_ne {f g : V.HatOver K 𝕜} {n : Mon O} (h : (nprod f g).1 n ≠ 0) : ∃ m m', f.1 m ≠ 0 ∧ g.1 m' ≠ 0 ∧ n.h = m.h + m'.h ∧ Contr m m' n := by
  obtain ⟨m, hm, m', hm', hc⟩ := ProductData.support_mulOver_subset (D := V.dataNorm K) f.1 g.1 h
  exact ⟨m, m', hm, hm', (Vars.cNorm_ne hc).1, Vars.exists_contraction (Vars.cNorm_ne hc).2⟩

theorem oGe_nprod {j k : ℤ} {f g : V.HatOver K 𝕜} (hf : f ∈ oGe 𝕜 (V.dataHat K) j) (hg : g ∈ oGe 𝕜 (V.dataHat K) k) : nprod f g ∈ oGe 𝕜 (V.dataHat K) (j + k) := fun n hn => by
  obtain ⟨m, m', h1, h2, h, -⟩ := exists_of_nprod_ne hn
  have := hf m h1
  have := hg m' h2
  omega

/-- **Without possible contractions the two products agree.** -/
theorem mul_eq_nprod {f g : V.HatOver K 𝕜} (h : (∀ m, f.1 m ≠ 0 → m.p = 0) ∨ ∀ m, g.1 m ≠ 0 → m.q = 0) : f * g = nprod f g := HatOver.ext fun n => by
  rw [HatOver.mul_apply, nprod_apply]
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
theorem mul_sub_nprod_mem {j k : ℤ} {f g : V.HatOver K 𝕜} (hf : f ∈ oGe 𝕜 (V.dataHat K) j) (hg : g ∈ oGe 𝕜 (V.dataHat K) k) : f * g - nprod f g ∈ oGe 𝕜 (V.dataHat K) (j + k + 1) := fun n hn => by
  by_contra h
  refine hn (sub_eq_zero.2 ?_)
  rw [HatOver.mul_apply, nprod_apply]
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

variable (V K 𝕜) in
/-- `f ↦ (-1)^{a |f|} f`. -/
def gr (a : ZMod 2) : V.HatOver K 𝕜 →+* V.HatOver K 𝕜 := if a = 0 then RingHom.id _ else (parityOver V K 𝕜).σ

theorem gr_apply (a : ZMod 2) (f : V.HatOver K 𝕜) (m : Mon O) : (gr V K 𝕜 a f).1 m = chi 𝕜 (a * V.mpar m) * f.1 m := by
  obtain rfl | rfl := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a
  · rw [gr, if_pos rfl, zero_mul, chi_zero, one_mul]; rfl
  · rw [gr, if_neg (by decide), one_mul]; rfl

theorem gr_zero (f : V.HatOver K 𝕜) : HatOver.gr V K 𝕜 0 f = f := HatOver.ext fun m => by
  rw [gr_apply, zero_mul, chi_zero, one_mul]

theorem gr_gr (a b : ZMod 2) (f : V.HatOver K 𝕜) : gr V K 𝕜 a (gr V K 𝕜 b f) = gr V K 𝕜 b (gr V K 𝕜 a f) := HatOver.ext fun m => by
  simp only [gr_apply]; ring

theorem gr_self (a : ZMod 2) (f : V.HatOver K 𝕜) : gr V K 𝕜 a (gr V K 𝕜 a f) = f := HatOver.ext fun m => by
  rw [gr_apply, gr_apply, ← mul_assoc, chi_mul_self, one_mul]

theorem gr_ne {a : ZMod 2} {f : V.HatOver K 𝕜} {m : Mon O} (h : (gr V K 𝕜 a f).1 m ≠ 0) : f.1 m ≠ 0 := by
  rw [gr_apply] at h; exact right_ne_zero_of_mul h

/-- `g` is homogeneous of the parity `a`. -/
def Par (a : ZMod 2) (g : V.HatOver K 𝕜) : Prop := ∀ m, g.1 m ≠ 0 → V.mpar m = a

theorem Par.gr {a : ZMod 2} {g : V.HatOver K 𝕜} (h : Par a g) (b : ZMod 2) : gr V K 𝕜 b g = chi 𝕜 (b * a) • g := HatOver.ext fun m => by
  rw [gr_apply]
  change _ = chi 𝕜 (b * a) * g.1 m
  by_cases h0 : g.1 m = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [h m h0]

theorem par_of_grade_eq {g : V.HatOver K 𝕜} (h : HatOver.grade g = g) : Par 0 g := fun m hm => by
  have h1 := congrArg (fun f : V.HatOver K 𝕜 => f.1 m) h
  change chi 𝕜 (V.mpar m) * g.1 m = g.1 m at h1
  obtain e | e := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (V.mpar m)
  · exact e
  · rw [e, chi_one] at h1
    rw [neg_one_mul] at h1
    exact absurd (neg_eq_self.1 h1) hm

/-- **The normally ordered product is graded-commutative.** -/
theorem nprod_comm {a : ZMod 2} {g : V.HatOver K 𝕜} (h : Par a g) (f : V.HatOver K 𝕜) : nprod g f = nprod (gr V K 𝕜 a f) g := HatOver.ext fun n => by
  rw [nprod_apply, nprod_apply, ← finsum_comp_equiv (Equiv.prodComm (Mon O) (Mon O))]
  refine finsum_congr fun p => ?_
  change g.1 p.2 * f.1 p.1 * (V.cNorm p.2 p.1 n : 𝕜) = (HatOver.gr V K 𝕜 a f).1 p.1 * g.1 p.2 * (V.cNorm p.1 p.2 n : 𝕜)
  rw [gr_apply]
  by_cases h1 : g.1 p.2 = 0
  · rw [h1]; ring
  rw [← h _ h1, Vars.cNorm, Vars.cNorm, add_comm p.2.h]
  split_ifs with e
  · rw [Vars.c_swap (show n.h ≤ p.2.h + p.1.h by omega)]; unfold chi; push_cast; ring
  · simp

theorem Par.nprod_comm {g : V.HatOver K 𝕜} (h : Par 0 g) (f : V.HatOver K 𝕜) : nprod g f = nprod f g := by
  rw [HatOver.nprod_comm h, gr_zero]

/-- The letters `q_o` which do not occur in the factors do not occur in the normally ordered product. -/
theorem _root_.SFT.Weyl.HasNoQ.nprod {s : Set O} {f g : V.HatOver K 𝕜} (hf : HasNoQ s f) (hg : HasNoQ s g) : HasNoQ s (nprod f g) := fun n hn o ho => by
  obtain ⟨m, m', h1, h2, -, Z, h3, -⟩ := exists_of_nprod_ne hn
  have h4 := congrArg (fun q : O →₀ ℕ => q o) h3
  simp only [Finsupp.add_apply, hf _ h1 o ho, hg _ h2 o ho] at h4
  omega

end HatOver
end SFT.Weyl
