import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finite.Prod
import Mathlib.Tactic.Ring

/-!
# Completed algebras given by structure constants

The algebra of a symplectic field theory (Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, arXiv math/0010059, 2.2) consists of infinite series of monomials. This file has the general part of its construction.

* **`ProductData I`**: structure constants `c i j k` on an index set `I`, for which each product of two basis elements is a finite sum and the associative law holds, and a family `Adm` of admissible supports such that the coefficients of the product of two series with admissible supports are finite sums, and the support of the product is admissible.
* `ProductData.completion`: the `ℚ`-vector space of the functions `I → ℚ` with admissible support.
* `ProductData.instRing`, `ProductData.instAlgebra`: **the completion is an associative `ℚ`-algebra** for `(f g)(n) = ∑_{i,j} f(i) g(j) c(i,j;n)`.
* `ProductData.basis`: the basis elements, with `basis_mul_apply`, `mul_basis_apply`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function

/-- Structure constants of an algebra with the basis `I`, together with a family of admissible supports for infinite series. -/
structure ProductData (I : Type*) where
  /-- the coefficient of `k` in the product `i j` -/
  c : I → I → I → ℚ
  /-- the index of the unit -/
  one : I
  /-- the indices which occur in series -/
  red : Set I
  /-- the admissible supports -/
  Adm : Set I → Prop
  adm_empty : Adm ∅
  adm_mono : ∀ {s t}, s ⊆ t → Adm t → Adm s
  adm_union : ∀ {s t}, Adm s → Adm t → Adm (s ∪ t)
  adm_singleton : ∀ {i}, i ∈ red → Adm {i}
  one_mem : one ∈ red
  adm_red : ∀ {s}, Adm s → s ⊆ red
  row_finite : ∀ i j, {k | c i j k ≠ 0}.Finite
  pair_finite : ∀ {s t}, Adm s → Adm t → ∀ n, {p : I × I | p.1 ∈ s ∧ p.2 ∈ t ∧ c p.1 p.2 n ≠ 0}.Finite
  adm_mul : ∀ {s t}, Adm s → Adm t → Adm {n | ∃ i ∈ s, ∃ j ∈ t, c i j n ≠ 0}
  assoc : ∀ i j k n, ∑ᶠ m, c i j m * c m k n = ∑ᶠ m, c j k m * c i m n
  one_c : ∀ j ∈ red, ∀ n, c one j n = open Classical in if n = j then 1 else 0
  c_one : ∀ j ∈ red, ∀ n, c j one n = open Classical in if n = j then 1 else 0

namespace ProductData

variable {I : Type*} (D : ProductData I)

/-- The series with admissible support. -/
def completion : Submodule ℚ (I → ℚ) where
  carrier := {f | D.Adm (support f)}
  add_mem' hf hg := D.adm_mono (support_add _ _) (D.adm_union hf hg)
  zero_mem' := by simpa using D.adm_empty
  smul_mem' a f hf := D.adm_mono (support_const_smul_subset a f) hf

variable {D}

/-- The coefficients of the product of two series. -/
def mulFun (D : ProductData I) (f g : I → ℚ) (n : I) : ℚ := ∑ᶠ p : I × I, f p.1 * g p.2 * D.c p.1 p.2 n

theorem mul_support_finite {f g : I → ℚ} (hf : f ∈ D.completion) (hg : g ∈ D.completion) (n : I) :
    (support fun p : I × I => f p.1 * g p.2 * D.c p.1 p.2 n).Finite := by
  refine (D.pair_finite hf hg n).subset fun p hp => ?_
  simp only [mem_support, ne_eq, mul_eq_zero, not_or] at hp
  exact ⟨hp.1.1, hp.1.2, hp.2⟩

theorem support_mulFun_subset (f g : I → ℚ) :
    support (D.mulFun f g) ⊆ {n | ∃ i ∈ support f, ∃ j ∈ support g, D.c i j n ≠ 0} := by
  intro n hn
  obtain ⟨p, hp⟩ := not_forall.1 fun h => hn (finsum_eq_zero_of_forall_eq_zero h)
  simp only [mul_eq_zero, not_or] at hp
  exact ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2⟩

theorem mulFun_mem {f g : I → ℚ} (hf : f ∈ D.completion) (hg : g ∈ D.completion) :
    D.mulFun f g ∈ D.completion :=
  D.adm_mono (support_mulFun_subset f g) (D.adm_mul hf hg)

theorem add_mulFun {f f' g : I → ℚ} (hf : f ∈ D.completion) (hf' : f' ∈ D.completion) (hg : g ∈ D.completion) :
    D.mulFun (f + f') g = D.mulFun f g + D.mulFun f' g := by
  funext n
  simp only [mulFun, Pi.add_apply]
  rw [← finsum_add_distrib (mul_support_finite hf hg n) (mul_support_finite hf' hg n)]
  exact finsum_congr fun p => by ring

theorem mulFun_add {f g g' : I → ℚ} (hf : f ∈ D.completion) (hg : g ∈ D.completion) (hg' : g' ∈ D.completion) :
    D.mulFun f (g + g') = D.mulFun f g + D.mulFun f g' := by
  funext n
  simp only [mulFun, Pi.add_apply]
  rw [← finsum_add_distrib (mul_support_finite hf hg n) (mul_support_finite hf hg' n)]
  exact finsum_congr fun p => by ring

theorem smul_mulFun (a : ℚ) (f g : I → ℚ) : D.mulFun (a • f) g = a • D.mulFun f g := by
  funext n
  simp only [mulFun, Pi.smul_apply, smul_eq_mul]
  rw [← smul_eq_mul, smul_finsum]
  exact finsum_congr fun p => by simp only [smul_eq_mul]; ring

theorem mulFun_smul (a : ℚ) (f g : I → ℚ) : D.mulFun f (a • g) = a • D.mulFun f g := by
  funext n
  simp only [mulFun, Pi.smul_apply, smul_eq_mul]
  rw [← smul_eq_mul, smul_finsum]
  exact finsum_congr fun p => by simp only [smul_eq_mul]; ring

/-- **The associative law for series.** -/
theorem mulFun_assoc {f g h : I → ℚ} (hf : f ∈ D.completion) (hg : g ∈ D.completion) (hh : h ∈ D.completion) :
    D.mulFun (D.mulFun f g) h = D.mulFun f (D.mulFun g h) := by
  funext n
  -- both sides are sums over the quadruples `(i, j, k, m)`
  have hL : D.mulFun (D.mulFun f g) h n =
      ∑ᶠ t : I × I × I, f t.1 * g t.2.1 * h t.2.2 * ∑ᶠ m, D.c t.1 t.2.1 m * D.c m t.2.2 n := by
    let F : (I × I) × (I × I) → ℚ := fun q => f q.2.1 * g q.2.2 * D.c q.2.1 q.2.2 q.1.1 * (h q.1.2 * D.c q.1.1 q.1.2 n)
    have hF : (support F).Finite := by
      refine ((D.pair_finite (D.adm_mul hf hg) hh n).biUnion fun p _ =>
        (Set.finite_singleton p).prod (D.pair_finite hf hg p.1)).subset fun q hq => ?_
      simp only [F, mem_support, ne_eq, mul_eq_zero, not_or] at hq
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := hq
      exact Set.mem_biUnion (x := q.1) ⟨⟨_, h1, _, h2, h3⟩, h4, h5⟩ ⟨rfl, h1, h2, h3⟩
    let e : (I × I × I) × I ≃ (I × I) × (I × I) :=
      { toFun := fun t => ((t.2, t.1.2.2), (t.1.1, t.1.2.1)), invFun := fun q => ((q.2.1, q.2.2, q.1.2), q.1.1)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    calc D.mulFun (D.mulFun f g) h n = ∑ᶠ p : I × I, ∑ᶠ r : I × I, F (p, r) := finsum_congr fun p => by
          rw [mul_assoc]
          exact finsum_mul' _ _ (mul_support_finite hf hg p.1)
      _ = ∑ᶠ q, F q := (finsum_curry F hF).symm
      _ = ∑ᶠ t, F (e t) := (finsum_comp_equiv e).symm
      _ = ∑ᶠ t : I × I × I, ∑ᶠ m, F (e (t, m)) := finsum_curry (fun t => F (e t)) (hF.preimage e.injective.injOn)
      _ = _ := finsum_congr fun t => by
          rw [mul_finsum' _ _ ((D.row_finite t.1 t.2.1).subset fun m hm => left_ne_zero_of_mul hm)]
          exact finsum_congr fun m => by simp only [F, e, Equiv.coe_fn_mk]; ring
  have hR : D.mulFun f (D.mulFun g h) n =
      ∑ᶠ t : I × I × I, f t.1 * g t.2.1 * h t.2.2 * ∑ᶠ m, D.c t.2.1 t.2.2 m * D.c t.1 m n := by
    let F : (I × I) × (I × I) → ℚ := fun q => g q.2.1 * h q.2.2 * D.c q.2.1 q.2.2 q.1.2 * (f q.1.1 * D.c q.1.1 q.1.2 n)
    have hF : (support F).Finite := by
      refine ((D.pair_finite hf (D.adm_mul hg hh) n).biUnion fun p _ =>
        (Set.finite_singleton p).prod (D.pair_finite hg hh p.2)).subset fun q hq => ?_
      simp only [F, mem_support, ne_eq, mul_eq_zero, not_or] at hq
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := hq
      exact Set.mem_biUnion (x := q.1) ⟨h4, ⟨_, h1, _, h2, h3⟩, h5⟩ ⟨rfl, h1, h2, h3⟩
    let e : (I × I × I) × I ≃ (I × I) × (I × I) :=
      { toFun := fun t => ((t.1.1, t.2), (t.1.2.1, t.1.2.2)), invFun := fun q => ((q.1.1, q.2.1, q.2.2), q.1.2)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    calc D.mulFun f (D.mulFun g h) n = ∑ᶠ p : I × I, ∑ᶠ r : I × I, F (p, r) := finsum_congr fun p => by
          rw [mul_comm (f p.1), mul_assoc]
          exact finsum_mul' _ _ (mul_support_finite hg hh p.2)
      _ = ∑ᶠ q, F q := (finsum_curry F hF).symm
      _ = ∑ᶠ t, F (e t) := (finsum_comp_equiv e).symm
      _ = ∑ᶠ t : I × I × I, ∑ᶠ m, F (e (t, m)) := finsum_curry (fun t => F (e t)) (hF.preimage e.injective.injOn)
      _ = _ := finsum_congr fun t => by
          rw [mul_finsum' _ _ ((D.row_finite t.2.1 t.2.2).subset fun m hm => left_ne_zero_of_mul hm)]
          exact finsum_congr fun m => by simp only [F, e, Equiv.coe_fn_mk]; ring
  rw [hL, hR]
  exact finsum_congr fun t => by rw [D.assoc]

open Classical in
/-- The basis element of an index; it is `0` for the indices which do not occur in series. -/
def basis (D : ProductData I) (i : I) : D.completion :=
  if h : i ∈ D.red then ⟨Pi.single i 1, D.adm_mono Pi.support_single_subset (D.adm_singleton h)⟩ else 0

open Classical in
theorem basis_apply {i : I} (hi : i ∈ D.red) (n : I) : (D.basis i).1 n = if n = i then 1 else 0 := by
  simp [basis, hi, Pi.single_apply]

theorem basis_of_notMem {i : I} (hi : i ∉ D.red) : D.basis i = 0 := by simp [basis, hi]

theorem finsum_eq_mem_of_support {α M : Type*} [AddCommMonoid M] {f : α → M} {s : Set α} (h : support f ⊆ s) :
    ∑ᶠ a, f a = ∑ᶠ a ∈ s, f a :=
  finsum_congr fun a => by
    by_cases ha : a ∈ s
    · simp [ha]
    · simp [ha, notMem_support.1 fun h' => ha (h h')]

theorem mulFun_basis_left {i : I} (hi : i ∈ D.red) (f : I → ℚ) (n : I) :
    D.mulFun (D.basis i).1 f n = ∑ᶠ j, f j * D.c i j n := by
  classical
  have h : (support fun p : I × I => (D.basis i).1 p.1 * f p.2 * D.c p.1 p.2 n) ⊆ Set.range (Prod.mk i) := by
    intro p hp
    simp only [mem_support, ne_eq, mul_eq_zero, not_or, basis_apply hi] at hp
    exact ⟨p.2, Prod.ext (by by_contra h; exact hp.1.1 (if_neg (Ne.symm h))) rfl⟩
  rw [mulFun, finsum_eq_mem_of_support h, finsum_mem_range (Prod.mk_right_injective i)]
  exact finsum_congr fun j => by simp [basis_apply hi]

theorem mulFun_basis_right {i : I} (hi : i ∈ D.red) (f : I → ℚ) (n : I) :
    D.mulFun f (D.basis i).1 n = ∑ᶠ j, f j * D.c j i n := by
  classical
  have h : (support fun p : I × I => f p.1 * (D.basis i).1 p.2 * D.c p.1 p.2 n) ⊆ Set.range (fun j => (j, i)) := by
    intro p hp
    simp only [mem_support, ne_eq, mul_eq_zero, not_or, basis_apply hi] at hp
    exact ⟨p.1, Prod.ext rfl (by by_contra h; exact hp.1.2 (if_neg (Ne.symm h)))⟩
  rw [mulFun, finsum_eq_mem_of_support h, finsum_mem_range (Prod.mk_left_injective i)]
  exact finsum_congr fun j => by simp [basis_apply hi]

theorem one_mulFun {f : I → ℚ} (hf : f ∈ D.completion) : D.mulFun (D.basis D.one).1 f = f := by
  classical
  funext n
  rw [mulFun_basis_left D.one_mem, finsum_eq_single _ n]
  · by_cases h : f n = 0
    · simp [h]
    · simp [D.one_c n (D.adm_red hf h)]
  · intro j hj
    by_cases h : f j = 0
    · simp [h]
    · simp [D.one_c j (D.adm_red hf h), hj.symm]

theorem mulFun_one {f : I → ℚ} (hf : f ∈ D.completion) : D.mulFun f (D.basis D.one).1 = f := by
  classical
  funext n
  rw [mulFun_basis_right D.one_mem, finsum_eq_single _ n]
  · by_cases h : f n = 0
    · simp [h]
    · simp [D.c_one n (D.adm_red hf h)]
  · intro j hj
    by_cases h : f j = 0
    · simp [h]
    · simp [D.c_one j (D.adm_red hf h), hj.symm]

instance : Mul D.completion := ⟨fun f g => ⟨D.mulFun f.1 g.1, mulFun_mem f.2 g.2⟩⟩
instance : One D.completion := ⟨D.basis D.one⟩

/-- **The completed algebra is a ring.** -/
instance instRing : Ring D.completion where
  __ := (inferInstance : AddCommGroup D.completion)
  mul := (· * ·)
  one := 1
  mul_assoc f g h := Subtype.ext (mulFun_assoc f.2 g.2 h.2)
  one_mul f := Subtype.ext (one_mulFun f.2)
  mul_one f := Subtype.ext (mulFun_one f.2)
  left_distrib f g h := Subtype.ext (mulFun_add f.2 g.2 h.2)
  right_distrib f g h := Subtype.ext (add_mulFun f.2 g.2 h.2)
  zero_mul f := Subtype.ext (show D.mulFun 0 f.1 = 0 by simpa using smul_mulFun (D := D) 0 0 f.1)
  mul_zero f := Subtype.ext (show D.mulFun f.1 0 = 0 by simpa using mulFun_smul (D := D) 0 f.1 0)

instance instAlgebra : Algebra ℚ D.completion :=
  Algebra.ofModule (fun a f g => Subtype.ext (smul_mulFun a f.1 g.1)) (fun a f g => Subtype.ext (mulFun_smul a f.1 g.1))

theorem one_def : (1 : D.completion) = D.basis D.one := rfl

/-- The coefficients of a product. -/
theorem mul_apply (f g : D.completion) (n : I) : (f * g).1 n = ∑ᶠ p : I × I, f.1 p.1 * g.1 p.2 * D.c p.1 p.2 n := rfl

theorem basis_mul_apply {i : I} (hi : i ∈ D.red) (f : D.completion) (n : I) :
    (D.basis i * f).1 n = ∑ᶠ j, f.1 j * D.c i j n := mulFun_basis_left hi f.1 n

theorem mul_basis_apply {i : I} (hi : i ∈ D.red) (f : D.completion) (n : I) :
    (f * D.basis i).1 n = ∑ᶠ j, f.1 j * D.c j i n := mulFun_basis_right hi f.1 n

/-- The structure constants are the coefficients of the products of basis elements. -/
theorem basis_mul_basis_apply {i j : I} (hi : i ∈ D.red) (hj : j ∈ D.red) (n : I) :
    (D.basis i * D.basis j).1 n = D.c i j n := by
  classical
  rw [basis_mul_apply hi, finsum_eq_single _ j]
  · simp [basis_apply hj]
  · intro k hk; simp [basis_apply hj, hk]

end ProductData

end SFT.Weyl
