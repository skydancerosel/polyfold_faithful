import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Topology.Algebra.Polynomial
import SFT.PeriodicOrbit

/-!
# The signs of `det(1 - A^k)`

**Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.3**: how the sign of `det(1 - A^k)` depends on `k`
and on the number `e` of the eigenvalues of `A` in `(-1, 0)`.

## Main results

* **`det_one_sub_pow_odd`**: `det(1 - A^k) det(1 - A) > 0` for `k` odd.
* **`det_one_sub_pow_even`**: `(-1)^e det(1 - A^k) det(1 - A) > 0` for `k` even and `det A > 0`.
* `monic_sign`: the sign of a monic real polynomial at `x` is `(-1)^{#{roots > x}}`.
-/

set_option autoImplicit false

open Polynomial Module Filter

noncomputable section

namespace SFT

/-! ### The product over the roots of unity -/

section Roots

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `det(1 - z M)`, `z ∈ ℂ`. -/
def revDet (M : Matrix ι ι ℝ) (z : ℂ) : ℂ := (1 - z • M.map (algebraMap ℝ ℂ)).det

theorem revDet_conj (M : Matrix ι ι ℝ) (z : ℂ) : revDet M (starRingEnd ℂ z) = starRingEnd ℂ (revDet M z) := by
  rw [revDet, revDet, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

theorem revDet_ofReal (M : Matrix ι ι ℝ) (x : ℝ) : revDet M x = ((1 - x • M).det : ℝ) := by
  have h := RingHom.map_det (algebraMap ℝ ℂ) (1 - x • M)
  refine Eq.trans ?_ h.symm
  rw [revDet]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

/-- `det(1 - M^k) = ∏_{ζ^k = 1} det(1 - ζ M)`. -/
theorem det_one_sub_pow (M : Matrix ι ι ℝ) {k : ℕ} (hk : 0 < k) :
    (((1 - M ^ k).det : ℝ) : ℂ) = ∏ ζ ∈ nthRootsFinset k (1 : ℂ), revDet M ζ := by
  have hζ := Complex.isPrimitiveRoot_exp k hk.ne'
  have hC : IsPrimitiveRoot (C (Complex.exp (2 * Real.pi * Complex.I / k))) k := hζ.map_of_injective C_injective
  let N : Matrix ι ι ℂ := M.map (algebraMap ℝ ℂ)
  let f : ℂ[X] →* ℂ := Matrix.detMonoidHom.comp (aeval N : ℂ[X] →ₐ[ℂ] Matrix ι ι ℂ).toRingHom.toMonoidHom
  have hf : ∀ p, f p = (aeval N p).det := fun _ => rfl
  have h1 : (1 - X ^ k : ℂ[X]) = ∏ ζ ∈ nthRootsFinset k (1 : ℂ), (1 - C ζ * X) := by
    have h2 := hC.pow_sub_pow_eq_prod_sub_mul (1 : ℂ[X]) (X : ℂ[X]) hk
    rw [one_pow] at h2
    rw [h2]
    refine (Finset.prod_nbij C (fun ζ h => ?_) C_injective.injOn (fun p h => ?_) fun _ _ => rfl).symm
    · rw [mem_nthRootsFinset hk] at h ⊢; rw [← C_pow, h, C_1]
    · have h3 : p ^ k = 1 := (mem_nthRootsFinset hk _).1 h
      have h4 : IsUnit p := IsUnit.of_pow_eq_one h3 hk.ne'
      obtain ⟨z, -, rfl⟩ := Polynomial.isUnit_iff.1 h4
      refine ⟨z, ?_, rfl⟩
      rw [Finset.mem_coe, mem_nthRootsFinset hk]
      refine C_injective ?_
      rw [C_pow, h3, C_1]
  have h2 := congrArg f h1
  rw [map_prod, hf, map_sub, map_one, map_pow, aeval_X] at h2
  have h3 : (((1 - M ^ k).det : ℝ) : ℂ) = (1 - N ^ k).det := by
    have h := RingHom.map_det (algebraMap ℝ ℂ) (1 - M ^ k)
    refine h.trans ?_
    rw [RingHom.map_sub, RingHom.map_one, map_pow]; rfl
  rw [h3, h2]
  refine Finset.prod_congr rfl fun ζ _ => ?_
  rw [hf, map_sub, map_one, map_mul, aeval_C, aeval_X, revDet, Algebra.smul_def]

/-- The roots of unity which are not real contribute a positive factor. -/
theorem prod_nonreal (M : Matrix ι ι ℝ) (k : ℕ) (hk : 0 < k) (h0 : (1 - M ^ k).det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∏ ζ ∈ (nthRootsFinset k (1 : ℂ)).filter fun ζ => ζ.im ≠ 0, revDet M ζ = c := by
  classical
  have hmem : ∀ ζ : ℂ, ζ ∈ nthRootsFinset k (1 : ℂ) ↔ ζ ^ k = 1 := fun ζ => mem_nthRootsFinset hk _
  have hne : ∀ ζ ∈ nthRootsFinset k (1 : ℂ), revDet M ζ ≠ 0 := fun ζ hζ h => h0 <| by
    have h1 := det_one_sub_pow M hk
    rw [Finset.prod_eq_zero hζ h] at h1
    exact_mod_cast h1
  set R := nthRootsFinset k (1 : ℂ)
  have hsplit : R.filter (fun ζ => ζ.im ≠ 0) = R.filter (fun ζ => 0 < ζ.im) ∪ R.filter fun ζ => ζ.im < 0 := by
    ext ζ; simp only [Finset.mem_filter, Finset.mem_union, ← and_or_left, ne_iff_gt_or_lt]
  have hdisj : Disjoint (R.filter (fun ζ => 0 < ζ.im)) (R.filter fun ζ => ζ.im < 0) :=
    Finset.disjoint_filter.2 fun ζ _ h1 h2 => lt_asymm h1 h2
  have hconj : ∏ ζ ∈ R.filter (fun ζ => ζ.im < 0), revDet M ζ =
      ∏ ζ ∈ R.filter (fun ζ => 0 < ζ.im), starRingEnd ℂ (revDet M ζ) := by
    refine Finset.prod_nbij' (starRingEnd ℂ) (starRingEnd ℂ) (fun ζ h => ?_) (fun ζ h => ?_)
      (fun _ _ => Complex.conj_conj _) (fun _ _ => Complex.conj_conj _) fun ζ _ => ?_
    · rw [Finset.mem_filter, hmem] at h ⊢
      exact ⟨by rw [← map_pow, h.1, map_one], by rw [Complex.conj_im]; linarith [h.2]⟩
    · rw [Finset.mem_filter, hmem] at h ⊢
      exact ⟨by rw [← map_pow, h.1, map_one], by rw [Complex.conj_im]; linarith [h.2]⟩
    · rw [revDet_conj, Complex.conj_conj]
  refine ⟨∏ ζ ∈ R.filter (fun ζ => 0 < ζ.im), Complex.normSq (revDet M ζ), Finset.prod_pos fun ζ hζ =>
    Complex.normSq_pos.2 (hne ζ (Finset.mem_filter.1 hζ).1), ?_⟩
  rw [hsplit, Finset.prod_union hdisj, hconj, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun ζ _ => Complex.mul_conj _

/-- The real roots of unity are `1` and, for `k` even, `-1`. -/
theorem real_roots (k : ℕ) (hk : 0 < k) : (nthRootsFinset k (1 : ℂ)).filter (fun ζ => ¬ ζ.im ≠ 0) =
    if Even k then {1, -1} else {1} := by
  ext ζ
  rw [Finset.mem_filter, mem_nthRootsFinset hk, not_not]
  have key : ζ.im = 0 → ζ ^ k = 1 → ζ = 1 ∨ ζ = -1 := fun h1 h2 => by
    have h3 : ζ = (ζ.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im, h1])
    rw [h3] at h2 ⊢
    have h4 : ζ.re ^ k = 1 := by exact_mod_cast h2
    rcases (pow_eq_one_iff_of_ne_zero hk.ne').1 h4 with h5 | h5
    · left; rw [h5, Complex.ofReal_one]
    · right; rw [h5.1]; push_cast; rfl
  split_ifs with he
  · rw [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => key h.2 h.1, ?_⟩
    rintro (rfl | rfl)
    · simp
    · simp [he.neg_one_pow]
  · rw [Finset.mem_singleton]
    refine ⟨fun h => (key h.2 h.1).resolve_right ?_, fun h => by simp [h]⟩
    rintro rfl
    rw [(Nat.not_even_iff_odd.1 he).neg_one_pow] at h
    norm_num at h

theorem matrix_odd (M : Matrix ι ι ℝ) {k : ℕ} (hk : Odd k) (h0 : (1 - M ^ k).det ≠ 0) :
    0 < (1 - M ^ k).det * (1 - M).det := by
  obtain ⟨c, hc, h⟩ := prod_nonreal M k hk.pos h0
  have h1 := det_one_sub_pow M hk.pos
  rw [← Finset.prod_filter_mul_prod_filter_not _ (fun ζ : ℂ => ζ.im ≠ 0), h, real_roots k hk.pos,
    if_neg (Nat.not_even_iff_odd.2 hk), Finset.prod_singleton, ← Complex.ofReal_one, revDet_ofReal, one_smul] at h1
  have h2 : (1 - M ^ k).det = c * (1 - M).det := by exact_mod_cast h1
  have h3 : (1 - M).det ≠ 0 := fun h => h0 (by rw [h2, h, mul_zero])
  rw [h2, mul_assoc]; exact mul_pos hc (mul_self_pos.2 h3)

theorem matrix_even (M : Matrix ι ι ℝ) {k : ℕ} (hk : Even k) (hk0 : 0 < k) (h0 : (1 - M ^ k).det ≠ 0) :
    0 < (1 - M ^ k).det * ((1 - M).det * (1 + M).det) := by
  obtain ⟨c, hc, h⟩ := prod_nonreal M k hk0 h0
  have h1 := det_one_sub_pow M hk0
  have e : revDet M (-1) = ((1 + M).det : ℝ) := by
    have := revDet_ofReal M (-1)
    rwa [neg_one_smul, sub_neg_eq_add, Complex.ofReal_neg, Complex.ofReal_one] at this
  have e' : revDet M 1 = ((1 - M).det : ℝ) := by
    have := revDet_ofReal M 1
    rwa [one_smul, Complex.ofReal_one] at this
  rw [← Finset.prod_filter_mul_prod_filter_not _ (fun ζ : ℂ => ζ.im ≠ 0), h, real_roots k hk0, if_pos hk,
    Finset.prod_pair (by norm_num), e, e'] at h1
  have h2 : (1 - M ^ k).det = c * ((1 - M).det * (1 + M).det) := by exact_mod_cast h1
  have h3 : (1 - M).det * (1 + M).det ≠ 0 := fun h => h0 (by rw [h2, h, mul_zero])
  rw [h2, mul_assoc]; exact mul_pos hc (mul_self_pos.2 h3)

end Roots

/-! ### The sign of a real polynomial -/

/-- A monic real polynomial without real roots is positive. -/
theorem pos_of_no_roots {g : ℝ[X]} (hg : g.Monic) (h : g.roots = 0) (x : ℝ) : 0 < g.eval x := by
  have hne : ∀ y, g.eval y ≠ 0 := fun y hy => by
    have : y ∈ g.roots := (mem_roots hg.ne_zero).2 hy
    rw [h] at this; exact Multiset.notMem_zero _ this
  rcases Nat.eq_zero_or_pos g.natDegree with h0 | h0
  · rw [hg.natDegree_eq_zero.1 h0, eval_one]; exact one_pos
  · by_contra hx
    have h1 := g.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.1 h0) (by rw [hg]; exact zero_le_one)
    obtain ⟨y, hy1, hy2⟩ := ((h1.eventually_gt_atTop 0).and (eventually_ge_atTop x)).exists
    obtain ⟨z, -, hz⟩ := intermediate_value_Icc hy2
      (f := fun x => g.eval x) g.continuousOn ⟨not_lt.1 hx, hy1.le⟩
    exact hne z hz

open Classical in
/-- **The sign of a monic real polynomial `p` at `x` is `(-1)^{#{roots > x}}`.** -/
theorem monic_sign {p : ℝ[X]} (hp : p.Monic) {x : ℝ} (hx : p.eval x ≠ 0) :
    0 < (-1 : ℝ) ^ (p.roots.filter fun r => x < r).card * p.eval x := by
  obtain ⟨g, hg, -, hg0⟩ := exists_prod_multiset_X_sub_C_mul p
  have hgm : g.Monic := by
    have h1 : (p.roots.map fun a => X - C a).prod.Monic := monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a
    exact h1.of_mul_monic_left (by rw [hg]; exact hp)
  have h2 : p.eval x = (p.roots.map fun a => x - a).prod * g.eval x := by
    conv_lhs => rw [← hg, eval_mul, eval_multiset_prod, Multiset.map_map]
    simp
  have h3 : ∀ a ∈ p.roots, a ≠ x := fun a ha h => hx (by rw [← h]; exact (mem_roots hp.ne_zero).1 ha)
  have key : ∀ s : Multiset ℝ, (∀ a ∈ s, a ≠ x) →
      0 < (-1 : ℝ) ^ (s.filter fun r => x < r).card * (s.map fun a => x - a).prod := fun s => by
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      have h4 := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
      have h5 := hs a (Multiset.mem_cons_self a s)
      rw [Multiset.map_cons, Multiset.prod_cons]
      rcases lt_or_gt_of_ne h5 with h6 | h6
      · rw [Multiset.filter_cons_of_neg _ (not_lt.2 h6.le)]
        have := mul_pos (sub_pos.2 h6) h4
        linarith
      · rw [Multiset.filter_cons_of_pos _ h6, Multiset.card_cons, pow_succ]
        have := mul_pos (sub_pos.2 h6) h4
        linarith
  rw [h2, ← mul_assoc]
  exact mul_pos (key _ h3) (pos_of_no_roots hgm hg0 x)

/-! ### Endomorphisms -/

section End

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] (A : V →ₗ[ℝ] V)

/-- **`k` odd: `det(1 - A^k)` and `det(1 - A)` have the same sign.** -/
theorem det_one_sub_pow_odd {k : ℕ} (hk : Odd k) (h0 : LinearMap.det (1 - A ^ k) ≠ 0) :
    0 < LinearMap.det (1 - A ^ k) * LinearMap.det (1 - A) := by
  let b := Module.finBasis ℝ V
  have h1 : ∀ B : V →ₗ[ℝ] V, LinearMap.det B = (LinearMap.toMatrixAlgEquiv b B).det := fun B =>
    (LinearMap.det_toMatrix b B).symm
  rw [h1, h1, map_sub, map_sub, map_one, map_pow] at *
  exact matrix_odd _ hk h0

theorem det_one_sub_pow_even' {k : ℕ} (hk : Even k) (hk0 : 0 < k) (h0 : LinearMap.det (1 - A ^ k) ≠ 0) :
    0 < LinearMap.det (1 - A ^ k) * (LinearMap.det (1 - A) * LinearMap.det (1 + A)) := by
  let b := Module.finBasis ℝ V
  have h1 : ∀ B : V →ₗ[ℝ] V, LinearMap.det B = (LinearMap.toMatrixAlgEquiv b B).det := fun B =>
    (LinearMap.det_toMatrix b B).symm
  rw [h1, h1, h1, map_sub, map_sub, map_add, map_one, map_pow] at *
  exact matrix_even _ hk hk0 h0

theorem eval_charpoly_det (x : ℝ) : A.charpoly.eval x = LinearMap.det (x • 1 - A) := by
  let b := Module.finBasis ℝ V
  rw [← LinearMap.charpoly_toMatrix A b, Matrix.eval_charpoly, ← LinearMap.det_toMatrix b, map_sub, map_smul,
    LinearMap.toMatrix_one, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

/-- If `det A > 0` and `-1` is not an eigenvalue, the sign of `det(1 + A)` is `(-1)^e`, `e` the number of the
eigenvalues in `(-1, 0)` with multiplicity. -/
theorem sign_det_one_add (hA : 0 < LinearMap.det A) (hV : Even (finrank ℝ V)) (h : LinearMap.det (1 + A) ≠ 0) :
    0 < (-1 : ℝ) ^ numNeg A * LinearMap.det (1 + A) := by
  classical
  have hneg : ∀ B : V →ₗ[ℝ] V, LinearMap.det (-B) = LinearMap.det B := fun B => by
    rw [← neg_one_smul ℝ B, LinearMap.det_smul, hV.neg_one_pow, one_mul]
  have e1 : A.charpoly.eval (-1) = LinearMap.det (1 + A) := by
    rw [eval_charpoly_det, ← hneg (1 + A)]; congr 1; module
  have e0 : A.charpoly.eval 0 = LinearMap.det A := by
    rw [eval_charpoly_det, ← hneg A]; congr 1; module
  have hm := A.charpoly_monic
  have s1 := monic_sign hm (x := -1) (by rw [e1]; exact h)
  have s0 := monic_sign hm (x := 0) (by rw [e0]; exact hA.ne')
  rw [e1] at s1
  rw [e0] at s0
  have hev : Even (A.charpoly.roots.filter fun r => 0 < r).card := by
    by_contra h1
    rw [(Nat.not_even_iff_odd.1 h1).neg_one_pow] at s0; linarith
  have hsplit : (A.charpoly.roots.filter fun r => -1 < r).card =
      numNeg A + (A.charpoly.roots.filter fun r => 0 < r).card := by
    have h1 := Multiset.filter_add_not (fun r : ℝ => r < 0) (A.charpoly.roots.filter fun r => -1 < r)
    have h2 := congrArg Multiset.card h1
    rw [Multiset.card_add, Multiset.filter_filter, Multiset.filter_filter] at h2
    rw [← h2, numNeg]
    congr 2
    · refine Multiset.filter_congr fun r _ => ?_
      exact and_comm
    · refine Multiset.filter_congr fun r hr => ?_
      have hr0 : r ≠ 0 := fun h3 => hA.ne' <| by
        have h4 : A.charpoly.eval r = 0 := (mem_roots hm.ne_zero).1 hr
        rwa [h3, e0] at h4
      constructor
      · exact fun h3 => lt_of_le_of_ne (not_lt.1 h3.1) hr0.symm
      · exact fun h3 => ⟨not_lt.2 h3.le, by linarith⟩
  rwa [hsplit, pow_add, hev.neg_one_pow, mul_one] at s1

/-- **`k` even: the signs of `det(1 - A^k)` and `det(1 - A)` differ by `(-1)^e`.** -/
theorem det_one_sub_pow_even (hA : 0 < LinearMap.det A) (hV : Even (finrank ℝ V)) {k : ℕ} (hk : Even k) (hk0 : 0 < k)
    (h0 : LinearMap.det (1 - A ^ k) ≠ 0) :
    0 < (-1 : ℝ) ^ numNeg A * (LinearMap.det (1 - A ^ k) * LinearMap.det (1 - A)) := by
  have h1 := det_one_sub_pow_even' A hk hk0 h0
  have h2 : LinearMap.det (1 + A) ≠ 0 := fun h => by rw [h, mul_zero, mul_zero] at h1; exact lt_irrefl _ h1
  have h3 := sign_det_one_add A hA hV h2
  have h4 := mul_pos h1 h3
  have h5 : 0 < LinearMap.det (1 + A) ^ 2 := by positivity
  refine pos_of_mul_pos_left (b := LinearMap.det (1 + A) ^ 2) ?_ h5.le
  linarith

end End

end SFT
