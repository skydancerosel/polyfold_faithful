import SFT.Algebra.CompletedAlgebra

/-!
# Infinite sums of series

The Hamiltonian of symplectic field theory (Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, arXiv math/0010059, 2.2) is a sum over infinitely many moduli spaces. This file has the sums of families of elements of a completed algebra `D.completion`.

* `LocFin f`: the supports of the `f i` lie in one admissible set, and each coefficient is different from `0` for only finitely many `i`.
* `csum f h`: the sum, defined by the coefficients.
* **`csum_mul_csum_apply`**: each coefficient of `(∑ f_i)(∑ g_j)` is the finite sum over `(i, j)` of the coefficients of `f_i g_j`; `mul_pairs_finite`.
* `LocFin.mul`, **`csum_mul_csum`**: the products are again a family which can be summed, with the sum `(∑ f_i)(∑ g_j)`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function

variable {I : Type*} {D : ProductData I} {ι κ : Type*}

/-- A family of series which can be summed coefficientwise. -/
structure LocFin (f : ι → D.completion) : Prop where
  supp : ∃ S, D.Adm S ∧ ∀ i, support (f i).1 ⊆ S
  fin : ∀ m, {i | (f i).1 m ≠ 0}.Finite

/-- **The sum of a family of series.** -/
def csum (f : ι → D.completion) (h : LocFin f) : D.completion :=
  ⟨fun m => ∑ᶠ i, (f i).1 m, by
    obtain ⟨S, hS, h1⟩ := h.supp
    refine D.adm_mono (fun m hm => ?_) hS
    obtain ⟨i, hi⟩ := not_forall.1 fun h' => hm (finsum_eq_zero_of_forall_eq_zero h')
    exact h1 i hi⟩

@[simp] theorem csum_apply (f : ι → D.completion) (h : LocFin f) (m : I) : (csum f h).1 m = ∑ᶠ i, (f i).1 m := rfl

theorem mul_sum_aux {f : ι → D.completion} {g : κ → D.completion} (hf : LocFin f) (hg : LocFin g) (n : I) :
    ∃ (Q : Finset (I × I)) (A : Finset ι) (B : Finset κ), (∀ i j, (f i * g j).1 n = ∑ p ∈ Q, (f i).1 p.1 * (g j).1 p.2 * D.c p.1 p.2 n) ∧
      ((csum f hf * csum g hg).1 n = ∑ p ∈ Q, (csum f hf).1 p.1 * (csum g hg).1 p.2 * D.c p.1 p.2 n) ∧
      ∀ p ∈ Q, (∀ i, (f i).1 p.1 ≠ 0 → i ∈ A) ∧ ∀ j, (g j).1 p.2 ≠ 0 → j ∈ B := by
  classical
  obtain ⟨S, hS, h1⟩ := hf.supp
  obtain ⟨T, hT, h2⟩ := hg.supp
  have hQ := D.pair_finite hS hT n
  have key : ∀ a b : D.completion, support a.1 ⊆ S → support b.1 ⊆ T →
      (a * b).1 n = ∑ p ∈ hQ.toFinset, a.1 p.1 * b.1 p.2 * D.c p.1 p.2 n := by
    intro a b ha hb
    rw [ProductData.mul_apply]
    refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
    simp only [mem_support, ne_eq, mul_eq_zero, not_or] at hp
    simpa using ⟨ha hp.1.1, hb hp.1.2, hp.2⟩
  refine ⟨hQ.toFinset, hQ.toFinset.biUnion fun p => (hf.fin p.1).toFinset, hQ.toFinset.biUnion fun p => (hg.fin p.2).toFinset,
    fun i j => key _ _ (h1 i) (h2 j), key _ _ ?_ ?_, fun p hp => ⟨fun i hi => ?_, fun j hj => ?_⟩⟩
  · intro m hm
    obtain ⟨i, hi⟩ := not_forall.1 fun h' => hm (finsum_eq_zero_of_forall_eq_zero h')
    exact h1 i hi
  · intro m hm
    obtain ⟨i, hi⟩ := not_forall.1 fun h' => hm (finsum_eq_zero_of_forall_eq_zero h')
    exact h2 i hi
  · exact Finset.mem_biUnion.2 ⟨p, hp, by simpa using hi⟩
  · exact Finset.mem_biUnion.2 ⟨p, hp, by simpa using hj⟩

/-- Only finitely many products contribute to a coefficient. -/
theorem mul_pairs_finite {f : ι → D.completion} {g : κ → D.completion} (hf : LocFin f) (hg : LocFin g) (n : I) :
    {p : ι × κ | (f p.1 * g p.2).1 n ≠ 0}.Finite := by
  obtain ⟨Q, A, B, h1, -, h3⟩ := mul_sum_aux hf hg n
  refine (A ×ˢ B).finite_toSet.subset fun p hp => ?_
  rw [Set.mem_ofPred_eq, h1] at hp
  obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  simp only [ne_eq, mul_eq_zero, not_or] at hne
  simpa using ⟨(h3 q hq).1 _ hne.1.1, (h3 q hq).2 _ hne.1.2⟩

/-- **The coefficients of the product of two infinite sums.** -/
theorem csum_mul_csum_apply {f : ι → D.completion} {g : κ → D.completion} (hf : LocFin f) (hg : LocFin g) (n : I) :
    (csum f hf * csum g hg).1 n = ∑ᶠ p : ι × κ, (f p.1 * g p.2).1 n := by
  obtain ⟨Q, A, B, h1, h2, h3⟩ := mul_sum_aux hf hg n
  have hs : support (fun p : ι × κ => (f p.1 * g p.2).1 n) ⊆ ↑(A ×ˢ B) := fun p hp => by
    rw [mem_support, h1] at hp
    obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    simp only [ne_eq, mul_eq_zero, not_or] at hne
    simpa using ⟨(h3 q hq).1 _ hne.1.1, (h3 q hq).2 _ hne.1.2⟩
  rw [h2, finsum_eq_sum_of_support_subset _ hs]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [csum_apply, csum_apply, finsum_eq_sum_of_support_subset _ (s := A) fun i hi => (h3 q hq).1 i hi,
    finsum_eq_sum_of_support_subset _ (s := B) fun j hj => (h3 q hq).2 j hj, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _

theorem LocFin.mul {f : ι → D.completion} {g : κ → D.completion} (hf : LocFin f) (hg : LocFin g) :
    LocFin fun p : ι × κ => f p.1 * g p.2 := by
  obtain ⟨S, hS, h1⟩ := hf.supp
  obtain ⟨T, hT, h2⟩ := hg.supp
  refine ⟨⟨_, D.adm_mul hS hT, fun p n hn => ?_⟩, mul_pairs_finite hf hg⟩
  obtain ⟨i, hi, j, hj, h⟩ := ProductData.support_mulFun_subset (D := D) (f p.1).1 (g p.2).1 hn
  exact ⟨i, h1 _ hi, j, h2 _ hj, h⟩

/-- **The product of two infinite sums.** -/
theorem csum_mul_csum {f : ι → D.completion} {g : κ → D.completion} (hf : LocFin f) (hg : LocFin g) :
    csum f hf * csum g hg = csum (fun p : ι × κ => f p.1 * g p.2) (hf.mul hg) :=
  Subtype.ext (funext fun n => csum_mul_csum_apply hf hg n)

end SFT.Weyl
