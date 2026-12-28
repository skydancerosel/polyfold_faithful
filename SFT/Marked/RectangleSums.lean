import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Countable sums over disjoint rectangles

* `exists_disjoint_rectangles`: a countable union of measurable rectangles is a countable union of disjoint measurable rectangles, each contained in one of the given ones.
* **`SignedMeasure.hasSum_mul_rectangles`**: for signed measures `f`, `g` which vanish outside `I` and `J`, and disjoint measurable rectangles `K i × L i` which cover `I × J`, the sum of `f(K i) g(L i)` is `f(X) g(Y)`.

The usual notions of measure theory are used; the statements are the last step in the proof of Theorem 1.8.1 in Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), where the boundary of a space of buildings is a union of products.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set MeasureTheory

namespace SFT

/-- **Disjoint rectangles.** -/
theorem exists_disjoint_rectangles {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (E : ℕ → Set X) (F : ℕ → Set Y) (hE : ∀ k, MeasurableSet (E k)) (hF : ∀ k, MeasurableSet (F k)) :
    ∃ (K : ℕ × Finset ℕ × Finset ℕ → Set X) (L : ℕ × Finset ℕ × Finset ℕ → Set Y), (∀ i, MeasurableSet (K i)) ∧ (∀ i, MeasurableSet (L i)) ∧ (∀ i, K i ⊆ E i.1 ∧ L i ⊆ F i.1) ∧
      (∀ i j x y, x ∈ K i → y ∈ L i → x ∈ K j → y ∈ L j → i = j) ∧ ∀ k x y, x ∈ E k → y ∈ F k → ∃ i, x ∈ K i ∧ y ∈ L i := by
  classical
  let ok : ℕ × Finset ℕ × Finset ℕ → Prop := fun i => (∀ k ∈ i.2.1, k < i.1) ∧ (∀ k ∈ i.2.2, k < i.1) ∧ Disjoint i.2.1 i.2.2
  let K : ℕ × Finset ℕ × Finset ℕ → Set X := fun i => {x | ok i ∧ x ∈ E i.1 ∧ ∀ k < i.1, x ∈ E k ↔ k ∈ i.2.1}
  let L : ℕ × Finset ℕ × Finset ℕ → Set Y := fun i => {y | y ∈ F i.1 ∧ ∀ k < i.1, y ∈ F k ↔ k ∈ i.2.2}
  have key : ∀ i j x y, x ∈ K i → y ∈ L i → x ∈ K j → y ∈ L j → ¬ i.1 < j.1 := fun i j x y h1 h2 h3 h4 h =>
    Finset.disjoint_left.1 h3.1.2.2 ((h3.2.2 _ h).1 h1.2.1) ((h4.2 _ h).1 h2.1)
  refine ⟨K, L, fun i => ?_, fun i => ?_, fun i => ⟨fun x h => h.2.1, fun y h => h.1⟩, fun i j x y h1 h2 h3 h4 => ?_, fun k x y hx hy => ?_⟩
  · have h1 : K i = {x | ok i} ∩ (E i.1 ∩ ⋂ k, ⋂ (_ : k < i.1), {x | x ∈ E k ↔ k ∈ i.2.1}) := by
      ext x; simp [K]
    rw [h1]
    refine (MeasurableSet.const _).inter ((hE _).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_))
    exact MeasurableSet.iff (hE k) (MeasurableSet.const _)
  · have h1 : L i = F i.1 ∩ ⋂ k, ⋂ (_ : k < i.1), {y | y ∈ F k ↔ k ∈ i.2.2} := by
      ext x; simp [L]
    rw [h1]
    refine (hF _).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_)
    exact MeasurableSet.iff (hF k) (MeasurableSet.const _)
  · obtain ⟨n, s, t⟩ := i
    obtain ⟨n', s', t'⟩ := j
    obtain rfl : n = n' := le_antisymm (not_lt.1 (key _ _ x y h3 h4 h1 h2)) (not_lt.1 (key _ _ x y h1 h2 h3 h4))
    have e1 : s = s' := Finset.ext fun k => ⟨fun h => (h3.2.2 k (h1.1.1 k h)).1 ((h1.2.2 k (h1.1.1 k h)).2 h), fun h => (h1.2.2 k (h3.1.1 k h)).1 ((h3.2.2 k (h3.1.1 k h)).2 h)⟩
    have e2 : t = t' := Finset.ext fun k => ⟨fun h => (h4.2 k (h1.1.2.1 k h)).1 ((h2.2 k (h1.1.2.1 k h)).2 h), fun h => (h2.2 k (h3.1.2.1 k h)).1 ((h4.2 k (h3.1.2.1 k h)).2 h)⟩
    rw [e1, e2]
  · have hex : ∃ k, x ∈ E k ∧ y ∈ F k := ⟨k, hx, hy⟩
    refine ⟨(Nat.find hex, (Finset.range (Nat.find hex)).filter fun k => x ∈ E k, (Finset.range (Nat.find hex)).filter fun k => y ∈ F k), ⟨⟨?_, ?_, ?_⟩, (Nat.find_spec hex).1, ?_⟩, (Nat.find_spec hex).2, ?_⟩
    · exact fun k hk => Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    · exact fun k hk => Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    · exact Finset.disjoint_left.2 fun k h1 h2 => Nat.find_min hex (Finset.mem_range.1 (Finset.mem_filter.1 h1).1) ⟨(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2⟩
    · exact fun k hk => ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, h⟩, fun h => (Finset.mem_filter.1 h).2⟩
    · exact fun k hk => ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, h⟩, fun h => (Finset.mem_filter.1 h).2⟩

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable ι] {K : ι → Set X} {L : ι → Set Y} {I : Set X} {J : Set Y}

theorem hasSum_real_mul_rectangles (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hK : ∀ i, MeasurableSet (K i)) (hL : ∀ i, MeasurableSet (L i))
    (hd : ∀ i j x y, x ∈ K i → y ∈ L i → x ∈ K j → y ∈ L j → i = j) (hc : ∀ x ∈ I, ∀ y ∈ J, ∃ i, x ∈ K i ∧ y ∈ L i) (hμ : μ Iᶜ = 0) (hν : ν Jᶜ = 0) :
    HasSum (fun i => μ.real (K i) * ν.real (L i)) (μ.real univ * ν.real univ) := by
  have h1 : (μ.prod ν) (⋃ i, K i ×ˢ L i) = ∑' i, (μ.prod ν) (K i ×ˢ L i) :=
    measure_iUnion (fun i j hij => disjoint_left.2 fun p hp hp' => hij (hd i j p.1 p.2 hp.1 hp.2 hp'.1 hp'.2)) fun i => (hK i).prod (hL i)
  have h2 : (μ.prod ν) (⋃ i, K i ×ˢ L i) = (μ.prod ν) univ := by
    refine measure_congr (Filter.eventuallyEq_univ.2 (mem_ae_iff.2 (measure_mono_null (t := Iᶜ ×ˢ univ ∪ univ ×ˢ Jᶜ) (fun p hp => ?_) (measure_union_null ?_ ?_))))
    · by_contra h
      simp only [mem_union, mem_prod, mem_compl_iff, mem_univ, and_true, true_and, not_or, not_not] at h
      obtain ⟨i, hi⟩ := hc _ h.1 _ h.2
      exact hp (mem_iUnion.2 ⟨i, hi⟩)
    · rw [Measure.prod_prod, hμ, zero_mul]
    · rw [Measure.prod_prod, hν, mul_zero]
  have h3 : ∀ i, (μ.prod ν) (K i ×ˢ L i) ≠ ⊤ := fun i => measure_ne_top _ _
  have h4 := ENNReal.hasSum_toReal (f := fun i => (μ.prod ν) (K i ×ˢ L i)) (by rw [← h1]; exact measure_ne_top _ _)
  have h5 : ∑' i, ((μ.prod ν) (K i ×ˢ L i)).toReal = μ.real univ * ν.real univ := by
    rw [← ENNReal.tsum_toReal_eq h3, ← h1, h2, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  rw [h5] at h4
  refine h4.congr_fun fun i => ?_
  rw [Measure.prod_prod, ENNReal.toReal_mul]; rfl

/-- A signed measure which vanishes outside `I` is a difference of two finite measures which vanish outside `I`. -/
theorem _root_.MeasureTheory.SignedMeasure.exists_sub (f : SignedMeasure X) (hI : MeasurableSet I) (hf : ∀ D, MeasurableSet D → Disjoint D I → f D = 0) :
    ∃ μ μ' : Measure X, IsFiniteMeasure μ ∧ IsFiniteMeasure μ' ∧ μ Iᶜ = 0 ∧ μ' Iᶜ = 0 ∧ ∀ D, MeasurableSet D → f D = μ.real D - μ'.real D := by
  obtain ⟨P, hP, h1, h2, h3, h4⟩ := f.toJordanDecomposition_spec
  refine ⟨f.toJordanDecomposition.posPart, f.toJordanDecomposition.negPart, inferInstance, inferInstance, ?_, ?_, fun D hD => ?_⟩
  · rw [h3, SignedMeasure.toMeasureOfZeroLE_apply _ _ _ hI.compl, ENNReal.coe_eq_zero]
    exact NNReal.eq (hf _ (hP.inter hI.compl) (disjoint_left.2 fun x hx => hx.2))
  · rw [h4, SignedMeasure.toMeasureOfLEZero_apply _ _ _ hI.compl, ENNReal.coe_eq_zero]
    exact NNReal.eq (neg_eq_zero.2 (hf _ (hP.compl.inter hI.compl) (disjoint_left.2 fun x hx => hx.2)))
  · conv_lhs => rw [← f.toSignedMeasure_toJordanDecomposition]
    rw [JordanDecomposition.toSignedMeasure, _root_.sub_apply, Measure.toSignedMeasure_apply_measurable hD, Measure.toSignedMeasure_apply_measurable hD]

/-- **The product of two signed measures as a sum over disjoint rectangles.** -/
theorem _root_.MeasureTheory.SignedMeasure.hasSum_mul_rectangles (f : SignedMeasure X) (g : SignedMeasure Y) (hI : MeasurableSet I) (hJ : MeasurableSet J) (hf : ∀ D, MeasurableSet D → Disjoint D I → f D = 0) (hg : ∀ D, MeasurableSet D → Disjoint D J → g D = 0)
    (hK : ∀ i, MeasurableSet (K i)) (hL : ∀ i, MeasurableSet (L i)) (hd : ∀ i j x y, x ∈ K i → y ∈ L i → x ∈ K j → y ∈ L j → i = j) (hc : ∀ x ∈ I, ∀ y ∈ J, ∃ i, x ∈ K i ∧ y ∈ L i) :
    HasSum (fun i => f (K i) * g (L i)) (f univ * g univ) := by
  obtain ⟨μ, μ', _, _, h1, h2, h3⟩ := f.exists_sub hI hf
  obtain ⟨ν, ν', _, _, k1, k2, k3⟩ := g.exists_sub hJ hg
  have H := ((hasSum_real_mul_rectangles μ ν hK hL hd hc h1 k1).sub (hasSum_real_mul_rectangles μ ν' hK hL hd hc h1 k2)).sub ((hasSum_real_mul_rectangles μ' ν hK hL hd hc h2 k1).sub (hasSum_real_mul_rectangles μ' ν' hK hL hd hc h2 k2))
  have e : f univ * g univ = μ.real univ * ν.real univ - μ.real univ * ν'.real univ - (μ'.real univ * ν.real univ - μ'.real univ * ν'.real univ) := by
    rw [h3 _ MeasurableSet.univ, k3 _ MeasurableSet.univ]; ring
  rw [e]
  refine H.congr_fun fun i => ?_
  rw [h3 _ (hK i), k3 _ (hL i)]; ring

end SFT
