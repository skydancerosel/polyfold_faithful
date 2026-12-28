import Mathlib

/-!
# Sums of measures as measures of the sets where a count is large

Let `σ` be a finitely additive function on the measurable sets, and let `D_i`, `i ∈ s`, be finitely many measurable sets. Let `c(y)` be the number of the indices `i ∈ s` with `y ∈ D_i`.

* **`sum_eq_sum_layers`**: `∑_{i ∈ s} σ(D_i) = ∑_{r < N} σ {y | r < c(y)}` for `N ≥ |s|`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Set

namespace SFT

variable {X ι : Type*} [MeasurableSpace X]

open Classical in
/-- The number of the sets with a given point. -/
noncomputable def setCount (s : Finset ι) (D : ι → Set X) (y : X) : ℕ := (s.filter fun i => y ∈ D i).card

theorem setCount_le (s : Finset ι) (D : ι → Set X) (y : X) : setCount s D y ≤ s.card := by
  classical
  exact Finset.card_filter_le _ _

theorem setCount_insert [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∉ s) (D : ι → Set X) (y : X) : setCount (insert a s) D y = setCount s D y + (D a).indicator (fun _ => 1) y := by
  classical
  unfold setCount
  rw [Finset.filter_insert]
  by_cases h : y ∈ D a
  · rw [if_pos h, Finset.card_insert_of_notMem (fun h1 => ha (Finset.mem_filter.1 h1).1), indicator_of_mem h]
  · rw [if_neg h, indicator_of_notMem h, add_zero]

theorem measurable_setCount (s : Finset ι) {D : ι → Set X} (hD : ∀ i ∈ s, MeasurableSet (D i)) : Measurable (setCount s D) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : setCount (∅ : Finset ι) D = fun _ => 0 := funext fun y => by simp [setCount]
    rw [h0]; exact measurable_const
  | insert a s ha ih =>
    have h1 : setCount (insert a s) D = fun y => setCount s D y + (D a).indicator (fun _ => 1) y := funext (setCount_insert ha D)
    rw [h1]
    exact (ih fun i hi => hD i (Finset.mem_insert_of_mem hi)).add (measurable_const.indicator (hD a (Finset.mem_insert_self _ _)))

variable {σ : Set X → ℝ} (hσ : ∀ V W, MeasurableSet V → MeasurableSet W → Disjoint V W → σ (V ∪ W) = σ V + σ W)

include hσ

theorem additive_empty : σ ∅ = 0 := by
  have := hσ ∅ ∅ .empty .empty (disjoint_empty _)
  simp only [union_empty] at this
  linarith

/-- The value of a set is the sum of the values over the levels of a bounded function. -/
theorem sum_levels {c : X → ℕ} (hc : Measurable c) {A : Set X} (hA : MeasurableSet A) (N : ℕ) : ∑ r ∈ Finset.range N, σ (A ∩ {y | c y = r}) = σ (A ∩ {y | c y < N}) := by
  induction N with
  | zero => simp [additive_empty hσ]
  | succ N ih =>
    have h1 : A ∩ {y | c y < N + 1} = (A ∩ {y | c y < N}) ∪ (A ∩ {y | c y = N}) := by
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq, mem_union, ← and_or_left]
      exact and_congr_right fun _ => by omega
    have h2 : Disjoint (A ∩ {y | c y < N}) (A ∩ {y | c y = N}) := disjoint_left.2 fun y h3 h4 => absurd h4.2 (ne_of_lt h3.2)
    rw [Finset.sum_range_succ, ih, h1]
    exact (hσ _ _ (hA.inter (hc measurableSet_Iio)) (hA.inter (hc (measurableSet_singleton N))) h2).symm

/-- **The sum of the values of finitely many sets** is the sum of the values of the sets where the number of these sets is larger than `r`. -/
theorem sum_eq_sum_layers (s : Finset ι) {D : ι → Set X} (hD : ∀ i ∈ s, MeasurableSet (D i)) {N : ℕ} (hN : s.card ≤ N) : ∑ i ∈ s, σ (D i) = ∑ r ∈ Finset.range N, σ {y | r < setCount s D y} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine (Finset.sum_eq_zero fun r _ => ?_).symm
    have : {y : X | r < setCount (∅ : Finset ι) D y} = ∅ := eq_empty_of_forall_notMem fun y hy => by simp [setCount] at hy
    rw [this, additive_empty hσ]
  | insert a s ha ih =>
    have hD' : ∀ i ∈ s, MeasurableSet (D i) := fun i hi => hD i (Finset.mem_insert_of_mem hi)
    have hDa := hD a (Finset.mem_insert_self _ _)
    have hm := measurable_setCount s hD'
    have hs : s.card + 1 ≤ N := by rwa [Finset.card_insert_of_notMem ha] at hN
    have h1 : ∀ r, σ {y | r < setCount (insert a s) D y} = σ {y | r < setCount s D y} + σ (D a ∩ {y | setCount s D y = r}) := fun r => by
      have h2 : {y | r < setCount (insert a s) D y} = {y | r < setCount s D y} ∪ (D a ∩ {y | setCount s D y = r}) := by
        ext y
        simp only [mem_ofPred_eq, mem_union, mem_inter_iff, setCount_insert ha]
        by_cases h : y ∈ D a
        · rw [indicator_of_mem h]; simp only [h, true_and]; omega
        · rw [indicator_of_notMem h]; simp only [h, false_and, or_false, add_zero]
      have h3 : Disjoint {y | r < setCount s D y} (D a ∩ {y | setCount s D y = r}) := disjoint_left.2 fun y h4 h5 => absurd h5.2 (ne_of_gt h4)
      rw [h2]
      exact hσ _ _ (hm measurableSet_Ioi) (hDa.inter (hm (measurableSet_singleton r))) h3
    have h4 : D a ∩ {y | setCount s D y < N} = D a := inter_eq_left.2 fun y _ => lt_of_le_of_lt (setCount_le s D y) hs
    rw [Finset.sum_insert ha, ih hD' (by omega), Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_add_distrib, sum_levels hσ hm hDa, h4, add_comm]

end SFT
