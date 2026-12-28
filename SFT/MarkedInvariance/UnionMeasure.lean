import Mathlib.MeasureTheory.VectorMeasure.Prod
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Topology.Compactness.Lindelof
import SFT.Marked.RectangleSums

/-!
# Counting the parts of a union: measures of maps with finitely many values

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3: the curves which are not connected are counted by an exponential. To take off one component `x_i` of a curve `x` one has the map `x ↦ {(x_i, x ∖ x_i)}_i` with finitely many values. This file has the measure theory for such maps `m : X → Multiset Y`.

* `countIn m Z x`: the number of the values of `m` at `x` in the set `Z`.
* `IsContMultiAt m x₀`: near `x₀` the values of `m` are near those at `x₀`, one by one; `isContMultiAt_of_family`: finite families of continuous maps have this property. **`measurable_countIn`**: then `countIn m Z` is measurable for every Borel set `Z`. No chart and no countability is used.
* **`exists_partMeasure`**: for a signed measure `μ` on `X` the function `Z ↦ ∫ countIn m Z dμ` is a signed measure on `Y`.
* **`eq_on_of_local`**: if this measure is a finite sum of products `c_S (κ × f_S × g_S)` near each point, then this holds on all sets.
* **`card_mul_measure_eq_sum`**: the integral over the unions with `j` parts, times `j`, is the sum over the pairs of classes of the products of the integrals, if this holds near each pair of parts.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal

noncomputable section

namespace SFT

variable {X Y : Type*}

/-! ## 1. The number of the values in a set -/

open Classical in
/-- **The number of the values of `m` at `x` which lie in `Z`**, with multiplicities. -/
def countIn (m : X → Multiset Y) (Z : Set Y) (x : X) : ℕ := (m x).countP (· ∈ Z)

variable {m : X → Multiset Y}

theorem countIn_univ (x : X) : countIn m univ x = (m x).card := by
  exact (@Multiset.countP_eq_card _ _ (fun _ => Classical.propDecidable _) _).2 fun _ _ => mem_univ _

theorem countIn_empty (x : X) : countIn m ∅ x = 0 := by
  exact (@Multiset.countP_eq_zero _ _ (fun _ => Classical.propDecidable _) _).2 fun _ _ => notMem_empty _

theorem countIn_le (Z : Set Y) (x : X) : countIn m Z x ≤ (m x).card := by
  classical exact Multiset.countP_le_card _ _

theorem countIn_mono {Z Z' : Set Y} (h : Z ⊆ Z') (x : X) : countIn m Z x ≤ countIn m Z' x := by
  classical
  unfold countIn
  rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun _ hy => h hy)

theorem countIn_eq_sum (Z : Set Y) (x : X) : countIn m Z x = ((m x).map (Z.indicator fun _ => 1)).sum := by
  classical
  unfold countIn
  induction m x using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.countP_cons, ih, add_comm]; rfl

theorem countIn_compl (Z : Set Y) (x : X) : countIn m Z x + countIn m Zᶜ x = (m x).card := by
  rw [countIn_eq_sum, countIn_eq_sum, ← Multiset.sum_map_add]
  have e : (fun y => (Z.indicator (fun _ => 1) y : ℕ) + (Zᶜ).indicator (fun _ => 1) y) = fun _ => 1 := funext fun y => by
    by_cases h : y ∈ Z
    · rw [indicator_of_mem h, indicator_of_notMem (notMem_compl_iff.2 h), add_zero]
    · rw [indicator_of_notMem h, indicator_of_mem (mem_compl h)]
  rw [e]; simp

theorem hasSum_countIn {f : ℕ → Set Y} (h : Pairwise (Disjoint on f)) (x : X) : HasSum (fun i => (countIn m (f i) x : ℝ≥0∞)) (countIn m (⋃ i, f i) x) := by
  simp only [countIn_eq_sum]
  induction m x using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add]
    refine HasSum.add ?_ ih
    by_cases ha : ∃ i, a ∈ f i
    · obtain ⟨i, hi⟩ := ha
      rw [indicator_of_mem (mem_iUnion.2 ⟨i, hi⟩)]
      convert hasSum_single i fun j hj => ?_ using 1
      · rw [indicator_of_mem hi]
      · rw [indicator_of_notMem fun hj' => disjoint_left.1 (h hj) hj' hi, Nat.cast_zero]
    · rw [indicator_of_notMem fun h' => ha (mem_iUnion.1 h')]
      have e : (fun i => (((f i).indicator (fun _ => 1) a : ℕ) : ℝ≥0∞)) = fun _ => 0 := funext fun i => by rw [indicator_of_notMem fun h' => ha ⟨i, h'⟩, Nat.cast_zero]
      rw [e, Nat.cast_zero]; exact hasSum_zero

/-! ## 2. The number is measurable -/

section Measurable

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- **The values of `m` are continuous at `x₀`**: for neighbourhoods `N y` of the values `y` at `x₀`, the values at all `x` near `x₀` correspond to those at `x₀`, and lie in these neighbourhoods. In particular their number is constant near `x₀`. -/
def IsContMultiAt (m : X → Multiset Y) (x₀ : X) : Prop := ∀ N : Y → Set Y, (∀ y ∈ m x₀, N y ∈ 𝓝 y) → ∀ᶠ x in 𝓝 x₀, Multiset.Rel (fun y₀ y => y ∈ N y₀) (m x₀) (m x)

theorem IsContMultiAt.eventually_card {x₀ : X} (h : IsContMultiAt m x₀) : ∀ᶠ x in 𝓝 x₀, (m x).card = (m x₀).card :=
  (h (fun _ => univ) fun _ _ => univ_mem).mono fun _ hx => (Multiset.card_eq_card_of_rel hx).symm

theorem IsContMultiAt.eventually_countIn {x₀ : X} (h : IsContMultiAt m x₀) {Z : Set Y} (hZ : IsOpen Z) : ∀ᶠ x in 𝓝 x₀, countIn m Z x₀ ≤ countIn m Z x := by
  classical
  refine (h (fun y => if y ∈ Z then Z else univ) fun y _ => ?_).mono fun x hx => ?_
  · split_ifs with hy
    · exact hZ.mem_nhds hy
    · exact univ_mem
  · unfold countIn
    revert hx
    generalize m x₀ = A
    generalize m x = B
    intro hx
    induction hx with
    | zero => rfl
    | @cons a b as bs hab _ ih =>
      rw [Multiset.countP_cons, Multiset.countP_cons]
      by_cases ha : a ∈ Z
      · rw [if_pos ha] at hab
        rw [if_pos ha, if_pos hab]; exact Nat.add_le_add_right ih 1
      · rw [if_neg ha]; exact ih.trans (Nat.le_add_right _ _)

/-- A finite family of maps which are continuous at `x₀` gives a map with several values which is continuous at `x₀`. -/
theorem isContMultiAt_of_family {ι : Type*} (s : Multiset ι) {f : ι → X → Y} {x₀ : X} (hf : ∀ i, ContinuousAt (f i) x₀) : IsContMultiAt (fun x => s.map fun i => f i x) x₀ := fun N hN => by
  have h : ∀ᶠ x in 𝓝 x₀, ∀ i ∈ s, f i x ∈ N (f i x₀) := by
    classical
    have := (Filter.eventually_all_finset s.toFinset).2 fun i hi => (hf i).eventually_mem (hN _ (Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.1 hi)))
    exact this.mono fun x hx i hi => hx i (Multiset.mem_toFinset.2 hi)
  refine h.mono fun x hx => ?_
  rw [Multiset.rel_map]
  exact Multiset.rel_refl_of_refl_on hx

variable [MeasurableSpace X] [BorelSpace X] {X₀ : Set X}

/-- For open sets the number is lower semicontinuous. -/
theorem measurable_countIn_of_isOpen (h0 : ∀ x ∉ X₀, m x = 0) (hc : ∀ x ∈ X₀, IsContMultiAt m x) {Z : Set Y} (hZ : IsOpen Z) : Measurable (countIn m Z) := by
  refine measurable_of_Ici fun r => ?_
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · convert MeasurableSet.univ
    exact eq_univ_of_forall fun x => Nat.zero_le _
  · refine (isOpen_iff_mem_nhds.2 fun x hx => ?_).measurableSet
    have hx0 : x ∈ X₀ := by
      by_contra h
      have h1 : r ≤ countIn m Z x := hx
      have h2 := h1.trans (countIn_le Z x)
      rw [h0 x h, Multiset.card_zero] at h2
      omega
    exact ((hc x hx0).eventually_countIn hZ).mono fun y hy => le_trans (show r ≤ countIn m Z x from hx) hy

omit [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] in
/-- If the number is measurable for the sets of a `∩`-stable generator and for all of `Y`, then for all measurable sets. -/
theorem measurable_countIn_of_generate [mY : MeasurableSpace Y] {C : Set (Set Y)} (hC : mY = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C) (h : ∀ Z ∈ C, Measurable (countIn m Z)) (hu : Measurable (countIn m univ)) {Z : Set Y} (hZ : MeasurableSet Z) :
    Measurable (countIn m Z) := by
  induction Z, hZ using MeasurableSpace.induction_on_inter hC hpi with
  | empty => exact (funext fun x => countIn_empty x : countIn m ∅ = fun _ => 0) ▸ measurable_const
  | basic Z hZ => exact h Z hZ
  | compl Z _ ih =>
    have e : countIn m Zᶜ = fun x => countIn m univ x - countIn m Z x := funext fun x => by rw [countIn_univ, ← countIn_compl Z x, Nat.add_sub_cancel_left]
    rw [e]; exact hu.sub ih
  | iUnion f hf _ ih =>
    have h1 : Measurable fun x => (countIn m (⋃ i, f i) x : ℝ≥0∞) := by
      have e : (fun x => (countIn m (⋃ i, f i) x : ℝ≥0∞)) = fun x => ∑' i, (countIn m (f i) x : ℝ≥0∞) := funext fun x => (hasSum_countIn hf x).tsum_eq.symm
      rw [e]
      exact Measurable.tsum fun i => (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (ih i)
    refine measurable_to_countable' fun k => ?_
    have e : countIn m (⋃ i, f i) ⁻¹' {k} = (fun x => (countIn m (⋃ i, f i) x : ℝ≥0∞)) ⁻¹' {(k : ℝ≥0∞)} := by
      ext x; simp
    rw [e]; exact h1 (measurableSet_singleton _)

variable {Q Y₁ Y₂ : Type*} [TopologicalSpace Q] [TopologicalSpace Y₁] [TopologicalSpace Y₂] [MeasurableSpace Q] [MeasurableSpace Y₁] [MeasurableSpace Y₂] [BorelSpace Q] [BorelSpace Y₁] [BorelSpace Y₂]

theorem isCountablySpanning_isOpen {T : Type*} [TopologicalSpace T] : IsCountablySpanning {Z : Set T | IsOpen Z} := ⟨fun _ => univ, fun _ => isOpen_univ, iUnion_const _⟩

theorem generateFrom_isOpen (T : Type*) [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] : MeasurableSpace.generateFrom {Z : Set T | IsOpen Z} = ‹MeasurableSpace T› := (BorelSpace.measurable_eq (α := T)).symm

/-- **The number of the values in a measurable set is measurable**, for values in a product of three spaces with the product of the Borel `σ`-algebras. -/
theorem measurable_countIn {m : X → Multiset (Q × Y₁ × Y₂)} (h0 : ∀ x ∉ X₀, m x = 0) (hc : ∀ x ∈ X₀, IsContMultiAt m x) {Z : Set (Q × Y₁ × Y₂)} (hZ : MeasurableSet Z) : Measurable (countIn m Z) := by
  have g1 := generateFrom_eq_prod (generateFrom_isOpen Y₁) (generateFrom_isOpen Y₂) isCountablySpanning_isOpen isCountablySpanning_isOpen
  have g2 := generateFrom_eq_prod (generateFrom_isOpen Q) g1 isCountablySpanning_isOpen (isCountablySpanning_isOpen.prod isCountablySpanning_isOpen)
  refine measurable_countIn_of_generate g2.symm (isPiSystem_isOpen.prod (isPiSystem_isOpen.prod isPiSystem_isOpen)) ?_ (measurable_countIn_of_isOpen h0 hc isOpen_univ) hZ
  rintro _ ⟨V, hV, _, ⟨K, hK, L, hL, rfl⟩, rfl⟩
  exact measurable_countIn_of_isOpen h0 hc (hV.prod (IsOpen.prod hK hL))

end Measurable

/-! ## 3. The measure on the values -/

section Push

variable [MeasurableSpace X] [MeasurableSpace Y]

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem countIn_eq_card (Z : Set Y) (x : X) {N : ℕ} (hN : (m x).card ≤ N) : (countIn m Z x : ℝ≥0∞) = ∑ r ∈ Finset.range N, ({x | r < countIn m Z x} : Set X).indicator 1 x := by
  classical
  simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply]
  rw [Finset.sum_boole]
  congr 1
  have h := (countIn_le Z x).trans hN
  have e : (Finset.range N).filter (fun r => r < countIn m Z x) = Finset.range (countIn m Z x) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [e, Finset.card_range]

/-- For a finite measure. -/
theorem exists_partMeasure_measure (μ : Measure X) [IsFiniteMeasure μ] (hm : ∀ Z, MeasurableSet Z → Measurable (countIn m Z)) {N : ℕ} (hN : ∀ x, (m x).card ≤ N) :
    ∃ ν : Measure Y, IsFiniteMeasure ν ∧ ∀ Z, MeasurableSet Z → ν.real Z = ∑ r ∈ Finset.range N, μ.real {x | r < countIn m Z x} := by
  have hm' : ∀ Z, MeasurableSet Z → Measurable fun x => (countIn m Z x : ℝ≥0∞) := fun Z hZ => (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (hm Z hZ)
  let ν : Measure Y := Measure.ofMeasurable (fun Z _ => ∫⁻ x, countIn m Z x ∂μ) (by simp [countIn_empty]) fun f hf hd => by
    rw [← lintegral_tsum fun i => (hm' _ (hf i)).aemeasurable]
    exact lintegral_congr fun x => (hasSum_countIn hd x).tsum_eq.symm
  have h1 : ∀ Z, MeasurableSet Z → ν Z = ∑ r ∈ Finset.range N, μ {x | r < countIn m Z x} := fun Z hZ => by
    have hs : ∀ r, MeasurableSet {x | r < countIn m Z x} := fun r => hm Z hZ measurableSet_Ioi
    rw [Measure.ofMeasurable_apply Z hZ, lintegral_congr fun x => countIn_eq_card Z x (hN x), lintegral_finsetSum _ fun r _ => measurable_one.indicator (hs r)]
    exact Finset.sum_congr rfl fun r _ => lintegral_indicator_one (hs r)
  refine ⟨ν, ⟨?_⟩, fun Z hZ => ?_⟩
  · rw [h1 _ MeasurableSet.univ]
    exact ENNReal.sum_lt_top.2 fun r _ => measure_lt_top _ _
  · rw [Measure.real, h1 Z hZ, ENNReal.toReal_sum fun r _ => measure_ne_top _ _]; rfl

/-- **The measure `Z ↦ ∫ countIn m Z dμ`** on the values of `m`, for a signed measure `μ`. The integral is written as the sum of the numbers `μ {countIn m Z > r}`. -/
theorem exists_partMeasure (μ : SignedMeasure X) (hm : ∀ Z, MeasurableSet Z → Measurable (countIn m Z)) {N : ℕ} (hN : ∀ x, (m x).card ≤ N) :
    ∃ ν : SignedMeasure Y, ∀ Z, MeasurableSet Z → ν Z = ∑ r ∈ Finset.range N, μ {x | r < countIn m Z x} := by
  obtain ⟨μ₁, μ₂, _, _, -, -, h⟩ := μ.exists_sub MeasurableSet.univ fun D _ hD => by rw [disjoint_univ.1 hD, VectorMeasure.empty]
  obtain ⟨ν₁, _, h1⟩ := exists_partMeasure_measure μ₁ hm hN
  obtain ⟨ν₂, _, h2⟩ := exists_partMeasure_measure μ₂ hm hN
  refine ⟨ν₁.toSignedMeasure - ν₂.toSignedMeasure, fun Z hZ => ?_⟩
  rw [_root_.sub_apply, Measure.toSignedMeasure_apply_measurable hZ, Measure.toSignedMeasure_apply_measurable hZ, h1 Z hZ, h2 Z hZ, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => (h _ (hm Z hZ measurableSet_Ioi)).symm

/-- **If all members have `j` parts, then the total measure of the parts is `j μ(X)`.** -/
theorem partMeasure_univ_of_card {μ : SignedMeasure X} {ν : SignedMeasure Y} {N j : ℕ} (h : ∀ Z, MeasurableSet Z → ν Z = ∑ r ∈ Finset.range N, μ {x | r < countIn m Z x}) (hj : j ≤ N) {X₁ : Set X} (hX : MeasurableSet X₁) (hμ : ∀ D, MeasurableSet D → Disjoint D X₁ → μ D = 0)
    (h1 : ∀ x ∈ X₁, (m x).card = j) (h2 : ∀ x ∉ X₁, m x = 0) : ν univ = j * μ univ := by
  classical
  have e : ∀ r, μ {x | r < countIn m univ x} = if r < j then μ univ else 0 := fun r => by
    split_ifs with hr
    · have e1 : {x | r < countIn m univ x} = X₁ := by
        ext x
        rw [mem_ofPred_eq, countIn_univ]
        by_cases hx : x ∈ X₁
        · rw [h1 x hx]; exact ⟨fun _ => hx, fun _ => hr⟩
        · rw [h2 x hx]; exact ⟨fun h => absurd h (Nat.not_lt_zero r), fun h => absurd h hx⟩
      rw [e1, ← VectorMeasure.of_add_of_sdiff hX MeasurableSet.univ (subset_univ X₁), hμ _ (MeasurableSet.univ.diff hX) disjoint_sdiff_left, add_zero]
    · have e1 : {x | r < countIn m univ x} = ∅ := eq_empty_of_forall_notMem fun x hx => by
        rw [mem_ofPred_eq, countIn_univ] at hx
        by_cases hx' : x ∈ X₁
        · rw [h1 x hx'] at hx; exact hr hx
        · rw [h2 x hx'] at hx; exact Nat.not_lt_zero r hx
      rw [e1, VectorMeasure.empty]
  rw [h _ MeasurableSet.univ, Finset.sum_congr rfl fun r _ => e r, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  have : (Finset.range N).filter (fun r => r < j) = Finset.range j := by
    ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

end Push

/-! ## 4. From local to global -/

section Global

/-- Two signed measures which agree on the measurable subsets of countably many sets, and vanish outside of their union, are equal. -/
theorem signedMeasure_eq_of_cover [MeasurableSpace Y] {ρ ρ' : SignedMeasure Y} {ι : Type*} [Countable ι] {E : ι → Set Y} (hE : ∀ i, MeasurableSet (E i)) (h : ∀ i D, MeasurableSet D → D ⊆ E i → ρ D = ρ' D)
    (h0 : ∀ D, MeasurableSet D → Disjoint D (⋃ i, E i) → ρ D = ρ' D) : ρ = ρ' := by
  refine VectorMeasure.ext fun D hD => ?_
  have hU : MeasurableSet (⋃ i, E i) := MeasurableSet.iUnion hE
  have key : ρ (D ∩ ⋃ i, E i) = ρ' (D ∩ ⋃ i, E i) := by
    obtain ⟨_⟩ := nonempty_encodable ι
    let G : ℕ → Set Y := disjointed fun n => ⋃ i ∈ Encodable.decode₂ ι n, E i
    have hG : ∀ n, MeasurableSet (G n) := MeasurableSet.disjointed fun n => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hE i
    have hs : ∀ n, G n = ∅ ∨ ∃ i, G n ⊆ E i := fun n => by
      have h1 : G n ⊆ ⋃ i ∈ Encodable.decode₂ ι n, E i := disjointed_subset _ n
      cases hd : Encodable.decode₂ ι n with
      | none => left; rw [hd] at h1; simpa using h1
      | some i => right; rw [hd] at h1; exact ⟨i, by simpa using h1⟩
    have e : D ∩ ⋃ i, E i = ⋃ n, D ∩ G n := by
      rw [← inter_iUnion, iUnion_disjointed, Encodable.iUnion_decode₂]
    have hd : Pairwise (Disjoint on fun n => D ∩ G n) := fun a b hab => (disjoint_disjointed _ hab).mono inter_subset_right inter_subset_right
    rw [e, VectorMeasure.of_disjoint_iUnion (fun n => hD.inter (hG n)) hd, VectorMeasure.of_disjoint_iUnion (fun n => hD.inter (hG n)) hd]
    refine tsum_congr fun n => ?_
    rcases hs n with h1 | ⟨i, hi⟩
    · rw [h1, inter_empty, VectorMeasure.empty, VectorMeasure.empty]
    · exact h i _ (hD.inter (hG n)) (inter_subset_right.trans hi)
  rw [← inter_union_sdiff D (⋃ i, E i), VectorMeasure.of_union (disjoint_sdiff_right.mono_left inter_subset_right) (hD.inter hU) (hD.diff hU), VectorMeasure.of_union (disjoint_sdiff_right.mono_left inter_subset_right) (hD.inter hU) (hD.diff hU), key,
    h0 _ (hD.diff hU) disjoint_sdiff_left]

variable {Q Y₁ Y₂ : Type*} [MeasurableSpace Q] [MeasurableSpace Y₁] [MeasurableSpace Y₂]

theorem inter_eq_of_vanish {T : Type*} [MeasurableSpace T] (σ : SignedMeasure T) {J : Set T} (hJ : MeasurableSet J) (hσ : ∀ D, MeasurableSet D → Disjoint D J → σ D = 0) (K : Set T) (hK : MeasurableSet K) : σ (K ∩ J) = σ K := by
  rw [← VectorMeasure.of_add_of_sdiff (hK.inter hJ) hK inter_subset_left, hσ (K \ (K ∩ J)) (hK.diff (hK.inter hJ)) (by rw [sdiff_self_inter]; exact disjoint_sdiff_left), add_zero]

instance isFiniteMeasure_variation {T : Type*} [MeasurableSpace T] (μ : SignedMeasure T) : IsFiniteMeasure (VectorMeasure.variation μ) := SignedMeasure.totalVariation_eq_variation μ ▸ inferInstanceAs (IsFiniteMeasure μ.totalVariation)

/-- The product of three signed measures. -/
def prod₃ (κ : SignedMeasure Q) (f : SignedMeasure Y₁) (g : SignedMeasure Y₂) : SignedMeasure (Q × Y₁ × Y₂) := κ.prod (f.prod g (ContinuousLinearMap.mul ℝ ℝ)) (ContinuousLinearMap.mul ℝ ℝ)

theorem prod₃_apply (κ : SignedMeasure Q) (f : SignedMeasure Y₁) (g : SignedMeasure Y₂) (V : Set Q) (K : Set Y₁) (L : Set Y₂) : prod₃ κ f g (V ×ˢ K ×ˢ L) = κ V * (f K * g L) := by
  unfold prod₃
  rw [VectorMeasure.prod_apply, VectorMeasure.prod_apply]; rfl

/-- Two signed measures on a product which agree on the boxes in one box agree on its measurable subsets. -/
theorem signedMeasure_eq_of_boxes {ρ ρ' : SignedMeasure (Q × Y₁ × Y₂)} {V : Set Q} {E : Set Y₁} {F : Set Y₂} (hV : MeasurableSet V) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : ∀ V' ⊆ V, ∀ K ⊆ E, ∀ L ⊆ F, MeasurableSet V' → MeasurableSet K → MeasurableSet L → ρ (V' ×ˢ K ×ˢ L) = ρ' (V' ×ˢ K ×ˢ L)) {D : Set (Q × Y₁ × Y₂)} (hD : MeasurableSet D) (hDs : D ⊆ V ×ˢ E ×ˢ F) : ρ D = ρ' D := by
  have hB : MeasurableSet (V ×ˢ E ×ˢ F) := hV.prod (hE.prod hF)
  have g1 := generateFrom_eq_prod (MeasurableSpace.generateFrom_measurableSet (α := Q)) (generateFrom_prod (α := Y₁) (β := Y₂)) isCountablySpanning_measurableSet (isCountablySpanning_measurableSet.prod isCountablySpanning_measurableSet)
  have key : ρ.restrict (V ×ˢ E ×ˢ F) = ρ'.restrict (V ×ˢ E ×ˢ F) := by
    refine VectorMeasure.ext_of_generateFrom _ ?_ g1.symm (MeasurableSpace.isPiSystem_measurableSet.prod isPiSystem_prod) ?_
    rotate_left
    · rw [VectorMeasure.restrict_apply _ hB MeasurableSet.univ, VectorMeasure.restrict_apply _ hB MeasurableSet.univ, univ_inter]
      exact h _ subset_rfl _ subset_rfl _ subset_rfl hV hE hF
    · rintro _ ⟨V', hV', _, ⟨K, hK, L, hL, rfl⟩, rfl⟩
      have hm : MeasurableSet (V' ×ˢ K ×ˢ L) := MeasurableSet.prod hV' (MeasurableSet.prod hK hL)
      rw [VectorMeasure.restrict_apply _ hB hm, VectorMeasure.restrict_apply _ hB hm, prod_inter_prod, prod_inter_prod]
      exact h _ inter_subset_right _ inter_subset_right _ inter_subset_right (MeasurableSet.inter hV' hV) (MeasurableSet.inter hK hE) (MeasurableSet.inter hL hF)
  have := congrArg (fun σ : SignedMeasure (Q × Y₁ × Y₂) => σ D) key
  simpa only [VectorMeasure.restrict_apply _ hB hD, inter_eq_left.2 hDs] using this

variable [TopologicalSpace Q] [TopologicalSpace Y₁] [TopologicalSpace Y₂] [OpensMeasurableSpace Q] [OpensMeasurableSpace Y₁] [OpensMeasurableSpace Y₂]

/-- **From local to global.** Let `ν` be a signed measure on `Q × Y₁ × Y₂`, and let `κ`, `f_S`, `g_S` be signed measures which vanish outside `J₀`, `J₁`, `J₂`. If near each point of `J₀ × J₁ × J₂` the measure `ν` is `∑_S c_S κ × f_S × g_S` on the boxes, and `ν` vanishes outside this set, then this holds everywhere. -/
theorem eq_on_of_local {ι : Type*} [Fintype ι] (ν : SignedMeasure (Q × Y₁ × Y₂)) (κ : SignedMeasure Q) (f : ι → SignedMeasure Y₁) (g : ι → SignedMeasure Y₂) (c : ι → ℝ) {J₀ : Set Q} {J₁ : Set Y₁} {J₂ : Set Y₂}
    (hJ₀ : MeasurableSet J₀) (hJ₁ : MeasurableSet J₁) (hJ₂ : MeasurableSet J₂) (hL : IsLindelof (J₀ ×ˢ J₁ ×ˢ J₂)) (hν : ∀ D, MeasurableSet D → Disjoint D (J₀ ×ˢ J₁ ×ˢ J₂) → ν D = 0)
    (hκ : ∀ D, MeasurableSet D → Disjoint D J₀ → κ D = 0) (hf : ∀ S D, MeasurableSet D → Disjoint D J₁ → f S D = 0) (hg : ∀ S D, MeasurableSet D → Disjoint D J₂ → g S D = 0)
    (h : ∀ q ∈ J₀, ∀ x ∈ J₁, ∀ y ∈ J₂, ∃ V ∈ 𝓝 q, ∃ E ∈ 𝓝 x, ∃ F ∈ 𝓝 y, ∀ V' ⊆ V, ∀ K ⊆ E, ∀ L ⊆ F, MeasurableSet V' → MeasurableSet K → MeasurableSet L →
      ν (V' ×ˢ K ×ˢ L) = ∑ S, c S * (κ V' * (f S K * g S L)))
    {V : Set Q} {K : Set Y₁} {L : Set Y₂} : ν (V ×ˢ K ×ˢ L) = ∑ S, c S * (κ V * (f S K * g S L)) := by
  let ρ : SignedMeasure (Q × Y₁ × Y₂) := ∑ S, c S • prod₃ κ (f S) (g S)
  have hρ : ∀ D, ρ D = ∑ S, c S * prod₃ κ (f S) (g S) D := fun D => by
    simp only [ρ]
    exact (map_sum (⟨⟨fun σ : SignedMeasure (Q × Y₁ × Y₂) => σ D, rfl⟩, fun _ _ => rfl⟩ : SignedMeasure (Q × Y₁ × Y₂) →+ ℝ) _ _)
  have hρ' : ∀ (V : Set Q) (K : Set Y₁) (L : Set Y₂), ρ (V ×ˢ K ×ˢ L) = ∑ S, c S * (κ V * (f S K * g S L)) := fun V K L => by
    rw [hρ]; exact Finset.sum_congr rfl fun S _ => by rw [prod₃_apply]
  have hJ : MeasurableSet (J₀ ×ˢ J₁ ×ˢ J₂) := hJ₀.prod (hJ₁.prod hJ₂)
  -- the product measures vanish outside `J`
  have h0 : ∀ D, MeasurableSet D → Disjoint D (J₀ ×ˢ J₁ ×ˢ J₂) → ρ D = 0 := fun D hD hdis => by
    rw [hρ]
    refine Finset.sum_eq_zero fun S _ => ?_
    have e : prod₃ κ (f S) (g S) = (prod₃ κ (f S) (g S)).restrict (J₀ ×ˢ J₁ ×ˢ J₂) := by
      have z₀ := inter_eq_of_vanish κ hJ₀ hκ
      have z₁ := inter_eq_of_vanish (f S) hJ₁ (hf S)
      have z₂ := inter_eq_of_vanish (g S) hJ₂ (hg S)
      refine VectorMeasure.ext fun D hD => signedMeasure_eq_of_boxes MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ (fun V' _ K _ L _ hV' hK hL => ?_) hD (by simp)
      rw [VectorMeasure.restrict_apply _ hJ (hV'.prod (hK.prod hL)), prod_inter_prod, prod_inter_prod, prod₃_apply, prod₃_apply, z₀ V' hV', z₁ K hK, z₂ L hL]
    rw [e, VectorMeasure.restrict_apply _ hJ hD, hdis.inter_eq, VectorMeasure.empty, mul_zero]
  -- a countable cover by small boxes
  choose! V₁ hV₁ E₁ hE₁ F₁ hF₁ hloc using h
  let U : Q × Y₁ × Y₂ → Set (Q × Y₁ × Y₂) := fun p => interior (V₁ p.1 p.2.1 p.2.2) ×ˢ interior (E₁ p.1 p.2.1 p.2.2) ×ˢ interior (F₁ p.1 p.2.1 p.2.2)
  obtain ⟨t, ht, hts, hcov⟩ := hL.elim_nhds_subcover U fun p hp => prod_mem_nhds (interior_mem_nhds.2 (hV₁ _ hp.1 _ hp.2.1 _ hp.2.2)) (prod_mem_nhds (interior_mem_nhds.2 (hE₁ _ hp.1 _ hp.2.1 _ hp.2.2)) (interior_mem_nhds.2 (hF₁ _ hp.1 _ hp.2.1 _ hp.2.2)))
  have := ht.to_subtype
  have e : ν = ρ := by
    refine signedMeasure_eq_of_cover (E := fun p : t => U p.1) (fun p => isOpen_interior.measurableSet.prod (isOpen_interior.measurableSet.prod isOpen_interior.measurableSet)) (fun p D hD hDs => ?_) fun D hD hdis => ?_
    · refine signedMeasure_eq_of_boxes isOpen_interior.measurableSet isOpen_interior.measurableSet isOpen_interior.measurableSet (fun V' hV' K hK L hL m1 m2 m3 => ?_) hD hDs
      have hp := hts p.1 p.2
      rw [hρ']
      exact hloc _ hp.1 _ hp.2.1 _ hp.2.2 V' (hV'.trans interior_subset) K (hK.trans interior_subset) L (hL.trans interior_subset) m1 m2 m3
    · have hd' : Disjoint D (J₀ ×ˢ J₁ ×ˢ J₂) := hdis.mono_right fun p hp => by
        obtain ⟨q, hq, hq'⟩ := mem_iUnion₂.1 (hcov hp)
        exact mem_iUnion.2 ⟨⟨q, hq⟩, hq'⟩
      rw [hν D hD hd', h0 D hD hd']
  rw [e, hρ']

omit [OpensMeasurableSpace Q] [OpensMeasurableSpace Y₁] [OpensMeasurableSpace Y₂] [TopologicalSpace Q] [TopologicalSpace Y₁] [TopologicalSpace Y₂] in
/-- A signed measure which vanishes outside finitely many disjoint sets is the sum of its values on them. -/
theorem signedMeasure_univ_eq_sum {T π : Type*} [MeasurableSpace T] (ν : SignedMeasure T) (P : Finset π) (B : π → Set T) (hB : ∀ p ∈ P, MeasurableSet (B p)) (hd : (P : Set π).PairwiseDisjoint B) (h0 : ∀ D, MeasurableSet D → (∀ p ∈ P, Disjoint D (B p)) → ν D = 0) :
    ν univ = ∑ p ∈ P, ν (B p) := by
  classical
  have hU : MeasurableSet (⋃ p ∈ P, B p) := Finset.measurableSet_biUnion _ hB
  have h1 : ∀ s ⊆ P, ν (⋃ p ∈ s, B p) = ∑ p ∈ s, ν (B p) := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      have hs' := (Finset.subset_insert a s).trans hs
      have hdis : Disjoint (B a) (⋃ p ∈ s, B p) := disjoint_iUnion₂_right.2 fun p hp => hd (hs (Finset.mem_insert_self _ _)) (hs' hp) fun e => ha (by rw [e]; exact hp)
      have hm : MeasurableSet (⋃ p ∈ s, B p) := Finset.measurableSet_biUnion s fun p hp => hB p (hs' hp)
      rw [Finset.set_biUnion_insert, VectorMeasure.of_union hdis (hB _ (hs (Finset.mem_insert_self _ _))) hm, ih hs', Finset.sum_insert ha]
  rw [← VectorMeasure.of_add_of_sdiff hU MeasurableSet.univ (subset_univ _), h1 P subset_rfl,
    h0 _ (MeasurableSet.univ.diff hU) fun p hp => disjoint_sdiff_left.mono_right (subset_biUnion_of_mem (u := B) (show p ∈ (P : Set π) from hp)), add_zero]

/-- **The integral of a union from the formulas near the pairs of parts.** Let `μ` be a signed measure on a set `X₁` of members with `j` parts, `m` the map `x ↦ {(q, x_i, x ∖ x_i)}_i` and `ν` the measure of the parts (`exists_partMeasure`). Let `ν` vanish outside finitely many products `J₀ × J₁ p × J₂ p`, one for each pair `p` of classes, and let near each point of these sets
`k ν(V × K × L) = ∑_S c_S κ(V) f_S(K) g_S(L)`.
Then `k j μ(X) = κ(Q) ∑_p ∑_S c_S f_S(Y₁) g_S(Y₂)`. -/
theorem card_mul_measure_eq_sum [MeasurableSpace X] {m : X → Multiset (Q × Y₁ × Y₂)} {μ : SignedMeasure X} {ν : SignedMeasure (Q × Y₁ × Y₂)} {N j : ℕ} (hν : ∀ Z, MeasurableSet Z → ν Z = ∑ r ∈ Finset.range N, μ {x | r < countIn m Z x})
    (hj : j ≤ N) {X₁ : Set X} (hX : MeasurableSet X₁) (hμ : ∀ D, MeasurableSet D → Disjoint D X₁ → μ D = 0) (h1 : ∀ x ∈ X₁, (m x).card = j) (h2 : ∀ x ∉ X₁, m x = 0)
    {ι π : Type*} [Fintype ι] (P : Finset π) (κ : SignedMeasure Q) (f : π → ι → SignedMeasure Y₁) (g : π → ι → SignedMeasure Y₂) (c : π → ι → ℝ) (k : ℝ) {J₀ : Set Q} {J₁ : π → Set Y₁} {J₂ : π → Set Y₂}
    (hJ₀ : MeasurableSet J₀) (hJ₁ : ∀ p, MeasurableSet (J₁ p)) (hJ₂ : ∀ p, MeasurableSet (J₂ p)) (hL : ∀ p, IsLindelof (J₀ ×ˢ J₁ p ×ˢ J₂ p)) (hd : (P : Set π).PairwiseDisjoint fun p => J₀ ×ˢ J₁ p ×ˢ J₂ p)
    (h0 : ∀ D, MeasurableSet D → (∀ p ∈ P, Disjoint D (J₀ ×ˢ J₁ p ×ˢ J₂ p)) → ν D = 0)
    (hκ : ∀ D, MeasurableSet D → Disjoint D J₀ → κ D = 0) (hf : ∀ p S D, MeasurableSet D → Disjoint D (J₁ p) → f p S D = 0) (hg : ∀ p S D, MeasurableSet D → Disjoint D (J₂ p) → g p S D = 0)
    (h : ∀ p ∈ P, ∀ q ∈ J₀, ∀ x ∈ J₁ p, ∀ y ∈ J₂ p, ∃ V ∈ 𝓝 q, ∃ E ∈ 𝓝 x, ∃ F ∈ 𝓝 y, ∀ V' ⊆ V, ∀ K ⊆ E, ∀ L ⊆ F, MeasurableSet V' → MeasurableSet K → MeasurableSet L →
      k * ν ((V' ∩ J₀) ×ˢ (K ∩ J₁ p) ×ˢ (L ∩ J₂ p)) = ∑ S, c p S * (κ V' * (f p S K * g p S L))) :
    k * (j * μ univ) = κ univ * ∑ p ∈ P, ∑ S, c p S * (f p S univ * g p S univ) := by
  have hB : ∀ p, MeasurableSet (J₀ ×ˢ J₁ p ×ˢ J₂ p) := fun p => hJ₀.prod ((hJ₁ p).prod (hJ₂ p))
  have key : ∀ p ∈ P, k * ν (J₀ ×ˢ J₁ p ×ˢ J₂ p) = ∑ S, c p S * (κ univ * (f p S univ * g p S univ)) := fun p hp => by
    have e : ∀ D, MeasurableSet D → (k • ν.restrict (J₀ ×ˢ J₁ p ×ˢ J₂ p)) D = k * ν (D ∩ J₀ ×ˢ J₁ p ×ˢ J₂ p) := fun D hD => by
      change k * _ = _
      rw [VectorMeasure.restrict_apply _ (hB p) hD]
    have h3 := eq_on_of_local (k • ν.restrict (J₀ ×ˢ J₁ p ×ˢ J₂ p)) κ (f p) (g p) (c p) hJ₀ (hJ₁ p) (hJ₂ p) (hL p) (fun D hD hdis => by rw [e D hD, hdis.inter_eq, VectorMeasure.empty, mul_zero]) hκ (hf p) (hg p)
      (fun q hq x hx y hy => by
        obtain ⟨V, hV, E, hE, F, hF, h4⟩ := h p hp q hq x hx y hy
        refine ⟨V, hV, E, hE, F, hF, fun V' hV' K hK L hL m1 m2 m3 => ?_⟩
        rw [e _ (m1.prod (m2.prod m3)), prod_inter_prod, prod_inter_prod]
        exact h4 V' hV' K hK L hL m1 m2 m3) (V := univ) (K := univ) (L := univ)
    rwa [univ_prod_univ, univ_prod_univ, e _ MeasurableSet.univ, univ_inter] at h3
  rw [← partMeasure_univ_of_card hν hj hX hμ h1 h2, signedMeasure_univ_eq_sum ν P _ (fun p _ => hB p) hd h0, Finset.mul_sum, Finset.sum_congr rfl key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

end Global

end SFT
