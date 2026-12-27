import SFT.Invariance.MarkedMean
import SFT.Invariance.BlockIndex
import SFT.Invariance.SheetSard

/-!
# Generic values of the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15.

Let `Λ` be a perturbation for the buildings with a marked sphere (`MarkedPerturbation`), on a representative `R` of `∂̄_J̃`. The solutions with `ind D = i` form a weighted branched space of dimension `i - 1`, and the value of the marked sphere is a smooth map from it to `Q`, `dim Q = 2 n - 1`.

* `exists_null_near`: near a solution, for a smooth map `Φ : Q → E`: there is a null set `Z ⊆ E` such that a solution `γ` with the value `q`, `Φ(q) ∉ Z` and `ind D ≤ 2 n` has `ind D = 2 n` and is isolated among the rigid blocks over `q`;
* `isLindelof_solutions`: the solutions lie in countably many compact sets;
* **`exists_null_of_generic`**: one null set for all solutions;
* **`null_not_generic`**: near every point of `Q`, read in the chart, the values `q₀` which are not generic (`IsGenericValue`, `NoLowIndex`) form a null set; **`dense_generic`**: the generic values are dense. In particular they exist.

Over a generic value the rigid blocks are isolated. The condition of the theorem on the invariance is the stronger `IsRegularValue` of `SFT/Invariance/RegularValue.lean`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation Polyfold.MPolyfold

noncomputable section

namespace SFT

open Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0}

namespace MarkedPerturbation

variable (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

include h in
/-- The value of `markVal` at an object over a solution. -/
theorem markVal_eq {γ : Building H 3 (δ.δ 0).δ} (hγ : IsSolutionFor 𝒰 Λ γ) {q : Q} (hq : γ.HasMarkValue q) (Φ : Q → E) {y : R.S.A.Obj} (hy : R.g y = buildingClass δ γ) : markVal R Φ y = ULift.up (Φ q) := by
  refine congrArg ULift.up ?_
  rw [hy, markMeanC_buildingClass]
  exact hq.markMean_eq (h.isMarked hγ).marks Φ

include h hn hR in
/-- **Regular values near a solution.** -/
theorem exists_null_near [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) :
    ∃ V ∈ @nhds (BldSpace δ) _ (buildingClass δ α), ∃ Z : Set E, μ Z = 0 ∧ ∀ γ : Building H 3 (δ.δ 0).δ, buildingClass δ γ ∈ V → IsSolutionFor 𝒰 Λ γ → ∀ (j : ℤ) (q : Q), HasInd R γ j → j ≤ 2 * n → γ.HasMarkValue q → Φ q ∉ Z →
      j = 2 * n ∧ ∀ᶠ z in @nhds (BldSpace δ) _ (buildingClass δ γ), ∀ γ' : Building H 3 (δ.δ 0).δ, buildingClass δ γ' = z → IsRigidBlock R 𝒰 Λ q γ' → buildingClass δ γ' = buildingClass δ γ := by
  classical
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  obtain ⟨i, hi, -⟩ := h.existsUnique_ind hR hF hα
  have hV₁ := h.eventually_hasInd hR hF hft hα hi
  by_cases hi2 : 2 * (n : ℤ) < i
  · refine ⟨_, hV₁, ∅, measure_empty, fun γ h1 hγ j q hj hj2 _ _ => ?_⟩
    have := (h.existsUnique_ind hR hF hγ).unique (h1 γ rfl hγ) hj
    omega
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  have hpos : 0 < pullΛ R Λ (R.F x) := by rw [pullΛ_section hR hF.1.1.1 Λ hx]; exact hα.2
  have hxU : R.g x ∈ 𝒰 := hx ▸ hα.1
  have hidx := h.isIndexAt_of_hasInd hR hF hα hi hx
  have hgp := h.generalPos x hxU hpos
  -- the index is not negative
  have h0 : 0 ≤ i - 1 := by
    obtain ⟨h1, h2⟩ := hgp
    have h3 := R.S.A.X.PObj.levelVal_levelMk 1 x h1
    obtain ⟨O, k, s, σ, hO, hxO, hrep⟩ := (scPlusGermClass R.S.A).hasRepNear (h.multi.2 _ (h3.symm ▸ hxU : R.g (R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.levelMk 1 x h1)) ∈ 𝒰))
    obtain ⟨c, hc, hxc⟩ := StrongBundle.exists_chart_mem R.S.A.B (R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.levelMk 1 x h1))
    have d : LocalLinData R.S.A (pullΛ R Λ) (R.S.A.X.PObj.levelMk 1 x h1) := ⟨O, hO, k, s, σ, hrep, c.restrict (s := c.φ.source ∩ O) inter_subset_left (c.φ.isOpen_source.inter hO), (R.S.A.B.isChart_of_mem hc).restrict _ _, fun _ hy => hy.2, ⟨hxc, hxO⟩⟩
    exact index_nonneg hF (hasScPlusSectionsThrough_rep R) (h3.symm ▸ h.mem_smoothSet hR hF hα hx) d (support_nonempty hF d (by rw [h3]; exact hpos)) h2 (by rw [h3]; exact hidx)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
  have hdim : finrank ℝ E = 2 * n - 1 := H.dim
  have hkE : k ≤ finrank ℝ E := by omega
  obtain ⟨K, -, hKd⟩ := exists_kernelBranching_over hF hft (hasScPlusSectionsThrough_rep R) isOpen_univ (mem_univ x) ((scPlusGermClass R.S.A).hasRepNear (h.multi.2 _ hxU)) hpos hgp (n := k) (hk ▸ hidx)
  -- the null set of one sheet
  have key : ∀ a : K.ι, ∃ V : Set R.S.A.Obj, IsOpen V ∧ x ∈ V ∧ ∃ Z : Set E, μ Z = 0 ∧ ∀ y ∈ K.M a, y ∈ V → (markVal R Φ y).down ∉ Z → k = finrank ℝ E ∧ ∀ᶠ z in 𝓝 y, z ∈ K.M a → markVal R Φ z = markVal R Φ y → z = y := fun a => by
    let _ := R.S.A.X.PObj.paracompactSpace_subtype (K.M a)
    have hd : R.S.A.X.PObj.IsSubmanifoldOfDim (K.M a) k := hKd a ▸ K.isSubmanifoldOfDim a
    exact exists_null_of_sheet μ (isScSmoothMap_markVal (R := R) hΦ) (hd.hasCornerStructureOfDim_of_hasTameInducedStructure (K.hasTameInducedStructure a)) hkE (K.mem_M a)
  choose V hVo hxV Z hZ0 hZ using key
  let W : Set R.S.A.Obj := K.U ∩ ⋂ a, V a
  have hWo : IsOpen W := K.isOpen_U.inter (isOpen_iInter_of_finite hVo)
  have hxW : x ∈ W := ⟨K.mem_U, mem_iInter.2 hxV⟩
  refine ⟨_, inter_mem hV₁ ((isOpen_image_g R hWo).mem_nhds ⟨x, hxW, hx⟩), ⋃ a, Z a, measure_iUnion_null hZ0, ?_⟩
  rintro γ ⟨h1, y, ⟨hyU, hyV⟩, hy⟩ hγ j q hj hj2 hq hqZ
  -- the solutions in `U` lie on the sheets
  have hsheet : ∀ (z : R.S.A.Obj) (γ' : Building H 3 (δ.δ 0).δ), z ∈ K.U → R.g z = buildingClass δ γ' → IsSolutionFor 𝒰 Λ γ' → ∃ a, z ∈ K.M a := fun z γ' hzU hz hs => by
    refine (LocalBranchingStructure.mem_supp_iff K.toLocalBranchingStructure hzU).1 (?_ : (0 : ℚ) < (pullΛ R Λ (R.F z) : ℚ))
    rw [pullΛ_section hR hF.1.1.1 Λ hz]
    exact_mod_cast hs.2
  have hfy := h.markVal_eq hγ hq Φ hy
  have hreg : ∀ a, y ∈ K.M a → k = finrank ℝ E ∧ ∀ᶠ z in 𝓝 y, z ∈ K.M a → markVal R Φ z = markVal R Φ y → z = y := fun a ha =>
    hZ a y ha (mem_iInter.1 hyV a) (by rw [hfy]; exact fun h2 => hqZ (mem_iUnion.2 ⟨a, h2⟩))
  obtain ⟨a₀, ha₀⟩ := hsheet y γ hyU hy hγ
  have hij := (h.existsUnique_ind hR hF hγ).unique (h1 γ rfl hγ) hj
  refine ⟨by have := (hreg a₀ ha₀).1; omega, ?_⟩
  have hiso : ∀ a, ∀ᶠ z in 𝓝 y, z ∈ K.M a → markVal R Φ z = markVal R Φ y → z = y := fun a => by
    by_cases ha : y ∈ K.M a
    · exact (hreg a ha).2
    · -- the sheets are closed in `U`
      have h2 : IsClosed (range (Set.inclusion (K.subset_U a))) := (K.isProperMap a).isClosed_range
      have h3 : ∀ᶠ z : K.U in 𝓝 ⟨y, hyU⟩, z.1 ∉ K.M a := by
        filter_upwards [h2.isOpen_compl.mem_nhds (show (⟨y, hyU⟩ : K.U) ∈ (range (Set.inclusion (K.subset_U a)))ᶜ from by rintro ⟨w, hw⟩; exact ha ((show w.1 = y from congrArg Subtype.val hw) ▸ w.2))] with z hz h4
        exact hz ⟨⟨z.1, h4⟩, rfl⟩
      have h4 := eventually_nhdsWithin_iff.1 ((eventually_nhds_subtype_iff K.U ⟨y, hyU⟩ fun z => z ∉ K.M a).1 h3)
      filter_upwards [h4, K.isOpen_U.mem_nhds hyU] with z h5 h6 h7
      exact (h5 h6 h7).elim
  obtain ⟨W', hW', hW'o, hyW'⟩ := eventually_nhds_iff.1 ((eventually_all.2 hiso).and (K.isOpen_U.mem_nhds hyU))
  refine Filter.mem_of_superset ((isOpen_image_g R hW'o).mem_nhds ⟨y, hyW', hy⟩) ?_
  rintro _ ⟨z, hz, rfl⟩ γ' hγ' hr
  obtain ⟨h5, h6⟩ := hW' z hz
  obtain ⟨a, ha⟩ := hsheet z γ' h6 hγ'.symm hr.1
  have h7 := h5 a ha ((h.markVal_eq hr.1 hr.2.2 Φ hγ'.symm).trans hfy.symm)
  rw [hγ', h7, hy]

include h in
/-- The solutions lie in countably many compact sets. -/
theorem isLindelof_solutions (hc : ModuliCompact δ) (hN : H.IsNondegenerate) : IsLindelof {z : BldSpace δ | ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z ∧ IsSolutionFor 𝒰 Λ α} := by
  let I : Set (Invariants H) := insert sphereInv ((· + sphereInv) '' ⋃ C : ℕ, {t : Invariants H | maxHeight δ t ≠ 0 ∧ t.1.2.2 = 0 ∧ totalPeriod t.2.2 ≤ C ∧ t.1.1 ≤ C ∧ (-t.1.2.1 : ℝ) ≤ C})
  have hI : I.Countable := ((countable_iUnion fun C : ℕ => (hc.finite_invariants_le hN C).countable).image _).insert _
  have h1 : {z : BldSpace δ | ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z ∧ IsSolutionFor 𝒰 Λ α} =
      ⋃ i ∈ I, ⋃ a ∈ {a : BClass H | ∃ α : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ α ∧ α.inv = i ∧ α.cls = a}, {z : BldSpace δ | ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z ∧ α.cls = a ∧ IsSolutionFor 𝒰 Λ α} := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun i _ => iUnion₂_subset fun a _ => ?_)
    · rintro _ ⟨α, rfl, hα⟩
      refine mem_iUnion₂.2 ⟨α.inv, ?_, mem_iUnion₂.2 ⟨α.cls, ⟨α, hα, rfl, rfl⟩, α, rfl, rfl, hα⟩⟩
      rcases h.inv α hα with h2 | ⟨t, ht, h2⟩
      · exact Or.inl h2
      · refine Or.inr ⟨t, ?_, h2.symm⟩
        have h6 : α.inv.1.2.2 = 3 := ncard_mark.trans (h.isMarked hα).marks
        rw [h2] at h6
        obtain ⟨C, hC⟩ := exists_nat_ge (max (totalPeriod t.2.2) (max t.1.1 (-t.1.2.1 : ℝ)))
        exact mem_iUnion.2 ⟨C, ht, Nat.add_right_cancel (h6.trans (Nat.zero_add 3).symm), (le_max_left _ _).trans hC, (le_max_left _ _).trans ((le_max_right _ _).trans hC), (le_max_right _ _).trans ((le_max_right _ _).trans hC)⟩
    · rintro _ ⟨α, rfl, -, hα⟩
      exact ⟨α, rfl, hα⟩
  rw [h1]
  exact hI.isLindelof_biUnion fun i _ => (h.finite_cls i).isLindelof_biUnion fun a _ => (h.compact a).isLindelof

include h hn hR in
/-- **One null set for all solutions**: if `Φ(q₀)` lies outside of it, `q₀` is a generic value. -/
theorem exists_null_of_generic [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (hc : ModuliCompact δ) (hN : H.IsNondegenerate) {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) :
    ∃ Z : Set E, μ Z = 0 ∧ ∀ q₀ : Q, Φ q₀ ∉ Z → IsGenericValue R 𝒰 Λ q₀ ∧ NoLowIndex R 𝒰 Λ q₀ := by
  classical
  have hF := (isTameFredholm_rep hn hR).1
  have key : ∀ z : BldSpace δ, ∃ (V : Set (BldSpace δ)) (Z : Set E), z ∈ {z : BldSpace δ | ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z ∧ IsSolutionFor 𝒰 Λ α} → V ∈ 𝓝 z ∧ μ Z = 0 ∧
      ∀ γ : Building H 3 (δ.δ 0).δ, buildingClass δ γ ∈ V → IsSolutionFor 𝒰 Λ γ → ∀ (j : ℤ) (q : Q), HasInd R γ j → j ≤ 2 * n → γ.HasMarkValue q → Φ q ∉ Z →
        j = 2 * n ∧ ∀ᶠ z in @nhds (BldSpace δ) _ (buildingClass δ γ), ∀ γ' : Building H 3 (δ.δ 0).δ, buildingClass δ γ' = z → IsRigidBlock R 𝒰 Λ q γ' → buildingClass δ γ' = buildingClass δ γ := fun z => by
    by_cases hz : ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z ∧ IsSolutionFor 𝒰 Λ α
    · obtain ⟨α, rfl, hα⟩ := hz
      obtain ⟨V, hV, Z, hZ, h1⟩ := h.exists_null_near hn hR μ hΦ hα
      exact ⟨V, Z, fun _ => ⟨hV, hZ, h1⟩⟩
    · exact ⟨∅, ∅, fun h1 => (hz h1).elim⟩
  choose V Z hVZ using key
  obtain ⟨t, ht, hts, hcov⟩ := (h.isLindelof_solutions hc hN).elim_nhds_subcover V fun z hz => (hVZ z hz).1
  refine ⟨⋃ z ∈ t, Z z, (measure_biUnion_null_iff ht).2 fun z hz => (hVZ z (hts z hz)).2.1, fun q₀ hq₀ => ?_⟩
  have main : ∀ (γ : Building H 3 (δ.δ 0).δ) (j : ℤ), IsSolutionFor 𝒰 Λ γ → HasInd R γ j → j ≤ 2 * n → γ.HasMarkValue q₀ → j = 2 * n ∧ ∀ᶠ z in @nhds (BldSpace δ) _ (buildingClass δ γ), ∀ γ' : Building H 3 (δ.δ 0).δ, buildingClass δ γ' = z → IsRigidBlock R 𝒰 Λ q₀ γ' → buildingClass δ γ' = buildingClass δ γ := fun γ j hγ hj hj2 hq => by
    obtain ⟨z, hz, h1⟩ := mem_iUnion₂.1 (hcov ⟨γ, rfl, hγ⟩)
    exact (hVZ z (hts z hz)).2.2 γ h1 hγ j q₀ hj hj2 hq fun h2 => hq₀ (mem_iUnion₂.2 ⟨z, hz, h2⟩)
  refine ⟨fun β hβ => (main β _ hβ.1 hβ.2.1 le_rfl hβ.2.2).2, fun β i hβ hi hq => ?_⟩
  by_contra h1
  have := (main β i hβ hi (by omega) hq).1
  omega

/-- A smooth map `Q → E` which is the chart near a given point. -/
theorem _root_.SFT.exists_contMDiff_eq_extChartAt (q₁ : Q) : ∃ Φ : Q → E, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ ∧ ∀ᶠ q in 𝓝 q₁, Φ q = extChartAt 𝓘(ℝ, E) q₁ q := by
  let f : SmoothBumpFunction 𝓘(ℝ, E) q₁ := Classical.arbitrary _
  refine ⟨fun q => f q • extChartAt 𝓘(ℝ, E) q₁ q, f.contMDiff_smul (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞)), ?_⟩
  filter_upwards [f.eventuallyEq_one] with q hq
  rw [hq]
  exact one_smul ℝ _

include h hn hR in
/-- **Almost every value of the marked sphere is generic**: near each point `q₁ ∈ Q`, in the chart, the values which are not generic form a null set. -/
theorem null_not_generic [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (q₁ : Q) :
    ∃ O ∈ 𝓝 q₁, μ (extChartAt 𝓘(ℝ, E) q₁ '' {q₀ ∈ O | ¬ (IsGenericValue R 𝒰 Λ q₀ ∧ NoLowIndex R 𝒰 Λ q₀)}) = 0 := by
  obtain ⟨Φ, hΦ, h1⟩ := exists_contMDiff_eq_extChartAt (E := E) q₁
  obtain ⟨Z, hZ, h2⟩ := h.exists_null_of_generic hn hR μ hc hN hΦ
  refine ⟨_, h1, measure_mono_null ?_ hZ⟩
  rintro _ ⟨q, ⟨h3, h4⟩, rfl⟩
  by_contra h5
  exact h4 (h2 q (by rw [show Φ q = _ from h3]; exact h5))

include h hn hR in
/-- **The generic values are dense.** -/
theorem dense_generic (hc : ModuliCompact δ) (hN : H.IsNondegenerate) : Dense {q₀ : Q | IsGenericValue R 𝒰 Λ q₀ ∧ NoLowIndex R 𝒰 Λ q₀} := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  refine dense_iff_inter_open.2 fun O hO ⟨q₁, hq₁⟩ => ?_
  obtain ⟨O', hO', h1⟩ := h.null_not_generic hn hR (Measure.addHaar : Measure E) hc hN q₁
  by_contra h2
  have h3 : extChartAt 𝓘(ℝ, E) q₁ '' (O ∩ O') ∈ 𝓝 (extChartAt 𝓘(ℝ, E) q₁ q₁) := by
    have h4 := extChartAt_image_nhds_mem_nhds_of_boundaryless (I := 𝓘(ℝ, E)) (x := q₁) (inter_mem (hO.mem_nhds hq₁) hO')
    exact h4
  have h5 : O ∩ O' ⊆ {q₀ ∈ O' | ¬ (IsGenericValue R 𝒰 Λ q₀ ∧ NoLowIndex R 𝒰 Λ q₀)} := fun q hq => ⟨hq.2, fun h4 => h2 ⟨q, hq.1, h4⟩⟩
  exact (Measure.measure_pos_of_mem_nhds (Measure.addHaar : Measure E) h3).ne' (measure_mono_null (image_mono h5) h1)

end MarkedPerturbation

end SFT
