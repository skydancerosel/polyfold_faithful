import SFT.Marked.InteriorFull
import SFT.Marked.LocalProduct

/-!
# The measures of the forms live on the interior solutions

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Theorems 9.5.4 and 15.4.1.

* `interiorSet 𝒰 Λ a`: the solutions with one floor in the class `a`.
* `PerturbationOver.isStrataTransversal`: the branches of the solutions are transversal to all strata.
* **`PerturbationOver.exists_signedMeasure`**: the measure `partMeasure` of a form on the solutions of a class is a signed measure on the Borel sets of the space of buildings, and it vanishes outside a Borel set of interior solutions. For forms of degree `0` it is a finite sum of point masses.
* `exists_classMeasure`: the same for `classMeasure`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

open Classical in
/-- A finite sum of point masses is a signed measure. -/
theorem exists_pointMeasure {X ζ : Type*} [MeasurableSpace X] (s : Finset ζ) (P : ζ → X) (c : ζ → ℝ) : ∃ f : SignedMeasure X, ∀ K, MeasurableSet K → f K = ∑ z ∈ s, if P z ∈ K then c z else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ => rfl⟩
  | insert z s hz ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨c z • (Measure.dirac (P z)).toSignedMeasure + f, fun K hK => ?_⟩
    rw [Finset.sum_insert hz, ← hf K hK, add_apply, smul_apply, Measure.toSignedMeasure_apply_measurable hK, Measure.real, Measure.dirac_apply' _ hK, indicator_apply]
    split_ifs <;> simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- **The interior solutions** in the class `a`: the ones with one floor. -/
def interiorSet (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (a : BClass H) : Set (BldSpace δ) :=
  {z | ∃ α : Building H 3 (δ.δ 0).δ, z = buildingClass δ α ∧ α.data.top = 0 ∧ α.cls = a ∧ IsSolutionFor 𝒰 Λ α}

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}

/-- The building over a point of `V ∩ supp Θ`: a solution in the class `a`. -/
theorem exists_solution_of_mem (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {a : BClass H} {y : R.S.A.Obj} (hy : y ∈ classPart R 𝒰 a) (hpos : 0 < modelTheta R Λ y) :
    ∃ α : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ α ∧ α.cls = a ∧ IsSolutionFor 𝒰 Λ α := by
  obtain ⟨α, hα⟩ := exists_g_eq R y
  have h1 : R.g y ∈ 𝒰 ∩ classSet δ a := hy
  rw [hα] at h1
  refine ⟨α, hα, mem_classSet_iff.1 h1.2, h1.1, ?_⟩
  rw [← pullΛ_section hR (isTameFredholm_rep hn hR).1.1.1.1 Λ hα]
  have h2 : (0 : ℚ) < (pullΛ R Λ (R.F y) : ℚ) := hpos
  exact_mod_cast h2

namespace PerturbationOver

variable (h : PerturbationOver R 𝒰 Λ) {a : BClass H} {m : ℕ} {o : PtOrientation R hn hR}

include h in
/-- **The branches of the solutions are transversal to all strata.** -/
theorem isStrataTransversal {V : Set R.S.A.Obj} (hV : V ⊆ classPart R 𝒰 a) : R.S.A.X.IsStrataTransversal V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) o) := by
  have hF := (isTameFredholm_rep hn hR).1
  have hft := (isTameFredholm_rep hn hR).2
  rintro y ⟨hyV, hpos⟩ hys g hg
  obtain ⟨x, rfl⟩ : ∃ x : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 x = y := ⟨R.S.A.X.PObj.levelMk 1 y (mem_iInter.1 hys 1), R.S.A.X.PObj.levelVal_levelMk 1 _ _⟩
  have h0 : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by
    have h1 : (0 : ℚ) < modelTheta R Λ (R.S.A.X.PObj.levelVal 1 x) := hpos
    exact_mod_cast h1
  obtain ⟨K⟩ := h.nonempty_kernelBranching hF hft (hV hyV) h0
  obtain ⟨L, hL, rfl⟩ := exists_linOr_of_mem_support hF (hasScPlusSectionsThrough_rep R) o K K.mem_U hys hg
  obtain ⟨p, S, hS, hLS⟩ := exists_reads_of_mem_support hF (hasScPlusSectionsThrough_rep R) K K.mem_U hys hL
  obtain ⟨h1, h2⟩ := h.generalPos_classPart (hV hyV) h0
  rw [show R.S.A.X.PObj.levelMk 1 (R.S.A.X.PObj.levelVal 1 x) h1 = x from R.S.A.X.PObj.levelVal_injective 1 (R.S.A.X.PObj.levelVal_levelMk 1 _ h1)] at h2
  exact (hasReducedCodim_linOr_iff (isTame_rep R) hF.2 hys _ hS hLS (h2 L hL) _).2 rfl

include h in
/-- **A solution with `ind D = 1` has one floor.** At a solution in general position the number of floors above the lowest one is the codimension of the reduced tangent space in the kernel of a branch, and here the kernels are zero. -/
theorem top_eq_zero_of_ind_one (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (hi : HasInd R α 1) : α.data.top = 0 := by
  have hF := (isTameFredholm_rep hn hR).1
  obtain ⟨x₀, hx⟩ := surjective_g R (buildingClass δ α)
  obtain ⟨y, rfl, hs, hpos, ⟨d⟩, hred⟩ := h.exists_level hR hF hα hx
  obtain ⟨L, hL⟩ := SBLocalization.support_nonempty hF d hpos
  obtain ⟨c⟩ := R.S.A.X.PObj.nonempty_presentedChart (R.S.A.X.PObj.levelVal 1 y)
  have h1 := hred L hL c.φ c.isChart c.mem_source c.n c.W c.T c.hT
  have h2 : Surjective L := fun w => let ⟨b, hb⟩ := h1 w; ⟨b.1, hb⟩
  have h5 : quotDim (LinearMap.ker L) (MPolyfold.reducedTangentFiber c.isChart c.mem_source c.T) = R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 y) := by rw [quotDim_ker_eq L _ h1, MPolyfold.quotDim_reducedTangentFiber (isTame_rep R) hs c]
  have h6 : LinearMap.ker L = ⊥ := by
    obtain ⟨_, hf⟩ := finrank_ker_of_isIndexAt hF (hasScPlusSectionsThrough_rep R) hs d hL (h.isIndexAt_of_hasInd hR hF hα hi hx)
    exact Submodule.finrank_eq_zero.1 (by exact_mod_cast (hf h2).trans (sub_self 1))
  rw [h6, quotDim_bot_left] at h5
  exact (degIndex_eq_top hx).symm.trans h5.symm

/-- The solutions of index `m` with one floor, in the class `a`. -/
def interiorIndex (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (a : BClass H) (m : ℕ) : Set (BldSpace δ) :=
  R.S.γ '' (R.S.A.X.π '' (indexClassPart R 𝒰 a m ∩ EpGroupoid.supp (modelTheta R Λ))) \ R.S.γ '' (R.S.A.X.π '' {y | 1 ≤ R.S.A.X.PObj.degIndex y})

include h in
theorem measurableSet_interiorIndex (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) : MeasurableSet[borel (BldSpace δ)] (interiorIndex R 𝒰 Λ a m) := by
  let _ : MeasurableSpace (BldSpace δ) := borel _
  have : BorelSpace (BldSpace δ) := ⟨rfl⟩
  have : T2Space (BldSpace δ) := inferInstance
  refine MeasurableSet.diff ?_ ?_
  · exact ((h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 m).image R.S.γ.continuous).isClosed.measurableSet
  · exact (R.S.γ.isClosedMap _ (R.S.A.baseEP.isClosed_deg 1)).measurableSet

theorem interiorIndex_subset (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) : interiorIndex R 𝒰 Λ a m ⊆ interiorSet 𝒰 Λ a := by
  rintro _ ⟨⟨_, ⟨y, ⟨hyV, hpos⟩, rfl⟩, rfl⟩, hd⟩
  obtain ⟨α, hα, ha, hs⟩ := exists_solution_of_mem hn hR (indexClassPart_subset _ hyV) hpos
  refine ⟨α, hα, ?_, ha, hs⟩
  by_contra h0
  exact hd ⟨_, ⟨y, (Nat.one_le_iff_ne_zero.2 h0).trans (degIndex_eq_top hα).ge, rfl⟩, rfl⟩

/-- **The measure of a form on the solutions of a class** is a signed measure on the Borel sets of the space of buildings, and it lives on interior solutions. -/
theorem exists_signedMeasure (ho : IsOrOver (indexClassPart R 𝒰 a m) o) (η : EpForm R m) :
    ∃ (f : @SignedMeasure (BldSpace δ) (borel _)) (I : Set (BldSpace δ)), MeasurableSet[borel (BldSpace δ)] I ∧ I ⊆ interiorSet 𝒰 Λ a ∧ (∀ D, MeasurableSet[borel (BldSpace δ)] D → Disjoint D I → f D = 0) ∧
      ∀ K, MeasurableSet[borel (BldSpace δ)] K → f K = h.partMeasure ho η K := by
  let _ : MeasurableSpace (BldSpace δ) := borel _
  have : BorelSpace (BldSpace δ) := ⟨rfl⟩
  have : T2Space (BldSpace δ) := inferInstance
  by_cases hm : 0 < m
  · let _ : MeasurableSpace (R.S.A.X.orbitSupp ((indexClassPart R 𝒰 a m).indicator (modelTheta R Λ))) := R.S.A.X.lebesgueSigma (R.S.A.baseEP.epFormsInftyEval m).sheetNull _
    let φ : R.S.A.X.orbitSupp ((indexClassPart R 𝒰 a m).indicator (modelTheta R Λ)) → BldSpace δ := fun q => R.S.γ q.1
    have hφ : Measurable φ := fun K hK => borel_le_borelNullSigma _ _ (((R.S.γ.continuous.comp continuous_subtype_val).borel_measurable) hK)
    have key : ∀ K, MeasurableSet K → (h.partSigned hm ho η).map φ K = h.partMeasure ho η K := fun K hK => by
      rw [VectorMeasure.map_apply _ hφ hK, partMeasure, dif_pos hm]; rfl
    refine ⟨(h.partSigned hm ho η).map φ, interiorIndex R 𝒰 Λ a m, h.measurableSet_interiorIndex hn hR, interiorIndex_subset hn hR, fun D hD hdis => ?_, key⟩
    rw [VectorMeasure.map_apply _ hφ hD]
    refine TameOrientedOver.measure_eq_zero_of_degIndex _ hm (h.tameOrientedOver_of_orientation subset_rfl ho) (h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 m) (h.isStrataTransversal (indexClassPart_subset _)) _ (hφ hD) fun q hq y hy => ?_
    by_contra hd
    refine disjoint_left.1 hdis hq ⟨⟨q.1, ?_, rfl⟩, ?_⟩
    · rw [← supp_indicator]; exact q.2
    · rintro ⟨_, ⟨z, hz, rfl⟩, hzq⟩
      exact hd ((show 1 ≤ R.S.A.X.PObj.degIndex z from hz).trans (EP.degIndex_eq_of_π (A := R.S.A.baseEP) ((R.S.γ.injective hzq).trans hy.symm)).le)
  · classical
    have hfin := h.finite_oneSolutions hn hR a
    let c : Cl H 3 (δ.δ 0).δ → ℝ := fun z => (wt z.out : ℝ) * bldValue Λ o η z.out
    obtain ⟨f, hf⟩ := exists_pointMeasure (X := BldSpace δ) hfin.toFinset (fun z : Cl H 3 (δ.δ 0).δ => (buildingClass δ z.out : BldSpace δ)) c
    refine ⟨f, (fun z : Cl H 3 (δ.δ 0).δ => (buildingClass δ z.out : BldSpace δ)) '' oneSolutions R 𝒰 Λ a, (hfin.image _).measurableSet, ?_, fun D hD hdis => ?_, fun K hK => ?_⟩
    · rintro _ ⟨z, ⟨hz, hs, hi⟩, rfl⟩
      exact ⟨z.out, rfl, h.top_eq_zero_of_ind_one hn hR hs hi, hz, hs⟩
    · rw [hf D hD]
      exact Finset.sum_eq_zero fun z hz => if_neg fun h1 => disjoint_left.1 hdis h1 ⟨z, hfin.mem_toFinset.1 hz, rfl⟩
    · rw [hf K hK, partMeasure, dif_neg hm, finsum_mem_eq_finite_toFinset_sum _ (hfin.subset fun z hz => hz.1), ← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun z => ?_) fun _ _ => rfl
      rw [Finset.mem_filter, hfin.mem_toFinset, Finite.mem_toFinset]; rfl

end PerturbationOver

section Face

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)} (h : ConsistentPerturbation R 𝒰 Λ) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
  {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i))

/-- **The measure `classMeasure`** is a signed measure on the Borel sets which lives on the interior solutions. -/
theorem exists_classMeasure (a : BClass H) (w : List τ) :
    ∃ (f : @SignedMeasure (BldSpace δ) (borel _)) (I : Set (BldSpace δ)), MeasurableSet[borel (BldSpace δ)] I ∧ I ⊆ interiorSet 𝒰 Λ a ∧ (∀ D, MeasurableSet[borel (BldSpace δ)] D → Disjoint D I → f D = 0) ∧
      ∀ K, MeasurableSet[borel (BldSpace δ)] K → f K = classMeasure h 𝒪 Θ hΘ a w K := by
  by_cases ha : IsFloorClass 𝔉.orbPar a w.length
  · obtain ⟨f, I, h1, h2, h3, h4⟩ := h.over.exists_signedMeasure (𝒪.isOr a (wordDeg d w) ha.2.2.1 ha.2.2.2) ⟨evalForm R Θ w, evalForm_mem_epForms R Θ hΘ w⟩
    refine ⟨f, I, h1, h2, h3, fun K hK => (h4 K hK).trans ?_⟩
    rw [classMeasure, dif_pos ha]
  · refine ⟨0, ∅, @MeasurableSet.empty _ (borel _), empty_subset _, fun _ _ _ => rfl, fun K _ => ?_⟩
    rw [classMeasure, dif_neg ha]; rfl

end Face

end SFT
