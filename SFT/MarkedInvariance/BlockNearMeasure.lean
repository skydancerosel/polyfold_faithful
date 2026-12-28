import SFT.Marked.LocalValue
import SFT.Marked.FloorNumbers
import SFT.Marked.Coefficients
import SFT.MarkedInvariance.BoundaryLocal

/-!
# The measure of a form near a solution for two perturbations which agree there

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.4; HWZ, *Polyfold and Fredholm Theory* (2021), Theorem 9.5.1.

* `ClassOrientations.eq_of_mem`: the orientations for chosen lists of the ends are determined at each point, also for two different sets of buildings.
* **`PerturbationOver.exists_partMeasure_congr`**: if two perturbations agree over an open set `Z` of buildings, then near a solution in `Z` the measures of a form on the solutions agree, in every dimension.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 𝒰' : Set (BldSpace δ)} {Λ Λ' : FormSpace δ → ℚ≥0} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}

/-- **Two orientations for the same lists of the ends agree** at each common point. -/
theorem IsListOrientation.eq_of_mem {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {a : BClass H} {k k' : ℤ} {LN LP : List (OrbitsStar H)} (hl : a.HasEndLists 𝔉.orbPar LN LP) {o o' : PtOrientation R hn hR}
    (ho : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 a k) LN LP o) (ho' : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰' a k') LN LP o') {y : R.S.A.Obj} (hy : y ∈ indexClassPart R 𝒰 a k) (hy' : y ∈ indexClassPart R 𝒰' a k') (hys : y ∈ R.S.A.X.PObj.smoothSet) : o' y hys = o y hys := by
  obtain ⟨T⟩ := ChartTriv.nonempty R y
  obtain ⟨e, he⟩ := exists_numDeco_lists 𝔉 hl hy T
  exact (ho' T T.mem hy' hys e he).symm.trans (ho T T.mem hy hys e he)

/-- Over a set `Z` where the sets of buildings agree the parts of a class agree. -/
theorem mem_indexClassPart_congr {Z : Set (BldSpace δ)} (e1 : ∀ z ∈ Z, z ∈ 𝒰' ↔ z ∈ 𝒰) {b : BClass H} {k : ℤ} {x : R.S.A.Obj} (hx : R.g x ∈ Z) : x ∈ indexClassPart R 𝒰' b k ↔ x ∈ indexClassPart R 𝒰 b k :=
  and_congr_left fun _ => and_congr_left fun _ => e1 _ hx

namespace PerturbationOver

variable (h : PerturbationOver R 𝒰 Λ) (h' : PerturbationOver R 𝒰' Λ')

set_option maxHeartbeats 3200000 in
/-- **The measures of a form for two perturbations agree near a solution** in an open set `Z` of buildings over which the perturbations agree. The orientations agree over `Z`. -/
theorem exists_partMeasure_congr {Z : Set (BldSpace δ)} (hZ : IsOpen Z) (e1 : ∀ z ∈ Z, z ∈ 𝒰' ↔ z ∈ 𝒰) (e2 : ∀ w, R.g (R.S.A.P w) ∈ Z → pullΛ R Λ' w = pullΛ R Λ w) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (hα' : IsSolutionFor 𝒰' Λ' α) (hαZ : buildingClass δ α ∈ Z)
    {m : ℕ} {o o' : PtOrientation R hn hR} (ho : IsOrOver (indexClassPart R 𝒰 α.cls m) o) (ho' : IsOrOver (indexClassPart R 𝒰' α.cls m) o') (hoo : ∀ y ∈ indexClassPart R 𝒰 α.cls m, R.g y ∈ Z → ∀ hy, o' y hy = o y hy) (η : EpForm R m) :
    ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ α), ∀ K ⊆ E, MeasurableSet[borel (BldSpace δ)] K → h'.partMeasure ho' η K = h.partMeasure ho η K := by
  classical
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  obtain ⟨x₀, hx₀⟩ := surjective_g R (buildingClass δ α)
  obtain ⟨x, rfl, hxs, hpos, -⟩ := h.exists_level hR hF hα hx₀
  have hxZ : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ Z := hx₀ ▸ hαZ
  have hxc := ConsistentPerturbation.mem_classPart_of_solution hα hx₀
  have hxc' := ConsistentPerturbation.mem_classPart_of_solution hα' hx₀
  have near : ∀ y, R.g y ∈ Z → EqNear (pullΛ R Λ') (pullΛ R Λ) y := fun y hy => ⟨R.over Z, R.isOpen_over hZ, hy, fun w hw => e2 w hw⟩
  by_cases hxi : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 α.cls m
  swap
  · obtain ⟨E, h1, h2⟩ := h.exists_partMeasure_eq_zero hx₀ hxc hxi ho η
    obtain ⟨E', h3, h4⟩ := h'.exists_partMeasure_eq_zero hx₀ hxc' (fun h5 => hxi ((mem_indexClassPart_congr e1 hxZ).1 h5)) ho' η
    exact ⟨E ∩ E', Filter.inter_mem h1 h3, fun K hK _ => (h4 K (hK.trans inter_subset_right)).trans (h2 K (hK.trans inter_subset_left)).symm⟩
  have hxi' : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰' α.cls m := (mem_indexClassPart_congr e1 hxZ).2 hxi
  have e3 : ∀ y, R.g y ∈ Z → modelTheta R Λ' y = modelTheta R Λ y := fun y hy => congrArg _ (e2 _ (by rw [hF.1.1.1 y]; exact hy))
  by_cases hm : 0 < m
  · have hV : IsOpen (indexClassPart R 𝒰 α.cls m ∩ R.over Z) := (h.isOpen_indexClassPart _).inter (R.isOpen_over hZ)
    obtain ⟨C, c1, c2, c3⟩ := h.exists_localStructure (V := indexClassPart R 𝒰 α.cls m ∩ R.over Z) (W := indexClassPart R 𝒰 α.cls m) (o := o) (LocalTransport.IsContOn.mono ho.isContOn hV inter_subset_left) inter_subset_left subset_rfl ⟨hxi, hxZ⟩ (h.modelTheta_pos hn hR hα hx₀)
    let C' : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰' α.cls m).indicator (modelTheta R Λ')) (R.S.A.X.PObj.levelVal 1 x) := C.congrTheta fun y hy => by
      rw [indicator_of_mem (c1 hy).1, indicator_of_mem ((mem_indexClassPart_congr e1 (c1 hy).2).2 (c1 hy).1), e3 y (c1 hy).2]
    have hC' : IsLocalStructure Λ' o' (indexClassPart R 𝒰' α.cls m) (indexClassPart R 𝒰' α.cls m) C' := by
      refine ⟨fun y hy => (mem_indexClassPart_congr e1 (c1 hy).2).2 (c1 hy).1, c2, fun y hy hys => ?_⟩
      refine Eq.trans ?_ (c3 y hy hys)
      obtain ⟨y1, y2⟩ := c1 hy
      by_cases h2 : y ∈ EpGroupoid.supp (modelTheta R Λ)
      · have h3 : y ∈ indexClassPart R 𝒰' α.cls m ∩ EpGroupoid.supp (modelTheta R Λ') := ⟨(mem_indexClassPart_congr e1 y2).2 y1, (h2 : (0 : ℚ) < _).trans_eq (e3 y y2).symm⟩
        have h4 : 0 < pullΛ R Λ (R.F y) := by
          have h5 : (0 : ℚ) < modelTheta R Λ y := h2
          exact_mod_cast h5
        rw [extT, extT, indicator_of_mem (s := indexClassPart R 𝒰 α.cls m ∩ EpGroupoid.supp (modelTheta R Λ)) ⟨y1, h2⟩, indicator_of_mem h3, canOr, canonicalOrientation_congr _ hF.2 _ (o' := o) fun hy' => hoo y y1 y2 hy']
        exact canonicalOrientation_congr_near hF.2 hF.1.1.1 _ o (h.nonempty_kernelBranching hF hft y1.1 h4) hys (near y y2)
      · rw [extT, extT, indicator_of_notMem fun h3 => h2 ((h3.2 : (0 : ℚ) < _).trans_eq (e3 y y2)), indicator_of_notMem fun h3 => h2 h3.2]
    refine ⟨_, image_g_mem_nhds C.isOpen_U C.mem_U hx₀, fun K hK mK => ?_⟩
    rw [h.partMeasure_eq_sheetValue hm ho η hx₀ ⟨c1, c2, c3⟩ mK hK, h'.partMeasure_eq_sheetValue hm ho' η hx₀ hC' mK hK]
    rfl
  · obtain rfl : m = 0 := by omega
    obtain ⟨E, h1, h2⟩ := h.exists_localValue_eq hα hx₀ hxi ho.isContOn ho (fun _ _ _ _ => rfl) η
    obtain ⟨E', h3, h4⟩ := h'.exists_localValue_eq hα' hx₀ hxi' ho'.isContOn ho' (fun _ _ _ _ => rfl) η
    refine ⟨E ∩ E', Filter.inter_mem h1 h3, fun K hK mK => ?_⟩
    rw [← h2 K (hK.trans inter_subset_left) mK, ← h4 K (hK.trans inter_subset_right) mK, localValue, localValue, if_pos hxi, if_pos hxi', if_neg hm, if_neg hm]
    have k1 : ptSign o' x = ptSign o x := by
      funext L
      rw [ptSign, ptSign, dif_pos hxs, dif_pos hxs]
      exact congrArg (fun c => isoSign (isTameFredholm_rep hn hR).1.2 hxs c L) (hoo _ hxi hxZ hxs)
    have k2 : linearization R.F (pullΛ R Λ') x = linearization R.F (pullΛ R Λ) x := by
      obtain ⟨O, k, s, σ, h1, h2, h3⟩ := h.hasRepNear_classPart hxc
      exact linearization_congr hF ⟨O, k, s, σ, h1, h2, h3⟩ (near _ hxZ)
    rw [ptValue, ptValue, ConsistentPerturbation.branchSum, ConsistentPerturbation.branchSum, k1, k2]

end PerturbationOver

end SFT
