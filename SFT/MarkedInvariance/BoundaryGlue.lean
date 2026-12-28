import SFT.MarkedInvariance.BoundaryLocal
import SFT.Marked.FloorSplits
import SFT.Marked.StokesFaces
import SFT.Marked.PartValue

/-!
# The boundary measure of a block and of the perturbation for the block and the curves together

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.4; HWZ, *Polyfold and Fredholm Theory* (2021), Theorem 9.5.15.

The faces of the solutions with a block are products of solutions of two perturbations, which are defined over disjoint sets of buildings. For the product formula they are taken as one perturbation (`PerturbationOver.glue`).

* `eqNear_glue`: over the open and closed set `M` the function `glueΛ M Λ Λ'` is `Λ`, near every point.
* `PerturbationOver.mem_supp_boundaryTheta`: a solution with two or more floors is a boundary point.
* `overPart`: the part of the boundary over a set of buildings.
* **`PerturbationOver.exists_boundaryMeasure_glue`**: near a solution with two floors in `M` the boundary measures for `Λ` and for `glueΛ M Λ Λ'` agree.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 𝒰' M : Set (BldSpace δ)} {Λ Λ' : FormSpace δ → ℚ≥0} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}

/-- Over `M` the glued function is `Λ` near every point. -/
theorem eqNear_glue (hM : IsClopen M) {x : R.S.A.Obj} (hx : R.g x ∈ M) : EqNear (pullΛ R (glueΛ M Λ Λ')) (pullΛ R Λ) x := ⟨R.over M, R.isOpen_over hM.isOpen, hx, fun _ hw => pullΛ_glue_of_mem hw⟩

theorem mem_indexClassPart_glue {b : BClass H} {k : ℤ} {x : R.S.A.Obj} (hx : R.g x ∈ M) : x ∈ indexClassPart R (M.ite 𝒰 𝒰') b k ↔ x ∈ indexClassPart R 𝒰 b k :=
  and_congr_left fun _ => and_congr_left fun _ => mem_ite_of_mem hx

/-- The part of the boundary over a set of buildings. -/
def overPart (V : Set R.S.A.Obj) (Θ : R.S.A.Obj → ℚ) (Z : Set (BldSpace δ)) : Set (R.S.A.baseEP.bdOver V Θ) := {q | R.S.γ q.1 ∈ Z}

namespace PerturbationOver

variable (h : PerturbationOver R 𝒰 Λ) (hg : PerturbationOver R (M.ite 𝒰 𝒰') (glueΛ M Λ Λ'))

include h in
/-- **A solution with two or more floors is a point of the boundary**, for the solutions of its dimension. -/
theorem mem_supp_boundaryTheta {b : BClass H} {m : ℕ} {o : PtOrientation R hn hR} (ho : IsOrOver (indexClassPart R 𝒰 b (m + 1 : ℕ)) o) {x : R.S.A.Obj} (hx : x ∈ indexClassPart R 𝒰 b (m + 1 : ℕ)) (hpos : 0 < pullΛ R Λ (R.F x)) (hd : 1 ≤ R.S.A.X.PObj.degIndex x) :
    x ∈ EpGroupoid.supp (R.S.A.X.boundaryTheta ((indexClassPart R 𝒰 b (m + 1 : ℕ)).indicator (modelTheta R Λ))) := by
  classical
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  have h1 := h.tameOrientedOver_of_orientation (hF := (isTameFredholm_rep hn hR).1) subset_rfl ho
  have h0 : (0 : ℚ) < modelTheta R Λ x := by
    change (0 : ℚ) < ((pullΛ R Λ (R.F x) : ℚ≥0) : ℚ)
    exact_mod_cast hpos
  obtain ⟨K⟩ := h.nonempty_kernelBranching hF hft hx.1 hpos
  obtain ⟨C₀, hC₀⟩ := h1.exists_represents x (by rw [supp_indicator]; exact ⟨hx, h0⟩)
  obtain ⟨C, hC, hCV, -⟩ := C₀.exists_restrict_open hC₀ (h.isOpen_indexClassPart _) hx
  let C' := C.congrTheta (Θ' := modelTheta R Λ) fun y hy => (indicator_of_mem (hCV hy) _).symm
  have h2 := EP.boundaryTheta_congr_near (A := R.S.A.baseEP) C.toLocalBranchingStructure C'.toLocalBranchingStructure rfl (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) C.mem_U
  change (0 : ℚ) < R.S.A.X.boundaryTheta _ x
  refine (?_ : (0 : ℚ) < R.S.A.X.boundaryTheta (modelTheta R Λ) x).trans_eq h2
  have h3 : R.S.A.X.boundaryTheta (modelTheta R Λ) x = _ := R.S.A.X.boundaryTheta_eq (hasIndependentTangentSums _) K.toLocalBranchingStructure K.mem_U
  rw [h3]
  obtain ⟨j, hj⟩ := (LocalBranchingStructure.mem_supp_iff K.toLocalBranchingStructure K.mem_U).1 h0
  exact Finset.sum_pos (fun i _ => K.σ_pos i) ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, K.mem_submanifoldBoundary (isTame_rep R) hF hft j hj hd (h.generalPos_classPart hx.1 hpos)⟩⟩

set_option maxHeartbeats 1600000 in
/-- **The boundary measures of a perturbation and of the glued perturbation agree near a solution** with two floors which lies in the open and closed set `M`. The orientations agree on the common part. -/
theorem exists_boundaryMeasure_glue (hM : IsClopen M) {m : ℕ} (hm : 0 < m) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (hαM : buildingClass δ α ∈ M) (ht : α.data.top = 1) {o o' : PtOrientation R hn hR}
    (ho : IsOrOver (indexClassPart R 𝒰 α.cls (m + 1 : ℕ)) o) (ho' : IsOrOver (indexClassPart R (M.ite 𝒰 𝒰') α.cls (m + 1 : ℕ)) o') (hoo : ∀ y ∈ indexClassPart R 𝒰 α.cls (m + 1 : ℕ), R.g y ∈ M → ∀ hy, o' y hy = o y hy) (η : R.S.A.baseEP.epFormsInfty m) :
    ∃ W₁ : Set (BldSpace δ), IsOpen W₁ ∧ buildingClass δ α ∈ W₁ ∧ ∀ Z ⊆ W₁, MeasurableSet[borel (R.S.A.baseEP.bdOver (indexClassPart R (M.ite 𝒰 𝒰') α.cls (m + 1 : ℕ)) (modelTheta R (glueΛ M Λ Λ')))] (overPart (indexClassPart R (M.ite 𝒰 𝒰') α.cls (m + 1 : ℕ)) (modelTheta R (glueΛ M Λ Λ')) Z) →
      MeasurableSet[borel (R.S.A.baseEP.bdOver (indexClassPart R 𝒰 α.cls (m + 1 : ℕ)) (modelTheta R Λ))] (overPart (indexClassPart R 𝒰 α.cls (m + 1 : ℕ)) (modelTheta R Λ) Z) ∧
      h.boundaryMeasure hm subset_rfl ho (h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 _) η (overPart (indexClassPart R 𝒰 α.cls (m + 1 : ℕ)) (modelTheta R Λ) Z) =
        hg.boundaryMeasure hm subset_rfl ho' (hg.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 _) η (overPart (indexClassPart R (M.ite 𝒰 𝒰') α.cls (m + 1 : ℕ)) (modelTheta R (glueΛ M Λ Λ')) Z) := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  have hαg : IsSolutionFor (M.ite 𝒰 𝒰') (glueΛ M Λ Λ') α := (isSolutionFor_glue_of_mem hαM).2 hα
  obtain ⟨x₀, hx₀⟩ := surjective_g R (buildingClass δ α)
  obtain ⟨x, rfl, hxs, hpos, -⟩ := h.exists_level hR hF hα hx₀
  have hxM : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ M := hx₀ ▸ hαM
  -- the points of the boundary lie over the part
  have hbd : ∀ {𝒲 : Set (BldSpace δ)} {Ξ : FormSpace δ → ℚ≥0} (q : R.S.A.baseEP.bdOver (indexClassPart R 𝒲 α.cls (m + 1 : ℕ)) (modelTheta R Ξ)) (y : R.S.A.Obj), R.S.A.X.π y = q.1 → y ∈ indexClassPart R 𝒲 α.cls (m + 1 : ℕ) := fun q y hy => by
    obtain ⟨z, hz, hzq⟩ := q.2
    have h2 := (supp_boundaryTheta_subset _ hz).2
    rw [supp_indicator] at h2
    obtain ⟨φ, rfl, rfl⟩ := (GroupoidStr.π_eq_π_iff _).1 (hzq.trans hy.symm)
    exact R.S.A.X.isSaturated_iff.1 (isSaturated_indexClassPart hF _) φ h2.1
  have hsat : ∀ (q : R.S.A.baseEP.bdOver (indexClassPart R 𝒰 α.cls (m + 1 : ℕ)) (modelTheta R Λ)) (y : R.S.A.Obj), R.S.A.X.π y = q.1 → (0 : ℚ) < R.S.A.X.boundaryTheta ((indexClassPart R 𝒰 α.cls (m + 1 : ℕ)).indicator (modelTheta R Λ)) y := fun q y hy => by
    obtain ⟨z, hz, hzq⟩ := q.2
    obtain ⟨φ, rfl, rfl⟩ := (GroupoidStr.π_eq_π_iff _).1 (hzq.trans hy.symm)
    exact (hz : (0 : ℚ) < _).trans_eq (R.S.A.X.isFunctorial_boundaryTheta ((h.tameOrientedOver_of_orientation (hF := hF) subset_rfl ho).isBranched (h.isCompact_support_index hR hF hft _)) (hasIndependentTangentSums _) φ)
  have hsat' : ∀ (q : R.S.A.baseEP.bdOver (indexClassPart R (M.ite 𝒰 𝒰') α.cls (m + 1 : ℕ)) (modelTheta R (glueΛ M Λ Λ'))) (y : R.S.A.Obj), R.S.A.X.π y = q.1 → (0 : ℚ) < R.S.A.X.boundaryTheta ((indexClassPart R (M.ite 𝒰 𝒰') α.cls (m + 1 : ℕ)).indicator (modelTheta R (glueΛ M Λ Λ'))) y := fun q y hy => by
    obtain ⟨z, hz, hzq⟩ := q.2
    obtain ⟨φ, rfl, rfl⟩ := (GroupoidStr.π_eq_π_iff _).1 (hzq.trans hy.symm)
    exact (hz : (0 : ℚ) < _).trans_eq (R.S.A.X.isFunctorial_boundaryTheta ((hg.tameOrientedOver_of_orientation (hF := hF) subset_rfl ho').isBranched (hg.isCompact_support_index hR hF hft _)) (hasIndependentTangentSums _) φ)
  by_cases hxi : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 α.cls (m + 1 : ℕ)
  swap
  · -- no solutions of this dimension near `α`
    have hO := (h.isOpen_classPart_diff (a := α.cls) hft (m + 1 : ℕ)).inter (R.isOpen_over hM.isOpen)
    have hxO : R.S.A.X.PObj.levelVal 1 x ∈ (classPart R 𝒰 α.cls \ indexClassPart R 𝒰 α.cls (m + 1 : ℕ)) ∩ R.over M := ⟨⟨ConsistentPerturbation.mem_classPart_of_solution hα hx₀, hxi⟩, hxM⟩
    refine ⟨R.g '' _, (R.S.γ.isOpenMap.comp R.S.A.X.proposition_7_1_8) _ hO, ⟨_, hxO, hx₀⟩, fun Z hZ _ => ?_⟩
    have e1 : overPart (indexClassPart R 𝒰 α.cls (m + 1 : ℕ)) (modelTheta R Λ) Z = ∅ := eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨z, hz, hzq⟩ := hZ hq
      exact hz.1.2 (hbd q z (R.S.γ.injective hzq))
    have e2 : overPart (indexClassPart R (M.ite 𝒰 𝒰') α.cls (m + 1 : ℕ)) (modelTheta R (glueΛ M Λ Λ')) Z = ∅ := eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨z, hz, hzq⟩ := hZ hq
      exact hz.1.2 ((mem_indexClassPart_glue (M := M) (𝒰' := 𝒰') hz.2).1 (hbd q z (R.S.γ.injective hzq)))
    rw [e1, e2, VectorMeasure.empty, VectorMeasure.empty]
    exact ⟨@MeasurableSet.empty _ (_), rfl⟩
  have hd : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = 1 := (degIndex_eq_top hx₀).trans ht
  -- the data agree over `M`
  have e1 : ∀ y ∈ R.over M, (indexClassPart R (M.ite 𝒰 𝒰') α.cls (m + 1 : ℕ)).indicator (modelTheta R (glueΛ M Λ Λ')) y = (indexClassPart R 𝒰 α.cls (m + 1 : ℕ)).indicator (modelTheta R Λ) y := fun y hy => by
    have h1 : modelTheta R (glueΛ M Λ Λ') y = modelTheta R Λ y := congrArg _ (pullΛ_glue_of_mem (by rw [hF.1.1.1 y]; exact hy))
    by_cases h2 : y ∈ indexClassPart R 𝒰 α.cls (m + 1 : ℕ)
    · rw [indicator_of_mem h2, indicator_of_mem ((mem_indexClassPart_glue (M := M) (𝒰' := 𝒰') hy).2 h2), h1]
    · rw [indicator_of_notMem h2, indicator_of_notMem fun h3 => h2 ((mem_indexClassPart_glue (M := M) (𝒰' := 𝒰') hy).1 h3)]
  have e2 : ∀ y ∈ R.over M, y ∈ R.S.A.X.PObj.smoothSet → extT (indexClassPart R (M.ite 𝒰 𝒰') α.cls (m + 1 : ℕ)) (modelTheta R (glueΛ M Λ Λ')) (canonicalOrientation (pullΛ R (glueΛ M Λ Λ')) hF.2 (hasScPlusSectionsThrough_rep R) o') y =
      extT (indexClassPart R 𝒰 α.cls (m + 1 : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 (hasScPlusSectionsThrough_rep R) o) y := fun y hy hys => by
    have h1 : modelTheta R (glueΛ M Λ Λ') y = modelTheta R Λ y := congrArg _ (pullΛ_glue_of_mem (by rw [hF.1.1.1 y]; exact hy))
    by_cases h2 : y ∈ indexClassPart R 𝒰 α.cls (m + 1 : ℕ) ∩ EpGroupoid.supp (modelTheta R Λ)
    · have h3 : y ∈ indexClassPart R (M.ite 𝒰 𝒰') α.cls (m + 1 : ℕ) ∩ EpGroupoid.supp (modelTheta R (glueΛ M Λ Λ')) := ⟨(mem_indexClassPart_glue (M := M) (𝒰' := 𝒰') hy).2 h2.1, (h2.2 : (0 : ℚ) < _).trans_eq h1.symm⟩
      have h4 : 0 < pullΛ R Λ (R.F y) := by
        have h5 : (0 : ℚ) < modelTheta R Λ y := h2.2
        exact_mod_cast h5
      rw [extT, extT, indicator_of_mem h2, indicator_of_mem h3, canonicalOrientation_congr _ hF.2 _ (o' := o) fun hy' => hoo y h2.1 hy hy']
      exact canonicalOrientation_congr_near hF.2 hF.1.1.1 _ o (h.nonempty_kernelBranching hF hft h2.1.1 h4) hys (eqNear_glue hM hy)
    · rw [extT, extT, indicator_of_notMem h2, indicator_of_notMem fun h3 => h2 ⟨(mem_indexClassPart_glue (M := M) (𝒰' := 𝒰') hy).1 h3.1, (h3.2 : (0 : ℚ) < _).trans_eq h1⟩]
  obtain ⟨U, u1, u2, -, u4, u3⟩ := EP.exists_boundaryMeasure_congr (A := R.S.A.baseEP) (h.tameOrientedOver_of_orientation subset_rfl ho) (hg.tameOrientedOver_of_orientation subset_rfl ho') hm (h.isCompact_support_index hR hF hft _) (hg.isCompact_support_index hR hF hft _) η
    (R.isOpen_over hM.isOpen) hxM e1 e2 (h.mem_supp_boundaryTheta ho hxi hpos hd.ge)
  refine ⟨R.g '' (U ∩ R.over M), (R.S.γ.isOpenMap.comp R.S.A.X.proposition_7_1_8) _ (u1.inter (R.isOpen_over hM.isOpen)), ⟨_, ⟨u2, hxM⟩, hx₀⟩, fun Z hZ mZ => u3 _ _ ?_ ?_ mZ⟩
  · ext q
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨z, hz, hzq⟩ := hZ hq
      have h1 : R.S.A.X.π z = q.1 := R.S.γ.injective hzq
      exact ⟨⟨q.1, z, (hsat q z h1).trans_eq (u4 z hz.1).symm, h1⟩, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨z, hz, hzq⟩ := hZ hq
      have h1 : R.S.A.X.π z = q.1 := R.S.γ.injective hzq
      exact ⟨⟨q.1, z, (hsat' q z h1).trans_eq (u4 z hz.1), h1⟩, hq, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨z, hz, hzq⟩ := hZ hq
    exact ⟨z, hz.1, R.S.γ.injective hzq⟩

end PerturbationOver

end SFT
