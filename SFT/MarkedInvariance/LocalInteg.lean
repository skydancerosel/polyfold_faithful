import SFT.MarkedInvariance.UnionStatements
import SFT.Marked.LocalValue
import SFT.Marked.FaceFloors

/-!
# The measures of the blocks as integrals over sheets near one object

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.1 and 9.5.

* `localInteg_congr`, `localInteg_union`, `localInteg_empty`: the local integral in positive dimension is an additive function of the Borel sets of objects, and it depends only on the points of the set near the centre.
* **`PerturbationOver.exists_blockMeasure_eq_localInteg`**: near a solution `α` the measure of a block is `1/#Aut α` times the local integral, where the objects may be restricted to any neighbourhood of `x`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace Polyfold.EpGroupoid

/-! ## 0. Sums of integrals over the sheets of one structure -/

section Gen

universe u v

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {n : ℕ} {Θ : Obj → ℚ} {Ω : Type v} [AddCommGroup Ω] [Module ℝ Ω] (F : X.FormEval n Ω) (ζ : Ω) {x : Obj} (C : X.OrientedTameStructure n Θ x)

/-- The sum of the integrals of `ζ` over the parts in `D` of the sheets of `C`. -/
def structInteg (D : Set Obj) : ℝ :=
  letI := C.fintype
  ∑ i, (C.σ i : ℝ) * F.msInteg ζ (C.M i) (C.orient i).tangent (D ∩ C.M i)

theorem structInteg_congr {D D' : Set Obj} (h : ∀ y ∈ C.U, y ∈ D ↔ y ∈ D') : structInteg F ζ C D = structInteg F ζ C D' := by
  unfold structInteg
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show D ∩ C.M i = D' ∩ C.M i from ext fun y => and_congr_left fun hy => h y (C.subset_U i hy)]

theorem structInteg_empty (hn : 0 < n) (hS : ∀ i, C.M i ∈ F.msheets) : structInteg F ζ C ∅ = 0 := by
  unfold structInteg
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [empty_inter]
  exact mul_eq_zero_of_right _ ((F.msheetIntegration hn).integ_empty ζ (hS i) (C.orient i))

theorem structInteg_union (hn : 0 < n) (hS : ∀ i, C.M i ∈ F.msheets) {D D' : Set Obj} (hD : MeasurableSet[borel Obj] D) (hD' : MeasurableSet[borel Obj] D') (hd : Disjoint D D') :
    structInteg F ζ C (D ∪ D') = structInteg F ζ C D + structInteg F ζ C D' := by
  unfold structInteg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add, union_inter_distrib_right]
  exact congrArg _ ((F.msheetIntegration hn).integ_union ζ (hS i) (C.orient i) inter_subset_right inter_subset_right
    (SheetNullSets.isMeasIn_inter_iff.2 (SheetNullSets.isMeasIn_of_borel hD)) (SheetNullSets.isMeasIn_inter_iff.2 (SheetNullSets.isMeasIn_of_borel hD')) (hd.mono inter_subset_left inter_subset_left))

end Gen

end Polyfold.EpGroupoid

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ}

/-! ## 1. The local integral as a function of the set -/

section Integ

variable {a : BClass H} {m : ℕ} {x₀ : R.S.A.X.PObj.Level 1} (C : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 a m).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x₀)) (α : R.S.A.baseEP.X.epForms m)

theorem localInteg_eq (hm : 0 < m) (D : Set R.S.A.Obj) :
    localInteg C α D = structInteg (R.S.A.baseEP.epFormsInftyEval m) (R.S.A.baseEP.epFormsInftyOf m 0 α) C D := by
  unfold localInteg partInteg structInteg
  simp only [if_neg hm.ne']

/-- The local integral depends only on the points of the set in the domain of the structure. -/
theorem localInteg_congr (hm : 0 < m) {D D' : Set R.S.A.Obj} (h : ∀ y ∈ C.U, y ∈ D ↔ y ∈ D') : localInteg C α D = localInteg C α D' :=
  (localInteg_eq C α hm D).trans ((structInteg_congr _ _ C h).trans (localInteg_eq C α hm D').symm)

theorem localInteg_empty (hm : 0 < m) (hS : ∀ i, C.M i ∈ (R.S.A.baseEP.epFormsInftyEval m).msheets) : localInteg C α ∅ = 0 :=
  (localInteg_eq C α hm ∅).trans (structInteg_empty _ _ C hm hS)

/-- **The local integral is additive.** -/
theorem localInteg_union (hm : 0 < m) (hS : ∀ i, C.M i ∈ (R.S.A.baseEP.epFormsInftyEval m).msheets) {D D' : Set R.S.A.Obj} (hD : MeasurableSet[borel R.S.A.Obj] D) (hD' : MeasurableSet[borel R.S.A.Obj] D') (hd : Disjoint D D') :
    localInteg C α (D ∪ D') = localInteg C α D + localInteg C α D' :=
  (localInteg_eq C α hm _).trans ((structInteg_union _ _ C hm hS hD hD' hd).trans (congrArg₂ (· + ·) (localInteg_eq C α hm D).symm (localInteg_eq C α hm D').symm))

end Integ

/-! ## 2. The measure near a solution -/

namespace PerturbationOver

variable {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} (h : PerturbationOver R 𝒰 Λ) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)} (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)

set_option maxHeartbeats 2000000 in
-- the types of the structures are large
include h in
/-- **The measure of a block near a solution is a local integral.** Let the index at `α` be the degree of `τ ∧ Ω_w`. There are oriented sheets at `x` such that for each neighbourhood `Y` of `x` and all small `K` the measure of `K` is `1/#Aut α` times the integral over the points `y ∈ Y` with `[y] ∈ K`. -/
theorem exists_blockMeasure_eq_localInteg (w : List τ) (hm : 0 < k + wordDeg d w) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (ha : α.cls.EndsOK 𝔉.orbPar) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α)
    (hxi : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)) :
    ∃ C : R.S.A.X.OrientedTameStructure (k + wordDeg d w) ((indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x),
      C.Represents (extT (indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) (𝒪.o α.cls (k + wordDeg d w)))) ∧
      (∀ i, C.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + wordDeg d w)).msheets) ∧
      ∀ Y ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ α), ∀ K ⊆ F, MeasurableSet[borel (BldSpace δ)] K →
        blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη α.cls w K = (wt α : ℝ) * localInteg C ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ {y ∈ Y | R.g y ∈ K} := by
  have hF := (isTameFredholm_rep hn hR).1
  have ho := 𝒪.isOr α.cls (k + wordDeg d w) ha.1 ha.2
  have ho' : IsContOver (indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)) (𝒪.o α.cls (k + wordDeg d w)) := by
    have h1 := ho.isContOn
    unfold IsContOver
    with_reducible exact h1
  have hpos' : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by rw [pullΛ_section hR hF.1.1.1 Λ hx]; exact hα.2
  have hpos : 0 < modelTheta R Λ (R.S.A.X.PObj.levelVal 1 x) := by
    change (0 : ℚ) < (pullΛ R Λ (R.F _) : ℚ)
    exact_mod_cast hpos'
  obtain ⟨r, -⟩ := EpGroupoid.theorem_7_1_13 R.S.A.X (R.S.A.X.PObj.levelVal 1 x) isOpen_univ (mem_univ _)
  have hO : IsOpen (r.U ∩ indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)) := r.isOpen_U.inter (h.isOpen_indexClassPart _)
  obtain ⟨C, hC⟩ := h.exists_localStructure (V := r.U ∩ indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)) (W := indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)) (ho'.mono hO inter_subset_right) inter_subset_right subset_rfl ⟨r.mem_U, hxi⟩ hpos
  refine ⟨C, hC.represents, fun i => FormEval.sheets_subset_msheets (hC.sheets i), fun Y hY => ?_⟩
  obtain ⟨W, hW, hxW, hWY⟩ := exists_nhds_class r hY
  refine ⟨R.g '' C.U ∩ W, inter_mem (image_g_mem_nhds C.isOpen_U C.mem_U hx) (hW.mem_nhds (hx ▸ hxW)), fun K hK hKm => ?_⟩
  have e1 := localInteg_congr C ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ hm (D := {y ∈ Y | R.g y ∈ K}) (D' := R.g ⁻¹' K) fun y hy => ⟨fun h1 => h1.2, fun h1 => ⟨hWY y (hC.subset hy).1 (hK h1).2, h1⟩⟩
  rw [blockMeasure, dif_pos ha, h.partMeasure_eq_sheetValue hm ho _ hx hC hKm (hK.trans inter_subset_left)]
  exact congrArg ((wt α : ℝ) * ·) ((localInteg_eq C _ hm _).symm.trans e1.symm)

include h in
/-- If the index at `α` is not the degree of `τ ∧ Ω_w`, then the measure is `0` near `α`. -/
theorem exists_blockMeasure_eq_zero (w : List τ) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) (hxi : x ∉ indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)) :
    ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ α), ∀ K ⊆ F, blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη α.cls w K = 0 := by
  by_cases ha : α.cls.EndsOK 𝔉.orbPar
  · obtain ⟨F, h1, h2⟩ := h.exists_partMeasure_eq_zero hx (ConsistentPerturbation.mem_classPart_of_solution hα hx) hxi (𝒪.isOr α.cls (k + wordDeg d w) ha.1 ha.2) ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩
    exact ⟨F, h1, fun K hK => by rw [blockMeasure, dif_pos ha]; exact h2 K hK⟩
  · exact ⟨univ, univ_mem, fun K _ => blockMeasure_of_not h 𝒪 hρ Θ β hΘ hβ η hη ha w K⟩

end PerturbationOver

end SFT
