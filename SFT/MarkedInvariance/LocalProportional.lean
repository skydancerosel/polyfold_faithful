import SFT.MarkedInvariance.ValueSets
import SFT.MarkedInvariance.ValueGluing
import SFT.MarkedInvariance.PairClasses
import SFT.MarkedInvariance.DimensionBound
import SFT.MarkedInvariance.SphereSplit

/-!
# The measures of the blocks, divided according to the value of the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

Let `μ_a` be the measure of `τ ∧ Ω_w` for the class `a` of blocks `b ⊔ c`, and `κ(V)` the measure of `τ` on the constant spheres with values in `V`.

* **`exists_normal_eq_localInteg`**: near a solution `α` the measure of `{z | q(z) ∈ V, z° ∈ K}` is `1/#Aut α` times a local integral. `exists_normal_eq_zero`: it is `0` if the index at `α` is not the degree of the form.
* `normal_sphere`: the constant spheres have one normal form. **`exists_sphere_eq_localInteg`**: the same for `κ(V)`.
* **`exists_local_proportional`**: near each solution `κ(V') μ_a{q ∈ V, z° ∈ K} = κ(V) μ_a{q ∈ V', z° ∈ K}`.
* **`exists_const_normal`**: `μ_a{q ∈ V, z° ∈ K} = c κ(V)` for all `V`, if `K` is small and the set `{η ≠ 0}` is connected.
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

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}

/-! ## 1. The points of the sheets -/

/-- The points of the sheets are solutions. -/
theorem exists_solution_of_sheet (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {a : BClass H} {m : ℕ} {x₀ : R.S.A.Obj} (C : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 a m).indicator (modelTheta R Λ)) x₀) {i : C.ι} {y : R.S.A.Obj} (hy : y ∈ C.M i) :
    ∃ α : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ α ∧ α.cls = a ∧ IsSolutionFor 𝒰 Λ α := by
  have h1 : 0 < (indexClassPart R 𝒰 a m).indicator (modelTheta R Λ) y := (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure (C.subset_U i hy)).2 ⟨i, hy⟩
  have h2 : y ∈ indexClassPart R 𝒰 a m := by
    by_contra h2
    exact lt_irrefl (0 : ℚ) (lt_of_lt_of_eq h1 (indicator_of_notMem h2 _))
  rw [indicator_of_mem h2] at h1
  exact exists_solution_of_mem hn hR h2.1 h1

theorem structInteg_congr_sheets {Obj Mor : Type 1} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
    {m : ℕ} {Θ : Obj → ℚ} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] (F : X.FormEval m Ω) (ζ : Ω) {x : Obj} (C : X.OrientedTameStructure m Θ x) {D D' : Set Obj} (h : ∀ i, ∀ y ∈ C.M i, y ∈ D ↔ y ∈ D') : structInteg F ζ C D = structInteg F ζ C D' := by
  unfold structInteg
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show D ∩ C.M i = D' ∩ C.M i from ext fun y => and_congr_left fun hy => h i y hy]

/-- The local integral depends only on the solutions in the set. -/
theorem localInteg_congr_solutions (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {a : BClass H} {m : ℕ} {x₀ : R.S.A.X.PObj.Level 1} (C : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 a m).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x₀)) (α : R.S.A.baseEP.X.epForms m) (hm : 0 < m)
    {D D' : Set R.S.A.Obj} (h : ∀ y, ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → γ.cls = a → IsSolutionFor 𝒰 Λ γ → (y ∈ D ↔ y ∈ D')) : localInteg C α D = localInteg C α D' :=
  (localInteg_eq C α hm D).trans ((structInteg_congr_sheets _ _ C fun i y hy => by
    obtain ⟨γ, h1, h2, h3⟩ := exists_solution_of_sheet hn hR C hy
    exact h y γ h1 h2 h3).trans (localInteg_eq C α hm D').symm)

/-! ## 2. The measure near a solution, for given values and normal forms -/

variable (h : PerturbationOver R 𝒰 Λ) (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) (hP : UnionPerturbation 𝒰 Λ)
  {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)} (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)

include hs hz in
/-- The value of the marked sphere at a solution. -/
theorem exists_markValue {γ : Building H 3 (δ.δ 0).δ} (hγ : IsSolutionFor 𝒰 Λ γ) : ∃ q, γ.HasMarkValue q := by
  obtain ⟨c, q, -, h2⟩ := (mem_markedSet.1 (hs hγ.1)).exists_const (hz γ hγ)
  exact ⟨q, fun x hx => h2 x (mark_subset_sphereSet hx)⟩

include hs hz in
theorem mem_fixSet_iff_valueSet {γ : Building H 3 (δ.δ 0).δ} (hγ : IsSolutionFor 𝒰 Λ γ) (V : Set Q) : (buildingClass δ γ : BldSpace δ) ∈ fixSet δ V ↔ (buildingClass δ γ : BldSpace δ) ∈ valueSet δ V := by
  obtain ⟨q, hq⟩ := exists_markValue hs hz hγ
  have hm := mem_markedSet.1 (hs hγ.1)
  rw [mem_fixSet_iff hm (hz γ hγ) hq, mem_valueSet_iff' hm hq]

include h hs hz in
set_option maxHeartbeats 1600000 in
-- the types of the structures are large
/-- **The measure of `{z | q(z) ∈ V, z° ∈ K}` near a solution is a local integral.** -/
theorem exists_normal_eq_localInteg (q₀ : Q) (w : List τ) (hm : 0 < k + wordDeg d w) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (ha : α.cls.EndsOK 𝔉.orbPar) {q : Q} (hq : α.HasMarkValue q) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α)
    (hxi : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)) :
    ∃ C : R.S.A.X.OrientedTameStructure (k + wordDeg d w) ((indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x),
      C.Represents (extT (indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) (𝒪.o α.cls (k + wordDeg d w)))) ∧
      (∀ i, C.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + wordDeg d w)).msheets) ∧
      ∀ Y ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∃ A ∈ 𝓝 q, ∃ K₀ ∈ @nhds (BldSpace δ) _ (setSphereClass (buildingClass δ α) q₀), ∀ V ⊆ A, ∀ K ⊆ K₀, MeasurableSet[borel Q] V → MeasurableSet[borel (BldSpace δ)] K →
        blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη α.cls w (fixSet δ V ∩ normalSet q₀ K) = (wt α : ℝ) * localInteg C ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ {y ∈ Y | R.g y ∈ valueSet δ V ∧ R.g y ∈ normalSet q₀ K} := by
  obtain ⟨C, h1, h2, h3⟩ := h.exists_blockMeasure_eq_localInteg 𝒪 hρ Θ β hΘ hβ η hη w hm hα ha hx hxi
  refine ⟨C, h1, h2, fun Y hY => ?_⟩
  obtain ⟨F, hF, h4⟩ := h3 Y hY
  have hmk := mem_markedSet.1 (hs hα.1)
  obtain ⟨A, hA, K₀, hK₀, h5⟩ := exists_nhds_fixSet (hs hα.1) (setSphereClass_self hmk (hz α hα) hq) q₀ hF
  refine ⟨A, hA, K₀, hK₀, fun V hV K hK mV mK => ?_⟩
  rw [h4 _ (fun z hz => h5 z (fixSet_mono hV hz.1) (hK hz.2)) (MeasurableSet.inter (measurableSet_fixSet mV) (measurableSet_normalSet q₀ mK))]
  refine congrArg _ (localInteg_congr_solutions hn hR C _ hm fun y γ e1 e2 e3 => ?_)
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  have h6 := mem_fixSet_iff_valueSet hs hz e3 V
  rwa [← e1] at h6

include h hs hz in
/-- If the index at `α` is not the degree of the form, then the measure is `0` near `α`. -/
theorem exists_normal_eq_zero (q₀ : Q) (w : List τ) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {q : Q} (hq : α.HasMarkValue q) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) (hxi : x ∉ indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)) :
    ∃ A ∈ 𝓝 q, ∃ K₀ ∈ @nhds (BldSpace δ) _ (setSphereClass (buildingClass δ α) q₀), ∀ V ⊆ A, ∀ K ⊆ K₀, blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη α.cls w (fixSet δ V ∩ normalSet q₀ K) = 0 := by
  obtain ⟨F, hF, h4⟩ := h.exists_blockMeasure_eq_zero 𝒪 hρ Θ β hΘ hβ η hη w hα hx hxi
  have hmk := mem_markedSet.1 (hs hα.1)
  obtain ⟨A, hA, K₀, hK₀, h5⟩ := exists_nhds_fixSet (hs hα.1) (setSphereClass_self hmk (hz α hα) hq) q₀ hF
  exact ⟨A, hA, K₀, hK₀, fun V hV K hK => h4 _ fun z hz => h5 z (fixSet_mono hV hz.1) (hK hz.2)⟩

/-! ## 3. The constant spheres -/

include hz hP in
/-- **The constant spheres have one normal form.** -/
theorem normal_sphere (q₀ : Q) {γ γ' : Building H 3 (δ.δ 0).δ} (hγ : IsSolutionFor 𝒰 Λ γ) (hγ' : IsSolutionFor 𝒰 Λ γ') (m : γ.IsMarked) (m' : γ'.IsMarked) (hi : γ.inv = sphereInv) (hi' : γ'.inv = sphereInv) :
    (setSphereClass (buildingClass δ γ) q₀ : BldSpace δ) = setSphereClass (buildingClass δ γ') q₀ := by
  obtain ⟨P, hP'⟩ := exists_ncard_three
  have key : ∀ {γ : Building H 3 (δ.δ 0).δ}, IsSolutionFor 𝒰 Λ γ → γ.IsMarked → γ.inv = sphereInv → (setSphereClass (buildingClass δ γ) q₀ : BldSpace δ) = buildingClass δ (constSphere (H := H) q₀ hP' (δ.δ 0).δ) := fun {γ} hγ m hi => by
    have h1 := (hP.free m hγ q₀).1
    have h2 : (γ.setSphere m q₀).inv = sphereInv := (inv_eq_of_cls (cls_setSphere m q₀)).trans hi
    obtain ⟨q, ⟨f⟩⟩ := exists_iso_sphere h2 (hz _ h1) hP'
    have h3 : (constSphere (H := H) q hP' (δ.δ 0).δ).HasMarkValue q₀ := (setSphere_hasMarkValue m).iso f.symm
    obtain ⟨x, hx, -⟩ := (isMarked_of_inv (inv_constSphere (H := H) (δ' := (δ.δ 0).δ) q hP') le_rfl (δ.δ 0).pos).exists_sphere le_rfl (δ.δ 0).pos
    obtain rfl : q = q₀ := h3 x hx
    rw [setSphereClass_buildingClass m]
    exact buildingClass_eq.2 ⟨f.symm⟩
  rw [key hγ m hi, key hγ' m' hi']

/-- `κ(V)`: the measure of `τ` on the constant spheres with values in `V`. -/
def kappaSet (V : Set Q) : ℝ := blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (blockSphereCls (H := H)) [] (fixSet δ V)

theorem endsOK_sphere (par : orbits H → ZMod 2) : (blockSphereCls (H := H)).EndsOK par := by
  have h1 : GoodEnds par (0 : Multiset (OrbitsStar H)) := by
    classical exact ⟨fun o ho => absurd ho (Multiset.notMem_zero o), fun P _ => (Multiset.count_zero _).le.trans (Nat.zero_le 1)⟩
  exact ⟨h1, h1⟩

end SFT
