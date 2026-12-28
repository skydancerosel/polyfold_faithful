import SFT.MarkedInvariance.LocalProportional

/-!
# One local structure for all words of the same degree

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

* `PerturbationOver.exists_struct`: near a solution `α` of the dimension `k + p` there is one system of oriented sheets in a given neighbourhood such that for all words `w` of degree `p` the measure of `τ ∧ Ω_w` is `1/#Aut α` times the local integral.
* **`exists_normal_struct`**: the same for the sets `{z | q(z) ∈ V, z° ∈ K}`.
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

variable (h : PerturbationOver R 𝒰 Λ) (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) (hP : UnionPerturbation 𝒰 Λ)
  {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)} (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)

set_option maxHeartbeats 2000000 in
-- the types of the structures are large
include h in
/-- **One system of sheets for all words of degree `p`.** -/
theorem PerturbationOver.exists_struct (p : ℕ) (hm : 0 < k + p) {G : Set R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (ha : α.cls.EndsOK 𝔉.orbPar) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α)
    (hxi : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 α.cls (k + p : ℕ)) (hG : G ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x)) :
    ∃ C : R.S.A.X.OrientedTameStructure (k + p) ((indexClassPart R 𝒰 α.cls (k + p : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x),
      C.Represents (extT (indexClassPart R 𝒰 α.cls (k + p : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) (𝒪.o α.cls (k + p)))) ∧
      (∀ i, C.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + p)).msheets) ∧ C.U ⊆ G ∧ (∀ Y ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∃ W ∈ @nhds (BldSpace δ) _ (buildingClass δ α), ∀ y ∈ C.U, R.g y ∈ W → y ∈ Y) ∧
      ∀ (w : List τ) (hw : wordDeg d w = p), ∀ Y ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ α), ∀ K ⊆ F, MeasurableSet[borel (BldSpace δ)] K →
        blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη α.cls w K = (wt α : ℝ) * localInteg C (castForm (congrArg (k + ·) hw) ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩) {y ∈ Y | R.g y ∈ K} := by
  have hF := (isTameFredholm_rep hn hR).1
  have ho := 𝒪.isOr α.cls (k + p) ha.1 ha.2
  have ho' : IsContOver (indexClassPart R 𝒰 α.cls (k + p : ℕ)) (𝒪.o α.cls (k + p)) := by
    have h1 := ho.isContOn
    unfold IsContOver
    with_reducible exact h1
  have hpos' : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by rw [pullΛ_section hR hF.1.1.1 Λ hx]; exact hα.2
  have hpos : 0 < modelTheta R Λ (R.S.A.X.PObj.levelVal 1 x) := by
    change (0 : ℚ) < (pullΛ R Λ (R.F _) : ℚ)
    exact_mod_cast hpos'
  obtain ⟨r, -⟩ := EpGroupoid.theorem_7_1_13 R.S.A.X (R.S.A.X.PObj.levelVal 1 x) isOpen_univ (mem_univ _)
  have hO : IsOpen ((r.U ∩ interior G) ∩ indexClassPart R 𝒰 α.cls (k + p : ℕ)) := (r.isOpen_U.inter isOpen_interior).inter (h.isOpen_indexClassPart _)
  obtain ⟨C, hC⟩ := h.exists_localStructure (V := (r.U ∩ interior G) ∩ indexClassPart R 𝒰 α.cls (k + p : ℕ)) (W := indexClassPart R 𝒰 α.cls (k + p : ℕ)) (ho'.mono hO inter_subset_right) inter_subset_right subset_rfl ⟨⟨r.mem_U, mem_interior_iff_mem_nhds.2 hG⟩, hxi⟩ hpos
  refine ⟨C, hC.represents, fun i => FormEval.sheets_subset_msheets (hC.sheets i), fun y hy => interior_subset (hC.subset hy).1.2, fun Y hY => ?_, fun w hw Y hY => ?_⟩
  · obtain ⟨W, hW, hxW, hWY⟩ := exists_nhds_class r hY
    exact ⟨W, hW.mem_nhds (hx ▸ hxW), fun y hy hyW => hWY y (hC.subset hy).1.1 hyW⟩
  subst hw
  obtain ⟨W, hW, hxW, hWY⟩ := exists_nhds_class r hY
  refine ⟨R.g '' C.U ∩ W, inter_mem (image_g_mem_nhds C.isOpen_U C.mem_U hx) (hW.mem_nhds (hx ▸ hxW)), fun K hK hKm => ?_⟩
  have e1 := localInteg_congr C ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ hm (D := {y ∈ Y | R.g y ∈ K}) (D' := R.g ⁻¹' K) fun y hy => ⟨fun h1 => h1.2, fun h1 => ⟨hWY y (hC.subset hy).1.1 (hK h1).2, h1⟩⟩
  rw [blockMeasure, dif_pos ha, h.partMeasure_eq_sheetValue hm ho _ hx hC hKm (hK.trans inter_subset_left)]
  exact congrArg ((wt α : ℝ) * ·) ((localInteg_eq C _ hm _).symm.trans e1.symm)

include h hs hz in
set_option maxHeartbeats 1600000 in
-- the types of the structures are large
/-- **The same for given values and normal forms.** -/
theorem exists_normal_struct (q₀ : Q) (p : ℕ) (hm : 0 < k + p) {G : Set R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (ha : α.cls.EndsOK 𝔉.orbPar) {q : Q} (hq : α.HasMarkValue q) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α)
    (hxi : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 α.cls (k + p : ℕ)) (hG : G ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x)) :
    ∃ C : R.S.A.X.OrientedTameStructure (k + p) ((indexClassPart R 𝒰 α.cls (k + p : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x),
      C.Represents (extT (indexClassPart R 𝒰 α.cls (k + p : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) (𝒪.o α.cls (k + p)))) ∧
      (∀ i, C.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + p)).msheets) ∧ C.U ⊆ G ∧ (∀ Y ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∃ W ∈ @nhds (BldSpace δ) _ (buildingClass δ α), ∀ y ∈ C.U, R.g y ∈ W → y ∈ Y) ∧
      ∀ (w : List τ) (hw : wordDeg d w = p), ∀ Y ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∃ A ∈ 𝓝 q, ∃ K₀ ∈ @nhds (BldSpace δ) _ (setSphereClass (buildingClass δ α) q₀), ∀ V ⊆ A, ∀ K ⊆ K₀, MeasurableSet[borel Q] V → MeasurableSet[borel (BldSpace δ)] K →
        blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη α.cls w (fixSet δ V ∩ normalSet q₀ K) = (wt α : ℝ) * localInteg C (castForm (congrArg (k + ·) hw) ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩) {y ∈ Y | R.g y ∈ valueSet δ V ∧ R.g y ∈ normalSet q₀ K} := by
  obtain ⟨C, h1, h2, g1, g2, h3⟩ := h.exists_struct 𝒪 hρ Θ β hΘ hβ η hη p hm hα ha hx hxi hG
  refine ⟨C, h1, h2, g1, g2, fun w hw Y hY => ?_⟩
  obtain ⟨F, hF, h4⟩ := h3 w hw Y hY
  have hmk := mem_markedSet.1 (hs hα.1)
  obtain ⟨A, hA, K₀, hK₀, h5⟩ := exists_nhds_fixSet (hs hα.1) (setSphereClass_self hmk (hz α hα) hq) q₀ hF
  refine ⟨A, hA, K₀, hK₀, fun V hV K hK mV mK => ?_⟩
  rw [h4 _ (fun z hz => h5 z (fixSet_mono hV hz.1) (hK hz.2)) (MeasurableSet.inter (measurableSet_fixSet mV) (measurableSet_normalSet q₀ mK))]
  refine congrArg _ (localInteg_congr_solutions hn hR C _ hm fun y γ e1 e2 e3 => ?_)
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  have h6 := mem_fixSet_iff_valueSet hs hz e3 V
  rwa [← e1] at h6

end SFT
