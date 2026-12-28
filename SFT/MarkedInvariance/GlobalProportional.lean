import SFT.MarkedInvariance.LocalProportional

/-!
# The measures of the blocks are proportional in the value of the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

Let `μ_a` be the measure of `τ ∧ Ω_w` for the class `a` of blocks `b ⊔ c`, and `κ(V)` the measure of `τ` on the constant spheres with values in `V`.

* **`exists_sphere_eq_localInteg`**: near a constant sphere `κ(V)` is `1/#Aut c` times a local integral.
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

variable (h : PerturbationOver R 𝒰 Λ) (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) (hP : UnionPerturbation 𝒰 Λ) (e : E ≃L[ℝ] Par k) (hk : 0 < k)
  {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)} (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)

/-! ## 1. The constant spheres -/

include h hs hz hP in
/-- The sphere of a solution with one floor is a solution. -/
theorem sphere_solution {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (ht : α.data.top = 0) (hm : α.IsMarked) {q : Q} (hq : α.HasMarkValue q) :
    ∃ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ ∧ γ.data.top = 0 ∧ γ.inv = sphereInv ∧ γ.cls = blockSphereCls ∧ γ.HasMarkValue q := by
  have hu : α.data.IsPart univ 0 0 := hm.isPart_of_isClopen ht isClopen_univ (fun _ _ _ _ => trivial) ((hm.exists_sphere le_rfl (δ.δ 0).pos).imp fun _ _ => trivial)
  have hW : α.IsSplit hm (α.connSet (sphereIdx hm)) univ := ⟨isPart_connSet hm ht _, hu, union_univ _, inter_univ _⟩
  have h1 := ((hP.parts ht hW).1 hα).1
  exact ⟨_, h1, Nat.sub_self _, inv_sph hm ht, cls_sphere (inv_sph hm ht) (hz _ h1), hasMarkValue_part hW.left hq⟩

include h hs hz hP hk e in
set_option maxHeartbeats 1600000 in
-- the types of the structures are large
/-- **The measure `κ(V)` near a value `q` is a local integral at a constant sphere.** -/
theorem exists_sphere_eq_localInteg (q₀ : Q) {γ : Building H 3 (δ.δ 0).δ} (hγ : IsSolutionFor 𝒰 Λ γ) (hi : γ.inv = sphereInv) (hc : γ.cls = blockSphereCls) {q : Q} (hq : γ.HasMarkValue q) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ γ) :
    ∃ C : R.S.A.X.OrientedTameStructure (k + wordDeg d []) ((indexClassPart R 𝒰 (blockSphereCls (H := H)) (k + wordDeg d [] : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x),
      C.Represents (extT (indexClassPart R 𝒰 (blockSphereCls (H := H)) (k + wordDeg d [] : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) (𝒪.o (blockSphereCls (H := H)) (k + wordDeg d [])))) ∧
      (∀ i, C.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + wordDeg d [])).msheets) ∧
      ∀ Y ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∃ A ∈ 𝓝 q, ∀ V ⊆ A, MeasurableSet[borel Q] V →
        kappaSet h 𝒪 hρ Θ β hΘ hβ η hη V = (wt γ : ℝ) * localInteg C ⟨sphereBlockForm R hρ Θ β η [], sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη []⟩ {y ∈ Y | R.g y ∈ valueSet δ V} := by
  have hw : wordDeg d [] = 0 := rfl
  have hxi : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 γ.cls (k + wordDeg d [] : ℕ) := h.mem_indexClassPart_of_solution hn hR hγ (hasInd_sphere hn hR hi (hz γ hγ) e) hx
  have key := exists_normal_eq_localInteg h hs hz 𝒪 hρ Θ β hΘ hβ η hη q₀ [] (by omega) hγ (hc ▸ endsOK_sphere _) hq hx hxi
  clear hxi
  -- all solutions in this class have the normal form of `γ`
  have hnf : ∀ γ' : Building H 3 (δ.δ 0).δ, γ'.cls = γ.cls → IsSolutionFor 𝒰 Λ γ' → (setSphereClass (buildingClass δ γ') q₀ : BldSpace δ) = setSphereClass (buildingClass δ γ) q₀ := fun γ' h1 h2 =>
    normal_sphere hz hP q₀ h2 hγ (mem_markedSet.1 (hs h2.1)) (mem_markedSet.1 (hs hγ.1)) ((inv_eq_of_cls h1).trans hi) hi
  unfold kappaSet
  revert key hnf
  rw [hc]
  intro key hnf
  obtain ⟨C, h1, h2, h3⟩ := key
  refine ⟨C, h1, h2, fun Y hY => ?_⟩
  obtain ⟨A, hA, K₀, hK₀, h4⟩ := h3 Y hY
  refine ⟨A, hA, fun V hV mV => ?_⟩
  obtain ⟨K, hK, hKo, hKm⟩ := _root_.mem_nhds_iff.1 hK₀
  have mK : MeasurableSet[borel (BldSpace δ)] K := MeasurableSpace.measurableSet_generateFrom hKo
  have e1 := h4 V hV K hK mV mK
  have e2 : blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (blockSphereCls (H := H)) [] (fixSet δ V) = blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (blockSphereCls (H := H)) [] (fixSet δ V ∩ normalSet q₀ K) := by
    refine blockMeasure_congr h 𝒪 hρ Θ β hΘ hβ η hη _ _ (measurableSet_fixSet mV) (MeasurableSet.inter (measurableSet_fixSet mV) (measurableSet_normalSet q₀ mK)) fun z hz' => ⟨fun h5 => ⟨h5, ?_⟩, fun h5 => h5.1⟩
    obtain ⟨γ', rfl, -, h6, h7⟩ := hz'
    change setSphereClass _ q₀ ∈ K
    rw [hnf γ' h6 h7]; exact hKm
  rw [e2, e1]
  refine congrArg _ (localInteg_congr_solutions hn hR C _ (by omega) fun y γ' e1 e3 e4 => and_congr_right fun _ => ⟨fun h5 => h5.1, fun h5 => ⟨h5, ?_⟩⟩)
  change setSphereClass _ q₀ ∈ K
  rw [e1, hnf γ' e3 e4]; exact hKm

/-! ## 2. The proportionality near a solution -/

include h hs hz hP hk e in
set_option maxHeartbeats 1600000 in
-- the types of the structures are large
/-- **The measures are proportional near a solution.** -/
theorem exists_local_proportional {q₀ : Q} (hV : ValueSwap (Λ := Λ) 𝒪 hρ Θ β hΘ hβ η hη q₀) (w : List τ) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (ht : α.data.top = 0) (ha : α.cls.EndsOK 𝔉.orbPar) {q : Q} (hq : α.HasMarkValue q) :
    ∃ A ∈ 𝓝 q, ∃ K₀ ∈ @nhds (BldSpace δ) _ (setSphereClass (buildingClass δ α) q₀), ∀ V ⊆ A, ∀ V' ⊆ A, ∀ K ⊆ K₀, MeasurableSet[borel Q] V → MeasurableSet[borel Q] V' → MeasurableSet[borel (BldSpace δ)] K →
      kappaSet h 𝒪 hρ Θ β hΘ hβ η hη V' * blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη α.cls w (fixSet δ V ∩ normalSet q₀ K) = kappaSet h 𝒪 hρ Θ β hΘ hβ η hη V * blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη α.cls w (fixSet δ V' ∩ normalSet q₀ K) := by
  have hF := (isTameFredholm_rep hn hR).1
  obtain ⟨x, hx⟩ := h.exists_level_obj hn hR hα
  by_cases hxi : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)
  · have hm := mem_markedSet.1 (hs hα.1)
    obtain ⟨γ, g1, g2, g3, g4, g5⟩ := sphere_solution h hs hz hP hα ht hm hq
    obtain ⟨x₂, hx₂⟩ := h.exists_level_obj hn hR g1
    obtain ⟨C, c1, c2, c3⟩ := exists_normal_eq_localInteg h hs hz 𝒪 hρ Θ β hΘ hβ η hη q₀ w (by omega) hα ha hq hx hxi
    obtain ⟨C₂, b1, b2, b3⟩ := exists_sphere_eq_localInteg h hs hz hP e hk 𝒪 hρ Θ β hΘ hβ η hη q₀ g1 g3 g4 g5 hx₂
    have hxs := (h.exists_level hR hF hα hx).choose_spec.2.1
    have hx₂s := (h.exists_level hR hF g1 hx₂).choose_spec.2.1
    obtain ⟨Y, hY, Y₂, hY₂, -, -, A, hA, K₀, hK₀, main⟩ := hV α ht hα q hq x hxs hx w C c1 (fun _ => c2) γ g4 g2 g1 g5 x₂ hx₂s hx₂ C₂ b1 fun _ => b2
    obtain ⟨A₁, hA₁, K₁, hK₁, c4⟩ := c3 Y hY
    obtain ⟨A₂, hA₂, b4⟩ := b3 Y₂ hY₂
    rw [hx] at hK₀
    refine ⟨A ∩ A₁ ∩ A₂, inter_mem (inter_mem hA hA₁) hA₂, K₀ ∩ K₁, inter_mem hK₀ hK₁, fun V v1 V' v2 K v3 mV mV' mK => ?_⟩
    rw [c4 V (fun _ h1 => (v1 h1).1.2) K (fun _ h1 => (v3 h1).2) mV mK, c4 V' (fun _ h1 => (v2 h1).1.2) K (fun _ h1 => (v3 h1).2) mV' mK, b4 V (fun _ h1 => (v1 h1).2) mV, b4 V' (fun _ h1 => (v2 h1).2) mV']
    have h5 := main V (fun _ h1 => (v1 h1).1.1) V' (fun _ h1 => (v2 h1).1.1) K (fun _ h1 => (v3 h1).1) mV mV' mK
    linear_combination (wt γ : ℝ) * (wt α : ℝ) * h5
  · obtain ⟨A, hA, K₀, hK₀, h1⟩ := exists_normal_eq_zero h hs hz 𝒪 hρ Θ β hΘ hβ η hη q₀ w hα hq hx hxi
    exact ⟨A, hA, K₀, hK₀, fun V v1 V' v2 K v3 _ _ _ => by rw [h1 V v1 K v3, h1 V' v2 K v3, mul_zero, mul_zero]⟩

/-! ## 3. The proportionality for all values -/

include h hs hz hP hk e in
/-- **The measure of `{q(z) ∈ V, z° ∈ K}` is a multiple of `κ(V)`**, for `K` near the normal form of a solution. -/
theorem exists_const_normal {q₀ : Q} (hV : ValueSwap (Λ := Λ) 𝒪 hρ Θ β hΘ hβ η hη q₀) (hU : IsPreconnected {q | η q ≠ 0})
    (hzero : ∀ (a : BClass H) (w : List τ) (K : Set (BldSpace δ)), MeasurableSet[borel (BldSpace δ)] K → K ⊆ fixSet δ {q | η q = 0} → blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a w K = 0)
    (hne : ∀ q, η q ≠ 0 → ∀ N ∈ 𝓝 q, ∃ V ⊆ N, MeasurableSet[borel Q] V ∧ kappaSet h 𝒪 hρ Θ β hΘ hβ η hη V ≠ 0)
    (w : List τ) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (ht : α.data.top = 0) (ha : α.cls.EndsOK 𝔉.orbPar) :
    ∃ K₀ ∈ @nhds (BldSpace δ) _ (setSphereClass (buildingClass δ α) q₀), ∀ K ⊆ K₀, MeasurableSet[borel (BldSpace δ)] K →
      ∃ c : ℝ, ∀ V, MeasurableSet[borel Q] V → blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη α.cls w (fixSet δ V ∩ normalSet q₀ K) = c * kappaSet h 𝒪 hρ Θ β hΘ hβ η hη V := by
  let _ : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  have hm := mem_markedSet.1 (hs hα.1)
  have key : ∀ q : Q, ∃ A ∈ 𝓝 q, ∃ K₀ ∈ @nhds (BldSpace δ) _ (setSphereClass (buildingClass δ α) q₀), ∀ V ⊆ A, ∀ V' ⊆ A, ∀ K ⊆ K₀, MeasurableSet[borel Q] V → MeasurableSet[borel Q] V' → MeasurableSet[borel (BldSpace δ)] K →
      kappaSet h 𝒪 hρ Θ β hΘ hβ η hη V' * blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη α.cls w (fixSet δ V ∩ normalSet q₀ K) = kappaSet h 𝒪 hρ Θ β hΘ hβ η hη V * blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη α.cls w (fixSet δ V' ∩ normalSet q₀ K) := fun q => by
    have h1 := (hP.free hm hα q).1
    have h2 : (α.setSphere hm q).cls = α.cls := cls_setSphere hm q
    have h3 : (setSphereClass (buildingClass δ (α.setSphere hm q)) q₀ : BldSpace δ) = setSphereClass (buildingClass δ α) q₀ :=
      (congrArg (fun z : BldSpace δ => setSphereClass z q₀) (setSphereClass_buildingClass hm q).symm).trans (setSphereClass_setSphereClass _ _ _)
    have h4 := exists_local_proportional h hs hz hP e hk 𝒪 hρ Θ β hΘ hβ η hη hV w h1 ht (h2 ▸ ha) (setSphere_hasMarkValue hm)
    rwa [h2, h3] at h4
  choose A hA K₀ hK₀ main using key
  obtain ⟨t, -, ht'⟩ := isCompact_univ.elim_nhds_subcover (fun q => interior (A q)) fun q _ => interior_mem_nhds.2 (hA q)
  refine ⟨⋂ q ∈ t, K₀ q, (Filter.biInter_finset_mem t).2 fun q _ => hK₀ q, fun K hK mK => ?_⟩
  have mN := measurableSet_normalSet q₀ mK
  refine exists_const_of_local_proportional (fun V W mV mW hd => ?_) (fun V W mV mW hd => ?_) hU (fun V mV hd => ?_) (fun V mV hd => ?_) (fun q hq N hN => hne q hq N hN) fun q => ?_
  · unfold kappaSet
    rw [fixSet_union]
    exact blockMeasure_union h 𝒪 hρ Θ β hΘ hβ η hη _ _ (measurableSet_fixSet mV) (measurableSet_fixSet mW) (disjoint_fixSet hd)
  · rw [fixSet_union, union_inter_distrib_right]
    exact blockMeasure_union h 𝒪 hρ Θ β hΘ hβ η hη _ _ (MeasurableSet.inter (measurableSet_fixSet mV) mN) (MeasurableSet.inter (measurableSet_fixSet mW) mN) ((disjoint_fixSet hd).mono inter_subset_left inter_subset_left)
  · exact hzero _ _ _ (measurableSet_fixSet mV) (fixSet_mono fun q hq => by_contra fun h1 => disjoint_left.1 hd hq h1)
  · exact hzero _ _ _ (MeasurableSet.inter (measurableSet_fixSet mV) mN) (inter_subset_left.trans (fixSet_mono fun q hq => by_contra fun h1 => disjoint_left.1 hd hq h1))
  · obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (ht' (mem_univ q))
    exact ⟨interior (A p), isOpen_interior.mem_nhds hqp, fun V v1 V' v2 mV mV' => main p V (v1.trans interior_subset) V' (v2.trans interior_subset) K (hK.trans (iInter₂_subset p hp)) mV mV' mK⟩

end SFT
