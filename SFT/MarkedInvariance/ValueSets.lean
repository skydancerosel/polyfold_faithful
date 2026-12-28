import SFT.MarkedInvariance.LocalInteg
import SFT.MarkedInvariance.UnionMeasure
import SFT.MarkedInvariance.SphereBoxes
import SFT.Invariance.SphereSolutions
import SFT.Invariance.SphereContinuous
import SFT.Invariance.MarkedOpen

/-!
# The value of the marked sphere as a function on the space of buildings

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

For a building `z = b ⊔ c` with a constant marked sphere `c` let `q(z)` be the value of `c`, and `z°` the building with the value replaced by `q₀`.

* `fixSet V`: the classes `z` with a constant marked sphere and `q(z) ∈ V`; `z` is not changed if the value is replaced by `q(z)`. `measurableSet_fixSet`: it is a Borel set for Borel sets `V`.
* **`exists_nhds_fixSet`**: if `q(z)` is near `q(z₀)` and `z°` is near `z₀°`, then `z` is near `z₀`.
* `measurableSet_normalSet`: `{z | z° ∈ K}` is a Borel set.
* `blockMeasure_congr`, `blockMeasure_union`: the measures of the blocks depend only on the solutions in the set, and are additive.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. The set where the value lies in `V` -/

variable (δ) in
/-- The classes with a constant marked sphere whose value lies in `V`. -/
def fixSet (V : Set Q) : Set (BldSpace δ) := {z | z ∈ markedSet δ ∧ ∃ q ∈ V, setSphereClass z q = z}

theorem bldSpace_t2 : T2Space (BldSpace δ) := by
  have : MetrizableSpace (BldSpace δ) := (buildingsData δ).metrizable
  infer_instance

/-- The value is unique. -/
theorem fix_unique {z : BldSpace δ} (hz : z ∈ markedSet δ) {q q' : Q} (h : setSphereClass z q = z) (h' : setSphereClass z q' = z) : q = q' := by
  obtain ⟨α, rfl⟩ := exists_buildingClass z
  have hm := mem_markedSet.1 hz
  rw [setSphereClass_buildingClass hm] at h h'
  obtain ⟨f⟩ := buildingClass_eq.1 (h.trans h'.symm)
  have h1 : (α.setSphere hm q').HasMarkValue q := (setSphere_hasMarkValue hm).iso f
  obtain ⟨x, hx, -⟩ := (hm.setSphere q').exists_sphere le_rfl (δ.δ 0).pos
  exact (h1 x hx).symm.trans (setSphere_hasMarkValue hm x hx)

/-- A building with a constant marked sphere does not change if its value is replaced by itself. -/
theorem setSphereClass_self {γ : Building H 3 (δ.δ 0).δ} (h : γ.IsMarked) (hz : SphereZero γ.cr) {q : Q} (hq : γ.HasMarkValue q) : setSphereClass (buildingClass δ γ) q = buildingClass δ γ := by
  obtain ⟨c, q', h1, h2⟩ := h.exists_const hz
  obtain ⟨x, hx, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  have h3 : q' = q := (h2 x (mark_subset_sphereSet hx)).symm.trans (hq x hx)
  rw [setSphereClass_buildingClass h, setSphere_eq_self_of_const h h1 fun y hy => (h2 y hy).trans h3]

theorem mem_fixSet_iff {γ : Building H 3 (δ.δ 0).δ} (h : γ.IsMarked) (hz : SphereZero γ.cr) {q : Q} (hq : γ.HasMarkValue q) {V : Set Q} : (buildingClass δ γ : BldSpace δ) ∈ fixSet δ V ↔ q ∈ V := by
  have h1 := setSphereClass_self h hz hq
  have hm := mem_markedSet.2 h
  exact ⟨fun ⟨_, q', h2, h3⟩ => fix_unique hm h3 h1 ▸ h2, fun h2 => ⟨hm, q, h2, h1⟩⟩

theorem mem_valueSet_iff' {γ : Building H 3 (δ.δ 0).δ} (h : γ.IsMarked) {q : Q} (hq : γ.HasMarkValue q) {V : Set Q} : (buildingClass δ γ : BldSpace δ) ∈ valueSet δ V ↔ q ∈ V := by
  constructor
  · rintro ⟨γ', q', h1, h2, h3, h4⟩
    obtain ⟨f⟩ := buildingClass_eq.1 h1
    obtain ⟨x, hx, -⟩ := h2.exists_sphere le_rfl (δ.δ 0).pos
    exact ((h3 x hx).symm.trans (hq.iso f x hx)) ▸ h4
  · exact fun h1 => ⟨γ, q, rfl, h, hq, h1⟩

theorem fixSet_mono {V W : Set Q} (h : V ⊆ W) : fixSet δ V ⊆ fixSet δ W := fun _ ⟨h1, q, h2, h3⟩ => ⟨h1, q, h h2, h3⟩

theorem fixSet_union (V W : Set Q) : fixSet δ (V ∪ W) = fixSet δ V ∪ fixSet δ W := by
  ext z
  constructor
  · rintro ⟨h1, q, h2 | h2, h3⟩
    exacts [Or.inl ⟨h1, q, h2, h3⟩, Or.inr ⟨h1, q, h2, h3⟩]
  · rintro (h | h)
    exacts [fixSet_mono subset_union_left h, fixSet_mono subset_union_right h]

theorem disjoint_fixSet {V W : Set Q} (h : Disjoint V W) : Disjoint (fixSet δ V) (fixSet δ W) :=
  disjoint_left.2 fun _ ⟨h1, _, h2, h3⟩ ⟨_, _, h4, h5⟩ => disjoint_left.1 h h2 (fix_unique h1 h3 h5 ▸ h4)

theorem isClosed_fixSet {V : Set Q} (hV : IsClosed V) : IsClosed (fixSet δ V) := by
  have := bldSpace_t2 (δ := δ)
  have h1 : IsClosed (markedSet δ ×ˢ (univ : Set Q)) := isClopen_markedSet.1.prod isClosed_univ
  have h2 : IsClosed ((markedSet δ ×ˢ (univ : Set Q)) ∩ (fun p : BldSpace δ × Q => (setSphereClass p.1 p.2, p.1)) ⁻¹' diagonal (BldSpace δ)) :=
    (continuousOn_setSphereClass.prodMk continuousOn_fst).preimage_isClosed_of_isClosed h1 isClosed_diagonal
  have h3 := isClosedMap_fst_of_compactSpace _ (h2.inter (hV.preimage continuous_snd))
  suffices h7 : fixSet δ V = Prod.fst '' ((markedSet δ ×ˢ (univ : Set Q)) ∩ (fun p : BldSpace δ × Q => (setSphereClass p.1 p.2, p.1)) ⁻¹' diagonal (BldSpace δ) ∩ Prod.snd ⁻¹' V) by
    rw [h7]; exact h3
  symm
  ext z
  constructor
  · rintro ⟨⟨z, q⟩, ⟨⟨h4, h5⟩, h6⟩, rfl⟩
    exact ⟨h4.1, q, h6, h5⟩
  · rintro ⟨h4, q, h5, h6⟩
    exact ⟨(z, q), ⟨⟨⟨h4, mem_univ _⟩, h6⟩, h5⟩, rfl⟩

/-- **`fixSet V` is a Borel set for Borel sets `V`.** -/
theorem measurableSet_fixSet {V : Set Q} (hV : MeasurableSet[borel Q] V) : MeasurableSet[borel (BldSpace δ)] (fixSet δ V) := by
  let _ : MeasurableSpace (BldSpace δ) := borel _
  have : BorelSpace (BldSpace δ) := ⟨rfl⟩
  rw [borel_eq_generateFrom_isClosed] at hV
  induction hV with
  | basic V hV => exact (isClosed_fixSet hV).measurableSet
  | empty =>
    have : fixSet δ (∅ : Set Q) = ∅ := eq_empty_of_forall_notMem fun _ h => h.2.elim fun _ h => h.1
    rw [this]; exact .empty
  | compl V _ ih =>
    have : fixSet δ Vᶜ = fixSet δ univ \ fixSet δ V := by
      ext z
      refine ⟨fun h => ⟨fixSet_mono (subset_univ _) h, disjoint_left.1 (disjoint_fixSet disjoint_compl_left) h⟩, fun ⟨⟨h1, q, _, h2⟩, h3⟩ => ⟨h1, q, fun h4 => h3 ⟨h1, q, h4, h2⟩, h2⟩⟩
    rw [this]; exact (isClosed_fixSet isClosed_univ).measurableSet.diff ih
  | iUnion f _ ih =>
    have : fixSet δ (⋃ i, f i) = ⋃ i, fixSet δ (f i) := by
      ext z
      constructor
      · rintro ⟨h1, q, h2, h3⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 h2
        exact mem_iUnion.2 ⟨i, h1, q, hi, h3⟩
      · intro h
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact fixSet_mono (subset_iUnion f i) hi
    rw [this]; exact .iUnion ih

/-! ## 2. The value and the normal form determine the class, continuously -/

theorem continuousAt_setSphereClass {z : BldSpace δ} (hz : z ∈ markedSet δ) (q : Q) : ContinuousAt (fun p : BldSpace δ × Q => setSphereClass p.1 p.2) (z, q) :=
  continuousOn_setSphereClass.continuousAt ((isClopen_markedSet.2.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)

theorem continuousAt_setSphereClass_left {z : BldSpace δ} (hz : z ∈ markedSet δ) (q : Q) : ContinuousAt (fun y : BldSpace δ => setSphereClass y q) z :=
  (continuousAt_setSphereClass hz q).comp (f := fun y : BldSpace δ => (y, q)) (continuousAt_id.prodMk continuousAt_const)

/-- **If the value and the normal form of `z` are near those of `z₀`, then `z` is near `z₀`.** -/
theorem exists_nhds_fixSet {z₀ : BldSpace δ} (hz : z₀ ∈ markedSet δ) {q : Q} (hq : setSphereClass z₀ q = z₀) (q₀ : Q) {Z : Set (BldSpace δ)} (hZ : Z ∈ 𝓝 z₀) :
    ∃ A ∈ 𝓝 q, ∃ K ∈ 𝓝 (setSphereClass z₀ q₀), ∀ z ∈ fixSet δ A, setSphereClass z q₀ ∈ K → z ∈ Z := by
  have h1 := continuousAt_setSphereClass (setSphereClass_mem_markedSet hz q₀) q
  have h2 : setSphereClass (setSphereClass z₀ q₀) q = z₀ := (setSphereClass_setSphereClass _ _ _).trans hq
  have h3 : ∀ᶠ p : BldSpace δ × Q in 𝓝 (setSphereClass z₀ q₀, q), setSphereClass p.1 p.2 ∈ Z := h1.eventually (by change Z ∈ 𝓝 (setSphereClass (setSphereClass z₀ q₀) q); rwa [h2])
  obtain ⟨K, hK, A, hA, h4⟩ := mem_nhds_prod_iff.1 h3
  refine ⟨A, hA, K, hK, fun z ⟨_, q', h5, h6⟩ h7 => ?_⟩
  have h8 : setSphereClass (setSphereClass z q₀) q' ∈ Z := h4 (mk_mem_prod h7 h5)
  rwa [setSphereClass_setSphereClass, h6] at h8

/-- `{z | z° ∈ K}` is a Borel set. -/
theorem measurableSet_normalSet (q₀ : Q) {K : Set (BldSpace δ)} (hK : MeasurableSet[borel (BldSpace δ)] K) : MeasurableSet[borel (BldSpace δ)] (normalSet q₀ K) := by
  let _ : MeasurableSpace (BldSpace δ) := borel _
  have : BorelSpace (BldSpace δ) := ⟨rfl⟩
  have hm : MeasurableSet (markedSet δ) := isClopen_markedSet.1.measurableSet
  have h1 : ContinuousOn (fun z : BldSpace δ => setSphereClass z q₀) (markedSet δ) := fun z hz => (continuousAt_setSphereClass_left hz q₀).continuousWithinAt
  have h2 : normalSet q₀ K = (markedSet δ ∩ (fun z : BldSpace δ => setSphereClass z q₀) ⁻¹' K) ∪ (K \ markedSet δ) := by
    ext z
    by_cases hz : z ∈ markedSet δ
    · exact ⟨fun h => Or.inl ⟨hz, h⟩, fun h => h.elim (fun h => h.2) fun h => absurd hz h.2⟩
    · have h3 : z ∈ normalSet q₀ K ↔ z ∈ K := by change setSphereClass z q₀ ∈ K ↔ _; rw [setSphereClass_of_notMem hz]
      rw [h3]
      exact ⟨fun h => Or.inr ⟨h, hz⟩, fun h => h.elim (fun h => absurd h.1 hz) fun h => h.1⟩
  rw [h2]
  have h4 : MeasurableSet (markedSet δ ∩ (fun z : BldSpace δ => setSphereClass z q₀) ⁻¹' K) := borel_inter_preimage hm h1 hK
  exact h4.union (hK.diff hm)

/-! ## 3. The measures of the blocks as functions of the set -/

section Block

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} (h : PerturbationOver R 𝒰 Λ) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)} (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η) (a : BClass H) (w : List τ)

/-- The measure depends only on the solutions with one floor in the set. -/
theorem blockMeasure_congr {K K' : Set (BldSpace δ)} (hK : MeasurableSet[borel (BldSpace δ)] K) (hK' : MeasurableSet[borel (BldSpace δ)] K') (he : ∀ z ∈ interiorSet 𝒰 Λ a, z ∈ K ↔ z ∈ K') :
    blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a w K = blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a w K' := by
  let _ : MeasurableSpace (BldSpace δ) := borel _
  obtain ⟨f, I, h1, h2, h3, h4⟩ := exists_blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a w
  have h5 : K ∩ I = K' ∩ I := ext fun z => and_congr_left fun hz => he z (h2 hz)
  rw [← h4 K hK, ← h4 K' hK', ← inter_eq_of_vanish f h1 h3 K hK, ← inter_eq_of_vanish f h1 h3 K' hK', h5]

theorem blockMeasure_union {K K' : Set (BldSpace δ)} (hK : MeasurableSet[borel (BldSpace δ)] K) (hK' : MeasurableSet[borel (BldSpace δ)] K') (hd : Disjoint K K') :
    blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a w (K ∪ K') = blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a w K + blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a w K' := by
  let _ : MeasurableSpace (BldSpace δ) := borel _
  obtain ⟨f, I, -, -, -, h4⟩ := exists_blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a w
  rw [← h4 K hK, ← h4 K' hK', ← h4 _ (MeasurableSet.union hK hK')]
  exact VectorMeasure.of_union hd hK hK'

/-- The measure of a set without solutions with one floor is `0`. -/
theorem blockMeasure_eq_zero {K : Set (BldSpace δ)} (hK : MeasurableSet[borel (BldSpace δ)] K) (he : ∀ z ∈ interiorSet 𝒰 Λ a, z ∉ K) : blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a w K = 0 := by
  let _ : MeasurableSpace (BldSpace δ) := borel _
  obtain ⟨f, I, h1, h2, h3, h4⟩ := exists_blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a w
  rw [← h4 K hK]
  exact h3 K hK (disjoint_left.2 fun z hz hzI => he z (h2 hzI) hz)

end Block

end SFT
