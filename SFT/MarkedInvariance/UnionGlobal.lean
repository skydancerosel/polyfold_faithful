import SFT.MarkedInvariance.UnionValue
import SFT.MarkedInvariance.UnionOfParts
import SFT.MarkedInvariance.UnionClassFormula

/-!
# The union formula for each class: the proof

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

* `exists_kappaMeasure`, `exists_normalMeasure`: the measures `V ↦ κ(V)` on `Q` and `K ↦ μ_a^w {z | z° ∈ K}` on the space of buildings.
* **`unionClassFormula`**: the formula `κ j μ_b^w = ∑ ± ∑_S ± μ_a^{w|S} μ_{b'}^{w|Sᶜ}`, if `κ ≠ 0`. The measure `ν` of the values and pairs of parts of the solutions in the class `b` is compared with the products of the measures of the parts near each point, by `eventually_union_normal`; each pair of normal forms of two solutions comes from a union (`exists_union_of_normal`).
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
  {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (hN : H.IsNondegenerate) {L : Multiset (OrbitsStar H) → List (Good H)} (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)

/-- The measure `V ↦ κ(V)` on `Q`. -/
theorem exists_kappaMeasure : ∃ κ : @SignedMeasure Q (borel Q), ∀ V, MeasurableSet[borel Q] V → κ V = kappaSet h 𝒪 hρ Θ β hΘ hβ η hη V := by
  let _ : MeasurableSpace (BldSpace δ) := borel _
  let _ : MeasurableSpace Q := borel _
  obtain ⟨f, I, -, -, -, h4⟩ := exists_blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (blockSphereCls (H := H)) []
  classical
  refine ⟨⟨fun V => if MeasurableSet V then f (fixSet δ V) else 0, ?_, fun V hV => if_neg hV, fun V hV hd => ?_⟩, fun V hV => (if_pos hV).trans (h4 _ (measurableSet_fixSet hV))⟩
  · change (if MeasurableSet (∅ : Set Q) then f (fixSet δ ∅) else 0) = 0
    rw [show fixSet δ (∅ : Set Q) = ∅ from eq_empty_of_forall_notMem fun z ⟨_, q, hq, _⟩ => hq, VectorMeasure.empty, ite_self]
  · change HasSum (fun i => if MeasurableSet (V i) then f (fixSet δ (V i)) else 0) (if MeasurableSet (⋃ i, V i) then f (fixSet δ (⋃ i, V i)) else 0)
    have e : fixSet δ (⋃ i, V i) = ⋃ i, fixSet δ (V i) := by
      ext z
      constructor
      · rintro ⟨h1, q, hq, h2⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 hq
        exact mem_iUnion.2 ⟨i, h1, q, hi, h2⟩
      · intro hz'
        obtain ⟨i, h1, q, hq, h2⟩ := mem_iUnion.1 hz'
        exact ⟨h1, q, mem_iUnion.2 ⟨i, hq⟩, h2⟩
    rw [if_pos (MeasurableSet.iUnion hV), e]
    simp only [if_pos (hV _)]
    exact f.m_iUnion (fun i => measurableSet_fixSet (hV i)) fun i j hij => disjoint_fixSet (hd hij)

/-- The measure `K ↦ μ_a^w {z | z° ∈ K}` of the normal forms. -/
theorem exists_normalMeasure (q₀ : Q) (a : BClass H) (w : List τ) : ∃ f : @SignedMeasure (BldSpace δ) (borel _), ∀ K, MeasurableSet[borel (BldSpace δ)] K → f K = blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a w (normalSet q₀ K) := by
  let _ : MeasurableSpace (BldSpace δ) := borel _
  obtain ⟨f, I, -, -, -, h4⟩ := exists_blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a w
  have hm : Measurable fun z : BldSpace δ => setSphereClass z q₀ := fun K hK => measurableSet_normalSet q₀ hK
  exact ⟨f.map fun z => setSphereClass z q₀, fun K hK => (VectorMeasure.map_apply f hm hK).trans (h4 _ (measurableSet_normalSet q₀ hK))⟩

include h hs hz hP e hk hN in
set_option maxHeartbeats 3200000 in
-- the types of the forms are large
/-- **The union formula for each class.** -/
theorem unionClassFormula (hz₀ : ZeroOnSpheres (H := H) 𝒰 Λ) (hco : HasSphereCoords R 𝒰 Λ e) (hV : ∀ q₀, ValueSwap (Λ := Λ) 𝒪 hρ Θ β hΘ hβ η hη q₀) (hU : IsPreconnected {q | η q ≠ 0})
    (hκ : blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (blockSphereCls (H := H)) [] univ ≠ 0) (hG : ∀ q₀, UnionGermFormula (Λ := Λ) hN 𝒪 hρ Θ β hΘ hβ η hη q₀) (hC : CutsOnto R 𝒰 Λ 𝔉.orbPar) :
    UnionClassFormula h hN 𝒪 hρ Θ β hΘ hβ η hη := by
  intro b hb w P hP1 hP2
  let _ : MeasurableSpace (BldSpace δ) := borel _
  have : BorelSpace (BldSpace δ) := ⟨rfl⟩
  let _ : MeasurableSpace Q := borel _
  have : BorelSpace Q := ⟨rfl⟩
  have : SecondCountableTopology (BldSpace δ) := secondCountable_bldSpace
  have : SecondCountableTopology Q := ChartedSpace.secondCountable_of_sigmaCompact E Q
  -- a value
  obtain ⟨q₀⟩ : Nonempty Q := by
    by_contra h1
    refine hκ (blockMeasure_eq_zero h 𝒪 hρ Θ β hΘ hβ η hη _ _ MeasurableSet.univ fun z hz' _ => h1 ?_)
    obtain ⟨α, rfl, -, -, hα⟩ := hz'
    exact ⟨(exists_markValue hs hz hα).choose⟩
  -- the measures
  obtain ⟨μ, I, -, -, -, hμ⟩ := exists_blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη b w
  obtain ⟨κ, hκm⟩ := exists_kappaMeasure h 𝒪 hρ Θ β hΘ hβ η hη
  choose f hf using exists_normalMeasure h 𝒪 hρ Θ β hΘ hβ η hη q₀
  have hcard : ∀ z, (pairMap 𝒰 Λ b q₀ z).card ≤ b.partsOff := fun z => by
    by_cases hz' : z ∈ interiorSet 𝒰 Λ b
    · exact (card_pairMap hs q₀ hz').le
    · rw [pairMap_of_notMem q₀ hz']; exact Nat.zero_le _
  obtain ⟨ν, hν⟩ := exists_partMeasure (m := pairMap 𝒰 Λ b q₀) μ (fun Z hZ => measurable_countIn_pairMap hn hR hs hz h q₀ b hZ) hcard
  let J : BClass H → Set (BldSpace δ) := fun a => interiorSet 𝒰 Λ a ∩ fixSet δ {q₀}
  have hJ : ∀ a, MeasurableSet (J a) := fun a => (h.measurableSet_interiorSet hn hR a).inter (measurableSet_fixSet (measurableSet_singleton q₀))
  have hJn : ∀ {a : BClass H} {z : BldSpace δ}, z ∈ interiorSet 𝒰 Λ a → setSphereClass z q₀ ∈ J a := fun {a z} hz' => by
    obtain ⟨α, rfl, ht, rfl, hα⟩ := hz'
    have hm := mem_markedSet.1 (hs hα.1)
    rw [setSphereClass_buildingClass hm q₀]
    refine ⟨⟨_, rfl, ht, cls_setSphere hm q₀, (hP.free hm hα q₀).1⟩, mem_markedSet.2 (hm.setSphere q₀), q₀, rfl, ?_⟩
    rw [← setSphereClass_buildingClass hm q₀]
    exact setSphereClass_setSphereClass _ _ _
  have hf0 : ∀ a v D, MeasurableSet D → Disjoint D (J a) → f a v D = 0 := fun a v D hD hd => by
    rw [hf a v D hD]
    exact blockMeasure_eq_zero h 𝒪 hρ Θ β hΘ hβ η hη a v (measurableSet_normalSet q₀ hD) fun z hz' hzD => disjoint_left.1 hd hzD (hJn hz')
  have hJd : ∀ {a a' : BClass H} {z : BldSpace δ}, z ∈ J a → z ∈ J a' → a = a' := fun {a a' z} h1 h2 => by
    obtain ⟨⟨α, e1, -, c1, -⟩, -⟩ := h1
    obtain ⟨⟨α', e2, -, c2, -⟩, -⟩ := h2
    obtain ⟨g⟩ := buildingClass_eq.1 (e2.symm.trans e1)
    rw [← c1, ← c2]; exact cls_eq_of_iso g
  have main := card_mul_measure_eq_sum (m := pairMap 𝒰 Λ b q₀) (μ := μ) (ν := ν) hν le_rfl (h.measurableSet_interiorSet hn hR b)
    (fun D hD hd => (hμ D hD).trans (blockMeasure_eq_zero h 𝒪 hρ Θ β hΘ hβ η hη b w hD fun z h1 h2 => disjoint_left.1 hd h2 h1)) (fun z hz' => card_pairMap hs q₀ hz') (fun z hz' => pairMap_of_notMem q₀ hz')
    P κ (fun p S => f p.1 (Weyl.restrictWord w S)) (fun p S => f p.2 (Weyl.restrictWord w Sᶜ)) (fun p S => (unionListSign hN 𝔉.orbPar L p.1 p.2 b : ℝ) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S))
    (blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (blockSphereCls (H := H)) [] univ ^ 2) (J₀ := univ) (J₁ := fun p => J p.1) (J₂ := fun p => J p.2) MeasurableSet.univ (fun p => hJ p.1) (fun p => hJ p.2)
    (fun p => HereditarilyLindelofSpace.isLindelof _) (fun p _ p' _ hpp => disjoint_left.2 fun z h1 h2 => hpp (Prod.ext (hJd h1.2.1 h2.2.1) (hJd h1.2.2 h2.2.2)))
    (fun D hD hd => ?_) (fun D _ hd => by rw [disjoint_univ.1 hd, VectorMeasure.empty]) (fun p S D hD hd => hf0 _ _ D hD hd) (fun p S D hD hd => hf0 _ _ D hD hd) (fun p hp q _ x hx y hy => ?_)
  · have e1 : κ univ = blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (blockSphereCls (H := H)) [] univ := (hκm univ MeasurableSet.univ).trans (kappaSet_univ h 𝒪 hρ Θ β hΘ hβ η hη hs hz)
    have e2 : ∀ a v, f a v univ = blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a v univ := fun a v => hf a v univ MeasurableSet.univ
    rw [hμ univ MeasurableSet.univ, e1] at main
    refine mul_left_cancel₀ hκ ?_
    rw [← mul_assoc, ← sq, main]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by rw [e2, e2]; ring
  · -- all pairs of parts lie in the sets for the pairs in `P`
    rw [hν D hD]
    refine Finset.sum_eq_zero fun r _ => ?_
    have e : {z | r < countIn (pairMap 𝒰 Λ b q₀) D z} = ∅ := by
      refine eq_empty_of_forall_notMem fun z hzr => ?_
      have h1 : 0 < countIn (pairMap 𝒰 Λ b q₀) D z := (Nat.zero_le r).trans_lt hzr
      unfold countIn at h1
      obtain ⟨t, ht, htD⟩ := (@Multiset.countP_pos _ _ (fun _ => Classical.propDecidable _) _).1 h1
      by_cases hI : z ∈ interiorSet 𝒰 Λ b
      swap
      · rw [pairMap_of_notMem q₀ hI] at ht; exact Multiset.notMem_zero _ ht
      rw [pairMap_of_mem q₀ hI] at ht
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 ht
      obtain ⟨α, rfl, h0, hc, hα⟩ := hI
      rw [classPairs_buildingClass] at hp
      have hm := mem_markedSet.1 (hs hα.1)
      obtain ⟨i, hi, rfl⟩ := (mem_partPairs_iff hm h0).1 hp
      obtain ⟨s0, s1, -⟩ := parts_solution hs hz hP hm h0 hα i hi
      exact disjoint_left.1 (hd _ (hP2 α hm h0 hα hc i hi)) htD ⟨mem_univ _, hJn ⟨_, rfl, Nat.sub_self _, rfl, s0⟩, hJn ⟨_, rfl, Nat.sub_self _, rfl, s1⟩⟩
    rw [e, VectorMeasure.empty]
  · -- the formula near a pair of parts
    obtain ⟨p1, p2⟩ := hP1 p hp
    obtain ⟨γ, hγ, hγt, i, hi, g1, g2, g3, g4, g5, g6, g7⟩ := exists_union_of_normal hs hz hP p1 hx.1 hx.2 hy.1 hy.2 q
    have hγb : γ.cls = b := g3.trans p2
    obtain ⟨A, hA, K₀, hK₀, K₁, hK₁, h1⟩ := eventually_union_normal h hs hz hP e hk hN 𝒪 hρ Θ β hΘ hβ η hη hγ hγt g1 g2 hz₀ hco (hV q₀) hU hκ (hG q₀) hC (by rw [hγb]; exact hb) ⟨i, (mem_nonSpheres_iff hγ).2 hi⟩ w (N := b.partsOff) (by rw [hγb])
    rw [g6] at hK₀
    rw [g7] at hK₁
    refine ⟨A, hA, K₀, hK₀, K₁, hK₁, fun V' hV' K hK K' hK' m1 m2 m3 => ?_⟩
    have h2 := h1 V' hV' (K ∩ J p.1) (inter_subset_left.trans hK) (K' ∩ J p.2) (inter_subset_left.trans hK') m1 (m2.inter (hJ _)) (m3.inter (hJ _))
    rw [hγb, g4, g5] at h2
    have e1 : ν ((V' ∩ univ) ×ˢ (K ∩ J p.1) ×ˢ (K' ∩ J p.2)) = ∑ r ∈ Finset.range b.partsOff, blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη b w (layer 𝒰 Λ b q₀ (V', V', K ∩ J p.1, K' ∩ J p.2) r) := by
      rw [inter_univ, hν _ (m1.prod ((m2.inter (hJ _)).prod (m3.inter (hJ _))))]
      exact Finset.sum_congr rfl fun r _ => hμ _ (measurableSet_layer (hn := hn) (hR := hR) h hs hz b q₀ (t := (V', V', K ∩ J p.1, K' ∩ J p.2)) ⟨m1, m1, m2.inter (hJ _), m3.inter (hJ _)⟩ r)
    rw [e1, h2, hκm V' m1]
    unfold normalSplitSum
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← hf _ _ _ (m2.inter (hJ _)), ← hf _ _ _ (m3.inter (hJ _)), inter_eq_of_vanish (f p.1 _) (hJ _) (hf0 _ _) K m2, inter_eq_of_vanish (f p.2 _) (hJ _) (hf0 _ _) K' m3]
    ring

end SFT
