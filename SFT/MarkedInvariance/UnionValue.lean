import SFT.MarkedInvariance.ValueZeros
import SFT.MarkedInvariance.UnionLocalSum

/-!
# The local union formula for the normal forms

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

* **`eventually_union_normal`**: near a solution `α` with the value `q` and a component `b_{i₀}`,
  `κ² ∫ n_{V,K,K'} dμ_α^w = κ(V) · (± ∑_S ± μ_a^{w|S}(K) μ_{b'}^{w|Sᶜ}(K'))`,
  where `μ_a^{w}(K)` is the measure of the solutions whose normal form lies in `K`, for all values of the sphere. If `η` is `0` near `q`, then both sides are `0`.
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

/-- The signed sum over the splittings of the word `w` of the products of the measures of the sets of solutions with the normal forms in `K` and `K'`. -/
def normalSplitSum (q₀ : Q) (a b' b : BClass H) (w : List τ) (K K' : Set (BldSpace δ)) : ℝ :=
  (unionListSign hN 𝔉.orbPar L a b' b : ℝ) * ∑ S : Finset (Fin w.length), (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) *
    (blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a (Weyl.restrictWord w S) (normalSet q₀ K) * blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη b' (Weyl.restrictWord w Sᶜ) (normalSet q₀ K'))

variable {α : Building H 3 (δ.δ 0).δ} (hm : α.IsMarked) (ht : α.data.top = 0) (hα : IsSolutionFor 𝒰 Λ α) {q : Q} (hq : α.HasMarkValue q)

theorem kappaSet_univ (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) : kappaSet h 𝒪 hρ Θ β hΘ hβ η hη univ = blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (blockSphereCls (H := H)) [] univ :=
  blockMeasure_congr h 𝒪 hρ Θ β hΘ hβ η hη _ _ (measurableSet_fixSet (@MeasurableSet.univ _ (borel _))) (@MeasurableSet.univ _ (borel _)) fun _ hz' => ⟨fun _ => mem_univ _, fun _ => interiorSet_subset_fixSet hs hz _ hz'⟩

include h hs hz hP e hk hN hα hq in
set_option maxHeartbeats 1600000 in
-- the types of the forms are large
/-- **The local union formula for the normal forms.** -/
theorem eventually_union_normal {q₀ : Q} (hz₀ : ZeroOnSpheres (H := H) 𝒰 Λ) (hco : HasSphereCoords R 𝒰 Λ e) (hV : ValueSwap (Λ := Λ) 𝒪 hρ Θ β hΘ hβ η hη q₀) (hU : IsPreconnected {q | η q ≠ 0})
    (hκ : blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (blockSphereCls (H := H)) [] univ ≠ 0) (hG : UnionGermFormula (Λ := Λ) hN 𝒪 hρ Θ β hΘ hβ η hη q₀) (hC : CutsOnto R 𝒰 Λ 𝔉.orbPar) (hok : α.cls.EndsOK 𝔉.orbPar)
    (i₀ : {i // i ∈ α.nonSpheres}) (w : List τ) {N : ℕ} (hNc : α.cls.partsOff ≤ N) :
    ∃ A ∈ 𝓝 q, ∃ K₀ ∈ @nhds (BldSpace δ) _ (setSphereClass (buildingClass δ (comp hm ht i₀.1)) q₀), ∃ K₁ ∈ @nhds (BldSpace δ) _ (setSphereClass (buildingClass δ (rest hm ht i₀.1 (ne_sphereIdx hm i₀))) q₀),
      ∀ V ⊆ A, ∀ K ⊆ K₀, ∀ K' ⊆ K₁, MeasurableSet[borel Q] V → MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
        blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (blockSphereCls (H := H)) [] univ ^ 2 * ∑ r ∈ Finset.range N, blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη α.cls w (layer 𝒰 Λ α.cls q₀ (V, V, K, K') r) =
          kappaSet h 𝒪 hρ Θ β hΘ hβ η hη V * normalSplitSum h hN 𝒪 hρ Θ β hΘ hβ η hη q₀ (comp hm ht i₀.1).cls (rest hm ht i₀.1 (ne_sphereIdx hm i₀)).cls α.cls w K K' := by
  have hi := ne_sphereIdx hm i₀
  have hW := isSplit_comp hm ht i₀.1 hi
  obtain ⟨s0, s1, sv⟩ := parts_solution hs hz hP hm ht hα i₀.1 hi
  obtain ⟨ok0, ok1⟩ := hW.endsOK ht hok
  have hzero := fun (a : BClass H) (w : List τ) (K : Set (BldSpace δ)) (hK : MeasurableSet[borel (BldSpace δ)] K) hKz => blockMeasure_zero_set h hs hz e hk 𝒪 hρ Θ β hΘ hβ η hη hco a w hK hKz
  have hne := exists_kappaSet_ne_zero h hs hz hP e hk 𝒪 hρ Θ β hΘ hβ η hη hz₀ hco hκ
  have p0 : ∀ S : Finset (Fin w.length), _ := fun S => exists_const_normal h hs hz hP e hk 𝒪 hρ Θ β hΘ hβ η hη hV hU hzero hne (Weyl.restrictWord w S) s0 (Nat.sub_self _) ok0
  have p1 : ∀ S : Finset (Fin w.length), _ := fun S => exists_const_normal h hs hz hP e hk 𝒪 hρ Θ β hΘ hβ η hη hV hU hzero hne (Weyl.restrictWord w Sᶜ) s1 (Nat.sub_self _) ok1
  choose E₀ hE₀ c0 using p0
  choose E₁ hE₁ c1 using p1
  obtain ⟨A, hA, K₀, hK₀, K₁, hK₁, h1⟩ := (eventually_smallL (B := BldSpace δ) (Φ := fun V V' K K' => BorelSets (V, V', K, K') →
      kappaSet h 𝒪 hρ Θ β hΘ hβ η hη V' * ∑ r ∈ Finset.range N, blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη α.cls w (layer 𝒰 Λ α.cls q₀ (V, V', K, K') r) =
        blockSplitSum h hN 𝒪 hρ Θ β hΘ hβ η hη q₀ (comp hm ht i₀.1).cls (rest hm ht i₀.1 hi).cls α.cls w (V, V', K, K'))).1 (eventually_union_local h hs hz hP e hk hN 𝒪 hρ Θ β hΘ hβ η hη hm ht hα hq hco hG hC hok i₀ w hNc)
  refine ⟨interior A, interior_mem_nhds.2 hA, K₀ ∩ ⋂ S, E₀ S, inter_mem hK₀ (iInter_mem.2 hE₀), K₁ ∩ ⋂ S, E₁ S, inter_mem hK₁ (iInter_mem.2 hE₁), fun V hVA K hK K' hK' mV mK mK' => ?_⟩
  have hU' : MeasurableSet[borel Q] (univ : Set Q) := @MeasurableSet.univ _ (borel _)
  -- the measure for all values
  have nrm : ∀ (a : BClass H) (v : List τ) (D : Set (BldSpace δ)), MeasurableSet[borel (BldSpace δ)] D → blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a v (fixSet δ univ ∩ normalSet q₀ D) = blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a v (normalSet q₀ D) := fun a v D hD =>
    blockMeasure_congr h 𝒪 hρ Θ β hΘ hβ η hη a v (@MeasurableSet.inter _ (borel _) _ _ (measurableSet_fixSet hU') (measurableSet_normalSet q₀ hD)) (measurableSet_normalSet q₀ hD) fun z hz' => ⟨fun h => h.2, fun h => ⟨interiorSet_subset_fixSet hs hz _ hz', h⟩⟩
  by_cases hV' : ∃ V' ⊆ A, MeasurableSet[borel Q] V' ∧ kappaSet h 𝒪 hρ Θ β hΘ hβ η hη V' ≠ 0
  · obtain ⟨V', hVA', mV', hκ'⟩ := hV'
    have h2 := h1 V (hVA.trans interior_subset) V' hVA' K (hK.trans inter_subset_left) K' (hK'.trans inter_subset_left) ⟨mV, mV', mK, mK'⟩
    have d0 : ∀ S : Finset (Fin w.length), ∃ c : ℝ, _ := fun S => c0 S K (hK.trans (inter_subset_right.trans (iInter_subset _ S))) mK
    have d1 : ∀ S : Finset (Fin w.length), ∃ c : ℝ, _ := fun S => c1 S K' (hK'.trans (inter_subset_right.trans (iInter_subset _ S))) mK'
    choose c hc using d0
    choose c' hc' using d1
    refine mul_left_cancel₀ hκ' ?_
    change kappaSet h 𝒪 hρ Θ β hΘ hβ η hη V' * ∑ r ∈ Finset.range N, blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη α.cls w (layer 𝒰 Λ α.cls q₀ (V, V, K, K') r) = _ at h2
    rw [mul_left_comm, h2]
    let m0 : Finset (Fin w.length) → Set (BldSpace δ) → ℝ := fun S => blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (comp hm ht i₀.1).cls (Weyl.restrictWord w S)
    let m1 : Finset (Fin w.length) → Set (BldSpace δ) → ℝ := fun S => blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (rest hm ht i₀.1 hi).cls (Weyl.restrictWord w Sᶜ)
    let k₀ := blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (blockSphereCls (H := H)) [] univ
    have key : k₀ ^ 2 * ∑ S : Finset (Fin w.length), (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) * (m0 S (fixSet δ V' ∩ normalSet q₀ K) * m1 S (fixSet δ V ∩ normalSet q₀ K')) =
        kappaSet h 𝒪 hρ Θ β hΘ hβ η hη V' * kappaSet h 𝒪 hρ Θ β hΘ hβ η hη V * ∑ S : Finset (Fin w.length), (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) * (m0 S (normalSet q₀ K) * m1 S (normalSet q₀ K')) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      have n0 : m0 S (normalSet q₀ K) = c S * k₀ := ((nrm _ _ K mK).symm.trans (hc S univ hU')).trans (congrArg (c S * ·) (kappaSet_univ h 𝒪 hρ Θ β hΘ hβ η hη hs hz))
      have n1 : m1 S (normalSet q₀ K') = c' S * k₀ := ((nrm _ _ K' mK').symm.trans (hc' S univ hU')).trans (congrArg (c' S * ·) (kappaSet_univ h 𝒪 hρ Θ β hΘ hβ η hη hs hz))
      have n2 : m0 S (fixSet δ V' ∩ normalSet q₀ K) = c S * kappaSet h 𝒪 hρ Θ β hΘ hβ η hη V' := hc S _ mV'
      have n3 : m1 S (fixSet δ V ∩ normalSet q₀ K') = c' S * kappaSet h 𝒪 hρ Θ β hΘ hβ η hη V := hc' S _ mV
      rw [n0, n1, n2, n3]; ring
    exact (mul_left_comm _ _ _).trans ((congrArg ((unionListSign hN 𝔉.orbPar L (comp hm ht i₀.1).cls (rest hm ht i₀.1 hi).cls α.cls : ℝ) * ·) key).trans (by unfold normalSplitSum; ring))
  · have h3 : ∀ q ∈ interior A, η q = 0 := fun q hq => by
      by_contra h0
      obtain ⟨V', h4, h5, h6⟩ := hne q h0 (interior A) (isOpen_interior.mem_nhds hq)
      exact hV' ⟨V', h4.trans interior_subset, h5, h6⟩
    have h4 : kappaSet h 𝒪 hρ Θ β hΘ hβ η hη V = 0 := by
      by_contra h0
      exact hV' ⟨V, hVA.trans interior_subset, mV, h0⟩
    rw [h4, zero_mul, Finset.sum_eq_zero fun r _ => ?_, mul_zero]
    refine hzero _ _ _ (measurableSet_layer (hn := hn) (hR := hR) h hs hz α.cls q₀ ⟨mV, mV, mK, mK'⟩ r) fun z hzr => ?_
    have hI : z ∈ interiorSet 𝒰 Λ α.cls := by
      by_contra hI
      have h2 : r < countIn (pairMap 𝒰 Λ α.cls q₀) (V ×ˢ K ×ˢ K') z := hzr
      unfold countIn at h2
      rw [pairMap_of_notMem q₀ hI] at h2
      exact Nat.not_lt_zero _ h2
    have h2 : r < countIn (pairMap 𝒰 Λ α.cls q₀) (V ×ˢ K ×ˢ K') z := hzr
    rw [countIn_pairMap_prod q₀ hI] at h2
    split_ifs at h2 with h5
    · exact fixSet_mono (fun q hq => h3 q (hVA hq)) ((mem_fixSet_iff_markValue q₀ (interiorSet_subset_fixSet hs hz _ hI) V).2 h5)
    · exact absurd h2 (Nat.not_lt_zero _)

end SFT
