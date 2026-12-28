import SFT.MarkedInvariance.UnionNearPair
import SFT.MarkedInvariance.CountLayers

/-!
# The number of the components, in the charts at a union

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3.

Let `α = b ⊔ c` be a union with the components `b_i`, and `f_i` the cut maps for `b_i` at an object `x` over `α`.

* `smallL`, `eventually_smallL`: the filter of the small sets of values and of normal forms.
* `cutSet`: the objects `y` with `q(y) ∈ V` such that the two cut maps lie in `K`, `K'` after the value of the sphere is replaced by `q₀`. `measurableSet_cutSet`.
* **`exists_nhds_count`**: near `x` the number of the pairs in `V × K × K'` is the number of the indices `i` with `y ∈ cutSet i`; only those `i` occur whose pair is that of `i₀`.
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

/-! ## 1. Small sets -/

/-- The filter of the small sets of values (twice), and of normal forms near `P₀`, `P₁`. -/
def smallL {B : Type*} [TopologicalSpace B] (q : Q) (P₀ P₁ : B) : Filter (Set Q × Set Q × Set B × Set B) := (𝓝 q).smallSets ×ˢ (𝓝 q).smallSets ×ˢ (𝓝 P₀).smallSets ×ˢ (𝓝 P₁).smallSets

theorem eventually_smallL {B : Type*} [TopologicalSpace B] {q : Q} {P₀ P₁ : B} {Φ : Set Q → Set Q → Set B → Set B → Prop} :
    (∀ᶠ t in smallL q P₀ P₁, Φ t.1 t.2.1 t.2.2.1 t.2.2.2) ↔ ∃ A ∈ 𝓝 q, ∃ K₀ ∈ 𝓝 P₀, ∃ K₁ ∈ 𝓝 P₁, ∀ V ⊆ A, ∀ V' ⊆ A, ∀ K ⊆ K₀, ∀ K' ⊆ K₁, Φ V V' K K' := by
  constructor
  · intro h
    obtain ⟨S₁, h1, T₁, h2, h3⟩ := Filter.mem_prod_iff.1 h
    obtain ⟨S₂, h4, T₂, h5, h6⟩ := Filter.mem_prod_iff.1 h2
    obtain ⟨S₃, h7, S₄, h8, h9⟩ := Filter.mem_prod_iff.1 h5
    obtain ⟨A, a1, a2⟩ := Filter.eventually_smallSets.1 (show ∀ᶠ s in (𝓝 q).smallSets, s ∈ S₁ from h1)
    obtain ⟨A', b1, b2⟩ := Filter.eventually_smallSets.1 (show ∀ᶠ s in (𝓝 q).smallSets, s ∈ S₂ from h4)
    obtain ⟨K₀, c1, c2⟩ := Filter.eventually_smallSets.1 (show ∀ᶠ s in (𝓝 P₀).smallSets, s ∈ S₃ from h7)
    obtain ⟨K₁, d1, d2⟩ := Filter.eventually_smallSets.1 (show ∀ᶠ s in (𝓝 P₁).smallSets, s ∈ S₄ from h8)
    exact ⟨A ∩ A', inter_mem a1 b1, K₀, c1, K₁, d1, fun V hV V' hV' K hK K' hK' => h3 (a := (V, V', K, K')) ⟨a2 V (hV.trans inter_subset_left), h6 (a := (V', K, K')) ⟨b2 V' (hV'.trans inter_subset_right), h9 (a := (K, K')) ⟨c2 K hK, d2 K' hK'⟩⟩⟩⟩
  · rintro ⟨A, hA, K₀, hK₀, K₁, hK₁, h⟩
    have e1 : ∀ᶠ s in (𝓝 q).smallSets, s ⊆ A := Filter.eventually_smallSets.2 ⟨A, hA, fun _ h => h⟩
    have e2 : ∀ᶠ s in (𝓝 P₀).smallSets, s ⊆ K₀ := Filter.eventually_smallSets.2 ⟨K₀, hK₀, fun _ h => h⟩
    have e3 : ∀ᶠ s in (𝓝 P₁).smallSets, s ⊆ K₁ := Filter.eventually_smallSets.2 ⟨K₁, hK₁, fun _ h => h⟩
    filter_upwards [Filter.prod_mem_prod e1 (Filter.prod_mem_prod e1 (Filter.prod_mem_prod e2 e3))] with t ht
    exact h _ ht.1 _ ht.2.1 _ ht.2.2.1 _ ht.2.2.2

/-! ## 2. The sets for the cut maps -/

section Cut

variable {α : Building H 3 (δ.δ 0).δ} {hm : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit hm W₁ W₂} {x : R.S.A.X.PObj.Level 1} (f : UnionCuts R hW x)

/-- The objects over buildings with the value of the sphere in `V` such that the two parts lie in `K`, `K'`, up to the value of the sphere. -/
def cutSet (q₀ : Q) (V : Set Q) (K K' : Set (BldSpace δ)) : Set R.S.A.Obj := {y | R.g y ∈ fixSet δ V ∧ R.g (f.cutAt 0 y) ∈ normalSet q₀ K ∧ R.g (f.cutAt 1 y) ∈ normalSet q₀ K'}

theorem UnionCuts.continuousOn_g (b : Fin 2) : ContinuousOn (fun y => (R.g (f.cutAt b y) : BldSpace δ)) f.O := (continuous_g R).comp_continuousOn (f.smooth b).continuousOn

theorem measurableSet_cutSet {G : Set R.S.A.Obj} (hG : IsOpen G) (hGO : G ⊆ f.O) (q₀ : Q) {V : Set Q} {K K' : Set (BldSpace δ)} (hV : MeasurableSet[borel Q] V) (hK : MeasurableSet[borel (BldSpace δ)] K) (hK' : MeasurableSet[borel (BldSpace δ)] K') :
    MeasurableSet[borel R.S.A.Obj] (G ∩ cutSet f q₀ V K K') := by
  have hGm : MeasurableSet[borel R.S.A.Obj] G := MeasurableSpace.measurableSet_generateFrom hG
  have h1 := borel_inter_preimage hGm (continuous_g R).continuousOn (measurableSet_fixSet hV)
  have h2 := borel_inter_preimage hGm ((f.continuousOn_g 0).mono hGO) (measurableSet_normalSet q₀ hK)
  have h3 := borel_inter_preimage hGm ((f.continuousOn_g 1).mono hGO) (measurableSet_normalSet q₀ hK')
  have e : G ∩ cutSet f q₀ V K K' = (G ∩ (fun y => (R.g y : BldSpace δ)) ⁻¹' fixSet δ V) ∩ ((G ∩ (fun y => (R.g (f.cutAt 0 y) : BldSpace δ)) ⁻¹' normalSet q₀ K) ∩ (G ∩ (fun y => (R.g (f.cutAt 1 y) : BldSpace δ)) ⁻¹' normalSet q₀ K')) :=
    ext fun y => ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2.1⟩, ⟨h.1, h.2.2.2⟩⟩, fun h => ⟨h.1.1, h.1.2, h.2.1.2, h.2.2.2⟩⟩
  rw [e]
  exact MeasurableSet.inter h1 (MeasurableSet.inter h2 h3)

theorem UnionCuts.g_xb_zero : R.g (R.S.A.X.PObj.levelVal 1 (f.xb 0)) = buildingClass δ (Building.part hW.left) := f.left

theorem UnionCuts.g_xb_one : R.g (R.S.A.X.PObj.levelVal 1 (f.xb 1)) = buildingClass δ (Building.part hW.right) := f.right

/-- The normal forms of the parts are continuous at `x`. -/
theorem UnionCuts.tendsto_normal (q₀ : Q) (b : Fin 2) (hmk : (R.g (R.S.A.X.PObj.levelVal 1 (f.xb b)) : BldSpace δ) ∈ markedSet δ) :
    Tendsto (fun y => setSphereClass (R.g (f.cutAt b y)) q₀) (𝓝 (R.S.A.X.PObj.levelVal 1 x)) (@nhds (BldSpace δ) _ (setSphereClass (R.g (R.S.A.X.PObj.levelVal 1 (f.xb b))) q₀)) := by
  have h1 := (f.continuousOn_g b).continuousAt (f.isOpen_O.mem_nhds f.mem)
  have h2 : Tendsto (fun y => (R.g (f.cutAt b y) : BldSpace δ)) (𝓝 (R.S.A.X.PObj.levelVal 1 x)) (@nhds (BldSpace δ) _ (R.g (R.S.A.X.PObj.levelVal 1 (f.xb b)))) := by
    have h3 : Tendsto (fun y => (R.g (f.cutAt b y) : BldSpace δ)) (𝓝 (R.S.A.X.PObj.levelVal 1 x)) (@nhds (BldSpace δ) _ (R.g (f.cutAt b (R.S.A.X.PObj.levelVal 1 x)))) := h1
    rwa [f.cutAt_x b] at h3
  exact (continuousAt_setSphereClass_left hmk q₀).tendsto.comp h2

end Cut

/-! ## 3. The number of the components -/

variable (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr)

/-- The index `i` of a component as an index which is not that of the sphere. -/
theorem ne_sphereIdx {α : Building H 3 (δ.δ 0).δ} (hm : α.IsMarked) (i : {i // i ∈ α.nonSpheres}) : i.1 ≠ sphereIdx hm := (mem_nonSpheres_iff hm).1 i.2

open Classical in
/-- The components whose pair of normal forms is that of `i₀`. -/
def sameIdx (q₀ : Q) {α : Building H 3 (δ.δ 0).δ} (hm : α.IsMarked) (ht : α.data.top = 0) (i₀ : {i // i ∈ α.nonSpheres}) : Finset {i // i ∈ α.nonSpheres} :=
  α.nonSpheres.attach.filter fun i => setSphereClass (buildingClass δ (comp hm ht i.1)) q₀ = setSphereClass (buildingClass δ (comp hm ht i₀.1)) q₀ ∧ setSphereClass (buildingClass δ (rest hm ht i.1 (ne_sphereIdx hm i))) q₀ = setSphereClass (buildingClass δ (rest hm ht i₀.1 (ne_sphereIdx hm i₀))) q₀

/-- For the other indices the two values are not both near those of `i₀`. -/
theorem exists_nhds_other {X B ι : Type*} [TopologicalSpace X] [TopologicalSpace B] [T2Space B] [Finite ι] {x : X} {c₀ c₁ : ι → X → B} {N₀ N₁ : ι → B} (h₀ : ∀ i, Tendsto (c₀ i) (𝓝 x) (𝓝 (N₀ i))) (h₁ : ∀ i, Tendsto (c₁ i) (𝓝 x) (𝓝 (N₁ i))) (i₀ : ι) :
    ∃ K₀ ∈ 𝓝 (N₀ i₀), ∃ K₁ ∈ 𝓝 (N₁ i₀), ∀ᶠ y in 𝓝 x, ∀ i, c₀ i y ∈ K₀ → c₁ i y ∈ K₁ → N₀ i = N₀ i₀ ∧ N₁ i = N₁ i₀ := by
  have key : ∀ i, ∃ K₀ ∈ 𝓝 (N₀ i₀), ∃ K₁ ∈ 𝓝 (N₁ i₀), ∀ᶠ y in 𝓝 x, c₀ i y ∈ K₀ → c₁ i y ∈ K₁ → N₀ i = N₀ i₀ ∧ N₁ i = N₁ i₀ := fun i => by
    by_cases h0 : N₀ i = N₀ i₀
    · by_cases h1 : N₁ i = N₁ i₀
      · exact ⟨univ, univ_mem, univ, univ_mem, Eventually.of_forall fun _ _ _ => ⟨h0, h1⟩⟩
      · obtain ⟨U, U', u1, u2, u3, u4, u5⟩ := t2_separation h1
        exact ⟨univ, univ_mem, U', u2.mem_nhds u4, ((h₁ i).eventually_mem (u1.mem_nhds u3)).mono fun y hy _ h2 => (disjoint_left.1 u5 hy h2).elim⟩
    · obtain ⟨U, U', u1, u2, u3, u4, u5⟩ := t2_separation h0
      exact ⟨U', u2.mem_nhds u4, univ, univ_mem, ((h₀ i).eventually_mem (u1.mem_nhds u3)).mono fun y hy h2 _ => (disjoint_left.1 u5 hy h2).elim⟩
  choose K₀ hK₀ K₁ hK₁ hK using key
  exact ⟨⋂ i, K₀ i, iInter_mem.2 hK₀, ⋂ i, K₁ i, iInter_mem.2 hK₁, (eventually_all.2 hK).mono fun y hy i h0 h1 => hy i (mem_iInter.1 h0 i) (mem_iInter.1 h1 i)⟩

/-- The number of the pairs of a family with given properties, as a number of indices. -/
theorem countP_family {ι B : Type*} [Fintype ι] (s : Finset ι) (c₀ c₁ : ι → B) (K K' : Set B) (h : ∀ i, c₀ i ∈ K → c₁ i ∈ K' → i ∈ s) :
    @Multiset.countP _ (fun p : B × B => p.1 ∈ K ∧ p.2 ∈ K') (fun _ => Classical.propDecidable _) (Finset.univ.val.map fun i => (c₀ i, c₁ i)) = @Finset.card _ (@Finset.filter _ (fun i => c₀ i ∈ K ∧ c₁ i ∈ K') (fun _ => Classical.propDecidable _) s) := by
  refine (countIn_map Finset.univ.val (fun i => (c₀ i, c₁ i)) (K ×ˢ K')).trans ?_
  rw [Multiset.countP_eq_card_filter, ← Finset.filter_val]
  refine congrArg (fun s : Finset ι => s.card) (Finset.ext fun i => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_prod]
  exact ⟨fun h1 => ⟨h i h1.1 h1.2, h1⟩, fun h1 => h1.2⟩

section Near

variable (q₀ : Q) {α : Building H 3 (δ.δ 0).δ} (hm : α.IsMarked) (ht : α.data.top = 0) {x : R.S.A.X.PObj.Level 1} (f : ∀ i (hi : i ≠ sphereIdx hm), UnionCuts R (isSplit_comp hm ht i hi) x)

/-- The class of the building over the image under a cut map. -/
def cutCls (b : Fin 2) (i : {i // i ∈ α.nonSpheres}) (y : R.S.A.Obj) : BldSpace δ := R.g ((f i.1 (ne_sphereIdx hm i)).cutAt b y)

theorem tendsto_cutCls_zero (i : {i // i ∈ α.nonSpheres}) : Tendsto (fun y => setSphereClass (cutCls hm ht f 0 i y) q₀) (𝓝 (R.S.A.X.PObj.levelVal 1 x)) (@nhds (BldSpace δ) _ (setSphereClass (buildingClass δ (comp hm ht i.1)) q₀)) := by
  have h1 := (f i.1 (ne_sphereIdx hm i)).tendsto_normal q₀ 0 (by rw [(f i.1 (ne_sphereIdx hm i)).g_xb_zero]; exact mem_markedSet.2 (comp_isMarked hm ht i.1))
  rwa [(f i.1 (ne_sphereIdx hm i)).g_xb_zero] at h1

theorem tendsto_cutCls_one (i : {i // i ∈ α.nonSpheres}) : Tendsto (fun y => setSphereClass (cutCls hm ht f 1 i y) q₀) (𝓝 (R.S.A.X.PObj.levelVal 1 x)) (@nhds (BldSpace δ) _ (setSphereClass (buildingClass δ (rest hm ht i.1 (ne_sphereIdx hm i))) q₀)) := by
  have h1 := (f i.1 (ne_sphereIdx hm i)).tendsto_normal q₀ 1 (by rw [(f i.1 (ne_sphereIdx hm i)).g_xb_one]; exact mem_markedSet.2 (rest_isMarked hm ht i.1 (ne_sphereIdx hm i)))
  rwa [(f i.1 (ne_sphereIdx hm i)).g_xb_one] at h1

variable (hf : ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → γ.partPairs = Finset.univ.val.map fun i => (cutCls hm ht f 0 i y, cutCls hm ht f 1 i y))

include hs hz hf in
/-- **The number of the pairs near an object.** -/
theorem exists_nhds_count (i₀ : {i // i ∈ α.nonSpheres}) :
    ∃ G : Set R.S.A.Obj, IsOpen G ∧ R.S.A.X.PObj.levelVal 1 x ∈ G ∧ (∀ i : {i // i ∈ α.nonSpheres}, G ⊆ (f i.1 (ne_sphereIdx hm i)).O) ∧ (∀ y ∈ G, ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → ∀ i, (cutCls hm ht f 0 i y, cutCls hm ht f 1 i y) ∈ γ.partPairs) ∧
      ∃ K₀ ∈ @nhds (BldSpace δ) _ (setSphereClass (buildingClass δ (comp hm ht i₀.1)) q₀), ∃ K₁ ∈ @nhds (BldSpace δ) _ (setSphereClass (buildingClass δ (rest hm ht i₀.1 (ne_sphereIdx hm i₀))) q₀), ∀ V, ∀ K ⊆ K₀, ∀ K' ⊆ K₁,
        ∀ y ∈ G, ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → γ.data.top = 0 → γ.cls = α.cls → IsSolutionFor 𝒰 Λ γ →
          countIn (pairMap 𝒰 Λ α.cls q₀) (V ×ˢ K ×ˢ K') (R.g y) = setCount (sameIdx q₀ hm ht i₀) (fun i => cutSet (f i.1 (ne_sphereIdx hm i)) q₀ V K K') y := by
  have := bldSpace_t2 (δ := δ)
  obtain ⟨K₀, hK₀, K₁, hK₁, hK⟩ := exists_nhds_other (tendsto_cutCls_zero q₀ hm ht f) (tendsto_cutCls_one q₀ hm ht f) i₀
  have hO : ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∀ i : {i // i ∈ α.nonSpheres}, y ∈ (f i.1 (ne_sphereIdx hm i)).O := eventually_all.2 fun i => (f i.1 (ne_sphereIdx hm i)).isOpen_O.mem_nhds (f i.1 (ne_sphereIdx hm i)).mem
  obtain ⟨G, hG, hGo, hxG⟩ := _root_.mem_nhds_iff.1 (hf.and (hO.and hK))
  refine ⟨G, hGo, hxG, fun i y hy => (hG hy).2.1 i, fun y hy γ hγ i => (congrArg (_ ∈ ·) ((hG hy).1 γ hγ)).mpr (Multiset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩), K₀, hK₀, K₁, hK₁, fun V K hK K' hK' y hy γ hγ htγ hc hsol => ?_⟩
  obtain ⟨g1, -, g3⟩ := hG hy
  have hI : (R.g y : BldSpace δ) ∈ interiorSet 𝒰 Λ α.cls := ⟨γ, hγ, htγ, hc, hsol⟩
  have hfix := interiorSet_subset_fixSet hs hz _ hI
  rw [countIn_pairMap_prod q₀ hI]
  have e1 : classPairs (R.g y) = Finset.univ.val.map fun i => (cutCls hm ht f 0 i y, cutCls hm ht f 1 i y) := by
    rw [hγ]; exact (classPairs_buildingClass γ).trans (g1 γ hγ)
  unfold setCount
  split_ifs with hV
  · unfold pairNum
    rw [e1]
    refine (countP_family (sameIdx q₀ hm ht i₀) (fun i => cutCls hm ht f 0 i y) (fun i => cutCls hm ht f 1 i y) {z | setSphereClass z q₀ ∈ K} {z | setSphereClass z q₀ ∈ K'} fun i h0 h1 => ?_).trans ?_
    · classical exact Finset.mem_filter.2 ⟨Finset.mem_attach _ _, g3 i (hK h0) (hK' h1)⟩
    · refine congrArg (fun s : Finset {i // i ∈ α.nonSpheres} => s.card) (Finset.ext fun i => ?_)
      refine (@Finset.mem_filter _ _ (_) _ _).trans (Iff.trans ?_ (@Finset.mem_filter _ _ (_) _ _).symm)
      exact and_congr_right fun _ => ⟨fun h1 => ⟨(mem_fixSet_iff_markValue q₀ hfix V).2 hV, h1.1, h1.2⟩, fun h1 => ⟨h1.2.1, h1.2.2⟩⟩
  · refine (Finset.card_eq_zero.2 ((@Finset.filter_eq_empty_iff _ _ (_) _).2 fun i _ h1 => hV ((mem_fixSet_iff_markValue q₀ hfix V).1 h1.1))).symm

end Near

end SFT
