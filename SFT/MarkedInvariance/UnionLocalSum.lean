import SFT.MarkedInvariance.ComponentTerm

/-!
# The local union formula

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

Let `α = b ⊔ c` be a solution with one floor and the value `q` of the constant sphere, and `b_{i₀}` a component of `b`.

* `eventually_layer_subset`: the solutions with a pair near that of `i₀` are near `α`.
* `card_same`: the number of the components with the same pair as `i₀`, times `1/#Aut` of the union and of the sphere, is the product of the numbers `1/#Aut` of the two parts.
* **`eventually_union_local`**: for small Borel sets `V`, `V'` near `q` and `K`, `K'` near the normal forms of `b_{i₀} ⊔ c`, `(b ∖ b_{i₀}) ⊔ c`
  `κ(V') ∫ n_{V,K,K'} dμ_α^w = ± ∑_S ± μ_a^{w|S}(V', K) μ_{b'}^{w|Sᶜ}(V, K')`,
  where `n_{V,K,K'}(z)` is the number of the components `z_i` of `z` with `q(z) ∈ V` and the two parts in `K`, `K'`.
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

variable {α : Building H 3 (δ.δ 0).δ} (hm : α.IsMarked) (ht : α.data.top = 0) (hα : IsSolutionFor 𝒰 Λ α) {q : Q} (hq : α.HasMarkValue q)

/-! ## 1. The sets of the solutions with many pairs -/

/-- The solutions with more than `r` pairs in the sets of `t`. -/
def layer (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (a : BClass H) (q₀ : Q) (t : Set Q × Set Q × Set (BldSpace δ) × Set (BldSpace δ)) (r : ℕ) : Set (BldSpace δ) := {z | r < countIn (pairMap 𝒰 Λ a q₀) (t.1 ×ˢ t.2.2.1 ×ˢ t.2.2.2) z}

include h hn hR hs hz in
theorem measurableSet_layer (a : BClass H) (q₀ : Q) {t : Set Q × Set Q × Set (BldSpace δ) × Set (BldSpace δ)} (hb : BorelSets t) (r : ℕ) : MeasurableSet[borel (BldSpace δ)] (layer 𝒰 Λ a q₀ t r) := by
  let _ : MeasurableSpace (BldSpace δ) := borel _
  let _ : MeasurableSpace Q := borel _
  exact measurable_countIn_pairMap hn hR hs hz h q₀ a (hb.1.prod (hb.2.2.1.prod hb.2.2.2)) measurableSet_Ioi

theorem pairNum_mono {q₀ : Q} {K K₁ K' K₁' : Set (BldSpace δ)} (hK : K ⊆ K₁) (hK' : K' ⊆ K₁') {z : BldSpace δ} (h : pairNum q₀ K K' z ≠ 0) : pairNum q₀ K₁ K₁' z ≠ 0 := by
  obtain ⟨p, hp, h1, h2⟩ := (@Multiset.countP_pos _ _ (fun _ => Classical.propDecidable _) _).1 (Nat.pos_of_ne_zero h)
  exact (Nat.pos_iff_ne_zero.1 ((@Multiset.countP_pos _ _ (fun _ => Classical.propDecidable _) _).2 ⟨p, hp, hK h1, hK' h2⟩))

include h hn hR hs hz hP hα hq in
/-- **The solutions with a pair near that of `i` are near `α`.** -/
theorem eventually_layer_subset (hC : CutsOnto R 𝒰 Λ 𝔉.orbPar) (hok : α.cls.EndsOK 𝔉.orbPar) (q₀ : Q) (i : α.dom.PieceIdx) (hi : i ≠ sphereIdx hm) {F : Set (BldSpace δ)} (hF : F ∈ @nhds (BldSpace δ) _ (buildingClass δ α)) :
    ∀ᶠ t in smallL q (setSphereClass (buildingClass δ (comp hm ht i)) q₀ : BldSpace δ) (setSphereClass (buildingClass δ (rest hm ht i hi)) q₀ : BldSpace δ), ∀ r, layer 𝒰 Λ α.cls q₀ t r ⊆ F := by
  obtain ⟨A, hA, K₀, hK₀, K₁, hK₁, h1⟩ := exists_nhds_pairNum hn hR h hs hz hP hC hok q₀ hm ht hα hq i hi hF
  refine (eventually_smallL (B := BldSpace δ) (Φ := fun V V' K K' => ∀ r, layer 𝒰 Λ α.cls q₀ (V, V', K, K') r ⊆ F)).2 ⟨A, hA, K₀, hK₀, K₁, hK₁, fun V hV V' _ K hK K' hK' r z hzr => ?_⟩
  have hI : z ∈ interiorSet 𝒰 Λ α.cls := by
    by_contra hI
    have h2 : r < countIn (pairMap 𝒰 Λ α.cls q₀) (V ×ˢ K ×ˢ K') z := hzr
    unfold countIn at h2
    rw [pairMap_of_notMem q₀ hI] at h2
    exact Nat.not_lt_zero _ h2
  have h2 : r < countIn (pairMap 𝒰 Λ α.cls q₀) (V ×ˢ K ×ˢ K') z := hzr
  rw [countIn_pairMap_prod q₀ hI] at h2
  split_ifs at h2 with h3
  · obtain ⟨γ, rfl, gt, -, g⟩ := hI
    exact h1 γ gt g (hV h3) (pairNum_mono hK hK' (Nat.pos_iff_ne_zero.1 ((Nat.zero_le r).trans_lt h2)))
  · exact absurd h2 (Nat.not_lt_zero _)

/-! ## 2. The components with the same pair -/

include hs hz hP hα hq in
/-- The components in `sameIdx` have the same parts as `i₀`, not only the same normal forms. -/
theorem same_parts (q₀ : Q) (i₀ i : {i // i ∈ α.nonSpheres}) (hi : i ∈ sameIdx q₀ hm ht i₀) :
    (buildingClass δ (comp hm ht i.1) : BldSpace δ) = buildingClass δ (comp hm ht i₀.1) ∧ (buildingClass δ (rest hm ht i.1 (ne_sphereIdx hm i)) : BldSpace δ) = buildingClass δ (rest hm ht i₀.1 (ne_sphereIdx hm i₀)) := by
  classical
  obtain ⟨-, h0, h1⟩ := Finset.mem_filter.1 hi
  obtain ⟨s0, s1, sv⟩ := parts_solution hs hz hP hm ht hα i.1 (ne_sphereIdx hm i)
  obtain ⟨s0', s1', sv'⟩ := parts_solution hs hz hP hm ht hα i₀.1 (ne_sphereIdx hm i₀)
  have key : ∀ {γ γ' : Building H 3 (δ.δ 0).δ}, IsSolutionFor 𝒰 Λ γ → IsSolutionFor 𝒰 Λ γ' → γ.HasMarkValue q → γ'.HasMarkValue q → (setSphereClass (buildingClass δ γ) q₀ : BldSpace δ) = setSphereClass (buildingClass δ γ') q₀ → (buildingClass δ γ : BldSpace δ) = buildingClass δ γ' := fun {γ γ'} g g' v v' e => by
    have e1 := setSphereClass_self (mem_markedSet.1 (hs g.1)) (hz γ g) v
    have e2 := setSphereClass_self (mem_markedSet.1 (hs g'.1)) (hz γ' g') v'
    exact e1.symm.trans ((setSphereClass_setSphereClass _ q₀ q).symm.trans ((congrArg (fun z : BldSpace δ => setSphereClass z q) e).trans ((setSphereClass_setSphereClass _ q₀ q).trans e2)))
  exact ⟨key s0 s0' (sv q hq).1 (sv' q hq).1 h0, key s1 s1' (sv q hq).2 (sv' q hq).2 h1⟩

include hs hz hP hα hq in
/-- **The number of the components with the same pair**, times `1/#Aut`. -/
theorem card_same (q₀ : Q) (i₀ : {i // i ∈ α.nonSpheres}) :
    ((sameIdx q₀ hm ht i₀).card : ℚ) * wt α * wt (Building.sph hm ht) = wt (comp hm ht i₀.1) * wt (rest hm ht i₀.1 (ne_sphereIdx hm i₀)) := by
  classical
  rw [← card_pairs_mul_wt hm ht (hz α hα) (ne_sphereIdx hm i₀)]
  congr 3
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr ⟨fun i => ⟨i.1.1, ne_sphereIdx hm i.1, same_parts hs hz hP hm ht hα hq q₀ i₀ i.1 i.2⟩, fun j => ⟨⟨j.1, (mem_nonSpheres_iff hm).2 j.2.choose⟩, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨hj, e0, e1⟩ := j.2
  exact Finset.mem_filter.2 ⟨Finset.mem_attach _ _, congrArg (fun z : BldSpace δ => setSphereClass z q₀) e0, congrArg (fun z : BldSpace δ => setSphereClass z q₀) e1⟩

include hs hα in
theorem card_same_le (q₀ : Q) (i₀ : {i // i ∈ α.nonSpheres}) : (sameIdx q₀ hm ht i₀).card ≤ α.cls.partsOff := by
  classical
  have h1 := card_pairMap hs q₀ (z := buildingClass δ α) ⟨α, rfl, ht, rfl, hα⟩
  rw [pairMap_of_mem q₀ ⟨α, rfl, ht, rfl, hα⟩, Multiset.card_map, classPairs_buildingClass, partPairs, Multiset.card_map] at h1
  rw [← h1]
  exact (Finset.card_filter_le _ _).trans Finset.card_attach.le

/-! ## 3. The formula -/

include h hs hz hP e hk hN hα hq in
set_option maxHeartbeats 6400000 in
-- the types of the structures are large
/-- **The local union formula**, if the degree of the word is the sum of the dimensions at the parts. -/
theorem eventually_union_local_of_deg {q₀ : Q} (hG : UnionGermFormula (Λ := Λ) hN 𝒪 hρ Θ β hΘ hβ η hη q₀) (hC : CutsOnto R 𝒰 Λ 𝔉.orbPar) (hok : α.cls.EndsOK 𝔉.orbPar) (i₀ : {i // i ∈ α.nonSpheres}) (w : List τ) {p p' : ℕ} (hpp : p' + p = wordDeg d w)
    (hd0 : HasInd R (comp hm ht i₀.1) ((k + p : ℕ) + 1)) (hd1 : HasInd R (rest hm ht i₀.1 (ne_sphereIdx hm i₀)) ((k + p' : ℕ) + 1)) {N : ℕ} (hNc : α.cls.partsOff ≤ N) :
    ∀ᶠ t in smallL q (setSphereClass (buildingClass δ (comp hm ht i₀.1)) q₀ : BldSpace δ) (setSphereClass (buildingClass δ (rest hm ht i₀.1 (ne_sphereIdx hm i₀))) q₀ : BldSpace δ), BorelSets t →
      kappaSet h 𝒪 hρ Θ β hΘ hβ η hη t.2.1 * ∑ r ∈ Finset.range N, blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη α.cls w (layer 𝒰 Λ α.cls q₀ t r) =
        blockSplitSum h hN 𝒪 hρ Θ β hΘ hβ η hη q₀ (comp hm ht i₀.1).cls (rest hm ht i₀.1 (ne_sphereIdx hm i₀)).cls α.cls w t := by
  obtain ⟨x, hx⟩ := h.exists_level_obj hn hR hα
  have hxs := (h.exists_level hR (isTameFredholm_rep hn hR).1 hα hx).choose_spec.2.1
  obtain ⟨f, hf⟩ := exists_componentCuts hxs hx hm ht
  -- the dimensions at the parts of the components with the same pair
  have hpos : 0 < k + wordDeg d w := by omega
  have key : ∀ i ∈ sameIdx q₀ hm ht i₀, (comp hm ht i.1).cls = (comp hm ht i₀.1).cls ∧ (rest hm ht i.1 (ne_sphereIdx hm i)).cls = (rest hm ht i₀.1 (ne_sphereIdx hm i₀)).cls ∧ wt (comp hm ht i.1) = wt (comp hm ht i₀.1) ∧ wt (rest hm ht i.1 (ne_sphereIdx hm i)) = wt (rest hm ht i₀.1 (ne_sphereIdx hm i₀)) ∧
      R.S.A.X.PObj.levelVal 1 ((f i.1 (ne_sphereIdx hm i)).xb 0) ∈ indexClassPart R 𝒰 (comp hm ht i.1).cls (k + p : ℕ) ∧ R.S.A.X.PObj.levelVal 1 ((f i.1 (ne_sphereIdx hm i)).xb 1) ∈ indexClassPart R 𝒰 (rest hm ht i.1 (ne_sphereIdx hm i)).cls (k + p' : ℕ) := fun i hi => by
    obtain ⟨e0, e1⟩ := same_parts hs hz hP hm ht hα hq q₀ i₀ i hi
    obtain ⟨g0⟩ := buildingClass_eq.1 e0
    obtain ⟨g1⟩ := buildingClass_eq.1 e1
    obtain ⟨s0, s1, -⟩ := parts_solution hs hz hP hm ht hα i.1 (ne_sphereIdx hm i)
    exact ⟨cls_eq_of_iso g0.symm, cls_eq_of_iso g1.symm, wt_congr g0, wt_congr g1, h.mem_indexClassPart_of_solution hn hR s0 (hd0.congr ⟨g0.symm⟩) (f i.1 (ne_sphereIdx hm i)).g_xb_zero, h.mem_indexClassPart_of_solution hn hR s1 (hd1.congr ⟨g1.symm⟩) (f i.1 (ne_sphereIdx hm i)).g_xb_one⟩
  have hi₀ : i₀ ∈ sameIdx q₀ hm ht i₀ := by classical exact Finset.mem_filter.2 ⟨Finset.mem_attach _ _, rfl, rfl⟩
  have hxi := ((f i₀.1 (ne_sphereIdx hm i₀)).mem_indexClassPart h hP hn hR hα hx hz e hpp (key i₀ hi₀).2.2.2.2.1 (key i₀ hi₀).2.2.2.2.2).1
  -- the structure at `x`
  obtain ⟨G, hGo, hxG, hGO, hGp, K₀, hK₀, K₁, hK₁, hcount⟩ := exists_nhds_count hs hz q₀ hm ht f hf i₀
  obtain ⟨C, c1, c2, c3, c4, c5⟩ := h.exists_struct 𝒪 hρ Θ β hΘ hβ η hη (wordDeg d w) hpos hα hok hx hxi (inter_mem (hGo.mem_nhds hxG) (eventually_top ht hx))
  obtain ⟨F, hF, c6⟩ := c5 w rfl univ univ_mem
  have e1 := eventually_layer_subset (hn := hn) (hR := hR) h hs hz hP hm ht hα hq hC hok q₀ i₀.1 (ne_sphereIdx hm i₀) hF
  have e2 : ∀ i ∈ sameIdx q₀ hm ht i₀, ∀ᶠ t in smallL q (setSphereClass (buildingClass δ (comp hm ht i₀.1)) q₀ : BldSpace δ) (setSphereClass (buildingClass δ (rest hm ht i₀.1 (ne_sphereIdx hm i₀))) q₀ : BldSpace δ), BorelSets t →
      kappaSet h 𝒪 hρ Θ β hΘ hβ η hη t.2.1 * ((wt (comp hm ht i₀.1) : ℝ) * wt (rest hm ht i₀.1 (ne_sphereIdx hm i₀)) * localInteg C ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ (cutSet (f i.1 (ne_sphereIdx hm i)) q₀ t.1 t.2.2.1 t.2.2.2)) =
        (wt (Building.sph hm ht) : ℝ) * blockSplitSum h hN 𝒪 hρ Θ β hΘ hβ η hη q₀ (comp hm ht i₀.1).cls (rest hm ht i₀.1 (ne_sphereIdx hm i₀)).cls α.cls w t := fun i hi => by
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key i hi
    obtain ⟨l1, l2⟩ := same_parts hs hz hP hm ht hα hq q₀ i₀ i hi
    have h1 := eventually_component h hs hz hP e hk hN 𝒪 hρ Θ β hΘ hβ η hη hm ht hα hq i.1 (ne_sphereIdx hm i) hG hC hok hxs hx (f i.1 (ne_sphereIdx hm i)) w hpp C c1 c2 c4 (fun y hy => (c3 hy).2) (fun y hy γ hγ => hGp y (c3 hy).1 γ hγ i) k5 k6
    rwa [k1, k2, k3, k4, l1, l2] at h1
  have e3 := (eventually_smallL (B := BldSpace δ) (Φ := fun (_ _ : Set Q) K K' => K ⊆ K₀ ∧ K' ⊆ K₁)).2 ⟨(univ : Set Q), (univ_mem : univ ∈ 𝓝 q), K₀, hK₀, K₁, hK₁, fun V _ V' _ K hK K' hK' => ⟨hK, hK'⟩⟩
  filter_upwards [e1, (Filter.eventually_all_finset _).2 e2, e3] with t t1 t2 t3 hb
  let I := sameIdx q₀ hm ht i₀
  let σ : Set R.S.A.Obj → ℝ := localInteg C ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩
  let D : {i // i ∈ α.nonSpheres} → Set R.S.A.Obj := fun i => G ∩ cutSet (f i.1 (ne_sphereIdx hm i)) q₀ t.1 t.2.2.1 t.2.2.2
  have hD : ∀ i ∈ I, σ (D i) = σ (cutSet (f i.1 (ne_sphereIdx hm i)) q₀ t.1 t.2.2.1 t.2.2.2) := fun i _ => localInteg_congr C _ hpos fun y hy => ⟨fun h1 => h1.2, fun h1 => ⟨(c3 hy).1, h1⟩⟩
  -- the sum over the components is a sum over the layers
  have s1 : ∑ i ∈ I, σ (D i) = ∑ r ∈ Finset.range N, σ {y | r < setCount I D y} :=
    @sum_eq_sum_layers _ _ (borel R.S.A.Obj) σ (fun V W hV hW hd => localInteg_union C _ hpos c2 hV hW hd) I D (fun i _ => measurableSet_cutSet _ hGo (hGO i) q₀ hb.1 hb.2.2.1 hb.2.2.2) N ((card_same_le hs hm ht hα q₀ i₀).trans hNc)
  have s2 : ∀ r, blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη α.cls w (layer 𝒰 Λ α.cls q₀ t r) = (wt α : ℝ) * σ {y | r < setCount I D y} := fun r => by
    refine (c6 _ (t1 r) (measurableSet_layer (hn := hn) (hR := hR) h hs hz α.cls q₀ hb r)).trans (congrArg ((wt α : ℝ) * ·) (localInteg_congr_points C _ hpos fun j y hy => ?_))
    obtain ⟨γ, g1, g2, g3⟩ := exists_solution_of_sheet hn hR C hy
    obtain ⟨hyG, hyt⟩ := c3 (C.subset_U j hy)
    have h1 := hcount t.1 t.2.2.1 t3.1 t.2.2.2 t3.2 y hyG γ g1 (hyt γ g1) g2 g3
    have h2 : setCount I D y = setCount I (fun i => cutSet (f i.1 (ne_sphereIdx hm i)) q₀ t.1 t.2.2.1 t.2.2.2) y := by
      unfold setCount
      refine congrArg (fun s : Finset {i // i ∈ α.nonSpheres} => s.card) (Finset.ext fun i => ?_)
      refine (@Finset.mem_filter _ _ (_) _ _).trans (Iff.trans ?_ (@Finset.mem_filter _ _ (_) _ _).symm)
      exact and_congr_right fun _ => ⟨fun h1 => h1.2, fun h1 => ⟨hyG, h1⟩⟩
    change (y ∈ univ ∧ r < countIn _ _ _) ↔ r < setCount I D y
    rw [h1, h2]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  rw [Finset.sum_congr rfl fun r _ => s2 r, ← Finset.mul_sum, ← s1, Finset.sum_congr rfl hD]
  have s3 : kappaSet h 𝒪 hρ Θ β hΘ hβ η hη t.2.1 * ((wt (comp hm ht i₀.1) : ℝ) * wt (rest hm ht i₀.1 (ne_sphereIdx hm i₀)) * ∑ i ∈ I, σ (cutSet (f i.1 (ne_sphereIdx hm i)) q₀ t.1 t.2.2.1 t.2.2.2)) = (I.card : ℝ) * ((wt (Building.sph hm ht) : ℝ) * blockSplitSum h hN 𝒪 hρ Θ β hΘ hβ η hη q₀ (comp hm ht i₀.1).cls (rest hm ht i₀.1 (ne_sphereIdx hm i₀)).cls α.cls w t) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl fun i hi => t2 i hi hb, Finset.sum_const, nsmul_eq_mul]
  have s4 : (I.card : ℝ) * wt α * wt (Building.sph hm ht) = wt (comp hm ht i₀.1) * wt (rest hm ht i₀.1 (ne_sphereIdx hm i₀)) := by exact_mod_cast card_same hs hz hP hm ht hα hq q₀ i₀
  have s5 : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hi₀)
  have s6 : (wt (Building.sph hm ht) : ℝ) ≠ 0 := by exact_mod_cast (wt_pos le_rfl (δ.δ 0).pos (δ.δ 0).lt (Building.sph hm ht)).ne'
  refine mul_left_cancel₀ (mul_ne_zero s5 s6) ?_
  rw [← s4] at s3
  linear_combination s3

include h hs hz hP e hk hN hα hq in
set_option maxHeartbeats 1600000 in
-- the types of the structures are large
/-- **The local union formula.** -/
theorem eventually_union_local {q₀ : Q} (hco : HasSphereCoords R 𝒰 Λ e) (hG : UnionGermFormula (Λ := Λ) hN 𝒪 hρ Θ β hΘ hβ η hη q₀) (hC : CutsOnto R 𝒰 Λ 𝔉.orbPar) (hok : α.cls.EndsOK 𝔉.orbPar) (i₀ : {i // i ∈ α.nonSpheres}) (w : List τ) {N : ℕ} (hNc : α.cls.partsOff ≤ N) :
    ∀ᶠ t in smallL q (setSphereClass (buildingClass δ (comp hm ht i₀.1)) q₀ : BldSpace δ) (setSphereClass (buildingClass δ (rest hm ht i₀.1 (ne_sphereIdx hm i₀))) q₀ : BldSpace δ), BorelSets t →
      kappaSet h 𝒪 hρ Θ β hΘ hβ η hη t.2.1 * ∑ r ∈ Finset.range N, blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη α.cls w (layer 𝒰 Λ α.cls q₀ t r) =
        blockSplitSum h hN 𝒪 hρ Θ β hΘ hβ η hη q₀ (comp hm ht i₀.1).cls (rest hm ht i₀.1 (ne_sphereIdx hm i₀)).cls α.cls w t := by
  have hi := ne_sphereIdx hm i₀
  have hW := isSplit_comp hm ht i₀.1 hi
  obtain ⟨s0, s1, sv⟩ := parts_solution hs hz hP hm ht hα i₀.1 hi
  obtain ⟨ok0, ok1⟩ := hW.endsOK ht hok
  -- the dimensions at the parts
  have dim : ∀ γ : Building H 3 (δ.δ 0).δ, γ.data.top = 0 → IsSolutionFor 𝒰 Λ γ → γ.HasMarkValue q → γ.cls.EndsOK 𝔉.orbPar → ∃ p : ℕ, HasInd R γ ((k + p : ℕ) + 1) := fun γ gt g gq gok => by
    obtain ⟨m, hm'⟩ := h.exists_dim hn hR g
    obtain ⟨y, hy⟩ := h.exists_level_obj hn hR g
    obtain ⟨K⟩ := hco γ g gt q q q gq (mem_chart_source E q) y (h.exists_level hR (isTameFredholm_rep hn hR).1 g hy).choose_spec.2.1 hy
    have h1 := h.le_dim hn hR K ⟨γ, hy, gt, g⟩ (𝒪.isOr γ.cls m gok.1 gok.2) (h.mem_indexClassPart_of_solution hn hR g hm' hy)
    exact ⟨m - k, by rwa [Nat.add_sub_cancel' h1]⟩
  obtain ⟨p, hp⟩ := dim _ (Nat.sub_self _) s0 (sv q hq).1 ok0
  obtain ⟨p', hp'⟩ := dim _ (Nat.sub_self _) s1 (sv q hq).2 ok1
  by_cases hpp : p' + p = wordDeg d w
  · exact eventually_union_local_of_deg h hs hz hP e hk hN 𝒪 hρ Θ β hΘ hβ η hη hm ht hα hq hG hC hok i₀ w hpp hp hp' hNc
  -- both sides are zero
  obtain ⟨x, hx⟩ := h.exists_level_obj hn hR hα
  obtain ⟨y₀, hy₀⟩ := h.exists_level_obj hn hR s0
  obtain ⟨y₁, hy₁⟩ := h.exists_level_obj hn hR s1
  have hxi : R.S.A.X.PObj.levelVal 1 x ∉ indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ) := fun h1 => by
    obtain ⟨m, hm'⟩ := h.exists_dim hn hR hα
    have h2 := h.dim_eq_of_mem hn hR hα hm' hx h1
    have h3 := hasInd_sphere (R := R) hn hR (γ := Building.part (hW.isPart_inter ht)) ((BuildingData.inv_restrict (hW.isPart_inter ht) le_rfl (δ.δ 0).pos).trans (by rw [hW.inter]; exact slab_sphereIdx hm ht)) (hz _ (hP.inter ht hW hα)) e
    have h4 := hW.hasInd_add hn hR ht hm' hp hp' h3
    omega
  obtain ⟨F, hF, h1⟩ := h.exists_blockMeasure_eq_zero 𝒪 hρ Θ β hΘ hβ η hη w hα hx hxi
  have e1 := eventually_layer_subset (hn := hn) (hR := hR) h hs hz hP hm ht hα hq hC hok q₀ i₀.1 hi hF
  have e2 : ∀ S : Finset (Fin w.length), _ := fun S => eventually_term_eq_zero h hs hz hP 𝒪 hρ Θ β hΘ hβ η hη hm ht hα hq i₀.1 hi q₀ hy₀ hy₁ (Weyl.restrictWord w S) (Weyl.restrictWord w Sᶜ) fun h2 => by
    have h3 := h.dim_eq_of_mem hn hR s0 hp hy₀ h2.1
    have h4 := h.dim_eq_of_mem hn hR s1 hp' hy₁ h2.2
    have h5 := wordDeg_restrictWord_add d w S
    omega
  filter_upwards [e1, eventually_all.2 e2] with t t1 t2 _
  rw [Finset.sum_eq_zero fun r _ => h1 _ (t1 r), mul_zero]
  unfold blockSplitSum
  rw [Finset.sum_eq_zero fun S _ => by rw [t2 S, mul_zero], mul_zero]

end SFT
