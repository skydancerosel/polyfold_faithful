import SFT.Building.MapSpaceShift
import SFT.Building.BuildingTower

/-!
# The choices for the space of maps exist

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.1.

* **`exists_buildingDisks`**: every building has a system of disjoint discs, in given neighbourhoods of the points.
* `exists_baseLoops`, `exists_baseLoops_compact`: base parametrizations of the periodic orbits, for every embedding of `Q`, and
  an embedding for closed `Q`.
* **`exists_anchors`**, `exists_anchors_off`: anchor sets which are invariant under the automorphisms, in components which are not trivial cylinders;
  `anchorRetr_comm`: the automorphisms then act on the slice.
* **`exists_mapSpace_ellipsoid`**: an example with all these objects: a building of height two over the ellipsoid `S³` with an
  irrational parameter, with one interface pair.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)}

/-! ## 1. Discs -/

/-- **Every building has a system of disjoint discs** at its punctures and nodal points, in given neighbourhoods. -/
theorem exists_buildingDisks {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀)
    {U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S} (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ 𝔅 : BuildingDisks B, ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (𝔅.chart z).symm '' closedBall 0 1 ⊆ U z := by
  classical
  have hfin : (B.neg ∪ B.pos ∪ (NodedSurface.sigma Y).nodalPts ∪ B.mark).Finite :=
    ((hB.finite_neg.union hB.finite_pos).union (NodedSurface.sigma Y).finite_nodalPts).union hB.finite_mark
  obtain ⟨V, hV, hVd⟩ := hfin.t2_separation
  have hW : ∀ x, U x ∩ V x ∈ 𝓝 x := fun x => inter_mem (hU x) ((hV x).2.mem_nhds (hV x).1)
  have hfr : ∀ z ∈ B.neg ∪ B.pos, z ∉ (NodedSurface.sigma Y).nodalPts ∧ z ∉ B.mark := fun z hz =>
    ⟨fun h => Set.disjoint_left.1 hB.free_nodal (hz.elim (fun h => Or.inl (Or.inl h)) Or.inr) h,
      fun h => hz.elim (fun h' => Set.disjoint_left.1 hB.neg_mark h' h) fun h' => Set.disjoint_left.1 hB.mark_pos h h'⟩
  have hnm : ∀ z ∈ (NodedSurface.sigma Y).nodalPts, z ∉ B.mark := fun z hz h =>
    Set.disjoint_left.1 hB.free_nodal (Or.inl (Or.inr h)) hz
  have hmark : ∀ z, z ∈ B.neg ∪ B.pos ∪ (NodedSurface.sigma Y).nodalPts → z ∉ B.mark → Disjoint (V z) B.mark := fun z hz hz' =>
    Set.disjoint_left.2 fun y hy hy' => Set.disjoint_left.1 (hVd (Or.inl hz) (Or.inr hy') fun h => hz' (h ▸ hy')) hy (hV y).1
  choose φ hφ1 hφ2 hφ3 using fun x : (NodedSurface.sigma Y).S => (NodedSurface.sigma Y).exists_small_chart x (hW x)
  have hφ : ∀ x, (φ x).symm '' closedBall 0 1 ⊆ U x ∩ V x := fun x => by
    rintro _ ⟨w, hw, rfl⟩
    exact hφ3 x ((φ x).map_target (hφ2 x (closedBall_subset_closedBall (by norm_num) hw)))
  have h𝒟 : ∀ c, ∃ 𝒟 : SmallDiskStructure (Y c), ∀ x, (𝒟.chart x).source ⊆
      (fun y => (⟨c, y⟩ : (NodedSurface.sigma Y).S)) ⁻¹' (U ⟨c, x.1⟩ ∩ V ⟨c, x.1⟩) := fun c =>
    exists_smallDiskStructure (Y c) fun x => (continuous_sigmaMk (σ := fun c => (Y c).S)).continuousAt.preimage_mem_nhds (hW ⟨c, x.1⟩)
  choose 𝒟 h𝒟 using h𝒟
  have hnod : ∀ c (x : nodalPts (Y c)), (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts := fun c x =>
    mem_nodalPts_sigma.2 x.2
  have hcd : ∀ c x, Sigma.mk c '' (𝒟 c).cdisk x 1 ⊆ U ⟨c, x.1⟩ ∩ V ⟨c, x.1⟩ := fun c x => by
    rintro _ ⟨y, hy, rfl⟩; exact h𝒟 c x hy.1
  refine ⟨
    { 𝒟 := 𝒟
      free := fun z _ => φ z
      free_hol := fun z _ => hφ1 z
      free_target := fun z _ => (closedBall_subset_closedBall (by norm_num)).trans (hφ2 z)
      free_disjoint := fun z hz z' hz' hne => (hVd (Or.inl (Or.inl hz)) (Or.inl (Or.inl hz')) hne).mono
        ((hφ z).trans inter_subset_right) ((hφ z').trans inter_subset_right)
      free_nodal := fun z hz c x => (hVd (Or.inl (Or.inl hz)) (Or.inl (Or.inr (hnod c x))) fun h => (hfr z hz).1 (h ▸ hnod c x)).mono
        ((hφ z).trans inter_subset_right) ((hcd c x).trans inter_subset_right)
      free_mark := fun z hz => (hmark z (Or.inl hz) (hfr z hz).2).mono_left ((hφ z).trans inter_subset_right)
      node_mark := fun c x => (hmark _ (Or.inr (hnod c x)) (hnm _ (hnod c x))).mono_left ((hcd c x).trans inter_subset_right) },
    fun z hz => ?_⟩
  by_cases hf : z ∈ B.neg ∪ B.pos
  · rw [chart_free hf]; exact (hφ z).trans inter_subset_left
  · have hn : z ∈ (NodedSurface.sigma Y).nodalPts := mem_nodalPts_sigma.2 ((free_or_nodal hz).resolve_left hf)
    obtain ⟨c, x⟩ := z
    have hx : x ∈ nodalPts (Y c) := mem_nodalPts_sigma.1 hn
    rw [chart_nodal' (𝔅 := _) ⟨x, hx⟩ hf, image_nodal]
    exact (hcd c ⟨x, hx⟩).trans inter_subset_left

/-! ## 2. Embeddings and base parametrizations -/

/-- **Base parametrizations exist** for every embedding of `Q` in `ℝᴺ`. -/
theorem exists_baseLoops {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) {N : ℕ} {φ : Q → RN N}
    (h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ φ) (h2 : IsEmbedding φ) (h3 : ∀ q, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) φ q)) :
    ∃ L : BaseLoops B N, L.emb = φ := by
  refine ⟨
    { emb := φ, smooth := h1, embedding := h2, immersion := h3
      γ := fun z => (B.orbit z).elim (fun _ => B.u z) fun P => P.1.reps_nonempty.some.1
      mem := fun z P hP => ⟨_, P.1.reps_nonempty.some_mem, by rw [hP]; rfl⟩
      iface := fun z z' hz => ?_ }, rfl⟩
  obtain ⟨P, hP⟩ := hB.exists_orbit (z := z) (Or.inl (Or.inr ⟨z', hz⟩))
  rw [← hB.orbit_iface z z' hz, hP]; rfl

/-- For a closed manifold `Q` there is an embedding, so there are base parametrizations. -/
theorem exists_baseLoops_compact [T2Space Q] [CompactSpace Q] {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) :
    ∃ N, Nonempty (BaseLoops B N) := by
  obtain ⟨N, φ, h1, h2, h3⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := Q)
  obtain ⟨L, -⟩ := exists_baseLoops hB h1 h2.isEmbedding h3
  exact ⟨N, ⟨L⟩⟩

/-! ## 3. Anchor sets -/

theorem NodedSurface.neBot_nhdsNE (X : NodedSurface) (x : X.S) : (𝓝[≠] x).NeBot := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  by_contra hne
  rw [not_neBot] at hne
  obtain ⟨s', hs'⟩ := hφ.exists_polar_mem (U := ∅) (by rw [hne]; exact mem_bot)
  exact (hs' (s', 0) le_rfl).2

theorem BuildingData.isTrivialCyl_congr {X : NodedSurface} {B : BuildingData H X} {x y : X.S}
    (h : connectedComponent x = connectedComponent y) : B.IsTrivialCyl x ↔ B.IsTrivialCyl y := by
  unfold BuildingData.IsTrivialCyl
  rw [h]

/-- **Anchor sets exist**: invariant under the automorphisms, in components which are not trivial cylinders, without special
points, and without the points of a given finite set. -/
theorem exists_anchors_off [T2Space Q] {δ : WeightSequence J} (hB : B.IsBuilding 3 (δ.δ 0).δ) {F : Set (NodedSurface.sigma Y).S}
    (hF : F.Finite) : ∃ A : Anchors B,
    (∀ (f : Building.Iso (bld hB) (bld hB)) i, f.φ.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = A.Υ i) ∧
      ∀ i, ∀ x ∈ A.Υ i, ¬ B.IsTrivialCyl x ∧ x ∉ B.special ∧ x ∉ F := by
  classical
  have hδ : ∀ o, 0 ≤ (δ.δ 0).δ o := fun o => ((δ.δ 0).pos o).le
  have := Building.finite_aut le_rfl hδ (δ.δ 0).lt (bld hB)
  let _ := Fintype.ofFinite (Building.Iso (bld hB) (bld hB))
  set F' : Set (NodedSurface.sigma Y).S := ⋃ f : Building.Iso (bld hB) (bld hB), f.φ.φ ⁻¹' F
  have hF' : F'.Finite := finite_iUnion fun f => hF.preimage f.φ.injective.injOn
  have h1 : ∀ i : Fin (B.top + 1), ∃ x, B.floor x = i ∧ ¬ B.IsTrivialCyl x ∧ x ∉ B.special ∧ x ∉ F' := fun i => by
    obtain ⟨x₀, hx₀, hnt⟩ := hB.nontrivial i (Nat.lt_succ_iff.1 i.2)
    have hne := (NodedSurface.sigma Y).neBot_nhdsNE x₀
    have h2 : ∀ᶠ y in 𝓝[≠] x₀, y ∉ B.special ∪ F' := by
      have h3 : ∀ᶠ y in 𝓝 x₀, y ∉ (B.special ∪ F') \ {x₀} :=
        ((hB.finite_special.union hF').subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with y h4 h5 h6
      exact h4 ⟨h6, h5⟩
    have h6 : ∀ᶠ y in 𝓝 x₀, y ∈ connectedComponent x₀ := isOpen_connectedComponent.mem_nhds mem_connectedComponent
    obtain ⟨y, h3, h4, h5⟩ := (h2.and ((h6.filter_mono nhdsWithin_le_nhds).and (hB.eventually_punct x₀))).exists
    exact ⟨y, h5.2.2.trans hx₀, fun h => hnt ((BuildingData.isTrivialCyl_congr (connectedComponent_eq h4)).2 h),
      fun h => h3 (Or.inl h), fun h => h3 (Or.inr h)⟩
  choose x hx1 hx2 hx3 hx4 using h1
  have hc := fun f : Building.Iso (bld hB) (bld hB) => f.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have hsp : ∀ (f : Building.Iso (bld hB) (bld hB)) y, f.φ.φ y ∈ B.special → y ∈ B.special := fun f y hy => by
    have h2 := f.rel.special
    rw [BuildingData.special_pull] at h2
    exact h2.subset hy
  have hΥ : ∀ i, ∀ y ∈ Finset.univ.image (fun f : Building.Iso (bld hB) (bld hB) => f.φ.φ (x i)),
      ∃ f : Building.Iso (bld hB) (bld hB), f.φ.φ (x i) = y := fun i y hy => by
    obtain ⟨f, -, hf⟩ := Finset.mem_image.1 hy; exact ⟨f, hf⟩
  refine ⟨⟨fun i => Finset.univ.image fun f : Building.Iso (bld hB) (bld hB) => f.φ.φ (x i),
    fun i => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Building.Iso.refl _))⟩, fun i y hy => ?_, fun i y hy => ?_⟩,
    fun f i => ?_, fun i y hy => ?_⟩
  · obtain ⟨f, rfl⟩ := hΥ i y hy
    exact (f.floor _).trans (hx1 i)
  · obtain ⟨f, rfl⟩ := hΥ i y hy
    exact fun h => hx3 i (BuildingData.punct_subset_special ((hc f).mem_punct _ |>.2 h))
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨g, rfl⟩ := hΥ i y hy
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨g.trans f, Finset.mem_univ _, rfl⟩)
    · obtain ⟨g, rfl⟩ := hΥ i y hy
      exact ⟨f.symm.φ.φ (g.φ.φ (x i)), Finset.mem_coe.2 (Finset.mem_image.2 ⟨g.trans f.symm, Finset.mem_univ _, rfl⟩),
        f.φ.φ.apply_symm_apply _⟩
  · obtain ⟨f, rfl⟩ := hΥ i y hy
    exact ⟨fun h => hx2 i ((f.isTrivialCyl le_rfl (δ.δ 0).pos (δ.δ 0).lt (x i)).1 h), fun h => hx3 i (hsp f _ h),
      fun h => hx4 i (mem_iUnion.2 ⟨f, h⟩)⟩

/-- **Anchor sets exist**: invariant under the automorphisms, in components which are not trivial cylinders, without special
points. -/
theorem exists_anchors [T2Space Q] {δ : WeightSequence J} (hB : B.IsBuilding 3 (δ.δ 0).δ) : ∃ A : Anchors B,
    (∀ (f : Building.Iso (bld hB) (bld hB)) i, f.φ.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = A.Υ i) ∧
      ∀ i, ∀ x ∈ A.Υ i, ¬ B.IsTrivialCyl x ∧ x ∉ B.special := by
  obtain ⟨A, h1, h2⟩ := exists_anchors_off hB finite_empty
  exact ⟨A, h1, fun i x hx => ⟨(h2 i x hx).1, (h2 i x hx).2.1⟩⟩

/-- **The automorphisms act on the slice** `ℓ = 0` for invariant anchor sets: `κ_ℓ` commutes with their action. -/
theorem anchorRetr_comm {δ : WeightSequence J} (hB : B.IsBuilding 3 (δ.δ 0).δ) {N : ℕ} (𝔅 : BuildingDisks B) (L : BaseLoops B N)
    (A : Anchors B) {e : (NodedSurface.sigma Y).Iso (NodedSurface.sigma Y)} (h : CombIso e B B)
    (he : ∀ i, e.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = A.Υ i) {Θ : (ZSp δ hB N) 0 → (ZSp δ hB N) 0}
    (hΘ : IsScSmooth (E := ZSp δ hB N) (F := ZSp δ hB N) univ Θ) (hp : ∀ v, IsPullOf e 𝔅 𝔅 L L (Θ v) v) (v : (ZSp δ hB N) 0) :
    Θ (anchorRetr 𝔅 L hB A v) = anchorRetr 𝔅 L hB A (Θ v) := by
  rw [anchorRetr, zShift_comm 𝔅 L hB h hΘ hp, anchorRetr, anchorLevel_pull 𝔅 L hB A he (hp v)]

/-! ## 4. An example with an interface pair -/

open Ellipsoid in
/-- **The objects of this chapter exist for a building of height two** over the ellipsoid `S³`, a closed manifold with a
non-degenerate structure, with one interface pair at the double cover of an orbit. -/
theorem exists_mapSpace_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (I : Type) (_ : Finite I) (Y : I → NodalSurface 0)
      (B : BuildingData (ellSH hb) (NodedSurface.sigma Y)) (hB : B.IsBuilding 3 (δ.δ 0).δ) (N : ℕ) (𝔅 : BuildingDisks B)
      (L : BaseLoops B N) (v₀ : (ZSp δ hB N) 0) (A : Anchors B),
      B.top = 1 ∧ Nonempty (IfacePair B) ∧ IsCenter 𝔅 L v₀ ∧
        ∀ (f : Building.Iso (bld hB) (bld hB)) i, f.φ.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = A.Υ i := by
  obtain ⟨_, -, δ, α, P, z, z', -, htop, -, -, hi, -⟩ := exists_building_height_two hb hirr
  obtain ⟨I, _, Y, ⟨e⟩⟩ := α.dom.exists_iso_sigma
  have hB := α.isBuilding.pull e le_rfl (δ.δ 0).pos
  obtain ⟨𝔅, -⟩ := exists_buildingDisks hB (U := fun _ => univ) fun _ => univ_mem
  obtain ⟨N, ⟨L⟩⟩ := exists_baseLoops_compact hB
  obtain ⟨v₀, hv₀⟩ := exists_center 𝔅 L hB
  obtain ⟨A, hA, -⟩ := exists_anchors hB
  obtain ⟨x, rfl⟩ := e.surjective z
  obtain ⟨y, rfl⟩ := e.surjective z'
  exact ⟨δ, I, _, Y, _, hB, N, 𝔅, L, v₀, A, htop, ⟨⟨(x, y), (α.data.isIface_pull e x y).2 ((hi _ _).2 ⟨rfl, rfl⟩)⟩⟩, hv₀, hA⟩

end SFT
