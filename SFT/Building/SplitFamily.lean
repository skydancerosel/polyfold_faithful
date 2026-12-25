import SFT.Building.SplitDeformation
import SFT.Building.BuildingFamily

/-!
# The family of the domains of a building with a deformation chosen component by component

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.4 and Definition 8.6; HWZ, *Applications of Polyfold Theory I*, §2.1–2.2.

* `isSplit_pull`: the property `IsSplit` is preserved by isomorphisms.
* **`exists_split_gluingSystem`**: compatible gluing data with split deformations.
* **`exists_split_buildingFamily`**, **`Building.exists_split_family`**: the statements of `BuildingFamily.lean` with a split family. It is used for the derivative of the
  constraint function at the centre. The discs at the punctures and nodal points lie in prescribed neighbourhoods.
* `exists_baseLoops_orbit`: base parametrizations which depend on the periodic orbit only.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

/-! ## 1. Compatible gluing data -/

section Gluing

variable {L : Type}

theorem isSplit_pull {α β : MarkedSurface L} (g : MarkedSurface.Iso β α) {𝔡 : GoodDeformation α} (h : IsSplit 𝔡) : IsSplit (pullDeformation g 𝔡) := fun x => by
  obtain ⟨P, hP⟩ := h (g.φ x)
  have h1 : ∀ y, g.φ y ∈ connectedComponent (g.φ x) ↔ y ∈ connectedComponent x := fun y => by
    refine ⟨fun h => ?_, fun h => g.φ.continuous.image_connectedComponent_subset x (mem_image_of_mem _ h)⟩
    have h2 := g.φ.symm.continuous.image_connectedComponent_subset (g.φ x) (mem_image_of_mem _ h)
    have e : ∀ z, g.φ.symm (g.φ z) = z := fun z => g.φ.symm_apply_apply z
    rwa [e, e] at h2
  refine ⟨P, fun v hv => ⟨fun y hy => ?_, fun y hy => pushJ_symm_eq g.1 ((hP v hv).2 _ fun h => hy ((h1 y).1 h))⟩⟩
  exact congrArg (fun A : E2 →L[ℝ] E2 => (dg g.φ.symm (g.φ y)).comp (A.comp (dg g.φ y))) ((hP v hv).1 _ ((h1 y).2 hy))

variable {I : Type}

/-- **Every finite family of stable surfaces has compatible gluing data with split deformations**, with discs in given neighbourhoods of the nodal points. -/
theorem exists_split_gluingSystem [Finite I] {α : I → MarkedSurface L} (hα : ∀ c, (α c).Admissible) (hst : ∀ c, (α c).IsStable)
    {N : ∀ c, Set (α c).X.S} (hN : ∀ c, IsOpen (N c)) (hDN : ∀ c, nodalPts (α c).X ⊆ N c) :
    ∃ S : GluingSystem α, (∀ c, (S.G c).𝔡.IsStronglyComplex) ∧ (∀ c, (S.G c).𝒟.union ⊆ N c) ∧ ∀ c, IsSplit (S.G c).𝔡 := by
  classical
  -- one representative in each class of isomorphic surfaces
  let s : Setoid I := ⟨fun c c' => Nonempty (MarkedSurface.Iso (α c) (α c')), fun _ => ⟨MarkedSurface.Iso.refl _⟩, fun ⟨g⟩ => ⟨g.symm⟩,
    fun ⟨g⟩ ⟨h⟩ => ⟨g.trans h⟩⟩
  let q : I → Quotient s := Quotient.mk s
  let β : Quotient s → MarkedSurface L := fun i => α i.out
  have hθ : ∀ c, Nonempty (MarkedSurface.Iso (α c) (β (q c))) := fun c => (Quotient.exact (Quotient.out_eq (q c)) : s.r _ _).elim fun g => ⟨g.symm⟩
  let θ : ∀ c, MarkedSurface.Iso (α c) (β (q c)) := fun c => (hθ c).some
  have hq : ∀ {c c'}, MarkedSurface.Iso (α c) (α c') → q c = q c' := fun g => Quotient.sound (s := s) ⟨g⟩
  -- the neighbourhoods on the representatives
  have h1 : ∀ i, ∃ G : GluingData (β i), (G.𝔡.IsStronglyComplex ∧ IsSplit G.𝔡) ∧ ∀ c, ∀ h : q c = i, G.𝒟.union ⊆ (fun x => (h ▸ θ c : MarkedSurface.Iso (α c) (β i)).symm.φ x) ⁻¹' N c := by
    intro i
    obtain ⟨𝔡, h𝔡⟩ := exists_split_goodDeformation (α := β i) (hα _) (hst _)
    obtain ⟨G, rfl, hG⟩ := exists_gluingData (hα i.out) (hst i.out) 𝔡
      (N := ⋂ c, ⋂ h : q c = i, (fun x => (h ▸ θ c : MarkedSurface.Iso (α c) (β i)).symm.φ x) ⁻¹' N c)
      (isOpen_iInter_of_finite fun c => isOpen_iInter_of_finite fun h => (hN c).preimage (h ▸ θ c : MarkedSurface.Iso (α c) (β i)).symm.φ.continuous)
      (subset_iInter fun c => subset_iInter fun h x hx => hDN c (nodalMap (h ▸ θ c : MarkedSurface.Iso (α c) (β i)).symm.1 ⟨x, hx⟩).2)
    exact ⟨G, h𝔡, fun c h => hG.trans ((iInter_subset _ c).trans (iInter_subset _ h))⟩
  choose G₀ h2 h3 using h1
  refine ⟨{ G := fun c => pullGluingData (θ c) (G₀ (q c))
            τ := fun {c c'} g => link G₀ (hq g) (θ c) (θ c') g
            τ_aut := fun c g => link_aut _ (θ c) g
            τ_trans := fun {c c' c''} g h => link_trans (hq g) (hq h) (θ c) (θ c') (θ c'') g h
            mapsDisks := fun {c c'} g => link_mapsDisks (hq g) (θ c) (θ c') g
            mem_V := fun {c c'} g v hv => (link_symmetric (hq g) (θ c) (θ c') g v hv).1
            symmetric := fun {c c'} g v hv => (link_symmetric (hq g) (θ c) (θ c') g v hv).2 }, fun c => isStronglyComplex_pull (θ c) (h2 _).1, fun c x hx => ?_, fun c => isSplit_pull (θ c) (h2 _).2⟩
  have h4 : (θ c).φ x ∈ (G₀ (q c)).𝒟.union := by
    have h5 : x ∈ ((G₀ (q c)).𝒟.pull (θ c).1).union := hx
    rwa [union_pull] at h5
  have h6 := h3 (q c) c rfl h4
  change (θ c).symm.φ ((θ c).φ x) ∈ N c at h6
  rwa [(θ c).symm_apply_apply] at h6

end Gluing

/-! ## 2. The family of a building -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {I : Type} [Finite I] {Y : I → NodalSurface 0}

section Discs

variable {B : BuildingData H (NodedSurface.sigma Y)}

/-- **The family exists, with split deformations** and with discs at the punctures and nodal points in given neighbourhoods. -/
theorem exists_split_buildingFamily {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) {P F : Set (NodedSurface.sigma Y).S} (hP : P.Finite) (hPs : Disjoint P B.special)
    (hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) (hF : F.Finite)
    {V : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S} (hV : ∀ z, V z ∈ 𝓝 z) :
    ∃ 𝓕 : BuildingFamily B P F, (∀ c, IsSplit (𝓕.S.G c).𝔡) ∧ ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z := by
  have hα := admissible_markedPieces hB hP hPs
  have hs := isStable_markedPieces hB hP hPs hst
  -- the discs at the nodal points are off all points which are not nodal
  let R : Set (NodedSurface.sigma Y).S := (B.neg ∪ B.mark ∪ B.pos ∪ (F ∪ P)) \ (NodedSurface.sigma Y).nodalPts
  have hRf : R.Finite := ((((hB.finite_neg.union hB.finite_mark).union hB.finite_pos).union (hF.union hP)).subset sdiff_subset)
  have hmk : ∀ c, Injective fun x : (Y c).S => (⟨c, x⟩ : (NodedSurface.sigma Y).S) := fun c => sigma_mk_injective (β := fun c => (Y c).S)
  -- the nodal points have disjoint open neighbourhoods `W z ⊆ V z`; a disc in their union is connected, so it lies in one of them
  obtain ⟨V₁, hV₁, hVd⟩ := (NodedSurface.sigma Y).finite_nodalPts.t2_separation
  let W : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S := fun z => interior (V z) ∩ V₁ z
  have hWo : ∀ z, IsOpen (W z) := fun z => isOpen_interior.inter (hV₁ z).2
  have hWz : ∀ z, z ∈ W z := fun z => ⟨mem_interior_iff_mem_nhds.2 (hV z), (hV₁ z).1⟩
  have hNo : IsOpen ((⋃ z ∈ (NodedSurface.sigma Y).nodalPts, W z) ∩ Rᶜ) := (isOpen_biUnion fun z _ => hWo z).inter hRf.isClosed.isOpen_compl
  obtain ⟨S, h1, h2, hsp⟩ := exists_split_gluingSystem hα hs (N := fun c => {x : (Y c).S | (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ (⋃ z ∈ (NodedSurface.sigma Y).nodalPts, W z) ∩ Rᶜ})
    (fun c => isOpen_sigma_iff.1 hNo c) fun c x hx => by
      have b0 : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts := mem_nodalPts_sigma.2 hx
      exact ⟨mem_iUnion₂.2 ⟨⟨c, x⟩, b0, hWz _⟩, fun h => h.2 b0⟩
  have hdisc : ∀ c x, Sigma.mk c '' (S.G c).𝒟.cdisk x 1 ⊆ V ⟨c, x.1⟩ := fun c x => by
    have b1 : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts := mem_nodalPts_sigma.2 x.2
    have b2 : IsPreconnected ((fun y : (Y c).S => (⟨c, y⟩ : (NodedSurface.sigma Y).S)) '' (S.G c).𝒟.cdisk x 1) :=
      (SmallDiskStructure.isPreconnected_cdisk (𝒟 := (S.G c).𝒟) x).image _ (continuous_sigmaMk (σ := fun c => (Y c).S)).continuousOn
    have b3 := b2.subset_left_of_subset_union (hWo ⟨c, x.1⟩) (isOpen_biUnion fun z (_ : z ∈ (NodedSurface.sigma Y).nodalPts \ {⟨c, x.1⟩}) => hWo z)
      (disjoint_iUnion₂_right.2 fun z hz => (hVd b1 hz.1 fun h => hz.2 h.symm).mono inter_subset_right inter_subset_right)
      (by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (h2 c (SmallDiskStructure.mem_union.2 ⟨x, hy⟩)).1
        by_cases h : z = ⟨c, x.1⟩
        · exact Or.inl (h ▸ hyz)
        · exact Or.inr (mem_iUnion₂.2 ⟨z, ⟨hz, h⟩, hyz⟩))
      ⟨(⟨c, x.1⟩ : (NodedSurface.sigma Y).S), mem_image_of_mem _ (SmallDiskStructure.self_mem_cdisk x zero_le_one), hWz _⟩
    exact b3.trans (inter_subset_left.trans interior_subset)
  obtain ⟨T, -⟩ := S.exists_familySystem hα hs (W := fun _ => univ) fun _ => univ_mem
  have h3 : ∀ c x, ∀ y ∈ Sigma.mk c '' (S.G c).𝒟.cdisk x 1, y ∉ R := fun c x => by
    rintro _ ⟨y, hy, rfl⟩ h
    exact (h2 c (SmallDiskStructure.mem_union.2 ⟨x, hy⟩)).2 h
  -- the discs at the free punctures
  choose U hUo hUZ hUj using fun c => (S.G c).𝔡.constant
  have hUn : ∀ z ∈ B.neg ∪ B.pos, {y : (NodedSurface.sigma Y).S | y.2 ∈ U y.1} ∩ ((F ∪ P) \ {z})ᶜ ∩ V z ∈ 𝓝 z := fun z hz => by
    refine inter_mem (inter_mem (IsOpen.mem_nhds (isOpen_sigma_iff.2 hUo) (hUZ z.1 (Or.inl ?_)))
      ((((hF.union hP).subset sdiff_subset).isClosed).isOpen_compl.mem_nhds fun h => h.2 rfl)) (hV z)
    exact mem_marks_markedPieces.2 (Or.inl (hz.elim (fun h => Or.inl (Or.inl h)) Or.inr))
  obtain ⟨𝔅, h4, h5⟩ := exists_buildingDisks_of hB (fun c => (S.G c).𝒟) (fun c x => disjoint_left.2 fun y hy hy' =>
    h3 c x y hy ⟨Or.inl hy', fun h => disjoint_left.1 hB.free_nodal hy' h⟩) hUn
  refine ⟨⟨S, T, 𝔅, h1, fun c => congrFun h4 c, fun z hz c x hx v hv => hUj c v hv x (h5 z hz hx).1.1, fun x hx y hy hyx => ?_⟩, hsp, fun x hx => ?_⟩
  swap
  · by_cases hf : x ∈ B.neg ∪ B.pos
    · rw [chart_free hf]; exact (h5 x hf).trans inter_subset_right
    · have hn : x.2 ∈ nodalPts (Y x.1) := (free_or_nodal hx).resolve_left hf
      obtain ⟨c, x⟩ := x
      rw [chart_nodal' (𝔅 := 𝔅) ⟨x, hn⟩ hf, image_nodal, congrFun h4 c]
      exact hdisc c ⟨x, hn⟩
  by_cases hf : x ∈ B.neg ∪ B.pos
  · rw [chart_free hf] at hyx
    by_contra hne
    exact (h5 x hf hyx).1.2 ⟨hy, hne⟩
  · have hn : x.2 ∈ nodalPts (Y x.1) := (free_or_nodal hx).resolve_left hf
    obtain ⟨c, x⟩ := x
    rw [chart_nodal' (𝔅 := 𝔅) ⟨x, hn⟩ hf, image_nodal, congrFun h4 c] at hyx
    have h6 : y ∈ (NodedSurface.sigma Y).nodalPts := by
      by_contra h; exact h3 c _ y hyx ⟨Or.inr hy, h⟩
    obtain ⟨p, hp, rfl⟩ := hyx
    exact congrArg (Sigma.mk c) (congrArg Subtype.val (SmallDiskStructure.eq_of_mem (SmallDiskStructure.self_mem_cdisk ⟨p, mem_nodalPts_sigma.1 h6⟩ zero_le_one) hp))

/-- Base parametrizations which depend on the periodic orbit only, not on the puncture. -/
theorem exists_baseLoops_orbit [T2Space Q] [CompactSpace Q] {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) :
    ∃ (N : ℕ) (L : BaseLoops B N), ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z' := by
  obtain ⟨N, φ, h1, h2, h3⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := Q)
  refine ⟨N,
    { emb := φ, smooth := h1, embedding := h2.isEmbedding, immersion := h3
      γ := fun z => (B.orbit z).elim (fun _ => B.u z) fun P => P.1.reps_nonempty.some.1
      mem := fun z P hP => ⟨_, P.1.reps_nonempty.some_mem, by rw [hP]; rfl⟩
      iface := fun z z' hz => ?_ }, fun z z' h hs => ?_⟩
  · obtain ⟨P, hP⟩ := hB.exists_orbit (z := z) (Or.inl (Or.inr ⟨z', hz⟩))
    rw [← hB.orbit_iface z z' hz, hP]; rfl
  · obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hs
    change (B.orbit z).elim (fun _ => B.u z) _ = (B.orbit z').elim (fun _ => B.u z') _
    rw [← h, hP]; rfl

end Discs

/-- **`Building.exists_family` with split deformations** and with small discs: the discs at the punctures and nodal points lie in prescribed neighbourhoods `U z`. The neighbourhoods may
depend on the building, written on the family `Y`, but not on the anchors, the points of `K` and the family of surfaces. The base parametrizations `L.γ z` depend on the periodic orbit at `z` only. -/
theorem Building.exists_split_family [T2Space Q] [CompactSpace Q] (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) :
    ∃ (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (e : (NodedSurface.sigma Y).Iso α.dom) (hB : (α.data.pull e).IsBuilding 3 (δ.δ 0).δ),
      ∀ U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S, (∀ z, U z ∈ 𝓝 z) → ∃ (N : ℕ)
      (L : BaseLoops (α.data.pull e) N) (ℛ : RN N → RN N) (O₁ : Set (RN N)) (A : Anchors (α.data.pull e)) (P : Finset (NodedSurface.sigma Y).S)
      (𝓕 : BuildingFamily (α.data.pull e) P (⋃ i, A.Υ i)) (K : Constraints (E := E) 𝓕.𝔅 A L.emb ℛ) (v₀ : (ZSp δ hB N) 0),
      (∀ c, IsSplit (𝓕.S.G c).𝔡) ∧
      (∀ z z', (α.data.pull e).orbit z = (α.data.pull e).orbit z' → ((α.data.pull e).orbit z).isSome → L.γ z = L.γ z') ∧
      (∀ z ∈ (α.data.pull e).punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ U z) ∧
      K.pts = P ∧ (ContDiff ℝ ∞ ℛ ∧ IsOpen O₁ ∧ range L.emb ⊆ O₁ ∧ (∀ q, ℛ (L.emb q) = L.emb q) ∧ ∀ y ∈ O₁, ℛ y ∈ range L.emb) ∧
      (∀ i, ∀ x ∈ A.Υ i, ¬ (α.data.pull e).IsTrivialCyl x ∧ x ∉ (α.data.pull e).special) ∧
      (∀ (f : Building.Iso (bld hB) (bld hB)) i, f.φ.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = A.Υ i) ∧
      IsCenter 𝓕.𝔅 L v₀ ∧ (∀ c, HasStableComponents (Y c) (piecePts ((α.data.pull e).special ∪ P) c)) ∧
      (∀ z ∈ P, z ∉ (α.data.pull e).special ∧ (∀ i, z ∉ A.Υ i) ∧ ConstraintAt A hB (K.type z) z ∧
        ((K.type z).lev = none → (α.data.pull e).u z ∉ (α.data.pull e).circles ∧ (α.data.pull e).u z ∉ (α.data.pull e).u '' (α.data.pull e).special)) ∧
      (∀ f : Building.Iso (bld hB) (bld hB), K.IsInv f.φ ∧ f.φ.φ '' (P : Set (NodedSurface.sigma Y).S) = P) ∧ v₀ ∈ K.dom L hB ∧ K.kap L hB v₀ = v₀ := by
  obtain ⟨I, hI, Y, ⟨e⟩⟩ := α.dom.exists_iso_sigma
  have hB := α.isBuilding.pull e le_rfl (δ.δ 0).pos
  refine ⟨I, hI, Y, e, hB, fun U hU => ?_⟩
  obtain ⟨N, L, hL⟩ := exists_baseLoops_orbit hB
  have hφ : IsProperEmbedding E L.emb := IsProperEmbedding.of_compactSpace L.smooth L.embedding.injective L.immersion
  obtain ⟨ℛ, O₁, r1, r2, r3, r4, r5⟩ := exists_contDiff_retraction hφ
  obtain ⟨A, h3, h2⟩ := exists_anchors hB
  obtain ⟨𝔅₀, K₀, v, -, k0, h6, -, h8, -, -⟩ := SFT.exists_stabilizing_constraints hB L hφ r1 r2 r3 r4 r5 A h3
  have h5 := hasStableComponents_sigma (subset_union_right.trans subset_union_left) k0
  have hPs : Disjoint (K₀.pts : Set (NodedSurface.sigma Y).S) (α.data.pull e).special := disjoint_left.2 fun z hz => (h6 z hz).1
  obtain ⟨𝓕, hsp, hsm⟩ := exists_split_buildingFamily hB K₀.pts.finite_toSet hPs h5 (F := ⋃ i, (A.Υ i : Set (NodedSurface.sigma Y).S)) (finite_iUnion fun i => (A.Υ i).finite_toSet) hU
  obtain ⟨v₀, hv₀⟩ := exists_center 𝓕.𝔅 L hB
  obtain ⟨K, k1, k2, -, k4, k5, k6⟩ := exists_constraints hB 𝓕.𝔅 L A h3 K₀.pts (fun f z hz => ((h8 f).pts z).1 hz)
    (fun z hz x hx => 𝓕.notMem_disc hx (Or.inr hz) (h6 z hz).1) (fun z hz => (h6 z hz).2.1) K₀.type (fun f z hz => (h8 f).type z hz)
    (fun z hz => (h6 z hz).2.2.1) (U := fun _ => univ) (fun _ _ => univ_mem) hv₀
  refine ⟨N, L, ℛ, O₁, A, K₀.pts, 𝓕, K, v₀, hsp, hL, hsm, k1, ⟨r1, r2, r3, r4, r5⟩, h2, h3, hv₀, h5, fun z hz => ?_, fun f => ⟨k4 f, ?_⟩, k5, k6⟩
  · rw [k2]; exact h6 z hz
  · ext y
    obtain ⟨z, rfl⟩ := f.φ.surjective y
    exact f.φ.injective.mem_set_image.trans ((h8 f).pts z)

end SFT
