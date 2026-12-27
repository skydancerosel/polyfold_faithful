import SFT.Perturbation.SameShapePoints
import SFT.Perturbation.CollarExistsSame
import SFT.Perturbation.UniqueSurfacesLemmas

/-!
# Points which lie in the images of all decompositions near the identity

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 3.

* `exists_depth_dom`: compact parts of the cores of the pieces lie in the domain of the gluing map, if the depth is large.
* **`exists_openTest`**: for finitely many points `y_i` of the pieces and neighbourhoods `N_i` there is a test such that for every decomposition near the identity the place of `y_i` in the building lies in the image of `N_i`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {ρ : EndStraightening H}

/-- The coordinates at the free punctures are bounded below on compact parts of the core. -/
theorem exists_free_lower (X : ChartData δ) {K : Set (NodedSurface.sigma X.Y).S} (hK : Perturbation.Core X K) : ∃ η : ℝ, 0 < η ∧ ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos) (ζ : ℂ), (X.𝓕.𝔅.free z hz).symm ζ ∈ K → η ≤ ‖ζ‖ := by
  have hf : (X.B.neg ∪ X.B.pos).Finite := X.hB.finite_neg.union X.hB.finite_pos
  have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z ∈ X.B.neg ∪ X.B.pos, ∀ hz : z ∈ X.B.neg ∪ X.B.pos, ∀ ζ : ℂ, (X.𝓕.𝔅.free z hz).symm ζ ∈ K → η ≤ ‖ζ‖ := hf.eventually_all.2 fun z hz => by
    have h2 : (0 : ℂ) ∈ (X.𝓕.𝔅.free z hz).target := X.𝓕.𝔅.free_target z hz (mem_closedBall_self zero_le_one)
    have h3 := ((X.𝓕.𝔅.free z hz).continuousAt_symm h2).eventually (hK.1.isClosed.isOpen_compl.mem_nhds (by
      rw [free_symm_zero]; exact fun h => hK.2 _ h (Or.inl (hz.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)))))
    obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
    filter_upwards [Ioo_mem_nhdsGT hε] with η hη hz ζ hζ
    exact not_lt.1 fun h => h4 ζ (mem_ball_zero_iff.2 (h.trans hη.2)) hζ
  obtain ⟨η, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨η, h3, fun z hz => h2 z hz hz⟩

/-- **Compact parts of the cores of the pieces lie in the domain of `Θ`**, if the depth is large. -/
theorem exists_depth_dom (b : p.floorPieces) {K : Set (NodedSurface.sigma (Xb b).Y).S} (hK : Perturbation.Core (Xb b) K) (σ : ℝ) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (α : Building H 3 (δ.δ 0).δ) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (db : p.floorPieces → DiscFam δ)
      (D : Decomposition ρ L db β α) (N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)), K ⊆ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar (q b).1) → D.HasRatio Ψ σ → D.IsExact N → ∀ y ∈ K, pieceAt Ψ b y ∈ D.𝔓.dom (endDiscs D.φ) D.r univ := by
  obtain ⟨η, hη, h1⟩ := exists_free_lower (Xb b) hK
  have t : Tendsto (fun L : ℝ => Real.exp (-2 * Real.pi * (L + 4))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) (tendsto_atTop_add_const_right _ _ tendsto_id))
  obtain ⟨L₀, h2⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (lt_min one_pos (by positivity : 0 < Real.exp σ * η / 2))))
  refine ⟨L₀, fun L hL α q hq β Ψ db D N hd hr hD y hy => ⟨mem_univ _, fun e he hc h => ?_⟩⟩
  obtain ⟨e, rfl⟩ := exists_endAt Ψ (D.ends he)
  obtain ⟨s, k1, k2, k3⟩ := exists_of_mem_endDiscs h
  obtain ⟨ζ, k4, k5, k6, -⟩ := hr e _ k3
  have k7 : (⟨e.1.1, (D.φ (endAt Ψ e)).symm (D.φ (endAt Ψ e) s)⟩ : Σ b, (β b).dom.S) = ⟨e.1.1, s⟩ := congrArg (Sigma.mk _) ((D.φ (endAt Ψ e)).left_inv k2)
  have k8 : pieceAt Ψ b y = endPt Ψ e ζ := k1.trans (k7.symm.trans k5)
  have k9 : (endDiscs D.φ).h (endAt Ψ e) (pieceAt Ψ b y) = D.φ (endAt Ψ e) s := by rw [k1]; exact endDiscs_h D.φ (endAt Ψ e) s
  rw [k9]
  obtain ⟨⟨b', w⟩, hw⟩ := e
  obtain rfl : b = b' := congrArg Sigma.fst k8
  have hw : w ∈ (Xb b).B.neg ∪ (Xb b).B.pos := hw
  have k10 : (Xb b).pr (q b) y = (Xb b).pr (q b) (((Xb b).𝓕.𝔅.free w hw).symm ζ) := (Ψ b).φ.symm.φ.injective (eq_of_heq (Sigma.mk.inj k8).2)
  have k11 : ((Xb b).𝓕.𝔅.free w hw).symm ζ = y := MultiDisks.eq_of_proj_eq _ (free_symm_dom hw k4.le (q b)) (hd hy) k10.symm
  have k12 := h1 w hw ζ (by rw [k11]; exact hy)
  obtain ⟨m1, m2⟩ := lt_min_iff.1 (h2 L hL)
  have m4 : Real.exp σ * η / 2 ≤ ‖D.φ (endAt Ψ ⟨⟨b, w⟩, hw⟩) s‖ := by
    have := mul_le_mul_of_nonneg_left k12 (Real.exp_pos σ).le
    linarith
  have hr0 := D.r_pos
  have he0 := Real.exp_pos (-2 * Real.pi * (L + 4))
  refine (hD.long _ he).trans_le ?_
  calc (D.r * Real.exp (-2 * Real.pi * (L + 4))) ^ 2 = D.r * ((D.r * Real.exp (-2 * Real.pi * (L + 4))) * Real.exp (-2 * Real.pi * (L + 4))) := by ring
    _ ≤ D.r * ‖D.φ (endAt Ψ ⟨⟨b, w⟩, hw⟩) s‖ :=
      mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left he0.le (mul_le_one₀ D.r_lt.le he0.le m1.le)).trans (m2.le.trans m4)) hr0.le

/-- **The map `y ↦ Θ([y])` is open and continuous** at the points of the domain. -/
theorem Decomposition.map_nhds_pieceAt {L : ℝ} {α : Building H 3 (δ.δ 0).δ} {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {db : p.floorPieces → DiscFam δ} (D : Decomposition ρ L db β α)
    (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) {x : X.Sp 0} {hx : x ∈ X.O} (Ψ₀ : Building.Iso α (X.glued x hx)) {b : p.floorPieces} {y : (NodedSurface.sigma (Xb b).Y).S} (hd : y ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar (q b).1))
    (hy : pieceAt Ψ b y ∈ D.𝔓.dom (endDiscs D.φ) D.r univ) : Filter.map (fun y => Ψ₀.φ.φ (D.Θ (pieceAt Ψ b y))) (𝓝 y) = 𝓝 (Ψ₀.φ.φ (D.Θ (pieceAt Ψ b y))) := by
  have h1 : Filter.map ((Xb b).pr (q b)) (𝓝 y) = 𝓝 ((Xb b).pr (q b) y) := MultiDisks.map_nhds_proj _ hd
  have h2 : Filter.map (fun s => (Ψ b).φ.symm.φ s) (𝓝 ((Xb b).pr (q b) y)) = 𝓝 ((Ψ b).φ.symm.φ ((Xb b).pr (q b) y)) := (Ψ b).φ.symm.φ.toHomeomorph.map_nhds_eq _
  have h3 := (IsOpenEmbedding.sigmaMk (σ := fun b => (β b).dom.S) (i := b)).map_nhds_eq ((Ψ b).φ.symm.φ ((Xb b).pr (q b) y))
  have h4 := D.map_nhds_dom hy
  have h5 : Filter.map (fun s => Ψ₀.φ.φ s) (𝓝 (D.Θ (pieceAt Ψ b y))) = 𝓝 (Ψ₀.φ.φ (D.Θ (pieceAt Ψ b y))) := Ψ₀.φ.φ.toHomeomorph.map_nhds_eq _
  have h6 : (𝓝 (pieceAt Ψ b y)) = Filter.map (pieceAt Ψ b) (𝓝 y) := by
    refine h3.symm.trans ((congrArg (Filter.map (Sigma.mk b)) (h2.symm.trans (congrArg (Filter.map fun s => (Ψ b).φ.symm.φ s) h1.symm))).trans ?_)
    exact (congrArg (Filter.map _) Filter.map_map).trans Filter.map_map
  refine Eq.trans ?_ h5
  refine Eq.trans ?_ (congrArg (Filter.map fun s => Ψ₀.φ.φ s) ((congrArg (Filter.map D.Θ) h6).symm.trans h4))
  exact ((congrArg (Filter.map _) Filter.map_map).trans Filter.map_map).symm

/-- **Points in the images of all decompositions near the identity.** Let `y_i` be finitely many points of the pieces, neither punctures nor nodal points, with neighbourhoods `N_i`. There is a test such that for `x` near the centre and every decomposition of `Ψ(x)` of large depth near the identity a point of `N_i` goes to the point `[y_i]` of `Ψ(x)`. The point `[y_i]` does not depend on the decomposition. -/
theorem exists_openTest (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) {ι : Type} [Finite ι] (y : ι → Σ b, (NodedSurface.sigma (Xb b).Y).S)
    (hy : ∀ i, (y i).2 ∉ (Xb (y i).1).B.punct ∪ (NodedSurface.sigma (Xb (y i).1).Y).nodalPts) (N : ∀ i, Set (NodedSurface.sigma (Xb (y i).1).Y).S) (hN : ∀ i, N i ∈ 𝓝 (y i).2) (σ : ℝ) :
    ∃ L₀ : ℝ, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ x in 𝓝 X.center, ∀ (hx : x ∈ X.O), ∀ L ≥ L₀, ∀ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O)
      (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (db : p.floorPieces → DiscFam δ) (D : Decomposition ρ L db β α) (N' : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)),
      (∀ b, q b ∈ U b) → D.HasRatio Ψ σ → D.IsExact N' → D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ → ∀ i, ∃ s ∈ N i, s ∈ MultiDisks.dom (Xb (y i).1).𝓕.𝔅.𝒟 (gluePar (q (y i).1).1) ∧ pieceAt Ψ (y i).1 s ∈ D.𝔓.dom (endDiscs D.φ) D.r univ ∧
        Ψ₀.φ.φ (D.Θ (pieceAt Ψ (y i).1 s)) = X.pr x (placeOf Φ Φb (y i)) := by
  have hZ : IsClosed (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) := (X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts).isClosed
  have hZb : ∀ b, IsClosed ((Xb b).B.punct ∪ (NodedSurface.sigma (Xb b).Y).nodalPts) := fun b => ((Xb b).hB.finite_punct.union (NodedSurface.sigma (Xb b).Y).finite_nodalPts).isClosed
  -- a compact neighbourhood of `y_i`
  have h1 : ∀ i, ∃ K : Set (NodedSurface.sigma (Xb (y i).1).Y).S, K ∈ 𝓝 (y i).2 ∧ K ⊆ N i ∩ ((Xb (y i).1).B.punct ∪ (NodedSurface.sigma (Xb (y i).1).Y).nodalPts)ᶜ ∧ IsCompact K := fun i =>
    local_compact_nhds (inter_mem (hN i) ((hZb _).isOpen_compl.mem_nhds (hy i)))
  choose K hK hKN hKc using h1
  have hcore : ∀ i, Perturbation.Core (Xb (y i).1) (K i) := fun i => ⟨hKc i, fun z hz => (hKN i hz).2⟩
  -- the image of its boundary, and neighbourhoods of the image of `y_i` and of the image of the boundary
  let S : ∀ i, Set (NodedSurface.sigma (Xb (y i).1).Y).S := fun i => K i \ interior (K i)
  have hSc : ∀ i, IsCompact (S i) := fun i => (hKc i).diff isOpen_interior
  have hcont : ∀ b, Continuous fun z => placeOf Φ Φb ⟨b, z⟩ := fun b => (isOpenEmbedding_placeOf Φ Φb).continuous.comp (continuous_sigmaMk (σ := fun b => (NodedSurface.sigma (Xb b).Y).S))
  let P : ∀ i, Set (NodedSurface.sigma X.Y).S := fun i => (fun z => placeOf Φ Φb ⟨(y i).1, z⟩) '' S i
  have hPc : ∀ i, IsCompact (P i) := fun i => (hSc i).image (hcont _)
  have hPoff : ∀ i, placeOf Φ Φb (y i) ∉ P i := by
    rintro i ⟨z, hz, h⟩
    have h2 : z = (y i).2 := eq_of_heq (Sigma.mk.inj ((placeOf_injective Φ Φb h).trans (Sigma.eta (y i)).symm)).2
    exact hz.2 (h2 ▸ mem_interior_iff_mem_nhds.2 (hK i))
  have h2 : ∀ i, ∃ A : Set (NodedSurface.sigma X.Y).S, A ∈ 𝓝 (placeOf Φ Φb (y i)) ∧ A ⊆ (P i)ᶜ ∩ (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ ∧ IsCompact A := fun i =>
    local_compact_nhds (inter_mem ((hPc i).isClosed.isOpen_compl.mem_nhds (hPoff i)) (hZ.isOpen_compl.mem_nhds (placeOf_notMem Φ Φb (hy i))))
  choose A hA hAP hAc using h2
  have h3 : ∀ i, ∃ B, IsCompact B ∧ P i ⊆ interior B ∧ B ⊆ (A i)ᶜ ∩ (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ := fun i => by
    refine exists_compact_between (hPc i) ((hAc i).isClosed.isOpen_compl.inter hZ.isOpen_compl) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨fun h => (hAP i h).1 ⟨z, hz, rfl⟩, placeOf_notMem Φ Φb (hKN i hz.1).2⟩
  choose B hBc hPB hBA using h3
  have hlc : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
  let M : ι → Set (NodedSurface.sigma X.Y).S := fun i => connectedComponentIn (interior (A i)) (placeOf Φ Φb (y i))
  have hM0 : ∀ i, placeOf Φ Φb (y i) ∈ M i := fun i => mem_connectedComponentIn (mem_interior_iff_mem_nhds.2 (hA i))
  have hMA : ∀ i, M i ⊆ A i := fun i => (connectedComponentIn_subset _ _).trans interior_subset
  -- the test
  obtain ⟨𝒩, h𝒩⟩ := exists_nearTest (Z := fun b => NodedSurface.sigma (Xb b).Y) (S := NodedSurface.sigma X.Y) (N := fun b => (Xb b).B.punct ∪ (NodedSurface.sigma (Xb b).Y).nodalPts) (r := pieceRel Φ Φb)
    (fun i : ι ⊕ ι => i.elim (fun i => {y i}) fun i => Sigma.mk (y i).1 '' S i) (fun i => i.elim M fun i => interior (B i))
    (fun i => by
      rcases i with i | i
      · exact isCompact_singleton
      · exact (hSc i).image (continuous_sigmaMk (σ := fun b => (NodedSurface.sigma (Xb b).Y).S)))
    (fun i z hz => by
      rcases i with i | i
      · rw [mem_singleton_iff.1 hz]; exact hy i
      · obtain ⟨z, hz, rfl⟩ := hz; exact (hKN i hz.1).2)
    (fun i => by
      rcases i with i | i
      · exact isOpen_interior.connectedComponentIn
      · exact isOpen_interior)
    (fun i z hz s hs => by
      rcases i with i | i
      · rw [(pieceRel_iff Φ Φb _ _ _).1 hs, mem_singleton_iff.1 hz]; exact hM0 i
      · obtain ⟨z, hz, rfl⟩ := hz
        rw [(pieceRel_iff Φ Φb _ _ _).1 hs]; exact hPB i ⟨z, hz, rfl⟩)
  have h4 : ∀ i, _ := fun i => exists_depth_dom (ρ := ρ) (y i).1 (hcore i) σ
  choose L₀ hL₀ using h4
  obtain ⟨L₁, hL₁⟩ := (Set.finite_range L₀).bddAbove
  refine ⟨L₁, fun b => {q | ∀ i, ∀ h : (y i).1 = b, K i ⊆ MultiDisks.dom (Xb (y i).1).𝓕.𝔅.𝒟 (gluePar (h ▸ q : (Xb (y i).1).Sp 0).1)}, fun b => eventually_all.2 fun i => ?_, 𝒩, ?_⟩
  · by_cases h : (y i).1 = b
    · subst h
      exact (eventually_injOn_pr (hcore i)).mono fun q hq _ => hq.1
    · exact Eventually.of_forall fun q h' => absurd h' h
  filter_upwards [eventually_all.2 fun i => eventually_injOn_pr (X := X) (K := A i ∪ B i) ⟨(hAc i).union (hBc i), fun z hz => hz.elim (fun h => (hAP i h).2) fun h => (hBA i h).2⟩] with x hxi hx L hL α Ψ₀ q hq β Ψ db D N' hqU hr hE hD i
  obtain ⟨k1, k2⟩ := hxi i
  have k3 : K i ⊆ MultiDisks.dom (Xb (y i).1).𝓕.𝔅.𝒟 (gluePar (q (y i).1).1) := hqU (y i).1 i rfl
  have k4 : ∀ z ∈ K i, pieceAt Ψ (y i).1 z ∈ D.𝔓.dom (endDiscs D.φ) D.r univ := hL₀ i L ((hL₁ ⟨i, rfl⟩).trans hL) α q hq β Ψ db D N' k3 hr hE
  let f : (NodedSurface.sigma (Xb (y i).1).Y).S → (X.glued x hx).dom.S := fun z => Ψ₀.φ.φ (D.Θ (pieceAt Ψ (y i).1 z))
  have k5 : ∀ z ∈ K i, Filter.map f (𝓝 z) = 𝓝 (f z) := fun z hz => D.map_nhds_pieceAt Ψ Ψ₀ (k3 hz) (k4 z hz)
  have k6 := h𝒩 (fun y V => ∃ s ∈ V, Ψ₀.φ.φ (D.Θ ⟨y.1, (Ψ y.1).φ.symm.φ ((Xb y.1).pr (q y.1) y.2)⟩) = X.pr x s) hD
  have k7 : X.pr x '' M i ⊆ f '' interior (K i) := by
    refine Perturbation.subset_image_of_isOpenMap (hKc i) (fun z hz => (show ContinuousAt f z from (k5 z hz).le).continuousWithinAt) interior_subset ?_ ?_ ?_ ?_
    · refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [← k5 z (interior_subset hz)]
      exact image_mem_map (isOpen_interior.mem_nhds hz)
    · refine isPreconnected_connectedComponentIn.image _ fun s hs => ContinuousAt.continuousWithinAt ?_
      exact MultiDisks.continuousAt_proj _ (k1 (Or.inl (hMA i hs)))
    · rintro z hz hz' ⟨s, hs, h⟩
      obtain ⟨s', hs', h'⟩ := k6 (Sum.inr i) ⟨(y i).1, z⟩ ⟨z, ⟨hz, hz'⟩, rfl⟩
      have h5 : X.pr x s = X.pr x s' := h.trans h'
      have h6 := k2 (Or.inl (hMA i hs)) (Or.inr (interior_subset hs')) h5
      exact (hBA i (interior_subset hs')).1 (h6 ▸ hMA i hs)
    · obtain ⟨s', hs', h'⟩ := k6 (Sum.inl i) (y i) rfl
      exact ⟨_, ⟨s', hs', h'.symm⟩, (y i).2, mem_interior_iff_mem_nhds.2 (hK i), rfl⟩
  obtain ⟨s, hs, h⟩ := k7 ⟨_, hM0 i, rfl⟩
  have hs := interior_subset hs
  exact ⟨s, (hKN i hs).1, k3 hs, k4 s hs, h⟩

end SFT
