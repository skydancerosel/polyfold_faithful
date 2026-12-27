import SFT.Perturbation.SameShapeThin
import SFT.Perturbation.PlainNear
import SFT.Perturbation.DecompositionFloor
import SFT.Perturbation.ProductPositionCylVarTransition

/-!
# Decompositions near the identity map every part into one floor

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

Let `p` be a building with a partition into parts `b`, and let `D` be an exact decomposition of a building near `p` into buildings `β_b` near the parts. If the part `b` is connected, then `Θ` maps `β_b` into one floor (`Decomposition.IsExact.oneFloor_of_isConn`).
If it is not connected, then `Θ` could map its components to different floors. If `Θ` is near the inclusions of the parts in the compact-open topology, then this does not occur: each component of `β_b` contains a point near a given point of the part `b`, and the part `b` lies in one floor of `p`.

* `exists_free_lower`: the coordinates at the free punctures are bounded below on compact parts of the core.
* `Decomposition.HasRatio.pieceAt_notMem`: compact parts of the cores lie off the discs of the decomposition, if the ratio of the coordinates is large.
* **`exists_oneFloorTest`**: near the centres and near the identity the `β_b` have one floor and no trivial cylinders, and `Θ` maps each of them into one floor.
* `UniqueSurfacesNearId`, **`uniqueNearId_of_surfaces`**: so for `UniqueNearId` only the surfaces have to be compared.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData BuildingData BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. Compact parts of the cores and the discs -/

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

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {ρ : EndStraightening H}

/-- **Compact parts of the cores lie off the discs** of a decomposition whose coordinates at the ends have a large ratio to those of the charts. -/
theorem Decomposition.HasRatio.pieceAt_notMem {L σ : ℝ} {α : Building H 3 (δ.δ 0).δ} {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {d : p.floorPieces → DiscFam δ}
    {D : Decomposition ρ L d β α} (hr : D.HasRatio Ψ σ) {b : p.floorPieces} {K : Set (NodedSurface.sigma (Xb b).Y).S} {η : ℝ} (h1 : ∀ z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos) (ζ : ℂ), ((Xb b).𝓕.𝔅.free z hz).symm ζ ∈ K → η ≤ ‖ζ‖) (hσ : 2 ≤ Real.exp σ * η)
    {y : (NodedSurface.sigma (Xb b).Y).S} (hy : y ∈ K) (hd : y ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar (q b).1)) : ∀ e ∈ freeEnds β, pieceAt Ψ b y ∉ (endDiscs D.φ).D e := by
  intro e he h
  obtain ⟨e, rfl⟩ := exists_endAt Ψ he
  obtain ⟨s, k1, k2, k3⟩ := exists_of_mem_endDiscs h
  obtain ⟨ζ, k4, k5, k6, -⟩ := hr e _ k3
  have k7 : (⟨e.1.1, (D.φ (endAt Ψ e)).symm (D.φ (endAt Ψ e) s)⟩ : Σ b, (β b).dom.S) = ⟨e.1.1, s⟩ := congrArg (Sigma.mk _) ((D.φ (endAt Ψ e)).left_inv k2)
  have k8 : pieceAt Ψ b y = endPt Ψ e ζ := k1.trans (k7.symm.trans k5)
  obtain ⟨⟨b', w⟩, hw⟩ := e
  obtain rfl : b = b' := congrArg Sigma.fst k8
  have hw : w ∈ (Xb b).B.neg ∪ (Xb b).B.pos := hw
  have k10 : (Xb b).pr (q b) y = (Xb b).pr (q b) (((Xb b).𝓕.𝔅.free w hw).symm ζ) := (Ψ b).φ.symm.φ.injective (eq_of_heq (Sigma.mk.inj k8).2)
  have k11 : ((Xb b).𝓕.𝔅.free w hw).symm ζ = y := MultiDisks.eq_of_proj_eq _ (free_symm_dom hw k4.le (q b)) hd k10.symm
  have k12 := h1 w hw ζ (by rw [k11]; exact hy)
  have k13 := mul_le_mul_of_nonneg_left k12 (Real.exp_pos σ).le
  linarith

/-! ## 2. The floors -/

/-- A finite set of points of a closed surface which meets every component and avoids a given finite set. -/
theorem NodedSurface.exists_pts (S : NodedSurface) {N : Set S.S} (hN : N.Finite) : ∃ Z : Set S.S, Z.Finite ∧ (∀ y ∈ Z, y ∉ N) ∧ ∀ y, ∃ z ∈ Z, z ∈ connectedComponent y := by
  have hloc : LocallyConnectedSpace S.S := ChartedSpace.locallyConnectedSpace E2 _
  have ex : ∀ y : S.S, ∃ w ∈ connectedComponent y, w ∉ N := fun y => by
    have := neBot_nhdsNE_surface y
    have h1 : ∀ᶠ w in 𝓝[≠] y, w ∉ N := by
      filter_upwards [nhdsWithin_le_nhds ((hN.subset sdiff_subset : (N \ {y}).Finite).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl), self_mem_nhdsWithin] with w a b h
      exact a ⟨h, b⟩
    obtain ⟨w, a, b⟩ := (h1.and (nhdsWithin_le_nhds (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y))))).exists
    exact ⟨w, b, a⟩
  have hfin : Finite (ConnectedComponents S.S) := by
    have : DiscreteTopology (ConnectedComponents S.S) := inferInstance
    exact finite_of_compact_of_discrete
  let f : ConnectedComponents S.S → S.S := fun κ => (ex κ.out).choose
  refine ⟨range f, finite_range f, ?_, fun y => ⟨f y, mem_range_self _, ?_⟩⟩
  · rintro _ ⟨κ, rfl⟩; exact (ex κ.out).choose_spec.2
  · have h1 : connectedComponent ((y : ConnectedComponents S.S)).out = connectedComponent y := by
      have h2 : ((((y : ConnectedComponents S.S)).out : S.S) : ConnectedComponents S.S) = y := Quotient.out_eq _
      exact ConnectedComponents.coe_eq_coe.1 h2
    exact h1 ▸ (ex ((y : ConnectedComponents S.S)).out).choose_spec.1

/-- The floor of a member of a chart at the points of the domain. -/
theorem ChartData.floor_glued {X : ChartData δ} {x : X.Sp 0} (hx : x ∈ X.O) {s : (NodedSurface.sigma X.Y).S} (hs : s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) : (X.glued x hx).data.floor (X.pr x s) = floorIndex x.1.1 (X.B.floor s) :=
  (isShape_withAngles X.𝓕.𝔅 x.1.2.2).glue_floor (X.𝓕.agrees_parO x) (admissible_withAngles (mem_glueDom hx)) hs

/-- The place of the part `b` lies in the floor of `b`. -/
theorem Perturbation.floor_placeOf (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (b : p.floorPieces) (y : (NodedSurface.sigma (Xb b).Y).S) :
    X.B.floor (placeOf Φ Φb ⟨b, y⟩) = Building.pieceFloor b := by
  have h1 : p.data.floor ((readIso Φ).φ.φ (placeOf Φ Φb ⟨b, y⟩)) = X.B.floor (placeOf Φ Φb ⟨b, y⟩) := (readIso Φ).floor _
  rw [← h1, readIso_placeOf]
  exact Building.floor_of_mem_pieceSet (p.dom.incl_mem (Building.isPart_pieceSet b).clopen _)

variable [CompactSpace Q]

/-- **Near the identity `Θ` maps every part into one floor**, for all sufficiently large scales `σ`, near the centres; and the buildings `β_b` have one floor and no trivial cylinders. The parts need not be connected. -/
theorem exists_oneFloorTest (hρ : IsStraightening ρ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (hXb : ∀ b, (Xb b).IsFull) :
    ∀ᶠ σ : ℝ in atTop, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ (∀ b, ∀ q ∈ U b, ∀ (hq : q ∈ (Xb b).O) {γ : Building H 3 (δ.δ 0).δ}, Building.Iso γ ((Xb b).glued q hq) → γ.IsPlain) ∧
      ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ x in 𝓝 X.center, ∀ (hx : x ∈ X.O) (L : ℝ), 0 < L → ∀ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O)
        (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (d : p.floorPieces → DiscFam δ) (D : Decomposition ρ L d β α) (N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)),
        (∀ b, q b ∈ U b) → D.HasRatio Ψ σ → D.IsExact N → D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ → D.OneFloor := by
  -- one point of every component
  choose Z hZ hZN hZc using fun b => (NodedSurface.sigma (Xb b).Y).exists_pts ((Xb b).hB.finite_punct.union (NodedSurface.sigma (Xb b).Y).finite_nodalPts)
  have hcore : ∀ b, Core (Xb b) (Z b) := fun b => ⟨(hZ b).isCompact, hZN b⟩
  choose η hη h1 using fun b => exists_free_lower (Xb b) (hcore b)
  have hpl : ∀ b, ((Xb b).glued (Xb b).center (Xb b).center_mem).IsPlain := fun b => (Building.isPlain_piece b).iso (Φb b)
  -- the test: the floor, in a compact part of the core
  have hZf : ∀ b, Finite (Z b) := fun b => (hZ b).to_subtype
  have h2 : ∀ i : Σ b, Z b, ∃ K : Set (NodedSurface.sigma X.Y).S, IsCompact K ∧ placeOf Φ Φb ⟨i.1, i.2.1⟩ ∈ interior K ∧ K ⊆ (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ := fun i => by
    have : LocallyCompactSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyCompactSpace E2 _
    exact exists_compact_subset (X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts).isClosed.isOpen_compl (placeOf_notMem Φ Φb (hZN i.1 _ i.2.2))
  choose K hK hKi hKs using h2
  obtain ⟨𝒩, h𝒩⟩ := exists_nearTest (Z := fun b => NodedSurface.sigma (Xb b).Y) (S := NodedSurface.sigma X.Y) (N := fun b => (Xb b).B.punct ∪ (NodedSurface.sigma (Xb b).Y).nodalPts) (r := pieceRel Φ Φb)
    (fun i : Σ b, Z b => {(⟨i.1, i.2.1⟩ : Σ b, (NodedSurface.sigma (Xb b).Y).S)}) (fun i => interior (K i) ∩ {s | X.B.floor s = Building.pieceFloor i.1}) (fun _ => isCompact_singleton)
    (fun i y hy => by rw [mem_singleton_iff.1 hy]; exact hZN i.1 _ i.2.2) (fun i => isOpen_interior.inter (X.hB.isClopen_floor (· = Building.pieceFloor i.1)).isOpen)
    (fun i y hy s hs => by
      rw [mem_singleton_iff.1 hy] at hs
      rw [(pieceRel_iff Φ Φb _ _ _).1 hs]
      exact ⟨hKi i, floor_placeOf Φ Φb i.1 _⟩)
  filter_upwards [eventually_all.2 fun b => (Real.tendsto_exp_atTop.atTop_mul_const (hη b)).eventually_ge_atTop 2] with σ hσ
  refine ⟨fun b => {q | (∀ y ∈ Z b, y ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar q.1)) ∧ ∀ (hq : q ∈ (Xb b).O) {γ : Building H 3 (δ.δ 0).δ}, Building.Iso γ ((Xb b).glued q hq) → γ.IsPlain},
    fun b => ((visible_center' (hcore b)).mono fun q h y hy => (h y hy).1).and ((hXb b).eventually_isPlain (hpl b)), fun b q h => h.2, 𝒩, ?_⟩
  filter_upwards [eventually_all.2 fun i => visible_center' (X := X) (K := K i) ⟨hK i, fun y hy => hKs i hy⟩] with x hxK hx L hL α Ψ₀ q hq β Ψ d D N hU hr hD hI b
  obtain ⟨g, g1, -, g2⟩ := hD.exists_floorFun hL hρ ((hU b).2 (hq b) (Ψ b))
  -- the floor at the chosen points
  have h3 : ∀ z ∈ Z b, g (pieceAt Ψ b z).2 = floorIndex x.1.1 (Building.pieceFloor b) := fun z hz => by
    have hsh : pieceAt Ψ b z ∈ D.shallow (L + 4) := fun e he h => absurd h (hr.pieceAt_notMem (h1 b) (hσ b) hz ((hU b).1 z hz) e he)
    obtain ⟨s, ⟨k1, k2⟩, k3⟩ := h𝒩 (fun y V => ∃ s ∈ V, Ψ₀.φ.φ (D.Θ (pieceAt Ψ y.1 y.2)) = X.pr x s) (fun b j y hy => hI b j y hy) ⟨b, z, hz⟩ _ rfl
    exact (g2 _ hsh).trans ((Ψ₀.floor _).symm.trans ((congrArg (X.glued x hx).data.floor k3).trans ((ChartData.floor_glued hx (hxK ⟨b, z, hz⟩ s (interior_subset k1)).1).trans (congrArg _ k2))))
  have h4 : IsClopen {s : ((Xb b).glued (q b) (hq b)).dom.S | g ((Ψ b).φ.symm.φ s) = floorIndex x.1.1 (Building.pieceFloor b)} :=
    ⟨isClosed_eq (g1.continuous.comp (Ψ b).φ.symm.φ.continuous) continuous_const, (g1.isOpen_fiber _).preimage (Ψ b).φ.symm.φ.continuous⟩
  obtain ⟨W, hW, h5⟩ := exists_clopen_lift ((Xb b).𝓕.agrees_parO (q b)) h4
  refine ⟨floorIndex x.1.1 (Building.pieceFloor b), fun y hy => ?_⟩
  obtain ⟨s, h6, h7⟩ := MultiDisks.exists_rep ((Xb b).𝓕.agrees_parO (q b)) ((Ψ b).φ.φ y)
  obtain ⟨z, hz, hzs⟩ := hZc b s
  have h8 : z ∈ W := (h5 z ((hU b).1 z hz)).1 (h3 z hz)
  have h9 : s ∈ W := hW.connectedComponent_subset h8 (connectedComponent_eq hzs ▸ mem_connectedComponent)
  have h10 := (h5 s h6).2 h9
  rw [h7] at h10
  change g ((Ψ b).φ.symm.φ ((Ψ b).φ.φ y)) = _ at h10
  rw [(Ψ b).φ.symm_φ_apply] at h10
  exact (g2 y hy).symm.trans h10

/-! ## 3. Uniqueness of the decomposition from the uniqueness of the surfaces -/

section Reduction

variable [HasProperEmbedding E Q] (p) (db : p.floorPieces → DiscFam δ)

/-- **The part of `UniqueNearId` which concerns the surfaces**, a statement: the pieces of the two decompositions have isomorphic surfaces, compatibly with the gluing maps and with the coordinates. It is not proved here. The maps of the pieces do not occur in the conclusion. -/
def UniqueSurfacesNearId : Prop :=
  ∀ V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) →
  ∀ (X : ChartData δ) (Xb : p.floorPieces → ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), X.IsFull → (∀ b, (Xb b).IsFull) →
    ∀ᶠ σ in atTop, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop, ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O,
      ∀ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (D : Decomposition stdRho L db β α)
        (α' : Building H 3 (δ.δ 0).δ) (Ψ₀' : Building.Iso α' (X.glued x hx)) (q' : ∀ b, (Xb b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))) (D' : Decomposition stdRho L db β' α'),
        (∀ b, q b ∈ U b) → (∀ b, q' b ∈ U b) → D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) → D'.IsExact (fun b => pullDiscs (Ψ' b) (normDiscs (Xb b) (db b) σ (q' b) (hq' b))) →
        D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ → D'.IsNearId Φ Φb 𝒩 Ψ₀' Ψ' → ∃ F : ∀ b, (β b).dom.Iso (β' b).dom, D.SurfaceIso D' (Ψ₀.trans Ψ₀'.symm) F

variable {p db}

/-- **`UniqueNearId` follows from the statement for the surfaces**, since near the identity `Θ` maps every part into one floor. -/
theorem uniqueNearId_of_surfaces (h : UniqueSurfacesNearId p db) : UniqueNearId p db := by
  intro V hd hV X Xb Φ Φb hX hXb
  filter_upwards [h V hd hV X Xb Φ Φb hX hXb, exists_oneFloorTest isStraightening_stdRho Φ Φb hXb, eventually_all.2 fun b => eventually_isRatio (Xb b) (hd b) ((hd b).invariant _ _ ⟨Φb b⟩ (hV b))] with σ ⟨U, hU, 𝒩, h1⟩ ⟨U₂, hU₂, hpl, 𝒩₂, h2⟩ hR
  refine ⟨fun b => U b ∩ (U₂ b ∩ {q | ∀ z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), IsRatio (Xb b) (db b) σ hz q}), fun b => inter_mem (hU b) (inter_mem (hU₂ b) (hR b)), 𝒩.union 𝒩₂, ?_⟩
  filter_upwards [h1, eventually_gt_atTop 0] with L h3 hL
  filter_upwards [h3, h2] with x h4 h5 hx α Ψ₀ q hq β Ψ D α' Ψ₀' q' hq' β' Ψ' D' a1 a2 a3 a4 a5 a6
  obtain ⟨F, T⟩ := h4 hx α Ψ₀ q hq β Ψ D α' Ψ₀' q' hq' β' Ψ' D' (fun b => (a1 b).1) (fun b => (a2 b).1) a3 a4 a5.left a6.left
  exact Decomposition.exists_equiv T a3 hL isStraightening_stdRho commutesRotation_stdRho (fun b => hpl b _ (a1 b).2.1 (hq b) (Ψ b)) (fun b => hpl b _ (a2 b).2.1 (hq' b) (Ψ' b))
    (h5 hx L hL α Ψ₀ q hq β Ψ db D _ (fun b => (a1 b).2.1) (fun e w hw => Decomposition.exists_ratio_end a3 (fun b => (a1 b).2.2) e hw) a3 a5.right)

end Reduction

end SFT
