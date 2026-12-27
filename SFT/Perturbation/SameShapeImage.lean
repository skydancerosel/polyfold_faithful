import SFT.Perturbation.SameShapePairs

/-!
# The image and the marked points of a decomposition near the identity

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

* `HasPoints`: every component of a piece contains a point whose image is not on a trivial cylinder; `exists_points`: this holds near the identity.
* **`IsNearDec.mem_R_iff`**: the image `R` of `Θ` is the union of the components which are not trivial cylinders.
* **`exists_markTest`**: the marked points of the pieces go to the marked points at their places.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric Relation
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}

/-! ## 1. Points in the components -/

/-- In a surface every nonempty open set contains points outside a finite set. -/
theorem exists_notMem_finite {S : NodedSurface} {F U : Set S.S} (hF : F.Finite) (hU : IsOpen U) {y : S.S} (hy : y ∈ U) : ∃ s ∈ U, s ∉ F := by
  have h1 : (𝓝[≠] y).NeBot := by
    exact neBot_nhdsNE_surface y
  have h2 : U \ (F \ {y}) ∈ 𝓝 y := (hU.sdiff (hF.subset sdiff_subset).isClosed).mem_nhds ⟨hy, fun h => h.2 rfl⟩
  obtain ⟨s, hs, hs'⟩ := (h1.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds h2) self_mem_nhdsWithin))
  exact ⟨s, hs.1, fun h => hs.2 ⟨h, hs'⟩⟩

/-- **Finitely many points in the components of the surface of a chart**, off the punctures and the nodal points. -/
theorem exists_componentPoints (X : ChartData δ) : ∃ T : Finset (NodedSurface.sigma X.Y).S, (∀ s ∈ T, s ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) ∧ ∀ y, ∃ s ∈ T, s ∈ connectedComponent y := by
  classical
  have : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
  have hF : (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts).Finite := X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts
  choose s h1 h2 using fun y : (NodedSurface.sigma X.Y).S => exists_notMem_finite hF (isOpen_connectedComponent (x := y)) mem_connectedComponent
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun y : (NodedSurface.sigma X.Y).S => connectedComponent y) (fun y => isOpen_connectedComponent) fun y _ => mem_iUnion.2 ⟨y, mem_connectedComponent⟩
  refine ⟨T.image s, fun z hz => ?_, fun y => ?_⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hz
    exact h2 y
  · obtain ⟨z, hz, h3⟩ := mem_iUnion₂.1 (hT (mem_univ y))
    exact ⟨s z, Finset.mem_image_of_mem _ hz, connectedComponent_eq h3 ▸ h1 z⟩

variable {ρ : EndStraightening H} {L σ ε₀ : ℝ} {db : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {x : X.Sp 0} {hx : x ∈ X.O} {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O}

/-- **Every component of a piece contains a point whose image does not lie on a trivial cylinder.** -/
def HasPoints (D : Decomposition ρ L db β α) (Ψ₀ : Building.Iso α (X.glued x hx)) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) : Prop :=
  ∀ b (y : (NodedSurface.sigma (Xb b).Y).S), ∃ s ∈ connectedComponent y, s ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar (q b).1) ∧ ∃ s', ¬ X.B.IsTrivialCyl s' ∧ s' ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) ∧ Ψ₀.φ.φ (D.Θ (pieceAt Ψ b s)) = X.pr x s'

theorem exists_points (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) :
    ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ x in 𝓝 X.center, ∀ (hx : x ∈ X.O) (L : ℝ) (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O)
      (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (db : p.floorPieces → DiscFam δ) (D : Decomposition ρ L db β α), (∀ b, q b ∈ U b) → D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ → HasPoints D Ψ₀ Ψ := by
  have : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
  have : LocallyCompactSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyCompactSpace E2 _
  choose T hT hT' using fun b => exists_componentPoints (Xb b)
  let ι := Σ b, T b
  let pt : ι → Σ b, (NodedSurface.sigma (Xb b).Y).S := fun i => ⟨i.1, i.2.1⟩
  -- compact neighbourhoods of the places
  have h1 : ∀ i : ι, ∃ K : Set (NodedSurface.sigma X.Y).S, IsCompact K ∧ placeOf Φ Φb (pt i) ∈ interior K ∧ K ⊆ (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ ∩ connectedComponent (placeOf Φ Φb (pt i)) := fun i =>
    exists_compact_subset ((X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts).isClosed.isOpen_compl.inter isOpen_connectedComponent) ⟨placeOf_notMem Φ Φb (hT i.1 _ i.2.2), mem_connectedComponent⟩
  choose K hK hKi hKs using h1
  obtain ⟨𝒩, h𝒩⟩ := exists_nearTest (Z := fun b => NodedSurface.sigma (Xb b).Y) (S := NodedSurface.sigma X.Y) (N := fun b => (Xb b).B.punct ∪ (NodedSurface.sigma (Xb b).Y).nodalPts) (r := pieceRel Φ Φb)
    (fun i : ι => {pt i}) (fun i => interior (K i)) (fun i => isCompact_singleton) (fun i y hy => by rw [mem_singleton_iff.1 hy]; exact hT i.1 _ i.2.2) (fun i => isOpen_interior)
    (fun i y hy s hs => by
      rw [mem_singleton_iff.1 hy] at hs
      rw [(pieceRel_iff Φ Φb _ _ _).1 hs]; exact hKi i)
  refine ⟨fun b => {q | q ∈ (Xb b).O → ∀ s ∈ T b, s ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar q.1)}, fun b => ?_, 𝒩, ?_⟩
  · filter_upwards [visible_center (X := Xb b) (K := (T b : Set _)) ⟨(T b).finite_toSet.isCompact, fun s hs => hT b s hs⟩] with q h2 hq s hs using (h2 hq s hs).1
  · have h2 : ∀ i : ι, ∀ᶠ x in 𝓝 X.center, x ∈ X.O → ∀ y ∈ K i, y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) := fun i =>
      (visible_center (X := X) (K := K i) ⟨hK i, fun y hy => (hKs i hy).1⟩).mono fun x h hx y hy => (h hx y hy).1
    filter_upwards [eventually_all.2 h2] with x h3 hx L α Ψ₀ q hq β Ψ db D hqU hD b y
    obtain ⟨s, hs, hsy⟩ := hT' b y
    obtain ⟨s', h4, h5⟩ := h𝒩 (fun y V => ∃ s ∈ V, Ψ₀.φ.φ (D.Θ ⟨y.1, (Ψ y.1).φ.symm.φ ((Xb y.1).pr (q y.1) y.2)⟩) = X.pr x s) hD ⟨b, s, hs⟩ _ rfl
    have h6 := interior_subset h4
    refine ⟨s, hsy, hqU b (hq b) s hs, s', fun h7 => placeOf_not_trivial Φ Φb ⟨b, s⟩ (h7.of_mem ?_), h3 _ hx _ h6, h5⟩
    exact connectedComponent_eq (hKs _ h6).2 ▸ mem_connectedComponent

/-! ## 2. The image -/

namespace IsNearDec

variable {D : Decomposition ρ L db β α} {Ψ₀ : Building.Iso α (X.glued x hx)} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)} (h : IsNearDec Φ Φb σ ε₀ D Ψ₀ Ψ N)
include h

/-- The points of the disc at `e` with small coordinate lie in the connected set at `e`. -/
theorem mem_neck {e : chartEnds Xb} {z : Σ b, (β b).dom.S} (hz : z ∈ (endDiscs D.φ).D (endAt Ψ e)) (h1 : ‖(endDiscs D.φ).h (endAt Ψ e) z‖ < 2.2 * Real.exp σ * (baseRad σ * 5 ^ 1))
    (hd : z ∈ D.𝔓.dom (endDiscs D.φ) (D.r * Real.exp (-2 * Real.pi * (L + 4))) univ) : Ψ₀.φ.φ (D.Θ z) ∈ h.necks.M e := by
  have hN := h.neckData
  obtain ⟨w, hw, rfl⟩ := hN.k_onto e z hz
  have h2 := (hN.k_mem e w hw).2
  by_cases h3 : w ∈ hN.ann e
  · exact Or.inl ⟨_, ⟨w, h3, rfl⟩, rfl⟩
  have h4 : (endAt Ψ e ∈ D.𝔓.A ∧ D.𝔓.c (endAt Ψ e) ≠ 0) ∧ ‖w‖ < √‖D.𝔓.c (endAt Ψ e)‖ := by
    by_contra h4
    exact h3 ⟨h2 ▸ h1, fun h5 => not_lt.1 fun h6 => h4 ⟨h5, h6⟩⟩
  obtain ⟨hg, h4⟩ := h4
  have a2 := hd.2 _ hg.1 hg.2 hz
  obtain ⟨u, b1, b2, b3⟩ := hN.glue.exists_partner hN.r_lt_one.le hg.1 a2
  have h8 := hN.c_lt hg.1
  have h9 := Real.mul_self_sqrt (norm_nonneg (D.𝔓.c (endAt Ψ e)))
  have h10 : 0 < √‖D.𝔓.c (endAt Ψ e)‖ := Real.sqrt_pos.2 (norm_pos_iff.2 hg.2)
  have h11 := hN.ε_partner hg
  have b4 : Ψ₀.φ.φ (D.Θ u) = Ψ₀.φ.φ (D.Θ ⟨e.1.1, (D.φ (endAt Ψ e)).symm w⟩) := by
    have b5 : √‖D.𝔓.c (endAt Ψ e)‖ < ‖(endDiscs D.φ).h (D.𝔓.σ (endAt Ψ e)) u‖ := by
      have c1 := congrArg norm b2
      rw [norm_mul, h2] at c1
      by_contra c2
      push Not at c2
      have c3 := mul_le_mul h4.le c2 (norm_nonneg _) h10.le
      have c4 : ‖w‖ * ‖(endDiscs D.φ).h (D.𝔓.σ (endAt Ψ e)) u‖ ≤ ‖w‖ * √‖D.𝔓.c (endAt Ψ e)‖ := mul_le_mul_of_nonneg_left c2 (norm_nonneg _)
      have c5 := mul_lt_mul_of_pos_right h4 h10
      linarith
    refine ((hN.glue.eq_iff _ hd u ⟨mem_univ _, fun x hx hc hux => ?_⟩).2 (Or.inr ⟨_, hg.1, hg.2, ⟨hz, by rw [h2]; exact h4.trans h8⟩, ⟨b1, b3⟩, b2⟩)).symm
    obtain rfl := hN.glue.discs.disj _ (hN.glue.pairs.mem _ hg.1) _ hx u b1 hux
    rw [hN.glue.pairs.c_σ _ hg.1]
    have := mul_lt_mul'' h8 b5 h10.le h10.le
    linarith
  rw [← b4]
  rw [← h11] at b1 b3
  obtain ⟨v, hv, rfl⟩ := hN.k_onto _ u b1
  refine Or.inr ⟨_, ⟨v, ⟨?_, fun _ => ?_⟩, rfl⟩, rfl⟩
  · rw [(hN.k_mem _ v hv).2] at b3
    have h7 := hN.r_lt
    have h12 := hN.r_pos
    have h13 : 2.2 * Real.exp σ * (baseRad σ * 5 ^ 1) = 11 * (Real.exp σ * baseRad σ) := by ring
    rw [h13]; linarith
  · rw [h11, hN.glue.pairs.c_σ _ hg.1]
    have c1 := congrArg norm b2
    rw [← h11, norm_mul, h2, (hN.k_mem _ v hv).2] at c1
    by_contra c2
    push Not at c2
    have c4 : ‖w‖ * ‖v‖ ≤ ‖w‖ * √‖D.𝔓.c (endAt Ψ e)‖ := mul_le_mul_of_nonneg_left c2.le (norm_nonneg _)
    have c5 := mul_lt_mul_of_pos_right h4 h10
    linarith

/-- The points over a clopen set which avoids the thin sets form a clopen set. -/
theorem isClopen_preimage {W : Set (X.glued x hx).dom.S} (hW : IsClopen W) (hd : ∀ e, Disjoint W (X.pr x '' thinSet Φ Φb σ 1 e)) :
    IsClopen {y | y ∈ D.𝔓.dom (endDiscs D.φ) (D.r * Real.exp (-2 * Real.pi * (L + 4))) univ ∧ Ψ₀.φ.φ (D.Θ y) ∈ W} := by
  have hN := h.neckData
  have ho := hN.cont.isOpen_inter_preimage hN.isOpen_dom hW.isOpen
  refine ⟨⟨?_⟩, ho⟩
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  by_cases hyd : y ∈ D.𝔓.dom (endDiscs D.φ) (D.r * Real.exp (-2 * Real.pi * (L + 4))) univ
  · filter_upwards [(hN.cont.isOpen_inter_preimage hN.isOpen_dom hW.compl.isOpen).mem_nhds ⟨hyd, fun h1 => hy ⟨hyd, h1⟩⟩] with z hz h1 using hz.2 h1.2
  · have h1 : ∃ e ∈ D.𝔓.A, D.𝔓.c e ≠ 0 ∧ y ∈ (endDiscs D.φ).D e ∧ D.r * Real.exp (-2 * Real.pi * (L + 4)) * ‖(endDiscs D.φ).h e y‖ ≤ ‖D.𝔓.c e‖ := by
      by_contra h1
      push Not at h1
      exact hyd ⟨mem_univ _, fun e he hc hye => h1 e he hc hye⟩
    obtain ⟨e, he, hc, hye, h2⟩ := h1
    obtain ⟨e, rfl⟩ := hN.ε_onto e he
    set t := 2.2 * Real.exp σ * (baseRad σ * 5 ^ 1) with ht
    have h3 : ‖(endDiscs D.φ).h (endAt Ψ e) y‖ < t := by
      have h4 := hN.glue.pairs.c_lt _ he
      have h5 := hN.r_pos
      have h6 : ‖(endDiscs D.φ).h (endAt Ψ e) y‖ < D.r * Real.exp (-2 * Real.pi * (L + 4)) := by
        rw [sq] at h4
        exact lt_of_mul_lt_mul_left (h2.trans_lt h4) h5.le
      have h7 := hN.r_lt
      have h8 := mul_pos (Real.exp_pos σ) (baseRad_pos σ)
      have h9 : t = 11 * (Real.exp σ * baseRad σ) := by rw [ht]; ring
      linarith
    have h4 : IsOpen {z | z ∈ (endDiscs D.φ).D (endAt Ψ e) ∧ ‖(endDiscs D.φ).h (endAt Ψ e) z‖ < t} := (hN.cont_h e).norm.isOpen_inter_preimage (hN.isOpen_D e) isOpen_Iio
    filter_upwards [h4.mem_nhds ⟨hye, h3⟩] with z hz h5
    have h7 := h.mem_neck hz.1 hz.2 h5.1
    have h8 := (h.necks.conn_M e).subset_isClopen hW ⟨_, h7, h5.2⟩
    obtain ⟨v, h9, h10⟩ := h.necks.meets e
    exact disjoint_left.1 (hd e) (h8 h10) h9

variable [CompactSpace Q]

/-- **The image of `Θ`** consists of the components which are not trivial cylinders. -/
theorem mem_R_iff (hP : HasPoints D Ψ₀ Ψ) (t : α.dom.S) : t ∈ D.R ↔ ¬ α.data.IsTrivialCyl t := by
  refine ⟨fun ht htr => ?_, fun ht => not_not.1 fun h1 => ht (D.rest t h1)⟩
  have : LocallyConnectedSpace (X.glued x hx).dom.S := ChartedSpace.locallyConnectedSpace E2 _
  have htr' : (X.glued x hx).data.IsTrivialCyl (Ψ₀.φ.φ t) := (Building.isTrivialCyl_iso Ψ₀ t).2 htr
  obtain ⟨⟨b, y⟩, hy, h1⟩ := (h.neckData.glue.onto _).1 (mem_image_of_mem _ ht)
  have hW : IsClopen (connectedComponent (Ψ₀.φ.φ t)) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have h2 := h.isClopen_preimage hW fun e => h.centre.disjoint_trivial htr' (by norm_num) e
  set W₁ := {y | y ∈ D.𝔓.dom (endDiscs D.φ) (D.r * Real.exp (-2 * Real.pi * (L + 4))) univ ∧ Ψ₀.φ.φ (D.Θ y) ∈ connectedComponent (Ψ₀.φ.φ t)} with hW₁
  have h3 : IsClopen {s : ((Xb b).glued (q b) (hq b)).dom.S | (⟨b, (Ψ b).φ.symm.φ s⟩ : Σ b, (β b).dom.S) ∈ W₁} := h2.preimage (continuous_sigmaMk.comp (Ψ b).φ.symm.φ.continuous)
  obtain ⟨W, h4, h5⟩ := exists_clopen_lift ((Xb b).𝓕.agrees_parO (q b)) h3
  obtain ⟨y', h6, h7⟩ := MultiDisks.exists_rep ((Xb b).𝓕.agrees_parO (q b)) ((Ψ b).φ.φ y)
  have h8 : y' ∈ W := by
    refine (h5 y' h6).1 ?_
    rw [h7]
    change (⟨b, (Ψ b).φ.symm.φ ((Ψ b).φ.φ y)⟩ : Σ b, (β b).dom.S) ∈ W₁
    rw [(Ψ b).φ.symm_φ_apply]
    exact ⟨hy, h1 ▸ mem_connectedComponent⟩
  obtain ⟨s, h9, h10, s', a1, a2, a3⟩ := hP b y'
  have h11 : pieceAt Ψ b s ∈ W₁ := (h5 s h10).2 (h4.connectedComponent_subset h8 h9)
  have h12 : X.pr x s' ∈ connectedComponent (Ψ₀.φ.φ t) := a3 ▸ h11.2
  obtain ⟨W', b1, b2⟩ := exists_clopen_lift (X.𝓕.agrees_parO x) hW
  exact a1 ((ChartData.trivial_iff_glued hx h.centre.area b1 hW b2).1 (fun ζ hζ => htr'.of_mem hζ) s' ((b2 s' a2).1 h12))

end IsNearDec

/-! ## 3. The marked points -/

/-- **The marked points of the pieces go to the marked points at their places.** -/
theorem exists_markTest (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) :
    ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ x in 𝓝 X.center, ∀ (hx : x ∈ X.O) (L : ℝ) (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O)
      (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (db : p.floorPieces → DiscFam δ) (D : Decomposition ρ L db β α) (N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)), D.IsExact N → D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ →
        ∀ b, ∀ m ∈ (Xb b).B.mark, Ψ₀.φ.φ (D.Θ (pieceAt Ψ b m)) = X.pr x (placeOf Φ Φb ⟨b, m⟩) := by
  have : LocallyCompactSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyCompactSpace E2 _
  have hfin : ∀ b, Finite (Xb b).B.mark := fun b => (Xb b).hB.finite_mark.to_subtype
  let ι := Σ b, (Xb b).B.mark
  let pt : ι → Σ b, (NodedSurface.sigma (Xb b).Y).S := fun i => ⟨i.1, i.2.1⟩
  have hoff : ∀ i : ι, i.2.1 ∉ (Xb i.1).B.punct ∪ (NodedSurface.sigma (Xb i.1).Y).nodalPts := fun i h => by
    have hB := (Xb i.1).hB
    have hn : i.2.1 ∉ (NodedSurface.sigma (Xb i.1).Y).nodalPts := disjoint_left.1 hB.free_nodal (Or.inl (Or.inr i.2.2))
    rcases h with ((h | ⟨_, h⟩) | (h | ⟨_, h⟩)) | h
    · exact disjoint_left.1 hB.mark_pos i.2.2 h
    · exact hn ⟨_, h.1, Sym2.mem_mk_left _ _⟩
    · exact disjoint_left.1 hB.neg_mark h i.2.2
    · exact hn ⟨_, h.1, Sym2.mem_mk_right _ _⟩
    · exact hn h
  have h1 : ∀ i : ι, ∃ K : Set (NodedSurface.sigma X.Y).S, IsCompact K ∧ placeOf Φ Φb (pt i) ∈ interior K ∧ K ⊆ ((X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) ∪ (X.B.mark \ {placeOf Φ Φb (pt i)}))ᶜ := fun i =>
    exists_compact_subset ((X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts).union (X.hB.finite_mark.subset sdiff_subset)).isClosed.isOpen_compl fun h => h.elim (placeOf_notMem Φ Φb (hoff i)) fun h => h.2 rfl
  choose K hK hKi hKs using h1
  obtain ⟨𝒩, h𝒩⟩ := exists_nearTest (Z := fun b => NodedSurface.sigma (Xb b).Y) (S := NodedSurface.sigma X.Y) (N := fun b => (Xb b).B.punct ∪ (NodedSurface.sigma (Xb b).Y).nodalPts) (r := pieceRel Φ Φb)
    (fun i : ι => {pt i}) (fun i => interior (K i)) (fun i => isCompact_singleton) (fun i y hy => by rw [mem_singleton_iff.1 hy]; exact hoff i) (fun i => isOpen_interior)
    (fun i y hy s hs => by
      rw [mem_singleton_iff.1 hy] at hs
      rw [(pieceRel_iff Φ Φb _ _ _).1 hs]; exact hKi i)
  refine ⟨𝒩, ?_⟩
  have h2 : ∀ i : ι, ∀ᶠ x in 𝓝 X.center, x ∈ X.O → ∀ y ∈ K i, y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) := fun i =>
    (visible_center (X := X) (K := K i) ⟨hK i, fun y hy h => hKs i hy (Or.inl h)⟩).mono fun x h hx y hy => (h hx y hy).1
  filter_upwards [eventually_all.2 h2] with x h3 hx L α Ψ₀ q hq β Ψ db D N hN hD b m hm
  obtain ⟨s, h4, h5⟩ := h𝒩 (fun y V => ∃ s ∈ V, Ψ₀.φ.φ (D.Θ ⟨y.1, (Ψ y.1).φ.symm.φ ((Xb y.1).pr (q y.1) y.2)⟩) = X.pr x s) hD ⟨b, m, hm⟩ _ rfl
  have h6 := interior_subset h4
  have h7 : (pieceAt Ψ b m).2 ∈ (β b).data.mark := by
    refine ((Ψ b).mem_mark _).1 ?_
    have e1 : (Ψ b).φ.φ (pieceAt Ψ b m).2 = (Xb b).pr (q b) m := apply_pieceAt Ψ b m
    rw [e1]
    exact mem_image_of_mem _ hm
  have h8 : Ψ₀.φ.φ (D.Θ (pieceAt Ψ b m)) ∈ X.pr x '' X.B.mark := (Ψ₀.mem_mark _).2 ((hN.mark _).2 ⟨b, _, h7, rfl⟩)
  obtain ⟨m', h9, h10⟩ := h8
  have h11 : m' = s := MultiDisks.eq_of_proj_eq _ (X.𝓕.𝔅.free_subset_core (gluePar x.1) (Or.inl (Or.inr h9))) (h3 _ hx _ h6) (h10.trans h5)
  subst h11
  have h12 : m' = placeOf Φ Φb ⟨b, m⟩ := by
    by_contra h12
    exact hKs _ h6 (Or.inr ⟨h9, h12⟩)
  exact h12 ▸ h5

end SFT
