import SFT.Perturbation.UniqueSurfacesPoints

/-!
# The pieces with the test points

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 3.

* `JoinedDomain.regular`: a point of `W_i` which is neither a nodal point nor an end comes from a point of a piece which is neither a puncture nor a nodal point; `JoinedDomain.exists_regular`: there are such points.
* `JoinedFamily.Anchored`: isomorphisms `θ_b` of the pieces with the members of the families which are compatible with finitely many points of the `W_i`, and points near them whose places in `Ψ(x)` do not depend on the decomposition.
* **`JoinedFamily.exists_anchored`**: they exist for all exact decompositions near the identity of large depth.
* `JoinedFamily.eventually_change`: the coordinate changes at the ends for pieces near the centres.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ}
  {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}
  {ρ : EndStraightening H} {L σ : ℝ} {d : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}
  {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O}

section Regular

variable {D : JoinedDomain (fun b => (Xb b).B) (Joined Φb)}

/-- The punctures of a building with one floor. -/
theorem punct_of_top (Y : ChartData δ) (h : Y.B.top = 0) : Y.B.punct ⊆ Y.B.neg ∪ Y.B.pos := by
  have hfl : ∀ z, Y.B.floor z = 0 := fun z => Nat.le_zero.1 ((Y.hB.floor_le z).trans_eq h)
  rintro x ((h1 | ⟨w, h1⟩) | (h1 | ⟨w, h1⟩))
  · exact Or.inr h1
  · have := h1.2; rw [hfl, hfl] at this; omega
  · exact Or.inl h1
  · have := h1.2; rw [hfl, hfl] at this; omega

/-- **A point of `W_i` which is neither a nodal point nor an end** comes from a point of a piece which is neither a puncture nor a nodal point. -/
theorem JoinedDomain.regular (htop : ∀ b, (Xb b).B.top = 0) {i : D.I₀} {t : (D.W i).S} (ht : t ∉ nodalPts (D.W i)) (he : D.pre ⟨i, t⟩ ∉ chartEnds Xb) :
    (D.pre ⟨i, t⟩).2 ∉ (Xb (D.pre ⟨i, t⟩).1).B.punct ∪ (NodedSurface.sigma (Xb (D.pre ⟨i, t⟩).1).Y).nodalPts := by
  rintro (h | ⟨e, h1, h2⟩)
  · exact he (punct_of_top _ (htop _) h)
  · obtain ⟨y', rfl⟩ := Sym2.mem_iff_exists.1 h2
    have h3 := (D.nodes _ _ _ _).2 (Or.inl ⟨rfl, h1⟩)
    obtain ⟨i', y, h4, -⟩ := mem_nodes_sigma.1 h3
    replace h4 := (D.pre_spec ⟨i, t⟩).symm.trans h4
    obtain ⟨rfl, h5⟩ := Sigma.mk.inj h4
    exact ht ((eq_of_heq h5) ▸ y.2)

theorem JoinedDomain.exists_regular (i : D.I₀) : ∃ t : (D.W i).S, t ∉ nodalPts (D.W i) ∧ D.pre ⟨i, t⟩ ∉ chartEnds Xb := by
  have hf : (chartEnds Xb).Finite := by
    have h1 : chartEnds Xb = ⋃ b, Sigma.mk b '' ((Xb b).B.neg ∪ (Xb b).B.pos) := by
      ext ⟨b, z⟩; simp only [mem_iUnion, mem_image]
      exact ⟨fun h => ⟨b, z, h, rfl⟩, by rintro ⟨b', z', h, h2⟩; obtain ⟨rfl, h3⟩ := Sigma.mk.inj h2; exact (eq_of_heq h3) ▸ h⟩
    rw [h1]
    exact finite_iUnion fun b => ((Xb b).hB.finite_neg.union (Xb b).hB.finite_pos).image _
  have hb : (nodalPts (D.W i) ∪ (fun t => D.pre ⟨i, t⟩) ⁻¹' chartEnds Xb).Finite :=
    (finite_nodalPts (D.W i)).union (hf.preimage fun t _ t' _ h => eq_of_heq (Sigma.mk.inj (D.pre_injective h)).2)
  obtain ⟨t₀⟩ : Nonempty (D.W i).S := inferInstance
  have : NeBot (𝓝[≠] t₀) := neBot_nhdsNE_surface (X := ofNodal (D.W i)) t₀
  obtain ⟨t, ht⟩ := ((infinite_of_mem_nhds t₀ univ_mem).sdiff hb).nonempty
  exact ⟨t, fun h => ht.2 (Or.inl h), fun h => ht.2 (Or.inr h)⟩

end Regular

namespace JoinedFamily

variable {D : JoinedDomain (fun b => (Xb b).B) (Joined Φb)}

/-- **The coordinate changes at the ends** fix `0` and are continuous there, for pieces near the centres. -/
theorem eventually_change (𝓙 : JoinedFamily D) (tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b)) : ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∀ q : ∀ b, (Xb b).Sp 0, (∀ b, q b ∈ U b) →
    ∀ e : chartEnds Xb, 𝓙.endChange tr q e 0 = 0 ∧ ContinuousAt (𝓙.endChange tr q e) 0 := by
  have key : ∀ b, ∀ᶠ q₀ in 𝓝 (Xb b).center, ∀ z : ↥((Xb b).B.neg ∪ (Xb b).B.pos), (tr b).f z.1 ((Xb b).𝓕.famPar q₀ z.1.1, 0) = 0 ∧ ContinuousAt (fun ζ => (tr b).f z.1 ((Xb b).𝓕.famPar q₀ z.1.1, ζ)) 0 := fun b => by
    have : Finite ↥((Xb b).B.neg ∪ (Xb b).B.pos) := ((Xb b).hB.finite_neg.union (Xb b).hB.finite_pos).to_subtype
    refine eventually_all.2 fun z => ?_
    obtain ⟨h1, h2, -⟩ := (tr b).hol z.1 z.2
    have t := (Xb b).𝓕.tendsto_famPar (hB := (Xb b).hB) (Xb b).v₀ z.1.1
    refine (t.eventually h2).and ((t.eventually (eventually_slices h1.holo)).mono fun q₀ h => (h.self_of_nhds : DifferentiableAt ℂ (fun ζ => (tr b).f z.1 (_, ζ)) 0).continuousAt)
  exact ⟨fun b => {q₀ | ∀ z : ↥((Xb b).B.neg ∪ (Xb b).B.pos), _}, key, fun q hq e => hq e.1.1 ⟨e.1.2, e.2⟩⟩

/-- **The isomorphisms of the pieces, with test points.** `t_s` are points of the `W_i` with neighbourhoods `C_s`; `U_s` are the neighbourhoods of the points in the pieces, `y_s` their places in the surface of `X`. -/
structure Anchored (𝓙 : JoinedFamily D) (tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b)) (j : ∀ b, ∀ o : ParOf (Xb b), (NodedSurface.sigma (Xb b).Y).S → (multi ((𝓙.𝓕' b).T.member (parMap (tr b).μ o))).S) {ι : Type} {i : ι → D.I₀} (k : ∀ s, 𝓙.Idx (i s)) (U : ∀ s, Set ((Xb (k s).b).Y (k s).c).S) (C : ∀ s, Set (D.W (i s)).S)
    (y : ι → (NodedSurface.sigma X.Y).S) {x : X.Sp 0} {hx : x ∈ X.O} (𝔡 : Decomposition ρ L d β α) (Ψ₀ : Building.Iso α (X.glued x hx)) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (θ : ∀ b, (multi ((𝓙.𝓕' b).T.member (𝓙.pieceParam tr q b))).Iso (β b).dom) : Prop where
  piece : ∀ b, (tr b).IsPieceMap (q b) (𝓙.pieceParam tr q b) (fun y => (Ψ b).φ.symm.φ ((Xb b).pr (q b) y)) (θ b)
  rep : ∀ b z, (pieceAt Ψ b z).2 = (θ b).φ (j b ((Xb b).𝓕.famPar (q b)) z)
  resp : ∀ s, 𝓙.Respects tr Ψ θ (i s) (k s) (U s) (C s)
  pt : ∀ s, ∃ w ∈ U s, pieceAt Ψ (k s).b ⟨(k s).c, w⟩ ∈ 𝔡.𝔓.dom (endDiscs 𝔡.φ) 𝔡.r univ ∧ Ψ₀.φ.φ (𝔡.Θ (pieceAt Ψ (k s).b ⟨(k s).c, w⟩)) = X.pr x (y s)

/-- **The isomorphisms of the pieces with test points exist** for exact decompositions near the identity, of large depth. -/
theorem exists_anchored (𝓙 : JoinedFamily D) (tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b)) (htop : ∀ b, (Xb b).B.top = 0) (Φ : Building.Iso p (X.glued X.center X.center_mem)) {ι : Type} [Finite ι] (i : ι → D.I₀) (t : ∀ s, (D.W (i s)).S)
    (ht : ∀ s, t s ∉ nodalPts (D.W (i s))) (he : ∀ s, D.pre ⟨i s, t s⟩ ∉ chartEnds Xb) (C : ∀ s, Set (D.W (i s)).S) (hC : ∀ s, C s ∈ 𝓝 (t s)) (σ : ℝ) :
    ∃ (j : ∀ b, ∀ o : ParOf (Xb b), (NodedSurface.sigma (Xb b).Y).S → (multi ((𝓙.𝓕' b).T.member (parMap (tr b).μ o))).S) (k : ∀ s, 𝓙.Idx (i s)) (U : ∀ s, Set ((Xb (k s).b).Y (k s).c).S) (y : ι → (NodedSurface.sigma X.Y).S) (L₀ : ℝ) (U₀ : ∀ b, Set ((Xb b).Sp 0)),
      (∀ b, U₀ b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ x in 𝓝 X.center, ∀ (hx : x ∈ X.O), ∀ L ≥ L₀, ∀ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O)
        (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (d : p.floorPieces → DiscFam δ) (𝔡 : Decomposition ρ L d β α) (N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)),
        (∀ b, q b ∈ U₀ b) → 𝔡.HasRatio Ψ σ → 𝔡.IsExact N → 𝔡.IsNearId Φ Φb 𝒩 Ψ₀ Ψ → ∃ θ, 𝓙.Anchored tr j k U C y 𝔡 Ψ₀ Ψ θ := by
  choose k z h1 h2 using fun s => 𝓙.exists_idx (i s) (t s)
  have hreg : ∀ s, (⟨(k s).c, z s⟩ : (NodedSurface.sigma (Xb (k s).b).Y).S) ∉ (Xb (k s).b).B.punct ∪ (NodedSurface.sigma (Xb (k s).b).Y).nodalPts := fun s => by
    have h := D.regular htop (ht s) (he s)
    have key : ∀ {e e' : Σ b, (NodedSurface.sigma (Xb b).Y).S}, e = e' → e.2 ∉ (Xb e.1).B.punct ∪ (NodedSurface.sigma (Xb e.1).Y).nodalPts → e'.2 ∉ (Xb e'.1).B.punct ∪ (NodedSurface.sigma (Xb e'.1).Y).nodalPts := by rintro e _ rfl h; exact h
    exact key (h2 s) h
  obtain ⟨U, j, hU, h3⟩ := 𝓙.exists_respects tr i k z (fun s h => hreg s (Or.inr (mem_nodalPts_sigma.2 h))) C fun s => by rw [h1]; exact hC s
  obtain ⟨L₀, U₁, hU₁, 𝒩, h4⟩ := exists_openTest (ρ := ρ) Φ Φb (fun s => (⟨(k s).b, ⟨(k s).c, z s⟩⟩ : Σ b, (NodedSurface.sigma (Xb b).Y).S)) hreg (fun s => Sigma.mk (k s).c '' U s)
    (fun s => (IsOpenEmbedding.sigmaMk (σ := fun c => ((Xb (k s).b).Y c).S)).isOpenMap.image_mem_nhds (hU s)) σ
  refine ⟨j, k, U, fun s => placeOf Φ Φb ⟨(k s).b, ⟨(k s).c, z s⟩⟩, L₀, fun b => U₁ b ∩ {q₀ | _}, fun b => inter_mem (hU₁ b) (h3 b), 𝒩, ?_⟩
  filter_upwards [h4] with x h5 hx L hL α Ψ₀ q hq β Ψ d 𝔡 N hqU hr hE hI
  choose θ a1 a2 a3 using fun b => (hqU b).2 (hq b) (β b) (Ψ b)
  refine ⟨θ, a1, a2, fun s w hw => ?_, fun s => ?_⟩
  · obtain ⟨w', b1, b2⟩ := a3 (k s).b s rfl w hw
    exact ⟨w', b1, congrArg (Sigma.mk (k s).b) b2⟩
  · obtain ⟨_, ⟨w, hw, rfl⟩, -, b1, b2⟩ := h5 hx L hL α Ψ₀ q hq β Ψ d 𝔡 N (fun b => (hqU b).1) hr hE hI s
    exact ⟨w, hw, b1, b2⟩

end JoinedFamily

end SFT
