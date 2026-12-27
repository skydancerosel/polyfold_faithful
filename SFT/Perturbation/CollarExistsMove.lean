import SFT.Perturbation.CollarExistsVisible
import SFT.Perturbation.DecompositionFloor

/-!
# Decompositions along isomorphisms of the surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4 (iii).

`e` is an isomorphism of the surfaces of `α` and `α'` along which the maps agree off a set `S ⊆ α` (`BuildingData.AgreesAlong`).

* `CylJoined.along`: the chains of interfaces and trivial cylinders correspond to each other, if the trivial cylinders do. For two members of a chart near the centre, with the same domain, this is so (`trivial_iff_of_agreesOff`), since the parts of the buildings have the same areas.
* **`Decomposition.exists_along`**: if no point of a piece of depth `< L + 4` goes to `S`, then `e ∘ Θ` is an exact decomposition of `α'` into the same buildings. It is assumed that `Θ` maps every part into one floor of `α` (`Decomposition.OneFloor`). The straightening does not read the map of `α` at larger depths.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData Decomposition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. Trivial cylinders -/

section Along

variable {X Y : NodedSurface} {B : BuildingData H X} {B' : BuildingData H Y} {e : X.Iso Y} {S : Set X.S}

theorem along_posAll (h : BuildingData.AgreesAlong e B B' S) (x : X.S) : e.φ x ∈ B'.posAll ↔ x ∈ B.posAll :=
  or_congr (h.pos x) ((e.surjective.exists).trans (exists_congr fun z => h.isIface x z))

theorem along_negAll (h : BuildingData.AgreesAlong e B B' S) (x : X.S) : e.φ x ∈ B'.negAll ↔ x ∈ B.negAll :=
  or_congr (h.neg x) ((e.surjective.exists).trans (exists_congr fun z => h.isIface z x))

theorem along_component {X Y : NodedSurface} (e : X.Iso Y) (x y : X.S) : e.φ y ∈ connectedComponent (e.φ x) ↔ y ∈ connectedComponent x := by
  have h1 : ∀ x y : X.S, y ∈ connectedComponent x → e.φ y ∈ connectedComponent (e.φ x) := fun x y h => e.φ.continuous.image_connectedComponent_subset x ⟨y, h, rfl⟩
  refine ⟨fun h => ?_, h1 x y⟩
  have h2 := e.φ.symm.continuous.image_connectedComponent_subset (e.φ x) ⟨_, h, rfl⟩
  have h3 : ∀ z, e.φ.symm (e.φ z) = z := e.φ.symm_apply_apply
  rwa [h3, h3] at h2

theorem along_cylPair (h : BuildingData.AgreesAlong e B B' S) (hT : ∀ t, B'.IsTrivialCyl (e.φ t) ↔ B.IsTrivialCyl t) (x y : X.S) : B'.IsCylPair (e.φ x) (e.φ y) ↔ B.IsCylPair x y :=
  and_congr (along_negAll h x) (and_congr (along_posAll h y) (and_congr (along_component e x y) (hT x)))

theorem _root_.SFT.Perturbation.CylJoined.along (h : BuildingData.AgreesAlong e B B' S) (hT : ∀ t, B'.IsTrivialCyl (e.φ t) ↔ B.IsTrivialCyl t) {x y : X.S} (hxy : CylJoined B x y) : CylJoined B' (e.φ x) (e.φ y) := by
  induction hxy with
  | refl => exact .refl
  | tail _ h1 ih => exact ih.tail (h1.imp (Or.imp (h.isIface _ _).2 (h.isIface _ _).2) (Or.imp (along_cylPair h hT _ _).2 (along_cylPair h hT _ _).2))

end Along

/-- **The trivial cylinders of two members with the same domain** are the same, if the parts of both buildings have the areas of the parts of the centre. -/
theorem trivial_iff_of_agreesOff [CompactSpace Q] {X : ChartData δ} {x x' : X.Sp 0} (hx : x ∈ X.O) (hx' : x' ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO x) H X.B.u (X.glued x hx).data.u) (ha' : SameAreas (X.𝓕.agrees_parO x') H X.B.u (X.glued x' hx').data.u)
    (h1 : MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) = MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x'.1)) {e : (X.glued x hx).dom.Iso (X.glued x' hx').dom} (h2 : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1), e.φ (X.pr x y) = X.pr x' y)
    (t : (X.glued x hx).dom.S) : (X.glued x' hx').data.IsTrivialCyl (e.φ t) ↔ (X.glued x hx).data.IsTrivialCyl t := by
  have : LocallyConnectedSpace (X.glued x hx).dom.S := ChartedSpace.locallyConnectedSpace E2 _
  have : LocallyConnectedSpace (X.glued x' hx').dom.S := ChartedSpace.locallyConnectedSpace E2 _
  have c1 : IsClopen (connectedComponent t) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have c2 : IsClopen (connectedComponent (e.φ t)) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  obtain ⟨W, hW, h3⟩ := exists_clopen_lift (X.𝓕.agrees_parO x) c1
  have h4 := ChartData.trivial_iff_glued hx ha hW c1 h3
  have h5 := ChartData.trivial_iff_glued hx' ha' hW c2 fun y hy => by
    have h6 := h2 y (h1 ▸ hy)
    refine Iff.trans ?_ (h3 y (h1 ▸ hy))
    rw [show X.pr x' y = e.φ (X.pr x y) from h6.symm]
    exact along_component e t _
  have k1 : (∀ ζ ∈ connectedComponent t, (X.glued x hx).data.IsTrivialCyl ζ) ↔ (X.glued x hx).data.IsTrivialCyl t := ⟨fun h => h t mem_connectedComponent, fun h ζ hζ => h.of_mem hζ⟩
  have k2 : (∀ ζ ∈ connectedComponent (e.φ t), (X.glued x' hx').data.IsTrivialCyl ζ) ↔ (X.glued x' hx').data.IsTrivialCyl (e.φ t) := ⟨fun h => h _ mem_connectedComponent, fun h ζ hζ => h.of_mem hζ⟩
  rw [← k1, ← k2, h4, h5]

section Move

variable {K : Type} [Finite K] {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α α' : Building H 3 (δ.δ 0).δ} {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)}

/-! ## 2. The decomposition of `α'` -/

variable {e : α.dom.Iso α'.dom} {S : Set α.dom.S}

/-- **The decomposition `e ∘ Θ`**, for the shifts `s_b` of the floors in which the pieces lie. -/
def _root_.SFT.Decomposition.along (D : Decomposition ρ L d β α) (hL : 0 < L) (hρ : IsStraightening ρ) (h : BuildingData.AgreesAlong e α.data α'.data S) (hT : ∀ t, α'.data.IsTrivialCyl (e.φ t) ↔ α.data.IsTrivialCyl t) (hp : α.data.punct ⊆ S)
    (hS : ∀ y ∈ D.shallow (L + 4), D.Θ y ∉ S) (s : K → ℝ) (hs : ∀ b y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → α'.data.a (e.φ (D.Θ ⟨b, y⟩)) = α.data.a (D.Θ ⟨b, y⟩) + s b) : Decomposition ρ L d β α' where
  r := D.r
  r_pos := D.r_pos
  r_lt := D.r_lt
  φ := D.φ
  𝔓 := D.𝔓
  Θ p := e.φ (D.Θ p)
  R := e.φ '' D.R
  ends := D.ends
  discs := D.discs
  isDisc := D.isDisc
  gluing := ⟨D.gluing.discs, D.gluing.pairs, fun t => by
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (D.gluing.onto x).1 hx
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, (D.gluing.onto _).2 ⟨p, hp, rfl⟩, rfl⟩, fun p hp q hq => e.φ.injective.eq_iff.trans (D.gluing.eq_iff p hp q hq)⟩
  rest x' hx' := by
    obtain ⟨x, rfl⟩ := e.surjective x'
    exact (hT x).2 (D.rest x fun h => hx' ⟨x, h, rfl⟩)
  hol b y hy := (show Intertwines α.dom.j α'.dom.j e.φ (D.Θ ⟨b, y⟩) from ⟨e.D _, (e.mdiff _).hasMFDerivAt, e.D_J _⟩).comp (θ := fun y => D.Θ ⟨b, y⟩) (D.hol b y hy)
  free b ζ hζ h' := (h.punct _).2 (D.free b ζ hζ h')
  c b := D.c b - s b
  map b y hy h' := by
    have h0 : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := fun e he hp => absurd hp (h' e he)
    obtain ⟨h2, h3⟩ := D.map b y hy h'
    refine ⟨h2.trans (h.comm_u _ (fun h1 => hS _ h0 (hp h1)) (hS _ h0)).symm, ?_⟩
    rw [h3, hs b y h0]; ring
  map_end e' he s' t hs' := by
    refine (D.map_end e' he s' t hs').trans (hρ.congr _ _ _ _ _ hL (fun z h0 hz => ?_) (s', t) hs')
    have h4 : (⟨e'.1, (β e'.1).dom.polar (D.φ e') z⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := polar_shallow he h0 (by linarith)
    refine Prod.ext ?_ (h.comm_u _ (fun h1 => hS _ h4 (hp h1)) (hS _ h4)).symm
    change α.data.a _ + D.c e'.1 = α'.data.a (e.φ _) + (D.c e'.1 - s e'.1)
    rw [hs e'.1 _ h4]; ring

theorem along_isExact {D : Decomposition ρ L d β α} (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (h : BuildingData.AgreesAlong e α.data α'.data S) (hT : ∀ t, α'.data.IsTrivialCyl (e.φ t) ↔ α.data.IsTrivialCyl t) (hp : α.data.punct ⊆ S)
    (hS : ∀ y ∈ D.shallow (L + 4), D.Θ y ∉ S) (s : K → ℝ) (hs : ∀ b y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → α'.data.a (e.φ (D.Θ ⟨b, y⟩)) = α.data.a (D.Θ ⟨b, y⟩) + s b) : (D.along hL hρ h hT hp hS s hs).IsExact N where
  coord := hD.coord
  long := hD.long
  clean := hD.clean
  joined e' he h0 := (hD.joined e' he h0).along h hT
  free b ζ hζ h' := by
    obtain ⟨x, hx, h1⟩ := hD.free b ζ hζ h'
    exact ⟨e.φ x, hx.imp (h.neg _).2 (h.pos _).2, h1.along h hT⟩
  exists_free x' hx' := by
    obtain ⟨x, rfl⟩ := e.surjective x'
    refine (hD.exists_free x (hx'.imp (h.neg _).1 (h.pos _).1)).imp ?_ ?_
    · rintro ⟨b, ζ, h1, h2, h3⟩
      exact ⟨b, ζ, h1, h2, h3.along h hT⟩
    · rintro ⟨y, h1, h2, h3⟩
      exact ⟨e.φ y, h1.imp (h.neg _).2 (h.pos _).2, fun h4 => h2 (e.injective h4), h3.along h hT⟩
  mark x' := by
    obtain ⟨x, rfl⟩ := e.surjective x'
    rw [h.mark, hD.mark]
    exact ⟨fun ⟨b, y, h1, h2⟩ => ⟨b, y, h1, congrArg e.φ h2⟩, fun ⟨b, y, h1, h2⟩ => ⟨b, y, h1, e.injective h2⟩⟩
  node b y y' h' := by
    rw [← e.nodes]
    exact ⟨_, hD.node b y y' h', rfl⟩
  exists_node x₁ x₂ h' := by
    obtain ⟨x, rfl⟩ := e.surjective x₁
    obtain ⟨x', rfl⟩ := e.surjective x₂
    have h1 : α.data.IsNode x x' := by
      refine ⟨?_, by rw [← h.floor, ← h.floor]; exact h'.2⟩
      have h2 := h'.1
      rw [← e.nodes] at h2
      obtain ⟨z, h3, h4⟩ := h2
      have h5 : Sym2.map e.φ z = Sym2.map e.φ s(x, x') := h4
      rwa [Sym2.map.injective e.injective h5] at h3
    obtain ⟨b, y, y', h2, h3, h4⟩ := hD.exists_node x x' h1
    exact ⟨b, y, y', h2, congrArg e.φ h3, congrArg e.φ h4⟩

/-- **A decomposition of `α` gives one of `α'`**, if the maps agree at the points `Θ(y)`, `y` of depth `< L + 4`. -/
theorem _root_.SFT.Decomposition.exists_along {D : Decomposition ρ L d β α} (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (hfl : D.OneFloor) (h : BuildingData.AgreesAlong e α.data α'.data S)
    (hT : ∀ t, α'.data.IsTrivialCyl (e.φ t) ↔ α.data.IsTrivialCyl t) (hp : α.data.punct ⊆ S) (hS : ∀ y ∈ D.shallow (L + 4), D.Θ y ∉ S) :
    ∃ D' : Decomposition ρ L d β α', D'.IsExact N ∧ (∀ y, D'.Θ y = e.φ (D.Θ y)) ∧ ∀ b, D'.core b = D.core b := by
  choose m hm using hfl
  obtain ⟨c, hc'⟩ := h.comm_a
  have hs : ∀ b y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → α'.data.a (e.φ (D.Θ ⟨b, y⟩)) = α.data.a (D.Θ ⟨b, y⟩) + c (m b) := fun b y hy => by
    rw [hc' _ (fun h1 => hS _ hy (hp h1)) (hS _ hy), hm b y hy]
  exact ⟨D.along hL hρ h hT hp hS _ hs, along_isExact hD hL hρ h hT hp hS _ hs, fun _ => rfl, fun _ => rfl⟩

end Move

/-! ## 3. Tests whose open sets avoid the ends -/

section Shrink

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}

/-- **A finer test**, whose open sets lie in one compact part of the core. -/
theorem exists_shrink (𝒩 : PieceTest Φ Φb) : ∃ (𝒩' : PieceTest Φ Φb) (T : Set (NodedSurface.sigma X.Y).S), Core X T ∧ (∀ b i, 𝒩'.V b i ⊆ T) ∧
    ∀ {ρ : EndStraightening H} {L : ℝ} {d : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition ρ L d β α) {x : X.Sp 0} {hx : x ∈ X.O} (Ψ₀ : Building.Iso α (X.glued x hx)) {q : ∀ b, (Xb b).Sp 0}
      {hq : ∀ b, q b ∈ (Xb b).O} (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))), D.IsNearId Φ Φb 𝒩' Ψ₀ Ψ → D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ := by
  have h1 : ∀ b i, ∃ T : Set (NodedSurface.sigma X.Y).S, IsCompact T ∧ (fun y => placeOf Φ Φb ⟨b, y⟩) '' 𝒩.C b i ⊆ interior T ∧ T ⊆ (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ ∩ 𝒩.V b i := fun b i => by
    refine exists_compact_between ((𝒩.compact b i).image ((isOpenEmbedding_placeOf Φ Φb).continuous.comp continuous_sigmaMk)) ((X.hB.finite_punct.isClosed.union (NodedSurface.sigma X.Y).finite_nodalPts.isClosed).isOpen_compl.inter (𝒩.isOpen b i)) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨placeOf_notMem Φ Φb (𝒩.off b i y hy), 𝒩.mem b i y hy _ ((pieceRel_iff Φ Φb _ _ _).2 rfl)⟩
  choose T t1 t2 t3 using h1
  refine ⟨⟨𝒩.m, 𝒩.C, fun b i => interior (T b i), 𝒩.compact, 𝒩.off, fun _ _ => isOpen_interior, fun b i y hy s hs => by rw [(pieceRel_iff Φ Φb _ _ _).1 hs]; exact t2 b i ⟨y, hy, rfl⟩⟩, ⋃ b, ⋃ i, T b i, ⟨isCompact_iUnion fun b => isCompact_iUnion fun i => t1 b i, fun y hy => ?_⟩, fun b i => interior_subset.trans ((subset_iUnion (T b) i).trans (subset_iUnion (fun b => ⋃ i, T b i) b)), ?_⟩
  · obtain ⟨b, hy⟩ := mem_iUnion.1 hy
    obtain ⟨i, hy⟩ := mem_iUnion.1 hy
    exact (t3 b i hy).1
  · intro ρ L d β α D x hx Ψ₀ q hq Ψ h b i y hy
    obtain ⟨s, h1, h2⟩ := h b i y hy
    exact ⟨s, (t3 b i (interior_subset h1)).2, h2⟩

end Shrink

end SFT.Perturbation
