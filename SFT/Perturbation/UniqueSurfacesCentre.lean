import SFT.Perturbation.UniqueSurfaces
import SFT.Perturbation.UniqueSurfacesPairs
import SFT.Perturbation.JoinedDomain

/-!
# The domain of a building without its trivial cylinders, in the charts at the pieces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

`p` is a building, `X_b` are charts at its pieces.

* `exists_centreIso`: the building at the centre of `X_b` is the piece `b`; `mem_posAll_ptAt`, `mem_negAll_ptAt`: its free punctures are the punctures of `p` on the piece.
* **`isEndPairing_joined`**: the pairs of free punctures which are joined in `p` are a pairing. So `exists_joinedDomain` gives the domain of `p` without its trivial cylinders.
* `JoinedDomain.pts`: the additional points of the charts on it; **`JoinedDomain.hasStable`**: with these points its components are stable.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation

/-! ## 1. Stability -/

section Stable

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {P : Set (NodedSurface.sigma Y).S}

/-- **A component of `B` which is the image of a component of `C` is stable**, if this is so in `C`. This is the converse of `PieceEmbs.hasStable`. -/
theorem PieceEmbs.not_unstable (𝔭 : PieceEmbs e) (hR : C.IsRestr B e) (hst : ∀ c', HasStableComponents (Y' c') (piecePts (C.special ∪ e ⁻¹' P) c')) (c' : I') (x : (Y' c').S) :
    ¬ IsUnstableWith (Y (𝔭.κ c')) (piecePts (B.special ∪ P) (𝔭.κ c')) ((𝔭.f c').f x) := fun hx => by
  refine hst c' x ?_
  have hpre : ∀ z, (𝔭.f c').f z ∈ piecePts (B.special ∪ P) (𝔭.κ c') ∪ (Y (𝔭.κ c')).nodalPts ↔ z ∈ piecePts (C.special ∪ e ⁻¹' P) c' ∪ (Y' c').nodalPts := fun z => by
    have h1 : ∀ w, w ∈ piecePts (B.special ∪ P) (𝔭.κ c') ∪ (Y (𝔭.κ c')).nodalPts ↔ w ∈ (markedPieces B P (𝔭.κ c')).Z := fun w =>
      ⟨fun h => h.elim (fun h => mem_Z_markedPieces.2 h) fun h => Or.inr h, fun h => Or.inl (mem_Z_markedPieces.1 h)⟩
    have h2 : ∀ w, w ∈ piecePts (C.special ∪ e ⁻¹' P) c' ∪ (Y' c').nodalPts ↔ w ∈ (markedPieces C (e ⁻¹' P) c').Z := fun w =>
      ⟨fun h => h.elim (fun h => mem_Z_markedPieces.2 h) fun h => Or.inr h, fun h => Or.inl (mem_Z_markedPieces.1 h)⟩
    exact (h1 _).trans ((Set.ext_iff.1 (𝔭.preimage_Z hR c') z).trans (h2 z).symm)
  have hcomp : (𝔭.f c').f '' connectedComponent x = connectedComponent ((𝔭.f c').f x) := by
    refine Subset.antisymm ((𝔭.f c').smooth.continuous.image_connectedComponent_subset x) ?_
    have h1 := (𝔭.isClosed_range c').connectedComponent_subset ⟨x, rfl⟩
    rw [← image_preimage_eq_iff.2 h1]
    exact image_mono ((isPreconnected_connectedComponent.preimage_of_isOpenMap (𝔭.f c').inj (𝔭.f c').emb.isOpenMap h1).subset_connectedComponent mem_connectedComponent)
  let h₀ : connectedComponent x ≃ₜ connectedComponent ((𝔭.f c').f x) := ((𝔭.f c').emb.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hcomp)
  have hset : (𝔭.f c').f '' ((piecePts (C.special ∪ e ⁻¹' P) c' ∪ (Y' c').nodalPts) ∩ connectedComponent x) = (piecePts (B.special ∪ P) (𝔭.κ c') ∪ (Y (𝔭.κ c')).nodalPts) ∩ connectedComponent ((𝔭.f c').f x) := by
    ext w
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨(hpre z).2 h1, hcomp.subset ⟨z, h2, rfl⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨z, h3, rfl⟩ := hcomp.superset h2
      exact ⟨z, ⟨(hpre z).1 h1, h3⟩, rfl⟩
  unfold IsUnstableWith IsUnstableOn at hx ⊢
  rw [← hset, ncard_image_of_injective _ (𝔭.f c').inj, image_eq_empty] at hx
  refine hx.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨loops_comm h₀.symm h.1, h.2⟩
  have := h.1
  exact h₀.toHomotopyEquiv.simplyConnectedSpace

end Stable

/-! ## 2. The centres -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {Xb : p.floorPieces → ChartData δ} (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem))

/-- **The building at the centre of `X_b` is the piece `b` of `p`.** -/
theorem exists_centreIso (b : p.floorPieces) : ∃ Ξ : Building.Iso (bld (Xb b).hB) (p.piece b), ∀ z, ptAt Φb b z = p.pieceIncl b (Ξ.φ.φ z) := by
  obtain ⟨Φ, h⟩ := (Xb b).exists_isoCenter
  exact ⟨Φ.trans (Φb b).symm, fun z => congrArg (fun y => p.pieceIncl b ((Φb b).φ.symm.φ y)) (h z).symm⟩

include Φb in
/-- The pieces have height one. -/
theorem top_eq_zero (b : p.floorPieces) : (Xb b).B.top = 0 := by
  obtain ⟨Ξ, -⟩ := exists_centreIso Φb b
  exact Ξ.top.symm.trans (Building.top_pieceBuilding le_rfl (δ.δ 0).pos b)

include Φb in
theorem not_isIface (b : p.floorPieces) (y y' : (NodedSurface.sigma (Xb b).Y).S) : ¬ (Xb b).B.IsIface y y' := fun h => by
  have h3 := (Xb b).hB.floor_le y'
  have h4 := h.2
  rw [top_eq_zero Φb b] at h3; omega

include Φb in
theorem posAll_eq (b : p.floorPieces) : (Xb b).B.posAll = (Xb b).B.pos := union_eq_left.2 fun _ ⟨_, h⟩ => absurd h (not_isIface Φb b _ _)

include Φb in
theorem negAll_eq (b : p.floorPieces) : (Xb b).B.negAll = (Xb b).B.neg := union_eq_left.2 fun _ ⟨_, h⟩ => absurd h (not_isIface Φb b _ _)

theorem mem_posAll_ptAt (b : p.floorPieces) (z : (NodedSurface.sigma (Xb b).Y).S) : ptAt Φb b z ∈ p.data.posAll ↔ z ∈ (Xb b).B.pos := by
  obtain ⟨Ξ, h⟩ := exists_centreIso Φb b
  have h1 : Ξ.φ.φ z ∈ (p.piece b).data.posAll ↔ z ∈ (Xb b).B.posAll := by
    have h2 := (BuildingData.posAll_pull (B := (p.piece b).data) (e := Ξ.φ)).symm.trans Ξ.rel.posAll
    exact Set.ext_iff.1 h2 z
  rw [h, (p.agree_piece b).pos, h1, posAll_eq Φb]

theorem mem_negAll_ptAt (b : p.floorPieces) (z : (NodedSurface.sigma (Xb b).Y).S) : ptAt Φb b z ∈ p.data.negAll ↔ z ∈ (Xb b).B.neg := by
  obtain ⟨Ξ, h⟩ := exists_centreIso Φb b
  have h1 : Ξ.φ.φ z ∈ (p.piece b).data.negAll ↔ z ∈ (Xb b).B.negAll := by
    have h2 := (BuildingData.negAll_pull (B := (p.piece b).data) (e := Ξ.φ)).symm.trans Ξ.rel.negAll
    exact Set.ext_iff.1 h2 z
  rw [h, (p.agree_piece b).neg, h1, negAll_eq Φb]

theorem ptAt_mem (b : p.floorPieces) (z : (NodedSurface.sigma (Xb b).Y).S) : ptAt Φb b z ∈ Building.pieceSet b := by
  have h : range (p.pieceIncl b) = Building.pieceSet b := p.dom.range_incl _
  exact h.subset ⟨_, rfl⟩

theorem not_isTrivialCyl_ptAt (b : p.floorPieces) (z : (NodedSurface.sigma (Xb b).Y).S) : ¬ p.data.IsTrivialCyl (ptAt Φb b z) := Building.not_isTrivialCyl_of_mem_pieceSet (ptAt_mem Φb b z)

theorem ptAt_injective {e e' : Σ b, (NodedSurface.sigma (Xb b).Y).S} (h : ptAt Φb e.1 e.2 = ptAt Φb e'.1 e'.2) : e = e' := by
  obtain ⟨b, z⟩ := e
  obtain ⟨b', z'⟩ := e'
  change ptAt Φb b z = ptAt Φb b' z' at h
  obtain rfl : b = b' := by
    by_contra hne
    exact disjoint_left.1 (Building.pieceSet_disjoint hne) (ptAt_mem Φb b z) (h ▸ ptAt_mem Φb b' z')
  obtain ⟨Ξ, h1⟩ := exists_centreIso Φb b
  rw [h1, h1] at h
  exact congrArg (Sigma.mk b) (Ξ.φ.injective ((p.agree_piece b).emb.injective h))

/-- **The free punctures which are joined in `p` are paired.** -/
theorem isEndPairing_joined : IsEndPairing (fun b => (Xb b).B) (Joined Φb) where
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  unique e e' e'' h h' := ptAt_injective Φb (h.2.eq p.isBuilding (not_isTrivialCyl_ptAt Φb _ _) (not_isTrivialCyl_ptAt Φb _ _) (not_isTrivialCyl_ptAt Φb _ _) h'.2
    (fun h1 => h.1 (ptAt_injective Φb h1).symm) fun h1 => h'.1 (ptAt_injective Φb h1).symm)
  sign e e' h := by
    have hne : ptAt Φb e'.1 e'.2 ≠ ptAt Φb e.1 e.2 := fun h1 => h.1 (ptAt_injective Φb h1).symm
    rcases h.2.symm.mem_punct_of p.isBuilding hne.symm with h1 | h1
    · exact Or.inr ⟨(mem_posAll_ptAt Φb _ _).1 h1, (mem_negAll_ptAt Φb _ _).1 (h.2.neg_of_pos p.isBuilding (not_isTrivialCyl_ptAt Φb _ _) (not_isTrivialCyl_ptAt Φb _ _) hne h1)⟩
    · exact Or.inl ⟨(mem_negAll_ptAt Φb _ _).1 h1, (mem_posAll_ptAt Φb _ _).1 (h.2.pos_of_neg p.isBuilding (not_isTrivialCyl_ptAt Φb _ _) (not_isTrivialCyl_ptAt Φb _ _) hne h1)⟩

theorem exists_joinedDomain_pieces : Nonempty (JoinedDomain (fun b => (Xb b).B) (Joined Φb)) := exists_joinedDomain (isEndPairing_joined Φb) (fun b => (Xb b).hB) (top_eq_zero Φb)

/-! ## 3. The additional points -/

variable {Φb} (D : JoinedDomain (fun b => (Xb b).B) (Joined Φb))

/-- The additional points of the charts `X_b`, on the joined surface. -/
def JoinedDomain.pts : Set (NodedSurface.sigma D.W).S := ⋃ b, D.e b '' (Xb b).P

theorem JoinedDomain.mem_pts (b : p.floorPieces) (y : (NodedSurface.sigma (Xb b).Y).S) : D.e b y ∈ D.pts ↔ y ∈ (Xb b).P := by
  constructor
  · intro h
    obtain ⟨b', y', h1, h2⟩ := mem_iUnion.1 h
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj (D.inj h2)
    exact eq_of_heq h3 ▸ h1
  · exact fun h => mem_iUnion.2 ⟨b, y, h, rfl⟩

theorem JoinedDomain.preimage_pts (b : p.floorPieces) : D.e b ⁻¹' D.pts = (Xb b).P := Set.ext (D.mem_pts b)

theorem JoinedDomain.finite_pts : D.pts.Finite := finite_iUnion fun b => by
  have h : (Xb b).P.Finite := by rw [← (Xb b).pts_eq]; exact (Xb b).K.pts.finite_toSet
  exact h.image _

theorem JoinedDomain.disjoint_pts : Disjoint D.pts D.data.special := disjoint_left.2 fun w hw hs => by
  obtain ⟨b, y, h1, rfl⟩ := mem_iUnion.1 hw
  refine ((Xb b).con y ?_).1 (((D.restr b).special y).1 hs)
  have h2 : y ∈ ((Xb b).K.pts : Set (NodedSurface.sigma (Xb b).Y).S) := (Xb b).pts_eq.symm.subset h1
  exact h2

/-- The surfaces of `X_b` lie in the surfaces of the joined domain. -/
theorem JoinedDomain.exists_embs (b : p.floorPieces) : Nonempty (PieceEmbs (D.e b)) := exists_pieceEmbs (D.restr b) (Xb b).hB fun y y' h => absurd h (not_isIface Φb b y y')

/-- **The components of the joined domain are stable.** -/
theorem JoinedDomain.hasStable (i : D.I₀) : HasStableComponents (D.W i) (piecePts (D.data.special ∪ D.pts) i) := fun x hx => by
  obtain ⟨b, ⟨c', y⟩, h⟩ := D.surj ⟨i, x⟩
  obtain ⟨𝔭⟩ := D.exists_embs b
  rw [𝔭.spec] at h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj h
  obtain rfl := eq_of_heq h2
  refine 𝔭.not_unstable (P := D.pts) (D.restr b) (fun c => ?_) c' y hx
  rw [D.preimage_pts]; exact (Xb b).stable c

end SFT
