import SFT.Invariance.MarkedKeys
import SFT.Perturbation.PartKeys

/-!
# Keys for the parts of a limit of buildings with a marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 and 18; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 7 and 8.

* **`markedPartKeys δ`**: the keys `Position × BClass H` of `markedDataKeys`, with the keys of the parts of a limit. A part `P` of a building `p` with a marked sphere is a block if it contains the sphere; then it has to contain all components of the floor of the sphere which are not trivial cylinders. The other parts lie below or above this floor. It is a definition and not an instance.
* `exists_clopen_image`: open and closed subsets of the glued surface from subsets of `S` which are closed under the glued nodal pairs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks SmallDiskStructure SFT.Perturbation Building

/-! ## 1. Open and closed subsets of a glued surface -/

section Clopen

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {𝒟 : MultiDisks Y} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c))

/-- **An open and closed subset `A` of `S` which contains with a point of a glued nodal pair the other point** gives an open and closed subset of the glued surface. -/
theorem exists_clopen_image {A : Set (NodedSurface.sigma Y).S} (hA : IsClopen A) (hn : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → a.at' z ≠ 0 → z ∈ A → z' ∈ A) :
    ∃ V : Set (𝒟.glued a hk).S, IsClopen V ∧ ∀ y ∈ 𝒟.dom a, 𝒟.proj a hk y ∈ V ↔ y ∈ A := by
  have key : ∀ y ∈ 𝒟.dom a, 𝒟.proj a hk y ∈ 𝒟.proj a hk '' (A ∩ 𝒟.dom a) ↔ y ∈ A := fun y hy => by
    refine ⟨?_, fun h => ⟨y, ⟨h, hy⟩, rfl⟩⟩
    rintro ⟨y', ⟨h1, h2⟩, h3⟩
    rcases (MultiDisks.proj_eq_iff hk h2 hy).1 h3 with rfl | ⟨c, x, p, q, rfl, rfl, hr⟩
    · exact h1
    · have h4 : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ A := nodal_mem_of_disc hA (disk_subset_cdisk (𝒟 := 𝒟 c) x 1 hr.2.1) h1
      have h5 : (⟨c, (partner x).1⟩ : (NodedSurface.sigma Y).S) ∈ A := hn _ _ (mem_nodes_sigma.2 ⟨c, x, rfl, rfl⟩) (by rw [MultiPar.at_mk]; exact hr.1) h4
      by_contra h6
      exact nodal_mem_of_disc (𝒟 := 𝒟) hA.compl (disk_subset_cdisk (𝒟 := 𝒟 c) (partner x) 1 hr.2.2.1) h6 h5
  have hd : IsOpen (𝒟.dom a) := MultiDisks.isOpen_dom
  refine ⟨𝒟.proj a hk '' (A ∩ 𝒟.dom a), ⟨⟨?_⟩, MultiDisks.isOpen_image hk (hA.isOpen.inter hd) inter_subset_right⟩, key⟩
  have h1 : (𝒟.proj a hk '' (A ∩ 𝒟.dom a))ᶜ = 𝒟.proj a hk '' (Aᶜ ∩ 𝒟.dom a) := by
    ext ζ
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk ζ
    constructor
    · intro h
      exact ⟨y, ⟨fun h2 => h ((key y hy).2 h2), hy⟩, rfl⟩
    · rintro ⟨y', ⟨h2, h3⟩, h4⟩ h5
      exact h2 ((key y' h3).1 (h4 ▸ h5))
  rw [h1]
  exact MultiDisks.isOpen_image hk (hA.compl.isOpen.inter hd) inter_subset_right

end Clopen

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 2. Parts of a part -/

namespace PartData

variable {p : Building H 3 (δ.δ 0).δ} (P : PartData p)

/-- **Parts of `y = p|_c` and of `p` with the same points are isomorphic**, by an isomorphism which commutes with the inclusions. -/
theorem exists_iso_of_image [P.y.Partition] [p.Partition] {b : P.y.floorPieces} {c : p.floorPieces} (hbc : P.ε '' pieceSet b = pieceSet c) :
    ∃ Ψ : Building.Iso (P.y.piece b) (p.piece c), ∀ z, p.pieceIncl c (Ψ.φ.φ z) = P.ε (P.y.pieceIncl b z) := by
  have hD := P.drop
  have hA := P.y.agree_piece b
  have hm : ∀ z, P.y.pieceIncl b z ∈ pieceSet b := fun z => (P.y.dom.range_incl _).subset ⟨z, rfl⟩
  have hm' : ∀ z, P.ε (P.y.pieceIncl b z) ∈ pieceSet c := fun z => hbc.subset ⟨_, hm z, rfl⟩
  have h0 : ∀ z, (P.y.piece b).data.floor z = 0 := fun z => Nat.le_zero.1 (((P.y.piece b).isBuilding.floor_le z).trans (Nat.sub_self _).le)
  have hf : ∀ z, p.data.floor (P.ε (P.y.pieceIncl b z)) = pieceFloor c := fun z => floor_of_mem_pieceSet (hm' z)
  have hf' : ∀ z, P.y.data.floor (P.y.pieceIncl b z) = pieceFloor b := fun z => floor_of_mem_pieceSet (hm z)
  have hag : BuildingData.Agree (fun z => P.ε (P.y.pieceIncl b z)) (P.y.piece b).data p.data (pieceFloor c) := by
    refine ⟨hD.emb.comp hA.emb, fun z => by rw [hf, h0, zero_add], fun z z' => ?_, fun z x hx => ?_, fun z => (hD.mark _).trans (hA.mark z), fun z => (hD.posAll _).trans (hA.pos z), fun z => (hD.negAll _).trans (hA.neg z),
      fun z => (hA.orbit z).trans (hD.orbit _), fun z => (hA.a z).trans (hD.a _), fun z => (hA.u z).trans (hD.u _), fun z z' => ?_⟩
    · rw [← hA.nodes]
      have h1 := hD.node (P.y.pieceIncl b z) (P.y.pieceIncl b z')
      simp only [BuildingData.IsNode, hf, hf', and_true] at h1
      exact h1.symm
    · obtain ⟨w, hw⟩ := hD.node_mem P.range _ x hx
      rw [← hw] at hx ⊢
      obtain ⟨z', hz'⟩ := hA.node_mem z w ((hD.node _ _).2 hx)
      exact ⟨z', congrArg P.ε hz'⟩
    · rw [(P.y.piece b).isBuilding.angle_empty z z' fun h => by have := h.2; rw [h0, h0] at this; omega, p.isBuilding.angle_empty _ _ fun h => by have := h.2; rw [hf, hf] at this; omega, preimage_empty]
  have hr : (fun z => (Building.Iso.refl p).φ.φ (P.ε (P.y.pieceIncl b z))) '' univ = Set.range (p.pieceIncl c) := by
    have h2 : Set.range (P.y.pieceIncl b) = pieceSet b := P.y.dom.range_incl _
    have h3 : Set.range (p.pieceIncl c) = pieceSet c := p.dom.range_incl _
    rw [image_univ, h3, ← hbc, ← h2, ← range_comp]; rfl
  exact ⟨isoOfAgree hag (p.agree_piece c) (Building.Iso.refl p) hr, fun z => isoOfAgree_apply hag (p.agree_piece c) (Building.Iso.refl p) hr z⟩

variable {P} in
/-- A point of the image lies in the part, on a kept floor. -/
theorem mem_image (z : P.y.dom.S) : P.ε z ∈ P.W ∧ p.data.floor (P.ε z) ≤ P.h ∧ p.data.Kept P.W (p.data.floor (P.ε z)) := P.drop.range.subset ⟨z, rfl⟩

/-- A point of the part which does not lie on a trivial cylinder lies in the image. -/
theorem exists_of_mem {x : p.dom.S} (hx : x ∈ P.W) (ht : ¬ p.data.IsTrivialCyl x) : ∃ z, P.ε z = x := P.drop.range.superset ⟨hx, P.range.floor_le _ hx, _, hx, rfl, ht⟩

/-- **The order of the floors** of `y` is the order of the floors of `p`. -/
theorem floor_lt_iff (z z' : P.y.dom.S) : P.y.data.floor z < P.y.data.floor z' ↔ p.data.floor (P.ε z) < p.data.floor (P.ε z') := by
  rw [P.drop.floor, P.drop.floor]
  refine ⟨fun h => ?_, fun h => BuildingData.rank_lt h (mem_image z).2.2⟩
  by_contra h1
  exact absurd (BuildingData.rank_mono (B := p.data) (W := P.W) (not_lt.1 h1)) (not_le.2 h)

theorem floor_eq_iff (z z' : P.y.dom.S) : P.y.data.floor z = P.y.data.floor z' ↔ p.data.floor (P.ε z) = p.data.floor (P.ε z') := by
  have h1 := P.floor_lt_iff z z'
  have h2 := P.floor_lt_iff z' z
  omega

/-- The position with respect to the floor of a point. -/
theorem position_eq (z z' : P.y.dom.S) : Position.of (P.y.data.floor z') (P.y.data.floor z) = Position.of (p.data.floor (P.ε z')) (p.data.floor (P.ε z)) := by
  rcases lt_trichotomy (p.data.floor (P.ε z)) (p.data.floor (P.ε z')) with h | h | h
  · rw [Position.of_lt h, Position.of_lt ((P.floor_lt_iff z z').2 h)]
  · rw [h, (P.floor_eq_iff z z').2 h, Position.of_self, Position.of_self]
  · rw [Position.of_gt h, Position.of_gt ((P.floor_lt_iff z' z).2 h)]

end PartData

variable [CompactSpace Q] [HasProperEmbedding E Q]

/-! ## 3. The position of a part of a limit -/

/-- The position of the part `P`: `block` if it contains the marked sphere. -/
def PartData.pos {p : Building H 3 (δ.δ 0).δ} (P : PartData p) : Position := by
  classical exact if (p.data.sphereMark ∩ P.W).Nonempty then .block else if P.h < p.sphereFloor then .below else .above

/-- **The parts which can be limits of parts of buildings with a marked sphere.** A part with the sphere contains all components of its floor which are not trivial cylinders, and has a marked sphere itself. A part without the sphere has no floor on the level of the sphere. -/
structure PartData.FitsBlock {p : Building H 3 (δ.δ 0).δ} (P : PartData p) : Prop where
  subset : (p.data.sphereMark ∩ P.W).Nonempty → p.floorPart p.sphereFloor ⊆ P.W
  isMarked : (p.data.sphereMark ∩ P.W).Nonempty → P.y.IsMarked
  floor : ¬ (p.data.sphereMark ∩ P.W).Nonempty → P.h < p.sphereFloor ∨ p.sphereFloor < P.l

namespace PartData

variable {p : Building H 3 (δ.δ 0).δ} (P : PartData p)

theorem pos_of_nonempty (h : (p.data.sphereMark ∩ P.W).Nonempty) : P.pos = .block := if_pos h
theorem pos_of_lt (h : ¬ (p.data.sphereMark ∩ P.W).Nonempty) (h' : P.h < p.sphereFloor) : P.pos = .below := (if_neg h).trans (if_pos h')
theorem pos_of_gt (h : ¬ (p.data.sphereMark ∩ P.W).Nonempty) (h' : ¬ P.h < p.sphereFloor) : P.pos = .above := (if_neg h).trans (if_neg h')

/-- The floor of a part without the sphere. -/
theorem position_of_mem (hF : P.FitsBlock) (h : ¬ (p.data.sphereMark ∩ P.W).Nonempty) {x : p.dom.S} (hx : x ∈ P.W) : Position.of p.sphereFloor (p.data.floor x) = P.pos := by
  have h1 := P.range.floor_ge x hx
  have h2 := P.range.floor_le x hx
  by_cases h3 : P.h < p.sphereFloor
  · rw [P.pos_of_lt h h3, Position.of_lt (by omega)]
  · rw [P.pos_of_gt h h3, Position.of_gt (by have := hF.floor h; omega)]

/-- The floor of the sphere in the building of a part with the sphere. -/
theorem exists_sphere (hp : p.IsMarked) (hF : P.FitsBlock) (h : (p.data.sphereMark ∩ P.W).Nonempty) : ∃ z, P.y.data.floor z = P.y.sphereFloor ∧ p.data.floor (P.ε z) = p.sphereFloor := by
  obtain ⟨x, hx, hxW⟩ := h
  obtain ⟨z, rfl⟩ := P.exists_of_mem hxW (hp.mark_subset hx).2
  exact ⟨z, (hF.isMarked ⟨_, hx, hxW⟩).floor_eq ((P.drop.mem_sphereMark P.range p.isBuilding P.y.isBuilding le_rfl (δ.δ 0).pos z).1 hx), hp.floor_eq hx⟩

/-- **The block of the building of a part with the sphere** is the block of `p`. -/
theorem image_floorPart (hp : p.IsMarked) (hF : P.FitsBlock) (h : (p.data.sphereMark ∩ P.W).Nonempty) : P.ε '' P.y.floorPart P.y.sphereFloor = p.floorPart p.sphereFloor := by
  obtain ⟨z₀, h1, h2⟩ := P.exists_sphere hp hF h
  ext x
  constructor
  · rintro ⟨z, ⟨hz, ht⟩, rfl⟩
    exact ⟨((P.floor_eq_iff z z₀).1 (hz.trans h1.symm)).trans h2, fun h3 => ht ((P.drop.trivial z).2 h3)⟩
  · rintro ⟨hx, ht⟩
    obtain ⟨z, rfl⟩ := P.exists_of_mem (hF.subset h ⟨hx, ht⟩) ht
    exact ⟨z, ⟨((P.floor_eq_iff z z₀).2 (hx.trans h2.symm)).trans h1, fun h3 => ht ((P.drop.trivial z).1 h3)⟩, rfl⟩

end PartData

/-! ## 4. The parts of a part of a limit -/

/-- The parts of `y = p|_c` for a part with the sphere. -/
theorem PartData.pieces_block {p : Building H 3 (δ.δ 0).δ} (P : PartData p) (hp : p.IsMarked) (hF : P.FitsBlock) (h : (p.data.sphereMark ∩ P.W).Nonempty) :
    ∃ f : P.y.blockPartition.idx → p.blockPartition.idx, Injective f ∧ Set.range f = {b | p.blockPartition.set b ⊆ P.W} ∧
      ∀ b', Position.key P.y .block b' = Position.key p .block (f b') ∧ letI := P.y.blockPartition; letI := p.blockPartition; ∃ Ψ : Building.Iso (P.y.piece b') (p.piece (f b')), ∀ z, p.pieceIncl (f b') (Ψ.φ.φ z) = P.ε (P.y.pieceIncl b' z) := by
  obtain ⟨z₀, h1, h2⟩ := P.exists_sphere hp hF h
  obtain ⟨f, f1, f2, f3⟩ := P.piecesOfPart
  -- the floor of a piece
  have hfl : ∀ b : P.y.floorPieces, ∃ z, P.y.data.floor z = pieceFloor b ∧ p.data.floor (P.ε z) = pieceFloor (f b) := fun b => by
    obtain ⟨Ψ, hΨ⟩ := f3 b
    obtain ⟨z, -, -⟩ := (P.y.piece b).isBuilding.nontrivial 0 (Nat.zero_le _)
    refine ⟨P.y.pieceIncl b z, floor_of_mem_pieceSet ((P.y.dom.range_incl _).subset ⟨z, rfl⟩), ?_⟩
    rw [← hΨ]
    exact floor_of_mem_pieceSet ((p.dom.range_incl _).subset ⟨_, rfl⟩)
  have hpos : ∀ b : P.y.floorPieces, Position.of P.y.sphereFloor (pieceFloor b) = Position.of p.sphereFloor (pieceFloor (f b)) := fun b => by
    obtain ⟨z, h3, h4⟩ := hfl b
    rw [← h1, ← h2, ← h3, ← h4]
    exact P.position_eq z z₀
  have hne : ∀ b : P.y.floorPieces, pieceFloor b ≠ P.y.sphereFloor ↔ pieceFloor (f b) ≠ p.sphereFloor := fun b => not_congr (by rw [← Position.of_eq_block, hpos b, Position.of_eq_block])
  let F : P.y.blockPartition.idx → p.blockPartition.idx := Option.map fun b => ⟨f b.1, (hne b.1).1 b.2⟩
  have hF0 : F none = none := rfl
  have hF1 : ∀ b, F (some b) = some ⟨f b.1, (hne b.1).1 b.2⟩ := fun _ => rfl
  refine ⟨F, Option.map_injective fun b b' h3 => Subtype.ext (f1 (congrArg Subtype.val h3)), Set.ext fun c => ?_, fun b' => ?_⟩
  · cases c with
    | none => exact iff_of_true ⟨none, hF0⟩ (hF.subset h)
    | some c =>
      constructor
      · rintro ⟨_ | b, hb⟩
        · exact absurd hb.symm (Option.some_ne_none c)
        · have h3 : f b.1 = c.1 := congrArg Subtype.val (Option.some_injective _ hb)
          exact f2.subset ⟨b.1, h3⟩
      · intro hc
        obtain ⟨b, hb⟩ := f2.superset (show pieceSet c.1 ⊆ P.W from hc)
        exact ⟨some ⟨b, (hne b).2 (hb ▸ c.2)⟩, congrArg some (Subtype.ext hb)⟩
  · letI := P.y.blockPartition; letI := p.blockPartition
    cases b' with
    | none =>
      refine ⟨?_, P.exists_iso_of_image (b := (none : P.y.blockPartition.idx)) (c := (none : p.blockPartition.idx)) (P.image_floorPart hp hF h)⟩
      change Position.of _ _ = Position.of _ _
      rw [hF0, floor_base_none, floor_base_none, Position.of_self, Position.of_self]
    | some b => exact ⟨hpos b.1, f3 b.1⟩

/-- The parts of `y = p|_c` for a part without the sphere. -/
theorem PartData.pieces_other {p : Building H 3 (δ.δ 0).δ} (P : PartData p) (hF : P.FitsBlock) (h : ¬ (p.data.sphereMark ∩ P.W).Nonempty) :
    ∃ f : P.y.floorPieces → p.blockPartition.idx, Injective f ∧ Set.range f = {b | p.blockPartition.set b ⊆ P.W} ∧
      ∀ b', P.pos = Position.key p .block (f b') ∧ ∃ Ψ : Building.Iso (P.y.piece b') (letI := p.blockPartition; p.piece (f b')), ∀ z, (letI := p.blockPartition; p.pieceIncl (f b')) (Ψ.φ.φ z) = P.ε (P.y.pieceIncl b' z) := by
  obtain ⟨f, f1, f2, f3⟩ := P.piecesOfPart
  have hW : ∀ b, Building.pieceBase (f b) ∈ P.W := fun b => (f2.subset ⟨b, rfl⟩ : Building.pieceSet (f b) ⊆ P.W) (Building.pieceBase_mem_pieceSet _)
  have hs : ∀ x ∈ P.W, p.data.floor x ≠ p.sphereFloor := fun x hx h1 => by
    have h2 := P.range.floor_ge x hx
    have h3 := P.range.floor_le x hx
    have := hF.floor h
    omega
  let F : P.y.floorPieces → p.blockPartition.idx := fun b => some ⟨f b, hs _ (hW b)⟩
  refine ⟨F, fun b b' h3 => f1 (congrArg Subtype.val (Option.some_injective _ h3)), Set.ext fun c => ?_, fun b' => ⟨(P.position_of_mem hF h (hW b')).symm, f3 b'⟩⟩
  cases c with
  | none =>
    refine iff_of_false ?_ fun h1 => ?_
    · rintro ⟨b, hb⟩; exact absurd hb (Option.some_ne_none _)
    · exact hs _ (h1 (p.blockPartition.base_mem none)) floor_base_none
  | some c =>
    constructor
    · rintro ⟨b, hb⟩
      have h3 : f b = c.1 := congrArg Subtype.val (Option.some_injective _ hb)
      exact f2.subset ⟨b, h3⟩
    · intro hc
      obtain ⟨b, hb⟩ := f2.superset (show pieceSet c.1 ⊆ P.W from hc)
      exact ⟨b, congrArg some (Subtype.ext hb)⟩

/-! ## 5. Parts near a limit -/

section Near

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {R F : Set (NodedSurface.sigma Y).S} {𝓕 : BuildingFamily B R F} {N : ℕ} {L : BaseLoops B N} {β : ℝ → ℝ} {p' : (𝓕.PSp N hB) 0}

/-- **A point which does not lie on a trivial cylinder** has in its component points of `S°` which do not lie on a trivial cylinder of the glued building. -/
theorem exists_mem_dom_not_trivial (hp : IsMember 𝓕 L β p') (ha : SameAreas (𝓕.agrees_parO p') H B.u (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p') p'.1).u) {y : (NodedSurface.sigma Y).S} (hy : ¬ B.IsTrivialCyl y) :
    ∃ q ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p'.1), (∀ V : Set (NodedSurface.sigma Y).S, IsClopen V → (q ∈ V ↔ y ∈ V)) ∧ ¬ hp.bld.data.IsTrivialCyl (𝓕.prP p' q) := by
  have hk := 𝓕.agrees_parO p'
  obtain ⟨q, hq, hqV⟩ := exists_mem_dom (𝒟 := 𝓕.𝔅.𝒟) (gluePar p'.1) y
  refine ⟨q, hq, hqV, fun ht => ?_⟩
  have : LocallyConnectedSpace hp.bld.dom.S := ChartedSpace.locallyConnectedSpace E2 _
  have hK : IsClopen (connectedComponent (𝓕.prP p' q : hp.bld.dom.S)) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  obtain ⟨W₁, h1, h2⟩ := exists_clopen_lift hk hK
  have h3 := (trivial_iff_glued hk hp.isBuilding ha h1 hK h2).1 fun ζ hζ => ht.of_mem hζ
  exact hy (h3 _ ((hqV W₁ h1).1 ((h2 q hq).1 mem_connectedComponent)))

/-- **Parts near a limit with a marked sphere** fit, and the position of the part of the nearby building is the position of the part of the limit. -/
theorem fitsBlock_of_near {p : Building H 3 (δ.δ 0).δ} (hm : p.IsMarked) (Θ : Building.Iso (⟨_, B, hB⟩ : Building H 3 (δ.δ 0).δ) p) (hp : IsMember 𝓕 L β p')
    (ha : SameAreas (𝓕.agrees_parO p') H B.u (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p') p'.1).u) {α : Building H 3 (δ.δ 0).δ} (e : Building.Iso α hp.bld) (hα : α.IsMarked) (c : α.blockPartition.idx) (P : PartData p)
    (hW : ∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p'.1), 𝓕.prP p' y ∈ e.φ.φ '' α.blockPartition.set c ↔ Θ.φ.φ y ∈ P.W)
    (hl : floorIndex p'.1.1 P.l = α.data.floor (α.blockPartition.base c)) (hh : floorIndex p'.1.1 P.h = α.data.floor (α.blockPartition.base c)) : P.FitsBlock ∧ Position.key α .block c = P.pos := by
  have hk := 𝓕.agrees_parO p'
  have hmono := floorIndex_mono p'.1.1
  have hdom : ∀ y ∈ B.sphereMark, y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p'.1) := fun y hy => MultiDisks.core_subset_dom (𝓕.𝔅.free_subset_core _ (Or.inl (Or.inr hy.1)))
  have hmk : ∀ y ∈ B.sphereMark, 𝓕.prP p' y ∈ hp.bld.data.sphereMark := fun y hy => (sphereMark_member hp ha).superset ⟨y, hy, rfl⟩
  have hfl : ∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p'.1), hp.bld.data.floor (𝓕.prP p' y) = floorIndex p'.1.1 (B.floor y) := fun y hy => glueBuilding_floor hk hp.dom hy
  have hΘm : ∀ y, y ∈ B.sphereMark ↔ Θ.φ.φ y ∈ p.data.sphereMark := fun y => by
    rw [← Θ.sphereMark]; exact (Θ.φ.φ.injective.mem_set_image).symm
  have hem : ∀ y, y ∈ α.data.sphereMark ↔ e.φ.φ y ∈ hp.bld.data.sphereMark := fun y => by
    rw [← e.sphereMark]; exact (e.φ.φ.injective.mem_set_image).symm
  -- the floor of the sphere
  obtain ⟨m, hm1, -⟩ := hm.exists_sphere le_rfl (δ.δ 0).pos
  obtain ⟨m, rfl⟩ : ∃ y', Θ.φ.φ y' = m := Θ.φ.φ.surjective _
  have hmB : m ∈ B.sphereMark := (hΘm m).2 hm1
  have hs : α.sphereFloor = floorIndex p'.1.1 p.sphereFloor := by
    obtain ⟨x, hx⟩ : ∃ x, e.φ.φ x = 𝓕.prP p' m := e.φ.φ.surjective _
    have h1 : x ∈ α.data.sphereMark := (hem x).2 (hx ▸ hmk m hmB)
    rw [← hα.floor_eq h1, ← e.floor, hx, hfl m (hdom m hmB), ← hm.floor_eq hm1, Θ.floor]
  -- points with marks
  have hmW : ∀ y ∈ B.sphereMark, (Θ.φ.φ y ∈ P.W ↔ c = none) := fun y hy => by
    rw [← hW y (hdom y hy)]
    obtain ⟨x, hx⟩ : ∃ x, e.φ.φ x = 𝓕.prP p' y := e.φ.φ.surjective _
    have h1 : x ∈ α.blockPartition.set none := hα.mark_subset ((hem x).2 (hx ▸ hmk y hy))
    rw [← hx]
    refine (show e.φ.φ x ∈ e.φ.φ '' α.blockPartition.set c ↔ x ∈ α.blockPartition.set c from e.φ.φ.injective.mem_set_image).trans ?_
    refine ⟨fun h2 => ?_, fun h2 => h2 ▸ h1⟩
    by_contra h3
    exact disjoint_left.1 (α.blockPartition.disjoint h3) h2 h1
  have hne : (p.data.sphereMark ∩ P.W).Nonempty ↔ c = none := by
    constructor
    · rintro ⟨x, h1, h2⟩
      obtain ⟨y, rfl⟩ : ∃ y', Θ.φ.φ y' = x := Θ.φ.φ.surjective _
      exact (hmW y ((hΘm y).2 h1)).1 h2
    · exact fun h => ⟨_, hm1, (hmW m hmB).2 h⟩
  have hWc : IsClopen (Θ.φ.φ ⁻¹' P.W) := P.range.clopen.preimage Θ.φ.φ.continuous
  by_cases hc : c = none
  · subst hc
    have hN := hne.2 rfl
    have hsub : p.floorPart p.sphereFloor ⊆ P.W := by
      rintro x ⟨h1, h2⟩
      obtain ⟨y, rfl⟩ : ∃ y', Θ.φ.φ y' = x := Θ.φ.φ.surjective _
      obtain ⟨q, hq, hqV, hqt⟩ := exists_mem_dom_not_trivial hp ha (y := y) fun h3 => h2 ((isTrivialCyl_iso Θ y).2 h3)
      have h3 : B.floor q = B.floor y := (hqV {z | B.floor z = B.floor y} (hB.isClopen_floor fun i => i = B.floor y)).2 rfl
      refine (hqV _ hWc).1 ((hW q hq).1 ?_)
      obtain ⟨x, hx⟩ : ∃ x, e.φ.φ x = 𝓕.prP p' q := e.φ.φ.surjective _
      refine ⟨x, ⟨?_, fun h4 => hqt ?_⟩, hx⟩
      · rw [← e.floor, hx, hfl q hq, h3, hs, ← h1, Θ.floor]
      · rw [← hx]; exact (isTrivialCyl_iso e x).2 h4
    have hmark : P.y.IsMarked := by
      refine P.isMarked_y hm (hm.mark_subset.trans hsub) fun A hA hAc hAne hAn => ?_
      by_contra ht
      push Not at ht
      have hnode : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → (gluePar p'.1).at' z ≠ 0 → z ∈ Θ.φ.φ ⁻¹' A → z' ∈ Θ.φ.φ ⁻¹' A := fun z z' hz h0 h1 => by
        have h2 : IsClopen (e.φ.φ '' α.blockPartition.set none) := 
          ⟨e.φ.φ.toHomeomorph.isClosedMap _ (α.blockPartition.isPart none).clopen.1, e.φ.φ.toHomeomorph.isOpenMap _ (α.blockPartition.isPart none).clopen.2⟩
        have h3 : z' ∈ Θ.φ.φ ⁻¹' P.W := (mem_iff_of_glued_node hk hWc (W' := e.φ.φ '' α.blockPartition.set none) hW hz h0).1 (hA h1)
        exact hAn _ _ ((Θ.φ.mem_nodes_iff _ _).2 hz) h1 h3
      obtain ⟨V, hV, hVA⟩ := exists_clopen_image hk (hAc.preimage Θ.φ.φ.continuous) hnode
      have hVt := (trivial_iff_glued hk hp.isBuilding ha (hAc.preimage Θ.φ.φ.continuous) hV hVA).2 fun y hy => (isTrivialCyl_iso Θ y).1 (ht _ hy)
      obtain ⟨x, hx⟩ := hAne
      obtain ⟨y, rfl⟩ : ∃ y', Θ.φ.φ y' = x := Θ.φ.φ.surjective _
      obtain ⟨q, hq, hqV⟩ := exists_mem_dom (𝒟 := 𝓕.𝔅.𝒟) (gluePar p'.1) y
      have hqA : Θ.φ.φ q ∈ A := (hqV _ (hAc.preimage Θ.φ.φ.continuous)).2 hx
      obtain ⟨x, h4, h5⟩ := (hW q hq).2 (hA hqA)
      exact h4.2 ((isTrivialCyl_iso e x).1 (h5 ▸ hVt _ ((hVA q hq).2 hqA)))
    refine ⟨⟨fun _ => hsub, fun _ => hmark, fun h => absurd hN h⟩, ?_⟩
    rw [P.pos_of_nonempty hN, Position.key, floor_base_none, Position.of_self]
  · have hN : ¬ (p.data.sphereMark ∩ P.W).Nonempty := fun h => hc (hne.1 h)
    have hcf : α.data.floor (α.blockPartition.base c) ≠ α.sphereFloor := fun h => hc ((floor_base_eq_iff c).1 h)
    have hfloor : P.h < p.sphereFloor ∨ p.sphereFloor < P.l := by
      by_contra h
      push Not at h
      have h1 := hmono h.1
      have h2 := hmono h.2
      omega
    refine ⟨⟨fun h => absurd h hN, fun h => absurd h hN, fun _ => hfloor⟩, ?_⟩
    rw [Position.key]
    by_cases h : P.h < p.sphereFloor
    · have h1 := hmono h.le
      rw [P.pos_of_lt hN h, Position.of_lt (by omega)]
    · have h1 := hmono (hfloor.resolve_left h).le
      rw [P.pos_of_gt hN h, Position.of_gt (by omega)]

end Near

/-! ## 6. The keys -/

/-- The position of the part `P` of a limit: for the block key by the floors, and otherwise the same as for the building. -/
def Position.partPos {p : Building H 3 (δ.δ 0).δ} : Position → PartData p → Position
  | .below, _ => .below
  | .block, P => P.pos
  | .above, _ => .above

/-- The part `c` of `α` and the part `P` of the limit have the same position. -/
def Position.Side {p : Building H 3 (δ.δ 0).δ} (α : Building H 3 (δ.δ 0).δ) (P : PartData p) : ∀ a : Position, (a.part α).idx → Prop
  | .below, _ => True
  | .block, c => Position.key α .block c = P.pos
  | .above, _ => True

/-- **The keys for the parts of the limits of buildings with a marked sphere.** -/
@[reducible] def markedPartKeys (δ : WeightSequence J) : PartKeys δ (Position × BClass H) where
  toDataKeys := markedDataKeys δ
  Fits a _ P := a.1 = .block → P.FitsBlock
  partKey a _ P := (a.1.partPos P, P.y.cls)
  Side a α c _ P := a.1.Side α P c
  mem_partKey := by
    rintro ⟨_ | _ | _, b⟩ p P h hF
    · exact ⟨fun h => (by cases h), rfl⟩
    · refine ⟨fun h1 => (hF rfl).isMarked ?_, rfl⟩
      by_contra h2
      change P.pos = .block at h1
      by_cases h3 : P.h < p.sphereFloor
      · rw [P.pos_of_lt h2 h3] at h1; cases h1
      · rw [P.pos_of_gt h2 h3] at h1; cases h1
    · exact ⟨fun h => (by cases h), rfl⟩
  pieces := by
    have key : ∀ {α β : Building H 3 (δ.δ 0).δ}, Building.Iso α β → α.cls = β.cls := fun f => (cls_eq_of_iso f).symm
    rintro ⟨_ | _ | _, b⟩ p P h hF
    · obtain ⟨f, h1, h2, h3⟩ := P.piecesOfPart
      exact ⟨f, h1, h2, fun b => ⟨Prod.ext rfl (key (h3 b).choose), h3 b⟩⟩
    · suffices H : ∀ k : Position × BClass H, k = (P.pos, P.y.cls) → (letI := (markedDataKeys δ).part k P.y; letI := p.blockPartition; ∃ f : P.y.floorPieces → p.floorPieces, Injective f ∧ Set.range f = {b | Building.pieceSet b ⊆ P.W} ∧
          ∀ b', (markedDataKeys δ).key k P.y b' = (markedDataKeys δ).key (.block, b) p (f b') ∧ ∃ Ψ : Building.Iso (P.y.piece b') (p.piece (f b')), ∀ z, p.pieceIncl (f b') (Ψ.φ.φ z) = P.ε (P.y.pieceIncl b' z)) from H _ rfl
      intro k hk
      by_cases hN : (p.data.sphereMark ∩ P.W).Nonempty
      · obtain ⟨f, h1, h2, h3⟩ := P.pieces_block (h.1 rfl) (hF rfl) hN
        rw [P.pos_of_nonempty hN] at hk
        subst hk
        exact ⟨f, h1, h2, fun b => ⟨Prod.ext (h3 b).1 (key (h3 b).2.choose), (h3 b).2⟩⟩
      · obtain ⟨f, h1, h2, h3⟩ := P.pieces_other (hF rfl) hN
        by_cases h4 : P.h < p.sphereFloor
        · have hpos := P.pos_of_lt hN h4
          rw [hpos] at h3 hk
          subst hk
          exact ⟨f, h1, h2, fun b => ⟨Prod.ext (h3 b).1 (key (h3 b).2.choose), (h3 b).2⟩⟩
        · have hpos := P.pos_of_gt hN h4
          rw [hpos] at h3 hk
          subst hk
          exact ⟨f, h1, h2, fun b => ⟨Prod.ext (h3 b).1 (key (h3 b).2.choose), (h3 b).2⟩⟩
    · obtain ⟨f, h1, h2, h3⟩ := P.piecesOfPart
      exact ⟨f, h1, h2, fun b => ⟨Prod.ext rfl (key (h3 b).choose), h3 b⟩⟩
  subset_of_fits := by
    rintro ⟨_ | _ | _, b⟩ p P h hF c hc
    · exact (partKeysClass δ).subset_of_fits b p P h.2 trivial c hc
    · have hF := hF rfl
      cases c with
      | none =>
        refine hF.subset ?_
        by_contra hN
        have h1 := P.range.floor_ge _ hc
        have h2 := P.range.floor_le _ hc
        have h3 := hF.floor hN
        have h4 : p.data.floor (p.blockPartition.base none) = p.sphereFloor := floor_base_none
        change P.l ≤ p.data.floor (p.blockPartition.base none) at h1
        change p.data.floor (p.blockPartition.base none) ≤ P.h at h2
        omega
      | some c => exact (partKeysClass δ).subset_of_fits b p P h.2 trivial c.1 hc
    · exact (partKeysClass δ).subset_of_fits b p P h.2 trivial c hc
  near := by
    rintro ⟨_ | _ | _, b⟩ p h I _ Y B hB Θ R F 𝓕 N L β p' hp ha α e hα c P - hW - hl
    · exact ⟨fun h => (by cases h), trivial⟩
    · have h1 := fitsBlock_of_near (h.1 rfl) Θ hp ha e (hα.1 rfl) c P hW hl.1 hl.2
      exact ⟨fun _ => h1.1, h1.2⟩
    · exact ⟨fun h => (by cases h), trivial⟩
  key_eq := by
    rintro ⟨_ | _ | _, b⟩ α c p P hα h hF hS hcl
    · exact Prod.ext rfl hcl
    · exact Prod.ext hS hcl
    · exact Prod.ext rfl hcl

end SFT
