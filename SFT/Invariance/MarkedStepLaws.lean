import SFT.Invariance.MarkedPartKeys
import SFT.Invariance.MarkedInterleave
import SFT.Invariance.SphereFloorStratum
import SFT.Perturbation.ProductPositionReduced
import SFT.Building.InterleaveAssembly

/-!
# The conditions of the induction step for the buildings with a marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 and 18.

The step of the induction for keys of the parts uses two properties of the keys. For the keys `Position × BClass H` of `markedDataKeys` they are proved here.

* **`keysInterleave_marked`**: the limits of the parts can be interleaved;
* **`keysAlongFaces_marked`**: along a stratum the parts of a system are parts of the buildings, and the key of a part is constant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. Positions and orderings -/

/-- The position of a floor from its comparison with the floor of the sphere. -/
def Position.ofOrd : Ordering → Position
  | .lt => .below
  | .eq => .block
  | .gt => .above

/-- The comparison which belongs to a position. -/
def Position.toOrd : Position → Ordering
  | .below => .lt
  | .block => .eq
  | .above => .gt

theorem Position.toOrd_ofOrd (o : Ordering) : (ofOrd o).toOrd = o := by cases o <;> rfl

theorem Position.of_eq_ofOrd (s i : ℕ) : Position.of s i = ofOrd (cmp i s) := by
  rcases lt_trichotomy i s with h | h | h
  · rw [of_lt h, (cmp_eq_lt_iff _ _).2 h]; rfl
  · rw [h, of_self, (cmp_eq_eq_iff _ _).2 rfl]; rfl
  · rw [of_gt h, (cmp_eq_gt_iff _ _).2 h]; rfl

theorem Position.key_below (β : Building H 3 (δ.δ 0).δ) (c : (Position.below.part β).idx) : Position.key β .below c = .below := rfl

theorem Position.key_above (β : Building H 3 (δ.δ 0).δ) (c : (Position.above.part β).idx) : Position.key β .above c = .above := rfl

/-- The position of a part as a key. -/
theorem key_block_eq (β : Building H 3 (δ.δ 0).δ) (b : β.BlockIdx) : Position.key β .block b = .ofOrd (β.blockPos b) := by
  cases b with
  | none =>
    change Position.of _ _ = _
    rw [floor_base_none, Position.of_self]; rfl
  | some p => exact Position.of_eq_ofOrd _ _

/-- The part as a building is the part of the partition. -/
theorem buildingClass_blockPart (β : Building H 3 (δ.δ 0).δ) (b : β.BlockIdx) : buildingClass δ (β.blockPart b) = buildingClass δ (letI := β.blockPartition; β.piece (show β.blockPartition.idx from b)) := by
  cases b with
  | none => exact buildingClass_eq.2 (nonempty_iso_block β)
  | some p => rfl

theorem cls_eq_of_buildingClass {α β : Building H 3 (δ.δ 0).δ} (h : buildingClass δ α = buildingClass δ β) : α.cls = β.cls := by
  obtain ⟨f⟩ := buildingClass_eq.1 h
  exact (cls_eq_of_iso f).symm

/-! ## 2. Limits of the parts -/

/-- **The limits of the parts of the buildings with a marked sphere can be interleaved**, and the parts of the limit have the keys of the parts of the limits. -/
theorem keysInterleave_marked (δ : WeightSequence J) : letI := markedDataKeys δ; KeysInterleave δ (Position × BClass H) := by
  letI := markedDataKeys δ
  rintro 𝒰 h𝒰 ⟨_ | _ | _, a⟩ α h1 h2 K _ e k hk y h4 h5 h6
  · obtain ⟨p, p1, p2, p3, p4, p5⟩ := (piecesInterleave δ).keys 𝒰 h𝒰 a α h1 (fun i => (h2 i).2) K e (fun c => (k c).2) (fun i c => congrArg Prod.snd (hk i c)) y h4 (fun c => (h5 c).2) h6
    refine ⟨p, p1, p2, ⟨fun h => (by cases h), p3⟩, p4, fun b => ?_⟩
    obtain ⟨c, b', q1, q2⟩ := p5 b
    refine ⟨c, ?_⟩
    rw [show k c = (.below, (k c).2) from Prod.ext (congrArg Prod.fst (hk 0 c)).symm rfl]
    exact ⟨b', q1, Prod.ext rfl q2⟩
  · have hpos : ∀ i c, (α i).blockPos (e i c) = (k c).1.toOrd := fun i c => by
      rw [← hk i c]
      change _ = (Position.key (α i) .block (e i c)).toOrd
      rw [key_block_eq, Position.toOrd_ofOrd]
    obtain ⟨p, p1, p2, p3, p4, p5, p6⟩ := exists_limit_blockParts h𝒰 (fun i => (h2 i).1 rfl) h1 (fun i => (h2 i).2) e (fun c => (k c).1.toOrd) hpos h4 fun c =>
      (h6 c).congr fun i => (buildingClass_blockPart (α i) (e i c)).symm
    refine ⟨p, p1, p2, ⟨fun _ => p4, p3⟩, p5, fun b => ?_⟩
    obtain ⟨c, h⟩ := p6 b
    refine ⟨c, ?_⟩
    obtain ⟨⟨_ | _ | _, d⟩, hd⟩ : ∃ d, k c = d := ⟨_, rfl⟩ <;> rw [hd] at h ⊢
    · obtain ⟨-, b', q1, q2⟩ := h.resolve_left fun h => by cases h.1
      have q3 := (buildingClass_blockPart p b).symm.trans q1
      exact ⟨b', q3, Prod.ext ((key_block_eq p b).trans (congrArg Position.ofOrd q2)) (cls_eq_of_buildingClass q3)⟩
    · obtain ⟨-, b', q1, q2⟩ := h.resolve_right fun h => h.1 rfl
      have q3 := ((buildingClass_blockPart p b).symm.trans q1).trans (buildingClass_blockPart (y c) b')
      exact ⟨b', q3, Prod.ext ((key_block_eq p b).trans ((congrArg Position.ofOrd q2).trans (key_block_eq (y c) b').symm)) (cls_eq_of_buildingClass q3)⟩
    · obtain ⟨-, b', q1, q2⟩ := h.resolve_left fun h => by cases h.1
      have q3 := (buildingClass_blockPart p b).symm.trans q1
      exact ⟨b', q3, Prod.ext ((key_block_eq p b).trans (congrArg Position.ofOrd q2)) (cls_eq_of_buildingClass q3)⟩
  · obtain ⟨p, p1, p2, p3, p4, p5⟩ := (piecesInterleave δ).keys 𝒰 h𝒰 a α h1 (fun i => (h2 i).2) K e (fun c => (k c).2) (fun i c => congrArg Prod.snd (hk i c)) y h4 (fun c => (h5 c).2) h6
    refine ⟨p, p1, p2, ⟨fun h => (by cases h), p3⟩, p4, fun b => ?_⟩
    obtain ⟨c, b', q1, q2⟩ := p5 b
    refine ⟨c, ?_⟩
    rw [show k c = (.above, (k c).2) from Prod.ext (congrArg Prod.fst (hk 0 c)).symm rfl]
    exact ⟨b', q1, Prod.ext rfl q2⟩

/-! ## 3. The keys along a stratum -/

/-- The parts of a system at a building with a marked sphere are parts of the buildings near it, for the partition with the block. -/
theorem hasParts_block {R : CRRep δ} {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ markedSet δ) : letI : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.blockPartition
    ∀ (𝒥 : Type) (_ : Finite 𝒥) (F : FaceSetup R x 𝒥) (e : 𝒥 ≃ (bld F.hB).floorPieces), (∀ b, ∃ g : Building.Iso (bld (F.𝔓.hC b)) ((bld F.hB).piece (e b)), ∀ y, (bld F.hB).pieceIncl (e b) (g.φ.φ y) = F.𝔓.e b y) → F.HasParts := by
  letI : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.blockPartition
  intro 𝒥 h𝒥 F e he
  have hm : (bld F.hB).IsMarked := by
    obtain ⟨f⟩ := F.nonempty_isoCenter
    have h1 : (F.T.bld (R.S.A.X.PObj.levelVal 1 x)).IsMarked := mem_markedSet.1 ((buildingClass_bld F.T F.T.mem).symm ▸ hx)
    exact h1.iso f.symm le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have h1 : ∀ b, range (F.𝔓.e b) = (bld F.hB).blockPartition.set (e b) := fun b => by
    obtain ⟨g, hg⟩ := he b
    have h3 : range ((bld F.hB).pieceIncl (e b)) = pieceSet (e b) := (bld F.hB).dom.range_incl _
    refine Eq.trans ?_ h3
    rw [← g.φ.surjective.range_comp]
    exact congrArg range (funext fun y => (hg y).symm)
  have h2 : ∀ b, e b ≠ none → (bld (F.𝔓.hC b)).cls.IsConn := fun b hb => by
    obtain ⟨g, -⟩ := he b
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hb
    rw [hd] at g
    rw [← cls_eq_of_iso g]
    exact Building.cls_pieceBuilding_isConn d.1
  exact fun p hp hr ha hq b => F.exists_blockPart hp hr hm e h1 h2 ha (hq b)

/-- **The parts along a stratum of the buildings with a marked sphere**: the parts of a system at such a building are parts of the buildings near it, and the key of a part is given by its floor and its class. -/
theorem keysAlongFaces_marked (R : CRRep δ) : letI := markedDataKeys δ; KeysAlongFaces (Position × BClass H) R := by
  letI := markedDataKeys δ
  constructor
  · rintro ⟨_ | _ | _, a⟩ x hx
    · exact fun 𝒥 h𝒥 F e he => F.hasParts_of_isConn fun b => Building.isConn_of_iso_piece (he b).choose
    · exact hasParts_block (hx.1 rfl)
    · exact fun 𝒥 h𝒥 F e he => F.hasParts_of_isConn fun b => Building.isConn_of_iso_piece (he b).choose
  · rintro ⟨_ | _ | _, a⟩ x T hx
    · exact .of_forall fun y _ c c' _ h => Prod.ext ((Position.key_below _ c).trans (Position.key_below _ c').symm) h
    · filter_upwards [eventually_sphereFloor T (hx.1 rfl)] with y hy hd c c' h1 h2
      exact Prod.ext (congrArg₂ Position.of (hy hd) h1) h2
    · exact .of_forall fun y _ c c' _ h => Prod.ext ((Position.key_above _ c).trans (Position.key_above _ c').symm) h

end SFT
