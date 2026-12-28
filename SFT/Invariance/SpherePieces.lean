import SFT.Invariance.SphereSolutions
import SFT.Invariance.SphereCompSet
import SFT.Invariance.MarkedKeys

/-!
# The parts of a building with a constant marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15.

Let `α'` be the building `α` with the constant map `(h(α), q)` on the marked sphere. The parts of `α'` are the parts of `α` (`isPart_setSphere`). A part which does not meet the sphere is the same building (`part_setSphere_of_disjoint`), and a part which contains the sphere is the part of `α` with the constant map on its marked sphere (`part_setSphere_of_subset`). The pieces of the partition with one block correspond to each other, with the same keys.

**`mem_prodSols_setSphere`**: if the data of the earlier blocks do not depend on the map on the marked sphere, then `(α, t)` is a product of solutions if and only if `α` is holomorphic on the marked sphere and `(α', t)` is a product of solutions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. Parts of data with a constant map on a set -/

namespace BuildingData

variable {X : NodedSurface} {B : BuildingData H X} {C W : Set X.S} {l m : ℕ} {a₀ : ℝ} {q : Q}

theorem constOn_restrict (hW : IsClopen W) : (B.constOn C a₀ q).restrict hW l m = (B.restrict hW l m).constOn (X.incl hW ⁻¹' C) a₀ q := rfl

/-- A constant map on the empty set. -/
theorem constOn_of_empty (h : C = ∅) : B.constOn C a₀ q = B := by
  subst h
  simp only [constOn, mem_empty_iff_false, if_false]

theorem constOn_restrict_of_disjoint (hW : IsClopen W) (hd : Disjoint W C) : (B.constOn C a₀ q).restrict hW l m = B.restrict hW l m := by
  rw [constOn_restrict]
  exact constOn_of_empty (eq_empty_of_forall_notMem fun y hy => disjoint_left.1 hd (X.incl_mem hW y) hy)

end BuildingData

namespace Building

variable {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (q : Q)

/-! ## 2. Parts -/

/-- **The parts are the same.** -/
theorem isPart_setSphere {W : Set α.dom.S} {l m : ℕ} (hp : α.data.IsPart W l m) : (α.setSphere h q).data.IsPart W l m where
  clopen := hp.clopen
  node := hp.node
  le := hp.le
  floor_ge := hp.floor_ge
  floor_le := hp.floor_le
  neg := hp.neg
  pos := hp.pos
  nontrivial i h1 h2 := let ⟨x, h3, h4, h5⟩ := hp.nontrivial i h1 h2; ⟨x, h3, h4, fun h6 => h5 ((setSphere_isTrivialCyl h x).1 h6)⟩

/-- **A part which does not meet the marked sphere is the same building.** -/
theorem part_setSphere_of_disjoint {W : Set α.dom.S} {l m : ℕ} (hp : α.data.IsPart W l m) (hp' : (α.setSphere h q).data.IsPart W l m) (hd : Disjoint W α.sphereSet) : part hp' = part hp := by
  exact ext_data rfl (BuildingData.constOn_restrict_of_disjoint hp.clopen hd)

theorem range_partIncl {W : Set α.dom.S} {l m : ℕ} (hp : α.data.IsPart W l m) : range (partIncl hp) = W := α.dom.range_incl hp.clopen

section Contains

variable {h} {W : Set α.dom.S} {l m : ℕ} (hp : α.data.IsPart W l m) (hW : α.data.sphereMark ⊆ W)
include hW

theorem image_mark_part : partIncl hp '' (part hp).data.sphereMark = α.data.sphereMark := by
  refine Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact ((agree_part hp).sphereMark y).2 hy) fun x hx => ?_
  obtain ⟨y, rfl⟩ := (range_partIncl hp).superset (hW hx)
  exact ⟨y, ((agree_part hp).sphereMark y).1 hx, rfl⟩

/-- The marked sphere of a part. -/
theorem mem_sphereSet_part (y : (part hp).dom.S) : partIncl hp y ∈ α.sphereSet ↔ y ∈ (part hp).sphereSet := by
  have hA := agree_part hp
  have hcl : IsClosed (range (partIncl hp)) := by rw [range_partIncl]; exact hp.clopen.1
  have key : ∀ x, partIncl hp y ∈ connectedComponent (partIncl hp x) ↔ y ∈ connectedComponent x := fun x => by
    rw [← hA.emb.image_connectedComponent hcl, hA.emb.injective.mem_set_image]
  constructor
  · rintro ⟨_, hx, hy⟩
    rw [← image_mark_part hp hW] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    exact ⟨x, hx, (key x).1 hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨_, (hA.sphereMark x).2 hx, (key x).2 hy⟩

/-- **The height of the marked sphere is the same in the part.** -/
theorem sphereLevel_part (h : α.IsMarked) (hm : (part hp).IsMarked) : (part hp).sphereLevel hm = α.sphereLevel h := by
  classical
  have hA := agree_part hp
  have hcl : IsClosed (range (partIncl hp)) := by rw [range_partIncl]; exact hp.clopen.1
  have h1 : ((part hp).sphereCentres hm).image (partIncl hp) = α.sphereCentres h := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · rw [← Finset.coe_subset, Finset.coe_image, coe_sphereCentres, coe_sphereCentres, ← image_mark_part hp hW]
      exact NodedSurface.centres_emb hA.emb hcl _
    · rw [Finset.card_image_of_injective _ hA.emb.injective, card_sphereCentres, card_sphereCentres]
  rw [sphereLevel, sphereLevel, card_sphereCentres, card_sphereCentres, ← h1, Finset.sum_image fun _ _ _ _ h => hA.emb.injective h]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => hA.a x)

/-- **A part which contains the marked sphere** is the part of `α` with the constant map on its marked sphere. -/
theorem part_setSphere_of_subset (h : α.IsMarked) (hp' : (α.setSphere h q).data.IsPart W l m) (hm : (part hp).IsMarked) : part hp' = (part hp).setSphere hm q := by
  refine ext_data rfl ?_
  change (α.data.restrict hp.clopen l m).constOn (partIncl hp ⁻¹' α.sphereSet) (α.sphereLevel h) q = (part hp).data.constOn (part hp).sphereSet ((part hp).sphereLevel hm) q
  have h1 : partIncl hp ⁻¹' α.sphereSet = (part hp).sphereSet := ext (mem_sphereSet_part hp hW)
  rw [sphereLevel_part hp hW h hm, ← h1]
  rfl

end Contains

/-! ## 3. The class -/

/-- **The class is the same.** -/
theorem cls_setSphere : (α.setSphere h q).cls = α.cls := by
  refine Prod.ext rfl ?_
  change (α.setSphere h q).data.partArea univ = α.data.partArea univ
  have hC := h.isClopen_sphereSet
  obtain ⟨x, hx⟩ := h.nonempty_mark
  have : Nonempty α.dom.S := ⟨x⟩
  have h0 : α.data.partArea α.sphereSet = 0 := by
    rw [h.sphereSet_eq hx, ← (h.component hx).2.2.1]
    exact congrArg (fun t => t.1.1) (h.component hx).2.2.2
  have e : (univ : Set α.dom.S) = α.sphereSet ∪ α.sphereSetᶜ := (union_compl_self _).symm
  refine (congrArg (α.setSphere h q).data.partArea e).trans (Eq.trans ?_ (congrArg α.data.partArea e).symm)
  refine ((α.setSphere h q).isBuilding.partArea_union le_rfl (δ.δ 0).pos hC hC.compl disjoint_compl_right).trans (Eq.trans ?_ (α.isBuilding.partArea_union le_rfl (δ.δ 0).pos hC hC.compl disjoint_compl_right).symm)
  rw [h0]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (BuildingData.constOn_integral_mem hC Subset.rfl).trans (surfaceIntegral_zero (X := α.dom.conn))
  · exact BuildingData.constOn_integral_notMem hC disjoint_compl_left

/-! ## 4. The pieces of the partition with one block -/

/-- The sphere lies in the block. -/
theorem IsMarked.sphereSet_subset (h : α.IsMarked) : α.sphereSet ⊆ α.floorPart α.sphereFloor := by
  obtain ⟨x, hx⟩ := h.nonempty_mark
  rw [h.sphereSet_eq hx]
  exact (α.isPart_floorPart α.sphereFloor_le).clopen.connectedComponent_subset (h.mark_subset hx)

/-- The sphere lies on the same floor. -/
theorem sphereFloor_setSphere : (α.setSphere h q).sphereFloor = α.sphereFloor := by
  obtain ⟨x, hx⟩ := h.nonempty_mark
  exact ((h.setSphere q).floor_eq (x := x) ((sphereMark_setSphere h).superset hx)).symm.trans (h.floor_eq hx)

/-- **The pieces of `α'` are pieces of `α`**, on the same floors. -/
theorem exists_blockPiece (c : (α.setSphere h q).blockPartition.idx) : ∃ c' : α.blockPartition.idx, (α.setSphere h q).blockPartition.set c = α.blockPartition.set c' ∧
    α.data.floor ((α.setSphere h q).blockPartition.base c) = α.data.floor (α.blockPartition.base c') ∧ (c = none ↔ c' = none) := by
  cases c with
  | none =>
    refine ⟨none, ?_, ?_, iff_of_true rfl rfl⟩
    · ext x
      exact and_congr (iff_of_eq (congrArg (α.data.floor x = ·) (sphereFloor_setSphere h q))) (not_congr (setSphere_isTrivialCyl h x))
    · exact ((α.setSphere h q).floor_base_none).trans ((sphereFloor_setSphere h q).trans α.floor_base_none.symm)
  | some p =>
    obtain ⟨p, hp⟩ := p
    have h1 : p.1 ∈ α.connPieces := by
      obtain ⟨x, hx, ht⟩ := (α.setSphere h q).mem_floorPieces.1 p.2
      exact α.mem_floorPieces.2 ⟨x, hx, fun h2 => ht ((setSphere_isTrivialCyl h x).2 h2)⟩
    let p' : α.floorPieces := ⟨p.1, h1⟩
    have h2 : (pieceSet (α := α.setSphere h q) p : Set α.dom.S) = pieceSet p' := ext fun x => ((α.setSphere h q).mem_pieceSet_iff p x).trans (α.mem_pieceSet_iff p' x).symm
    have h3 : α.data.floor (pieceBase (α := α.setSphere h q) p) = pieceFloor p' := floor_of_mem_pieceSet (h2.subset (pieceBase_mem_pieceSet (α := α.setSphere h q) p))
    exact ⟨some ⟨p', fun h4 => hp (h3.trans (h4.trans (sphereFloor_setSphere h q).symm))⟩, h2, h3, iff_of_false (Option.some_ne_none _) (Option.some_ne_none _)⟩

/-- **Every piece of `α` is a piece of `α'`.** -/
theorem exists_blockPiece' (c' : α.blockPartition.idx) : ∃ c : (α.setSphere h q).blockPartition.idx, (α.setSphere h q).blockPartition.set c = α.blockPartition.set c' ∧
    α.data.floor ((α.setSphere h q).blockPartition.base c) = α.data.floor (α.blockPartition.base c') ∧ (c = none ↔ c' = none) := by
  have h1 := α.blockPartition.base_mem c'
  obtain ⟨c, hc⟩ := (α.setSphere h q).blockPartition.exists_mem (x := α.blockPartition.base c') fun h2 => α.blockPartition.not_cyl h1 ((setSphere_isTrivialCyl h _).1 h2)
  obtain ⟨c'', a, b, d⟩ := exists_blockPiece h q c
  obtain rfl : c'' = c' := by
    by_contra h3
    exact disjoint_left.1 (α.blockPartition.disjoint h3) (a.subset hc) h1
  exact ⟨c, a, b, d⟩

theorem part_congr {W W' : Set α.dom.S} {l l' : ℕ} (hp : α.data.IsPart W l l) (hp' : α.data.IsPart W' l' l') (hW : W = W') (hl : l = l') : part hp = part hp' := by
  subst hW hl; rfl

/-- The block as a piece has a marked sphere. -/
theorem IsMarked.isMarked_piece (h : α.IsMarked) : letI := α.blockPartition; (α.piece (none : α.blockPartition.idx)).IsMarked := by
  obtain ⟨f⟩ := _root_.SFT.nonempty_iso_block α
  exact h.isMarked_block.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt

/-- **The pieces off the block are the same buildings.** -/
theorem piece_setSphere_some {c : (α.setSphere h q).blockPartition.idx} {c' : α.blockPartition.idx} (hs : (α.setSphere h q).blockPartition.set c = α.blockPartition.set c')
    (hf : α.data.floor ((α.setSphere h q).blockPartition.base c) = α.data.floor (α.blockPartition.base c')) (hc : c' ≠ none) :
    (letI := (α.setSphere h q).blockPartition; (α.setSphere h q).piece c) = (letI := α.blockPartition; α.piece c') := by
  have hp := α.blockPartition.isPart c'
  refine (part_congr (α := α.setSphere h q) ((α.setSphere h q).blockPartition.isPart c) (isPart_setSphere h q hp) hs hf).trans (part_setSphere_of_disjoint h q hp _ ?_)
  exact (α.blockPartition.disjoint hc).mono_right h.sphereSet_subset

/-- **The block of `α'`** is the block of `α` with the constant map on its marked sphere. -/
theorem piece_setSphere_none : (letI := (α.setSphere h q).blockPartition; (α.setSphere h q).piece (none : (α.setSphere h q).blockPartition.idx)) =
    (letI := α.blockPartition; (α.piece (none : α.blockPartition.idx)).setSphere h.isMarked_piece q) := by
  obtain ⟨c', hs, hf, hc⟩ := exists_blockPiece h q none
  obtain rfl := hc.1 rfl
  have hp := α.blockPartition.isPart none
  exact (part_congr (α := α.setSphere h q) ((α.setSphere h q).blockPartition.isPart none) (isPart_setSphere h q hp) hs hf).trans (part_setSphere_of_subset q hp h.mark_subset h _ h.isMarked_piece)

/-- The trivial cylinders of `α'` are holomorphic if and only if those of `α` are. -/
theorem cylHolomorphic_setSphere : (α.setSphere h q).CylHolomorphic ↔ α.CylHolomorphic := by
  refine forall_congr' fun x => ?_
  rw [setSphere_isTrivialCyl h x]
  refine imp_congr_right fun ht => ?_
  have hx : x ∉ α.sphereSet := fun h1 => (h.sphereSet_subset h1).2 ht
  have h1 : (α.setSphere h q).crSection δ x = α.crSection δ x := (congrFun (congrArg (fun e : (α.setSphere h q).Forms => e.down.1) (setSphereForm_cr (q := q) h)) x).symm.trans (setSphereForm_notMem h α.cr hx)
  rw [h1]

/-- A holomorphic building with a constant marked sphere is holomorphic. -/
theorem IsHolomorphic.setSphere (hα : α.IsHolomorphic) : (α.setSphere h q).IsHolomorphic :=
  cr_eq_zero_iff.1 (by rw [← setSphereForm_cr h, cr_eq_zero_iff.2 hα, map_zero])

end Building

/-! ## 5. Solutions -/

/-- **Solutions of data which do not depend on the map on the marked sphere.** -/
theorem ClassData.SphereFree.mem_sols_setSphere {D : ClassData δ} (hD : D.SphereFree) (hv : D.SphereVanish) (hU : D.U ⊆ D.Up) {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (q : Q) {t : ℝ} :
    (buildingClass δ α, t) ∈ D.sols ↔ SphereZero α.cr ∧ (buildingClass δ (α.setSphere h q), t) ∈ D.sols := by
  have key : ∀ {β : Building H 3 (δ.δ 0).δ} (hβ : β.IsMarked) (q : Q), (buildingClass δ β, t) ∈ D.sols → SphereZero β.cr ∧ (buildingClass δ (β.setSphere hβ q), t) ∈ D.sols := fun {β} hβ q h1 => by
    obtain ⟨h2, h3, e, h4, h5⟩ := ClassData.mem_sols.1 h1
    have h6 := hv β (hU h2) e h4
    refine ⟨h5 ▸ h6.smul t, hD.sols (ClassData.mem_sols.2 ⟨?_, h3, β.setSphereForm hβ q e, ?_, ?_⟩)⟩
    · have h7 := (hD.mem_iff _ (hD.sub (hU h2)) q).2 (hU h2)
      rwa [setSphereClass_buildingClass hβ] at h7
    · have h7 := hD.value (formClass β e) (hU h2) q
      rw [viaSphere_formClass hβ, if_pos h6] at h7
      change 0 < D.Λ _
      rwa [h7]
    · rw [← setSphereForm_cr hβ, h5, map_smul]
  refine ⟨key h q, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨q₀, hq₀⟩ := h.exists_setSphere_eq h1
  have h3 := (key (h.setSphere q) q₀ h2).2
  rwa [setSphere_setSphere, hq₀] at h3

/-- **Products of solutions of data which do not depend on the map on the marked sphere.** -/
theorem mem_prodSols_setSphere (hc : ModuliCompact δ) {𝒟 : Position × BClass H → ClassData δ} {b : BClass H} (h0 : letI := markedDataKeys δ; ∀ a, DataKeys.IsEmpty (δ := δ) a → 𝒟 a = ClassData.empty)
    (h𝒟 : letI := markedDataKeys δ; ∀ b', DataKeys.Lt δ ((Position.block, b') : Position × BClass H) (.block, b) → (𝒟 (.block, b')).SphereVanish ∧ (𝒟 (.block, b')).SphereFree ∧ (𝒟 (.block, b')).U ⊆ (𝒟 (.block, b')).Up)
    {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (q : Q) {t : ℝ} :
    letI := markedDataKeys δ; (buildingClass δ α, t) ∈ prodSols 𝒟 (Position.block, b) ↔ SphereZero α.cr ∧ (buildingClass δ (α.setSphere h q), t) ∈ prodSols 𝒟 (Position.block, b) := by
  let _ := markedDataKeys δ
  have key : ∀ {β : Building H 3 (δ.δ 0).δ} (hβ : β.IsMarked) (q : Q), (buildingClass δ β, t) ∈ prodSols 𝒟 (Position.block, b) →
      SphereZero β.cr ∧ (buildingClass δ (β.setSphere hβ q), t) ∈ prodSols 𝒟 (Position.block, b) := fun {β} hβ q h1 => by
    obtain ⟨h2, h3, h4, h5⟩ := mem_prodSols.1 h1
    have hne : ∀ c, ¬ DataKeys.IsEmpty (δ := δ) (DataKeys.key (Position.block, b) β c) := fun c hc' => by
      have h6 := h5 c
      rw [h0 _ hc', ClassData.sols_empty] at h6
      exact h6
    have h6 := DataKeys.key_lt' hc h2 h3 hne (none : β.blockPartition.idx)
    have hk : DataKeys.key (Position.block, b) β (none : β.blockPartition.idx) = (Position.block, (letI := β.blockPartition; β.piece (none : β.blockPartition.idx)).cls) := Prod.ext (Position.of_eq_block.2 floor_base_none) rfl
    rw [hk] at h6
    obtain ⟨g1, g2, g3⟩ := h𝒟 _ h6
    have h7 := h5 (none : β.blockPartition.idx)
    rw [hk] at h7
    obtain ⟨h8, h9⟩ := (g2.mem_sols_setSphere g1 g3 hβ.isMarked_piece q).1 h7
    have hz : SphereZero β.cr := by
      refine (Building.sphereZero_resPart (β.blockPartition.isPart none) hβ.mark_subset _).1 ?_
      rw [resPart_cr]
      exact h8
    refine ⟨hz, mem_prodSols.2 ⟨⟨fun _ => hβ.setSphere q, (cls_setSphere hβ q).trans h2.2⟩, h3, (cylHolomorphic_setSphere hβ q).2 h4, fun c => ?_⟩⟩
    obtain ⟨c', a1, a2, a3⟩ := exists_blockPiece hβ q c
    by_cases hc' : c' = none
    · obtain rfl := a3.2 hc'
      have e1 : DataKeys.key (Position.block, b) (β.setSphere hβ q) (none : (β.setSphere hβ q).blockPartition.idx) = (Position.block, (letI := β.blockPartition; β.piece (none : β.blockPartition.idx)).cls) := by
        refine Prod.ext (Position.of_eq_block.2 floor_base_none) ?_
        change (letI := (β.setSphere hβ q).blockPartition; (β.setSphere hβ q).piece (none : (β.setSphere hβ q).blockPartition.idx)).cls = _
        rw [piece_setSphere_none, cls_setSphere]
      rw [e1]
      change (buildingClass δ (letI := (β.setSphere hβ q).blockPartition; (β.setSphere hβ q).piece (none : (β.setSphere hβ q).blockPartition.idx)), t) ∈ _
      rw [piece_setSphere_none]
      exact h9
    · have e0 := piece_setSphere_some hβ q a1 a2 hc'
      have e1 : DataKeys.key (Position.block, b) (β.setSphere hβ q) c = DataKeys.key (Position.block, b) β c' := Prod.ext (congrArg₂ Position.of (sphereFloor_setSphere hβ q) a2) (congrArg cls e0)
      rw [e1]
      change (buildingClass δ (letI := (β.setSphere hβ q).blockPartition; (β.setSphere hβ q).piece c), t) ∈ _
      rw [e0]
      exact h5 c'
  refine ⟨key h q, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨q₀, hq₀⟩ := h.exists_setSphere_eq h1
  have h3 := (key (h.setSphere q) q₀ h2).2
  rwa [setSphere_setSphere, hq₀] at h3

end SFT
