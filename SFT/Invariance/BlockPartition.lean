import SFT.Invariance.FloorPartition

/-!
# The partition of the floors with one block

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 and 18.

Let `α` be a building with a marked sphere. The floor of the marked sphere is one block, which need not be connected; the other floors are divided into their connected pieces.

* **`Building.blockPartition α`**: this partition of the floors. It is a definition and not an instance: where no partition is named, the connected pieces are meant. The part `none` is the block, the part `some p` is the connected piece `p`.
* `Building.carriesParts_block`, `Building.invariantParts_block`: isomorphisms of buildings with a marked sphere carry its parts to parts.
* **`isProductAt_block`**: the product formula `IsBlockProductAt` is the product formula for this partition.
* **`FaceSetup.exists_blockPart`**: if the building at the centre has a marked sphere, then for the buildings near the centre with the same interfaces the images of the parts of the central building are the parts of this partition.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace Building

/-! ## 1. The partition -/

/-- **The partition of the floors with one block**: the part `none` consists of the components of the floor of the marked sphere which are not trivial cylinders; the other parts are the connected pieces of the other floors. It is not an instance. -/
@[reducible] def blockPartition (α : Building H 3 (δ.δ 0).δ) : α.Partition where
  idx := Option {p : α.floorPieces // pieceFloor p ≠ α.sphereFloor}
  fintype := by classical exact inferInstance
  base c := c.elim (α.isBuilding.nontrivial α.sphereFloor α.sphereFloor_le).choose fun p => pieceBase p.1
  set c := c.elim (α.floorPart α.sphereFloor) fun p => pieceSet p.1
  base_mem c := by
    cases c with
    | none => exact (α.isBuilding.nontrivial α.sphereFloor α.sphereFloor_le).choose_spec
    | some p => exact pieceBase_mem_pieceSet p.1
  isPart c := by
    cases c with
    | none =>
      change α.data.IsPart (α.floorPart α.sphereFloor) (α.data.floor (α.isBuilding.nontrivial α.sphereFloor α.sphereFloor_le).choose) (α.data.floor (α.isBuilding.nontrivial α.sphereFloor α.sphereFloor_le).choose)
      rw [(α.isBuilding.nontrivial α.sphereFloor α.sphereFloor_le).choose_spec.1]
      exact α.isPart_floorPart α.sphereFloor_le
    | some p => exact isPart_pieceSet p.1
  disjoint {c c'} h := by
    have key : ∀ p : {p : α.floorPieces // pieceFloor p ≠ α.sphereFloor}, Disjoint (α.floorPart α.sphereFloor) (pieceSet p.1) := fun p =>
      disjoint_left.2 fun x hx hx' => p.2 ((floor_of_mem_pieceSet hx').symm.trans hx.1)
    cases c with
    | none =>
      cases c' with
      | none => exact absurd rfl h
      | some p => exact key p
    | some p =>
      cases c' with
      | none => exact (key p).symm
      | some p' => exact pieceSet_disjoint fun h1 => h (congrArg some (Subtype.ext h1))
  not_cyl {c x} hx := by
    cases c with
    | none => exact hx.2
    | some p => exact not_isTrivialCyl_of_mem_pieceSet hx
  exists_mem {x} hx := by
    by_cases h : α.data.floor x = α.sphereFloor
    · exact ⟨none, h, hx⟩
    · obtain ⟨c, hc⟩ := exists_pieceSet hx
      exact ⟨some ⟨c, fun h1 => h ((floor_of_mem_pieceSet hc).trans h1)⟩, hc⟩

variable {α β : Building H 3 (δ.δ 0).δ}

/-- The floor of the block. -/
theorem floor_base_none : α.data.floor (α.blockPartition.base none) = α.sphereFloor := (α.isBuilding.nontrivial α.sphereFloor α.sphereFloor_le).choose_spec.1

/-- A part is the block if and only if it lies on the floor of the marked sphere. -/
theorem floor_base_eq_iff (c : α.blockPartition.idx) : α.data.floor (α.blockPartition.base c) = α.sphereFloor ↔ c = none := by
  cases c with
  | none => exact iff_of_true floor_base_none rfl
  | some p => exact iff_of_false p.2 (Option.some_ne_none p)

variable [CompactSpace Q] [HasProperEmbedding E Q]

/-- The floor of the marked sphere is preserved by isomorphisms of buildings with a marked sphere. -/
theorem IsMarked.sphereFloor_iso (h : α.IsMarked) (h' : β.IsMarked) (f : Iso α β) : β.sphereFloor = α.sphereFloor := by
  obtain ⟨x, hx, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  have h1 : f.φ.φ x ∈ β.data.sphereMark := by rw [← f.sphereMark]; exact ⟨x, hx, rfl⟩
  rw [← h.floor_eq hx, ← h'.floor_eq h1, f.floor]

/-- **Isomorphisms of buildings with a marked sphere carry the block to the block** and the connected pieces of the other floors to connected pieces. -/
theorem carriesParts_block (h : α.IsMarked) (h' : β.IsMarked) (f : Iso α β) : @Iso.CarriesParts _ _ _ _ _ _ _ _ _ _ _ _ _ _ α.blockPartition β.blockPartition f := fun c => by
  have hs := h.sphereFloor_iso h' f
  cases c with
  | none =>
    refine ⟨none, fun y => ?_⟩
    change (β.data.floor (f.φ.φ y) = β.sphereFloor ∧ ¬ β.data.IsTrivialCyl (f.φ.φ y)) ↔ (α.data.floor y = α.sphereFloor ∧ ¬ α.data.IsTrivialCyl y)
    rw [f.floor, hs, isTrivialCyl_iso f]
  | some p =>
    obtain ⟨c', hc'⟩ := f.carriesParts p.1
    have h1 : pieceFloor c' = pieceFloor p.1 := (floor_of_mem_pieceSet ((hc' _).2 (pieceBase_mem_pieceSet p.1))).symm.trans (f.floor _)
    exact ⟨some ⟨c', by rw [h1, hs]; exact p.2⟩, hc'⟩

/-- The partition is invariant under the automorphisms of a building with a marked sphere. -/
theorem invariantParts_block (h : α.IsMarked) : @InvariantParts _ _ _ _ _ _ _ _ _ _ _ _ α α.blockPartition :=
  @InvariantParts.mk _ _ _ _ _ _ _ _ _ _ _ _ α α.blockPartition fun f => carriesParts_block h h f

end Building

/-! ## 2. The product formula -/

section Product

open Building

variable [CompactSpace Q] [HasProperEmbedding E Q] {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {α : Building H 3 (δ.δ 0).δ}

/-- **The product formula with a block is the product formula for the partition with one block**, with the function `Λ` for the block, `Λ₀` for the pieces below it and `Λ₁` for the pieces above it. -/
theorem isProductAt_block {x : ℚ≥0} {e : α.Forms} : @IsProductAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ α α.blockPartition x (fun p => blockWeight Λ₀ Λ₁ Λ α.sphereFloor (α.data.floor (α.blockPartition.base p))) e ↔ IsBlockProductAt x Λ₀ Λ₁ Λ e := by
  classical
  let g : α.floorPieces → ℚ≥0 := fun p => blockWeight Λ₀ Λ₁ Λ α.sphereFloor (pieceFloor p) (formClass (α.piece p) (α.resForm p e))
  let G : α.blockPartition.idx → ℚ≥0 := fun p => blockWeight Λ₀ Λ₁ Λ α.sphereFloor (α.data.floor (α.blockPartition.base p)) (formClass (part (α.blockPartition.isPart p)) (resPart (α.blockPartition.isPart p) e))
  have key : (∏ p, G p) = Λ (formClass α.block (α.resBlock e)) * (∏ p : {p : α.floorPieces // pieceFloor p < α.sphereFloor}, Λ₀ (formClass (α.piece p.1) (α.resForm p.1 e))) *
        ∏ p : {p : α.floorPieces // α.sphereFloor < pieceFloor p}, Λ₁ (formClass (α.piece p.1) (α.resForm p.1 e)) := by
    have h0 : ∏ p, G p = G none * ∏ p : {p : α.floorPieces // pieceFloor p ≠ α.sphereFloor}, G (some p) := by
      convert Fintype.prod_option G
    have h1 : (∏ p : {p : α.floorPieces // pieceFloor p < α.sphereFloor}, Λ₀ (formClass (α.piece p.1) (α.resForm p.1 e))) = ∏ p ∈ Finset.univ.filter (fun p : α.floorPieces => pieceFloor p < α.sphereFloor), g p :=
      (Finset.prod_congr rfl fun p _ => (congrFun (blockWeight_lt p.2) _).symm).trans (Finset.prod_subtype _ (fun p => by simp) g).symm
    have h2 : (∏ p : {p : α.floorPieces // α.sphereFloor < pieceFloor p}, Λ₁ (formClass (α.piece p.1) (α.resForm p.1 e))) = ∏ p ∈ Finset.univ.filter (fun p : α.floorPieces => α.sphereFloor < pieceFloor p), g p :=
      (Finset.prod_congr rfl fun p _ => (congrFun (blockWeight_gt p.2) _).symm).trans (Finset.prod_subtype _ (fun p => by simp) g).symm
    have h3 : (∏ p : {p : α.floorPieces // pieceFloor p ≠ α.sphereFloor}, G (some p)) = ∏ p ∈ Finset.univ.filter (fun p : α.floorPieces => pieceFloor p ≠ α.sphereFloor), g p :=
      (Finset.prod_subtype _ (fun p => by simp) g).symm
    have h4 : G none = Λ (formClass α.block (α.resBlock e)) := by
      refine (congrFun ((congrArg (blockWeight Λ₀ Λ₁ Λ α.sphereFloor) (floor_base_none (α := α))).trans (blockWeight_self _)) _).trans ?_
      exact congrArg Λ (formClass_part_congr floor_base_none floor_base_none (α.blockPartition.isPart none) (α.isPart_floorPart α.sphereFloor_le) e).2
    rw [h0, h1, h2, h3, h4, mul_assoc, ← Finset.prod_union (Finset.disjoint_filter.2 fun p _ h4 h5 => h4.not_gt h5)]
    congr 1
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  unfold IsProductAt IsBlockProductAt
  rw [← key]
  exact Iff.rfl

end Product

/-! ## 3. The parts near the centre of a chart -/

section Near

open ChartData Building StrongPolyfoldBundle

variable [CompactSpace Q] [HasProperEmbedding E Q] {𝒞 : ChartData δ → Prop} {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞} {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} {𝒥 : Type}

namespace FaceSetup

variable (F : FaceSetup a x 𝒥) {p : F.X.Sp 0} (hp : p ∈ F.X.O) (hr : ∀ m, p.1.1 m = 0)

include hr in
/-- **The floor of the marked sphere does not change** for `r = 0`, if the parts have the areas of those at the centre. -/
theorem sphereFloor_glued (hm : (bld F.hB).IsMarked) (ha : SameAreas (F.D.𝓕.agrees_parO p) H F.B.u (F.X.glued p hp).data.u) : (F.X.glued p hp).sphereFloor = (bld F.hB).sphereFloor := by
  have h1 : (F.X.glued p hp).data.sphereMark = ChartData.pr (X := F.X) p '' F.B.sphereMark := sphereMark_glued hp ha
  have hne : (F.X.glued p hp).data.sphereMark.Nonempty := by
    obtain ⟨y, hy, -⟩ := hm.exists_sphere le_rfl (δ.δ 0).pos
    rw [h1]; exact ⟨_, y, hy, rfl⟩
  obtain ⟨y, hy, hy'⟩ := h1.subset hne.some_mem
  rw [sphereFloor, dif_pos hne, ← hy', F.floor_pr hp hr (MultiDisks.core_subset_dom (F.D.𝓕.𝔅.free_subset_core _ (Or.inl (Or.inr hy.1))))]
  exact hm.floor_eq hy

include hr in
/-- **The parts near the centre.** Let the building at the centre have a marked sphere, and let the parts of the system be the block and the connected pieces of the other floors. Then their images in a building near the centre with `r = 0` are the block and the connected pieces of the other floors of this building. -/
theorem exists_blockPart (hm : (bld F.hB).IsMarked) (e : 𝒥 → (bld F.hB).blockPartition.idx) (he : ∀ b, range (F.𝔓.e b) = (bld F.hB).blockPartition.set (e b)) (hc : ∀ b, e b ≠ none → (bld (F.𝔓.hC b)).cls.IsConn)
    (ha : SameAreas (F.D.𝓕.agrees_parO p) H F.B.u (F.X.glued p hp).data.u) {b : 𝒥} (hq : ∃ q, (F.𝔮 b).IsPieceAt F.S (F.S' b) p q) :
    ∃ c : (F.X.glued p hp).blockPartition.idx, (F.X.glued p hp).blockPartition.set c = ChartData.pr (X := F.X) p '' (range (F.𝔓.e b) ∩ MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar p.1)) := by
  have hs := F.sphereFloor_glued hp hr hm ha
  have he1 := he b
  have hc1 := hc b
  cases h : e b with
  | none =>
    refine ⟨none, ?_⟩
    rw [h] at he1
    refine Eq.trans ?_ (congrArg (fun A => ChartData.pr (X := F.X) p '' (A ∩ MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar p.1))) he1).symm
    ext ζ
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep (F.D.𝓕.agrees_parO p) ζ
      exact ⟨y, ⟨⟨(F.floor_pr hp hr hy).symm.trans (h1.trans hs), fun h3 => h2 (ChartData.trivial_pr (X := F.X) hp ha hr h3)⟩, hy⟩, rfl⟩
    · rintro ⟨y, ⟨⟨h1, h2⟩, hy⟩, rfl⟩
      exact ⟨(F.floor_pr hp hr hy).trans (h1.trans hs.symm), fun h3 => h2 (ChartData.trivial_of_pr (X := F.X) hp ha hy h3)⟩
  | some d =>
    obtain ⟨q, hq⟩ := hq
    obtain ⟨c, hc2⟩ := hq.exists_connPiece (F.𝔮 b) F.S (F.S' b) (hc1 (by rw [h]; exact Option.some_ne_none d)) hp
    obtain ⟨y, -⟩ := (F.𝔓.hC b).nontrivial 0 (Nat.zero_le _)
    refine ⟨some ⟨c, ?_⟩, hc2⟩
    rw [F.pieceFloor_eq hp hr hc2, hs, ← F.𝔓.floor b y]
    rw [h] at he1
    rw [show F.B.floor (F.𝔓.e b y) = pieceFloor d.1 from floor_of_mem_pieceSet (he1.subset ⟨_, rfl⟩)]
    exact d.2

end FaceSetup

end Near

end SFT
