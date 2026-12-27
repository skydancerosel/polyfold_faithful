import SFT.Invariance.MarkedPart

/-!
# The block on the floor of the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 and 18.

Let `α` be a building with a marked sphere `c`. The floors above and below the floor of `c` are divided into their connected pieces, which can be shifted separately. The floor of `c` cannot be shifted, so all its components which are not trivial cylinders form one *block* `v ⊔ c`; `v` need not be connected and can be empty.

* `Building.resPart`: the restriction of a form to a part of a building; for a piece it is `Building.resForm`.
* `Building.floorPart α i`: the components of the floor `i` which are not trivial cylinders; **`Building.floorBlock α i`**: this part as a building of height one. It has no trivial cylinders.
* `Building.sphereFloor α`: the floor of the marked points. **`Building.IsMarked.floor_eq`**: all marked points of a building with a marked sphere lie on this floor. **`Building.block α`**: the block. **`Building.IsMarked.isMarked_block`**: it has a marked sphere.
* **`IsBlockProductAt`**: the product formula: the value at `(α, e)` is the product of the value of `Λ` at the block, of the values of `Λ₁` at the pieces above the block and of the values of `Λ₀` at the pieces below, if `e = 0` on the trivial cylinders, and it is `0` otherwise.
* `Building.IsMarked.formClass_block`, `isBlockProductAt_of_top`: a building with one floor is its block, and the product formula is the tautology `x = Λ(α, e)`.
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

/-! ## 1. Restriction of forms to a part -/

section Res

variable {α : Building H 3 (δ.δ 0).δ} {W : Set α.dom.S} {l h : ℕ}

/-- The part `W` as a building. -/
abbrev part (hp : α.data.IsPart W l h) : Building H 3 (δ.δ 0).δ := α.restrict le_rfl (δ.δ 0).pos hp

/-- The inclusion of a part. -/
abbrev partIncl (hp : α.data.IsPart W l h) : (part hp).dom.S → α.dom.S := α.dom.incl hp.clopen

theorem agree_part (hp : α.data.IsPart W l h) : BuildingData.Agree (partIncl hp) (part hp).data α.data l := hp.agree

/-- The trivial cylinders of a part are those of the building. -/
theorem isTrivialCyl_part (hp : α.data.IsPart W l h) (y : (part hp).dom.S) : (part hp).data.IsTrivialCyl y ↔ α.data.IsTrivialCyl (partIncl hp y) :=
  (agree_part hp).isTrivialCyl_iff α.isBuilding.floor_node y

variable [HasProperEmbedding E Q]

/-- **The restriction of forms to a part.** -/
def resPart (hp : α.data.IsPart W l h) (e : α.Forms) : (part hp).Forms :=
  Forms.up _ ⟨fun y => e.down.1 (partIncl hp y) ∘L tm _ _ (partIncl hp) y, by
    have hA := agree_part hp
    have hp' : ∀ y, partIncl hp y ∈ (α.ends δ).pts ↔ y ∈ ((part hp).ends δ).pts := fun y => by
      by_contra hne
      rw [mem_pts_ends, mem_pts_ends] at hne
      by_cases h1 : y ∈ (part hp).data.punct ∨ y ∈ (part hp).dom.nodalPts
      · refine hne (iff_of_true ?_ h1)
        by_contra h2
        exact (not_or.2 (hA.notMem_of (not_or.1 h2).1 (not_or.1 h2).2)) h1
      · exact hne (iff_of_false (not_or.2 (hA.mem_nodalPts α.isBuilding (not_or.1 h1).1 (not_or.1 h1).2)) h1)
    exact EndSystem.along_pull hA.emb hp' (fun y _ => congrArg (δ.δ 0).δ (hA.orbit y).symm) (fun y _ => hA.u y) e.down.2⟩

/-- For a piece this is the restriction used in the product formula. -/
theorem resPart_pieceSet (p : α.floorPieces) (e : α.Forms) : resPart (isPart_pieceSet p) e = α.resForm p e := rfl

theorem resPart_eval (hp : α.data.IsPart W l h) (e : α.Forms) (y : (part hp).dom.S) (v : E2) : (resPart hp e).eval y v = e.eval (partIncl hp y) v :=
  congrArg (fun L : E2 →L[ℝ] E2 => e.eval (partIncl hp y) (L v)) (NodedSurface.tm_incl α.dom hp.clopen y)

/-- **The Cauchy–Riemann form of a part is the restriction.** -/
theorem resPart_cr (hp : α.data.IsPart W l h) : resPart hp α.cr = (part hp).cr := Forms.ext_eval fun y v => by
  have hA := agree_part hp
  rw [resPart_eval, cr_eval, cr_eval]
  by_cases h1 : y ∈ (part hp).data.punct ∨ y ∈ (part hp).dom.nodalPts
  · have h2 : partIncl hp y ∈ α.data.punct ∨ partIncl hp y ∈ α.dom.nodalPts := by
      by_contra h2
      exact (not_or.2 (hA.notMem_of (not_or.1 h2).1 (not_or.1 h2).2)) h1
    rw [crSection, crSection, crForm_of_mem (mem_pts_ends.2 h1), crForm_of_mem (mem_pts_ends.2 h2)]
  · obtain ⟨h1, h2⟩ := not_or.1 h1
    obtain ⟨h3, h4⟩ := hA.mem_nodalPts α.isBuilding h1 h2
    have ht : ∀ v, tm _ _ (partIncl hp) y v = v := fun v => congrArg (fun L : E2 →L[ℝ] E2 => L v) (NodedSurface.tm_incl α.dom hp.clopen y)
    have h5 : ∀ v, (part hp).dom.tmap (part hp).data.a (part hp).data.u y v = α.dom.tmap α.data.a α.data.u (partIncl hp y) v := fun v => by
      rw [hA.tmap_eq α.isBuilding le_rfl h3 h4, ht]
    have h6 : (part hp).dom.j.J y v = α.dom.j.J (partIncl hp y) v := by
      have := hA.emb.holo y v
      rwa [ht, ht] at this
    rw [crSection_apply h3 h4, crSection_apply h1 h2, h5, h5, h6, hA.u y]

/-- If a part is everything and begins on the lowest floor, then it is isomorphic to the building, and the restriction of a form is the form. -/
theorem formClass_part (hp : α.data.IsPart W 0 h) (hW : W = univ) (e : α.Forms) : Nonempty (Iso (part hp) α) ∧ formClass (part hp) (resPart hp e) = formClass α e := by
  have hr : (fun y => (Iso.refl α).φ.φ (partIncl hp y)) '' univ = range fun x : α.dom.S => x := by
    rw [image_univ]
    exact ((α.dom.range_incl hp.clopen).trans hW).trans range_id.symm
  let f : Iso (part hp) α := isoOfAgree (agree_part hp) (BuildingData.Agree.refl α.data) (Iso.refl α) hr
  have hf : ∀ y, f.φ.φ y = partIncl hp y := isoOfAgree_apply (agree_part hp) (BuildingData.Agree.refl α.data) (Iso.refl α) hr
  refine ⟨⟨f⟩, ?_⟩
  rw [← formClass_iso f]
  congr 1
  refine Building.Forms.ext_eval fun x v => ?_
  obtain ⟨y, rfl⟩ := f.φ.surjective x
  rw [← f.φ.D_apply_symm y v]
  refine (f.act_apply_φ _ y _).trans ?_
  have h1 : f.φ.φ = partIncl hp := funext hf
  have h3 : ∀ g : (part hp).dom.S → α.dom.S, g = partIncl hp → tm (part hp).dom α.dom g y = tm (part hp).dom α.dom (partIncl hp) y := by rintro _ rfl; rfl
  have h2 : f.φ.D y = tm (part hp).dom α.dom (partIncl hp) y := h3 _ h1
  change e.down.1 (partIncl hp y) (tm (part hp).dom α.dom (partIncl hp) y _) = e.down.1 _ _
  rw [hf, h2]

end Res

/-! ## 2. The components of a floor which are not trivial cylinders -/

section Floor

variable (α : Building H 3 (δ.δ 0).δ)

/-- The points of the floor `i` which do not lie on trivial cylinders. -/
def floorPart (i : ℕ) : Set α.dom.S := {x | α.data.floor x = i ∧ ¬ α.data.IsTrivialCyl x}

theorem isPart_floorPart {i : ℕ} (hi : i ≤ α.data.top) : α.data.IsPart (α.floorPart i) i i where
  clopen := (α.isBuilding.isClopen_floor (· = i)).inter BuildingData.isClopen_trivialCyl.compl
  node x y h hx := ⟨h.2.symm.trans hx.1, α.isBuilding.not_isTrivialCyl_of_isNode h.symm⟩
  le := le_rfl
  floor_ge _ hx := hx.1.ge
  floor_le _ hx := hx.1.le
  neg _ hz _ _ := hz.1
  pos _ hz _ _ := hz.1
  nontrivial j h1 h2 := by
    obtain ⟨x, h3, h4⟩ := α.isBuilding.nontrivial i hi
    exact ⟨x, ⟨h3, h4⟩, h3.trans (le_antisymm h1 h2), h4⟩

/-- **The components of the floor `i` which are not trivial cylinders, as a building of height one.** -/
abbrev floorBlock {i : ℕ} (hi : i ≤ α.data.top) : Building H 3 (δ.δ 0).δ := part (α.isPart_floorPart hi)

variable {α} {i : ℕ} (hi : i ≤ α.data.top)

theorem top_floorBlock : (α.floorBlock hi).data.top = 0 := Nat.sub_self _

theorem not_isTrivialCyl_floorBlock (y : (α.floorBlock hi).dom.S) : ¬ (α.floorBlock hi).data.IsTrivialCyl y := fun h =>
  (α.dom.incl_mem (α.isPart_floorPart hi).clopen y).2 ((isTrivialCyl_part _ y).1 h)

end Floor

/-! ## 3. The block -/

section Block

variable (α : Building H 3 (δ.δ 0).δ)

open Classical in
/-- **The floor of the marked points.** It is used for buildings with a marked sphere, where all marked points lie on one floor; without marked points it is `0`. -/
def sphereFloor : ℕ := if h : α.data.mark.Nonempty then α.data.floor h.some else 0

theorem sphereFloor_le : α.sphereFloor ≤ α.data.top := by
  unfold sphereFloor
  split_ifs
  · exact α.isBuilding.floor_le _
  · exact Nat.zero_le _

/-- **The block**: the components of the floor of the marked sphere which are not trivial cylinders. -/
abbrev block : Building H 3 (δ.δ 0).δ := α.floorBlock α.sphereFloor_le

/-- The restriction of a form to the block. -/
abbrev resBlock [HasProperEmbedding E Q] (e : α.Forms) : α.block.Forms := resPart (α.isPart_floorPart α.sphereFloor_le) e

variable {α}

theorem resBlock_cr [HasProperEmbedding E Q] : α.resBlock α.cr = α.block.cr := resPart_cr _

/-- **All marked points of a building with a marked sphere lie on one floor.** -/
theorem IsMarked.floor_eq (h : α.IsMarked) {x : α.dom.S} (hx : x ∈ α.data.mark) : α.data.floor x = α.sphereFloor := by
  obtain ⟨c, hc, -, hsp, -, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  have h1 : ∀ y ∈ α.data.mark, α.data.floor y = α.data.floor c := fun y hy => by
    rw [← hsp] at hy
    exact component_subset (α.isBuilding.isClopen_floor (· = α.data.floor c)) (x := c) rfl hy.2
  have h2 : α.data.mark.Nonempty := ⟨x, hx⟩
  rw [sphereFloor, dif_pos h2, h1 _ hx, h1 _ h2.some_mem]

/-- The marked points lie on the block. -/
theorem IsMarked.mark_subset (h : α.IsMarked) : α.data.mark ⊆ α.floorPart α.sphereFloor := fun _ hx => ⟨h.floor_eq hx, fun ht => notMem_mark_of_isTrivialCyl ht hx⟩

/-- The block of a building with a marked sphere and one floor is everything. -/
theorem IsMarked.floorPart_eq_univ [CompactSpace Q] (h : α.IsMarked) (ht : α.data.top = 0) : α.floorPart α.sphereFloor = univ := eq_univ_of_forall fun x =>
  ⟨(Nat.le_zero.1 ((α.isBuilding.floor_le x).trans ht.le)).trans (Nat.le_zero.1 (α.sphereFloor_le.trans ht.le)).symm, h.not_isTrivialCyl le_rfl (δ.δ 0).pos ht x⟩

/-- **A building with a marked sphere and one floor is its block.** -/
theorem IsMarked.formClass_block [CompactSpace Q] [HasProperEmbedding E Q] (h : α.IsMarked) (ht : α.data.top = 0) (e : α.Forms) : Nonempty (Iso α.block α) ∧ formClass α.block (α.resBlock e) = formClass α e := by
  have key : ∀ i (hi : i ≤ α.data.top), i = 0 → α.floorPart i = univ → Nonempty (Iso (α.floorBlock hi) α) ∧ formClass (α.floorBlock hi) (resPart (α.isPart_floorPart hi) e) = formClass α e := by
    rintro i hi rfl hu
    exact formClass_part _ hu e
  exact key _ _ (Nat.le_zero.1 (α.sphereFloor_le.trans ht.le)) (h.floorPart_eq_univ ht)

/-- **The block of a building with a marked sphere has a marked sphere.** -/
theorem IsMarked.isMarked_block [CompactSpace Q] (h : α.IsMarked) : α.block.IsMarked := by
  have hB := α.isBuilding
  have hC := α.block.isBuilding
  have hA := agree_part (α.isPart_floorPart α.sphereFloor_le)
  set ι : α.block.dom.S → α.dom.S := partIncl (α.isPart_floorPart α.sphereFloor_le) with hι
  have hr : range ι = α.floorPart α.sphereFloor := α.dom.range_incl (α.isPart_floorPart α.sphereFloor_le).clopen
  have hsub : ∀ y, y ∈ α.data.mark → y ∈ range ι := fun y hy => hr ▸ h.mark_subset hy
  obtain ⟨x, hx, -, hsp, hc, hi⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  refine ⟨?_, ?_, fun c P hcP => ?_⟩
  · have h1 : ι '' α.block.data.mark = α.data.mark := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩; exact (hA.mark z).2 hz
      · intro hy
        obtain ⟨z, rfl⟩ := hsub y hy
        exact ⟨z, (hA.mark z).1 hy, rfl⟩
    rw [← ncard_image_of_injective _ hA.emb.injective, h1]; exact h.marks
  · obtain ⟨y₀, rfl⟩ := hsub x hx
    have hl : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
    have hCo : IsClopen (connectedComponent (ι y₀)) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    have hCr : connectedComponent (ι y₀) ⊆ range ι := by
      rw [hr]; exact component_subset (α.isPart_floorPart α.sphereFloor_le).clopen (h.mark_subset hx)
    have h1 : α.block.connSet (α.block.dom.pieceOf y₀) = ι ⁻¹' connectedComponent (ι y₀) := by
      refine Subset.antisymm (fun y hy => ?_) ?_
      · refine NodedSurface.mem_of_pieceOf_eq (hCo.preimage hA.emb.continuous) (fun a b hab ha => ?_) (show α.block.dom.pieceOf y₀ = α.block.dom.pieceOf y from (hy : _ = _).symm) mem_connectedComponent
        have h2 : ι a ∈ connectedComponent (ι y₀) := ha
        rw [← hc] at h2
        change ι b ∈ connectedComponent (ι y₀)
        rw [← hc]
        exact (α.dom.pieceOf_eq ((hA.nodes a b).2 hab)).symm.trans h2
      · exact (isPreconnected_connectedComponent.preimage_of_isOpenMap hA.emb.injective hA.emb.emb.isOpenMap hCr).subset_isClopen (α.block.isClopen_connSet _) ⟨y₀, mem_connectedComponent, rfl⟩
    have h3 : ∀ y ∈ ι ⁻¹' connectedComponent (ι y₀), y ∉ α.block.data.punct := fun y hy h4 => by
      have h5 : ι y ∈ α.data.punct := h4.imp (hA.pos y).2 (hA.neg y).2
      have h6 : ι y ∈ α.data.special ∩ connectedComponent (ι y₀) := by
        refine ⟨?_, hy⟩
        rcases h5 with (h5 | ⟨w, h5⟩) | (h5 | ⟨w, h5⟩)
        exacts [Or.inl (Or.inr h5), Or.inr h5.mem_nodalPts.1, Or.inl (Or.inl (Or.inl h5)), Or.inr h5.mem_nodalPts.2]
      rw [hsp] at h6
      exact notMem_punct_of_mark h6 h5
    refine ⟨α.block.dom.pieceOf y₀, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · change α.block.data.partInv _ = _
      rw [h1, hA.partInv_eq hB hC le_rfl (δ.δ 0).pos hCo hCr, ← hc]
      exact congrArg (fun t => t.1) hi
    · change labels (α.block.data.neg ∩ _) _ = _
      rw [h1, show α.block.data.neg ∩ ι ⁻¹' connectedComponent (ι y₀) = ∅ from eq_empty_of_forall_notMem fun y hy => h3 y hy.2 (Or.inr (Or.inl hy.1))]
      exact labels_empty _
    · change labels (α.block.data.pos ∩ _) _ = _
      rw [h1, show α.block.data.pos ∩ ι ⁻¹' connectedComponent (ι y₀) = ∅ from eq_empty_of_forall_notMem fun y hy => h3 y hy.2 (Or.inl (Or.inl hy.1))]
      exact labels_empty _
  · obtain ⟨y, rfl⟩ := α.block.exists_pieceOf c
    have h1 : α.block.data.partInv (α.block.connSet (α.block.dom.pieceOf y)) = 0 := congrArg (fun t => t.1) hcP
    have h2 := hC.one_le_of_partArea_eq_zero le_rfl (δ.δ 0).pos (α.block.isClopen_connSet _) (congrArg (fun t => t.1) h1) (x := y) rfl (not_isTrivialCyl_floorBlock _ y)
    rw [show α.block.data.partEuler _ = 0 from congrArg (fun t => t.2.1) h1, show α.block.data.partMarks _ = 0 from congrArg (fun t => t.2.2) h1] at h2
    omega

end Block

end Building

/-! ## 4. The product formula -/

section Product

variable [HasProperEmbedding E Q] {α : Building H 3 (δ.δ 0).δ}

open Classical in
/-- **The product formula for a building with a block** at `(α, e)`, for the value `x`, the function `Λ₀` for the pieces below the block, `Λ₁` for the pieces above it, and `Λ` for the block: `x` is the product of the values at the block and at the pieces if `e = 0` on the trivial cylinders, and `x = 0` otherwise. -/
def IsBlockProductAt (x : ℚ≥0) (Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0) (e : α.Forms) : Prop :=
  x = if Building.VanishesOnCyl e then
      Λ (formClass α.block (α.resBlock e)) * (∏ p : {p : α.floorPieces // Building.pieceFloor p < α.sphereFloor}, Λ₀ (formClass (α.piece p.1) (α.resForm p.1 e))) *
        ∏ p : {p : α.floorPieces // α.sphereFloor < Building.pieceFloor p}, Λ₁ (formClass (α.piece p.1) (α.resForm p.1 e))
    else 0

/-- For a building with one floor the product formula holds with `x = Λ(α, e)`. -/
theorem isBlockProductAt_of_top [CompactSpace Q] (h : α.IsMarked) (ht : α.data.top = 0) (Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0) (e : α.Forms) : IsBlockProductAt (Λ (formClass α e)) Λ₀ Λ₁ Λ e := by
  classical
  have h0 : ∀ p : α.floorPieces, Building.pieceFloor p = α.sphereFloor := fun p =>
    (Nat.le_zero.1 ((α.isBuilding.floor_le _).trans ht.le)).trans (Nat.le_zero.1 (α.sphereFloor_le.trans ht.le)).symm
  have h1 : IsEmpty {p : α.floorPieces // Building.pieceFloor p < α.sphereFloor} := ⟨fun p => absurd p.2 (h0 p.1).not_lt⟩
  have h2 : IsEmpty {p : α.floorPieces // α.sphereFloor < Building.pieceFloor p} := ⟨fun p => absurd p.2 (h0 p.1).symm.not_lt⟩
  have h3 : Building.VanishesOnCyl e := fun x hx => absurd hx (h.not_isTrivialCyl le_rfl (δ.δ 0).pos ht x)
  rw [IsBlockProductAt, if_pos h3, Fintype.prod_empty, Fintype.prod_empty, mul_one, mul_one, (h.formClass_block ht e).2]

end Product

end SFT
