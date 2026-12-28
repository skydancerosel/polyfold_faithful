import SFT.Invariance.BlockJoin
import SFT.Invariance.MarkedPerturbation
import SFT.Invariance.MarkedRank
import SFT.Hamiltonian.OrientationSigns
import SFT.SectionIndex.IndexSummary

/-!
# The boundary points of the one-dimensional solution spaces with a block

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.7, 2.2 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 18.

`Λ` is a perturbation for the buildings with a marked sphere, given by `Λ₀` below the block and by `Λ₁` above it (`MarkedPerturbation`), and `q₀` is a value of the marked sphere.

* **`hasInd_block`**: `ind D` of a building is `ind D` of the block plus the sum of the `ind D_p` over the pieces on the other floors;
* `NoLowIndex R 𝒰 Λ q₀`: no solution over `q₀` has `ind D < 2 n`. The solutions with `ind D = i` form a space of dimension `i - 1`, and `dim Q = 2 n - 1`, so this is a condition on `q₀` of the kind of Sard's theorem;
* `IsBlockFace R 𝒰 Λ q₀ α`: a solution over `q₀` with `ind D = 2 n + 1` and two floors;
* **`MarkedPerturbation.isBlockFace_join_upp`**, **`MarkedPerturbation.isBlockFace_join_low`**: a rigid curve of `Λ₀` below a rigid block, and a rigid curve of `Λ₁` above it, are such solutions, for every partial matching;
* **`MarkedPerturbation.exists_join_of_isBlockFace`**: there are no others, if `NoLowIndex` holds; `MarkedPerturbation.top_of_isRigidBlock`: and a rigid block has one floor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {α : Building H 3 (δ.δ 0).δ}

/-! ## 1. The pieces of one floor -/

namespace Building

theorem isPart_floor {i : ℕ} {q : α.floorPieces} (hq : pieceFloor q = i) : pieceSet q ⊆ α.floorPart i := fun _ hx => ⟨(floor_of_mem_pieceSet hx).trans hq, not_isTrivialCyl_of_mem_pieceSet hx⟩

theorem eq_of_mem_pieceSet {p q : α.floorPieces} {x : α.dom.S} (hp : x ∈ pieceSet p) (hq : x ∈ pieceSet q) : p = q := by
  by_contra h
  exact disjoint_left.1 (pieceSet_disjoint h) hp hq

/-- **The pieces of the floor `i` without trivial cylinders are the pieces of `α` on this floor.** -/
theorem exists_piecesEquiv_floorBlock {i : ℕ} (hi : i ≤ α.data.top) : ∃ φ : (α.floorBlock hi).floorPieces → α.floorPieces, Injective φ ∧ (∀ p, (∃ q, φ q = p) ↔ pieceFloor p = i) ∧ ∀ q, Nonempty (Iso (α.piece (φ q)) ((α.floorBlock hi).piece q)) := by
  set w := α.floorBlock hi
  have hA := agree_part (α.isPart_floorPart hi)
  have ht : w.data.top = 0 := top_floorBlock hi
  have h1 : ∀ q : w.floorPieces, ∃ p : α.floorPieces, pieceFloor p = i ∧ pieceSet p = range (fun y => partIncl (α.isPart_floorPart hi) (w.pieceIncl q y)) ∧ Nonempty (Iso (α.piece p) (w.piece q)) := fun q => by
    have h2 : pieceFloor q = 0 := Nat.le_zero.1 ((w.isBuilding.floor_le (pieceBase q)).trans ht.le)
    have h3 := hA.comp (w.agree_piece q)
    rw [h2, zero_add] at h3
    exact exists_piece_of_agree h3 (top_pieceBuilding _ _ q) (isConn_iff.1 (cls_pieceBuilding_isConn q)) le_rfl (δ.δ 0).pos
  choose φ h2 h3 h4 using h1
  have hr : ∀ q : w.floorPieces, range (w.pieceIncl q) = pieceSet q := fun q => w.dom.range_incl _
  refine ⟨φ, fun q q' hqq => ?_, fun p => ⟨fun ⟨q, hq⟩ => hq ▸ h2 q, fun hp => ?_⟩, h4⟩
  · have h5 := pieceBase_mem_pieceSet q
    obtain ⟨y, hy⟩ := (hr q).symm.subset h5
    have h6 : partIncl (α.isPart_floorPart hi) (pieceBase q) ∈ pieceSet (φ q') := by
      rw [← hqq, h3]; exact ⟨y, congrArg _ hy⟩
    rw [h3] at h6
    obtain ⟨y', hy'⟩ := h6
    refine eq_of_mem_pieceSet h5 ?_
    rw [← hA.emb.injective hy', ← hr]; exact ⟨y', rfl⟩
  · have h5 := pieceBase_mem_pieceSet p
    obtain ⟨y, hy⟩ : pieceBase p ∈ range (partIncl (α.isPart_floorPart hi)) := (α.dom.range_incl _).symm.subset (isPart_floor hp h5)
    obtain ⟨q, hq⟩ := exists_pieceSet (not_isTrivialCyl_floorBlock hi y)
    refine ⟨q, eq_of_mem_pieceSet (x := pieceBase p) ?_ h5⟩
    obtain ⟨z, hz⟩ := (hr q).symm.subset hq
    rw [h3]; exact ⟨z, (congrArg _ hz).trans hy⟩

/-- A floor with only one piece. -/
theorem nonempty_iso_floorBlock_piece {i : ℕ} (hi : i ≤ α.data.top) {p : α.floorPieces} (hp : pieceFloor p = i) (h : ∀ q : α.floorPieces, pieceFloor q = i → q = p) : Nonempty (Iso (α.floorBlock hi) (α.piece p)) := by
  refine nonempty_iso_floorBlock (hp ▸ α.agree_piece p) hi ?_
  rw [show range (α.pieceIncl p) = pieceSet p from α.dom.range_incl _]
  refine Subset.antisymm (isPart_floor hp) fun x hx => ?_
  obtain ⟨q, hq⟩ := exists_pieceSet hx.2
  obtain rfl := h q ((floor_of_mem_pieceSet hq).symm.trans hx.1)
  exact hq

theorem nonempty_iso_block {i : ℕ} (h : α.sphereFloor = i) (hi : i ≤ α.data.top) {w : Building H 3 (δ.δ 0).δ} (f : Nonempty (Iso (α.floorBlock hi) w)) : Nonempty (Iso α.block w) := by
  subst h; exact f

section Join

variable {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u)

/-- The piece of `join v u M` on the lower floor, for connected `v`. -/
theorem exists_piece_join_low (cv : v.cls.IsConn) : ∃ p : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorPieces, pieceFloor p = 0 ∧ (∀ q : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorPieces, pieceFloor q = 0 → q = p) ∧
    Nonempty (Iso ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).piece p) v) := by
  obtain ⟨p, h1, h2, h3⟩ := exists_piece_of_agree (agree_joinLow hv hu M) hv (isConn_iff.1 cv) le_rfl (δ.δ 0).pos
  refine ⟨p, h1, fun q hq => eq_of_mem_pieceSet (x := pieceBase q) (pieceBase_mem_pieceSet q) ?_, h3⟩
  rw [h2]
  change pieceBase q ∈ range (joinLow hv hu M)
  rw [range_joinLow hv hu M (not_isTrivialCyl_of_conn hv cv)]
  exact isPart_floor hq (pieceBase_mem_pieceSet q)

/-- The piece of `join v u M` on the upper floor, for connected `u`. -/
theorem exists_piece_join_upp (cu : u.cls.IsConn) : ∃ p : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorPieces, pieceFloor p = 1 ∧ (∀ q : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorPieces, pieceFloor q = 1 → q = p) ∧
    Nonempty (Iso ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).piece p) u) := by
  obtain ⟨p, h1, h2, h3⟩ := exists_piece_of_agree (agree_joinUpp hv hu M) hu (isConn_iff.1 cu) le_rfl (δ.δ 0).pos
  refine ⟨p, h1, fun q hq => eq_of_mem_pieceSet (x := pieceBase q) (pieceBase_mem_pieceSet q) ?_, h3⟩
  rw [h2]
  change pieceBase q ∈ range (joinUpp hv hu M)
  rw [range_joinUpp hv hu M (not_isTrivialCyl_of_conn hu cu)]
  exact isPart_floor hq (pieceBase_mem_pieceSet q)

theorem pieceFloor_join (p : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorPieces) : pieceFloor p = 0 ∨ pieceFloor p = 1 := by
  have h1 : pieceFloor p ≤ 1 := (Building.isBuilding (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)).floor_le (pieceBase p)
  omega

end Join

end Building

/-! ## 2. The index -/

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ}

/-- **The index of a building with a block**: `ind D` of the block plus the indices of the pieces on the other floors. -/
theorem hasInd_block (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hcyl : α.CylHolomorphic) {i j : ℤ} (hi : HasInd R α i) (hj : HasInd R α.block j) {ip : α.floorPieces → ℤ}
    (hip : ∀ p, pieceFloor p ≠ α.sphereFloor → HasInd R (α.piece p) (ip p)) : i = j + ∑ p ∈ α.otherPieces, ip p := by
  classical
  have hF := (isTameFredholm_rep hn hR).1
  have hl := hi.isLevel hF
  have hlp : ∀ (c : α.floorPieces) m, (α.piece c).IsLevel δ m := fun c m => Building.isLevel_piece (hl m) c
  choose jp hjp _ using fun c => exists_hasInd hn hR (hlp c)
  have h1 : i = ∑ p, jp p := hasInd_pieces hn hR hF hcyl hi hjp
  obtain ⟨φ, hφ, hφr, hφi⟩ := exists_piecesEquiv_floorBlock α.sphereFloor_le
  have h2 : j = ∑ q, jp (φ q) := hasInd_pieces hn hR hF (fun x hx => (not_isTrivialCyl_floorBlock α.sphereFloor_le x hx).elim) hj fun q => (hjp (φ q)).congr (hφi q)
  have h3 : ∑ q, jp (φ q) = ∑ p with pieceFloor p = α.sphereFloor, jp p := by
    rw [← Finset.sum_image (s := Finset.univ) (g := φ) (f := jp) fun a _ b _ h => hφ h]
    refine Finset.sum_congr (Finset.ext fun p => ?_) fun _ _ => rfl
    rw [Finset.mem_image, Finset.mem_filter, and_iff_right (Finset.mem_univ _), ← hφr]
    exact exists_congr fun q => and_iff_right (Finset.mem_univ _)
  have h4 : ∑ p ∈ α.otherPieces, ip p = ∑ p with ¬ pieceFloor p = α.sphereFloor, jp p := by
    refine Finset.sum_congr (Finset.ext fun p => ?_) fun p hp => (hip p (mem_otherPieces.1 hp)).unique hF (hlp p) (hjp p)
    rw [mem_otherPieces, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  rw [h1, h2, h3, h4, Finset.sum_filter_add_sum_filter_not]

/-! ## 3. The solutions of index `2 n + 1` with two floors -/

/-- **No solutions over `q₀` of low index.** The solutions with `ind D = i` form a weighted branched space of dimension `i - 1`; for `i < 2 n` this is smaller than `dim Q = 2 n - 1`, so this is expected for almost all `q₀`. -/
def NoLowIndex (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (q₀ : Q) : Prop :=
  ∀ (β : Building H 3 (δ.δ 0).δ) (i : ℤ), IsSolutionFor 𝒰 Λ β → HasInd R β i → β.HasMarkValue q₀ → 2 * (n : ℤ) ≤ i

/-- **A boundary point of the solution space of dimension one over `q₀`**: a solution with a marked sphere of the value `q₀`, with `ind D = 2 n + 1` and two floors. -/
def IsBlockFace (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (q₀ : Q) (α : Building H 3 (δ.δ 0).δ) : Prop := IsSolutionFor 𝒰 Λ α ∧ HasInd R α (2 * n + 1) ∧ α.data.top = 1 ∧ α.HasMarkValue q₀

variable {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {q₀ : Q}

theorem IsBlockFace.iso {α β : Building H 3 (δ.δ 0).δ} (h : IsBlockFace R 𝒰 Λ q₀ α) (f : Building.Iso α β) : IsBlockFace R 𝒰 Λ q₀ β := ⟨h.1.iso ⟨f⟩, h.2.1.congr ⟨f⟩, f.top.trans h.2.2.1, h.2.2.2.iso f⟩

/-- The value of the marked sphere of a building is the one of its block. -/
theorem Building.HasMarkValue.block (hq : α.HasMarkValue q₀) : α.block.HasMarkValue q₀ := fun x hx => by
  have hA := agree_part (α.isPart_floorPart α.sphereFloor_le)
  exact (hA.u x).trans (hq _ ((hA.sphereMark x).2 hx))

namespace MarkedPerturbation

variable (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

include h in
theorem not_isTrivialCyl_of_top {β : Building H 3 (δ.δ 0).δ} (hβ : IsSolutionFor 𝒰 Λ β) (ht : β.data.top = 0) (x : β.dom.S) : ¬ β.data.IsTrivialCyl x := (h.isMarked hβ).not_isTrivialCyl le_rfl (δ.δ 0).pos ht x

include h hn hR in
/-- **A curve of `Λ₀` below the block**: the joined building is a solution, the indices are added. -/
theorem isSolutionFor_join_upp {v β : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : β.data.top = 0) (sv : IsSolutionFor 𝒰₀ Λ₀ v) (cv : v.cls.IsConn) (mv : v.data.mark = ∅) (sβ : IsSolutionFor 𝒰 Λ β) (M : PMatching v β) :
    IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∧ ∀ i j, HasInd R v i → HasInd R β j → HasInd R (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (j + i) := by
  have hF := (isTameFredholm_rep hn hR).1
  have nv := not_isTrivialCyl_of_conn hv cv
  have nu := h.not_isTrivialCyl_of_top sβ hu
  obtain ⟨hm, hs⟩ := isMarked_join_upp hv hu nv nu M (h.isMarked sβ) (BuildingData.sphereMark_eq_empty mv)
  set α := join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M with hα
  have hcyl : α.CylHolomorphic := (stdCyl_join hv hu nv nu M).cylHolomorphic
  obtain ⟨p, p1, p2, p3⟩ := exists_piece_join_low hv hu M cv
  have hb : Nonempty (Building.Iso α.block β) := nonempty_iso_block hs le_rfl (floorBlock_join_upp hv hu M nu)
  have hsol : IsSolutionFor 𝒰 Λ α := (h.solution_iff α hm ((ncard_mark_join_upp hv hu M mv).trans (h.ncard_mark_eq sβ))).2 ⟨hcyl, sβ.iso ⟨hb.some.symm⟩, fun q hq => by
    rw [hs] at hq
    obtain rfl := p2 q (Nat.lt_one_iff.1 hq)
    exact sv.iso ⟨p3.some.symm⟩, fun q hq => by
    rw [hs] at hq
    have : pieceFloor q = 0 ∨ pieceFloor q = 1 := pieceFloor_join hv hu M q
    omega⟩
  refine ⟨hsol, fun i j hi hj => ?_⟩
  obtain ⟨l, hl, -⟩ := h.existsUnique_ind hR hF hsol
  have ho : α.otherPieces = {p} := Finset.ext fun q => by
    rw [mem_otherPieces, hs, Finset.mem_singleton]
    refine ⟨fun hq => p2 q ((pieceFloor_join hv hu M q).resolve_right hq), fun hq => ?_⟩
    rw [hq, p1]; exact zero_ne_one
  have h1 := hasInd_block hn hR hcyl hl (hj.congr ⟨hb.some.symm⟩) (ip := fun _ => i) fun q hq => by
    rw [← mem_otherPieces, ho, Finset.mem_singleton] at hq
    subst hq
    exact hi.congr ⟨p3.some.symm⟩
  rw [ho, Finset.sum_singleton] at h1
  exact h1 ▸ hl

include h hn hR in
/-- **A curve of `Λ₁` above the block**: the joined building is a solution, the indices are added. -/
theorem isSolutionFor_join_low {β u : Building H 3 (δ.δ 0).δ} (hv : β.data.top = 0) (hu : u.data.top = 0) (su : IsSolutionFor 𝒰₁ Λ₁ u) (cu : u.cls.IsConn) (mu : u.data.mark = ∅) (sβ : IsSolutionFor 𝒰 Λ β) (M : PMatching β u) :
    IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∧ ∀ i j, HasInd R u i → HasInd R β j → HasInd R (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (j + i) := by
  have hF := (isTameFredholm_rep hn hR).1
  have nu := not_isTrivialCyl_of_conn hu cu
  have nv := h.not_isTrivialCyl_of_top sβ hv
  obtain ⟨hm, hs⟩ := isMarked_join_low hv hu nv nu M (h.isMarked sβ) (BuildingData.sphereMark_eq_empty mu)
  set α := join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M with hα
  have hcyl : α.CylHolomorphic := (stdCyl_join hv hu nv nu M).cylHolomorphic
  obtain ⟨p, p1, p2, p3⟩ := exists_piece_join_upp hv hu M cu
  have hb : Nonempty (Building.Iso α.block β) := nonempty_iso_block hs (Nat.zero_le _) (floorBlock_join_low hv hu M nv)
  have hsol : IsSolutionFor 𝒰 Λ α := (h.solution_iff α hm ((ncard_mark_join_low hv hu M mu).trans (h.ncard_mark_eq sβ))).2 ⟨hcyl, sβ.iso ⟨hb.some.symm⟩, fun q hq => by
    rw [hs] at hq
    exact absurd hq (Nat.not_lt_zero _), fun q hq => by
    rw [hs] at hq
    obtain rfl := p2 q ((pieceFloor_join hv hu M q).resolve_left hq.ne')
    exact su.iso ⟨p3.some.symm⟩⟩
  refine ⟨hsol, fun i j hi hj => ?_⟩
  obtain ⟨l, hl, -⟩ := h.existsUnique_ind hR hF hsol
  have ho : α.otherPieces = {p} := Finset.ext fun q => by
    rw [mem_otherPieces, hs, Finset.mem_singleton]
    refine ⟨fun hq => p2 q ((pieceFloor_join hv hu M q).resolve_left hq), fun hq => ?_⟩
    rw [hq, p1]; exact one_ne_zero
  have h1 := hasInd_block hn hR hcyl hl (hj.congr ⟨hb.some.symm⟩) (ip := fun _ => i) fun q hq => by
    rw [← mem_otherPieces, ho, Finset.mem_singleton] at hq
    subst hq
    exact hi.congr ⟨p3.some.symm⟩
  rw [ho, Finset.sum_singleton] at h1
  exact h1 ▸ hl

include h hn hR in
/-- **A rigid curve of `Λ₀` below a rigid block** is a boundary point, for every partial matching. -/
theorem isBlockFace_join_upp {v β : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : β.data.top = 0) (rv : IsRigid R 𝒰₀ Λ₀ v) (rβ : IsRigidBlock R 𝒰 Λ q₀ β) (M : PMatching v β) :
    IsBlockFace R 𝒰 Λ q₀ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) := by
  obtain ⟨h1, h2⟩ := h.isSolutionFor_join_upp hn hR hv hu rv.1.1 rv.2.1 rv.2.2 rβ.1 M
  exact ⟨h1, h2 _ _ rv.1.2 rβ.2.1, rfl, (hasMarkValue_join_iff hv hu M).2 ⟨fun x hx => (rv.2.2 ▸ hx.1 : x ∈ (∅ : Set _)).elim, rβ.2.2⟩⟩

include h hn hR in
/-- **A rigid curve of `Λ₁` above a rigid block** is a boundary point, for every partial matching. -/
theorem isBlockFace_join_low {β u : Building H 3 (δ.δ 0).δ} (hv : β.data.top = 0) (hu : u.data.top = 0) (ru : IsRigid R 𝒰₁ Λ₁ u) (rβ : IsRigidBlock R 𝒰 Λ q₀ β) (M : PMatching β u) :
    IsBlockFace R 𝒰 Λ q₀ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) := by
  obtain ⟨h1, h2⟩ := h.isSolutionFor_join_low hn hR hv hu ru.1.1 ru.2.1 ru.2.2 rβ.1 M
  exact ⟨h1, h2 _ _ ru.1.2 rβ.2.1, rfl, (hasMarkValue_join_iff hv hu M).2 ⟨rβ.2.2, fun x hx => (ru.2.2 ▸ hx.1 : x ∈ (∅ : Set _)).elim⟩⟩

include h hn hR in
/-- **The indices of the parts of a solution over `q₀`**: the block has `ind D ≥ 2 n`, the pieces on the other floors have `ind D ≥ 1`. -/
theorem card_otherPieces_le (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (hq : NoLowIndex R 𝒰 Λ q₀) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (hv : α.HasMarkValue q₀) {i : ℤ} (hi : HasInd R α i) :
    ∃ (j : ℤ) (ip : α.floorPieces → ℤ), HasInd R α.block j ∧ (∀ p, pieceFloor p ≠ α.sphereFloor → HasInd R (α.piece p) (ip p) ∧ 1 ≤ ip p) ∧ 2 * (n : ℤ) ≤ j ∧ i = j + ∑ p ∈ α.otherPieces, ip p ∧ 2 * (n : ℤ) + α.otherPieces.card ≤ i := by
  have hF := (isTameFredholm_rep hn hR).1
  have hm := h.isMarked hα
  obtain ⟨hcyl, sb, s0, s1⟩ := (h.solution_iff α hm (h.ncard_mark_eq hα)).1 hα
  obtain ⟨j, hj, -⟩ := h.existsUnique_ind hR hF sb
  have h1 : ∀ p : α.floorPieces, ∃ a : ℤ, pieceFloor p ≠ α.sphereFloor → HasInd R (α.piece p) a ∧ 1 ≤ a := fun p => by
    by_cases hp : pieceFloor p ≠ α.sphereFloor
    · rcases lt_or_gt_of_ne hp with h2 | h2
      · obtain ⟨a, ha, -⟩ := h₀.existsUnique_ind hR hF (s0 p h2)
        exact ⟨a, fun _ => ⟨ha, h₀.one_le_ind hR hF (s0 p h2) ha⟩⟩
      · obtain ⟨a, ha, -⟩ := h₁.existsUnique_ind hR hF (s1 p h2)
        exact ⟨a, fun _ => ⟨ha, h₁.one_le_ind hR hF (s1 p h2) ha⟩⟩
    · exact ⟨0, fun h2 => absurd h2 hp⟩
  choose ip hip using h1
  have h2 := hq _ _ sb hj hv.block
  have h3 := hasInd_block hn hR hcyl hi hj fun p hp => (hip p hp).1
  have h4 : (α.otherPieces.card : ℤ) ≤ ∑ p ∈ α.otherPieces, ip p := by
    have h5 := Finset.sum_le_sum (s := α.otherPieces) (f := fun _ => (1 : ℤ)) (g := ip) fun p hp => (hip p (mem_otherPieces.1 hp)).2
    simpa using h5
  exact ⟨j, ip, hj, hip, h2, h3, by omega⟩

include h hn hR in
/-- **A rigid block has one floor.** -/
theorem top_of_isRigidBlock (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (hq : NoLowIndex R 𝒰 Λ q₀) {β : Building H 3 (δ.δ 0).δ} (hβ : IsRigidBlock R 𝒰 Λ q₀ β) : β.data.top = 0 := by
  by_contra ht
  obtain ⟨-, -, -, -, -, -, h1⟩ := h.card_otherPieces_le hn hR h₀ h₁ hq hβ.1 hβ.2.2 hβ.2.1
  have h2 := (otherPieces_nonempty (Nat.pos_of_ne_zero ht)).card_pos
  omega

include h hn hR in
/-- **A solution over `q₀` with `ind D = 2 n + 1` has at most two floors.** -/
theorem top_le_one (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (hq : NoLowIndex R 𝒰 Λ q₀) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (hi : HasInd R α (2 * n + 1)) (hv : α.HasMarkValue q₀) : α.data.top ≤ 1 := by
  classical
  obtain ⟨-, -, -, -, -, -, h1⟩ := h.card_otherPieces_le hn hR h₀ h₁ hq hα hv hi
  have h2 : (Finset.range (α.data.top + 1)).erase α.sphereFloor ⊆ α.otherPieces.image pieceFloor := fun i hi => by
    obtain ⟨h3, h4⟩ := Finset.mem_erase.1 hi
    obtain ⟨p, hp⟩ := α.exists_pieceFloor (Nat.lt_succ_iff.1 (Finset.mem_range.1 h4))
    exact Finset.mem_image.2 ⟨p, mem_otherPieces.2 (hp.trans_ne h3), hp⟩
  have h3 := (Finset.card_le_card h2).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_range.2 (Nat.lt_succ_of_le α.sphereFloor_le)), Finset.card_range] at h3
  omega

include h hn hR in
/-- **Every boundary point is a rigid curve and a rigid block, one above the other**: a rigid curve of `Λ₀` below the block or a rigid curve of `Λ₁` above it. -/
theorem exists_join_of_isBlockFace (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (hq : NoLowIndex R 𝒰 Λ q₀) {α : Building H 3 (δ.δ 0).δ} (hα : IsBlockFace R 𝒰 Λ q₀ α) :
    (∃ (v β : Building H 3 (δ.δ 0).δ) (hv : v.data.top = 0) (hu : β.data.top = 0) (M : PMatching v β), IsRigid R 𝒰₀ Λ₀ v ∧ IsRigidBlock R 𝒰 Λ q₀ β ∧ Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) α)) ∨
      ∃ (β u : Building H 3 (δ.δ 0).δ) (hv : β.data.top = 0) (hu : u.data.top = 0) (M : PMatching β u), IsRigidBlock R 𝒰 Λ q₀ β ∧ IsRigid R 𝒰₁ Λ₁ u ∧ Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) α) := by
  obtain ⟨sα, hi, ht, hv⟩ := hα
  have hm := h.isMarked sα
  obtain ⟨hcyl, sb, s0, s1⟩ := (h.solution_iff α hm (h.ncard_mark_eq sα)).1 sα
  obtain ⟨j, ip, hj, hip, h1, h2, h3⟩ := h.card_otherPieces_le hn hR h₀ h₁ hq sα hv hi
  have hne := (otherPieces_nonempty (ht ▸ zero_lt_one)).card_pos
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (show α.otherPieces.card = 1 by omega)
  have hpo : pieceFloor p ≠ α.sphereFloor := mem_otherPieces.1 (hp ▸ Finset.mem_singleton_self p)
  have hall : ∀ q : α.floorPieces, pieceFloor q ≠ α.sphereFloor → q = p := fun q hq => Finset.mem_singleton.1 (hp ▸ mem_otherPieces.2 hq)
  rw [hp, Finset.sum_singleton] at h2
  obtain ⟨h4, h5⟩ := hip p hpo
  obtain rfl : j = 2 * n := by omega
  have h6 : ip p = 1 := by omega
  rw [h6] at h4
  have rb : IsRigidBlock R 𝒰 Λ q₀ α.block := ⟨sb, hj, hv.block⟩
  have hmp : (α.piece p).data.mark = ∅ := eq_empty_of_forall_notMem fun x hx => by
    have hA := α.agree_piece p
    refine hpo ?_
    rw [← hm.floor_eq ((hm.sphereMark_eq (h.ncard_mark_eq sα)).superset ((hA.mark x).2 hx))]
    exact (floor_of_mem_pieceSet ((α.dom.range_incl _).subset ⟨x, rfl⟩)).symm
  have htp : (α.piece p).data.top = 0 := top_pieceBuilding _ _ p
  have cp : (α.piece p).cls.IsConn := cls_pieceBuilding_isConn p
  have hs1 : α.sphereFloor ≤ 1 := ht ▸ α.sphereFloor_le
  have hp1 : pieceFloor p ≤ 1 := ht ▸ α.isBuilding.floor_le (Building.pieceBase p)
  have htb : α.block.data.top = 0 := top_floorBlock _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs1 with hs | hs
  · right
    have hpf : pieceFloor p = 1 := by omega
    obtain ⟨g⟩ := nonempty_iso_floorBlock_piece ht.ge hpf fun q hq => hall q (by rw [hq, hs]; exact one_ne_zero)
    have f : Nonempty (Building.Iso (α.floorBlock (Nat.zero_le _)) α.block) := by
      have key : ∀ i (hi : i ≤ α.data.top), i = 0 → Nonempty (Building.Iso (α.floorBlock (Nat.zero_le _)) (α.floorBlock hi)) := by
        rintro i hi rfl; exact ⟨Building.Iso.refl _⟩
      exact key _ _ hs
    obtain ⟨M, hM⟩ := exists_join_iso_floorBlock htb htp ht hcyl.stdCyl hm.no_cyl f.some g
    exact ⟨α.block, α.piece p, htb, htp, M, rb, ⟨⟨s1 p (by omega), h4⟩, cp, hmp⟩, hM⟩
  · left
    have hpf : pieceFloor p = 0 := by omega
    obtain ⟨g⟩ := nonempty_iso_floorBlock_piece (Nat.zero_le _) hpf fun q hq => hall q (by rw [hq, hs]; exact zero_ne_one)
    have f : Nonempty (Building.Iso (α.floorBlock ht.ge) α.block) := by
      have key : ∀ i (hi : i ≤ α.data.top), i = 1 → Nonempty (Building.Iso (α.floorBlock ht.ge) (α.floorBlock hi)) := by
        rintro i hi rfl; exact ⟨Building.Iso.refl _⟩
      exact key _ _ hs
    obtain ⟨M, hM⟩ := exists_join_iso_floorBlock htp htb ht hcyl.stdCyl hm.no_cyl g f.some
    exact ⟨α.piece p, α.block, htp, htb, M, ⟨⟨s0 p (by omega), h4⟩, cp, hmp⟩, rb, hM⟩

end MarkedPerturbation

end SFT
