import SFT.Invariance.SphereDecomposition

/-!
# The partition with one block and the replacement of the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15.

The replacement of the map on the marked sphere changes neither the surface, nor the floors, nor the trivial cylinders. So the parts are the same sets.

* **`blockPartition_repl`**: the partition with one block of `repl q α` is that of `α`.
* **`piece_repl`**: the pieces of `repl q α` are the buildings `repl q (α|_c)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

namespace Building

variable {α : Building H 3 (δ.δ 0).δ} {q : Q}

/-! ## 1. Partitions -/

theorem isPart_repl {W : Set α.dom.S} {l m : ℕ} (hp : α.data.IsPart W l m) : (repl q α).data.IsPart W l m where
  clopen := hp.clopen
  node := hp.node
  le := hp.le
  floor_ge := hp.floor_ge
  floor_le := hp.floor_le
  neg := hp.neg
  pos := hp.pos
  nontrivial i h1 h2 := let ⟨x, h3, h4, h5⟩ := hp.nontrivial i h1 h2; ⟨x, h3, h4, fun h6 => h5 ((repl_isTrivialCyl x).1 h6)⟩

/-- The same parts, for the building with the constant marked sphere. -/
@[reducible] def Partition.repl (P : α.Partition) (q : Q) : (Building.repl q α).Partition where
  idx := P.idx
  fintype := P.fintype
  base := P.base
  set := P.set
  base_mem := P.base_mem
  isPart c := isPart_repl (P.isPart c)
  disjoint := P.disjoint
  not_cyl hx h := P.not_cyl hx ((repl_isTrivialCyl _).1 h)
  exists_mem hx := P.exists_mem fun h => hx ((repl_isTrivialCyl _).2 h)

/-- The sets of a partition with their points. -/
structure PartSets (S : Type) where
  idx : Type
  base : idx → S
  set : idx → Set S

/-- The sets of a partition. -/
def Partition.sets {k : ℕ} {ε : OrbitsStar H → ℝ} {γ : Building H k ε} (P : γ.Partition) : PartSets γ.dom.S := ⟨P.idx, P.base, P.set⟩

/-- A partition is determined by its sets. -/
theorem Partition.ext_sets {k : ℕ} {ε : OrbitsStar H → ℝ} {γ : Building H k ε} {P P' : γ.Partition} (h : P.sets = P'.sets) : P = P' := by
  obtain ⟨idx, base, set, a1, a2, a3, a4, a5⟩ := P
  obtain ⟨idx', base', set', b1, b2, b3, b4, b5⟩ := P'
  obtain ⟨rfl, h1, h2⟩ := PartSets.mk.inj h
  obtain rfl := eq_of_heq h1
  obtain rfl := eq_of_heq h2
  congr 1
  exact Subsingleton.elim _ _

/-- The sets of the partition with one block, in terms of the pieces, the floors and the trivial cylinders. -/
def blockSets {S I : Type} (pc : S → I) (fl : S → ℕ) (s : ℕ) (T : S → Prop) (F : Finset I) (hF : ∀ c, c ∈ F ↔ ∃ x, pc x = c ∧ ¬ T x) (hs : ∃ x, fl x = s ∧ ¬ T x) : PartSets S where
  idx := Option {p : F // fl ((hF p).1 p.2).choose ≠ s}
  base c := c.elim hs.choose fun p => ((hF p.1).1 p.1.2).choose
  set c := c.elim {x | fl x = s ∧ ¬ T x} fun p => {x | pc x = pc ((hF p.1).1 p.1.2).choose}

theorem blockSets_congr {S I : Type} (pc : S → I) (fl : S → ℕ) {s s' : ℕ} {T T' : S → Prop} {F F' : Finset I} (hF : ∀ c, c ∈ F ↔ ∃ x, pc x = c ∧ ¬ T x) (hF' : ∀ c, c ∈ F' ↔ ∃ x, pc x = c ∧ ¬ T' x) (hs : ∃ x, fl x = s ∧ ¬ T x) (hs' : ∃ x, fl x = s' ∧ ¬ T' x)
    (h : T = T') (h0 : s = s') : blockSets pc fl s T F hF hs = blockSets pc fl s' T' F' hF' hs' := by
  subst h h0
  obtain rfl : F = F' := Finset.ext fun c => (hF c).trans (hF' c).symm
  rfl

theorem blockPartition_sets (γ : Building H 3 (δ.δ 0).δ) : γ.blockPartition.sets = blockSets γ.data.inner.pieceOf γ.data.floor γ.sphereFloor γ.data.IsTrivialCyl γ.connPieces (fun _ => γ.mem_floorPieces) (γ.isBuilding.nontrivial γ.sphereFloor γ.sphereFloor_le) := rfl

/-- The sphere of the building with a constant marked sphere lies on the same floor. -/
theorem sphereFloor_repl (q : Q) (α : Building H 3 (δ.δ 0).δ) : (repl q α).sphereFloor = α.sphereFloor := by
  by_cases h : α.IsMarked
  · rw [repl_of_marked h]; exact sphereFloor_setSphere h q
  · rw [repl_of_not h]

/-- **The partition with one block of the building with a constant marked sphere** is that of the building. -/
theorem blockPartition_repl (q : Q) (α : Building H 3 (δ.δ 0).δ) : (repl q α).blockPartition = α.blockPartition.repl q :=
  Partition.ext_sets (blockSets_congr α.data.inner.pieceOf α.data.floor (fun _ => (repl q α).mem_floorPieces) (fun _ => α.mem_floorPieces) ((repl q α).isBuilding.nontrivial (repl q α).sphereFloor (repl q α).sphereFloor_le)
    (α.isBuilding.nontrivial α.sphereFloor α.sphereFloor_le) (funext fun x => propext (repl_isTrivialCyl (α := α) (q := q) x)) (sphereFloor_repl q α))

/-! ## 2. Pieces -/

/-- **A part of the building with the constant marked sphere.** -/
theorem part_repl (h : α.IsMarked) {W : Set α.dom.S} {l m : ℕ} (hp : α.data.IsPart W l m) (hp' : (repl q α).data.IsPart W l m) (hW : Disjoint W α.sphereSet ∨ α.data.sphereMark ⊆ W ∧ (part hp).IsMarked) : part hp' = repl q (part hp) := by
  refine ext_data rfl ?_
  change (α.data.restrict hp.clopen l m).constOn (partIncl hp ⁻¹' α.replSet) α.replLevel q = (part hp).data.constOn (part hp).replSet (part hp).replLevel q
  rcases hW with hW | ⟨hW, hm⟩
  · have h1 : partIncl hp ⁻¹' α.replSet = ∅ := eq_empty_of_forall_notMem fun y hy => disjoint_left.1 hW (α.dom.incl_mem hp.clopen y) (hy.2 : partIncl hp y ∈ α.sphereSet)
    have h2 : (part hp).replSet = ∅ := eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨z, hz⟩ := hy.1.nonempty_mark
      exact disjoint_left.1 hW (α.dom.incl_mem hp.clopen z) (mark_subset_sphereSet (((agree_part hp).sphereMark z).2 hz))
    exact (BuildingData.constOn_of_empty (B := (part hp).data) h1).trans (BuildingData.constOn_of_empty h2).symm
  · have h1 : partIncl hp ⁻¹' α.replSet = (part hp).replSet := by
      rw [replSet_of_marked h, replSet_of_marked hm]; exact ext (mem_sphereSet_part hp hW)
    have h2 : (part hp).data.constOn (partIncl hp ⁻¹' α.replSet) α.replLevel q = (part hp).data.constOn (part hp).replSet (part hp).replLevel q := by
      rw [h1, replLevel_of_marked h, replLevel_of_marked hm, sphereLevel_part hp hW h hm]
    exact h2

/-- A piece of the partition with one block is marked, or it has no marked points of the sphere. -/
theorem IsMarked.piece_cases (h : α.IsMarked) (c : α.blockPartition.idx) : (letI := α.blockPartition; (α.piece c).IsMarked ∨ (α.piece c).data.sphereMark = ∅) := by
  cases c with
  | none => exact Or.inl h.isMarked_piece
  | some c =>
    refine Or.inr (eq_empty_of_forall_notMem fun y hy => ?_)
    have hp := α.blockPartition.isPart (some c)
    exact disjoint_left.1 ((α.blockPartition.disjoint (Option.some_ne_none c)).mono_right h.sphereSet_subset) (α.dom.incl_mem hp.clopen y) (mark_subset_sphereSet (((agree_part hp).sphereMark y).2 hy))

/-- **The pieces of the building with the constant marked sphere** are the pieces of the building, with constant marked spheres. -/
theorem piece_repl (h : α.IsMarked) (q : Q) (c : α.blockPartition.idx) : (letI := α.blockPartition.repl q; (repl q α).piece c) = repl q (letI := α.blockPartition; α.piece c) := by
  have hp := α.blockPartition.isPart c
  refine part_repl h hp (isPart_repl hp) ?_
  cases c with
  | none => exact Or.inr ⟨h.mark_subset, h.isMarked_piece⟩
  | some c => exact Or.inl ((α.blockPartition.disjoint (Option.some_ne_none c)).mono_right h.sphereSet_subset)

end Building

end SFT
