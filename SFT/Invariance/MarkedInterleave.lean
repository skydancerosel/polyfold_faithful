import SFT.Invariance.BlockLimit
import SFT.Invariance.MarkedLaws

/-!
# Limits of the parts of a building with a marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 and 18.

The parts of a building with a marked sphere are the block, that is the floor of the sphere without its trivial cylinders, and the connected pieces of the other floors.

* `Building.BlockIdx`, `Building.blockPart`, `Building.blockPos`: the parts, with their position below, on or above the floor of the sphere.
* **`exists_limit_blockParts`**: if the parts of buildings of one class with a marked sphere converge, with constant positions, then the buildings converge to a building with a marked sphere. Each part of the limit is a part of the limit of the blocks, with the same position, or a connected piece of the limit of another part, with the position of this part.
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
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

namespace Building

/-- **The parts of a building with a marked sphere**: `none` for the block, `some p` for the connected piece `p` of another floor. -/
abbrev BlockIdx (α : Building H 3 (δ.δ 0).δ) : Type := Option {p : α.floorPieces // pieceFloor p ≠ α.sphereFloor}

/-- The part as a building. -/
def blockPart (α : Building H 3 (δ.δ 0).δ) : α.BlockIdx → Building H 3 (δ.δ 0).δ
  | none => α.block
  | some p => α.piece p.1

/-- The position of a part relative to the floor of the sphere. -/
def blockPos (α : Building H 3 (δ.δ 0).δ) : α.BlockIdx → Ordering
  | none => .eq
  | some p => cmp (pieceFloor p.1) α.sphereFloor

theorem blockPos_eq_iff {α : Building H 3 (δ.δ 0).δ} (b : α.BlockIdx) : α.blockPos b = .eq ↔ b = none := by
  cases b with
  | none => exact iff_of_true rfl rfl
  | some p => exact iff_of_false (fun h => p.2 ((cmp_eq_eq_iff _ _).1 h)) (Option.some_ne_none p)

end Building

/-- **Limits of the parts.** Let `α_i` be buildings of one class with a marked sphere and holomorphic trivial cylinders, whose parts are indexed by one finite set `K`, with constant positions `o`, and converge to `y_c`, with holomorphic trivial cylinders. Then the `α_i` converge to a building `p` with a marked sphere. A part of `p` is a part of `y_c` with the same position, where `c` is the index of the blocks, or a connected piece of a `y_c`, where `c` is not the index of the blocks, and then it has the position of `c`. -/
theorem exists_limit_blockParts [HasProperEmbedding E Q] {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {a : BClass H} {α : ℕ → Building H 3 (δ.δ 0).δ} (hm : ∀ i, (α i).IsMarked) (h1 : ∀ i, (α i).CylHolomorphic) (h2 : ∀ i, (α i).cls = a)
    {K : Type} [Finite K] (e : ∀ i, K ≃ (α i).BlockIdx) (o : K → Ordering) (ho : ∀ i c, (α i).blockPos (e i c) = o c) {y : K → Building H 3 (δ.δ 0).δ} (hy : ∀ c, (y c).CylHolomorphic)
    (h3 : ∀ c, Tendsto (fun i => bldClass ((α i).blockPart (e i c))) 𝒰 (𝓝 (bldClass (y c)))) :
    ∃ p : Building H 3 (δ.δ 0).δ, Tendsto (fun i => bldClass (α i)) 𝒰 (𝓝 (bldClass p)) ∧ p.CylHolomorphic ∧ p.cls = a ∧ p.IsMarked ∧ (∀ᶠ i in (𝒰 : Filter ℕ), (α i).data.top ≤ p.data.top) ∧
      ∀ b : p.BlockIdx, ∃ c,
        (o c = .eq ∧ ∃ b' : (y c).BlockIdx, buildingClass δ (p.blockPart b) = buildingClass δ ((y c).blockPart b') ∧ p.blockPos b = (y c).blockPos b') ∨
        (o c ≠ .eq ∧ ∃ b' : (y c).floorPieces, buildingClass δ (p.blockPart b) = buildingClass δ ((y c).piece b') ∧ p.blockPos b = o c) := by
  classical
  -- the index of the blocks
  let c₀ : K := (e 0).symm none
  have hc₀ : o c₀ = .eq := by rw [← ho 0, Equiv.apply_symm_apply]; rfl
  have he₀ : ∀ i, e i c₀ = none := fun i => (blockPos_eq_iff _).1 ((ho i c₀).trans hc₀)
  -- the other indices
  have hs : ∀ i (c : {c // c ≠ c₀}), ∃ q : {q : (α i).floorPieces // pieceFloor q ≠ (α i).sphereFloor}, e i c.1 = some q := fun i c =>
    Option.ne_none_iff_exists'.1 fun h => c.2 ((e i).injective (h.trans (he₀ i).symm))
  choose g hg using hs
  have hgb : ∀ i, Bijective (g i) := fun i => by
    refine ⟨fun c c' h => Subtype.ext ((e i).injective ((hg i c).trans ((congrArg some h).trans (hg i c').symm))), fun q => ?_⟩
    have h : (e i).symm (some q) ≠ c₀ := fun h => Option.some_ne_none q (((e i).apply_symm_apply _).symm.trans ((congrArg (e i) h).trans (he₀ i)))
    exact ⟨⟨_, h⟩, Option.some_injective _ ((hg i _).symm.trans ((e i).apply_symm_apply _))⟩
  have hpos : ∀ i c, cmp (pieceFloor (g i c).1) (α i).sphereFloor = o c.1 := fun i c => by rw [← ho i, hg]; rfl
  obtain ⟨p, p1, p2, p3, p4, p5, -, p7, p8⟩ := exists_limit_block h𝒰 hm h1 h2 (fun i => Equiv.ofBijective (g i) (hgb i)) (y := fun c => y c.1) (y₀ := y c₀) (fun c => hy _) (hy _)
    (fun c => (h3 c.1).congr fun i => by rw [hg]; rfl) ((h3 c₀).congr fun i => by rw [he₀]; rfl)
  refine ⟨p, p1, p2, p3, p4, p5, fun b => ?_⟩
  cases b with
  | none => exact ⟨c₀, Or.inl ⟨hc₀, none, buildingClass_eq.2 p7, rfl⟩⟩
  | some b =>
    rcases lt_or_gt_of_ne b.2 with h | h
    · rcases (p8 b.1).1 h with ⟨c, b', k1, k2⟩ | ⟨b', k1, k2⟩
      · obtain ⟨i, hi⟩ := k1.exists
        have h4 : o c.1 = .lt := (hpos i c).symm.trans (cmp_eq_lt_iff _ _ |>.2 hi)
        exact ⟨c.1, Or.inr ⟨by rw [h4]; decide, b', k2, ((cmp_eq_lt_iff _ _).2 h).trans h4.symm⟩⟩
      · exact ⟨c₀, Or.inl ⟨hc₀, some ⟨b', k1.ne⟩, k2, ((cmp_eq_lt_iff _ _).2 h).trans ((cmp_eq_lt_iff _ _).2 k1).symm⟩⟩
    · rcases (p8 b.1).2 h with ⟨c, b', k1, k2⟩ | ⟨b', k1, k2⟩
      · obtain ⟨i, hi⟩ := k1.exists
        have h4 : o c.1 = .gt := (hpos i c).symm.trans (cmp_eq_gt_iff _ _ |>.2 hi)
        exact ⟨c.1, Or.inr ⟨by rw [h4]; decide, b', k2, ((cmp_eq_gt_iff _ _).2 h).trans h4.symm⟩⟩
      · exact ⟨c₀, Or.inl ⟨hc₀, some ⟨b', k1.ne'⟩, k2, ((cmp_eq_gt_iff _ _).2 h).trans ((cmp_eq_gt_iff _ _).2 k1).symm⟩⟩

end SFT
