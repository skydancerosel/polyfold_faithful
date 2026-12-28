import SFT.Invariance.BlockLimit
import SFT.Invariance.ProductCount

/-!
# An example for the limits of buildings with a block

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapters 8 and 9; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.4.

* `cylHolomorphic_pieces`: the pieces and the block of a building with holomorphic trivial cylinders have holomorphic trivial cylinders. So the constant sequences satisfy the hypotheses of `exists_limit_block`.
* **`exists_limit_block_example`**: over an irrational ellipsoid there is a building of height two with a marked sphere, a constant sphere on the lower floor and a plane on the upper floor, for which the constant sequence satisfies all hypotheses of `exists_limit_block`, with a piece above the floor of the sphere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open Building

section Const

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- The pieces and the block of a building with holomorphic trivial cylinders have holomorphic trivial cylinders. -/
theorem cylHolomorphic_pieces {α : Building H 3 (δ.δ 0).δ} (h : α.CylHolomorphic) : (∀ q : α.floorPieces, (α.piece q).CylHolomorphic) ∧ α.block.CylHolomorphic :=
  ⟨fun q => (α.agree_piece q).cylHolomorphic (fun y => ((α.agree_piece q).isTrivialCyl_iff α.isBuilding.floor_node y).1) h,
    (agree_part (α.isPart_floorPart α.sphereFloor_le)).cylHolomorphic (fun y => (isTrivialCyl_part _ y).1) h⟩

end Const

open Ellipsoid NodedSurface in
/-- **An example for the hypotheses of `exists_limit_block`**, with a piece above the floor of the marked sphere. -/
theorem exists_limit_block_example {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (α : ℕ → Building (ellSH hb) 3 (δ.δ 0).δ) (a : BClass (ellSH hb)) (K : Type) (_ : Finite K) (e : ∀ i, K ≃ {q : (α i).floorPieces // pieceFloor q ≠ (α i).sphereFloor})
      (y : K → Building (ellSH hb) 3 (δ.δ 0).δ) (y₀ : Building (ellSH hb) 3 (δ.δ 0).δ), (∀ i, (α i).IsMarked ∧ (α i).CylHolomorphic ∧ (α i).cls = a ∧ (α i).data.top = 1) ∧ (∃ c, ∀ i, (α i).sphereFloor < pieceFloor (e i c).1) ∧
        (∀ c, (y c).CylHolomorphic) ∧ y₀.CylHolomorphic ∧ ∀ 𝒰 : Ultrafilter ℕ, (∀ c, Tendsto (fun i => bldClass ((α i).piece (e i c).1)) 𝒰 (𝓝 (bldClass (y c)))) ∧ Tendsto (fun i => bldClass (α i).block) 𝒰 (𝓝 (bldClass y₀)) := by
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb hirr)
  let u : Building (ellSH hb) 3 (δ.δ 0).δ := ⟨spheres Unit, planeData hb, isBuilding_plane hb le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt⟩
  obtain ⟨bp, -⟩ := exists_isBase (ellSH hb)
  obtain ⟨v, hv, hi, -⟩ := Building.exists_const (H := ellSH hb) (bp (planeOrbit hb)) (δ.δ 0).δ
  have mv : v.IsMarked := isMarked_of_inv hi le_rfl (δ.δ 0).pos
  have nv : ∀ y, ¬ v.data.IsTrivialCyl y := mv.not_isTrivialCyl le_rfl (δ.δ 0).pos hv
  have hu : u.data.top = 0 := rfl
  have nu : ∀ y, ¬ u.data.IsTrivialCyl y := not_isTrivialCyl_plane hb
  let p := join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (emptyMatching v u)
  obtain ⟨mp, hs⟩ := isMarked_join_low hv hu nv nu (emptyMatching v u) mv (BuildingData.sphereMark_eq_empty rfl)
  have hp : p.CylHolomorphic := (stdCyl_join hv hu nv nu (emptyMatching v u)).cylHolomorphic
  have ht : p.data.top = 1 := top_join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu _
  obtain ⟨x, hx, hx'⟩ := p.isBuilding.nontrivial 1 ht.ge
  obtain ⟨q, hq⟩ := exists_pieceSet hx'
  have hq1 : pieceFloor q = 1 := (floor_of_mem_pieceSet hq).symm.trans hx
  obtain ⟨h1, h2⟩ := cylHolomorphic_pieces hp
  have hlt : p.sphereFloor < pieceFloor q := by rw [hq1, show p.sphereFloor = 0 from hs]; exact Nat.zero_lt_one
  exact ⟨δ, fun _ => p, p.cls, {q : p.floorPieces // pieceFloor q ≠ p.sphereFloor}, inferInstance, fun _ => Equiv.refl _, fun c => p.piece c.1, p.block, fun _ => ⟨mp, hp, rfl, ht⟩, ⟨⟨q, hlt.ne'⟩, fun _ => hlt⟩, fun c => h1 c.1, h2,
    fun _ => ⟨fun _ => tendsto_const_nhds, tendsto_const_nhds⟩⟩

end SFT
