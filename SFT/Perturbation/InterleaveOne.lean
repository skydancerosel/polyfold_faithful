/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Perturbation.ProductsCompactOf

/-!
# The interleaving of limits, for buildings with one floor

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3 and 18.1; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapters 8 and 9.

* `PiecesInterleaveOne δ`: the statement `PiecesInterleave δ` for buildings `α_i` with one floor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

variable (δ) in
/-- **The interleaving of limits for one floor**: `PiecesInterleave δ` with the additional hypothesis that every `α_i` has one floor. The limits `y_c` of the pieces may have several floors. -/
def PiecesInterleaveOne : Prop :=
  ∀ (𝒰 : Ultrafilter ℕ), (𝒰 : Filter ℕ) ≤ atTop → ∀ (a : BClass H) (α : ℕ → Building H 3 (δ.δ 0).δ), (∀ i, (α i).CylHolomorphic) → (∀ i, (α i).cls = a) → (∀ i, (α i).data.top = 0) →
    ∀ (K : Type) [Finite K] (e : ∀ i, K ≃ (α i).floorPieces) (y : K → Building H 3 (δ.δ 0).δ), (∀ c, (y c).CylHolomorphic) →
      (∀ c, Tendsto (fun i => bldClass ((α i).piece (e i c))) 𝒰 (𝓝 (bldClass (y c)))) →
        ∃ p : Building H 3 (δ.δ 0).δ, Tendsto (fun i => bldClass (α i)) 𝒰 (𝓝 (bldClass p)) ∧ p.CylHolomorphic ∧ p.cls = a ∧ (∀ᶠ i in 𝒰, (α i).data.top ≤ p.data.top) ∧
          ∀ b : p.floorPieces, ∃ (c : K) (b' : (y c).floorPieces), buildingClass δ (p.piece b) = buildingClass δ ((y c).piece b')

theorem PiecesInterleave.one (h : PiecesInterleave δ) : PiecesInterleaveOne δ := fun 𝒰 h𝒰 a α h1 h2 _ => h 𝒰 h𝒰 a α h1 h2

end SFT
