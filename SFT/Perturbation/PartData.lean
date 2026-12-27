import SFT.Building.DropCylinderDrop
import SFT.Building.PartTransitionNat

/-!
# Parts of a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 7 and 8.

* `PartData p`: a part of the building `p`, the kept floors of a range of floors, with its inclusion.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- **A part `y = p|_c` of `p`**: the building of the kept floors of a range of floors `W`, with the inclusion `ε`. -/
structure PartData (p : Building H 3 (δ.δ 0).δ) where
  W : Set p.dom.S
  l : ℕ
  h : ℕ
  y : Building H 3 (δ.δ 0).δ
  ε : y.dom.S → p.dom.S
  range : p.data.IsRange W l h
  drop : BuildingData.IsDrop p.data W h y.data ε

end SFT
