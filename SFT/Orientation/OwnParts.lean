import SFT.Orientation.OwnCoords
import SFT.Orientation.FloorCoordReadOwn

/-!
# The coordinates of the floors at the own germ of a joined building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* **`hasOwnParts`**: the part `Dg_b(0)w` of a variation over a floor is related to the coordinate of `Dg(0)w` on this floor.
* **`hasOwnCoords`**: the coordinates of the two floors are coordinates of the block data of the own germ.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SFT.Fredholm (Ambient SumV sumCS)
open SmallDiskStructure BuildingFamily
open Perturbation BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization ChartTriv

attribute [local instance 2000] completeSpace_kerLoops
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts Perturbation.marksFintype

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q] {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {R : CRRep δ} {hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

set_option maxHeartbeats 12800000 in
-- the types contain the data of the chart
/-- **The parts of the variations are related to their coordinates on the floors.** -/
theorem hasOwnParts : HasOwnParts (𝔉 := 𝔉) (bp := bp) hd hF := by
  unfold HasOwnParts
  intro v u hv hu M d d' x hys 𝔰 𝔭 𝔣 𝔫 𝔇 _ _ hyb
  refine ⟨?_, ?_⟩
  · intro ε hc r ha hu' he w hex
    have h := 𝔭.floorReadT_upp (hd := hd) (hyb := hyb) 𝔇.dom hc ha hu' he w
    kernel_app h hex
  · intro ε hc r ha hu' he w hex
    have h := 𝔭.floorReadT_low (hd := hd) (hyb := hyb) 𝔇.dom hc ha hu' he w
    kernel_app h hex

/-- **The coordinates of the two floors are coordinates of the block data of the own germ.** -/
theorem hasOwnCoords : HasOwnCoords (𝔉 := 𝔉) (bp := bp) hd hF := HasOwnCoords.of_parts hasOwnParts

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/

run_cmd
  for n in ["hasOwnParts", "hasOwnCoords"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
