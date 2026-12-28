import SFT.Orientation.OwnStatements
import SFT.Orientation.GermNeckSignNear

/-!
# The sign of the necks at the own germ

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* **`hasNecks`**: the statement `HasNecks` holds.
* **`HasOwnInputs.of_coords`**: so `HasOwnInputs` follows from `HasOwnCoords`, the statement on the coordinates of the two floors, which is a hypothesis here and is proved in `SFT/Orientation/OwnParts.lean` (`hasOwnCoords`).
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q] {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {R : CRRep δ} (hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
  (hn : 2 ≤ n) (hb : 𝔉.IsBased bp)

set_option maxHeartbeats 6400000

/-- **The sign of the necks** at the points near every joined building, for all choices of the data over it. -/
theorem hasNecks : HasNecks (𝔉 := 𝔉) (bp := bp) hX hF hft hsec := by
  intro v u hv hu _ _ _ _ M d d' _ x hys 𝔰 _ 𝔣 𝔫 𝔪 𝔇
  unfold GermData.HasNeckSigns
  intro A₀ B₀ _ _ _ _ _ _ 𝒮 h𝒮
  kernel_app (𝔇.eventually_neckSign (hX := hX) (hft := hft) (hsec := hsec) (𝒮 := 𝒮) (h𝒮 := h𝒮) (N := univ) 𝔪)

/-- **The inputs at the own germ follow from the coordinates of the two floors.** -/
theorem HasOwnInputs.of_coords (h : HasOwnCoords (𝔉 := 𝔉) (bp := bp) hd hF) : HasOwnInputs hd hX hF hft hsec hn hb :=
  HasOwnInputs.of_necks_coords (hasNecks hX hF hft hsec) h

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["hasNecks", "of_coords"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
