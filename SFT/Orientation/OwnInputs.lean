import SFT.Orientation.OwnNecks
import SFT.Orientation.OwnParts

/-!
# The inputs of the sign rule at a face, at the own germ of a joined building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* **`hasOwnInputs`**: `HasOwnInputs` holds. It follows from the sign of the necks (`hasNecks`) and from the coordinates of the two floors (`hasOwnCoords`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff NNRat NNReal
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation SFT.Orientation StrongPolyfoldBundle

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q] {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {R : CRRep δ}

set_option maxHeartbeats 6400000 in
-- the types contain the data of the chart
/-- **The inputs of the sign rule hold at the own germ**, for two buildings with one floor and without nodes. -/
theorem hasOwnInputs (hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
  (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) : HasOwnInputs hd hX hF hft hsec hn hb :=
  HasOwnInputs.of_coords hd hX hF hft hsec hn hb (hasOwnCoords (𝔉 := 𝔉) (bp := bp) (hd := hd) (hF := hF))

end

end SFT

/-! The statement is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/
run_cmd
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "hasOwnInputs"
