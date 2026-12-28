import SFT.Orientation.ChartCurveFactor
import SFT.Perturbation.SameShapeClass

/-!
# The building at the centre of a chart as a joined building

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15.

An isomorphism of the building at the centre of a chart to a building `β` which is joined from two floors takes the ends of the trivial cylinders and the floors to each other.

* `ChartData.top_eq_one_of_join`: the building at the centre has two floors.
* **`ChartData.isSplitWord_upp_of_iso`**, **`ChartData.isSplitWord_low_of_iso`**: the words `uppSplit` and `lowSplit` for the letters `ψ = g`, where `g` is this isomorphism. There is no further condition.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface Building Weyl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable (X : ChartData δ)

/-- The building at the centre of the chart. -/
abbrev centreBuilding : Building H 3 (δ.δ 0).δ := ⟨_, _, X.hB⟩

variable {X} {bp : orbits H → Q} {v u β : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {f : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β} {d : Deco bp v} {d' : Deco bp u}
  {φ : CylLetter (v.dom.S ⊕ u.dom.S) → β.dom.S} (g : Iso X.centreBuilding β)

include f g in
theorem top_eq_one_of_join : X.B.top = 1 := g.top.symm.trans f.top

/-- **The word of the upper floor.** -/
theorem isSplitWord_upp_of_iso (h : IsLetters f d d' φ) (nu : ∀ y, ¬ u.data.IsTrivialCyl y) {A : Type} {val : A → X.Srf.S} {lA : List A} (hA : lA.map (fun x => (g.φ.φ (val x) : β.dom.S)) = d'.ends.map fun y => f.φ.φ (joinUpp hv hu M y)) :
    X.IsSplitWord (fun x => (g.φ.φ x : β.dom.S)) true val lA ((uppSplit M d d').map φ) :=
  h.isSplitWord_upp g.φ.φ.bijective g.isCylPair_iff g.floor (top_eq_one_of_join (f := f) g) nu hA

/-- **The word of the lower floor.** -/
theorem isSplitWord_low_of_iso (h : IsLetters f d d' φ) (nv : ∀ y, ¬ v.data.IsTrivialCyl y) {A : Type} {val : A → X.Srf.S} {lA : List A} (hA : lA.map (fun x => (g.φ.φ (val x) : β.dom.S)) = d.ends.map fun y => f.φ.φ (joinLow hv hu M y)) :
    X.IsSplitWord (fun x => (g.φ.φ x : β.dom.S)) false val lA ((lowSplit M d d').map φ) :=
  h.isSplitWord_low g.φ.φ.bijective g.isCylPair_iff g.floor (top_eq_one_of_join (f := f) g) nv hA

end ChartData

end SFT

/-! The statements of the two words are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["isSplitWord_upp_of_iso", "isSplitWord_low_of_iso"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
