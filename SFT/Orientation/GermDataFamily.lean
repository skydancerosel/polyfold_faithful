import SFT.Orientation.GermData
import SFT.Orientation.GermFamily

/-!
# All choices at a floor germ, with the family of the necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* **`GermChart.exists_germData_family`**: over a given chart `𝔠` there are a chart at the face `𝔣`, constants `𝔫` of the necks with the family of glued maps `GermFamily` which belongs to them, and the data `GermData` for the same `𝔣` and `𝔫`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option genInjectivity false
set_option genSizeOf false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop kerLoops)
open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation SFT.Orientation.NeckSurf Building Polyfold.SBLocalization ChartTriv

attribute [local instance 2000] completeSpace_kerLoops
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts Perturbation.marksFintype

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.Obj} {T : ChartTriv a x}

set_option maxHeartbeats 3200000 in
/-- **All choices exist together over every chart `𝔠`**, for the section `∂̄_J`: the constants `𝔫` are the same in the family of the glued maps and in the constants on the two floors. -/
theorem GermChart.exists_germData_family (𝔠 : GermChart T 𝔉 hv hu M d d') (hn : 2 ≤ n) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hx : x ∈ a.S.A.X.PObj.smoothSet) [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}] :
    ∃ (𝔣 : GermFace 𝔠 hx hF) (𝔫 : GermNeck 𝔠 𝔣.𝒜), Nonempty (GermFamily 𝔫) ∧ Nonempty (GermData 𝔫) := by
  obtain ⟨𝔣⟩ := 𝔠.nonempty_germFace hn ha hF hx
  obtain ⟨𝔫, h⟩ := 𝔠.exists_germNeck_family 𝔣.𝒜
  exact ⟨𝔣, 𝔫, h, 𝔫.nonempty_germData⟩

end SFT

/-! The statement is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/
run_cmd
  for n in ["exists_germData_family"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
