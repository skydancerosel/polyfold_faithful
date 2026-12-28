import SFT.Orientation.GermConstsExists
import SFT.Orientation.GermCoord
import SFT.Orientation.GermStab
import SFT.Orientation.JoinFactors
import SFT.Orientation.FloorCoordVar

/-!
# All choices at a floor germ before the point near the face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The sign rule at a face compares orientations at the joined building `x` and at one point near the face. All data at `x` are chosen before this point.

* `GermWords 𝔠`: the letters of the joined building as punctures of the chart, and the orders `l i` of the punctures of the two floors which are the words `uppWord`, `lowWord` of the sign rule. **`GermChart.nonempty_germWords`**: they exist; no end needs to be matched or free. `GermChart.nonempty_curves`: each floor has a component which is not a trivial cylinder.
* `GermData 𝔫`: over the chart at the face `𝔣` and the constants of the necks `𝔫`, the two floors, a stabilization at the centre, the coordinates of the points `P(w, v₀)`, the words, and the constants on the floors for the orders `l i`. **`GermNeck.nonempty_germData`**: they exist for all `𝔣` and `𝔫`. `GermChart.exists_germData`: they exist over every chart `𝔠`, for the section `∂̄_J`.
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

/-! ## 1. The words of the two floors -/

/-- **The words of the two floors in the chart `𝔠`.** `φ` maps the letters of the ends of `v`, `u` and of the trivial cylinders to the punctures of the chart. `l i` is an order of the punctures of the part `i` (`true` is the upper floor): the word `uppWord` for the upper floor and `lowWord` for the lower one. `free` is the order of the free ends in the decoration `𝔠.e₀`. -/
structure GermWords (𝔠 : GermChart T 𝔉 hv hu M d d') where
  φ : SFT.Weyl.CylLetter (v.dom.S ⊕ u.dom.S) → T.i.X.Srf.S
  letters : IsLetters 𝔠.Φ d d' φ
  free : (freeWord M d d').map φ = 𝔠.e₀.ends
  l : ∀ i, List (T.i.X.floorPart.sys i).Γ
  nodup : ∀ i, (l i).Nodup
  all : ∀ i y, y ∈ l i
  upp : (l true).map (fun y => T.i.X.floorPart.val true y.1) = (uppWord M d d').map φ
  low : (l false).map (fun y => T.i.X.floorPart.val false y.1) = (lowWord M d d').map φ

/-- **The words exist** for every chart `𝔠`. -/
theorem GermChart.nonempty_germWords (𝔠 : GermChart T 𝔉 hv hu M d d') : Nonempty (GermWords 𝔠) := by
  obtain ⟨φ, h1, h2⟩ := 𝔠.join.exists_letters
  obtain ⟨l, k1, k2, k3, k4⟩ := h1.exists_floor_lists
  exact ⟨⟨φ, h1, h2, l, k1, k2, k3, k4⟩⟩

/-- **Each floor has a component which is not a trivial cylinder**, if `v` and `u` have no trivial cylinders. -/
theorem GermChart.nonempty_curves (𝔠 : GermChart T 𝔉 hv hu M d d') (nv : ∀ y, ¬ v.data.IsTrivialCyl y) (nu : ∀ y, ¬ u.data.IsTrivialCyl y) (i : Bool) : Nonempty ((T.i.X.partLev i).cylPart.surf true).S := by
  have key : ∀ p : T.i.X.Srf.S, p ∈ T.i.X.floorPart.U i → ¬ T.i.X.B.IsTrivialCyl p → Nonempty ((T.i.X.partLev i).cylPart.surf true).S := fun p h1 h2 => by
    obtain ⟨z, rfl⟩ := exists_pval (hU := T.i.X.floorPart.closed i) h1
    obtain ⟨y, -⟩ := exists_pval (hU := (T.i.X.partLev i).cylPart.closed true) ((T.i.X.partLev i).mem_cylPart_true.2 h2)
    exact ⟨y⟩
  cases i
  · obtain ⟨y⟩ := ((Building.isBuilding v).nontrivial 0 (Nat.zero_le _)).nonempty
    exact key _ ((mem_floorPart_iff 𝔠.top _).2.2 (floor_joinLow 𝔠.Φ y)) fun h => not_isTrivialCyl_joinLow hv hu nv M y ((isTrivialCyl_iso 𝔠.Φ _).1 h)
  · obtain ⟨y⟩ := ((Building.isBuilding u).nontrivial 0 (Nat.zero_le _)).nonempty
    exact key _ ((mem_floorPart_iff 𝔠.top _).1.2 (floor_joinUpp 𝔠.Φ y)) fun h => not_isTrivialCyl_joinUpp hv hu nu M y ((isTrivialCyl_iso 𝔠.Φ _).1 h)

/-! ## 2. All choices -/

set_option maxHeartbeats 3200000 in
/-- **All choices at a floor germ before the point near the face**, over the chart at the face `𝔣` and the frames and constants of the necks `𝔫`: the two floors `𝔩`, with the variations of the domain in the chart (`dom`), a stabilization `𝔰` at the centre, the coordinates `yv` of the points `P(w, v₀)`, the words `𝔴`, and the constants of the necks on the two floors `𝔨`, for the orders of the punctures in the words. -/
structure GermData {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} {𝔣 : GermFace 𝔠 hx hF} (𝔫 : GermNeck 𝔠 𝔣.𝒜) [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}] where
  𝔩 : GermFloors 𝔣
  dom : 𝔩.𝒲 = T.i.X.𝓕.domainVar
  𝔰 : GermStab 𝔫
  yv : GlPar T.i.X → (KSrc T.i.X 𝔣.𝒜 𝔠.map) 2
  cen : 𝔣.IsCenCoord yv
  𝔴 : GermWords 𝔠
  𝔨 : GermConsts 𝔩 𝔫 𝔴.nodup 𝔴.all

set_option maxHeartbeats 3200000 in
/-- **These choices exist** for every chart at the face and all constants `𝔫` of the necks. -/
theorem GermNeck.nonempty_germData {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} {𝔣 : GermFace 𝔠 hx hF} (𝔫 : GermNeck 𝔠 𝔣.𝒜) [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}] : Nonempty (GermData 𝔫) := by
  obtain ⟨𝔩, h𝒲⟩ := 𝔣.exists_germFloors_domainVar
  obtain ⟨𝔰⟩ := 𝔫.nonempty_germStab
  obtain ⟨yv, hy⟩ := 𝔣.exists_isCenCoord
  obtain ⟨𝔴⟩ := 𝔠.nonempty_germWords
  obtain ⟨𝔨⟩ := 𝔩.nonempty_germConsts 𝔫 𝔴.nodup 𝔴.all
  exact ⟨⟨𝔩, h𝒲, 𝔰, yv, hy, 𝔴, 𝔨⟩⟩

set_option maxHeartbeats 3200000 in
/-- **All choices exist over every chart `𝔠`**, for the section `∂̄_J`. -/
theorem GermChart.exists_germData (𝔠 : GermChart T 𝔉 hv hu M d d') (hn : 2 ≤ n) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hx : x ∈ a.S.A.X.PObj.smoothSet) [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}] :
    ∃ (𝔣 : GermFace 𝔠 hx hF) (𝔫 : GermNeck 𝔠 𝔣.𝒜), Nonempty (GermData 𝔫) := by
  obtain ⟨𝔣⟩ := 𝔠.nonempty_germFace hn ha hF hx
  obtain ⟨𝔫⟩ := 𝔠.nonempty_germNeck 𝔣.𝒜
  exact ⟨𝔣, 𝔫, 𝔫.nonempty_germData⟩

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["GermData", "nonempty_germData", "exists_germData"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
