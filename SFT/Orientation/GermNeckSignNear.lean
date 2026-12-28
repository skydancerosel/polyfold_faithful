import SFT.Orientation.GermNeckInput
import SFT.Orientation.GermDataFamily
import SFT.Orientation.GermNeckSign
import SFT.Orientation.KernelTerm

/-!
# The sign of the necks at the points near a joined building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* **`GermData.eventually_neckSign`**: for the data `𝔇` and the family `𝔪` of glued maps at a joined building, `GermPoint.NeckSign` holds at all points over the glued maps with small parameters. The exponent is that of the sign of the joined building, `Building.IsFaceExp`. This is `GermConsts.eventually_neckInput` for the choices of `𝔇` and `𝔪`.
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
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.X.PObj.Level 1} {T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)} {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F}


variable {𝔣 : GermFace 𝔠 hx hF} [DecidableEq (Pr T.i.X.B)] {hX : a.S.A.X.PObj.IsTame} {hft : a.S.A.B.IsScFredholmSectionTame a.F} {hsec : a.S.A.B.HasScPlusSectionsThrough}
  {A₀ B₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] {𝒮 : Stab ((KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0) A₀ B₀} {h𝒮 : 𝒮.Good 𝔣.L}
  {N : Set a.S.A.Obj} {𝔫 : GermNeck 𝔠 𝔣.𝒜}
  [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}]

set_option maxHeartbeats 3200000 in
-- the statement contains the spaces of sections and forms at the building, at the glued surface and at the chart centred at it
/-- **The sign of the necks at all points near the building**, for every stabilization `𝒮` of the operator at the centre, every set `N` in which the points lie, and all points `𝔭` over the glued map of a small parameter `k`. -/
theorem GermData.eventually_neckSign (𝔇 : GermData 𝔫) (𝔪 : GermFamily 𝔫) :
    ∀ᶠ k in comap 𝔪.w (𝓝 0), ∀ 𝔭 : GermPoint 𝔣 hX hft hsec 𝒮 h𝒮 𝔪.w 𝔪.𝒢 𝔇.yv N k, 𝔭.NeckSign 𝔇.𝔩 𝔇.𝔨 (Building.IsFaceExp M d d' (bld T.i.X.hB) 𝔇.𝔴.φ 𝔉.orbPar) := by
  have h := 𝔇.𝔨.eventually_neckInput (hX := hX) (hft := hft) (hsec := hsec) (h𝒮 := h𝒮) (N := N) 𝔇.𝔰 𝔪.toGermGlued 𝔪.read 𝔇.cen 𝔇.𝔴.letters 𝔇.𝔴.free 𝔇.𝔴.upp 𝔇.𝔴.low
  refine h.mono fun k hk 𝔭 => ?_
  unfold GermPoint.NeckSign
  kernel_app hk 𝔭

end SFT

/-! The statement is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/
run_cmd
  for n in ["eventually_neckSign"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
