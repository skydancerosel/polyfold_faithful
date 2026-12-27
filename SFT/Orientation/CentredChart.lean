import SFT.Orientation.LoopChart
import SFT.Orientation.CentreOr

/-!
# The chart centred at a smooth object

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.2, 9.2, 11.1 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* `isLevel_centre_triv`, `isSmoothCylMap_centre_triv`: the building of a chart which is centred at a smooth object lies on all levels; no condition on the number of its floors and nodes is made.
* **`exists_triv_centre_smooth`**: every smooth object is the centre of a chart with a natural family of domains, with constant areas of the parts near the centre and with parametrizations of the orbits which begin at the given points, and whose building lies on all levels.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.StrongRetr StrongBundle MPolyfold

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

/-- **The building of a chart centred at a smooth object lies on all levels.** -/
theorem isLevel_centre_triv {x : a.S.A.Obj} (T : ChartTriv a x) (hc : (T.pt x).1 = T.i.X.center) (hx : x ∈ a.S.A.X.PObj.smoothSet) (m : ℕ) : (bld T.i.X.hB).IsLevel δ m := by
  have key : ∀ (p : T.i.X.Sp 0) (hp : p ∈ T.i.X.O), p = T.i.X.center → Nonempty (Building.Iso (glued p hp) (bld T.i.X.hB)) := by
    rintro p hp rfl
    obtain ⟨Φ, -⟩ := T.i.X.exists_isoCenter
    exact ⟨Φ.symm⟩
  obtain ⟨g⟩ := key _ (T.pt x).2 hc
  exact g.isLevel_near (T.isLevel_of_smooth T.mem hx m)

/-- The map of the building of a chart centred at a smooth object is smooth and converges on all levels. -/
theorem isSmoothCylMap_centre_triv {x : a.S.A.Obj} (T : ChartTriv a x) (hc : (T.pt x).1 = T.i.X.center) (hx : x ∈ a.S.A.X.PObj.smoothSet) : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u :=
  isSmoothCylMap (isLevel_centre_triv T hc hx)

variable (a) in
/-- **The chart centred at a smooth object** with all conditions on the domains, the areas and the parametrizations of the orbits. -/
theorem exists_triv_centre_smooth {bp : orbits H → Q} (hb : IsBase H bp) {x : a.S.A.Obj} (hx : x ∈ a.S.A.X.PObj.smoothSet) : ∃ T : ChartTriv a x, T.ψ x = T.i.X.centerPt ∧ (T.pt x).1 = T.i.X.center ∧ (∃ ρ, T.i.X.𝓕.IsNat ρ) ∧ T.i.X.AreaNear ∧
    (∀ z P, T.i.X.B.orbit z = some P → T.i.X.L.γ z 0 = bp P) ∧ (∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) ∧ (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u := by
  obtain ⟨T, h1, h2, h3, h4⟩ := exists_triv_loops_at a hb x
  have hc : (T.pt x).1 = T.i.X.center := congrArg (fun q => q.down.1) h1
  exact ⟨T, h1, hc, h2, h3, h4, isLevel_centre_triv T hc hx, isSmoothCylMap_centre_triv T hc hx⟩

end SFT
