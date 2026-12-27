import SFT.Orientation.CentreEmbedding
import SFT.Orientation.VariationsFree
import SFT.Orientation.BreakConstraints

/-!
# The two isomorphisms of a glued surface to a chart at the glued building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15, §18.3.

`X'` is a chart, `p₀'` a point of it, and the building at `p₀'` is isomorphic to the centre `y` of another chart. The constraints and the variations at `y` are compared with those of `X'` at the points `glPoint z`, which are defined with the isomorphism `glIso` of a `Perturbation.Change`; the operators are compared by an isomorphism `e` of the glued surface to the surface of `y` (`exists_isoTo`).

* **`CentreSetup.isoTo_glPoint`**: `e [z] = glPoint z` for all points `z` of `X'`; so both use the same points of `y`.
* `CentreSetup.exists_isoTo_glPoint`, **`CentreSetup.exists_gluedMaps_isoTo_glPoint`**: the isomorphism `e` with this property, for the building at `p₀'` and for a member of the family of glued maps of the chart.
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

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀)
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)

/-- **The points `glPoint z` are the images of the points `[z]`** under every isomorphism `e` with `e [z] = x ↔ Φ₀ [x] = [z]`. -/
theorem CentreSetup.isoTo_glPoint {Z : Type*} {e : Z → S.T.i.X.Srf.S} {q : (NodedSurface.sigma X'.Y).S → Z} (h : ∀ (x : S.T.i.X.Srf.S) (z : (NodedSurface.sigma X'.Y).S), e (q z) = x ↔ Φ₀.φ.φ (ChartData.pr S.T.i.X.center x) = ChartData.pr p₀' z)
    (z : (NodedSurface.sigma X'.Y).S) : e (q z) = S.glPoint C z := (h _ z).2 (C.start_glIso S.T.i.X.nodalPts_eq_empty (S.glIso_glPoint C z))

/-- **The isomorphism of the glued surface at `p₀'`** to the surface of `y`, with its points. -/
theorem CentreSetup.exists_isoTo_glPoint : ∃ e r, (chartMap hp').IsoTo S.T.i.X e r ∧ ∀ z : (NodedSurface.sigma X'.Y).S, e.φ (MultiDisks.proj X'.𝓕.𝔅.𝒟 (chartMap hp').1.1.1 (chartMap hp').1.2 z) = S.glPoint C z := by
  obtain ⟨e, r, h1, h2⟩ := SFT.Orientation.exists_isoTo Φ₀ S.top_eq
  exact ⟨e, r, h1, fun z => S.isoTo_glPoint C h2 z⟩

/-- **The same for a member of the family of glued maps of the chart `X'`.** -/
theorem CentreSetup.exists_gluedMaps_isoTo_glPoint {hk : ∀ c, (X'.𝓕.𝔅.𝒟 c).AgreesOn (X'.Y c).j} {κ : Type} (𝒢 : GluedMaps hk κ) {t : κ} (h1 : 𝒢.mapOn t = chartMap hp') :
    ∃ e r, (𝒢.mapOn t).IsoTo S.T.i.X e r ∧ ∀ z : (NodedSurface.sigma X'.Y).S, e.φ (𝒢.pr t z) = S.glPoint C z := by
  obtain ⟨e, r, h2, h3⟩ := 𝒢.exists_isoTo h1 Φ₀ S.top_eq
  exact ⟨e, r, h2, fun z => S.isoTo_glPoint C h3 z⟩

end SFT
