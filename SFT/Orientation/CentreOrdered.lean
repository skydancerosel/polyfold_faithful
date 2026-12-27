import SFT.Orientation.CentreDeco
import SFT.Orientation.DecoFree

/-!
# The orientation `o (x, d)` for ordered decorations

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11.1 and Section 15.1.

* **`centreOrx_ordered`**: let `x` be a smooth object whose building has one floor and no nodes, no bad free orbits, and no two odd punctures of one sign over orbits which are not separated by the relation `r`. Then `o (x, d) = o (x, d')` for all decorations `d`, `d'` at `x`
  which are ordered for `r`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet}
  {hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} {hsec : a.S.A.B.HasScPlusSectionsThrough}

/-- **`o (x, d)` does not depend on the ordered decoration `d`**, if there are no bad free orbits at `x` and no two odd punctures of one sign over orbits which `r` does not separate. -/
theorem centreOrx_ordered (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hp : ((modelTriv a x).bld x).IsSmoothFloor) {r : orbits H → orbits H → Prop} (hV : IsSignFree 𝔉.orbPar r ((modelTriv a x).bld x)) {d d' : ModelDeco a bp x} (h : d.IsOrdered r) (h' : d'.IsOrdered r) :
    centreOrx hd hF hsec hx hn hb hp d = centreOrx hd hF hsec hx hn hb hp d' := by
  have o1 := (ModelDeco.isOrdered_inTriv_iff (T := modelTriv a x) (hx := (modelTriv a x).mem)).2 h
  have o2 := (ModelDeco.isOrdered_inTriv_iff (T := modelTriv a x) (hx := (modelTriv a x).mem)).2 h'
  obtain ⟨e, he⟩ := (ModelDeco.inTriv (modelTriv a x) (modelTriv a x).mem d).exists_rep
  obtain ⟨e', he'⟩ := (ModelDeco.inTriv (modelTriv a x) (modelTriv a x).mem d').exists_rep
  rw [← he, NumDeco.isOrdered_cls_iff] at o1
  rw [← he', NumDeco.isOrdered_cls_iff] at o2
  obtain ⟨j, hj⟩ := exists_rayTurn le_rfl (δ.δ 0).pos (δ.δ 0).lt e e'
  have h1 := centreOrx_turn (hd := hd) (hF := hF) (hsec := hsec) (hx := hx) hn hb hp (modelTriv a x) (modelTriv a x).mem he.symm he'.symm hj
  rw [show decoSign 𝔉.orbPar ((modelTriv a x).bld x) j e.toDeco.ends e'.toDeco.ends = 0 from decoSign_eq_zero hV o1 o2 j] at h1
  exact h1.eq.symm

end SFT
