import SFT.Invariance.FacePathTangent
import SFT.Invariance.FibreColumns

/-!
# An inward vector at a building with one interface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Section 9.3.

* **`FaceSetup.exists_inwardVec`**: at an object of the chart with `r = 0` there is an inward tangent vector with `ṙ = 1` at every interface.
* **`FaceSetup.exists_inward`**: at a building with two floors there is an inward vector on which the linear form `-r` is negative.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold Linearization15
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {ι : Type} [Fintype ι]

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] (F : FaceSetup a x 𝒥)

/-- **An inward vector with `ṙ = 1`**, at an object of the chart with `r = 0`. -/
theorem exists_inwardVec {x' : a.S.A.X.PObj.Level 1} (hV : a.S.A.X.PObj.levelVal 1 x' ∈ F.T.V) (hr : F.rOp 0 (F.T.chart.φ (a.S.A.X.PObj.levelVal 1 x')) = 0) (hys : a.S.A.X.PObj.levelVal 1 x' ∈ a.S.A.X.PObj.smoothSet) :
    ∃ α : a.S.A.X.PObj.tangentFiber x', a.S.A.X.PObj.IsInwardVec (a.S.A.X.PObj.levelVal 1 x') α.1 ∧ F.rOp 0 (chartVec F.T.chart.isChart α.1) = fun _ => (1 : ℝ) := by
  obtain ⟨v, hv⟩ := ChartTriv.exists_rCoord_eq (T := F.T) hV hys fun _ => (1 : ℝ)
  obtain ⟨α, hα⟩ := exists_chartVec_eq (F.T.centrePt hV hys) rfl v
  have h2 : F.rOp 0 (chartVec F.T.chart.isChart α.1) = fun _ => (1 : ℝ) := (congrArg (F.rOp 0) hα).trans hv
  refine ⟨α, ?_, h2⟩
  have hs : a.S.A.X.PObj.levelVal 1 x' ∈ F.T.chart.φ.source := F.T.chart_source.symm.subset hV
  obtain ⟨n, W, T, hT⟩ := F.T.chart.φ.model.isPartialQuadrant
  let c : a.S.A.X.PObj.PresentedChart (a.S.A.X.PObj.levelVal 1 x') := ⟨F.T.chart.φ, F.T.chart.isChart, hs, n, W, T, hT⟩
  refine (isInwardVec_iff c (congrArg _ α.2)).2 fun i hi => ?_
  have h3 : F.T.chart.φ (a.S.A.X.PObj.levelVal 1 x') + chartVec F.T.chart.isChart α.1 ∈ F.T.chart.φ.model.C := fun m => by
    have h4 : F.rOp 0 (F.T.chart.φ (a.S.A.X.PObj.levelVal 1 x') + chartVec F.T.chart.isChart α.1) = fun _ => (1 : ℝ) := (map_add (F.rOp 0) _ _).trans (by rw [hr, h2, zero_add])
    exact zero_le_one.trans (congrFun h4 m).ge
  rw [hT] at h3
  have h6 : (T 0 (F.T.chart.φ (a.S.A.X.PObj.levelVal 1 x') + chartVec F.T.chart.isChart α.1)).1 i = (T 0 (F.T.chart.φ (a.S.A.X.PObj.levelVal 1 x'))).1 i + (T 0 (chartVec F.T.chart.isChart α.1)).1 i := by rw [map_add]; rfl
  have h7 : (T 0 (F.T.chart.φ (a.S.A.X.PObj.levelVal 1 x'))).1 i = 0 := hi
  rw [h7, zero_add] at h6
  exact (h3 i).trans h6.le

include F in
/-- The object at the centre is smooth. -/
theorem mem_smoothSet : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet := by
  refine (a.S.A.X.PObj.mem_smoothSet_iff F.T.chart.isChart (F.T.chart_source.symm.subset F.t.mem)).2 ?_
  have h : F.T.chart.φ (a.S.A.X.PObj.levelVal 1 x) = F.X.center := F.chart_center
  rw [h]
  exact F.X.center_smooth F.smooth_center

/-- **At a building with two floors there is an inward vector on which `-r` is negative.** -/
theorem exists_inward (h1 : F.B.top = 1) : ∃ α : a.S.A.X.PObj.tangentFiber x, a.S.A.X.PObj.IsInwardVec (a.S.A.X.PObj.levelVal 1 x) α.1 ∧ F.outL (chartVec F.T.chart.isChart α.1) < 0 := by
  obtain ⟨α, hα, h2⟩ := F.exists_inwardVec F.t.mem ((congrArg (F.rOp 0) F.chart_center).trans (funext fun m => center_r (X := F.X) m)) F.mem_smoothSet
  refine ⟨α, hα, ?_⟩
  have h3 : sumL F.B.top (fun _ => (1 : ℝ)) = 1 := by rw [sumL_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, h1, one_smul]
  have h4 : F.outL (chartVec F.T.chart.isChart α.1) = -1 := (F.outL_apply _).trans (congrArg Neg.neg ((congrArg (sumL F.B.top) h2).trans h3))
  rw [h4]
  exact neg_one_lt_zero

end FaceSetup

end SFT
