import SFT.Lift.ChartSigns
import SFT.Orientation.PathIndep

/-!
# `readOr` in the chart point of a chart

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Section 6.6.
-/

universe u

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology Filter Module

noncomputable section

namespace Polyfold

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15 EpGroupoid SFT.Orientation TensorProduct

variable {A : SEP.{u}}

/-- `readOr` in the chart point of a chart. -/
theorem readOr_eq_toChartOr {f : A.Obj → A.W} (hf : A.B.IsScFredholmSection f) {y : A.X.PObj.Level 1} (hys : A.X.PObj.levelVal 1 y ∈ A.X.PObj.smoothSet) (c : StrongBundleChart A.X.PObj A.P) (hc : A.B.IsChart c) (hy : A.X.PObj.levelVal 1 y ∈ c.φ.source)
    (o : Orx f hf (A.X.PObj.levelVal 1 y) hys) {S : ↥(chartPtOf c hc hy hys).T →L[ℝ] ↥(chartPtOf c hc hy hys).K} (hS : S ∈ (chartPtOf c hc hy hys).linSet f) : readOr hf hys o hS = ptOrient hf (chartPtOf c hc hy hys) (toChartOr hf hys c hc hy o) hS := rfl

end SBLocalization

end Polyfold
