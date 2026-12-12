import GWMemoir.P1NCUFill
import GWMemoir.P1NCZGlue

/-!
# Props 4.7, 4.23 and the index for the filled section at a ghost bubble

For gluing data whose disc-to-neck transition maps are supported in `s ≤ s₀ + 1`
(`P1NCZDdNear`), the hypothesis `P1NCYNeckFree` holds (`p1ncz_neckFree`), so the filled
section of the chart at a ghost bubble satisfies `P1NCFCore` with index `6` on
`{|a| < a₀} × {‖x‖ < p1ncuRad}` (`p1ncuz_core`).  Such gluing data exist
(`p1ncz_exists_ddNear`), which gives `p1ncuz_exists`.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Core

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (G : GlueDataN A) (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0)
  (hs0 : ∀ j, 1 ≤ A.s0 j)

/-- **Props 4.7, 4.23, 4.25 and index `6`** for the filled section at a smooth point `e`,
for gluing data with `P1NCZDdNear`. -/
theorem p1ncuz_core (hK : P1NCZDdNear G)
    {e : (secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG) 0}
    (he : e ∈ (secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG).smooth) :
    P1NCFCore (p1ncgDom hA δ h0 hmono hD hG
        {x : (p1NEuSc hA δ h0 hmono hD) 0 | ‖x‖ < p1ncuRad hA δ h0 hmono hD G hG hδ hδ0 hs0})
      (p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 e) 6 :=
  p1ncu_core hA δ h0 hmono hD G hG hδ hδ0 hs0 he
    (p1ncz_neckFree hA δ h0 hmono G hG hδ hδ0 hK)

/-- Gluing data with `P1NCZDdNear` exist, and for them the filled section satisfies
`P1NCFCore` with index `6` at every smooth point. -/
theorem p1ncuz_exists :
    ∃ G : GlueDataN A, P1NCZDdNear G ∧
      ∀ {e : (secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG) 0},
        e ∈ (secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG).smooth →
        P1NCFCore (p1ncgDom hA δ h0 hmono hD hG
            {x : (p1NEuSc hA δ h0 hmono hD) 0 | ‖x‖ < p1ncuRad hA δ h0 hmono hD G hG hδ hδ0 hs0})
          (p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 e) 6 := by
  obtain ⟨G, hK⟩ := p1ncz_exists_ddNear hG twoSpheres_chartsOnto
  exact ⟨G, hK, fun he => p1ncuz_core hA δ h0 hmono hD G hG hδ hδ0 hs0 hK he⟩

end Core

end GWMemoir
