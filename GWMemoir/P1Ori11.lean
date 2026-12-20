import GWMemoir.P1Ori10
import GWMemoir.P1NSmTo1

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: glued objects of a ghost-bubble chart off the
smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 and
Lemma 3.17 (pp. 70–74), for Theorem 1.12 (p. 9).

An object of a ghost-bubble chart `N_s` at `x = (a, η)` is isomorphic to an object
`Ψ_sm(p, ξ)` of the smooth chart only if `a ≠ 0` and `p` is the triple of values at the marked
points (`GWMemoir.p1nst_iso_iff`).  At `η = 0` the two marked points of the ghost carry the same
value `c₂` (the ghost map of the centre is constant), so for no `a` is the object at `(a, 0)`
isomorphic to an object of the smooth chart: the glued points of a nodal chart need not lie in
the overlap with `Ψ_sm`.

## Main results

* `p1oria_ghostEv_eq`: at `η = 0` the values at the two marked points of the ghost agree;
* **`p1oria_centre_isEmpty`**: no isomorphism from the object at `(a, 0)` to an object of the
  smooth chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

section Obj

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}

variable (hA δ h0 hmono hD) in
/-- **At `η = 0` the two marked points of the ghost carry the same value.** -/
theorem p1oria_ghostEv_eq (s : Fin 3) (c : p1Conf3) :
    p1nfEv hA δ h0 hmono hD s c 0 (p1NGhost s 0) =
      p1nfEv hA δ h0 hmono hD s c 0 (p1NGhost s 1) := by
  rw [p1nfEv_ghost0, p1nfEv_ghost1, p1NEta_zero, p1NMap0_zero, p1NCentreU_inr, p1NCentreU_inr]

/-- **The object of `N_s` at `(a, 0)` is isomorphic to no object of the smooth chart**: an
isomorphism would carry the two equal values at the marked points of the ghost to two distinct
points `pᵢ` of `p ∈ Conf₃`. -/
theorem p1oria_centre_isEmpty (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r)
    (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (hx : x.1.2 = 0) (p : p1Conf3)
    (ξ : (p1H0 hAs δs h0s hmonos) 0) (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos) :
    IsEmpty ((p1nfObj s h x).Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ (δ 0))) := by
  refine ⟨fun f => p1NGhost_ne s (p1Pt_injective p ?_)⟩
  rw [p1nst_iso_ev s h x p ξ hξ f, p1nst_iso_ev s h x p ξ hξ f, hx]
  exact p1oria_ghostEv_eq hA δ h0 hmono hD s c

end Obj

end GWMemoir
