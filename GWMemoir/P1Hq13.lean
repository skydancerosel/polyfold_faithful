import GWMemoir.P1Hq12
import GWMemoir.NTBundleG5
import GWMemoir.P1Sol9

/-!
# Stable maps whose `∂̄_J` vanishes on a dense set

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 9: the solutions of
`∂̄_J u = 0`.

A stable map is of class `C¹` off the nodal points and continuous.  So if `∂̄_J u` vanishes on a
dense set, it vanishes off the nodal points, by continuity, and at the nodal points, by the theorem
on removable singularities.  No condition on `∂̄_J u` at the nodal points is needed.

* **`p1hq_dbar_zero_of_dense`**: the statement for one map;
* `p1hq_dense_of_vec`: density from the vanishing on one vector at points of every open set;
* **`p1hq_zero_of_dense`**: the condition `P1hqSol.zero` from the vanishing on dense sets.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-- **`∂̄_J u = 0` for a stable map `u` if `∂̄_J u` vanishes on a dense set.** -/
theorem p1hq_dbar_zero_of_dense {m k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (α : StableMap omS2 m k δ)
    (h : Dense {y | α.dbar jStd y = 0}) : α.dbar jStd = 0 := by
  have hs : ∀ x ∉ α.dom.nodalPts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 α.u x := fun x hx =>
    p1so_contMDiffAt_of_isHlocNear α.dom hk α.continuous
      (α.regular x fun p hp hxp => hx ⟨p, hp, hxp⟩)
  have h0 : ∀ x ∉ α.dom.nodalPts, α.dbar jStd x = 0 := fun x hx =>
    g5_eq_zero_of_mem_closure (g5_continuousAt_formAt_dbar jStd (hs x hx)) (h x)
  have hh := p1so_hol_of_finite α.continuous α.dom.finite_nodalPts
    (fun x hx => (hs x hx).mdifferentiableAt (by simp)) fun x hx => p1so_holo_of_dbar (h0 x hx)
  exact funext fun x => p1so_dbar_of_holo (hh.holo x)

/-- **The zeros of `∂̄_J u` are dense if every nonempty open set contains a point where `∂̄_J u`
vanishes on a nonzero vector**, since `∂̄_J u` is anti-linear at every point. -/
theorem p1hq_dense_of_vec {m k : ℕ} {δ : ℝ} (α : StableMap omS2 m k δ)
    (h : ∀ U : Set α.dom.S, IsOpen U → U.Nonempty → ∃ y ∈ U, ∃ v ≠ 0, α.dbar jStd y v = 0) :
    Dense {y | α.dbar jStd y = 0} := by
  refine dense_iff_inter_open.2 fun U hU hne => ?_
  obtain ⟨y, hy, v, hv, h0⟩ := h U hU hne
  exact ⟨y, hy, nodeFib_form_eq_zero jStd
    (NodalSurface.dbar_mem_antiLinearForms jStd α.dom α.u y) hv h0⟩

/-- **The condition on the zeros of the section of a chart**: it is enough that `∂̄_J u` vanishes on
a dense set at the points where the section does. -/
theorem p1hq_zero_of_dense {ι κ : Type} {Ob : ι → Set (StableMap omS2 3 3 p1zfd)}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)}
    (h : ∀ i x, (A i).g x = 0 → Dense {y | ((A i).toB.ob x).dbar jStd y = 0}) :
    ∀ i x, (A i).g x = 0 → ((A i).toB.ob x).dbar jStd = 0 := fun i x hx =>
  p1hq_dbar_zero_of_dense le_rfl _ (h i x hx)

end GWMemoir
