import SFT.Building.Decoration
import SFT.Building.SurfaceClasses

/-!
# Local changes of maps: the classes, directional limits, shifts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Lectures 3.1 to 3.3: the conditions on a stable building are
local, and those on the `ℝ`-component are invariant under shifts.

* `IsClassNear.congr_near`, `IsHlocNear.congr_near`, `IsDirLimit.congr_near`: maps which agree near the point, for a directional
  limit near the point and off it.
* `IsClassNear.add_const`, `IsHlocNear.add_const`: shifts of functions.
* `NodedSurface.HasEnd.congr_shift`: the condition at a puncture for `(a + c, u)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

local notation "β" => Real.smoothTransition

noncomputable section

namespace SFT

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {R : Type} [TopologicalSpace R] [ChartedSpace F R]
  {X : NodedSurface} {k : ℕ} {δ : ℝ} {x : X.S}

/-- For a neighbourhood `U` of `x` the points `σ(s, t)` lie in `U` for large `s`. -/
theorem NodedSurface.IsHolChart.exists_polar_mem_nhds {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {U : Set X.S}
    (hU : U ∈ 𝓝 x) : ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → X.polar φ p ∈ U := by
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem (nhdsWithin_le_nhds hU)
  exact ⟨s, fun p hp => (hs p hp).2⟩

theorem NodedSurface.IsClassNear.congr_near {u u' : X.S → R} (hδ : 0 ≤ δ) (h : X.IsClassNear (F := F) k δ u x)
    (he : ∀ᶠ y in 𝓝 x, u' y = u y) : X.IsClassNear (F := F) k δ u' x := by
  obtain ⟨φ, s₀, ⟨hφ, hs₀⟩, h1, h2⟩ := h
  obtain ⟨s₁, hs₁⟩ := hφ.exists_polar_mem_nhds he
  have hx : u' x = u x := he.self_of_nhds
  set s := max (s₀ + 1) s₁
  have hs : s₀ ≤ s := by linarith [le_max_left (s₀ + 1) s₁]
  refine ⟨φ, s, ⟨hφ, fun p hp => hs₀ p (hs.trans hp)⟩, fun p hp => ?_, fun ℓ => ?_⟩
  · rw [hx, show u' _ = u _ from hs₁ p ((le_max_right _ _).trans hp)]
    exact h1 p (hs.trans hp)
  · refine (congrArg (MemH k δ) (funext fun p => ?_)).mp (memH_cut hδ (h2 ℓ) s)
    refine (p1wi_beta_mul (le_max_left _ _) _).trans ?_
    by_cases hp : p.1 ≤ s
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
    · rw [hx, show u' _ = u _ from hs₁ p ((le_max_right _ _).trans (not_le.1 hp).le)]

theorem NodedSurface.IsClassNear.add_const {f : X.S → F} (h : X.IsClassNear (F := F) k δ f x) (c : F) :
    X.IsClassNear (F := F) k δ (fun y => f y + c) x := by
  obtain ⟨φ, s₀, h0, h1, h2⟩ := h
  refine ⟨φ, s₀, h0, fun p hp => by simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, mem_univ], fun ℓ => ?_⟩
  refine (congrArg (MemH k δ) (funext fun p => ?_)).mp (h2 ℓ)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, add_sub_add_right_eq_sub]

theorem NodedSurface.IsHlocNear.congr_near {u u' : X.S → R} (hu : ∀ᶠ y in 𝓝 x, ContinuousAt u y)
    (h : X.IsHlocNear (F := F) k u x) (he : ∀ᶠ y in 𝓝 x, u' y = u y) : X.IsHlocNear (F := F) k u' x := by
  have hu' : ∀ᶠ y in 𝓝 x, ContinuousAt u' y := by
    filter_upwards [hu, eventually_eventually_nhds.2 he] with y h1 h2
    exact h1.congr (EventuallyEq.symm h2)
  rw [NodedSurface.isHlocNear_iff hu']
  have h1 := (NodedSurface.isHlocNear_iff hu).1 h
  refine SobInvAt.congr h1 ?_
  have hc : ContinuousAt (extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x x) := continuousAt_extChartAt_symm x
  have h2 : ∀ᶠ y in 𝓝 ((extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x x)), u' y = u y := by
    rw [(extChartAt 𝓘(ℝ, E2) x).left_inv (mem_extChartAt_source x)]; exact he
  filter_upwards [hc.eventually h2] with y hy
  simp only [comp_apply, hy, he.self_of_nhds]

theorem NodedSurface.IsHlocNear.add_const {f : X.S → F} (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (h : X.IsHlocNear (F := F) k f x) (c : F) : X.IsHlocNear (F := F) k (fun y => f y + c) x := by
  refine (NodedSurface.isHlocNear_iff_model (hf.mono fun y hy => ContinuousAt.add hy continuousAt_const)).2 ?_
  have h1 := (NodedSurface.isHlocNear_iff_model hf).1 h
  exact (SobInvAt.add h1 (sobInvAt_const _ c _)).congr (Eventually.of_forall fun y => rfl)

theorem NodedSurface.IsDirLimit.congr_near {R : Type} [TopologicalSpace R] {u u' : X.S → R} {v : E2} {q : R}
    (h : X.IsDirLimit u x v q) (he : ∀ᶠ y in 𝓝[≠] x, u' y = u y) : X.IsDirLimit u' x v q := by
  obtain ⟨φ, hφ, hv, h1⟩ := h
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem he
  refine ⟨φ, hφ, hv, h1.congr' ?_⟩
  filter_upwards [eventually_ge_atTop s] with r hr
  exact (hs (r, 0) hr).2.symm

/-- The condition at a puncture for a map which near the puncture is `(a + c, u)`. -/
theorem NodedSurface.HasEnd.congr_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q]
    [ChartedSpace E Q] {ε : ℝ} {P : PeriodicOrbit E Q} {a a' : X.S → ℝ} {u u' : X.S → Q} (hδ : 0 ≤ δ)
    (h : X.HasEnd k δ ε P a u x) (c : ℝ) (ha : ∀ᶠ y in 𝓝[≠] x, a' y = a y + c) (hu : ∀ᶠ y in 𝓝[≠] x, u' y = u y) :
    X.HasEnd k δ ε P a' u' x :=
  (h.add_const c).congr hδ ha hu

end SFT
