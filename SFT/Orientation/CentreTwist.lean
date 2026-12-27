import SFT.Orientation.TwistStructure
import SFT.Orientation.StructureMap
import SFT.Building.BundleTransitionPunctures
import SFT.Building.FilledFredholmCentre
import SFT.Orientation.CentreOr

/-!
# Rotations at the punctures of the surface of a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §14.4 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

`X` is a chart of the space of buildings whose centre has no nodal points, `j(v)` the family of complex structures on the surface `S` of the centre, `ρ_ϑ` the diffeomorphisms of `S` which rotate the disc at each puncture `x` by the angle `ϑ_x`.

* `ChartData.chartTwist`: the discs at the punctures of a chart.
* `ChartData.twistJ`: the structures `ρ_ϑ^* j(v)`, with the parameter `(v, ϑ)`.
* **`ChartData.exists_twistJ`**: for `(v, ϑ)` in a ball around `0` these structures are smooth in `(v, ϑ)`, equal to `j` on one neighbourhood of the punctures, and the maps `½ (1 - j ρ_ϑ^* j(v))` are injective. These are the hypotheses of `isOrn_mapOr_withJ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem ChartData SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

attribute [local instance] ChartData.decEnds ChartData.finEnds

variable (X : ChartData δ)

/-- **The discs at the punctures.** -/
def chartTwist : TwistDisks (endSystem δ X.hB) where
  φ x := X.𝓕.𝔅.chart x.1
  disk x := X.𝓕.𝔅.isDisk X.hB (Or.inl x.2)
  disj x x' y h1 h2 h3 h4 := by
    by_contra hne
    refine Set.disjoint_left.1 (X.𝓕.𝔅.disjoint_disc (z := x.1) (z' := x'.1) (Or.inl x.2) (Or.inl x'.2) fun e => hne (Subtype.ext e)) ⟨_, mem_closedBall_zero_iff.2 h2.le, (X.𝓕.𝔅.chart x.1).left_inv h1⟩ ⟨_, mem_closedBall_zero_iff.2 h4.le, (X.𝓕.𝔅.chart x'.1).left_inv h3⟩

/-- **The structures `ρ_ϑ^* j(v)`.** -/
def twistJ (w : X.VS × ((endSystem δ X.hB).Γ → ℝ)) : AlmostComplexStructure E2 X.Srf.S := X.chartTwist.rotJ (X.strJ w.1) w.2

variable {X}

/-- The structures `j(v)` are equal to `j` on one neighbourhood of the punctures. -/
theorem exists_strJ_eq (hn : X.Srf.nodalPts = ∅) : ∃ N : Set X.Srf.S, IsOpen N ∧ (endSystem δ X.hB).pts ⊆ N ∧ ∀ x ∈ X.O, ∀ y ∈ N, (X.strJ x.2).J y = X.Srf.j.J y := by
  refine ⟨⋃ z ∈ (endSystem δ X.hB).pts, (X.𝓕.𝔅.chart z).source ∩ X.𝓕.𝔅.chart z ⁻¹' ball 0 1, isOpen_biUnion fun z _ => (X.𝓕.𝔅.chart z).isOpen_inter_preimage isOpen_ball, fun z hz => mem_biUnion hz ?_, fun x hx y hy => ?_⟩
  · have h := chart_hol (𝔅 := X.𝓕.𝔅) z
    exact ⟨h.1, by rw [mem_preimage, h.2.1]; exact mem_ball_self one_pos⟩
  · obtain ⟨z, hz, h1, h2⟩ := mem_iUnion₂.1 hy
    have h3 := strJ_free (X := X) hz (by rw [hn]; exact notMem_empty _) hx (mem_ball_zero_iff.1 h2).le
    rwa [(X.𝓕.𝔅.chart z).left_inv h1] at h3

theorem twistJ_zero (y : X.Srf.S) : (X.twistJ 0).J y = X.Srf.j.J y :=
  (X.chartTwist.rotJ_zero (X.strJ 0) y).trans (Filler.strJ_zero y)

/-- **The family `ρ_ϑ^* j(v)` near `(v, ϑ) = 0`.** -/
theorem exists_twistJ (D : X.FormData) (hn : X.Srf.nodalPts = ∅) : ∃ N : Set X.Srf.S, IsOpen N ∧ (endSystem δ X.hB).pts ⊆ N ∧ ∃ r > 0, ∀ w ∈ ball (0 : X.VS × ((endSystem δ X.hB).Γ → ℝ)) r,
    SmoothJ X.twistJ w ∧ (∀ y ∈ N, (X.twistJ w).J y = X.Srf.j.J y) ∧ ∀ y, Injective (shiftJ X.Srf.j (X.twistJ w) y) := by
  obtain ⟨N₀, h1, h2, h3⟩ := exists_strJ_eq hn
  obtain ⟨N, h4, h5, -, h6⟩ := X.chartTwist.exists_rotJ_eq h1 h2
  have hc : X.center.2 = 0 := rfl
  have t : Tendsto (fun w : X.VS × ((endSystem δ X.hB).Γ → ℝ) => w.1) (𝓝 0) (𝓝 X.center.2) := by rw [hc]; exact continuous_fst.tendsto _
  have k1 : ∀ᶠ w : X.VS × ((endSystem δ X.hB).Γ → ℝ) in 𝓝 0, SmoothJ X.twistJ w := by
    filter_upwards [t.eventually (eventually_strJ D X.center_mem)] with w hw using X.chartTwist.smoothJ_rotJ hw.1 w.2
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (k1.and ((t.eventually (eventually_mem_O X.center_mem)).and (eventually_injective_shiftJ k1 twistJ_zero)))
  exact ⟨N, h4, h5, r, hr, fun w hw => ⟨(h w hw).1, h6 _ (h3 _ (h w hw).2.1) _, (h w hw).2.2⟩⟩

end ChartData

end SFT
