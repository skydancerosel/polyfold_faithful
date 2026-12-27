import SFT.Orientation.SegmentNear
import SFT.Orientation.RotationFamily
import SFT.Orientation.CentreTwist

/-!
# The maps along a segment, the map at the centre and the rotated map

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §13 and §18.3.

For the maps `u_z` of the curves near the centre `u₀` and the rotations `σ = ρ_{-ϑ(z)}` by the angles at the punctures, the three pairs from `u₀ ∘ σ`, `u₀`, `u_z` satisfy the condition `IsNearMap`, along all segments near the centre.

* `eventually_near_rot`: `Φ(u₀(ρ_θ y))` is uniformly near `Φ(u₀(y))` for small `θ`.
* **`exists_segRotNear`**: the three estimates along the segments.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

/-! ## 1. Small rotations -/

namespace SFT.Orientation

open NodedSurface EndSystem EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} (T : TwistDisks W) [Fintype W.Γ] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **A coefficient changes little under a rotation at the punctures by small angles**, uniformly on the surface. -/
theorem eventually_near_rot (hD : W.D = ∅) {K : X.S → F} (hK : W.IsCoeff K) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ θ : W.Γ → ℝ in 𝓝 0, ∀ y ∉ W.pts, dist (K (T.ρ θ y)) (K y) < ε := by
  filter_upwards [eventually_near_ρ T hD hK (g := fun p : F × F => p.2 - p.1) (continuous_snd.sub continuous_fst) (half_pos hε)] with θ h y hy
  have h1 := h y hy
  rw [sub_self, sub_zero] at h1
  rw [dist_eq_norm]; linarith

end SFT.Orientation

/-! ## 2. The segments near the centre -/

namespace SFT

open Fredholm EndSystem EndSystem.EndBundle Orientation SFT.Glue BuildingDisks NodedSurface ChartData Filler SecCoord Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

/-- **The three estimates.** For every neighbourhood `U` of the centre there is a neighbourhood `V` such that all segments `z_t` between points of `V` stay in `U`, and with `σ_t = ρ_{-ϑ(z_t)}` the pairs `(u₀ ∘ σ_t, u₀)`, `(u₀, u_{z_t})`, `(u₀ ∘ σ_t, u_{z_t})` are near in the sense of `IsNearMap`, for all `t`. -/
theorem exists_segRotNear {U : Set ((KSrc S.T.i.X S.𝒜 S.h) 0)} (hU : U ∈ 𝓝 (kcen S.T.i.X S.𝒜 S.h)) : ∃ V ∈ 𝓝 (kcen S.T.i.X S.𝒜 S.h), ∀ z₀ ∈ V, ∀ z₁ ∈ V, ∀ t, S.seg z₀ z₁ t ∈ U ∧ ∀ y ∉ (endSystem δ S.T.i.X.hB).pts,
    ‖cxFull S.𝒜 (emC S.T.i.X.L (S.T.i.X.B.u y), emC S.T.i.X.L (S.T.i.X.B.u (S.T.i.X.chartTwist.ρ (-S.ang (S.seg z₀ z₁ t)) y))) - 1‖ ≤ 1 / 2 ∧
    ‖cxFull S.𝒜 ((coreW S.C (S.seg z₀ z₁ t) y).2, emC S.T.i.X.L (S.T.i.X.B.u y)) - 1‖ ≤ 1 / 2 ∧
    ‖cxFull S.𝒜 ((coreW S.C (S.seg z₀ z₁ t) y).2, emC S.T.i.X.L (S.T.i.X.B.u (S.T.i.X.chartTwist.ρ (-S.ang (S.seg z₀ z₁ t)) y))) - 1‖ ≤ 1 / 2 := by
  classical
  have hD : (endSystem δ S.T.i.X.hB).D = ∅ := by have := S.node; exact endSystem_D_eq_empty
  obtain ⟨d, hd, h1⟩ := exists_near_cxFull S.𝒜 S.continuous_emC
  have h2 : Tendsto (fun p => -S.ang p) (𝓝 (kcen S.T.i.X S.𝒜 S.h)) (𝓝 0) := by simpa using S.tendsto_ang.neg
  have h3 := h2.eventually (eventually_near_rot S.T.i.X.chartTwist hD (S.h.coeff S.𝒜 contDiff_id) (half_pos hd))
  have h4 := (S.tendsto_pt.eventually self_mem_nhdsWithin).and (S.eventually_uAt.and (S.eventually_near_coreW (half_pos hd)))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 ((show ∀ᶠ p in 𝓝 (kcen S.T.i.X S.𝒜 S.h), p ∈ U from hU).and (h3.and h4))
  refine ⟨ball _ r, ball_mem_nhds _ hr, fun z₀ hz₀ z₁ hz₁ t => ?_⟩
  obtain ⟨k0, k1, k2, k3, k4⟩ := hr' _ ((convex_ball (kcen S.T.i.X S.𝒜 S.h) r).add_smul_sub_mem hz₀ hz₁ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩)
  refine ⟨k0, fun y hy => ?_⟩
  have hm : (coreW S.C (S.seg z₀ z₁ t) y).2 ∈ range (emC S.T.i.X.L) := ⟨_, k3 k2 y hy⟩
  have e1 : dist (emC S.T.i.X.L (S.T.i.X.B.u (S.T.i.X.chartTwist.ρ (-S.ang (S.seg z₀ z₁ t)) y))) (emC S.T.i.X.L (S.T.i.X.B.u y)) < d / 2 := k1 y hy
  have e2 : dist (coreW S.C (S.seg z₀ z₁ t) y).2 (emC S.T.i.X.L (S.T.i.X.B.u y)) < d / 2 := k4 y hy
  refine ⟨h1 _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ (by rw [dist_comm]; linarith), h1 _ hm _ ⟨_, rfl⟩ (by linarith), h1 _ hm _ ⟨_, rfl⟩ ?_⟩
  have := dist_triangle_right (coreW S.C (S.seg z₀ z₁ t) y).2 (emC S.T.i.X.L (S.T.i.X.B.u (S.T.i.X.chartTwist.ρ (-S.ang (S.seg z₀ z₁ t)) y))) (emC S.T.i.X.L (S.T.i.X.B.u y))
  linarith

end CentreSetup

end SFT
