import SFT.Orientation.NearbyMap
import SFT.Orientation.NearPath
import SFT.Orientation.CentreNear

/-!
# The maps and the phases along a segment near the centre of a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6.

The operators at the points of a segment `z_t` near the centre are compared with the operator at the centre by the rotations at the punctures by the changes `ϑ(z_t)` of the phases, and by the complex linear parts of the projections
between the fibres along `u_{z_t}` and `u₀`. This file proves the smallness which both need.

* `exists_near_cxFull`: the completed projections `N(Φ q, Φ q')` have distance `≤ ½` from `1`, if `Φ q` and `Φ q'` are near.
* **`CentreSetup.eventually_near_coreW`**: near the centre the maps `Φ ∘ u_p` are uniformly near `Φ ∘ u₀`.
* `CentreSetup.ang`, `ang_seg`, `tendsto_ang`: the changes of the phases are affine along a segment, up to the reparametrization, and tend to `0` at the centre.
* **`CentreSetup.exists_segNear`**: for every segment in a neighbourhood of the centre the angles are smooth in `t` and small, and the maps are near `u₀`, for all `t ∈ ℝ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

/-! ## 1. Near points of the target -/

namespace SFT.Orientation

open NodedSurface EndSystem EndSystem.EndBundle
open SFT.Fredholm (Ambient)

section Target
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)

/-- On the compact image of `Φ` the completed maps of near points are near `1`. -/
theorem exists_near_cxFull [CompactSpace Q] (hΦ : Continuous Φ) : ∃ d > 0, ∀ x ∈ range Φ, ∀ y ∈ range Φ, dist x y < d → ‖cxFull 𝒜 (x, y) - 1‖ ≤ 1 / 2 := by
  have hK : IsCompact (range Φ) := isCompact_range hΦ
  obtain ⟨d, hd, h1⟩ := Metric.uniformContinuousOn_iff.1 ((hK.prod hK).uniformContinuousOn_of_continuous (contDiff_cxFull 𝒜).continuous.continuousOn) (1 / 2) (by norm_num)
  refine ⟨d, hd, fun x hx y hy hxy => ?_⟩
  have h2 := h1 (x, y) ⟨hx, hy⟩ (y, y) ⟨hy, hy⟩ (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hxy)
  obtain ⟨q, rfl⟩ := hy
  rw [cxFull_self, dist_eq_norm] at h2
  exact h2.le

end Target

end SFT.Orientation

/-! ## 2. The maps near the centre -/

namespace SFT

open Fredholm EndSystem EndSystem.EndBundle Orientation SFT.Glue BuildingDisks NodedSurface ChartData Filler SecCoord Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

theorem continuous_emC : Continuous (emC S.T.i.X.L) := (crdN S.T.i.X.N).continuous.comp S.T.i.X.L.smooth.continuous

/-- The section of a point tends to the section `0` at the centre. -/
theorem tendsto_ξL : Tendsto S.ξL (𝓝 (kcen S.T.i.X S.𝒜 S.h)) (𝓝 (SecSp.cen S.𝒜 S.h S.T.i.X.v₀)) := by
  have h1 : Continuous fun p : (KSrc S.T.i.X S.𝒜 S.h) 0 => kerIncl S.T.i.X S.𝒜 S.h 0 p.1.2.2 := (kerIncl S.T.i.X S.𝒜 S.h 0).continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have h3 : S.ξL (kcen S.T.i.X S.𝒜 S.h) = SecSp.cen S.𝒜 S.h S.T.i.X.v₀ := congrArg (fun p : (PSrc S.T.i.X S.𝒜 S.h) 0 => p.1.2.2) (inclK_kcen S.C)
  exact h3 ▸ h1.tendsto (kcen S.T.i.X S.𝒜 S.h)

/-- **The maps of the points near the centre are uniformly near `Φ ∘ u₀`.** -/
theorem eventually_near_coreW {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p in 𝓝 (kcen S.T.i.X S.𝒜 S.h), ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, dist (coreW S.C p y).2 (emC S.T.i.X.L (S.T.i.X.B.u y)) < ε := by
  have hK : IsCompact (range S.C.S.χ ×ˢ (range (emC S.T.i.X.L) ×ˢ closedBall (0 : Fin S.T.i.X.N → ℝ) 1)) := (isCompact_range S.C.S.smooth_χ.continuous).prod ((isCompact_range S.continuous_emC).prod (isCompact_closedBall _ _))
  obtain ⟨d, hd, h1⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous S.C.S.F.smooth.continuous.continuousOn) ε hε
  filter_upwards [S.tendsto_ξL.eventually (S.C.M.eventually_sum (lt_min hd one_pos))] with p hp y hy
  have hy' : y ∉ S.T.i.X.B.punct := fun h => hy ((mem_pts_iff S.T.i.X.hB).2 (Or.inl h))
  have h2 := hp.2 y hy'
  rw [S.coreW_snd]
  have h3 : ‖S.C.D.lam S.𝒜 (emC S.T.i.X.L (S.T.i.X.B.u y)) (S.C.D.D (SecSp.par (S.ξL p)) y) + (SecSp.val (S.ξL p) y).2‖ < min d 1 := h2
  have h4 := h1 (S.C.S.χ y, emC S.T.i.X.L (S.T.i.X.B.u y), _) ⟨⟨y, rfl⟩, ⟨_, rfl⟩, mem_closedBall_zero_iff.2 (h3.trans_le (min_le_right _ _)).le⟩ (S.C.S.χ y, emC S.T.i.X.L (S.T.i.X.B.u y), 0) ⟨⟨y, rfl⟩, ⟨_, rfl⟩, mem_closedBall_zero_iff.2 (by simp)⟩ ?_
  · rwa [S.C.S.F.zero] at h4
  rw [Prod.dist_eq, dist_self, Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _), max_eq_right (norm_nonneg _)]
  exact h3.trans_le (min_le_left _ _)

/-- The phases of a point are linear in the section. -/
theorem phaseAt_pt (z : FreePunct S.T.i.X.B) (p : (KSrc S.T.i.X S.𝒜 S.h) 0) : S.T.i.X.phaseAt z (S.pt p) = ((SecSp.par (S.ξL p)).2 z).2 := by
  have h1 : ZSp.par (S.pt p).1.2.2 = ZSp.par (tauV S.T.i.X.hβ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB (S.C.T.pre S.T.i.X.hβ S.C.M (inclK p).1)) := congrArg ZSp.par (tau_v S.T.i.X.hβ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB _)
  have h2 : (ZSp.par (S.pt p).1.2.2).2 = (ZSp.par (S.C.T.pre S.T.i.X.hβ S.C.M (inclK p).1).2.2).2 := by
    have q := par_tauV S.T.i.X.hβ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB (S.C.T.pre S.T.i.X.hβ S.C.M (inclK p).1)
    rw [h1, q]
  have h3 := h2.trans (congrArg Prod.snd ((S.C.M.par_fwd _).trans (S.C.T.par_md _ (inclK p).1.2.2)))
  exact congrArg Prod.snd (congrFun h3 z)

/-- The angles `ϑ_x(p)` at the punctures. -/
def ang (p : (KSrc S.T.i.X S.𝒜 S.h) 0) (x : (endSystem δ S.T.i.X.hB).Γ) : ℝ := S.T.i.X.turn (S.pt p) x.1

theorem ang_seg (z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0) (t : ℝ) : S.ang (S.seg z₀ z₁ t) = S.ang z₀ + Real.smoothTransition t • (S.ang z₁ - S.ang z₀) := funext fun x => by
  simp only [ang, ChartData.turn, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  split_ifs with h
  · have e : ((SecSp.par (S.ξL (S.seg z₀ z₁ t))).2 ⟨x.1, h⟩).2 = ((SecSp.par (S.ξL z₀)).2 ⟨x.1, h⟩).2 + Real.smoothTransition t * (((SecSp.par (S.ξL z₁)).2 ⟨x.1, h⟩).2 - ((SecSp.par (S.ξL z₀)).2 ⟨x.1, h⟩).2) := by
      rw [S.ξL_seg, map_sub]; rfl
    rw [S.phaseAt_pt, S.phaseAt_pt, S.phaseAt_pt, e]; ring
  · ring

theorem tendsto_ang : Tendsto S.ang (𝓝 (kcen S.T.i.X S.𝒜 S.h)) (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun x => ?_
  simp only [ang, ChartData.turn, Pi.zero_apply]
  split_ifs with h
  · have h1 := ((S.T.i.X.continuous_phaseAt ⟨x.1, h⟩).tendsto S.T.i.X.center).comp (S.tendsto_pt.mono_right nhdsWithin_le_nhds)
    have h2 := ((h1.sub_const (S.T.i.X.phaseAt ⟨x.1, h⟩ S.T.i.X.center)).const_mul (S.T.i.X.sgnAt ⟨x.1, h⟩)).div_const (covOf S.T.i.X.B x.1 : ℝ)
    simpa using h2
  · exact tendsto_const_nhds

/-- **The segments near the centre.** For every `r > 0` there is a neighbourhood of the centre such that for all segments in it the angles `ϑ(z_t)` are smooth in `t ∈ ℝ` and smaller than `r`, and the maps are near `u₀`. -/
theorem exists_segNear {r : ℝ} (hr : 0 < r) : ∃ V ∈ 𝓝 (kcen S.T.i.X S.𝒜 S.h), ∀ z₀ ∈ V, ∀ z₁ ∈ V, ContDiff ℝ ∞ (fun t => S.ang (S.seg z₀ z₁ t)) ∧ ∀ t, ‖S.ang (S.seg z₀ z₁ t)‖ < r ∧
    ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, (coreW S.C (S.seg z₀ z₁ t) y).2 ∈ range (emC S.T.i.X.L) ∧ ‖cxFull S.𝒜 ((coreW S.C (S.seg z₀ z₁ t) y).2, emC S.T.i.X.L (S.T.i.X.B.u y)) - 1‖ ≤ 1 / 2 := by
  classical
  obtain ⟨d, hd, h1⟩ := exists_near_cxFull S.𝒜 S.continuous_emC
  have h3 := S.tendsto_ang.eventually (ball_mem_nhds _ hr)
  have h4 := (S.tendsto_pt.eventually self_mem_nhdsWithin).and (S.eventually_uAt.and (S.eventually_near_coreW hd))
  obtain ⟨r', hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and h4)
  refine ⟨ball _ r', ball_mem_nhds _ hr, fun z₀ hz₀ z₁ hz₁ => ⟨?_, fun t => ?_⟩⟩
  · simp only [S.ang_seg]
    exact contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
  · obtain ⟨k1, k2, k3, k4⟩ := hr' _ ((convex_ball (kcen S.T.i.X S.𝒜 S.h) r').add_smul_sub_mem hz₀ hz₁ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩)
    have hm : ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, (coreW S.C (S.seg z₀ z₁ t) y).2 ∈ range (emC S.T.i.X.L) := fun y hy => ⟨_, k3 k2 y hy⟩
    exact ⟨mem_ball_zero_iff.1 k1, fun y hy => ⟨hm y hy, h1 _ (hm y hy) _ ⟨_, rfl⟩ (k4 y hy)⟩⟩

end CentreSetup

end SFT
