import SFT.Orientation.PathSections
import SFT.Orientation.SegmentNear
import SFT.Orientation.RotationFamily
import SFT.Orientation.CentreTwist

/-!
# Uniform bounds near the centre of a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

The families of isomorphisms along a segment near the centre are composed of the rotations by the angles between the phases, the projections between the tangent spaces, and the derivative of the local addition. All of them are near the identity, uniformly on the surface.

* `CentreSetup.IsSmallAt`: the list of the bounds at a point `p`.
* **`CentreSetup.eventually_isSmallAt`**: they hold for all `p` near the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open Fredholm EndSystem EndSystem.EndBundle Orientation SFT.Glue BuildingDisks NodedSurface ChartData Filler SecCoord Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

/-- The point `ρ_{turn p}(y)`. -/
abbrev rotAt (p : (KSrc S.T.i.X S.𝒜 S.h) 0) (y : S.T.i.X.Srf.S) : S.T.i.X.Srf.S := S.T.i.X.chartTwist.ρ (S.ang p) y

/-- **The bounds at a point `p` near the centre.** -/
structure IsSmallAt (p : (KSrc S.T.i.X S.𝒜 S.h) 0) (y : S.T.i.X.Srf.S) : Prop where
  /-- the map at `p` has its values in `Φ(Q)` -/
  mem : (coreW S.C p y).2 ∈ range (emC S.T.i.X.L)
  full : ‖secFull S.𝒜 S.C.S.F (S.arg p y, emC S.T.i.X.L (S.T.i.X.B.u (S.rotAt p y))) - 1‖ ≤ 1 / 2
  /-- `u₀ ∘ ρ` is near `u₀` -/
  rot : ‖cxFull S.𝒜 (emC S.T.i.X.L (S.T.i.X.B.u y), emC S.T.i.X.L (S.T.i.X.B.u (S.rotAt p y))) - 1‖ ≤ 1 / 2
  /-- `u₀` is near `u_p` -/
  pt : ‖cxFull S.𝒜 ((coreW S.C p y).2, emC S.T.i.X.L (S.T.i.X.B.u y)) - 1‖ ≤ 1 / 2
  /-- `u₀ ∘ ρ` is near `u_p` -/
  ptRot : ‖cxFull S.𝒜 ((coreW S.C p y).2, emC S.T.i.X.L (S.T.i.X.B.u (S.rotAt p y))) - 1‖ ≤ 1 / 2
  /-- the local addition has its values in `Φ(Q)` on a ball which contains the field and the section -/
  ball : ∃ ρ : ℝ, ‖(S.arg p y).2.2‖ < ρ ∧ ∀ w, ‖w‖ < ρ → S.C.S.F.e (S.C.S.χ y, emC S.T.i.X.L (S.T.i.X.B.u y), w) ∈ range (emC S.T.i.X.L)

/-- There are no nodal pairs with weights. -/
theorem noPairs : (endSystem δ S.T.i.X.hB).D = ∅ := by
  have := S.node; have := S.iface; have := S.top
  have hn : S.T.i.X.Srf.nodalPts = ∅ := S.T.i.X.nodalPts_eq_empty
  exact eq_empty_iff_forall_notMem.2 fun i hi => notMem_empty i.out.1 (hn ▸ ⟨i, hi.1, Sym2.out_fst_mem i⟩)

/-- **The bounds hold near the centre.** -/
theorem eventually_isSmallAt : ∀ᶠ p in 𝓝 (kcen S.T.i.X S.𝒜 S.h), ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, S.IsSmallAt p y := by
  have hχ : IsCompact (range S.C.S.χ) := isCompact_range S.C.S.smooth_χ.continuous
  obtain ⟨d₁, hd₁, h₁⟩ := exists_near_secFull S.𝒜 S.C.S.F hχ
  obtain ⟨d₂, hd₂, h₂⟩ := exists_near_cxFull S.𝒜 S.continuous_emC
  obtain ⟨ρ, hρ, h₃⟩ := S.C.S.F.exists_ball S.𝒜.emb hχ (isCompact_univ (X := Q))
  have hK : (endSystem δ S.T.i.X.hB).IsCoeff fun y => emC S.T.i.X.L (S.T.i.X.B.u y) := S.h.coeff S.𝒜 contDiff_id
  have r₁ := S.tendsto_ang.eventually (eventually_near_ρ S.T.i.X.chartTwist S.noPairs hK (g := fun z : (Fin S.T.i.X.N → ℝ) × (Fin S.T.i.X.N → ℝ) => z.2) continuous_snd (ε := min d₁ d₂ / 4) (div_pos (lt_min hd₁ hd₂) four_pos))
  filter_upwards [r₁, S.tendsto_ξL.eventually (S.C.M.eventually_sum (lt_min hd₁ hρ)), S.eventually_near_coreW (half_pos (lt_min hd₂ hρ))] with p k₁ k₂ k₃ y hy
  have hy' : y ∉ S.T.i.X.B.punct := fun h => hy ((mem_pts_iff S.T.i.X.hB).2 (Or.inl h))
  have a₁ : dist (emC S.T.i.X.L (S.T.i.X.B.u (S.rotAt p y))) (emC S.T.i.X.L (S.T.i.X.B.u y)) ≤ min d₁ d₂ / 4 := by rw [dist_eq_norm]; exact k₁ y hy
  have a₂ : ‖(S.arg p y).2.2‖ < min d₁ ρ := k₂.2 y hy'
  have a₃ := k₃ y hy
  have hm : (coreW S.C p y).2 ∈ range (emC S.T.i.X.L) := by rw [S.coreW_arg]; exact h₃ _ ⟨y, rfl⟩ _ (mem_univ _) _ (a₂.trans_le (min_le_right _ _))
  have m₁ := min_le_left d₁ d₂
  have m₂ := min_le_right d₁ d₂
  have m₃ := min_le_left d₂ ρ
  refine ⟨hm, h₁ _ ⟨y, rfl⟩ _ _ _ (a₂.trans_le (min_le_left _ _)) (by linarith), h₂ _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ (by rw [dist_comm]; linarith), h₂ _ hm _ ⟨_, rfl⟩ (by linarith), h₂ _ hm _ ⟨_, rfl⟩ ?_, ρ, a₂.trans_le (min_le_right _ _),
    fun w hw => h₃ _ ⟨y, rfl⟩ _ (mem_univ _) w hw⟩
  have t := dist_triangle_right (coreW S.C p y).2 (emC S.T.i.X.L (S.T.i.X.B.u (S.rotAt p y))) (emC S.T.i.X.L (S.T.i.X.B.u y))
  linarith

end CentreSetup

end SFT
