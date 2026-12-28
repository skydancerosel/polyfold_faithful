import SFT.Invariance.MarkedMean
import SFT.Invariance.MarkedOpen
import SFT.Invariance.MarkedBlock
import SFT.Perturbation.ProductPosition

/-!
# The value of the marked sphere along a germ of variations

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 and 18.

* `BuildingData.Agree.markMean_eq`: a part of a building which has three marked points on the sphere, as the building has, has the same mean value at these points; `Building.markMean_floorBlock`: the case of a floor.
* **`markVal_eq_part`**: along a germ of variations with a part `b` which lies over the floor `s` of the varied building, where `x` and `x_b` lie over marked buildings, the value of the marked sphere at the variation of `x` is its value at the variation of the part `b`. `markVal_eq_block`: the case in which `x` lies over a marked building `α` and `x_b` over its block.
* `eventually_floor`: the hypothesis on the variations, from the building over the variation in a chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A part with all marked points of the sphere has the same mean value.** -/
theorem BuildingData.Agree.markMean_eq {α β : Building H 3 (δ.δ 0).δ} {ι : β.dom.S → α.dom.S} {s : ℕ} (h : BuildingData.Agree ι β.data α.data s) (hα : α.data.sphereMark.ncard = 3) (hβ : β.data.sphereMark.ncard = 3) (Φ : Q → V) :
    β.markMean Φ = α.markMean Φ := by
  have hi : Injective ι := h.emb.injective
  have h1 : ι '' β.data.sphereMark = α.data.sphereMark := eq_of_subset_of_ncard_le (image_subset_iff.2 fun y hy => (h.sphereMark y).2 hy) (by rw [ncard_image_of_injective _ hi, hα, hβ]) (finite_of_ncard_ne_zero (by rw [hα]; norm_num))
  unfold Building.markMean
  rw [← h1, finsum_mem_image hi.injOn]
  exact congrArg _ (finsum_mem_congr rfl fun y _ => congrArg Φ (h.u y))

namespace Building

variable {α : Building H 3 (δ.δ 0).δ}

/-- A marked floor of a marked building has the mean value of the building. -/
theorem markMean_floorBlock (hα : α.IsMarked) {s : ℕ} (hs : s ≤ α.data.top) (h : (α.floorBlock hs).IsMarked) (Φ : Q → V) : (α.floorBlock hs).markMean Φ = α.markMean Φ :=
  (agree_part (α.isPart_floorPart hs)).markMean_eq hα.marks h.marks Φ

end Building

variable [HasProperEmbedding E Q] {R : CRRep δ}

/-- **The value of the marked sphere along a germ of variations is its value at the part which contains the marked points of the sphere.** Let `x` and `x_b` lie over marked buildings, and near `0` let the part `b` of the variation lie over the floor `s` of the building over the variation. Then near `0` the value at the variation of `x` is the value at the part `b`. -/
theorem markVal_eq_part {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : VarGerm R.S.A x xb G) (b : 𝒥) (s : ℕ)
    (hx : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ markedSet δ) (hb : R.g (R.S.A.X.PObj.levelVal 1 (xb b)) ∈ markedSet δ)
    (h : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∃ (γ : Building H 3 (δ.δ 0).δ) (hs : s ≤ γ.data.top), R.g (𝔤.pt u) = buildingClass δ γ ∧ R.g (𝔤.ptb b u) = buildingClass δ (γ.floorBlock hs)) :
    ∀ Ψ : Q → V, ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), markVal R Ψ (𝔤.pt w) = markVal R Ψ (𝔤.ptb b w) := by
  intro Ψ
  have h1 := 𝔤.continuousAt_pt.tendsto
  have h2 : Tendsto (𝔤.ptb b) (𝓝 0) (𝓝 (𝔤.ptb b 0)) := (((𝔤.cb b).φ.continuousOn_invFun.comp (𝔤.smooth_gb b).isSc1.isSc0.continuousOn_base (𝔤.maps_gb b)).continuousAt (𝔤.isOpen.mem_nhds 𝔤.zero_mem)).tendsto
  rw [𝔤.pt_zero] at h1
  rw [𝔤.ptb_zero] at h2
  filter_upwards [h, ((continuous_g R).continuousAt.tendsto.comp h1).eventually (isClopen_markedSet.isOpen.mem_nhds hx), ((continuous_g R).continuousAt.tendsto.comp h2).eventually (isClopen_markedSet.isOpen.mem_nhds hb)] with u ⟨γ, hs, e1, e2⟩ m1 m2
  have m1' : γ.IsMarked := mem_markedSet.1 (e1 ▸ m1 : buildingClass δ γ ∈ markedSet δ)
  have m2' : (γ.floorBlock hs).IsMarked := mem_markedSet.1 (e2 ▸ m2 : buildingClass δ (γ.floorBlock hs) ∈ markedSet δ)
  refine congrArg ULift.up ?_
  rw [e1, e2, markMeanC_buildingClass, markMeanC_buildingClass, markMean_floorBlock m1' hs m2']

/-- **The value of the marked sphere at the part which is the block**: `x` lies over the marked building `α`, `x_b` over its block, and the part `b` of the variation lies over the same floor of the building over the variation. -/
theorem markVal_eq_block {α : Building H 3 (δ.δ 0).δ} (hα : α.IsMarked) {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : VarGerm R.S.A x xb G) (b : 𝒥)
    (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (hb : R.g (R.S.A.X.PObj.levelVal 1 (xb b)) = buildingClass δ α.block)
    (h : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∃ (γ : Building H 3 (δ.δ 0).δ) (hs : α.sphereFloor ≤ γ.data.top), R.g (𝔤.pt u) = buildingClass δ γ ∧ R.g (𝔤.ptb b u) = buildingClass δ (γ.floorBlock hs)) :
    ∀ Ψ : Q → V, ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), markVal R Ψ (𝔤.pt w) = markVal R Ψ (𝔤.ptb b w) :=
  markVal_eq_part 𝔤 b _ (hx ▸ mem_markedSet.2 hα) (hb ▸ mem_markedSet.2 hα.isMarked_block) h

/-- The hypothesis on the variations from the floors: `T` is a chart at `x`, and for `u` in the domain of the germ the building over the variation has a point on the floor `s`, and the part `b` lies over this floor. -/
theorem eventually_floor {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) {𝒥 : Type} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : VarGerm R.S.A x xb G) (b : 𝒥) (s : ℕ)
    (h1 : ∀ u ∈ 𝔤.U, ∃ y, (T.bld (𝔤.pt u)).data.floor y = s) (h2 : ∀ u ∈ 𝔤.U, ∀ hs : s ≤ (T.bld (𝔤.pt u)).data.top, R.g (𝔤.ptb b u) = buildingClass δ ((T.bld (𝔤.pt u)).floorBlock hs)) :
    ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∃ (γ : Building H 3 (δ.δ 0).δ) (hs : s ≤ γ.data.top), R.g (𝔤.pt u) = buildingClass δ γ ∧ R.g (𝔤.ptb b u) = buildingClass δ (γ.floorBlock hs) := by
  have h3 := 𝔤.continuousAt_pt.tendsto
  rw [𝔤.pt_zero] at h3
  filter_upwards [𝔤.isOpen.mem_nhds 𝔤.zero_mem, h3.eventually (T.iso.base.isOpen_source.mem_nhds T.mem)] with u hu hv
  obtain ⟨y, hy⟩ := h1 u hu
  have hs : s ≤ (T.bld (𝔤.pt u)).data.top := hy ▸ (T.bld (𝔤.pt u)).isBuilding.floor_le y
  exact ⟨T.bld (𝔤.pt u), hs, (buildingClass_bld T hv).symm, h2 u hu hs⟩

end SFT
