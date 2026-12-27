/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Building.JoinParams
import SFT.Building.PhaseShift
import SFT.Building.MatchingAngles
import SFT.Building.PartTransitionNat
import SFT.Building.StandardCylinders

/-!
# A building with given lower and upper part, on a disjoint union of nodal surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 2.3 and 8.4.

* **`exists_halved`**: for every bijection of the positive punctures of `C₁` and the negative punctures of `C₂` which respects the periodic orbits there is a building on `⨆ Y` with lower part `C₁` and upper part `C₂`, whose new interface pairs are given by the bijection.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingDisks NodedSurface BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-- The parts of a building, on an isomorphic surface. -/
theorem BuildingData.Agree.pushIso {X Y Z : NodedSurface} {C : BuildingData H Y} {B : BuildingData H X} {ι : Y.S → X.S} {s : ℕ} (h : BuildingData.Agree ι C B s) (φ : Z.Iso X) :
    BuildingData.Agree (fun y => φ.symm.φ (ι y)) C (B.pull φ) s := by
  have h1 := (BuildingData.Agree.refl (B.pull φ)).pullIso φ.symm
  rw [BuildingData.pull_symm] at h1
  have h2 := h1.comp h
  rwa [add_zero] at h2

variable [T2Space Q] {J : H.CompatibleJ} {δ : WeightSequence J}
  {I₁ I₂ : Type} [Finite I₁] [Finite I₂] {Y₁ : I₁ → NodalSurface 0} {Y₂ : I₂ → NodalSurface 0}
  {C₁ : BuildingData H (NodedSurface.sigma Y₁)} {C₂ : BuildingData H (NodedSurface.sigma Y₂)}

/-- **A building with given lower and upper part.** -/
theorem exists_halved (hC₁ : C₁.IsBuilding 3 (δ.δ 0).δ) (hC₂ : C₂.IsBuilding 3 (δ.δ 0).δ) (ε : C₁.pos ≃ C₂.neg) (hε : ∀ z, C₁.orbit z.1 = C₂.orbit (ε z).1) :
    ∃ (I : Type) (_ : Fintype I) (Y : I → NodalSurface 0) (B : BuildingData H (NodedSurface.sigma Y)) (e₁ : (NodedSurface.sigma Y₁).S → (NodedSurface.sigma Y).S) (e₂ : (NodedSurface.sigma Y₂).S → (NodedSurface.sigma Y).S),
      B.IsBuilding 3 (δ.δ 0).δ ∧ Halved B C₁ C₂ e₁ e₂ ∧ ∀ z, B.IsIface (e₁ z.1) (e₂ (ε z).1) := by
  obtain ⟨M, rfl⟩ := Building.exists_matching (α := bld hC₁) (β := bld hC₂) le_rfl (δ.δ 0).pos (δ.δ 0).lt ε hε
  have h := Building.halves_stack le_rfl (δ.δ 0).pos M
  obtain ⟨I, hI, Y, ⟨φ⟩⟩ := (Building.stack le_rfl (δ.δ 0).pos M).dom.exists_iso_sigma
  have hB := (Building.stack le_rfl (δ.δ 0).pos M).isBuilding.pull φ le_rfl (δ.δ 0).pos
  have a₁ := h.low.pushIso φ
  have a₂ := h.upp.pushIso φ
  have hi := φ.symm.injective
  refine ⟨I, Fintype.ofFinite I, Y, _, _, _, hB, ⟨a₁, a₂, h.top, fun x => ?_, disjoint_left.2 ?_, a₁.isRestr hB.floor_node, a₂.isRestr hB.floor_node⟩, fun z => ?_⟩
  · refine (h.cover (φ.φ x)).imp (fun ⟨y, hy⟩ => ⟨y, ?_⟩) fun ⟨y, hy⟩ => ⟨y, ?_⟩ <;> exact (congrArg φ.symm.φ hy).trans (φ.φ.symm_apply_apply x)
  · rintro _ ⟨y, rfl⟩ ⟨y', hy'⟩
    exact h.ne y y' (hi hy').symm
  · refine (isIface_pull _ φ _ _).2 ?_
    have h1 : ∀ x, φ.φ (φ.symm.φ x) = x := φ.φ.apply_symm_apply
    exact (congrArg₂ (Building.stack le_rfl (δ.δ 0).pos M).data.IsIface (h1 _) (h1 _)).mpr ((M.isIface_cross _ _).2 ⟨z, rfl, rfl⟩)

end SFT
