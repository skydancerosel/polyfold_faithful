import SFT.Orientation.VariationsPieces
import SFT.Orientation.CentreSplit

/-!
# The variations of a chart with divided deformations split off the trivial cylinders

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1, Definition 2.6 and Proposition 2.7; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.4.

Let the good deformation `j(v)` be chosen component by component (`IsSplit`).

* **`IsSplit.splitsOff`**: then the variations `∂_v j(0)` split off every open and closed part of the surface.
* **`ChartData.splitsOff_floorLev`**: the variations of a chart with such deformations split off the trivial cylinders, for a building with any number of floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SFT.Orientation

noncomputable section

namespace SFT

/-- The variation of a divided deformation can be restricted to a component. -/
theorem IsSplit.exists_component_cut {L : Type} {α : MarkedSurface L} {𝔡 : GoodDeformation α} (h : IsSplit 𝔡) (x : α.X.S) (v : 𝔡.E) :
    ∃ v' : 𝔡.E, (∀ y ∈ connectedComponent x, fderiv ℝ (fun w => (𝔡.j w).J y) 0 v' = fderiv ℝ (fun w => (𝔡.j w).J y) 0 v) ∧ ∀ y ∉ connectedComponent x, fderiv ℝ (fun w => (𝔡.j w).J y) 0 v' = 0 := by
  obtain ⟨P, hP⟩ := h x
  have hV := 𝔡.isOpen_V.mem_nhds 𝔡.zero_mem
  have hd : ∀ y, HasFDerivAt (fun w => (𝔡.j w).J y) (fderiv ℝ (fun w => (𝔡.j w).J y) 0) (P 0) := fun y => by
    rw [map_zero]; exact ((SmoothFamilyAt.contDiffAt (𝔡.smooth 0 𝔡.zero_mem) y).differentiableAt (by simp)).hasFDerivAt
  have hc : ∀ y, HasFDerivAt (fun w => (𝔡.j (P w)).J y) ((fderiv ℝ (fun w => (𝔡.j w).J y) 0).comp (P.restrictScalars ℝ)) 0 := fun y =>
    HasFDerivAt.comp (0 : 𝔡.E) (g := fun w => (𝔡.j w).J y) (f := P.restrictScalars ℝ) (hd y) (P.restrictScalars ℝ).hasFDerivAt
  refine ⟨P v, fun y hy => ?_, fun y hy => ?_⟩
  · have h1 : (fun w => (𝔡.j w).J y) =ᶠ[𝓝 0] fun w => (𝔡.j (P w)).J y := Filter.mem_of_superset hV fun w hw => (hP w hw).1 y hy
    exact (congrArg (fun T : 𝔡.E →L[ℝ] E2 →L[ℝ] E2 => T v) (((hc y).congr_of_eventuallyEq h1).fderiv)).symm
  · have h1 : (fun w => (𝔡.j (P w)).J y) =ᶠ[𝓝 0] fun _ => α.X.j.J y := Filter.mem_of_superset hV fun w hw => (hP w hw).2 y hy
    exact congrArg (fun T : 𝔡.E →L[ℝ] E2 →L[ℝ] E2 => T v) ((hc y).unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq h1))

/-- **The variations of a divided deformation split off every open and closed part of the surface.** -/
theorem IsSplit.splitsOff {L : Type} {α : MarkedSurface L} {𝔡 : GoodDeformation α} (h : IsSplit 𝔡) {S : Set α.X.S} (hS : IsClopen S) (v : 𝔡.E) :
    ∃ v' : 𝔡.E, (∀ y ∈ S, fderiv ℝ (fun w => (𝔡.j w).J y) 0 v' = 0) ∧ ∀ y ∉ S, fderiv ℝ (fun w => (𝔡.j w).J y) 0 v' = fderiv ℝ (fun w => (𝔡.j w).J y) 0 v := by
  classical
  have : LocallyConnectedSpace α.X.S := ChartedSpace.locallyConnectedSpace E2 α.X.S
  have := Fintype.ofFinite (ConnectedComponents α.X.S)
  choose P h1 h2 using fun C : ConnectedComponents α.X.S => h.exists_component_cut (Quotient.out C) v
  have hC : ∀ (C : ConnectedComponents α.X.S) y, y ∈ connectedComponent (Quotient.out C) ↔ (y : ConnectedComponents α.X.S) = C := fun C y => by
    rw [← ConnectedComponents.coe_eq_coe']
    exact ⟨fun h => h.trans (Quotient.out_eq C), fun h => h.trans (Quotient.out_eq C).symm⟩
  refine ⟨∑ C ∈ Finset.univ.filter fun C : ConnectedComponents α.X.S => (Quotient.out C : α.X.S) ∉ S, P C, fun y hy => ?_, fun y hy => ?_⟩
  · rw [map_sum]
    refine Finset.sum_eq_zero fun C hC' => h2 C y fun h3 => (Finset.mem_filter.1 hC').2 ?_
    exact hS.connectedComponent_subset hy (connectedComponent_eq h3 ▸ mem_connectedComponent)
  · rw [map_sum, Finset.sum_eq_single (y : ConnectedComponents α.X.S)]
    · exact h1 _ y ((hC _ y).2 rfl)
    · exact fun C _ hne => h2 C y fun h3 => hne ((hC C y).1 h3).symm
    · refine fun h3 => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h4 => hy ?_⟩) h3
      exact hS.connectedComponent_subset h4 ((hC _ y).2 rfl)

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E₀ Q] [IsManifold 𝓘(ℝ, E₀) ∞ Q] {n : ℕ} {H : StableHamiltonian E₀ Q n}

section Family

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {P F₀ : Set (NodedSurface.sigma Y).S}

/-- The variations of one piece split off every open and closed part. -/
theorem BuildingFamily.splitsOff_piece (𝓕 : BuildingFamily B P F₀) (c : I) (h : IsSplit (𝓕.S.G c).𝔡) {S : Set (Y c).S} (hS : IsClopen S) : (𝓕.pieceVar c).SplitsOff S := fun v => by
  obtain ⟨v', h1, h2⟩ := h.splitsOff (α := markedPieces B P c) hS v
  exact ⟨v', fun y hy => (𝓕.pieceVar_val c v' y).trans (h1 y hy), fun y hy => (𝓕.pieceVar_val c v' y).trans ((h2 y hy).trans (𝓕.pieceVar_val c v y).symm)⟩

/-- **The variations of a family with divided deformations split off every open and closed part.** -/
theorem BuildingFamily.splitsOff_domainVar (𝓕 : BuildingFamily B P F₀) (h : ∀ c, IsSplit (𝓕.S.G c).𝔡) {S : Set (NodedSurface.sigma Y).S} (hS : IsClopen S) : 𝓕.domainVar.SplitsOff S := fun v => by
  choose v' h1 h2 using fun c => (h c).splitsOff (α := markedPieces B P c) (S := {y | (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∈ S}) (hS.preimage continuous_sigmaMk) (v c)
  exact ⟨v', fun y hy => (𝓕.domainVar_val v' y).trans (h1 y.1 y.2 hy), fun y hy => (𝓕.domainVar_val v' y).trans ((h2 y.1 y.2 hy).trans (𝓕.domainVar_val v y).symm)⟩

end Family

/-- **The variations of a chart split off the trivial cylinders**, if the deformations are divided; the building may have several floors. -/
theorem ChartData.splitsOff_floorLev [T2Space Q] {J : H.CompatibleJ} {δ : WeightSequence J} (X : ChartData δ) (h : ∀ c, IsSplit (X.𝓕.S.G c).𝔡) : X.𝓕.domainVar.SplitsOff X.floorLev.cyl :=
  X.𝓕.splitsOff_domainVar h X.floorLev.cyl_clopen

end SFT
