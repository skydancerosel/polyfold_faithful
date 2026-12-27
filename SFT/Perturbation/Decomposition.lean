import SFT.Perturbation.DecompositionForm
import SFT.Perturbation.InductionCollar
import SFT.Building.DropCylinderChain

/-!
# Coherent decompositions of buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13–16 and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179.

The definitions are in `SFT/Perturbation/InductionCollar.lean`: `Decomposition ρ L d β α`, `Decomposition.IsExact`, `CylJoined`, `normDiscs`, `pullDiscs`.  Here are elementary properties.

* `endDiscs_h`: the coordinate of a disc at an end.
* `CylJoined.of_iface`, `CylJoined.symm`: points which are joined by interfaces and trivial cylinders.
* `Decomposition.IsExact.mono`: larger sets of coordinates.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. Chains of trivial cylinders -/

theorem endDiscs_h {K : Type} {Y : K → NodedSurface} (φ : ∀ e : (Σ b, (Y b).S), OpenPartialHomeomorph (Y e.1).S ℂ) (e : Σ b, (Y b).S) (y : (Y e.1).S) : (endDiscs φ).h e ⟨e.1, y⟩ = φ e y := dif_pos rfl

theorem CylJoined.of_iface {X : NodedSurface} {B : BuildingData H X} {x y : X.S} (h : B.IsIface x y) : CylJoined B x y := .single (Or.inl (Or.inl h))

theorem CylJoined.symm {X : NodedSurface} {B : BuildingData H X} {x y : X.S} (h : CylJoined B x y) : CylJoined B y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head (h.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm) ih

/-! ## 2. Exact decompositions -/

theorem _root_.SFT.Decomposition.IsExact.mono {K : Type} {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {D : Decomposition ρ L d β α}
    {N N' : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)} (h : D.IsExact N) (hN : ∀ b, ∀ x ∈ (β b).data.neg ∪ (β b).data.pos, N b x ⊆ N' b x) : D.IsExact N' :=
  { h with coord := fun e he => let ⟨a, b⟩ := h.coord e he; ⟨a, hN _ _ (D.ends e he) b⟩ }

end SFT.Perturbation
