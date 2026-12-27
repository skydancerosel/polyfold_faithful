import SFT.Orientation.CentreFamily
import SFT.Orientation.CentreFloor
import SFT.Orientation.FloorTransit

/-!
# The variations of the domain at the centre of a chart split off the trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §4 and §18.4.

The surface of a building is a disjoint union of pieces, each connected after the identification of its nodal pairs, and a building family has its own parameters on every piece. If the building has one floor, a trivial cylinder has no nodal points, so it is a whole piece.
Hence the family of variations is a product in which the trivial cylinders have their own factors.

* `mem_of_clopen_of_nodes`: a clopen set which contains with a nodal point also its partner is empty or the whole surface;
* `ChartData.cyl_piece`: a trivial cylinder is a whole piece, for buildings with one floor;
* **`ChartData.splitsOff_cyl`**: `DomainVar.SplitsOff` for the family of variations and the trivial cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle

/-- A clopen set which contains with a nodal point also its partner contains the whole surface, if it contains one point. -/
theorem mem_of_clopen_of_nodes {m : ℕ} (Y : NodalSurface m) {S : Set Y.S} (hS : IsClopen S) (hn : ∀ x y, s(x, y) ∈ Y.nodes → (x ∈ S ↔ y ∈ S)) {x : Y.S} (hx : x ∈ S) (y : Y.S) : y ∈ S := by
  have := Y.connected
  let q : Y.S → Quot fun x y : Y.S => s(x, y) ∈ Y.nodes := Quot.mk _
  let S' : Set (Quot fun x y : Y.S => s(x, y) ∈ Y.nodes) := {z | Quot.lift (fun x => x ∈ S) (fun a b h => propext (hn a b h)) z}
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  have h1 : IsClopen S' := ⟨hq.isClosed_preimage.1 hS.1, hq.isOpen_preimage.1 hS.2⟩
  have h2 : S' = univ := h1.eq_univ ⟨q x, hx⟩
  have h3 : q y ∈ S' := h2 ▸ mem_univ _
  exact h3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable (X : ChartData δ)

/-- With one floor the nodal points are not punctures. -/
theorem notMem_punct_of_nodal (hT : X.B.top = 0) {x : X.Srf.S} (hx : x ∈ (NodedSurface.sigma X.Y).nodalPts) : x ∉ X.B.punct := by
  have h1 : ∀ z z', ¬ X.B.IsIface z z' := fun z z' h => by
    have h2 := h.2
    have h3 := X.hB.floor_le z'
    omega
  have h2 := disjoint_right.1 X.hB.free_nodal hx
  rintro ((h | ⟨z', h⟩) | (h | ⟨z', h⟩))
  · exact h2 (Or.inr h)
  · exact h1 _ _ h
  · exact h2 (Or.inl (Or.inl h))
  · exact h1 _ _ h

/-- **A trivial cylinder is a whole piece**, if the building has one floor. -/
theorem cyl_piece (hT : X.B.top = 0) {c : X.I} {x y : (X.Y c).S} (hx : X.B.IsTrivialCyl (⟨c, x⟩ : X.Srf.S)) : X.B.IsTrivialCyl (⟨c, y⟩ : X.Srf.S) := by
  refine mem_of_clopen_of_nodes (X.Y c) (S := {y | X.B.IsTrivialCyl (⟨c, y⟩ : X.Srf.S)}) (X.floorLev.cyl_clopen.preimage continuous_sigmaMk) (fun a b h => ?_) hx y
  have h1 : s((⟨c, a⟩ : X.Srf.S), (⟨c, b⟩ : X.Srf.S)) ∈ (NodedSurface.sigma X.Y).nodes := ⟨c, _, h, rfl⟩
  refine X.floorLev.cyl_pair _ _ ⟨h1, fun z hz => ?_⟩
  exact X.notMem_punct_of_nodal hT ⟨_, h1, hz⟩

open Classical in
/-- **The variations of the domain split off the trivial cylinders**, if the building has one floor. -/
theorem splitsOff_cyl (hT : X.B.top = 0) : X.𝓕.domainVar.SplitsOff X.floorLev.cyl := fun v => by
  refine ⟨fun c => if ∃ y : (X.Y c).S, X.B.IsTrivialCyl (⟨c, y⟩ : X.Srf.S) then 0 else v c, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨c, y⟩ := y
    refine (X.𝓕.domainVar_val _ _).trans ?_
    change fderiv ℝ _ 0 (if ∃ y : (X.Y c).S, X.B.IsTrivialCyl (⟨c, y⟩ : X.Srf.S) then 0 else v c) = 0
    rw [if_pos ⟨y, hy⟩, map_zero]
  · obtain ⟨c, y⟩ := y
    refine (X.𝓕.domainVar_val _ _).trans (Eq.trans ?_ (X.𝓕.domainVar_val _ _).symm)
    change fderiv ℝ _ 0 (if ∃ y : (X.Y c).S, X.B.IsTrivialCyl (⟨c, y⟩ : X.Srf.S) then 0 else v c) = fderiv ℝ _ 0 (v c)
    rw [if_neg fun ⟨z, hz⟩ => hy (X.cyl_piece hT hz)]

end ChartData

end SFT
