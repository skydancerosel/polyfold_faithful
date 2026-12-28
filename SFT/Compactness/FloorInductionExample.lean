import SFT.Compactness.FloorInduction
import SFT.Compactness.GluedPubExample

/-!
# Examples for the insertion of trivial cylinders

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.4.

* **`isPreFloored_const`**: the floors of a holomorphic building satisfy `IsPreFloored` for the constant sequence, if each floor has a component which is not a trivial cylinder.
* `exists_isPreFloored`: a plane in the symplectization of an ellipsoid.
* `exists_isGap`: a place for a trivial cylinder, over the free puncture of a plane.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

namespace SFT.Compactness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n M : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

open Classical in
/-- The kinds at the nodal points of a building. -/
def buildingKind {X : NodalSurface M} (B : BuildingData H (NodedSurface.ofNodal X)) (y : nodalPts X) : EndKind H :=
  (B.orbit y.1).map fun P => (P, decide (B.IsIface y.1 (partner y).1))

/-- **The floors of a building**, for the constant sequence. -/
theorem isPreFloored_const {X : NodalSurface M} (𝒟 : SmallDiskStructure X) {B : BuildingData H (NodedSurface.ofNodal X)} (h : B.IsCurveBuilding J) (hst : ∀ i ≤ B.top, ∃ x, B.floor x = i ∧ ¬ IsLimitCyl H X B.a B.u x) :
    IsPreFloored (constSeq 𝒟) (fun _ => B) (fun _ _ => 0) B.a B.u (buildingKind B) B.top B.floor id where
  const := h.floor_const
  le := h.floor_le
  node y hy := by
    have h1 : B.orbit y.1 = none := Option.map_eq_none_iff.1 hy
    have h2 := (h.orbit_none _).1 h1
    rcases h.floor_node y.1 (partner y).1 (pair_mem y) with h3 | h3 | h3
    · exact h3.symm
    · exact absurd (Or.inl (Or.inr ⟨_, h3⟩)) h2
    · exact absurd (Or.inr (Or.inr ⟨_, h3⟩)) h2
  iface y P hy := by
    obtain ⟨P', -, h2⟩ := Option.map_eq_some_iff.1 hy
    have h3 : B.IsIface y.1 (partner y).1 := @of_decide_eq_true _ (Classical.propDecidable _) (Prod.ext_iff.1 h2).2
    show B.floor y.1 < B.floor (partner y).1
    have h4 := h3.2
    omega
  glued y hy := absurd rfl (hy 0)
  stable := hst
  mono := monotone_id
  zero := rfl
  top_eq := Eventually.of_forall fun _ => rfl
  succ _ := le_rfl
  floor x _ := Eventually.of_forall fun i => congrArg B.floor (constSeq_toY 𝒟 i x)
  conv _ _ _ := ⟨0, by simp⟩
  diverge _ _ h1 h2 := absurd h2 h1.ne

/-- A surface with at most one special point has no component which is a trivial cylinder. -/
theorem not_isLimitCyl {X : NodalSurface M} {a₀ : X.S → ℝ} {u₀ : X.S → Q} {p x : X.S} (h : nodalPts X ∪ range X.marked ⊆ {p}) : ¬ IsLimitCyl H X a₀ u₀ x := by
  rintro ⟨-, z, z', h1, φ, φ', hc, -⟩
  exact hc.ne ((h (h1.symm.subset (Or.inl rfl)).1).trans (h (h1.symm.subset (Or.inr rfl)).1).symm)

open Ellipsoid in
/-- **Example**: a plane, on the ellipsoid with the weights `1`, `√2`. -/
theorem exists_isPreFloored : ∃ (b : ℝ) (hb : 1 ≤ b) (X : NodalSurface 1) (𝒟 : SmallDiskStructure X) (B : BuildingData (ellSH hb) (NodedSurface.ofNodal X)) (κ : nodalPts X → EndKind (ellSH hb)),
    B.IsCurveBuilding (ellCJ hb) ∧ B.pos.Nonempty ∧ IsPreFloored (constSeq 𝒟) (fun _ => B) (fun _ _ => 0) B.a B.u κ B.top B.floor id ∧
    ∃ (κm : Fin 1 → EndKind (ellSH hb)) (P : orbits (ellSH hb)), IsGap κ κm 1 (fun _ => 0) (X.marked 0) P true 1 ∧ jumps κ κm 1 (fun _ : X.S => 0) = 1 := by
  have h1 : 1 ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have h2 : √2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  have h3 := irrational_sqrt_two
  let F := ordBn h1 h2 h3 0
  have hF : F.IsAdded [] 1 := ⟨connected_quot genera_brkZ, List.nodup_nil, fun x hx => (List.not_mem_nil hx).elim, rfl⟩
  let B : BuildingData (ellSH h1) (NodedSurface.ofNodal (F.toNodal hF)) := F.B
  have hB : B.IsCurveBuilding (ellCJ h1) := F.curve
  obtain ⟨𝒟⟩ : Nonempty (SmallDiskStructure (F.toNodal hF)) := inferInstance
  have hn : nodalPts (F.toNodal hF) = ∅ := nodalPts_brkZ
  have hs : nodalPts (F.toNodal hF) ∪ range (F.toNodal hF).marked ⊆ {(F.toNodal hF).marked 0} := by
    rw [hn, empty_union]
    rintro _ ⟨i, rfl⟩
    rw [Subsingleton.elim i 0]; rfl
  refine ⟨√2, h1, F.toNodal hF, 𝒟, B, buildingKind B, hB, ⟨zp inftyS, rfl⟩, isPreFloored_const 𝒟 hB fun i hi => ⟨(F.toNodal hF).marked 0, ?_, not_isLimitCyl hs⟩, fun _ => some (orb2 h1, true), orb2 h1, ⟨Or.inr ⟨0, rfl, rfl⟩, le_rfl, Nat.one_pos, fun y => ?_⟩, ?_⟩
  · exact (Nat.le_zero.1 hi).symm
  · exact (hn ▸ y.2 : y.1 ∈ (∅ : Set _)).elim
  · have : IsEmpty (nodalPts (F.toNodal hF)) := isEmpty_coe_sort.2 hn
    rw [jumps, Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.sum_univ_one]
    rfl

end SFT.Compactness
