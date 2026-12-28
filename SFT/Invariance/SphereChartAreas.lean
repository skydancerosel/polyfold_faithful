import SFT.Invariance.SphereContinuous
import SFT.Invariance.SphereChartU

/-!
# The areas in the chart with the value `q` on the marked sphere

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.2, 9.2 and 10.

A chart `X` adapted to the marked sphere has a companion `X_q` for the building with the constant value `q` on the marked sphere. The areas of the parts of the glued buildings are constant near the centre if the discs are small, and the size depends on the building only. So the discs can be chosen small for both buildings.

* `areaNbhd`: the neighbourhoods for a building, and `sphereNbhd` for the building and the one with the value `q` on the marked sphere.
* **`exists_sphereChart_areas`**: at every building with a marked sphere there is a full chart `X` adapted to it, such that the areas are constant near the centre for `X` and for `X_q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [T2Space Q] [CompactSpace Q]

section Nbhd

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}

/-- Neighbourhoods of the points such that the areas are constant near the centre if the discs lie in them. -/
def areaNbhd (hB : B.IsBuilding 3 (δ.δ 0).δ) : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S := (exists_integral_model hB).choose

open Classical in
/-- Neighbourhoods for the building and for the one with the value `q` on the marked sphere. -/
def sphereNbhd (q : Q) (hB : B.IsBuilding 3 (δ.δ 0).δ) (z : (NodedSurface.sigma Y).S) : Set (NodedSurface.sigma Y).S :=
  areaNbhd hB z ∩ if h : (bld hB).IsMarked then areaNbhd (B := ((bld hB).setSphere h q).data) ((bld hB).setSphere h q).isBuilding z else univ

theorem sphereNbhd_mem (q : Q) (hB : B.IsBuilding 3 (δ.δ 0).δ) (z : (NodedSurface.sigma Y).S) : sphereNbhd q hB z ∈ 𝓝 z := by
  refine inter_mem ((exists_integral_model hB).choose_spec.1 z) ?_
  split
  · exact (exists_integral_model _).choose_spec.1 z
  · exact univ_mem

end Nbhd

/-- If the discs of a chart lie in the neighbourhoods for its building, then the areas are constant near the centre. -/
theorem ChartData.areaNear_of_discs (X : ChartData δ) (h : ∀ z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts, (X.𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ areaNbhd X.hB z) : X.AreaNear := by
  refine ((exists_integral_model X.hB).choose_spec.2 X.𝓕 h X.L X.R X.hβ X.h₀).mono fun p hp hpO => ?_
  exact hp (ChartData.r_nonneg hpO) (ChartData.mem_O_iff.1 hpO).1.2.2.2.1

/-- **At every building with a marked sphere there is a full chart `X` adapted to the marked sphere**, such that the areas of the parts are constant near the centre for `X` and for the chart `X_q`; the values of the additional points of the first kind are not `q`. -/
theorem exists_sphereChart_areas (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (q : Q) :
    ∃ X : ChartData δ, X.AreaNear ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ ∃ (i : Fin (X.B.top + 1)) (hX : X.IsSphereChart i) (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q), (hX.chart q hq).AreaNear := by
  obtain ⟨x, hx⟩ := h.nonempty_mark
  have hx' := mark_subset_sphereSet hx
  obtain ⟨X, -, ⟨e⟩, ht, hN, hd, -, h1, h2, h3⟩ := Building.exists_nat_chartData_anchors_off (fun P => ⟨_, P.1.reps_nonempty.some_mem⟩) δ (sphereNbhd q) (sphereNbhd_mem q) α (Set.finite_singleton q) {α.data.floor x} (fun _ => α.sphereCentres h) (fun _ _ _ => sphereCentres_nonempty h)
    (fun i hi z hz => by rw [mem_singleton_iff.1 hi]; exact h.centres_spec hx' z hz) (fun _ _ f => sphereCentres_iso h h f) Neck.isCutoff_stdCutoff
  have hlt : α.data.floor x < X.B.top + 1 := by rw [ht]; exact Nat.lt_succ_of_le (α.isBuilding.floor_le x)
  have hX : X.IsSphereChart ⟨_, hlt⟩ := ChartData.isSphereChart_of h hN e (h1 e ⟨_, hlt⟩ rfl) (disjoint_left.2 (forall_mem_image.2 fun z hz => h.notMem_sphereSet (h2 e z hz)))
  refine ⟨X, X.areaNear_of_discs fun z hz => (hd z hz).trans inter_subset_left, ⟨e⟩, _, hX, h3, (hX.chart q h3).areaNear_of_discs fun z hz => ?_⟩
  have h4 := (hd z hz).trans inter_subset_right
  rw [dif_pos hX.marked] at h4
  exact h4

end SFT
