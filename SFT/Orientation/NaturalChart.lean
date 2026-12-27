import SFT.Orientation.CentreOr
import SFT.Building.FacesArea
import SFT.Building.PartTransitionNat

/-!
# Charts centred at a given object with a natural family of domains

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 9.2, 11.1 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The family of domains of a chart depends on the choice of the deformations of the complex structure. The choice may be natural (`BuildingFamily.IsNat`): the variations of the components are independent of each other.

* `Building.exists_nat_chartData_area`: every building is the centre of data for a chart with a natural family and with constant areas of the parts near the centre.
* **`exists_triv_nat_at`**: every object is the centre of a chart with these properties which trivializes the bundle.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.StrongRetr StrongBundle MPolyfold

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **Data for a chart with a natural family of domains**, near whose centre the areas of the parts are constant. -/
theorem Building.exists_nat_chartData_area [CompactSpace Q] (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) {β : ℝ → ℝ} (hβ : Neck.IsCutoff β) :
    ∃ X : ChartData δ, X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ (∃ ρ, X.𝓕.IsNat ρ) ∧ X.AreaNear := by
  have area : ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ), _ := fun {I} _ {Y B} hB => exists_integral_model (H := H) (I := I) (Y := Y) (B := B) hB
  obtain ⟨X, h1, h2, h3, h4, h5⟩ := Building.exists_nat_chartData_discs δ (fun hB z => (area hB).choose z) (fun hB z => (area hB).choose_spec.1 z) α hβ
  refine ⟨X, h1, h2, h3, h4, ?_⟩
  refine ((area X.hB).choose_spec.2 X.𝓕 h5 X.L X.R X.hβ X.h₀).mono fun p hp hpO => ?_
  exact hp (ChartData.r_nonneg hpO) (ChartData.mem_O_iff.1 hpO).1.2.2.2.1

variable {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  (a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃))

/-- **A chart centred at a given object** which trivializes the bundle, with a natural family of domains and with constant areas of the parts near the centre. -/
theorem exists_triv_nat_at (y : a.S.A.Obj) : ∃ T : ChartTriv a y, T.ψ y = T.i.X.centerPt ∧ (∃ ρ, T.i.X.𝓕.IsNat ρ) ∧ T.i.X.AreaNear := by
  obtain ⟨α, hy⟩ := exists_building (a := a) y
  obtain ⟨X₀, -, ⟨e⟩, -, hN, hA⟩ := Building.exists_nat_chartData_area δ α Neck.isCutoff_stdCutoff
  obtain ⟨W, hW, h1⟩ := (h𝒞.and holdsForSmall_crData) X₀
  obtain ⟨U, a1, a2, a3, a4, h2, -, hX⟩ := X₀.exists_isFull hW
  obtain ⟨h3, ⟨D⟩⟩ := h1 U a1 a2 a3 a4 h2
  let i : CRChart δ 𝒞 := ⟨X₀.withU U a1 a2 a3 a4, hX, h3, D⟩
  have hi : (∃ ρ, i.X.𝓕.IsNat ρ) ∧ i.X.AreaNear := ⟨hN, hA.withU a1 a2 a3 a4⟩
  obtain ⟨Φ, -⟩ := i.X.exists_isoCenter
  have h4 : zcls a y = clsAt 𝒬 i i.X.centerPt := by
    obtain ⟨j, q, h5, ⟨e'⟩⟩ := hy
    exact h5.trans (clsAt_eq_iff.2 ⟨(e'.symm.trans e.symm).trans Φ⟩)
  obtain ⟨T, hT⟩ := exists_triv_of_mem h4
  refine ⟨T, ?_, hT ▸ hi⟩
  have h5 := T.zcls_eq T.mem
  revert h5
  generalize T.ψ y = p
  revert p
  rw [hT]
  intro p h5
  obtain ⟨g, hg⟩ := clsAt_eq (h4.symm.trans h5)
  rw [← hg]; exact smul_centerPt _ g

end SFT
