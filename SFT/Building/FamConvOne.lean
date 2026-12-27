import SFT.Building.FamConvChange
import SFT.Building.PiecesNearWalkFix

/-!
# Families with one additional point on every trivial cylinder

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 10 and 12; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Sections 2.1 and 3.3.

The additional points of a chart are invariant under the automorphisms of its centre.  On a trivial cylinder over a `k`-fold orbit there are at least `k` of them, and for `k ≥ 2` the complex structure on the cylinder varies in the family.
In a family with exactly one additional point on every trivial cylinder it does not vary, for all `k`:

* **`exists_one_family`**: every building has a natural family with exactly one additional point on every trivial cylinder, with discs in given neighbourhoods, such that all sequences which converge to the building in the coordinates of any
  family converge in the coordinates of this one;
* `ChartConv.exists_one_family`: the same for the convergence in a chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ}

/-- **A natural family with one additional point on every trivial cylinder, in which all convergent sequences converge.** -/
theorem exists_one_family [CompactSpace Q] (hB : B.IsBuilding 3 (δ.δ 0).δ) {U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S} (hU : ∀ z, U z ∈ 𝓝 z) :
    ∃ (P' F' : Set (NodedSurface.sigma Y).S) (𝓕' : BuildingFamily B P' F') (ρ : ℝ), 𝓕'.IsNat ρ ∧ OneOnCyl B P' ∧ (∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕'.𝔅.chart z).symm '' closedBall 0 1 ⊆ U z) ∧
      ∀ {N' : ℕ} (L' : BaseLoops B N') {β' : ℝ → ℝ} (_ : IsCutoff β') {v₀' : (ZSp δ hB N') 0} (_ : IsCenter 𝓕'.𝔅 L' v₀') {I₀ : Type} [Fintype I₀] {Y₀ : I₀ → NodalSurface 0} {B₀ : BuildingData H (NodedSurface.sigma Y₀)}
        {hB₀ : B₀.IsBuilding 3 (δ.δ 0).δ} (_ : Building.Iso (bld hB₀) (bld hB)) {P₀ F₀ : Set (NodedSurface.sigma Y₀).S} {𝓕 : BuildingFamily B₀ P₀ F₀} {N : ℕ} {L : BaseLoops B₀ N} {β : ℝ → ℝ} (_ : IsCutoff β) {v₀ : (ZSp δ hB₀ N) 0}
        (_ : IsCenter 𝓕.𝔅 L v₀) {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}, FamConv 𝓕 L β v₀ l αs → Nonempty (FamConv 𝓕' L' β' v₀' l αs) := by
  obtain ⟨A, -, hA⟩ := exists_anchors hB
  obtain ⟨P', h1, -, h3, h4, h5⟩ := exists_oneOnCyl hB (F := ⋃ i, (A.Υ i : Set (NodedSurface.sigma Y).S)) (finite_iUnion fun i => (A.Υ i).finite_toSet)
  obtain ⟨𝓕', ρ, k1, k2, k3⟩ := exists_famTarget hB A hA P' (fun z hz => ⟨fun i hi => disjoint_left.1 h1 (Finset.mem_coe.2 hz) (.inr (mem_iUnion.2 ⟨i, hi⟩)), h5 z hz⟩) h3 hU
  refine ⟨P', _, 𝓕', ρ, k1, h4, k2, fun L' β' hβ' v₀' hc _ _ _ _ _ Φ _ _ 𝓕 _ _ _ hβ _ h₀ _ _ _ C => ?_⟩
  obtain ⟨𝔗⟩ := k3 L' hβ' hc
  exact C.change hβ h₀ 𝔗 Φ

/-- **The same for the convergence in a chart**, with the loops and the cut-off function of the chart. -/
theorem ChartConv.exists_one_family [CompactSpace Q] (X : ChartData δ) {U : (NodedSurface.sigma X.Y).S → Set (NodedSurface.sigma X.Y).S} (hU : ∀ z, U z ∈ 𝓝 z) :
    ∃ (P' F' : Set (NodedSurface.sigma X.Y).S) (𝓕' : BuildingFamily X.B P' F') (ρ : ℝ) (v₀' : (ZSp δ X.hB X.N) 0), 𝓕'.IsNat ρ ∧ OneOnCyl X.B P' ∧ (∀ z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts, (𝓕'.𝔅.chart z).symm '' closedBall 0 1 ⊆ U z) ∧
      IsCenter 𝓕'.𝔅 X.L v₀' ∧ ∀ {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}, ChartConv X l αs → Nonempty (FamConv 𝓕' X.L X.β v₀' l αs) := by
  obtain ⟨P', F', 𝓕', ρ, k1, k2, k3, k4⟩ := SFT.exists_one_family X.hB hU
  obtain ⟨v₀', hc⟩ := exists_center 𝓕'.𝔅 X.L X.hB
  exact ⟨P', F', 𝓕', ρ, v₀', k1, k2, k3, hc, fun C => k4 X.L X.hβ hc (Building.Iso.refl _) X.hβ X.h₀ C.toFamConv⟩

end SFT
