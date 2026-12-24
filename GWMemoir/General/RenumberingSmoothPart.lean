import GWMemoir.General.RenumberingCharts
import GWMemoir.General.OrientationTypeCover

/-!
# The numbering of the marked points: the maps on surfaces without nodes

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 and Appendix 5.11.

* `mem_smoothPart_permuted`, `mem_smoothSet_permuted`, `orientedSet_permuted`, `isComplex_permuted`: the smooth points, the
  maps on surfaces without nodes and the complex deformations correspond;
* **`coversSmoothPart_permutedChart`**: if the charts `A_i` have the property `CoversSmoothPart`, the charts `A_i^σ` have it.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} (σ : Equiv.Perm (Fin m)) {J : AlmostComplexStructure E Q}
  {α : StableMap om m 3 (δ 0)}

theorem mem_smoothPart_permuted (A : LiftedChart om m δ J) {x : A.V.Space} (h : x ∈ A.V.smoothPart) :
    permutedPoint σ A x ∈ (permutedChart σ A).V.smoothPart := fun y => h y

theorem mem_smoothSet_permuted (A : LiftedChart om m δ J) {x : A.V.Space} (h : x ∈ A.V.polyfold.smoothSet) :
    permutedPoint σ A x ∈ (permutedChart σ A).V.polyfold.smoothSet :=
  mem_iInter.2 fun k => (isLocalScDiffeo_permutedPoint σ A).isScSmoothMap.mapsTo_levelSet k (mem_iInter.1 h k)

theorem orientedSet_permuted (D : GoodData α) (hJ : IsTame om J) :
    (permutedData σ D).orientedSet hJ = (show Set ((permutedData σ D).ParSp 0) from D.orientedSet hJ) := rfl

private lemma isComplex_congrMarks {X : NodalSurface 0} {L : Type} {P P' : L → Set X.S} (h : P = P') (𝔡 : GoodDeformation (MarkedSurface.mk X P)) :
    (GoodDeformation.congrMarks h 𝔡).IsComplex ↔ 𝔡.IsComplex := by
  subst h; exact Iff.rfl

theorem isComplex_permuted (D : GoodData α) (h : D.family.𝔡.IsComplex) : (permutedData σ D).family.𝔡.IsComplex :=
  (isComplex_congrMarks _ _).2 h

/-- **The charts `A_i^σ` meet all maps on surfaces without nodes.** -/
theorem coversSmoothPart_permutedChart {hJ : IsTame om J} {κ : Type} {A : κ → LiftedChart om m δ J} (hA : CoversSmoothPart hJ A) :
    CoversSmoothPart hJ fun i => permutedChart σ (A i) := by
  intro B x hx hx'
  obtain ⟨i, y, ⟨f⟩, h1, h2, h3⟩ := hA (permutedChart σ.symm B) (permutedPoint σ.symm B x) (mem_smoothSet_permuted σ.symm B hx)
    (mem_smoothPart_permuted σ.symm B hx')
  refine ⟨i, permutedPoint σ (A i) y, ?_, h1, isComplex_permuted σ _ h2, h3⟩
  rw [fam_permutedPoint] at f ⊢
  have h := permutedIso σ f
  rw [permutedMap_symm] at h
  exact ⟨h⟩

end GWMemoir.General
