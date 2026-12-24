import GWMemoir.General.CoreJoinLiftedCharts
import GWMemoir.General.ContractionFormFrozen

/-!
# The estimates of Chapter 4 for the lifted families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 3.10, 4.7, 4.23 and 4.25.

* **`FillData.hasNeckParametrices`**: the filled operators on the necks have parametrices, uniformly for bounded smooth sections.
* **`GoodData.UniformizingDomain.exists_subset_crSectionEstimates`**: for good data with short sections there are smaller sets
  `O' ⊆ O` of parameters at whose smooth points the statements of Propositions 4.7, 4.23 and 4.25 hold.
* **`exists_liftedChart_estimates`**: every stable map belongs to a lifted family with these properties.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {m : ℕ}

namespace FillData

variable {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} {h : IsCentre A δ}
  {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {D : FillData h J L W}

/-- **The parametrices on the necks exist** if the ranges on the necks satisfy the conditions `IsTight`. -/
theorem hasNeckParametrices (hD : D.IsTight) : D.HasNeckParametrices := fun b => by
  obtain ⟨s₀, h0, h1⟩ := D.exists_neckParametrix_frozen hD b
  refine ⟨glSmall (2 * s₀ + 16), glSmall_pos _, fun k₀ hk hb b₀ hd hr => ?_⟩
  obtain ⟨A', hs⟩ := A.exists_shifted h.smooth.continuous h.sep D.disjoint h0
  exact ⟨s₀, A', hs.centre h, hs, hr, fun T hT n C hC => h1 A' hs (hs.centre h) k₀ hd.2.2 hk hb b₀ hd hr T hT n C hC⟩

end FillData

variable [T2Space Q] {om : SymplecticForm E Q} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

/-- **Propositions 4.7, 4.23 and 4.25 for small sets of parameters**: for good data with short sections every parameter `q ∈ O` with
`a = 0` which is fixed by the automorphisms lies in a set `O' ⊆ O` with the estimates at all its smooth points. -/
theorem GoodData.UniformizingDomain.exists_subset_crSectionEstimates {α : StableMap om m 3 (δ 0)} {D : GoodData α}
    {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β} {hT : SmallDiskStructure.TorusConstituents α.dom}
    (V : D.UniformizingDomain o hβ hT) (hS : D.IsTightShort J) (hR : D.IsWithinExpRadius) {q : D.ParSp 0} (hqV : q ∈ V.W)
    (hq : (D.finPart 0 q).1 = 0) (hfix : ∀ g : StableMap.Iso α α, D.act g q = q) :
    ∃ V' : D.UniformizingDomain o hβ hT, V'.W ⊆ V.W ∧ q ∈ V'.W ∧ V'.CRSectionEstimates hS.short :=
  V.exists_crSectionEstimates hS hR (FillData.hasNeckParametrices (GoodData.isTight_fillTight hβ hS)) hqV hq hfix

/-- **Every stable map belongs to a lifted family with the estimates of Chapter 4**: the filled section is regularizing, and at every
smooth point of `O` the statements of Propositions 4.23 and 4.25 hold. -/
theorem exists_liftedChart_estimates [CompactSpace Q] (h213 : Theorem_2_13 Unit .exponential)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) (J : AlmostComplexStructure E Q)
    (γ : StableMap om m 3 (δ 0)) : ∃ (B : LiftedChart om m δ J) (x : B.V.Space), B.V.CRSectionEstimates B.short ∧
      Nonempty (StableMap.Iso γ (GoodData.fam B.hT (GoodData.UniformizingDomain.par x))) :=
  exists_liftedChart_crSectionEstimates h213 h0 hmono hlt J
    (fun _ _ hS => FillData.hasNeckParametrices (GoodData.isTight_fillTight _ hS)) γ

end GWMemoir.General
