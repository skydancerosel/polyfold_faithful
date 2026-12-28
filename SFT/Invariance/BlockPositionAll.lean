import SFT.Invariance.SpherePairs
import SFT.Invariance.SpherePairMain
import SFT.Invariance.BlockPositionSupports

/-!
# General position for the products over the components, without further hypotheses

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 14, 15 and 18.

* **`hasSpherePairs`**: every chart which is adapted to the marked sphere has a partner at the building with another constant map on the marked sphere.
* **`generalPos_block`**: general position for the product `Λ`, from `generalPos_blockΛ`, `hasSpherePairs` and `hasProductSupports`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData RetractBundle Building Polyfold.SBLocalization StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ}

/-- The replacement of the values on the marked sphere is a map between the charts which carries `Λ ∘ r_q` to `Λ`. -/
theorem hasSpherePairMaps : HasSpherePairMaps δ := fun _ _ hX hA _ hq _ u1 u2 u3 u4 F D₂ => ⟨hX.spherePair hq u1 u2 u3 u4 F D₂ hA, rfl, fun Λ => hX.carries_spherePair hq u1 u2 u3 u4 F D₂ hA Λ⟩

/-- **Every chart which is adapted to the marked sphere has a partner.** -/
theorem hasSpherePairs : HasSpherePairs δ := hasSpherePairs_of_maps hasSpherePairMaps

attribute [local instance] markedDataKeys

/-- **General position for the products over the components** (Eliashberg–Givental–Hofer, 2.3 and 2.4), for a key whose earlier keys satisfy the conditions. -/
theorem generalPos_block (hn : 2 ≤ n) (hc : ModuliCompact δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {𝒟 : Position × BClass H → ClassData δ} {b : BClass H}
    (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hinv : EarlierInv R 𝒟 b) (hb : Multiset.card b.1.1 ≠ 2)
    {W : Set (BldSpace δ)} (hW : IsOpen W) (hWm : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ W → ∃ (h : α.IsMarked) (ht : α.data.top = 0), α.cls = b ∧ ∀ i, i ≠ sphereIdx h → buildingClass δ (comp h ht i) ∈ (𝒟 (.block, (comp h ht i).cls)).Up)
    {Λ : FormSpace δ → ℚ≥0} (hover : (sphereClass R).IsOver (R.over W) (pullΛ R Λ)) (hprod : ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ W → IsBlockProductFor 𝒟 Λ h ht) :
    ∀ x, R.g x ∈ W → 0 < pullΛ R Λ (R.F x) → IsInGeneralPositionAt R.F (pullΛ R Λ) x := 
  generalPos_blockΛ hasSpherePairs (hasProductSupports R) hn hc hR h𝒟 hinv hb hW hWm hover hprod

end SFT
