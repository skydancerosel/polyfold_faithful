import SFT.Invariance.MarkedDataExists
import SFT.Invariance.MarkedOfData
import SFT.Invariance.OrderedCompactnessCorollaries

/-!
# A perturbation for the buildings with a marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 14 and 18.

* **`exists_markedPerturbation`**: between two perturbations which come from the induction over the classes (`PerturbationData`) there is a perturbation for the buildings with a marked sphere, `MarkedPerturbation`;
* `exists_markedPerturbation_of_ordered`: the same from the compactness theorem for ordered buildings, `orderedCompactness` in `SFT/Compactness/CompactnessTheorem.lean`.

Orientations are not part of these statements.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- **A perturbation for the buildings with a marked sphere exists** between the perturbations which are given by the data `𝒟₀` and `𝒟₁`. `Q` has the dimension `2 n - 1`, `n ≥ 2`. -/
theorem exists_markedPerturbation (hn : 2 ≤ n) (hc : ModuliCompact δ) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
    {𝒟₀ 𝒟₁ : BClass H → ClassData δ} (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) :
    ∃ (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0), MarkedPerturbation R (unionU 𝒟₀) (unionΛ 𝒟₀) (unionU 𝒟₁) (unionΛ 𝒟₁) 𝒰 Λ :=
  let ⟨_, h⟩ := exists_markedData hn hc R hR h₀ h₁
  h.exists_markedPerturbation h₀ h₁ hn hc hR

/-- **The same from the compactness theorem for ordered buildings**, `OrderedCompactness J`. This hypothesis is proved for `2 ≤ n`, `orderedCompactness` in `SFT/Compactness/CompactnessTheorem.lean`. -/
theorem exists_markedPerturbation_of_ordered (hn : 2 ≤ n) (hO : OrderedCompactness J) (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
    {𝒟₀ 𝒟₁ : BClass H → ClassData δ} (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) :
    ∃ (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0), MarkedPerturbation R (unionU 𝒟₀) (unionΛ 𝒟₀) (unionU 𝒟₁) (unionΛ 𝒟₁) 𝒰 Λ :=
  exists_markedPerturbation hn (moduliCompact_of_ordered hn hO δ) R hR h₀ h₁

end SFT
