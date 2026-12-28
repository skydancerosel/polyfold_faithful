import SFT.Perturbation.InductionAssembly
import SFT.Building.PubCompactness

/-!
# Consistent perturbations from the published form of the compactness theorem

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18.  Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Theorem 10.1.

`Q` is closed, of dimension `2 n - 1` with `n ≥ 2`.  In `InductionAssembly.lean` the hypothesis is `SFTCompactness δ`, with convergence in coordinates on the necks and exponential rates `δ₀` at the punctures.  By `sftCompactness_of` it follows from
`PubCompactness J`, with the convergence of [BEHWZ], 4.5 and 7.3.  This hypothesis does not depend on `δ` and contains no rates.  It holds by `orderedCompactness` (`SFT/Compactness/CompactnessTheorem.lean`) and `pubCompactness_of_ordered`;
the statement without a hypothesis on compactness is `exists_consistentPerturbation_of_closed` in `SFT/Invariance/CompactnessTheoremCorollaries.lean`.

* **`exists_perturbationData_of_pubCompactness`**, **`exists_consistentPerturbation_of_pubCompactness`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- **All data of the induction from the published form of the compactness theorem.** -/
theorem exists_perturbationData_of_pubCompactness (hn : 2 ≤ n) (hc : PubCompactness J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) :
    ∃ 𝒟 : BClass H → ClassData δ, PerturbationData R 𝒟 :=
  exists_perturbationData_of_compactness hn (sftCompactness_of hn hc δ) R hR

/-- **Consistent perturbations exist**, by the published form of the compactness theorem for connected holomorphic buildings, for every weight sequence `δ` and every representative of `∂̄_J̃`.  Orientations are not part of this statement. -/
theorem exists_consistentPerturbation_of_pubCompactness (hn : 2 ≤ n) (hc : PubCompactness J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) :
    ∃ (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0), ConsistentPerturbation R 𝒰 Λ :=
  exists_consistentPerturbation_of_compactness hn (sftCompactness_of hn hc δ) R hR

end SFT
