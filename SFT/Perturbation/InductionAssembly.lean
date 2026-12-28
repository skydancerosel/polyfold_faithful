import SFT.Perturbation.InductionWithData
import SFT.Perturbation.InductionSolutions
import SFT.Perturbation.InductionPropagates
import SFT.Perturbation.CollarExistsMain
import SFT.Perturbation.UniqueSurfacesFinal
import SFT.Perturbation.PieceFormsPushMaps
import SFT.Perturbation.StraightMembers
import SFT.Perturbation.ProductFormulaMain
import SFT.Perturbation.ProductPositionOnto
import SFT.Perturbation.ProductsCompactOf
import SFT.Building.InterleaveAssembly
import SFT.Perturbation.ModuliCompactOf

/-!
# Consistent perturbations exist

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, 5.4, 5.5.

`Q` is closed, of dimension `2 n - 1` with `n ≥ 2`. The eight statements `StepStatements R` of the induction step hold for every representative `R` of `∂̄_J̃`. So the compactness theorem for connected holomorphic buildings, `SFTCompactness δ`, is the only hypothesis. It is proved for `2 ≤ n` in `SFT/Compactness/CompactnessTheorem.lean` (`sftCompactness`); the statement without it is `exists_consistentPerturbation_of_closed` in `SFT/Invariance/CompactnessTheoremCorollaries.lean`.
Here it is kept as a hypothesis. It follows from `PubCompactness J`, the theorem of Bourgeois, Eliashberg, Hofer, Wysocki and Zehnder with the convergence as defined there (`sftCompactness_of`); the statements of this file with that hypothesis are in `PubCompactnessPerturbation.lean`.
The relation to the text is explained in `SFT/Building/CompactnessHypothesis.lean`, c1 to c7. A weight sequence `δ` exists if and only if all periodic orbits are non-degenerate, so this is assumed as well.

* **`stepStatements`**: the statements of the induction step.
* **`exists_perturbationData_of_compactness`**: with `SFTCompactness δ` all data of the induction exist, `PerturbationData`.
* **`exists_consistentPerturbation_of_compactness`**: every representative of `∂̄_J̃` has a consistent perturbation.

*Where the parts are proved.*

| statement of the step | from |
|---|---|
| `CollarExists`, `CollarSolutions` | `nearDecompositionCont`, `uniqueNearId`, `hasPieceForms`, `hasStraightMembers` |
| `CollarUnique`, `CollarPropagates`, `CoherentDiscsExist` | `uniqueEndsNearId`, `nearDecompositionCont`, `exists_onePieceEnds` |
| `ProductFormulaNear`, `ProductsReducedOnto` | `uniqueNearId` |
| `ProductsCompact` | `piecesInterleaveOne` |
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- **The statements of the induction step** hold for all keys of the parts, if the keys satisfy the conditions along the faces and the limits of the parts can be interleaved, for `Q` of dimension `2 n - 1`, `n ≥ 2`. -/
theorem stepStatements_of {K : Type} [PartKeys δ K] (hn : 2 ≤ n) (R : CRRep δ) (hK : KeysAlongFaces K R) (hI : KeysInterleave δ K) : StepStatements K R := by
  have h1 : CollarExists K R := collarExists_of R (fun p _ V db hd hV => (nearDecompositionCont p hd hV).toId) (fun p => uniqueNearId p) (fun p => hasPieceForms p) hasStraightMembers
  have h2 : CollarUnique K R := collarUnique R
  have hP : ProductFormulaNear K R := productFormulaNear_of fun p => uniqueNearId p
  exact
    { collar := h1
      unique := h2
      propagates := collarPropagates_of (fun p _ db _ _ _ => uniqueEndsNearId p db) (fun p _ _ _ hd hV => nearDecompositionCont p hd hV) fun X _ d => hasStraightMembers X d
      solutions := collarSolutions_of hn hP h1 h2
      product := hP
      onto := productsReducedOnto_of_productFormulaNear hK hP
      compact := productsCompact_of_interleave R hI
      discs := coherentDiscsExist R }

/-- **The statements of the induction step** hold for the classes of buildings, for `Q` of dimension `2 n - 1`, `n ≥ 2`. -/
theorem stepStatements (hn : 2 ≤ n) (R : CRRep δ) : StepStatements (BClass H) R := stepStatements_of hn R (keysAlongFaces_class R) (piecesInterleave δ).keys

/-- **All data of the induction from the compactness theorem** for connected holomorphic buildings: for each class the sets `U ⊆ U⁺`, the functor `Λ_a` and the field of discs, with the conditions (I1)–(I6). -/
theorem exists_perturbationData_of_compactness (hn : 2 ≤ n) (hc : SFTCompactness δ) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) :
    ∃ 𝒟 : BClass H → ClassData δ, PerturbationData R 𝒟 :=
  exists_perturbationData hn (moduliCompact_of_sftCompactness hn hc) R hR (stepStatements hn R)

/-- **Consistent perturbations exist**, by the compactness theorem for connected holomorphic buildings: every representative of `∂̄_J̃` has a consistent perturbation over an open neighbourhood of the holomorphic buildings. Orientations are not part of this statement. The fields of discs and the compact sets of the construction are kept in `exists_perturbationData_of_compactness`. -/
theorem exists_consistentPerturbation_of_compactness (hn : 2 ≤ n) (hc : SFTCompactness δ) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) :
    ∃ (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0), ConsistentPerturbation R 𝒰 Λ :=
  let ⟨_, h⟩ := exists_perturbationData_of_compactness hn hc R hR
  ⟨_, _, h.consistent hn hR⟩

end SFT
