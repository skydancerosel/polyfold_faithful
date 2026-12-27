import SFT.Perturbation.InductionWithData
import SFT.Perturbation.InductionSolutions
import SFT.Perturbation.InductionPropagates
import SFT.Perturbation.CollarExistsMain
import SFT.Perturbation.DecompositionAllPieces
import SFT.Perturbation.StraightMembers
import SFT.Perturbation.ProductFormulaMain
import SFT.Perturbation.ProductPositionOnto
import SFT.Perturbation.ProductsCompactOf
import SFT.Perturbation.InterleaveSteps
import SFT.Perturbation.ModuliCompactOf

/-!
# Consistent perturbations: what is left to prove

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, 5.4, 5.5.

The eight statements `StepStatements R` of the induction step are derived here from the three statements `StepInputs R`, which are not proved.

* **`StepInputs R`**: the three statements.
* **`stepStatements_of`**: they give `StepStatements R`, for `n ≥ 2`.
* **`exists_perturbationData_of_inputs`**: with the compactness theorem `SFTCompactness δ` for connected holomorphic buildings they give all data of the induction, `PerturbationData`.
* **`exists_consistentPerturbation_of_inputs`**: so they give a consistent perturbation of every representative of `∂̄_J̃`.

*Which input is used for what.*

| statement of the step | inputs |
|---|---|
| `CollarExists` | `uniqueEnds`, `pieceForms` |
| `CollarUnique` | `uniqueEnds` |
| `CollarPropagates` | `uniqueEnds` |
| `CollarSolutions` | `uniqueEnds`, `pieceForms` |
| `ProductFormulaNear` | `uniqueEnds` |
| `ProductsReducedOnto` | `uniqueEnds` |
| `ProductsCompact` | `interleave` |
| `CoherentDiscsExist` | `uniqueEnds` |

*Statements which are not in the list, since they are proved or follow*: `HasStraightMembers` (`hasStraightMembers`), `UniqueNearId` (from `uniqueEnds`), `ProductFormulaNear` (from `UniqueNearId`), `NearDecompositionCont` (`nearDecompositionCont`), `HasPieceEnds` for one chart at each building (`exists_onePieceEnds`), `PiecesInterleave` (from `interleave`), `ModuliCompact` (from `SFTCompactness` and `interleave`).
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

/-- **The statements about buildings near a building `p`** from which the statements of the induction step follow. None of them is proved here. -/
structure StepInputs (R : CRRep δ) : Prop where
  /-- Two exact decompositions near the identity of one building near `p` have isomorphic pieces, and the isomorphisms respect the names of the ends. -/
  uniqueEnds : ∀ (p : Building H 3 (δ.δ 0).δ) (db : p.floorPieces → DiscFam δ), UniqueEndsNearId p db
  /-- The parameters of the pieces are sc-smooth functions of the point of the chart, and forms on the pieces are carried to forms on the building by strong bundle maps. -/
  pieceForms : ∀ (p : Building H 3 (δ.δ 0).δ) (db : p.floorPieces → DiscFam δ), HasPieceForms p db
  /-- Limits of the pieces of buildings with one floor are the parts of a limit of the buildings, for a common choice of the levels. -/
  interleave : PiecesInterleaveOne δ

/-- **The statements of the induction step from the open statements**, for `Q` of dimension `2 n - 1`, `n ≥ 2`. -/
theorem stepStatements_of (hn : 2 ≤ n) {R : CRRep δ} (I : StepInputs R) : StepStatements R := by
  have hU : ∀ (p : Building H 3 (δ.δ 0).δ) (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) → UniqueEndsNearId p db := fun p db _ _ _ => I.uniqueEnds p db
  have hU' : ∀ (p : Building H 3 (δ.δ 0).δ) (db : p.floorPieces → DiscFam δ), UniqueNearId p db := fun p db => (I.uniqueEnds p db).uniqueNearId
  have h1 : CollarExists R := collarExists_of R (fun p V db hd hV => (nearDecompositionCont p hd hV).toId) hU' I.pieceForms hasStraightMembers
  have h2 : CollarUnique R := collarUnique_of_uniqueNearId hU'
  have hP : ProductFormulaNear R := productFormulaNear_of hU'
  exact
    { collar := h1
      unique := h2
      propagates := collarPropagates_of hU (fun p _ _ hd hV => nearDecompositionCont p hd hV) fun X _ d => hasStraightMembers X d
      solutions := collarSolutions_of hn hP h1 h2
      product := hP
      onto := productsReducedOnto_of_productFormulaNear hP
      compact := productsCompact_of_interleave R I.interleave.interleave
      discs := coherentDiscsExist_of_uniqueEnds hU }

/-- **All data of the induction from the open statements** and the compactness theorem for connected holomorphic buildings: for each class the sets `U ⊆ U⁺`, the functor `Λ_a` and the field of discs, with the conditions (I1)–(I6). -/
theorem exists_perturbationData_of_inputs (hn : 2 ≤ n) (hc : SFTCompactness δ) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (I : StepInputs R) :
    ∃ 𝒟 : BClass H → ClassData δ, PerturbationData R 𝒟 :=
  exists_perturbationData hn (hc.moduliCompact hn I.interleave.interleave) R hR (stepStatements_of hn I)

/-- **Consistent perturbations from the open statements** and the compactness theorem for connected holomorphic buildings: every representative of `∂̄_J̃` has a consistent perturbation over an open neighbourhood of the holomorphic buildings. -/
theorem exists_consistentPerturbation_of_inputs (hn : 2 ≤ n) (hc : SFTCompactness δ) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (I : StepInputs R) :
    ∃ (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0), ConsistentPerturbation R 𝒰 Λ :=
  let ⟨_, h⟩ := exists_perturbationData_of_inputs hn hc R hR I
  ⟨_, _, h.consistent hn hR⟩

end SFT
