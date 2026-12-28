import SFT.Invariance.BlockPositionAll
import SFT.Invariance.BlockStepOne
import SFT.Invariance.BlockStepSeveral
import SFT.Invariance.SphereGeneralPos

/-!
# The homology over `ħ` does not depend on the perturbation: the reduction to the sign rule of a union

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 to 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 to 18.

* `viaSphereStep_all`: the data for the functor `Λ₀ ∘ r_q`, where `r_q` replaces the marked sphere by the constant one with the value `q`.
* **`blockStep`**: the step of the recursion for the buildings with a marked sphere, for every class `b`.
* **`exists_markedData_blockInv`**: between the data of two perturbations there are data for the buildings with a marked sphere which satisfy `BlockInv` at every key `(block, b)` which is not empty.
* **`exists_expRel_of_blockUnions`**: from the sign rule `HasBlockUnions`, the Hamiltonians of two perturbations are related by one exponential (`Weyl.WHat.ExpRel`), so their homology rings over `ħ` are isomorphic.

**What is proved**: the first three statements have no hypotheses besides `2 ≤ n`, the choice of the representative `R` of `∂̄_J̃` and the data which they name.

**What is still a hypothesis** in the last theorem, besides the data which it names: the sign rule `HasBlockUnions` for the orientations `repOr hn hR 𝔉`, for every perturbation of the buildings with a marked sphere between the two perturbations. It is not proved in this file. By `exists_markedData_blockInv` and `MarkedData.markedPerturbation` there are such perturbations, so the hypothesis is not empty. The sign rule is proved for them in `UnionBlockRule` (`hasBlockUnions_repOr`), and the theorem without this hypothesis is in `HbarInvarianceTheorem`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff NNRat NNReal
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation SFT.Orientation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q]

section Step

variable [HasProperEmbedding E Q] {δ : WeightSequence J} {R : CRRep δ} {b : BClass H}

/-- **The data for `Λ₀ ∘ r_q`**: the statement `ViaSphereStep`, if the data of the earlier keys are good and the earlier blocks satisfy `BlockInv`. -/
theorem viaSphereStep_all (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {𝒟 : Position × BClass H → ClassData δ} (hne : ¬ Position.Empty δ .block b)
    (hE : letI := markedDataKeys δ; EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hI : EarlierInv R 𝒟 b) : ViaSphereStep R 𝒟 b :=
  have hc := moduliCompact hn δ
  viaSphereStep hn hc hR hne hE hI continuousOn_setSphereClass isOpen_viaU (fun h𝒰 _ q _ hΛ => isOver_viaSphere h𝒰 q hΛ) (fun _ hp _ q _ hs h => isCollar_viaSphere hn hc hE hI hp hs q h)
    fun _ hp _ q _ _ hs hW hpW h => isCoherent_discVia hn hc hE hI hp hs q hW hpW h

/-- **The step of the recursion for the buildings with a marked sphere**, for every class `b`. -/
theorem blockStep (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (b : BClass H) : BlockStep R b := by
  rcases le_or_gt b.numParts 2 with hb | hb
  · exact blockStep_of_small hn hR hb (fun h𝒰 _ q _ hΛ => isOver_viaSphere h𝒰 q hΛ) fun h𝒰 _ _ _ hΛ hgp hq => generalPos_viaSphere hn hR h𝒰 hΛ hgp hq
  · have hb' : Multiset.card b.1.1 ≠ 2 := fun h => by
      have h1 : b.numParts = 2 := h
      omega
    exact blockStep_of_several hn hR hb (fun _ hE hI _ hW hWm _ hover hprod => generalPos_block hn (moduliCompact hn δ) hR hE hI hb' hW hWm hover hprod) fun hne _ hE hI => viaSphereStep_all hn hR hne hE hI

/-- **The data for the buildings with a marked sphere, with the conditions on the blocks**, between the data `𝒟₀` of a perturbation below the sphere and the data `𝒟₁` of a perturbation above it. -/
theorem exists_markedData_blockInv (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {𝒟₀ 𝒟₁ : BClass H → ClassData δ} (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) :
    ∃ 𝒟 : Position × BClass H → ClassData δ, MarkedData R 𝒟₀ 𝒟₁ 𝒟 ∧ letI := markedDataKeys δ; ∀ b : BClass H, ¬ DataKeys.IsEmpty (δ := δ) ((Position.block, b) : Position × BClass H) → BlockInv R 𝒟 b :=
  exists_blockData_of_step (moduliCompact hn δ) h₀ h₁ fun 𝒟 b => blockStep hn hR b 𝒟

end Step

/-- **The homology over `ħ` does not depend on the perturbation, from the sign rule of a union.** The data and the conclusion are those of `exists_expRel_of_blockStep`; the steps of the recursion are proved (`blockStep`).

One statement is a hypothesis here: the sign rule `HasBlockUnions` for unions with a common marked sphere, for the orientations `repOr hn hR 𝔉`, at the rigid blocks of each perturbation between `𝒟₀` and `𝒟₁`. It is proved in `UnionBlockRule` (`hasBlockUnions_repOr`); the theorem without this hypothesis is `exists_expRel_perturbation` in `HbarInvarianceTheorem`. The data `R`, `𝒟₀`, `𝒟₁`, `𝔉`, `dec` exist by `exists_homologyData`. -/
theorem exists_expRel_of_blockUnions [Nonempty Q] (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) :
    ∃ K₀ : ℝ≥0, ∀ K ≥ K₀, ∀ (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
      (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α)
      (_ : ∀ (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0), MarkedPerturbation R (unionU 𝒟₀) (unionΛ 𝒟₀) (unionU 𝒟₁) (unionΛ 𝒟₁) 𝒰 Λ → HasBlockUnions R 𝒰 Λ (repOr hn hR 𝔉)),
      ∃ (S₀ : CountSigns R (unionU 𝒟₀) (unionΛ 𝒟₀) (czParity J) 𝔉.basePoint) (S₁ : CountSigns R (unionU 𝒟₁) (unionΛ 𝒟₁) (czParity J) 𝔉.basePoint), S₀.sgn = signOf (repOr hn hR 𝔉) ∧ S₁.sgn = signOf (repOr hn hR 𝔉) ∧
        ∃ (b₀ : BoundaryIdentity hN (S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
          (b₁ : BoundaryIdentity hN (S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
          (k₀ : (S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K)
          (k₁ : (S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K),
          Weyl.WHat.ExpRel (holMons δ) (((S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hbarHam hN dec (RigidCount.hamiltonian_mul_self _ hN b₀ dec)).toHat k₀)
          (((S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hbarHam hN dec (RigidCount.hamiltonian_mul_self _ hN b₁ dec)).toHat k₁) := by
  obtain ⟨K₀, hK⟩ := exists_expRel_of_blockStep J hn hN
  exact ⟨K₀, fun K hK₀ δ R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 dec hU => hK K hK₀ δ R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 dec (fun b _ => blockStep hn hR b) (fun b _ => blockStep hn hR b) hU⟩

end SFT

/-! The statement is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/
run_cmd
  for n in ["exists_expRel_of_blockUnions"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
