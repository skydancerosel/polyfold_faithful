import SFT.Hamiltonian.HbarTheorem
import SFT.Invariance.BlockRecursion
import SFT.Invariance.HbarPerturbationInvariance

/-!
# The homology over `ħ` of a closed stable Hamiltonian manifold does not depend on the perturbation: the reduction

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 to 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 to 18.

Let `Q` be a closed manifold of dimension `2n - 1`, `2 ≤ n`, with a stable Hamiltonian structure whose periodic orbits are non-degenerate, and let `J` be a compatible complex structure on `ker λ`.

* `BlockStep R b`: the step of the recursion for the buildings of the class `b` with a marked sphere: there are data for the key `(block, b)` with the conditions `BlockInv`, if there are such data for the earlier keys.
* `HasBlockUnions R 𝒰 Λ o`: the sign rule `IsBlockUnion` for the orientations `o` at the rigid blocks over the regular values of a perturbation `(𝒰, Λ)` of the buildings with a marked sphere.
* `exists_signs_of_floors_blockSignOf`: the signs of the orientations `limDeco` have all properties, and at the blocks they are `blockSignOf`.
* **`exists_expRel_of_blockStep`**: from `BlockStep` for all classes and from `HasBlockUnions` for the orientations `limDeco`, the Hamiltonians of two perturbations are related by one exponential (`Weyl.WHat.ExpRel`), so their homology rings over `ħ` are isomorphic.

**What is assumed** in the last theorem, besides the data which it names: the step `BlockStep` for the classes with at most one component besides the marked sphere, the step for the other classes, and the sign rule `HasBlockUnions`. Nothing else is assumed: compactness, the gluing relation of the orientations at two floors, the regular value `q₀`, and the product formula for the counts are proved.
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

section Statements

variable [HasProperEmbedding E Q] {δ : WeightSequence J}

open Classical in
/-- **The step of the recursion for the key `(block, b)`**, a statement: if the key is not empty, if the data `𝒟` of the earlier keys are good, and if the earlier blocks satisfy `BlockInv`, then there are data `D` for the key with which `BlockInv` holds at `b`. This is the hypothesis of `exists_blockData_of_step` at one class `b`. -/
def BlockStep (R : CRRep δ) (b : BClass H) : Prop :=
  letI := markedDataKeys δ
  ∀ 𝒟 : Position × BClass H → ClassData δ, ¬ DataKeys.IsEmpty (δ := δ) ((Position.block, b) : Position × BClass H) → EarlierGood R stdRho 𝒟 ((Position.block, b) : Position × BClass H) → EarlierInv R 𝒟 b →
    ∃ D : ClassData δ, StepData R stdRho 𝒟 ((Position.block, b) : Position × BClass H) D ∧ BlockInv R (Function.update 𝒟 (.block, b) D) b

/-- **The sign rule of a union at the rigid blocks**, a statement on the orientations `o`: for each value `q₀` of the marked sphere which is regular for `(𝒰, Λ)` and has no solutions of lower index over it, and for each map `Φ : Q → ℝᵐ`, `m = 2n - 1`, which is a linear isomorphism in the chart at `q₀`, the rule `IsBlockUnion` holds for `o` at the rigid blocks over `q₀`. -/
def HasBlockUnions (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {bp : orbits H → Q} (o : DecoOrientation hF bp) : Prop :=
  ∀ q₀ : Q, NoLowIndex R 𝒰 Λ q₀ → IsRegularValue R 𝒰 Λ q₀ → ∀ (m : ℕ) (Φ : Q → EuclideanSpace ℝ (Fin m)) (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) (ℓ : E ≃L[ℝ] EuclideanSpace ℝ (Fin m)), (∀ᶠ q in 𝓝 q₀, Φ q = ℓ (extChartAt 𝓘(ℝ, E) q₀ q)) →
    IsBlockUnion (czParity J) hΦ (fun β => IsRigidBlock R 𝒰 Λ q₀ β) o

variable {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {q₀ : Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}

/-- **The signs of `limDeco` have all properties, and at the blocks they are those of `blockSignOf`** for a map `Φ` which is a linear isomorphism in the chart at `q₀`. This is `exists_signs_of_floors` with the formula for the signs at the blocks. -/
theorem exists_signs_of_floors_blockSignOf (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
    (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ)
    (hq : NoLowIndex R 𝒰 Λ q₀) (hreg : IsRegularValue R 𝒰 Λ q₀) (hg : IsGluedFloors 𝔉.orbPar (fun _ => True) (repOr hn hR 𝔉)) :
    ∃ (S₀ : CountSigns R 𝒰₀ Λ₀ (czParity J) 𝔉.basePoint) (S₁ : CountSigns R 𝒰₁ Λ₁ (czParity J) 𝔉.basePoint), S₀.sgn = signOf (repOr hn hR 𝔉) ∧ S₁.sgn = signOf (repOr hn hR 𝔉) ∧
      ∃ (S : BlockSigns S₀.toBranchSigns S₁.toBranchSigns 𝒰 Λ q₀) (m : ℕ) (Φ : Q → EuclideanSpace ℝ (Fin m)) (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) (ℓ : E ≃L[ℝ] EuclideanSpace ℝ (Fin m)), (∀ᶠ q in 𝓝 q₀, Φ q = ℓ (extChartAt 𝓘(ℝ, E) q₀ q)) ∧ S.sgn = blockSignOf hΦ (repOr hn hR 𝔉) := by
  rw [← 𝔉.orbPar_eq]
  have hadd := indexAdditive hn hR (isTameFredholm_rep hn hR).1
  have hC := centreContinuous_all hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint
  obtain ⟨S₀, e₀⟩ := h₀.exists_countSigns hR hn hadd hg
  obtain ⟨S₁, e₁⟩ := h₁.exists_countSigns hR hn hadd hg
  obtain ⟨Φ, hΦ, hΦq⟩ := exists_contMDiff_eq_extChartAt (E := E) q₀
  let ℓ : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := toEuclidean
  have hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) ∞ fun q => ℓ (Φ q) := ℓ.contDiff.contMDiff.comp hΦ
  have hΨq : ∀ᶠ q in 𝓝 q₀, ℓ (Φ q) = ℓ (extChartAt 𝓘(ℝ, E) q₀ q) := hΦq.mono fun q hq => congrArg ℓ hq
  obtain ⟨B, eB, hB⟩ := h.exists_branchSigns hn hR hC hΨ hΨq h₀ h₁ hq hreg
  exact ⟨S₀, S₁, e₀, e₁, { B with
    above := isAboveProduct_of_gluing h hn hR h₀ hreg hΨ hΨq S₀.toBranchSigns B e₀ eB <| isGluedAbove_of_floors (q₀ := q₀) h hn hR h₀ _ hg (fun _ => trivial) (fun _ => trivial) fun hv hu M rv rβ => h.hasFloorGerm_upp h₀ h₁ hR hn hv hu M rv rβ
    below := isBelowProduct_of_gluing h hn hR h₁ hreg hΨ hΨq S₁.toBranchSigns B e₁ eB <| isGluedBelow_of_floors (q₀ := q₀) h hn hR h₁ _ hg (fun _ => trivial) (fun _ => trivial) fun hv hu M rβ ru => h.hasFloorGerm_low h₀ h₁ hR hn hv hu M rβ ru
    stokes := hB }, _, _, hΨ, ℓ, hΨq, eB⟩

end Statements

/-- **The homology over `ħ` does not depend on the perturbation, from the steps for the blocks and the sign rule of a union.** Let `𝒟₀`, `𝒟₁` be two results of the construction of the perturbations for the same `J`, weight sequence `δ` and representative `R` of `∂̄_J̃`, and let the frames `𝔉` be the same. Both Hamiltonians have the signs of the orientations `repOr hn hR 𝔉`; they lie in the second completion of the Weyl algebra, for all constants `K ≥ K₀`, where `K₀` depends only on `J`. Then `H₀` and `H₁` are related by one exponential, `H₀ U = U H₁` with `U = :e^F:` (`Weyl.WHat.ExpRel`). So the homologies of the differentials `[H₀, ·]`, `[H₁, ·]` on the algebra with the powers `ħ^g`, `g ≥ 0`, only, are isomorphic as algebras over the polynomials in `ħ` with real powers of `T` (`Weyl.WHat.ExpRel.isoOverHbar`).

Three statements are hypotheses here:
* `hs₁`: the step of the recursion for the classes with at most one component besides the marked sphere;
* `hs₂`: the step for the classes with at least two components besides the marked sphere;
* `hU`: the sign rule for unions with a common marked sphere, for the orientations `repOr hn hR 𝔉`, at the rigid blocks of each perturbation between `𝒟₀` and `𝒟₁`.

They are not proved in this file. The data `R`, `𝒟₀`, `𝒟₁`, `𝔉`, `dec` exist by `exists_homologyData`. -/
theorem exists_expRel_of_blockStep [Nonempty Q] (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) :
    ∃ K₀ : ℝ≥0, ∀ K ≥ K₀, ∀ (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
      (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α)
      (_ : ∀ b : BClass H, b.numParts ≤ 2 → BlockStep R b) (_ : ∀ b : BClass H, 2 < b.numParts → BlockStep R b)
      (_ : ∀ (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0), MarkedPerturbation R (unionU 𝒟₀) (unionΛ 𝒟₀) (unionU 𝒟₁) (unionΛ 𝒟₁) 𝒰 Λ → HasBlockUnions R 𝒰 Λ (repOr hn hR 𝔉)),
      ∃ (S₀ : CountSigns R (unionU 𝒟₀) (unionΛ 𝒟₀) (czParity J) 𝔉.basePoint) (S₁ : CountSigns R (unionU 𝒟₁) (unionΛ 𝒟₁) (czParity J) 𝔉.basePoint), S₀.sgn = signOf (repOr hn hR 𝔉) ∧ S₁.sgn = signOf (repOr hn hR 𝔉) ∧
        ∃ (b₀ : BoundaryIdentity hN (S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
          (b₁ : BoundaryIdentity hN (S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
          (k₀ : (S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K)
          (k₁ : (S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K),
          Weyl.WHat.ExpRel (holMons δ) (((S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hbarHam hN dec (RigidCount.hamiltonian_mul_self _ hN b₀ dec)).toHat k₀)
          (((S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hbarHam hN dec (RigidCount.hamiltonian_mul_self _ hN b₁ dec)).toHat k₁) := by
  obtain ⟨K₀, hK⟩ := exists_expRel_of_marked J hn hN
  refine ⟨K₀, fun K hK₀ δ R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 dec hs₁ hs₂ hU => ?_⟩
  have hc := moduliCompact hn δ
  refine (exists_blockData_of_step hc h₀ h₁ fun 𝒟 b => (le_or_gt b.numParts 2).elim (fun h => hs₁ b h 𝒟) fun h => hs₂ b h 𝒟).elim fun 𝒟 ⟨hD, hI⟩ => ?_
  have hM := hD.markedPerturbation h₀ h₁ hc (isTameFredholm_rep hn hR).1
  refine (hM.dense_regular hn hR hc hN).nonempty.elim fun q₀ ⟨hreg, hq⟩ => ?_
  refine (exists_signs_of_floors_blockSignOf hn hR (h₀.consistent hn hR) (h₁.consistent hn hR) hM hq hreg (isGluedFloors_limDeco hn hR 𝔉)).elim fun S₀ ⟨S₁, e₀, e₁, S, m, Φ, hΦ, ℓ, hΦq, eS⟩ => ?_
  exact ⟨S₀, S₁, e₀, e₁, hK K hK₀ 𝔉.basePoint δ R hR dec 𝒟₀ 𝒟₁ 𝒟 h₀ h₁ hD hI q₀ hq hreg S₀ S₁ S m Φ hΦ ℓ hΦq _ _ eS (hU _ _ hM q₀ hq hreg m Φ hΦ ℓ hΦq)⟩

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_signs_of_floors_blockSignOf", "exists_expRel_of_blockStep"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
