import SFT.Invariance.BlockPosition
import SFT.Invariance.BlockStepOne
import SFT.Invariance.BlockStepSeveral

/-!
# The homology over `ħ` does not depend on the perturbation: the reduction to five statements

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 to 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 to 18.

The steps `BlockStep R b` of the recursion for the buildings with a marked sphere follow from three statements on the multisections:

* `SphereOver R`: the functor `Λ ∘ r_q`, where `r_q` replaces the marked sphere by the constant one with the value `q`, is a multisection which does not perturb on the marked sphere, if `Λ` is one.
* `SphereGeneralPos R`: `Λ ∘ r_q` is in general position at the solutions with one floor, if `Λ` is in general position and `q` is a regular value of the marked sphere.
* `ProductGeneralPos R b`: a functor which is the product of the values at the parts of the blocks is in general position. This follows from `HasSpherePairs δ` and `HasProductSupports R` (`productGeneralPos_of`).

Results:
* `viaSphereStep_of_sphereOver`: the data for `Λ₀ ∘ r_q`, from `SphereOver R`.
* `blockStep_of_parts`: the step for every class.
* **`exists_hbarHomologyEquiv_of_parts`**: from `SphereOver R`, `SphereGeneralPos R`, `HasSpherePairs δ`, `HasProductSupports R` and the sign rule `HasBlockUnions`, the homology rings over `ħ` of two perturbations are isomorphic.

**What is assumed** in the last theorem, besides the data which it names: these five statements are hypotheses, and they are not proved in this file.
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

/-- **The functor `Λ ∘ r_q`**, a statement: if `Λ` is a multisection over the open set `𝒰` of buildings with a marked sphere which does not perturb on the marked sphere, then so is `Λ ∘ r_q` over the preimage of `𝒰`. -/
def SphereOver (R : CRRep δ) : Prop :=
  ∀ {𝒰 : Set (BldSpace δ)}, IsOpen 𝒰 → 𝒰 ⊆ markedSet δ → ∀ (q : Q) {Λ : FormSpace δ → ℚ≥0}, (sphereClass R).IsOver (R.over 𝒰) (pullΛ R Λ) → (sphereClass R).IsOver (R.over (viaU q 𝒰)) (pullΛ R (viaSphere q Λ))

/-- **General position for `Λ ∘ r_q`**, a statement: if `Λ` is in general position over `𝒰` and `q` is a regular value of the marked sphere on the solutions with one floor, then `Λ ∘ r_q` is in general position at the solutions with one floor. -/
def SphereGeneralPos (R : CRRep δ) : Prop :=
  ∀ {𝒰 : Set (BldSpace δ)}, IsOpen 𝒰 → 𝒰 ⊆ markedSet δ → ∀ (q : Q) {Λ : FormSpace δ → ℚ≥0}, (sphereClass R).IsOver (R.over 𝒰) (pullΛ R Λ) → (∀ x, R.g x ∈ 𝒰 → 0 < pullΛ R Λ (R.F x) → IsInGeneralPositionAt R.F (pullΛ R Λ) x) → IsSphereRegular R 𝒰 Λ q →
    ∀ x, R.g x ∈ viaU q 𝒰 → floors δ (R.g x) = 0 → 0 < pullΛ R (viaSphere q Λ) (R.F x) → IsInGeneralPositionAt R.F (pullΛ R (viaSphere q Λ)) x

/-- **General position for a product**, a statement for the class `b`: a multisection over an open set of blocks of the class `b` with one floor, which is the product of the values of the earlier data at the parts `b_i ⊔ c`, is in general position. -/
def ProductGeneralPos (R : CRRep δ) (b : BClass H) : Prop :=
  letI := markedDataKeys δ
  ∀ 𝒟 : Position × BClass H → ClassData δ, EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H) → EarlierInv R 𝒟 b →
    ∀ {W : Set (BldSpace δ)}, IsOpen W → (∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ W → ∃ (h : α.IsMarked) (ht : α.data.top = 0), α.cls = b ∧ ∀ i, i ≠ sphereIdx h → buildingClass δ (comp h ht i) ∈ (𝒟 (.block, (comp h ht i).cls)).Up) →
    ∀ {Λ : FormSpace δ → ℚ≥0}, (sphereClass R).IsOver (R.over W) (pullΛ R Λ) → (∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ W → IsBlockProductFor 𝒟 Λ h ht) →
    ∀ x, R.g x ∈ W → 0 < pullΛ R Λ (R.F x) → IsInGeneralPositionAt R.F (pullΛ R Λ) x

variable {R : CRRep δ} {b : BClass H}

/-- **The data for `Λ₀ ∘ r_q`**, from `SphereOver R`: the collar formula, the discs and the continuity of `r_q` are proved. -/
theorem viaSphereStep_of_sphereOver (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (h₃ : SphereOver R) {𝒟 : Position × BClass H → ClassData δ} (hne : ¬ Position.Empty δ .block b)
    (hE : letI := markedDataKeys δ; EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hI : EarlierInv R 𝒟 b) : ViaSphereStep R 𝒟 b :=
  have hc := moduliCompact hn δ
  viaSphereStep hn hc hR hne hE hI continuousOn_setSphereClass isOpen_viaU h₃ (fun _ hp _ q _ hs h => isCollar_viaSphere hn hc hE hI hp hs q h)
    fun _ hp _ q _ _ hs hW hpW h => isCoherent_discVia hn hc hE hI hp hs q hW hpW h

/-- **General position for the products**, from the partners of the charts for the replacement of the marked sphere and the local form of the branches of a product. -/
theorem productGeneralPos_of (hpairs : HasSpherePairs δ) (hsupp : HasProductSupports R) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hb : 2 < b.numParts) : ProductGeneralPos R b := by
  have hb' : Multiset.card b.1.1 ≠ 2 := fun h => by
    have h1 : b.numParts = 2 := h
    omega
  exact fun _ hE hI _ hW hWm _ hover hprod => generalPos_blockΛ hpairs hsupp hn (moduliCompact hn δ) hR hE hI hb' hW hWm hover hprod

/-- **The step of the recursion for every class**, from the three statements on the multisections. -/
theorem blockStep_of_parts (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (h₃ : SphereOver R) (hg : SphereGeneralPos R) (hp : 2 < b.numParts → ProductGeneralPos R b) : BlockStep R b := by
  rcases le_or_gt b.numParts 2 with hb | hb
  · exact blockStep_of_small hn hR hb h₃ hg
  · exact blockStep_of_several hn hR hb (hp hb) fun hne _ hE hI => viaSphereStep_of_sphereOver hn hR h₃ hne hE hI

end Statements

/-- **The homology over `ħ` does not depend on the perturbation, from five statements.** The data and the conclusion are those of `exists_hbarHomologyEquiv_of_blockStep`. The hypotheses are:
* `SphereOver R`: the functor `Λ ∘ r_q` is a multisection;
* `SphereGeneralPos R`: the general position of `Λ ∘ r_q` at a regular value `q` of the marked sphere;
* `HasSpherePairs δ`: every chart which is adapted to the marked sphere has a partner at the building with a constant marked sphere;
* `HasProductSupports R`: the branches of a product over the components are locally unions of branches of the factors;
* the sign rule `HasBlockUnions` for unions with a common marked sphere, for the orientations `repOr hn hR 𝔉`. -/
theorem exists_hbarHomologyEquiv_of_parts [Nonempty Q] (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) :
    ∃ K : ℝ≥0, ∀ (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
      (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α)
      (_ : SphereOver R) (_ : SphereGeneralPos R) (_ : HasSpherePairs δ) (_ : HasProductSupports R)
      (_ : ∀ (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0), MarkedPerturbation R (unionU 𝒟₀) (unionΛ 𝒟₀) (unionU 𝒟₁) (unionΛ 𝒟₁) 𝒰 Λ → HasBlockUnions R 𝒰 Λ (repOr hn hR 𝔉)),
      ∃ (S₀ : CountSigns R (unionU 𝒟₀) (unionΛ 𝒟₀) (czParity J) 𝔉.basePoint) (S₁ : CountSigns R (unionU 𝒟₁) (unionΛ 𝒟₁) (czParity J) 𝔉.basePoint), S₀.sgn = signOf (repOr hn hR 𝔉) ∧ S₁.sgn = signOf (repOr hn hR 𝔉) ∧
        ∃ (b₀ : BoundaryIdentity hN (S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
          (b₁ : BoundaryIdentity hN (S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
          (k₀ : (S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K)
          (k₁ : (S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K),
          Nonempty ((((S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hbarHam hN dec (RigidCount.hamiltonian_mul_self _ hN b₀ dec)).toHat k₀).hbarHomology ≃ₐ[Weyl.HbarT]
            (((S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hbarHam hN dec (RigidCount.hamiltonian_mul_self _ hN b₁ dec)).toHat k₁).hbarHomology) := by
  obtain ⟨K, hK⟩ := exists_hbarHomologyEquiv_of_blockStep J hn hN
  exact ⟨K, fun δ R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 dec h₃ hg hpairs hsupp hU => hK δ R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 dec (fun _ hb => blockStep_of_small hn hR hb h₃ hg) (fun _ _ => blockStep_of_parts hn hR h₃ hg fun hb => productGeneralPos_of hpairs hsupp hn hR hb) hU⟩

end SFT

/-! The statement is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/
run_cmd
  for n in ["exists_hbarHomologyEquiv_of_parts"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
