import SFT.Building.PubFromOrdered
import SFT.Perturbation.InductionAssembly
import SFT.Invariance.PerturbationInvariance

/-!
# The results from the compactness theorem for ordered buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13, 14, 15 and 18.  Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.7, 1.8 and 2.2 to 2.4.
Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Theorem 10.1.

`Q` is closed, of dimension `2 n - 1` with `n ≥ 2`, with a stable Hamiltonian structure `(λ, ω)`, a compatible `J`, non-degenerate periodic orbits and a weight sequence `δ`.

**The compactness hypothesis** of all results of this file is `OrderedCompactness J`: each sequence of stable connected holomorphic buildings of genus `g` with `μ` ordered marked points and ordered free punctures, with bounded energy and bounded height, has a
subsequence which converges in the sense of 7.3 of the last reference to such a building.  This is Theorem 10.1 there, for non-degenerate periodic orbits; it is proved for `2 ≤ n` in `SFT/Compactness/CompactnessTheorem.lean` (`orderedCompactness`), and it is kept as a hypothesis here.  It depends on `J` only, and not on the weights.  It implies `SFTCompactness δ`
and the compactness of the spaces of stable holomorphic buildings for every weight sequence (`sftCompactness_of_ordered`, `moduliCompact_of_ordered`).

* **`exists_consistentPerturbation_of_ordered`**: consistent perturbations exist.
* **`exists_perturbation_hamiltonian_mul_self_of_ordered`**: there is a consistent perturbation such that `H H = 0` for each system of signs of it.
* **`exists_intertwines_of_ordered`**, **`exists_homologyEquiv_of_ordered`**: the comparison of two consistent perturbations.

**What is assumed besides**: the systems of signs (`CountSigns`, `BlockSigns`), that is, the results on orientations, and for the comparison the perturbation for the buildings with one marked sphere (`MarkedPerturbation`). For the perturbations of the induction all of them exist; the theorems without these hypotheses are in `SFT/Invariance/HamiltonianTheorem.lean`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff NNRat NNReal
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q]

/-! ## 1. Compactness and perturbations -/

omit [HasProperEmbedding E Q] in
/-- **The spaces of stable holomorphic buildings are compact**, for each type and each bound of the area, and for every weight sequence, by the compactness theorem for ordered buildings. -/
theorem moduliCompact_of_ordered (hn : 2 ≤ n) (hO : OrderedCompactness J) (δ : WeightSequence J) : ModuliCompact δ :=
  moduliCompact_of_sftCompactness hn (sftCompactness_of_ordered hn hO δ)

/-- **All data of the induction over the classes**, by the compactness theorem for ordered buildings. -/
theorem exists_perturbationData_of_ordered (hn : 2 ≤ n) (hO : OrderedCompactness J) (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) :
    ∃ 𝒟 : BClass H → ClassData δ, PerturbationData R 𝒟 :=
  exists_perturbationData_of_compactness hn (sftCompactness_of_ordered hn hO δ) R hR

/-- **Consistent perturbations exist.**  Let `Q` be closed of dimension `2 n - 1`, `n ≥ 2`, let `δ` be a weight sequence and `R` a representative of the class of `∂̄_J̃`.
Assumed: `OrderedCompactness J`, the compactness theorem, which is `orderedCompactness` in `SFT/Compactness/CompactnessTheorem.lean`.  The non-degeneracy of the periodic orbits is a consequence of the existence of `δ`.  Orientations are not part of this statement. -/
theorem exists_consistentPerturbation_of_ordered (hn : 2 ≤ n) (hO : OrderedCompactness J) (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) :
    ∃ (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0), ConsistentPerturbation R 𝒰 Λ :=
  exists_consistentPerturbation_of_compactness hn (sftCompactness_of_ordered hn hO δ) R hR

/-! ## 2. The Hamiltonian -/

/-- **`H H = 0`** for each consistent perturbation `Λ` of `∂̄_J̃` and each system `S` of signs of its linearized branches, where `H` is the generating series of the signed counts of the rigid curves.
Assumed: `OrderedCompactness J`, which holds by `orderedCompactness`, and the signs `S` with the properties in `CountSigns`, which are not constructed here. -/
theorem ConsistentPerturbation.hamiltonian_mul_self_of_ordered {δ : WeightSequence J} {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {bp : orbits H → Q} (h : ConsistentPerturbation R 𝒰 Λ) (S : CountSigns R 𝒰 Λ (czParity J) bp) (hn : 2 ≤ n)
    (hO : OrderedCompactness J) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) :
    S.hamiltonian h hn hR (moduliCompact_of_ordered hn hO δ) δ.isNondegenerate dec * S.hamiltonian h hn hR (moduliCompact_of_ordered hn hO δ) δ.isNondegenerate dec = 0 :=
  S.hamiltonian_mul_self h hn hR δ.isNondegenerate dec (moduliCompact_of_ordered hn hO δ)

/-- **There is a consistent perturbation `Λ` of `∂̄_J̃` such that `H H = 0` for each system `S` of signs of its linearized branches**, for all base points on the periodic orbits.
Assumed: `OrderedCompactness J`, which holds by `orderedCompactness`.  That there is a system of signs `S` for this `Λ` is not stated here; see `exists_hamiltonian_mul_self_eq_zero` in `SFT/Invariance/HamiltonianTheorem.lean`. -/
theorem exists_perturbation_hamiltonian_mul_self_of_ordered (hn : 2 ≤ n) (hO : OrderedCompactness J) (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) :
    ∃ (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (h : ConsistentPerturbation R 𝒰 Λ), ∀ (bp : orbits H → Q) (S : CountSigns R 𝒰 Λ (czParity J) bp) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α),
      S.hamiltonian h hn hR (moduliCompact_of_ordered hn hO δ) δ.isNondegenerate dec * S.hamiltonian h hn hR (moduliCompact_of_ordered hn hO δ) δ.isNondegenerate dec = 0 := by
  obtain ⟨𝒰, Λ, h⟩ := exists_consistentPerturbation_of_ordered hn hO δ R hR
  exact ⟨𝒰, Λ, h, fun bp S dec => h.hamiltonian_mul_self_of_ordered S hn hO hR dec⟩

/-! ## 3. Two perturbations -/

/-- **The count of the blocks intertwines the two Hamiltonians.**  There is a constant `K` which depends only on `Q`, `λ`, `ω`, `J`, with the following property.  Let `Λ₀`, `Λ₁` be consistent perturbations of `∂̄_J̃` with signs `S₀`, `S₁`, let `Λ` be a perturbation
for the buildings with one marked sphere which is given by `Λ₀` below and by `Λ₁` above the block, with signs `S` at a regular value `q₀` with `NoLowIndex`.  Then there is an even `N` in the second completion of the Weyl algebra, with monomials in `holMons`, such that `1 + N` is
invertible and `H₀ (1 + N) = (1 + N) H₁`; here `1 + N` is the generating series of the rigid blocks over `q₀`, for the signs `S` or `-S`.
Assumed: `OrderedCompactness J`, which holds by `orderedCompactness`; the perturbation `Λ` (`MarkedPerturbation`) and the signs `S₀`, `S₁`, `S`, which are not constructed here. -/
theorem exists_intertwines_of_ordered (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) :
    ∃ K : ℝ≥0, ∀ (bp : orbits H → Q) (hO : OrderedCompactness J) (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α)
      (𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)) (Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (q₀ : Q) (_ : NoLowIndex R 𝒰 Λ q₀) (hq : IsRegularValue R 𝒰 Λ q₀)
      (S₀ : CountSigns R 𝒰₀ Λ₀ (czParity J) bp) (S₁ : CountSigns R 𝒰₁ Λ₁ (czParity J) bp) (S : BlockSigns S₀.toBranchSigns S₁.toBranchSigns 𝒰 Λ q₀) (P : Set S2) (hP : P.ncard = 3),
      ∃ (b₀ : BoundaryIdentity hN (S₀.rigidCount h₀ hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_ordered hn hO δ) hN (indOdd_czParity hn hR))) (b₁ : BoundaryIdentity hN (S₁.rigidCount h₁ hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_ordered hn hO δ) hN (indOdd_czParity hn hR)))
        (k₀ : S₀.hamiltonian h₀ hn hR (moduliCompact_of_ordered hn hO δ) hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K) (k₁ : S₁.hamiltonian h₁ hn hR (moduliCompact_of_ordered hn hO δ) hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K)
        (hM : Weyl.Elementary (vars hN (czParity J)) K (holMons δ)) (N : Weyl.WHat (vars hN (czParity J)) K) (hf : Weyl.HasFactors (holMons δ) N),
        Weyl.Intertwines ((S₀.rigidCount h₀ hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_ordered hn hO δ) hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₀ b₀) ((S₁.rigidCount h₁ hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_ordered hn hO δ) hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₁ b₁) (Weyl.geomUnit hM hf) ∧
          ∃ S' : BlockSigns S₀.toBranchSigns S₁.toBranchSigns 𝒰 Λ q₀, (S' = S ∨ S' = S.neg) ∧ ∃ hK : (S'.blockCount h hn hR (moduliCompact_of_ordered hn hO δ) hN (hq.isGenericValue h hn hR)).toDecoWeight.PeriodBound K,
            (S'.blockCount h hn hR (moduliCompact_of_ordered hn hO δ) hN (hq.isGenericValue h hn hR)).series hN (wt (constSphere (H := H) q₀ hP (δ.δ 0).δ))⁻¹ dec hK = 1 + N := by
  obtain ⟨K, hK⟩ := exists_intertwines_of_marked J hn hN
  exact ⟨K, fun bp hO δ => hK bp δ (sftCompactness_of_ordered hn hO δ)⟩

/-- **The homology does not depend on the perturbation.**  In the situation of `exists_intertwines_of_ordered` the homology rings of the Hamiltonians of `Λ₀` and of `Λ₁` in the second completion are isomorphic, by an isomorphism which is linear over the powers of `ħ` and of `T`.
Assumed: `OrderedCompactness J`, which holds by `orderedCompactness`; the perturbation `Λ` for the buildings with one marked sphere and the signs `S₀`, `S₁` and `S`, which are not constructed here.  It is not shown that the isomorphism is independent of `Λ`, `q₀` and `S`.  `λ`, `ω`, `J`, `δ`, `R` and the base points are fixed. -/
theorem exists_homologyEquiv_of_ordered (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) :
    ∃ K : ℝ≥0, ∀ (bp : orbits H → Q) (hO : OrderedCompactness J) (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α)
      (𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)) (Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (_ : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (q₀ : Q) (_ : NoLowIndex R 𝒰 Λ q₀) (_ : IsRegularValue R 𝒰 Λ q₀)
      (S₀ : CountSigns R 𝒰₀ Λ₀ (czParity J) bp) (S₁ : CountSigns R 𝒰₁ Λ₁ (czParity J) bp) (_ : BlockSigns S₀.toBranchSigns S₁.toBranchSigns 𝒰 Λ q₀),
      ∃ (b₀ : BoundaryIdentity hN (S₀.rigidCount h₀ hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_ordered hn hO δ) hN (indOdd_czParity hn hR))) (b₁ : BoundaryIdentity hN (S₁.rigidCount h₁ hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_ordered hn hO δ) hN (indOdd_czParity hn hR)))
        (k₀ : S₀.hamiltonian h₀ hn hR (moduliCompact_of_ordered hn hO δ) hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K) (k₁ : S₁.hamiltonian h₁ hn hR (moduliCompact_of_ordered hn hO δ) hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K),
        ((S₀.rigidCount h₀ hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_ordered hn hO δ) hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₀ b₀).IsoOverHT ((S₁.rigidCount h₁ hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_ordered hn hO δ) hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₁ b₁) := by
  obtain ⟨K, hK⟩ := exists_homologyEquiv_of_marked J hn hN
  exact ⟨K, fun bp hO δ => hK bp δ (sftCompactness_of_ordered hn hO δ)⟩

end SFT
