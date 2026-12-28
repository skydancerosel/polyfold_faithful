import SFT.Building.InterleaveAssembly
import SFT.Invariance.RegularValue
import SFT.Invariance.Scalars
import SFT.Invariance.SphereSign
import SFT.Invariance.CountSigns

/-!
# The homology does not depend on the perturbation

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14, 15 and 18.

Let `Λ₀`, `Λ₁` be two consistent perturbations of `∂̄_J̃` with signs `S₀`, `S₁`. Let `Λ` be a perturbation for the buildings with one marked sphere which is given by `Λ₀` below and by `Λ₁` above the block, with signs `S`, and `q₀` a regular value of the marked sphere.

* `BlockSigns.isNormalized`: the count of the blocks is normalized if the constant sphere has the count `1`; this holds for `S` or for `-S` (`BlockSigns.exists_positive`);
* **`exists_intertwines_of_marked`**: the count of the blocks is `U = 1 + N`, an even invertible element of the second completion of the Weyl algebra with `H₀ U = U H₁`;
* **`exists_homologyEquiv_of_marked`**: so `f ↦ U⁻¹ f U` gives an isomorphism of the homology rings of the two Hamiltonians, linear over the powers of `ħ` and of `T`.

*What is fixed*: `(λ, ω)`, `J`, the weights `δ`, the representative `R` of the bundle, the base points on the orbits and the orientations at the orbits.

*What is assumed*: compactness for connected buildings (`SFTCompactness`), which is proved for `2 ≤ n` in `SFT/Compactness/CompactnessTheorem.lean`; the perturbation `Λ`; the signs with their properties (`CountSigns`, `BlockSigns`). Regular values exist (`MarkedPerturbation.dense_regular`), but the signs are given for the chosen value. The signs `S₀` and `S₁` have to come from the same orientations at the orbits: see `BlockSigns` for an example where there is no `S`.

*What is not proved here*: that such `Λ` and `S` exist. For arbitrary consistent perturbations `Λ₀`, `Λ₁` this is not to be expected. For perturbations with the data of the induction (`PerturbationData`), which are extended from class to class, `Λ` exists by `exists_markedPerturbation` in `SFT/Invariance/MarkedExists.lean`, and the comparison without further hypotheses is `exists_homologyEquiv_perturbation` in `SFT/Invariance/HamiltonianTheorem.lean`. The element `U` depends on `Λ`, `q₀` and `S`, and it is not shown that the isomorphism of the homology is independent of them. Changes of `δ`, of `J` and of `(λ, ω)` are not treated here.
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
open ConsistentPerturbation (branchSum)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {bp : orbits H → Q} {q₀ : Q}

namespace BlockSigns

variable {S₀ : CurveSigns R 𝒰₀ Λ₀ (czParity J) bp} {S₁ : CurveSigns R 𝒰₁ Λ₁ (czParity J) bp} (S : BlockSigns S₀ S₁ 𝒰 Λ q₀)
  (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ)

include h in
/-- **The count of the blocks is normalized** if the constant sphere with the value `q₀` has the count `1`: it is the only rigid block without ends. -/
theorem isNormalized (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (hg : IsGenericValue R 𝒰 Λ q₀) {P : Set S2} (hP : P.ncard = 3)
    (hpos : ∀ d, S.count (constSphere q₀ hP (δ.δ 0).δ) d = 1) : (S.blockCount h hn hR hc hN hg).IsNormalized (constSphere q₀ hP (δ.δ 0).δ) :=
  h.isNormalized_blockCount hc hN hn hR hg _ hP fun d => (S.blockCount_apply h hn hR hc hN hg (h.isRigidBlock_constSphere hn hR q₀ hP) d).trans (hpos d)

end BlockSigns

/-- There are three points on the sphere. -/
theorem exists_ncard_eq_three : ∃ P : Set S2, P.ncard = 3 := by
  have : Infinite S2 := Infinite.of_injective zetaS.symm fun z w h => by
    have h1 := congrArg zetaS h
    rwa [zetaS.right_inv (by rw [zetaS_target]; trivial), zetaS.right_inv (by rw [zetaS_target]; trivial)] at h1
  obtain ⟨P, -, -, hP⟩ := (infinite_univ : (univ : Set S2).Infinite).exists_subset_ncard_eq 3
  exact ⟨P, hP⟩

/-- **The count of the blocks intertwines the two Hamiltonians.** There is a constant `K` which depends only on `Q`, `λ`, `ω`, `J`, with the following property. Let `Λ₀`, `Λ₁` be consistent perturbations of `∂̄_J̃` with signs `S₀`, `S₁`, let `Λ` be a perturbation for the buildings with a marked sphere which is given by `Λ₀` below and by `Λ₁` above the block, with signs `S` at a regular value `q₀`. Then there is an even `N` in the second completion of the Weyl algebra, with monomials in `holMons`, such that `1 + N` is invertible and

`H₀ (1 + N) = (1 + N) H₁`.

`1 + N` is the generating series of the rigid blocks over `q₀`, for the signs `S` or `-S`. -/
theorem exists_intertwines_of_marked (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) :
    ∃ K : ℝ≥0, ∀ (bp : orbits H → Q) (δ : WeightSequence J) (hS : SFTCompactness δ) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α)
      (𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)) (Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (q₀ : Q) (_ : NoLowIndex R 𝒰 Λ q₀) (hq : IsRegularValue R 𝒰 Λ q₀)
      (S₀ : CountSigns R 𝒰₀ Λ₀ (czParity J) bp) (S₁ : CountSigns R 𝒰₁ Λ₁ (czParity J) bp) (S : BlockSigns S₀.toBranchSigns S₁.toBranchSigns 𝒰 Λ q₀) (P : Set S2) (hP : P.ncard = 3),
      ∃ (b₀ : BoundaryIdentity hN (S₀.rigidCount h₀ hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_sftCompactness hn hS) hN (indOdd_czParity hn hR))) (b₁ : BoundaryIdentity hN (S₁.rigidCount h₁ hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_sftCompactness hn hS) hN (indOdd_czParity hn hR)))
        (k₀ : S₀.hamiltonian h₀ hn hR (moduliCompact_of_sftCompactness hn hS) hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K) (k₁ : S₁.hamiltonian h₁ hn hR (moduliCompact_of_sftCompactness hn hS) hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K)
        (hM : Weyl.Elementary (vars hN (czParity J)) K (holMons δ)) (N : Weyl.WHat (vars hN (czParity J)) K) (hf : Weyl.HasFactors (holMons δ) N),
        Weyl.Intertwines ((S₀.rigidCount h₀ hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_sftCompactness hn hS) hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₀ b₀) ((S₁.rigidCount h₁ hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_sftCompactness hn hS) hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₁ b₁) (Weyl.geomUnit hM hf) ∧
          ∃ S' : BlockSigns S₀.toBranchSigns S₁.toBranchSigns 𝒰 Λ q₀, (S' = S ∨ S' = S.neg) ∧ ∃ hK : (S'.blockCount h hn hR (moduliCompact_of_sftCompactness hn hS) hN (hq.isGenericValue h hn hR)).toDecoWeight.PeriodBound K,
            (S'.blockCount h hn hR (moduliCompact_of_sftCompactness hn hS) hN (hq.isGenericValue h hn hR)).series hN (wt (constSphere (H := H) q₀ hP (δ.δ 0).δ))⁻¹ dec hK = 1 + N := by
  obtain ⟨K, hK⟩ := exists_intertwines J hN (czParity J)
  refine ⟨K, fun bp δ hS R hR dec 𝒰₀ 𝒰₁ 𝒰 Λ₀ Λ₁ Λ h₀ h₁ h q₀ hq hg S₀ S₁ S P hP => ?_⟩
  have hc := moduliCompact_of_sftCompactness hn hS
  have hF := (isTameFredholm_rep hn hR).1
  have hadd := indexAdditive hn hR hF
  have b₀ := S₀.boundaryIdentity h₀ hn hR hF hN dec hc (indOdd_czParity hn hR) hadd
  have b₁ := S₁.boundaryIdentity h₁ hn hR hF hN dec hc (indOdd_czParity hn hR) hadd
  have a : ∀ {𝒰' : Set (BldSpace δ)} {Λ' : FormSpace δ → ℚ≥0} (h' : ConsistentPerturbation R 𝒰' Λ') {α : Building H 3 (δ.δ 0).δ}, IsRigid R 𝒰' Λ' α → maxHeight δ α.inv ≠ 0 := fun h' α hα => h'.maxHeight_ne_zero _ hα.1.1.1 hα.1.1.2
  have hg' := hg.isGenericValue h hn hR
  obtain ⟨S', hS', hpos⟩ := S.exists_positive h hn hR hP
  have key := hK K le_rfl bp δ hc _ _ (S'.blockCount h hn hR hc hN hg') (constSphere q₀ hP (δ.δ 0).δ) dec (fun α d hd => a h₀ (by_contra fun h1 => hd (if_neg h1))) (fun α d hd => a h₁ (by_contra fun h1 => hd (if_neg h1)))
    (h.isHol_blockCount hc hN hn hR hg' _) (S'.isNormalized h hn hR hc hN hg' hP hpos) b₀ b₁ (S'.blockBoundaryIdentity h h₀ h₁ hn hR hc hN hq hg' dec)
  obtain ⟨k₀, k₁, hM, hB, N, hf, e, i⟩ := key
  refine ⟨b₀, b₁, k₀, k₁, hM, N, hf, i, S', hS', hB, ?_⟩
  exact e

/-- **The homology does not depend on the perturbation.** In the situation of `exists_intertwines_of_marked` the homology rings of the Hamiltonians of `Λ₀` and of `Λ₁` in the second completion are isomorphic, by an isomorphism which is linear over the powers of `ħ` and of `T` (`Ham.IsoOverHT`). -/
theorem exists_homologyEquiv_of_marked (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) :
    ∃ K : ℝ≥0, ∀ (bp : orbits H → Q) (δ : WeightSequence J) (hS : SFTCompactness δ) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α)
      (𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)) (Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (_ : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (q₀ : Q) (_ : NoLowIndex R 𝒰 Λ q₀) (_ : IsRegularValue R 𝒰 Λ q₀)
      (S₀ : CountSigns R 𝒰₀ Λ₀ (czParity J) bp) (S₁ : CountSigns R 𝒰₁ Λ₁ (czParity J) bp) (_ : BlockSigns S₀.toBranchSigns S₁.toBranchSigns 𝒰 Λ q₀),
      ∃ (b₀ : BoundaryIdentity hN (S₀.rigidCount h₀ hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_sftCompactness hn hS) hN (indOdd_czParity hn hR))) (b₁ : BoundaryIdentity hN (S₁.rigidCount h₁ hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_sftCompactness hn hS) hN (indOdd_czParity hn hR)))
        (k₀ : S₀.hamiltonian h₀ hn hR (moduliCompact_of_sftCompactness hn hS) hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K) (k₁ : S₁.hamiltonian h₁ hn hR (moduliCompact_of_sftCompactness hn hS) hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K),
        ((S₀.rigidCount h₀ hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_sftCompactness hn hS) hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₀ b₀).IsoOverHT ((S₁.rigidCount h₁ hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_sftCompactness hn hS) hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₁ b₁) := by
  obtain ⟨K, hK⟩ := exists_intertwines_of_marked J hn hN
  refine ⟨K, ?_⟩
  intro bp δ hS R hR dec 𝒰₀ 𝒰₁ 𝒰 Λ₀ Λ₁ Λ h₀ h₁ h q₀ hq hg S₀ S₁ S
  obtain ⟨P, hP⟩ := exists_ncard_eq_three
  have key := hK bp δ hS R hR dec 𝒰₀ 𝒰₁ 𝒰 Λ₀ Λ₁ Λ h₀ h₁ h q₀ hq hg S₀ S₁ S P hP
  obtain ⟨b₀, b₁, k₀, k₁, hM, N, hf, i, -⟩ := key
  exact ⟨b₀, b₁, k₀, k₁, i.isoOverHT⟩

end SFT
