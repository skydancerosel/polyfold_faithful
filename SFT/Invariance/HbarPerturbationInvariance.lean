import SFT.Compactness.CompactnessTheorem
import SFT.Invariance.HbarBlockInvariance
import SFT.Invariance.SplitCount

/-!
# The homology over `ħ` does not depend on the perturbation

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 17 and 18.3.

* **`exists_expRel_of_marked`**: let `H₀`, `H₁` be the Hamiltonians of two perturbations, and let a perturbation of the buildings with a marked sphere between them be given, with the product conditions `BlockInv`, and with signs at the blocks which satisfy the sign rule `IsBlockUnion`. Then `H₀` and `H₁` are related by one exponential (`Weyl.WHat.ExpRel`), so the homology rings of `(W₊, [H₀, ·])` and `(W₊, [H₁, ·])`, with the powers `ħ^g`, `g ≥ 0`, only, are isomorphic.

*Hypotheses.* The perturbation with `BlockInv`, a regular value `q₀` without solutions of lower index over it, the signs, and the sign rule `IsBlockUnion`. Compactness and the product formula for the values near a split block are proved.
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
  {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {par : orbits H → ZMod 2} {bp : orbits H → Q} {q₀ : Q} {m : ℕ}

variable {𝒟₀ 𝒟₁ : BClass H → ClassData δ} {𝒟 : Position × BClass H → ClassData δ}

/-- **The homology over `ħ` does not depend on the perturbation, for signs with the sign rule of a union.** There is a constant `K₀` which depends only on `Q`, `λ`, `ω`, `J`, with the following property for all `K ≥ K₀`. Let `𝒟₀`, `𝒟₁` be perturbation data for the curves, and let `𝒟` be data for the buildings with a marked sphere between them, with the product conditions `BlockInv`. Let `q₀` be a regular value without solutions of lower index over it, and let the signs `S` at the blocks come from orientations with the sign rule `IsBlockUnion`. Then `H₀` and `H₁` are related by one exponential, `H₀ U = U H₁` with `U = :e^F:` (`Weyl.WHat.ExpRel`). So the homology rings of `(W₊, [H₀, ·])` and `(W₊, [H₁, ·])` are isomorphic, where `W₊` has the powers `ħ^g`, `g ≥ 0`, only (`Weyl.WHat.ExpRel.isoOverHbar`).

The existence of the data with `BlockInv`, of the signs `S`, and the sign rule `IsBlockUnion` are hypotheses here. -/
theorem exists_expRel_of_marked (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) :
    ∃ K₀ : ℝ≥0, ∀ K ≥ K₀, ∀ (bp : orbits H → Q) (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α)
      (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (𝒟 : Position × BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (_ : MarkedData R 𝒟₀ 𝒟₁ 𝒟) (_ : ∀ b, ¬ Position.Empty δ .block b → BlockInv R 𝒟 b)
      (q₀ : Q) (_ : NoLowIndex R (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) q₀) (_ : IsRegularValue R (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) q₀)
      (S₀ : CountSigns R (unionU 𝒟₀) (unionΛ 𝒟₀) (czParity J) bp) (S₁ : CountSigns R (unionU 𝒟₁) (unionΛ 𝒟₁) (czParity J) bp) (S : BlockSigns S₀.toBranchSigns S₁.toBranchSigns (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) q₀)
      (m : ℕ) (Φ : Q → EuclideanSpace ℝ (Fin m)) (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) (ℓ : E ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (_ : ∀ᶠ q in 𝓝 q₀, Φ q = ℓ (extChartAt 𝓘(ℝ, E) q₀ q))
      (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (o : DecoOrientation hF bp) (_ : S.sgn = blockSignOf hΦ o) (_ : IsBlockUnion (czParity J) hΦ (fun β => IsRigidBlock R (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) q₀ β) o),
      ∃ (b₀ : BoundaryIdentity hN (S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR))) (b₁ : BoundaryIdentity hN (S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
        (k₀ : (S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K)
        (k₁ : (S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K),
        Weyl.WHat.ExpRel (holMons δ) (((S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hbarHam hN dec (RigidCount.hamiltonian_mul_self _ hN b₀ dec)).toHat k₀)
          (((S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hbarHam hN dec (RigidCount.hamiltonian_mul_self _ hN b₁ dec)).toHat k₁) := by
  obtain ⟨K₀, hK⟩ := Building.exists_expRel J hN (czParity J)
  refine ⟨K₀, fun K hK₀ bp δ R hR dec 𝒟₀ 𝒟₁ 𝒟 h₀ h₁ hD hI q₀ hq hreg S₀ S₁ S m Φ hΦ ℓ hΦq hF' o ho hU => ?_⟩
  have hc := moduliCompact hn δ
  have hF := (isTameFredholm_rep hn hR).1
  have hadd := indexAdditive hn hR hF
  have c₀ := h₀.consistent hn hR
  have c₁ := h₁.consistent hn hR
  have hM := hD.markedPerturbation h₀ h₁ hc hF
  have b₀ := S₀.boundaryIdentity c₀ hn hR hF hN dec hc (indOdd_czParity hn hR) hadd
  have b₁ := S₁.boundaryIdentity c₁ hn hR hF hN dec hc (indOdd_czParity hn hR) hadd
  have a : ∀ {𝒰' : Set (BldSpace δ)} {Λ' : FormSpace δ → ℚ≥0} (h' : ConsistentPerturbation R 𝒰' Λ') {α : Building H 3 (δ.δ 0).δ}, IsRigid R 𝒰' Λ' α → maxHeight δ α.inv ≠ 0 := fun h' α hα => h'.maxHeight_ne_zero _ hα.1.1.1 hα.1.1.2
  have hg := hreg.isGenericValue hM hn hR
  obtain ⟨P, hP⟩ := exists_ncard_eq_three
  obtain ⟨S', hS', hpos⟩ := S.exists_positive hM hn hR hP
  have hm : (constSphere (H := H) q₀ hP (δ.δ 0).δ).data.mark.Nonempty := nonempty_of_ncard_ne_zero (by rw [(isMarked_of_inv (inv_constSphere q₀ hP) le_rfl (δ.δ 0).pos).marks]; norm_num)
  have hp := isProduct_blockCount hD h₀ h₁ hc hI hn hR hq hreg hΦ hΦq hN hM hg S S' hS' hP hpos ho hU (fun β hβ _ => hβ) dec
  obtain ⟨k₀, k₁, e⟩ := hK K hK₀ bp δ hc _ _ (S'.blockCount hM hn hR hc hN hg) (constSphere q₀ hP (δ.δ 0).δ) 0 dec (fun α d hd => a c₀ (by_contra fun h1 => hd (if_neg h1))) (fun α d hd => a c₁ (by_contra fun h1 => hd (if_neg h1)))
    (hM.isHol_blockCount hc hN hn hR hg _) (S'.isNormalized hM hn hR hc hN hg hP hpos) ⟨hm, fun _ _ => rfl⟩ hp b₀ b₁ (S'.blockBoundaryIdentity hM c₀ c₁ hn hR hc hN hq hg dec)
  exact ⟨b₀, b₁, k₀, k₁, e⟩

end SFT
