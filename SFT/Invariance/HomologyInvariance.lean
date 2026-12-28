import SFT.Invariance.CountSignsExists
import SFT.Invariance.FloorJoin
import SFT.Invariance.FrameBasePoints
import SFT.Invariance.JoinGerm
import SFT.Invariance.MarkedExists
import SFT.Invariance.OrderedCompactnessCorollaries
import SFT.Orientation.PointOrientation

/-!
# The homology does not depend on the perturbation: the hypothesis on orientations

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1, 14, 15 and 18.

Let `𝒟₀`, `𝒟₁` be two results of the induction over the classes (`PerturbationData`) for the same representative `R` of `∂̄_J̃`. The signs for both perturbations and for the buildings with a marked sphere come from **one** choice of orientations, `limDeco`.

* `OrbitFrames.orbPar_eq`: the parity of the orbits in the frames `𝔉` is `CZ + n - 3 mod 2`, so it does not depend on `𝔉`;
* **`exists_signs_of_floors`**: the signs of `limDeco` satisfy `CountSigns` for `Λ₀`, `Λ₁` and `BlockSigns` for `Λ`;
* **`exists_homologyEquiv_of_perturbationData`**, **`exists_homologyEquiv_of_perturbationData_of_ordered`**: the homology rings for `𝒟₀` and `𝒟₁` are isomorphic, linearly over the powers of `ħ` and of `T`;
* **`exists_homologyData_of_ordered`**: the data `R`, `𝒟`, `𝔉` and the decorations in these theorems exist, if `OrderedCompactness J` holds.

*The base points* of the orbits are those at which the trivializations of the frames `𝔉` start, `𝔉.basePoint`. Each choice of points on the orbits which is the same for all covers of a simple orbit occurs (`exists_orbitFrames_basePoint_eq`).

*What is assumed.*
* compactness: `SFTCompactness δ`, or `OrderedCompactness J`. Both are proved for `2 ≤ n` in `SFT/Compactness/CompactnessTheorem.lean`, and the theorems without this hypothesis are in `SFT/Invariance/CompactnessTheoremCorollaries.lean`;
* orientations: `IsGluedFloors`, the relation of the orientations at two buildings with one floor and at the joined building. It is used at two rigid curves and at a rigid curve and a rigid block. It is proved: `isGluedFloors_limDeco` in `SFT/Invariance/HamiltonianTheorem.lean`.

The continuity `CentreContinuous` of the orientations at the buildings with one floor and no nodes is not assumed: it holds by `centreContinuous_all`.

The perturbation for the buildings with a marked sphere between `𝒟₀` and `𝒟₁` exists (`exists_markedPerturbation`), and so do the germs at a rigid curve and a rigid block (`MarkedPerturbation.hasFloorGerm_upp`, `MarkedPerturbation.hasFloorGerm_low`).

*What the theorems say.* For every pair `𝒟₀`, `𝒟₁` an isomorphism **exists**, so the homology ring is well defined up to isomorphism. The isomorphism depends on choices, a marked perturbation and a value `q₀`; it is not shown that it is independent of them, and not that for three results `𝒟₀`, `𝒟₁`, `𝒟₂` the isomorphism found for `𝒟₀`, `𝒟₂` is the composition of the other two. The signs do not depend on the pair: they are `signOf` of the orientations `limDeco`.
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
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q]

/-! ## 1. The parity of the orbits -/

/-- **The parity of an orbit in the frames `𝔉`** is `CZ + n - 3 mod 2`, for every choice of `𝔉`. -/
theorem _root_.SFT.Orientation.OrbitFrames.orbPar_eq {d : WeightSelector J} {k : ℕ} (𝔉 : OrbitFrames d k) : 𝔉.orbPar = czParity J :=
  funext fun P => (czParity_eq (𝔉.isFor P) (OrbitFrames.nondeg_orbit d P)).symm

/-! ## 2. The signs -/

variable [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J} {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {q₀ : Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}

/-- **The orientations `limDeco` for a representative `R` of `∂̄_J̃`.** -/
abbrev repOr (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) : DecoOrientation (isTameFredholm_rep hn hR).1 𝔉.basePoint :=
  limDeco hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint

/-- **The signs of `limDeco` have all properties**: `CountSigns` for `Λ₀` and for `Λ₁`, and `BlockSigns` for `Λ` over a regular value `q₀`. -/
theorem exists_signs_of_floors (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
    (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ)
    (hq : NoLowIndex R 𝒰 Λ q₀) (hreg : IsRegularValue R 𝒰 Λ q₀) (hg : IsGluedFloors 𝔉.orbPar (fun _ => True) (repOr hn hR 𝔉)) :
    ∃ (S₀ : CountSigns R 𝒰₀ Λ₀ (czParity J) 𝔉.basePoint) (S₁ : CountSigns R 𝒰₁ Λ₁ (czParity J) 𝔉.basePoint), S₀.sgn = signOf (repOr hn hR 𝔉) ∧ S₁.sgn = signOf (repOr hn hR 𝔉) ∧ Nonempty (BlockSigns S₀.toBranchSigns S₁.toBranchSigns 𝒰 Λ q₀) := by
  rw [← 𝔉.orbPar_eq]
  have hadd := indexAdditive hn hR (isTameFredholm_rep hn hR).1
  have hC := centreContinuous_all hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint
  obtain ⟨S₀, e₀⟩ := h₀.exists_countSigns hR hn hadd hg
  obtain ⟨S₁, e₁⟩ := h₁.exists_countSigns hR hn hadd hg
  -- the orientation of `T_{q₀} Q`
  obtain ⟨Φ, hΦ, hΦq⟩ := exists_contMDiff_eq_extChartAt (E := E) q₀
  let ℓ : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := toEuclidean
  have hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) ∞ fun q => ℓ (Φ q) := ℓ.contDiff.contMDiff.comp hΦ
  have hΨq : ∀ᶠ q in 𝓝 q₀, ℓ (Φ q) = ℓ (extChartAt 𝓘(ℝ, E) q₀ q) := hΦq.mono fun q hq => congrArg ℓ hq
  obtain ⟨B, eB, hB⟩ := h.exists_branchSigns hn hR hC hΨ hΨq h₀ h₁ hq hreg
  exact ⟨S₀, S₁, e₀, e₁, ⟨{ B with
    above := isAboveProduct_of_gluing h hn hR h₀ hreg hΨ hΨq S₀.toBranchSigns B e₀ eB <| isGluedAbove_of_floors (q₀ := q₀) h hn hR h₀ _ hg (fun _ => trivial) (fun _ => trivial) fun hv hu M rv rβ => h.hasFloorGerm_upp h₀ h₁ hR hn hv hu M rv rβ
    below := isBelowProduct_of_gluing h hn hR h₁ hreg hΨ hΨq S₁.toBranchSigns B e₁ eB <| isGluedBelow_of_floors (q₀ := q₀) h hn hR h₁ _ hg (fun _ => trivial) (fun _ => trivial) fun hv hu M rβ ru => h.hasFloorGerm_low h₀ h₁ hR hn hv hu M rβ ru
    stokes := hB }⟩⟩

/-! ## 3. The homology -/

/-- **The homology does not depend on the perturbation.** There is a constant `K` which depends only on `Q`, `λ`, `ω`, `J`, with the following property. Let `𝒟₀`, `𝒟₁` be two results of the induction over the classes for the same representative `R` of `∂̄_J̃`, and let `𝔉` be a choice of trivializations and orientations at the periodic orbits. Then, for the signs of the orientations `limDeco`, the homology rings of the two Hamiltonians in the second completion are isomorphic, by an isomorphism which is linear over the powers of `ħ` and of `T`. Only the existence of an isomorphism is stated, no uniqueness and no compatibility with a third perturbation.

Assumed: for the orientations `limDeco` the relation `IsGluedFloors` at a joined building, which is proved, `isGluedFloors_limDeco` in `SFT/Invariance/HamiltonianTheorem.lean`. The hypothesis `SFTCompactness δ` holds by `sftCompactness` in `SFT/Compactness/CompactnessTheorem.lean`. The data `R`, `𝒟₀`, `𝒟₁`, `𝔉`, `dec` exist by `exists_homologyData_of_ordered`, which says nothing about `IsGluedFloors`. -/
theorem exists_homologyEquiv_of_perturbationData [Nonempty Q] (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) :
    ∃ K : ℝ≥0, ∀ (δ : WeightSequence J) (hS : SFTCompactness δ) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
      (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α)
      (_ : IsGluedFloors 𝔉.orbPar (fun _ => True) (repOr hn hR 𝔉)),
      ∃ (S₀ : CountSigns R (unionU 𝒟₀) (unionΛ 𝒟₀) (czParity J) 𝔉.basePoint) (S₁ : CountSigns R (unionU 𝒟₁) (unionΛ 𝒟₁) (czParity J) 𝔉.basePoint), S₀.sgn = signOf (repOr hn hR 𝔉) ∧ S₁.sgn = signOf (repOr hn hR 𝔉) ∧
        ∃ (b₀ : BoundaryIdentity hN (S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_sftCompactness hn hS) hN (indOdd_czParity hn hR)))
          (b₁ : BoundaryIdentity hN (S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_sftCompactness hn hS) hN (indOdd_czParity hn hR)))
          (k₀ : S₀.hamiltonian (h₀.consistent hn hR) hn hR (moduliCompact_of_sftCompactness hn hS) hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K) (k₁ : S₁.hamiltonian (h₁.consistent hn hR) hn hR (moduliCompact_of_sftCompactness hn hS) hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K),
          ((S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_sftCompactness hn hS) hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₀ b₀).IsoOverHT
            ((S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_sftCompactness hn hS) hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₁ b₁) := by
  obtain ⟨K, hK⟩ := exists_homologyEquiv_of_marked J hn hN
  refine ⟨K, ?_⟩
  intro δ hS R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 dec hg
  obtain ⟨𝒰, Λ, h⟩ := exists_markedPerturbation hn (moduliCompact_of_sftCompactness hn hS) R hR h₀ h₁
  obtain ⟨q₀, hreg, hq⟩ := (h.dense_regular hn hR (moduliCompact_of_sftCompactness hn hS) hN).nonempty
  obtain ⟨S₀, S₁, e₀, e₁, ⟨S⟩⟩ := exists_signs_of_floors hn hR (h₀.consistent hn hR) (h₁.consistent hn hR) h hq hreg hg
  exact ⟨S₀, S₁, e₀, e₁, hK 𝔉.basePoint δ hS R hR dec _ _ 𝒰 _ _ Λ (h₀.consistent hn hR) (h₁.consistent hn hR) h q₀ hq hreg S₀ S₁ S⟩

/-- **The homology does not depend on the perturbation**, by the compactness theorem for ordered buildings: `exists_homologyEquiv_of_perturbationData` with `OrderedCompactness J` in place of `SFTCompactness δ`.

Assumed: for the orientations `limDeco` the relation `IsGluedFloors`, which is proved, `isGluedFloors_limDeco` in `SFT/Invariance/HamiltonianTheorem.lean`. The hypothesis `OrderedCompactness J` holds by `orderedCompactness` in `SFT/Compactness/CompactnessTheorem.lean`; the statement without it is `exists_homologyEquiv_of_gluedFloors` in `SFT/Invariance/CompactnessTheoremCorollaries.lean`. The data exist by `exists_homologyData_of_ordered`, which says nothing about `IsGluedFloors`. -/
theorem exists_homologyEquiv_of_perturbationData_of_ordered [Nonempty Q] (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) :
    ∃ K : ℝ≥0, ∀ (hO : OrderedCompactness J) (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
      (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α)
      (_ : IsGluedFloors 𝔉.orbPar (fun _ => True) (repOr hn hR 𝔉)),
      ∃ (S₀ : CountSigns R (unionU 𝒟₀) (unionΛ 𝒟₀) (czParity J) 𝔉.basePoint) (S₁ : CountSigns R (unionU 𝒟₁) (unionΛ 𝒟₁) (czParity J) 𝔉.basePoint), S₀.sgn = signOf (repOr hn hR 𝔉) ∧ S₁.sgn = signOf (repOr hn hR 𝔉) ∧
        ∃ (b₀ : BoundaryIdentity hN (S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_ordered hn hO δ) hN (indOdd_czParity hn hR)))
          (b₁ : BoundaryIdentity hN (S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_ordered hn hO δ) hN (indOdd_czParity hn hR)))
          (k₀ : S₀.hamiltonian (h₀.consistent hn hR) hn hR (moduliCompact_of_ordered hn hO δ) hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K) (k₁ : S₁.hamiltonian (h₁.consistent hn hR) hn hR (moduliCompact_of_ordered hn hO δ) hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K),
          ((S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_ordered hn hO δ) hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₀ b₀).IsoOverHT
            ((S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact_of_ordered hn hO δ) hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₁ b₁) := by
  obtain ⟨K, hK⟩ := exists_homologyEquiv_of_perturbationData J hn hN
  exact ⟨K, fun hO δ => hK δ (sftCompactness_of_ordered hn hO δ)⟩

/-- **The data in `exists_homologyEquiv_of_perturbationData` exist**, if `OrderedCompactness J` holds: for each weight sequence `δ` there are a representative `R` of `∂̄_J̃`, a result `𝒟` of the induction over the classes for `R`, frames `𝔉` for the periodic orbits, and decorations of all buildings for the base points of `𝔉`. The statement says nothing about `IsGluedFloors`; it holds for every `𝔉`, `isGluedFloors_limDeco` in `SFT/Invariance/HamiltonianTheorem.lean`. The hypothesis on compactness holds by `orderedCompactness` in `SFT/Compactness/CompactnessTheorem.lean`; the statement without it is `exists_homologyData` in `SFT/Invariance/CompactnessTheoremCorollaries.lean`. -/
theorem exists_homologyData_of_ordered (hn : 2 ≤ n) (hO : OrderedCompactness J) (δ : WeightSequence J) :
    ∃ (R : CRRep δ) (_ : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒟 : BClass H → ClassData δ) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)), PerturbationData R 𝒟 ∧ Nonempty (∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) := by
  obtain ⟨R, hR⟩ := Quotient.exists_rep (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  obtain ⟨𝒟, h⟩ := exists_perturbationData_of_ordered hn hO δ R hR
  obtain ⟨𝔉, h𝔉⟩ := exists_orbitFrames_deco (δ.δ 0) (2 + 0) (m := 3) le_rfl (δ.δ 0).pos (δ.δ 0).lt
  exact ⟨R, hR, 𝒟, 𝔉, h, h𝔉⟩

end SFT
