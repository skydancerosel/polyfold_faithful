import SFT.Hamiltonian.HbarHamiltonian
import SFT.Invariance.HamiltonianTheorem

/-!
# The homology over `ħ` of a closed stable Hamiltonian manifold

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2. The homology there is that of `[H, ·]` on an algebra with the powers `ħ^g`, `g ≥ 0`. For `Q` closed of dimension `2n - 1`, `2 ≤ n`, with non-degenerate periodic orbits, the theorems of this file give this homology, with no further hypothesis.

* **`ConsistentPerturbation.exists_countSigns_hbarHam`**: for every consistent perturbation the Hamiltonian `H` satisfies `H H = 0` and `ħ H ∈ W₊`, so the homology `HbarHam.hbarHomology` of `(W₊, [H, ·])` is defined, an algebra over the polynomials in `ħ` with real powers of `T`.
* **`exists_hbarHam`**: the data exist for each weight sequence.
* `exists_hbarHam_mem_hatSub`: the same in the second completion of the Weyl algebra, with a constant `K` which depends only on `J`.

**What is not proved.** The invariance of `hbarHomology` is not proved. `exists_homologyEquiv_perturbation` in `SFT/Invariance/HamiltonianTheorem.lean` is about the homology with `ħ` inverted, and the element which gives the isomorphism there may contain negative powers of `ħ`. The homomorphism `HbarHam.toInverted` to the homology with `ħ` inverted is `0` on all elements which a power of `ħ` annihilates, so the invariance over `ħ` does not follow from that theorem.

The coefficients are rational, and `T` records the number `∫ u*ω` in place of the class in `H₂(Q)`, as in `SFT/Invariance/HamiltonianTheorem.lean`.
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

/-- **The Hamiltonian over `ħ`**, for every consistent perturbation `(𝒰, Λ)` of `∂̄_J̃` and all frames `𝔉`. There is a structure `S` of signs with `S.sgn = signOf (repOr hn hR 𝔉)`, which this equation determines, and the Hamiltonian `S.hamiltonian` of these signs is a Hamiltonian `𝓗` over `ħ`: it is odd, `H H = 0`, and `ħ H` contains only the powers `ħ^g`, `g ≥ 0`.

So `[H, ·]` is a differential of the algebra `W₊` of the series with the powers `ħ^g`, `g ≥ 0`, only (`𝓗.D`), and its homology `𝓗.hbarHomology` is defined. The structure `𝓗` is determined by `𝓗.H`. The invariance of `𝓗.hbarHomology` is not proved. -/
theorem ConsistentPerturbation.exists_countSigns_hbarHam {δ : WeightSequence J} {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hN : H.IsNondegenerate)
    (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) :
    ∃ (S : CountSigns R 𝒰 Λ (czParity J) 𝔉.basePoint) (𝓗 : Weyl.HbarHam (Weyl.hbarPartW (vars hN (czParity J)))), S.sgn = signOf (repOr hn hR 𝔉) ∧ 𝓗.H = S.hamiltonian h hn hR (moduliCompact hn δ) hN dec := by
  obtain ⟨S, h1, h2⟩ := h.exists_countSigns_hamiltonian_mul_self_eq_zero hn hR hN 𝔉 dec
  exact ⟨S, (S.rigidCount h hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hbarHam hN dec h2, h1, rfl⟩

/-- **The data exist, and the homology over `ħ` is defined**: for each weight sequence `δ` there are a representative `R` of `∂̄_J̃`, a consistent perturbation `(𝒰, Λ)`, frames `𝔉`, decorations, and a Hamiltonian `𝓗` over `ħ` with the signs of the orientations which are fixed by `𝔉`. Its homology on the algebra with the powers `ħ^g`, `g ≥ 0`, is `𝓗.hbarHomology`.

This homology may depend on the data: its invariance is not proved. -/
theorem exists_hbarHam (hn : 2 ≤ n) (hN : H.IsNondegenerate) (δ : WeightSequence J) :
    ∃ (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (h : ConsistentPerturbation R 𝒰 Λ) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α)
      (S : CountSigns R 𝒰 Λ (czParity J) 𝔉.basePoint) (𝓗 : Weyl.HbarHam (Weyl.hbarPartW (vars hN (czParity J)))), S.sgn = signOf (repOr hn hR 𝔉) ∧ 𝓗.H = S.hamiltonian h hn hR (moduliCompact hn δ) hN dec := by
  obtain ⟨R, hR, 𝒟, 𝔉, h𝒟, ⟨dec⟩⟩ := exists_homologyData hn δ
  obtain ⟨S, 𝓗, hS⟩ := (h𝒟.consistent hn hR).exists_countSigns_hbarHam hn hR hN 𝔉 dec
  exact ⟨R, hR, _, _, h𝒟.consistent hn hR, 𝔉, dec, S, 𝓗, hS⟩

/-- **The Hamiltonian over `ħ` in the second completion**: there is a constant `K`, which depends only on `J`, such that the Hamiltonians of `ConsistentPerturbation.exists_countSigns_hbarHam` lie in the second completion `WHat` with this constant. Then `𝓗.toHat k` is a Hamiltonian over `ħ` of `WHat`, and `(𝓗.toHat k).toInverted` goes from its homology to the homology with `ħ` inverted, for which the invariance is proved (`exists_homologyEquiv_perturbation`). The invariance of `(𝓗.toHat k).hbarHomology` is not proved. -/
theorem exists_hbarHam_mem_hatSub (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) :
    ∃ K : ℝ≥0, ∀ (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (h : ConsistentPerturbation R 𝒰 Λ) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α),
      ∃ (S : CountSigns R 𝒰 Λ (czParity J) 𝔉.basePoint) (𝓗 : Weyl.HbarHam (Weyl.hbarPartW (vars hN (czParity J)))), S.sgn = signOf (repOr hn hR 𝔉) ∧ 𝓗.H = S.hamiltonian h hn hR (moduliCompact hn δ) hN dec ∧ 𝓗.H ∈ Weyl.hatSub (vars hN (czParity J)) K := by
  obtain ⟨K, hK⟩ := RigidCount.exists_hamiltonian_mem_hatSub J
  refine ⟨K, fun δ R hR 𝒰 Λ h 𝔉 dec => ?_⟩
  obtain ⟨S, 𝓗, h1, h2⟩ := h.exists_countSigns_hbarHam hn hR hN 𝔉 dec
  refine ⟨S, 𝓗, h1, h2, h2 ▸ ?_⟩
  refine hK (S.rigidCount h hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)) hN dec fun α d hd => ?_
  have hα : IsRigid R 𝒰 Λ α := by_contra fun h1 => hd (if_neg h1)
  exact h.maxHeight_ne_zero _ hα.1.1.1 hα.1.1.2

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_countSigns_hbarHam", "exists_hbarHam", "exists_hbarHam_mem_hatSub"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
