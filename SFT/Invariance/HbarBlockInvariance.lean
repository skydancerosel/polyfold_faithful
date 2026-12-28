import SFT.Hamiltonian.HbarHamiltonian
import SFT.Invariance.BlockExp
import SFT.Invariance.BlockCount
import SFT.Invariance.HbarInvariance

/-!
# The homology over `ħ` and a multiplicative count of blocks

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2–2.6. The homology of `[H, ·]` is taken on the algebra `W₊` with the powers `ħ^g`, `g ≥ 0`, only.

* **`Building.exists_hbarHomologyEquiv`**: let `C₀`, `C₁` be two counts of rigid curves with `H₀ H₀ = 0`, `H₁ H₁ = 0`, and `B` a count of blocks with the boundary identity `H₀ U = U H₁`. If `B` is multiplicative over the components of the blocks (`Building.BlockCount.IsProduct`), then `U = :e^F:`, and `f ↦ U⁻¹ f U` gives an isomorphism of the two homology rings over `ħ^g`, `g ≥ 0`. `ħ` is not inverted.

**What is not proved.** That the count for a perturbation satisfies `IsProduct` is a hypothesis here. The isomorphism depends on `B`; nothing is said on its uniqueness.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set
open scoped Manifold ContDiff NNReal
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT.Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  [T2Space Q] [CompactSpace Q]

/-- **Invariance of the homology over `ħ` from one multiplicative count.** There is a constant `K` which depends only on `Q`, `λ`, `ω`, `J`, with the following property. Let `C₀`, `C₁` be two counts of rigid curves with `H₀ H₀ = 0`, `H₁ H₁ = 0`, in classes with holomorphic buildings. Let `B` be a count of blocks which satisfies the boundary identity between them, is normalized, has its solutions only near holomorphic buildings, and is **multiplicative over the components** (`BlockCount.IsProduct`); on the constant sphere `c₀` the `ℝ`-component is constant. Then the homology rings of `(W₊, [H₀, ·])` and `(W₊, [H₁, ·])` are isomorphic, where `W₊` has the powers `ħ^g`, `g ≥ 0`, only. The isomorphism is linear over the polynomials in `ħ` with real powers of `T`. -/
theorem exists_hbarHomologyEquiv (J : H.CompatibleJ) (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) :
    ∃ K : ℝ≥0, ∀ (bp : orbits H → Q) (δ : WeightSequence J), ModuliCompact δ → ∀ (C₀ C₁ : RigidCount δ par bp) (B : BlockCount δ par bp) (c₀ : Building H 3 (δ.δ 0).δ) (l : ℝ) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α),
      (∀ α d, C₀.σ α d ≠ 0 → maxHeight δ α.inv ≠ 0) → (∀ α d, C₁.σ α d ≠ 0 → maxHeight δ α.inv ≠ 0) → B.IsHol → B.IsNormalized c₀ → c₀.HasLevel l → B.IsProduct →
      ∀ (b₀ : BoundaryIdentity hN C₀) (b₁ : BoundaryIdentity hN C₁), BlockBoundaryIdentity hN C₀ B C₁ →
      ∃ (h₀ : C₀.hamiltonian hN dec ∈ Weyl.hatSub (vars hN par) K) (h₁ : C₁.hamiltonian hN dec ∈ Weyl.hatSub (vars hN par) K),
        Nonempty (((C₀.hbarHam hN dec (C₀.hamiltonian_mul_self hN b₀ dec)).toHat h₀).hbarHomology ≃ₐ[Weyl.HbarT] ((C₁.hbarHam hN dec (C₁.hamiltonian_mul_self hN b₁ dec)).toHat h₁).hbarHomology) := by
  obtain ⟨K, hK⟩ := exists_intertwines J hN par
  refine ⟨K, fun bp δ hc C₀ C₁ B c₀ l dec a₀ a₁ hh hc₀ hl hp b₀ b₁ hB => ?_⟩
  obtain ⟨h₀, h₁, hM, pB, N, hf, e, hi⟩ := hK bp δ hc C₀ C₁ B c₀ dec a₀ a₁ hh hc₀ b₀ b₁ hB
  obtain ⟨hF, e'⟩ := hp.exists_series_eq_nexp hN dec pB hc₀ hl hh hM
  have h := hi.eq
  rw [Weyl.geomUnit_val, ← e, e'] at h
  exact ⟨h₀, h₁, ⟨Weyl.WHat.hbarHomologyEquiv hF _ _ h⟩⟩

end SFT.Building
