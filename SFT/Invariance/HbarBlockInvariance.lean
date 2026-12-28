import SFT.Hamiltonian.HbarHamiltonian
import SFT.Invariance.BlockExp
import SFT.Invariance.BlockCount
import SFT.Invariance.HbarInvariance

/-!
# The homology over `ħ` and a multiplicative count of blocks

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2–2.6. The homology of `[H, ·]` is taken on the algebra `W₊` with the powers `ħ^g`, `g ≥ 0`, only.

* `Building.RigidCount.mem_holMons_of_ne`: the monomials of the Hamiltonian belong to holomorphic buildings.
* **`Building.exists_expRel`**: let `C₀`, `C₁` be two counts of rigid curves with `H₀ H₀ = 0`, `H₁ H₁ = 0`, and `B` a count of blocks with the boundary identity `H₀ U = U H₁`. If `B` is multiplicative over the components of the blocks (`Building.BlockCount.IsProduct`), then `U = :e^F:`, so the two Hamiltonians satisfy the relation `Weyl.WHat.ExpRel`. By `Weyl.WHat.ExpRel.isoOverHbar` the map `f ↦ U⁻¹ f U` gives an isomorphism of the two homology rings over `ħ^g`, `g ≥ 0`. `ħ` is not inverted.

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

/-- **The monomials of the Hamiltonian belong to holomorphic buildings**, if the curves in the count lie in classes with holomorphic buildings. -/
theorem RigidCount.mem_holMons_of_ne {J : H.CompatibleJ} {δ : WeightSequence J} {par : orbits H → ZMod 2} {bp : orbits H → Q} (C : RigidCount δ par bp) (hN : H.IsNondegenerate) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α)
    (a : ∀ α d, C.σ α d ≠ 0 → maxHeight δ α.inv ≠ 0) {m : Weyl.Mon (Good H)} (hm : (C.hamiltonian hN dec).1 m ≠ 0) : m ∈ holMons δ := by
  classical
  obtain ⟨x, hx⟩ := not_forall.1 fun h' => hm (finsum_eq_zero_of_forall_eq_zero h')
  obtain ⟨h1, h2, -⟩ := (C.pieces hN dec).term_ne hx
  obtain ⟨h3, h4⟩ := ite_ne_right_iff.1 h1
  have h5 := right_ne_zero_of_mul h4
  obtain ⟨-, h6, h7, -⟩ := C.rigid _ _ h5
  obtain ⟨g, hg⟩ := Multiset.card_eq_one.1 h7
  have h8 := mem_holMons (a _ _ h5) h6 (h3.neg_eq (dec _)) (h3.pos_eq (dec _))
  rw [hg, Multiset.map_singleton, Multiset.sum_singleton] at h8
  rw [show g - 1 = x.1.out.cls.1.1.sum - 1 from by rw [hg, Multiset.sum_singleton]] at h8
  rw [h2]; exact h8

/-- **Invariance of the homology over `ħ` from one multiplicative count.** There is a constant `K₀` which depends only on `Q`, `λ`, `ω`, `J`, with the following property for all `K ≥ K₀`. Let `C₀`, `C₁` be two counts of rigid curves with `H₀ H₀ = 0`, `H₁ H₁ = 0`, in classes with holomorphic buildings. Let `B` be a count of blocks which satisfies the boundary identity between them, is normalized, has its solutions only near holomorphic buildings, and is **multiplicative over the components** (`BlockCount.IsProduct`); on the constant sphere `c₀` the `ℝ`-component is constant. Then `H₀` and `H₁` are related by one exponential, `H₀ U = U H₁` with `U = :e^F:` (`Weyl.WHat.ExpRel`). So the homology rings of `(W₊, [H₀, ·])` and `(W₊, [H₁, ·])` are isomorphic, where `W₊` has the powers `ħ^g`, `g ≥ 0`, only; the isomorphism is linear over the polynomials in `ħ` with real powers of `T` (`Weyl.WHat.ExpRel.isoOverHbar`). -/
theorem exists_expRel (J : H.CompatibleJ) (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) :
    ∃ K₀ : ℝ≥0, ∀ K ≥ K₀, ∀ (bp : orbits H → Q) (δ : WeightSequence J), ModuliCompact δ → ∀ (C₀ C₁ : RigidCount δ par bp) (B : BlockCount δ par bp) (c₀ : Building H 3 (δ.δ 0).δ) (l : ℝ) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α),
      (∀ α d, C₀.σ α d ≠ 0 → maxHeight δ α.inv ≠ 0) → (∀ α d, C₁.σ α d ≠ 0 → maxHeight δ α.inv ≠ 0) → B.IsHol → B.IsNormalized c₀ → c₀.HasLevel l → B.IsProduct →
      ∀ (b₀ : BoundaryIdentity hN C₀) (b₁ : BoundaryIdentity hN C₁), BlockBoundaryIdentity hN C₀ B C₁ →
      ∃ (h₀ : C₀.hamiltonian hN dec ∈ Weyl.hatSub (vars hN par) K) (h₁ : C₁.hamiltonian hN dec ∈ Weyl.hatSub (vars hN par) K),
        Weyl.WHat.ExpRel (holMons δ) ((C₀.hbarHam hN dec (C₀.hamiltonian_mul_self hN b₀ dec)).toHat h₀)
          ((C₁.hbarHam hN dec (C₁.hamiltonian_mul_self hN b₁ dec)).toHat h₁) := by
  obtain ⟨K₀, hK⟩ := exists_intertwines J hN par
  refine ⟨K₀, fun K hK₀ bp δ hc C₀ C₁ B c₀ l dec a₀ a₁ hh hc₀ hl hp b₀ b₁ hB => ?_⟩
  obtain ⟨h₀, h₁, hM, pB, N, hf, e, hi⟩ := hK K hK₀ bp δ hc C₀ C₁ B c₀ dec a₀ a₁ hh hc₀ b₀ b₁ hB
  obtain ⟨hF, e'⟩ := hp.exists_series_eq_nexp hN dec pB hc₀ hl hh hM
  have h := hi.eq
  rw [Weyl.geomUnit_val, ← e, e'] at h
  exact ⟨h₀, h₁, ⟨fun _ hm => C₀.mem_holMons_of_ne hN dec a₀ hm, fun _ hm => C₁.mem_holMons_of_ne hN dec a₁ hm, _, hF, h⟩⟩

end SFT.Building
