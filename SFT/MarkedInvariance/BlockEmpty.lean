import SFT.MarkedInvariance.BlockFamily
import SFT.Invariance.BlockStepOne

/-!
# The block without components

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 9 and 12.

* `Building.IsMarked.inv_of_numParts`: a connected building with a marked sphere has the invariant of the sphere.
* `blockSphereCls`: the class of the constant sphere with three marked points. **`SpherePerturbation.kappa`**: the integral `κ` of `τ` over the solutions of this class.
* **`SpherePerturbation.hasEmptyBlock`**: if `κ ≠ 0`, the family `G` of the blocks divided by `κ` has exactly one member without components; its integral is `1` for the empty word and `0` for the other words.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat NNReal
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q]

/-! ## 1. Connected buildings with a marked sphere -/

/-- **A connected building with a marked sphere** has the invariant of the sphere. -/
theorem Building.IsMarked.inv_of_numParts {δ : WeightSequence J} {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (h1 : α.cls.numParts = 1) : α.inv = sphereInv := by
  obtain ⟨c, hc⟩ := h.sphere
  rw [← card_pieceIdx, Nat.card_eq_one_iff_unique] at h1
  obtain ⟨hs, -⟩ := h1
  have hW : α.connSet c = univ := eq_univ_of_forall fun x => hs.elim _ _
  rw [← hc, Building.connInv, hW, inter_univ, inter_univ]
  rfl

/-- The class of the constant sphere with three marked points. -/
def blockSphereCls : BClass H := (({0}, 3, 0, 0), 0)

variable [HasProperEmbedding E Q] {δ : WeightSequence J} {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0}

namespace SpherePerturbation

variable (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)
  (L : Multiset (OrbitsStar H) → List (Good H)) (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s)

/-! ## 2. The number `κ` -/

/-- **The number `κ`**: the integral of `τ` over the solutions of the class of the constant sphere. -/
def kappa : ℝ := h.over.blockIntegral hn hR 𝔉 hρ Θ β hΘ hβ η hη blockSphereCls [] [] []

variable (hk : Odd k) (hN : H.IsNondegenerate) {K : ℝ≥0} (hK : ∀ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic → |totalPeriod γ.inv.2.2 - totalPeriod γ.inv.2.1| ≤ K * γ.inv.1.1)

/-- **The block without components**: the family of the blocks divided by `κ` satisfies `HasEmptyBlock`. -/
theorem hasEmptyBlock (hκ : h.kappa hn hR 𝔉 hρ Θ β hΘ hβ η hη ≠ 0) : Weyl.HasEmptyBlock (h.blockFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL (h.kappa hn hR 𝔉 hρ Θ β hΘ hβ η hη) hk hN hK) BClass.partsOff := by
  classical
  have hL0 : L 0 = [] := List.map_eq_nil_iff.1 ((Multiset.coe_eq_zero _).1 (hL 0 fun o h1 => absurd h1 (Multiset.notMem_zero o)))
  refine ⟨blockSphereCls, rfl, hL0, hL0, ?_, rfl, fun y w hy => ?_⟩
  · change (({0} : Multiset ℤ).sum - Multiset.card ({0} : Multiset ℤ) + 1 : ℤ) = 0
    simp
  split_ifs with hyw
  · obtain ⟨rfl, rfl⟩ := hyw
    refine (h.blockCoeff_eq hn hR 𝔉 hρ Θ β hΘ hβ η hη L _ (y := blockSphereCls) (w := []) rfl).trans ?_
    change h.over.blockIntegral hn hR 𝔉 hρ Θ β hΘ hβ η hη blockSphereCls ((L 0).map fun g => some g.1) ((L 0).map fun g => some g.1) [] / _ = 1
    rw [hL0]
    exact div_self hκ
  · by_contra hv
    obtain ⟨h9, -, α, h2, h3, -⟩ := h.exists_of_blockCoeff_ne hn hR 𝔉 hρ Θ β hΘ hβ η hη L _ hv
    obtain ⟨t, -, h4, h5, h6, h7, h8⟩ := h.exists_inv hn h3 h2
    have h10 : α.cls.numParts = y.numParts := (congrArg BClass.numParts h2).trans rfl
    have h11 : y.numParts - 1 = 0 := hy
    have h12 : 0 < α.cls.numParts := Building.BlockCount.numParts_pos α
    have h13 := (h.isMarked h3).inv_of_numParts (by omega)
    obtain rfl : t = 0 := bInv_unique (h4.symm.trans (h13.trans (zero_add _).symm))
    refine hyw ⟨?_, List.length_eq_zero_iff.1 h7.symm⟩
    have h14 : Multiset.card y.1.1 = 1 := by
      have h15 : Multiset.card y.1.1 - 1 = 0 := hy
      have h16 : 0 < Multiset.card y.1.1 := h12.trans_eq h10
      omega
    obtain ⟨g, hg⟩ := Multiset.card_eq_one.1 h14
    rw [h6] at h8
    have h17 : 2 * (y.1.1.sum - Multiset.card y.1.1 + 1) + 0 + 0 = -(0 : ℤ) := h8
    rw [hg, Multiset.sum_singleton, Multiset.card_singleton] at h17
    have h18 : g = 0 := by push_cast at h17; omega
    exact Prod.ext (Prod.ext (hg.trans (by rw [h18]; rfl)) (Prod.ext h9 h6)) h5

end SpherePerturbation

end SFT
