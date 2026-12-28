import SFT.Marked.EndTheorem
import SFT.Examples.HamiltonianNonzero

/-!
# A Hamiltonian with closed forms which is not zero

`Q` is the mapping torus of `B = (1 1; 3 4)` with its stable Hamiltonian structure, as in `SFT.Examples.HamiltonianNonzero`; `H(t)` is the Hamiltonian with closed forms `Θ_i` of Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2.

* **`markedHamiltonian_mappingTorus`**: for the `J` of every `EigenBasis`, every weight sequence, every representative of `∂̄_J̃`, all frames, every perturbation which comes from the induction over the classes, and every finite family of closed forms, `H(t) ≠ 0` and `H(t) H(t) = 0`.
* `exists_markedHamiltonian_ne_zero`: the data exist.

`H(t) ≠ 0` follows from `H(0) ≠ 0`. Nothing is said here on the coefficients of the words of positive length.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open Set Function
open scoped Manifold ContDiff MatrixGroups NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.SBLocalization

noncomputable section

namespace SFT

open MappingTorus Building ChartData NodedSurface SFT.Perturbation SFT.Orientation StrongPolyfoldBundle

variable (e : EigenBasis mat1134)

/-- **`H(t) ≠ 0` and `H(t) H(t) = 0`** for the mapping torus of `(1 1; 3 4)`, for every weight sequence, every representative of `∂̄_J̃`, every perturbation which comes from the induction, all frames, all orders `L` of the ends and every finite family of closed forms. -/
theorem markedHamiltonian_mappingTorus {δ : WeightSequence e.mappingTorusJ} (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
    (𝒟 : BClass (mappingTorusSH mat1134) → ClassData δ) (h : PerturbationData R 𝒟) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
    (L : Multiset (OrbitsStar (mappingTorusSH mat1134)) → List (Good (mappingTorusSH mat1134))) (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar (mappingTorusSH mat1134))) : Multiset (OrbitsStar (mappingTorusSH mat1134))) = s)
    {τ : Type*} [Finite τ] {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E3) (MappingTorus mat1134) (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E3) ∞ (Θ i)) (hcl : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) :
    (h.consistent le_rfl hR).markedHamiltonian le_rfl hR 𝔉 L hL e.isNondegenerate Θ hΘ ≠ 0 ∧
      (h.consistent le_rfl hR).markedHamiltonian le_rfl hR 𝔉 L hL e.isNondegenerate Θ hΘ * (h.consistent le_rfl hR).markedHamiltonian le_rfl hR 𝔉 L hL e.isNondegenerate Θ hΘ = 0 := by
  have dec : ∀ α : Building (mappingTorusSH mat1134) 3 (δ.δ 0).δ, Deco 𝔉.basePoint α := fun α => (Building.Deco.exists_deco le_rfl (δ.δ 0).pos (δ.δ 0).lt 𝔉.isBase_basePoint α).some
  obtain ⟨S, hS, -⟩ := (h.consistent le_rfl hR).exists_countSigns_hamiltonian_mul_self_eq_zero le_rfl hR e.isNondegenerate 𝔉 dec
  exact ⟨(h.consistent le_rfl hR).markedHamiltonian_ne_zero le_rfl hR 𝔉 L hL e.isNondegenerate Θ hΘ hS dec (hamiltonian_ne_zero e R hR 𝒟 h 𝔉 dec S hS),
    (h.consistent le_rfl hR).markedHamiltonian_mul_self le_rfl hR 𝔉 L hL e.isNondegenerate Θ hΘ hcl⟩

/-- **The data in the theorem exist**, for each weight sequence: one choice for all finite families of closed forms. -/
theorem exists_markedHamiltonian_ne_zero.{u} (δ : WeightSequence e.mappingTorusJ) :
    ∃ (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒟 : BClass (mappingTorusSH mat1134) → ClassData δ) (h : PerturbationData R 𝒟) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)),
      ∀ (τ : Type u) [Finite τ] (d : τ → ℕ) (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E3) (MappingTorus mat1134) (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E3) ∞ (Θ i)), (∀ i, ManifoldForm.extDeriv (Θ i) = 0) →
        (h.consistent le_rfl hR).markedHamiltonian le_rfl hR 𝔉 goodList (fun _ => coe_goodList) e.isNondegenerate Θ hΘ ≠ 0 ∧
        (h.consistent le_rfl hR).markedHamiltonian le_rfl hR 𝔉 goodList (fun _ => coe_goodList) e.isNondegenerate Θ hΘ * (h.consistent le_rfl hR).markedHamiltonian le_rfl hR 𝔉 goodList (fun _ => coe_goodList) e.isNondegenerate Θ hΘ = 0 := by
  obtain ⟨R, hR, 𝒟, 𝔉, h, -⟩ := exists_homologyData le_rfl δ
  exact ⟨R, hR, 𝒟, h, 𝔉, fun τ _ d Θ hΘ hcl => markedHamiltonian_mappingTorus e R hR 𝒟 h 𝔉 goodList (fun _ => coe_goodList) Θ hΘ hcl⟩

end SFT
