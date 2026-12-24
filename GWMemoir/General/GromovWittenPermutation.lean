import GWMemoir.General.GromovWittenTheorem
import GWMemoir.General.KoszulSign

/-!
# Super-symmetry of the Gromov–Witten map for all permutations

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §1.4,
Theorem 1.12.

`IsGromovWittenMap.swap` is the super-symmetry of the Gromov–Witten map `Ψ` for the exchange of two neighbouring arguments.  Since these
exchanges generate the permutations, a permutation `σ` of the arguments, together with the action of `σ⁻¹` on `M̄_{g,m}`, multiplies `Ψ` by the
Koszul sign `ε(σ)` for the degrees of the arguments.

## Main results

* **`IsGromovWittenMap.perm`**: `Ψ([α₁], …, [α_m])(x) = ε(σ) Ψ([α_{σ(1)}], …, [α_{σ(m)}])((σ⁻¹)^*x)`;
* **`IsGromovWittenMap.perm_one`**: `Ψ([α₁], …, [α_m])([1]) = ε(σ) Ψ([α_{σ(1)}], …, [α_{σ(m)}])([1])`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module CategoryTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain LiftedChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}
  {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {hmono : StrictMono δ} {hlt : ∀ n, δ n < 2 * Real.pi}
  {g : ℤ} {h3 : 3 ≤ 2 * g + m} {c : Module.Dual ℝ (DeRhamH2 E Q)}

/-- **Super-symmetry for an arbitrary permutation `σ`** of the arguments:
`Ψ([α₁], …, [α_m])(x) = ε(σ) Ψ([α_{σ(1)}], …, [α_{σ(m)}])((σ⁻¹)^*x)` with the Koszul sign `ε(σ)` for the degrees of the `α_i`. -/
theorem IsGromovWittenMap.perm {Ψ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q)
      (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ)}
    (h : IsGromovWittenMap (om := om) h0 h1 hmono hlt g h3 c Ψ) {J : AlmostComplexStructure E Q} (hJ : IsCompatible om J) {k : ℤ}
    (hd : IsExpectedIndex m J g c k) (σ : Equiv.Perm (Fin m)) :
    ∀ {d : Fin m → ℕ} (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (x : TotalScCohomology (moduliBarClass .logarithmic g m)),
      Ψ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d j) (α j)) x =
        koszulSign σ d * Ψ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d (σ j)) (α (σ j))) (renumberClass g σ⁻¹ x) := by
  induction σ using perm_induction with
  | h1 =>
    intro d α x
    rw [koszulSign_one, one_mul, inv_one, renumberClass_one]; rfl
  | h i hi τ ih =>
    intro d α x
    have e1 := h.swap hJ hd i hi α x
    have e2 := ih (fun j => α (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j)) (renumberClass g (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) x)
    have e3 : renumberClass g τ⁻¹ (renumberClass g (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) x) =
        renumberClass g (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ * τ)⁻¹ x := by
      rw [mul_inv_rev, Equiv.swap_inv, ← renumberClass_mul]; rfl
    rw [e1, e2, e3, koszulSign_mul, koszulSign_swap, mul_assoc]
    rfl

/-- **Super-symmetry for `β = 1`**, without the action on `M̄_{g,m}`. -/
theorem IsGromovWittenMap.perm_one {Ψ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q)
      (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ)}
    (h : IsGromovWittenMap (om := om) h0 h1 hmono hlt g h3 c Ψ) {J : AlmostComplexStructure E Q} (hJ : IsCompatible om J) {k : ℤ}
    (hd : IsExpectedIndex m J g c k) (σ : Equiv.Perm (Fin m)) {d : Fin m → ℕ} (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) :
    Ψ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d j) (α j)) (oneClass _) =
      koszulSign σ d * Ψ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d (σ j)) (α (σ j))) (oneClass _) := by
  refine (h.perm hJ hd σ α (oneClass _)).trans ?_
  rw [renumberClass_oneClass]

end GWMemoir.General
