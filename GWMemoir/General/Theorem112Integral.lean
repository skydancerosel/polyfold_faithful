import GWMemoir.General.Theorem112Final
import GWMemoir.General.DomainFamilyUniformizing

/-!
# Theorem 1.12: the integral formula

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.4, Theorem 1.12.

`(Q, ω)` is a closed symplectic manifold of positive dimension, `J` a compatible almost complex structure,
`0 < δ₀ < δ₁ < … < 2π` a sequence of weights, `g` the arithmetic genus, `m` the number of marked points and `A` the class.
There are no further hypotheses: Theorems 2.13 and 2.19, Gromov compactness, the estimates of Chapter 4, the index formula and the
orientation are proved.

* **`theorem_1_12_integral`**, `theorem_1_12_integral_zero`: the polyfold `Z`, the bundle `W → Z_{g,m,A}`, the section `∂̄_J` with its
  complex orientation, admissible perturbations, and the unique multilinear form
  `Φ([α₁], …, [α_m]) = ∫_{(S(∂̄_J, λ), ϑ)} ev₁^*α₁ ∧ … ∧ ev_m^*α_m` on `H^*(Q; ℝ)`.

The class `A` is a real class, a linear form on `H²(Q; ℝ)`: if `H₂(Q; ℤ)` has torsion, `Z_{g,m,A}` contains the stable maps of all
integral classes with the same real image.  The same formula holds for every covering (`theorem_1_12_multilinear` in
`Theorem112Unconditional`) and for all small generic perturbations (`theorem_1_12_all_perturbations` in `Theorem112AllPerturbations`);
for negative index see `Theorem112NegativeIndex`.

Three parts of the memoir's statement are not contained in this file: the factor from the space of stable curves (see
`Theorem112Stabilization`), the super-symmetry (it is stated under the invariance of the integrals under the exchange of two factors
of `Q^m`), and the independence
of `Φ` of the structure `J` and of the covering.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Module

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain LiftedChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}
  (hJ : IsCompatible om J) (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ)
  (hlt : ∀ n, δ n < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))

include hmono hlt in
/-- **Memoir Theorem 1.12, the integral formula, positive index** `k + 1 = 2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m`. -/
theorem theorem_1_12_integral {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃ (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) (κ : Type) (_ : Countable κ)
      (A : κ → LiftedChart om m δ J)
      (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
      (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
      ∃ Φ, IsTypeInvariant (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ :=
  exists_theorem_1_12_classes (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c hd

include hmono hlt in
/-- **Memoir Theorem 1.12, the integral formula, index `0`**: weighted signed counts. -/
theorem theorem_1_12_integral_zero (hd : IsExpectedIndex m J g c 0) :
    ∃ (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) (κ : Type) (_ : Countable κ)
      (A : κ → LiftedChart om m δ J)
      (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
      (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
      ∃ Φ, IsTypeInvariantZero (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ :=
  exists_theorem_1_12_classes_index_zero (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c hd

end GWMemoir.General
