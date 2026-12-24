import GWMemoir.General.Theorem112Final
import GWMemoir.General.DomainFamilyUniformizing

/-!
# Theorem 1.12

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.4, Theorem 1.12, Appendix 5.11.

`(Q, ω)` is a closed symplectic manifold of positive dimension, `J` a compatible almost complex structure, and `0 < δ₀ < δ₁ < … < 2π`.
Genus, number of marked points and class are arbitrary.  By Theorem 2.13 the statements of `Theorem112Final` hold without
further hypotheses.

## Main results

* `gwPolyfoldData`, `exists_gwCovering`: the polyfold `Z` of all stable maps (Theorem 1.6), and countable coverings by lifted families
  which are adapted to the maps on surfaces without nodes;
* `gwSection_hasCompactSolutionSet`, `gwSection_isIndexAt`: the solution set of `∂̄_J` in `Z_{g,m,A}` is compact, and the index is
  `2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m`;
* **`theorem_1_12_multilinear`**, **`theorem_1_12_multilinear_index_zero`**: Theorem 1.12 for every covering;
* **`theorem_1_12_exists`**, **`theorem_1_12_exists_index_zero`**: Theorem 1.12 with all choices made.

As in `Theorem112Classes`, the super-symmetry is stated under the invariance of the integrals under the exchange of two factors of
`Q^m`, and the factor `γ^*(PD τ)` of the memoir is not included.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain LiftedChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}
  [Nontrivial E] (hJ : IsCompatible om J) (h0 : 0 < δ 0)
  (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) (g : ℤ)
  (c : Module.Dual ℝ (DeRhamH2 E Q))

include h0 hmono hlt in
/-- **Memoir Theorem 1.6: the polyfold `Z` of all stable maps.** -/
theorem gwPolyfoldData : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ) :=
  polyfoldData_of_theorem_2_13 (theorem_2_13 (L := Unit)) h0 hmono hlt

include h0 hmono hlt in
/-- **Countable coverings by lifted families** with the estimates of Chapter 4, adapted to the maps on surfaces without nodes. -/
theorem exists_gwCovering :
    ∃ (κ : Type) (_ : Countable κ) (A : κ → LiftedChart om m δ J),
      (∀ i, (A i).V.CRSectionEstimates (A i).short) ∧
      (∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x)))) ∧ CoversSmoothPart hJ.isTame A :=
  exists_covering_of_theorem_2_13 (theorem_2_13 (L := Unit)) hJ h0 hmono hlt

variable (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)

include hJ hmono hlt in
/-- **The solution set of `∂̄_J` in `Z_{g,m,A}` is compact.** -/
theorem gwSection_hasCompactSolutionSet : (gwSection h0 h1 g c D A hcov hest).1.HasCompactSolutionSet :=
  compact_solutionSet_gwSection (theorem_2_13 (L := Unit)) hJ h0 h1 hmono hlt g c D A hcov hest

include hmono hlt in
/-- **Memoir Theorem 4.6, the index** `d = 2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m`. -/
theorem gwSection_isIndexAt {d : ℤ} (hd : IsExpectedIndex m J g c d) {O : OrientationRep (gwSection h0 h1 g c D A hcov hest)}
    (hO : O.a = typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest) :
    ∀ x ∈ O.a.S.A.X.PObj.smoothSet, O.a.S.A.B.IsIndexAt O.a.F x d :=
  isIndexAt_gwSection (theorem_2_13 (L := Unit)) h0 h1 hmono hlt g c D A hcov hest hd hO

variable (hA : CoversSmoothPart hJ.isTame A)

include hmono hlt in
/-- **Memoir Theorem 1.12, positive index.**  Let `k + 1 = 2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m`, and let `O` be the complex orientation
of the section `∂̄_J` of `W → Z_{g,m,A}`.  Admissible perturbations exist, and there is exactly one multilinear form `Φ` on `H^*(Q; ℝ)`
with

`Φ([α₁], …, [α_m]) = ∫_{(S(∂̄_J, λ), ϑ)} ev₁^*α₁ ∧ … ∧ ev_m^*α_m`

for all closed forms `α_i` on `Q` and all admissible perturbations. -/
theorem theorem_1_12_multilinear {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃ Φ, IsTypeInvariant (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ :=
  theorem_1_12_classes (theorem_2_13 (L := Unit)) hJ h0 h1 hmono hlt g c D A hcov hest hA hd

include hmono hlt in
/-- **Memoir Theorem 1.12, index `0`**, with the weighted signed counts of `ev₁^*α₁ ∧ … ∧ ev_m^*α_m`. -/
theorem theorem_1_12_multilinear_index_zero (hd : IsExpectedIndex m J g c 0) :
    ∃ Φ, IsTypeInvariantZero (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ :=
  theorem_1_12_classes_index_zero (theorem_2_13 (L := Unit)) hJ h0 h1 hmono hlt g c D A hcov hest hA hd

include hmono hlt in
/-- **Memoir Theorem 1.12, positive index, all choices made.** -/
theorem theorem_1_12_exists {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃ (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) (κ : Type) (_ : Countable κ)
      (A : κ → LiftedChart om m δ J)
      (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
      (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
      ∃ Φ, IsTypeInvariant (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ :=
  exists_theorem_1_12_classes (theorem_2_13 (L := Unit)) hJ h0 h1 hmono hlt g c hd

include hmono hlt in
/-- **Memoir Theorem 1.12, index `0`, all choices made.** -/
theorem theorem_1_12_exists_index_zero (hd : IsExpectedIndex m J g c 0) :
    ∃ (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) (κ : Type) (_ : Countable κ)
      (A : κ → LiftedChart om m δ J)
      (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
      (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
      ∃ Φ, IsTypeInvariantZero (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ :=
  exists_theorem_1_12_classes_index_zero (theorem_2_13 (L := Unit)) hJ h0 h1 hmono hlt g c hd

end GWMemoir.General
