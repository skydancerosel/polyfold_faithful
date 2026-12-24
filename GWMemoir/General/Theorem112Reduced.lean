import GWMemoir.General.Theorem112
import GWMemoir.General.FilledIndex
import GWMemoir.General.TopologyAssemblyFamilies
import GWMemoir.General.LiftedGermTheorem
import GWMemoir.General.CoreSmoothExistence
import GWMemoir.General.CompactnessGromov
import GWMemoir.General.CoreJoinConclusion

/-!
# Theorem 1.12 from a smaller list of statements

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.4, Theorem 1.12.

Several of the statements in `Theorem112Inputs` follow from the others:

* the countability of the strata of the Deligne–Mumford spaces, from Theorem 2.13 (`countableStrata`);
* Theorem 3.13, for the property `goodCS`, from Theorem 2.19 (`thm313_good`);
* the composition and inversion of the germs in Theorem 3.13 (`csClosed_good`), and the
  sc-smoothness of the transitions in Proposition 3.39 (`PolyfoldData.liftedTransitionsSmooth`);
* Propositions 4.23 and 4.25 for good families through every stable map (`exists_liftedChart_estimates`);
* the index in Theorem 4.6 (`fillerIndex_of_hasInvariants`);
* the compactness of the set of the classes of the `J`-holomorphic stable maps, from the compactness of the domains and
  the contraction of constant components (`isCompact_holomorphicClasses_of_contraction`).

The list which remains is `Theorem112Reduced`:

1. Theorem 2.13, the uniformizing families of the stable noded surfaces for the exponential gluing profile;
2. Theorem 2.19, the germs of isomorphisms between members of these families;
3. the complex structures of Appendix 5.11;
4. the compactness of the domains;
5. the contraction of constant components.

## Main results

* `Theorem112Reduced`, **`Theorem112Reduced.inputs`**: the smaller list, and the derivation of the longer one.
* **`Theorem112Reduced.theorem_1_12`**: Theorem 1.12 for positive index, all choices made.
* **`Theorem112Reduced.theorem_1_12_index_zero`**: Theorem 1.12 for index `0`, all choices made.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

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

/-! ## 1. The hypotheses -/

/-- **The statements from which Theorem 1.12 is derived**, for the stable maps with `m` marked points, arithmetic genus `g`
and class `c`. -/
structure Theorem112Reduced (J : AlmostComplexStructure E Q) (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ)
    (c : Module.Dual ℝ (DeRhamH2 E Q)) : Prop where
  /-- Theorem 2.13: stable noded surfaces have uniformizing families for the exponential gluing profile. -/
  theorem_2_13 : Theorem_2_13 Unit .exponential
  /-- Theorem 2.19: isomorphisms between members of these families extend to germs of isomorphisms of the families. -/
  theorem_2_19 : Theorem_2_19 Unit .exponential
  /-- Appendix 5.11: the complex structures at the maps on surfaces without nodes. -/
  orientation : ∀ (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) {κ : Type} (A : κ → LiftedChart om m δ J)
    (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
      Nonempty (StableMap.Iso γ (fam (A i).hT (par x)))) (hs : LiftedTransitionsSmooth D.T A),
    (∀ i, (A i).V.CRSectionEstimates (A i).short) →
    ∃ I : ComplexData (typeModel h0 h1 g c D.metrizable_natTop A hcov hs).E
        (typeDbar h0 h1 g c D.metrizable_natTop A hcov hs) (typeSmoothPart h0 h1 g c D.metrizable_natTop A hcov hs),
      ∀ x ∈ typeSmoothPart h0 h1 g c D.metrizable_natTop A hcov hs,
        x ∈ (typeModel h0 h1 g c D.metrizable_natTop A hcov hs).X.PObj.smoothSet → I.HasBallAt x
  /-- Gromov compactness for the domains of the maps. -/
  domains : DomainCompactness m
  /-- Constant components which are not stable are contracted. -/
  contraction : ContractsConstantComponents om J m

namespace Theorem112Reduced

variable {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {g : ℤ} {c : Module.Dual ℝ (DeRhamH2 E Q)}
  (H : Theorem112Reduced (om := om) (m := m) (δ := δ) J h0 h1 g c)
  [Nontrivial E] (hJ : IsCompatible om J) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)

include H hJ hmono hlt

/-- **The statements of `Theorem112Inputs`** follow from the smaller list. -/
theorem inputs : Theorem112Inputs J h0 h1 g c (goodCS om m δ) where
  theorem_2_13 := H.theorem_2_13
  strata := countableStrata H.theorem_2_13
  theorem_3_13 := thm313_good H.theorem_2_19
  germs := csClosed_good
  transitions D _ A := D.liftedTransitionsSmooth A
  estimates γ := let ⟨B, x, h, i⟩ := exists_liftedChart_estimates H.theorem_2_13 h0 hmono hlt J γ; ⟨B, x, h.estimates, i⟩
  index _ hd B hB hE _ hx := by
    have D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ) :=
      polyfoldData_of_families H.theorem_2_13 h0 hmono hlt (thm313_good H.theorem_2_19) csClosed_good
    exact fillerIndex_of_hasInvariants H.theorem_2_13 hmono hlt D.metrizable_natTop
      (fun A => D.liftedTransitionsSmooth A) hd B hB hE hx
  orientation := H.orientation
  compactness D := isCompact_holomorphicClasses_of_contraction hJ H.domains H.contraction H.theorem_2_13 hmono hlt D g c

/-! ## 2. Theorem 1.12 -/

set_option maxHeartbeats 1000000 in
/-- **Memoir Theorem 1.12, positive index.**  Let `d = k + 1 = 2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m`.  There are countably
many lifted families defining the strong polyfold bundle `W → Z_{g,m,A}` and its sc-Fredholm section `∂̄_J`, an orientation
`O` of `∂̄_J`, and `(n, U)` controlling compactness, such that admissible perturbations with the inherited orientation
exist, and exactly one linear functional `Ψ` on the closed forms of degree `d` on `Q^m` gives the integrals of `ev^*τ` over
all the perturbed solution sets; it vanishes on the exact forms. -/
theorem theorem_1_12 {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃ (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) (κ : Type) (_ : Countable κ)
      (A : κ → LiftedChart om m δ J)
      (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
      (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)
      (O : OrientationRep (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest))
      (n : _) (U : _),
      (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).1.ControlsCompactness n U ∧
        ∃ 𝒜 : Set (OrientedPerturbation
            (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).1 k),
          𝒜 = {P | P.IsAdmissible n U ∧
            IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) O P} ∧ 𝒜.Nonempty ∧
          ∃! Ψ : LinearMap.ker (ScForm.d (c := powClass E Q m) (k := k + 1)) →ₗ[ℝ] ℝ,
            (∀ P ∈ 𝒜, ∀ τ, P.integral (ScMap.pullback
              (typeEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) (k + 1) τ.1) = Ψ τ) ∧
            ∀ τ, τ.1 ∈ LinearMap.range (ScForm.d (c := powClass E Q m) (k := k)) → Ψ τ = 0 := by
  have H' := H.inputs hJ hmono hlt
  have D := H'.polyfoldData hmono hlt
  obtain ⟨κ, hκ, A, hest, hcov⟩ := H'.exists_family D
  obtain ⟨O, -, n, U, h⟩ := H'.theorem_1_12 hJ D A hcov hest hd
  exact ⟨D, κ, hκ, A, hcov, hest, O, n, U, h⟩

/-- **Memoir Theorem 1.12, index `0`.**  Let `2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m = 0`.  There are countably many lifted
families defining the strong polyfold bundle `W → Z_{g,m,A}` and its sc-Fredholm section `∂̄_J`, an orientation `O` of
`∂̄_J`, and `(n, U)` controlling compactness, such that admissible perturbations with the inherited signs of the solutions
exist, and the weighted signed counts of `ev^*τ`, `τ` a closed `0`-form on `Q^m`, agree for all of them. -/
theorem theorem_1_12_index_zero (hd : IsExpectedIndex m J g c 0) :
    ∃ (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) (κ : Type) (_ : Countable κ)
      (A : κ → LiftedChart om m δ J)
      (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
      (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)
      (O : OrientationRep (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest))
      (n : _) (U : _),
      (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).1.ControlsCompactness n U ∧
        (∃ P : PointOrientedPerturbation
            (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).1,
          P.IsAdmissible n U ∧ IsInheritedFromPoint (fun o P => P.IsCanonical o.hF.2 o.hsec o.o) O P) ∧
        ∀ P₀ P₁ : PointOrientedPerturbation
            (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).1,
          P₀.IsAdmissible n U → IsInheritedFromPoint (fun o P => P.IsCanonical o.hF.2 o.hsec o.o) O P₀ →
          P₁.IsAdmissible n U → IsInheritedFromPoint (fun o P => P.IsCanonical o.hF.2 o.hsec o.o) O P₁ →
          ∀ τ : ScForm (powClass E Q m) 0, ScForm.d τ = 0 →
            P₀.count (ScMap.pullback (typeEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) 0 τ) =
                P₁.count (ScMap.pullback
                  (typeEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) 0 τ) ∧
              P₀.countEff (ScMap.pullback
                  (typeEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) 0 τ) =
                P₁.countEff (ScMap.pullback
                  (typeEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) 0 τ) := by
  have H' := H.inputs hJ hmono hlt
  have D := H'.polyfoldData hmono hlt
  obtain ⟨κ, hκ, A, hest, hcov⟩ := H'.exists_family D
  obtain ⟨O, -, n, U, h⟩ := H'.theorem_1_12_index_zero hJ D A hcov hest hd
  exact ⟨D, κ, hκ, A, hcov, hest, O, n, U, h⟩

end Theorem112Reduced

end GWMemoir.General
