import GWMemoir.General.IndependenceForms
import GWMemoir.General.Theorem112AllPerturbations

/-!
# Theorem 1.12 with the factor `γ^*β` for all perturbations in general position

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §1.4,
Theorem 1.12, pp. 9–10.

The memoir integrates `γ^*PD(τ) ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` over the solution sets of all small sc⁺-multisections in general position.
`Theorem112Stabilization` proves the formula for the perturbations which carry admissible isotropies; here it is extended to all
perturbations which are controlled by a pair `(n, U)` controlling compactness and are in general position, as in
`Theorem112AllPerturbations`.

## Main results

* `IsGWPairingAll`, `IsGWPairingZeroAll`: the invariants, given by all perturbations in general position;
* `IsGWPairing.all`, `IsGWPairingZero.all`;
* **`theorem_1_12_pairing_all_perturbations`**, **`theorem_1_12_pairing_all_perturbations_zero`**: for every covering;
* **`exists_theorem_1_12_pairing_all_perturbations`**, **`exists_theorem_1_12_pairing_all_perturbations_zero`**: all choices made.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain LiftedChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

/-! ## 1. The invariants for all perturbations -/

section Covering

variable {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  {g : ℤ} (h3 : 3 ≤ 2 * g + m) {c : Module.Dual ℝ (DeRhamH2 E Q)}
  {D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)} {κ : Type} {A : κ → LiftedChart om m δ J}
  {hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x)))} {hest : ∀ i, (A i).V.CRSectionEstimates (A i).short}

/-- **The invariant of positive index for all perturbations**: `Φ` is the invariant `IsGWPairing O k Φ`, and
`Φ([α₁], …, [α_m])([β]) = ∫_{(S(∂̄_J, λ), ϑ)} γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` for every sc⁺-multisection `λ` which is controlled by a pair
`(n, U)` controlling compactness and is in general position, for every such pair. -/
structure IsGWPairingAll (O : OrientationRep (gwSection h0 h1 g c D A hcov hest)) (k : ℕ)
    (Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q)
      (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ)) : Prop extends IsGWPairing hmono hlt h3 O k Φ where
  /-- Every pair controlling compactness controls perturbations in general position. -/
  exists_perturbation : ∀ n U, (gwSection h0 h1 g c D A hcov hest).1.ControlsCompactness n U →
    ∃ t : ScPlusMultisection (typePolyfoldBundle h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)),
      t.IsControlledBy n U ∧ (gwSection h0 h1 g c D A hcov hest).1.IsInGeneralPositionWith t
  /-- Every perturbation in general position has a solution set with the canonical orientation. -/
  exists_solutionSet : ∀ n U, (gwSection h0 h1 g c D A hcov hest).1.ControlsCompactness n U →
    ∀ t : ScPlusMultisection (typePolyfoldBundle h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)),
      t.IsControlledBy n U → (gwSection h0 h1 g c D A hcov hest).1.IsInGeneralPositionWith t → ∃ P ∈ canonicalPerturbations O k, P.t = t
  /-- The integrals over the solution sets of all perturbations are the values of `Φ`. -/
  integral_eq_all : ∀ P ∈ canonicalPerturbations O k, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (l : ℕ)
    (β : closedScForms (moduliBarClass .logarithmic g m) l),
    P.integral (gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov (k + 1) β α) =
      Φ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) (totalScClass _ l β)
  /-- `Φ` is the only multilinear map with this property, already for one perturbation. -/
  unique_all : ∀ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q)
      (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ),
    (∃ P ∈ canonicalPerturbations O k, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (l : ℕ)
      (β : closedScForms (moduliBarClass .logarithmic g m) l),
      P.integral (gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov (k + 1) β α) =
        Φ' (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) (totalScClass _ l β)) → Φ' = Φ

/-- **The invariant of index `0` for all perturbations.** -/
structure IsGWPairingZeroAll (O : OrientationRep (gwSection h0 h1 g c D A hcov hest))
    (Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q)
      (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ)) : Prop extends IsGWPairingZero hmono hlt h3 O Φ where
  /-- Every pair controlling compactness controls perturbations in general position. -/
  exists_perturbation : ∀ n U, (gwSection h0 h1 g c D A hcov hest).1.ControlsCompactness n U →
    ∃ t : ScPlusMultisection (typePolyfoldBundle h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)),
      t.IsControlledBy n U ∧ (gwSection h0 h1 g c D A hcov hest).1.IsInGeneralPositionWith t
  /-- Every perturbation in general position has a solution set with the canonical orientation. -/
  exists_solutionSet : ∀ n U, (gwSection h0 h1 g c D A hcov hest).1.ControlsCompactness n U →
    ∀ t : ScPlusMultisection (typePolyfoldBundle h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)),
      t.IsControlledBy n U → (gwSection h0 h1 g c D A hcov hest).1.IsInGeneralPositionWith t → ∃ P ∈ canonicalPointPerturbations O, P.t = t
  /-- The counts over the solution sets of all perturbations are the values of `Φ`. -/
  count_eq_all : ∀ P ∈ canonicalPointPerturbations O, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (l : ℕ)
    (β : closedScForms (moduliBarClass .logarithmic g m) l),
    P.count (gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov 0 β α) =
      Φ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) (totalScClass _ l β)
  /-- `Φ` is the only multilinear map with this property, already for one perturbation. -/
  unique_all : ∀ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q)
      (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ),
    (∃ P ∈ canonicalPointPerturbations O, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (l : ℕ)
      (β : closedScForms (moduliBarClass .logarithmic g m) l),
      P.count (gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov 0 β α) =
        Φ' (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) (totalScClass _ l β)) → Φ' = Φ

variable {hmono hlt h3} {O : OrientationRep (gwSection h0 h1 g c D A hcov hest)}
  {Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ)}

set_option maxHeartbeats 1600000 in -- the section and its orientation are unfolded
/-- **The invariant of positive index is given by all perturbations in general position.** -/
theorem IsGWPairing.all {k : ℕ} (h : IsGWPairing hmono hlt h3 O k Φ)
    (hO : O.a = typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest)
    (hidx : ∀ x ∈ O.a.S.A.X.PObj.smoothSet, O.a.S.A.B.IsIndexAt O.a.F x (k + 1 : ℕ))
    (hcs : (gwSection h0 h1 g c D A hcov hest).1.HasCompactSolutionSet) : IsGWPairingAll hmono hlt h3 O k Φ := by
  have Ho := canonicalInput_typeCRSection hO hidx
  have b1 := type_bump h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)
  have b2 := type_boundary h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)
  obtain ⟨P₀, hP₀⟩ := h.nonempty
  have key : ∀ P ∈ canonicalPerturbations O k, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (l : ℕ)
      (β : closedScForms (moduliBarClass .logarithmic g m) l),
      P.integral (gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov (k + 1) β α) =
        Φ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) (totalScClass _ l β) := fun P hP d α l β =>
    integral_canonical_eq b1 b2 Ho hcs (d_gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov (k + 1) β α)
      ⟨P₀, hP₀, h.integral_eq P₀ hP₀ d α l β⟩ hP
  exact ⟨h, fun n U hc => exists_perturbation_of_pair b1 b2 Ho hcs hc,
    fun n U hc t ht hgp => exists_canonicalPerturbation b1 b2 Ho hc ht hgp, key,
    fun Φ' ⟨P, hP, h'⟩ => pairing_ext fun d α l β => (h' d α l β).symm.trans (key P hP d α l β)⟩

set_option maxHeartbeats 1600000 in -- the section and its orientation are unfolded
/-- **The invariant of index `0` is given by all perturbations in general position.** -/
theorem IsGWPairingZero.all (h : IsGWPairingZero hmono hlt h3 O Φ)
    (hO : O.a = typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest)
    (hidx : ∀ x ∈ O.a.S.A.X.PObj.smoothSet, O.a.S.A.B.IsIndexAt O.a.F x (0 : ℕ))
    (hcs : (gwSection h0 h1 g c D A hcov hest).1.HasCompactSolutionSet) : IsGWPairingZeroAll hmono hlt h3 O Φ := by
  have Ho := canonicalInput_typeCRSection hO hidx
  have b1 := type_bump h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)
  have b2 := type_boundary h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)
  obtain ⟨P₀, hP₀⟩ := h.nonempty
  have key : ∀ P ∈ canonicalPointPerturbations O, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (l : ℕ)
      (β : closedScForms (moduliBarClass .logarithmic g m) l),
      P.count (gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov 0 β α) =
        Φ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) (totalScClass _ l β) := fun P hP d α l β =>
    count_canonical_eq b1 b2 Ho hcs (d_gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov 0 β α)
      ⟨P₀, hP₀, h.count_eq P₀ hP₀ d α l β⟩ hP
  exact ⟨h, fun n U hc => exists_perturbation_of_pair_zero b1 b2 Ho hcs hc,
    fun n U hc t ht hgp => exists_canonicalPointPerturbation b1 b2 Ho hc ht hgp, key,
    fun Φ' ⟨P, hP, h'⟩ => pairing_ext fun d α l β => (h' d α l β).symm.trans (key P hP d α l β)⟩

end Covering

/-! ## 2. Theorem 1.12 -/

section Main

variable (hJ : IsCompatible om J) (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ)
  (hlt : ∀ n, δ n < 2 * Real.pi) (g : ℤ) (h3 : 3 ≤ 2 * g + m) (c : Module.Dual ℝ (DeRhamH2 E Q))

section OneCovering

variable (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A)

/-- **Memoir Theorem 1.12 with the factor `γ^*β` for all perturbations, positive index**
`k + 1 = 2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m`: every small sc⁺-multisection `λ` in general position has an oriented solution set, and there
is a multilinear map `Φ : H^*(Q; ℝ)^m → H^*(M̄_{g,m}; ℝ)'`, unique already for one `λ`, with
`Φ([α₁], …, [α_m])([β]) = ∫_{(S(∂̄_J, λ), ϑ)} γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` for all of them. -/
theorem theorem_1_12_pairing_all_perturbations {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃ Φ, IsGWPairingAll hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ := by
  obtain ⟨Φ, h⟩ := theorem_1_12_pairing hJ h0 h1 hmono hlt g h3 c D A hcov hest hA hd
  exact ⟨Φ, h.all rfl (isIndexAt_gwSection (theorem_2_13 Unit) h0 h1 hmono hlt g c D A hcov hest hd rfl)
    (compact_solutionSet_gwSection (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A hcov hest)⟩

/-- **Memoir Theorem 1.12 with the factor `γ^*β` for all perturbations, index `0`**, with weighted signed counts. -/
theorem theorem_1_12_pairing_all_perturbations_zero (hd : IsExpectedIndex m J g c 0) :
    ∃ Φ, IsGWPairingZeroAll hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ := by
  obtain ⟨Φ, h⟩ := theorem_1_12_pairing_zero hJ h0 h1 hmono hlt g h3 c D A hcov hest hA hd
  exact ⟨Φ, h.all rfl (isIndexAt_gwSection (theorem_2_13 Unit) h0 h1 hmono hlt g c D A hcov hest hd rfl)
    (compact_solutionSet_gwSection (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A hcov hest)⟩

end OneCovering

/-- **Memoir Theorem 1.12 with the factor `γ^*β` for all perturbations, positive index, all choices made.** -/
theorem exists_theorem_1_12_pairing_all_perturbations {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃ (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) (κ : Type) (_ : Countable κ)
      (A : κ → LiftedChart om m δ J)
      (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
      (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
      ∃ Φ, IsGWPairingAll hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ := by
  have D := polyfoldData_of_theorem_2_13 (om := om) (m := m) (theorem_2_13 Unit) h0 hmono hlt
  obtain ⟨κ, hκ, A, hest, hcov, hA⟩ := exists_covering_of_theorem_2_13 (m := m) (theorem_2_13 Unit) hJ h0 hmono hlt
  exact ⟨D, κ, hκ, A, hcov, hest, hA, theorem_1_12_pairing_all_perturbations hJ h0 h1 hmono hlt g h3 c D A hcov hest hA hd⟩

/-- **Memoir Theorem 1.12 with the factor `γ^*β` for all perturbations, index `0`, all choices made.** -/
theorem exists_theorem_1_12_pairing_all_perturbations_zero (hd : IsExpectedIndex m J g c 0) :
    ∃ (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) (κ : Type) (_ : Countable κ)
      (A : κ → LiftedChart om m δ J)
      (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
      (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
      ∃ Φ, IsGWPairingZeroAll hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ := by
  have D := polyfoldData_of_theorem_2_13 (om := om) (m := m) (theorem_2_13 Unit) h0 hmono hlt
  obtain ⟨κ, hκ, A, hest, hcov, hA⟩ := exists_covering_of_theorem_2_13 (m := m) (theorem_2_13 Unit) hJ h0 hmono hlt
  exact ⟨D, κ, hκ, A, hcov, hest, hA, theorem_1_12_pairing_all_perturbations_zero hJ h0 h1 hmono hlt g h3 c D A hcov hest hA hd⟩

end Main

end GWMemoir.General
