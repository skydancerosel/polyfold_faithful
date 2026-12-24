import GWMemoir.General.Theorem112Integral
import Polyfold.Chapter16.IndexZeroAllAdmissible

/-!
# Theorem 1.12 for all perturbations in general position

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, pp. 9–10; *Polyfold and Fredholm Theory*
(Springer 2021), Theorem 16.6.6, p. 739.

In Theorem 1.12 the perturbation `λ` is a small sc⁺-multisection in general position.  The sets `admissiblePerturbations o k` and
`admissiblePointPerturbations o` of `Theorem112Classes` contain those among them which are regular, that is structurable,
perturbations in the model carrying the orientation `o`.  Here the integral formula is proved for all of them: small means that `λ`
is controlled by a pair `(n, U)` controlling compactness, and every such pair is allowed.

## Main results

For an oriented sc-Fredholm section `(s, o)` with compact solution set over a polyfold without boundary, with sc-smooth bump
functions, and for any closed form `τ` on the polyfold:

* `canonicalPerturbations o k`, `canonicalPointPerturbations o`: the solution sets of dimension `k + 1`, respectively `0`, with the
  canonical orientation of `(s, o)`, of all `λ` which are controlled by some pair `(n, U)` controlling compactness and are in
  general position; `admissiblePerturbations_subset`, `admissiblePointPerturbations_subset`.
* **`exists_canonicalPerturbation`**, **`exists_canonicalPointPerturbation`**: every such `λ` has a solution set in this set.
* **`integral_eq_of_canonicalPerturbations`**, **`count_eq_of_canonicalPointPerturbations`**: the integrals of `τ` over any two of
  them agree, also for different pairs `(n, U)`.
* `integral_canonical_eq`, `count_canonical_eq`: a formula for the integrals of a closed form over the solution sets in
  `admissiblePerturbations` holds for all solution sets in `canonicalPerturbations`.
* `existsUnique_integral_canonical`, `existsUnique_count_canonical`: the number which is the integral of `τ` for all `λ`;
  `integral_add_d_canonical`: it depends only on the class of `τ`.

For stable maps:

* **`IsTypeInvariantAll O k Φ`**, **`IsTypeInvariantZeroAll O Φ`**: `Φ` is the invariant of Theorem 1.12, all `λ` have solution sets,
  and `Φ([α₁], …, [α_m]) = ∫_{(S(∂̄_J, λ), ϑ)} ev₁^*α₁ ∧ … ∧ ev_m^*α_m` for all `λ`; each `λ` alone determines `Φ`.
* `IsTypeInvariant.all`, `IsTypeInvariantZero.all`: the invariants of `Theorem112Final` have this property.
* **`theorem_1_12_all_perturbations`**, **`theorem_1_12_all_perturbations_zero`**: Theorem 1.12 in this form, for every covering with
  `CoversSmoothPart`; **`exists_theorem_1_12_all_perturbations`**, `exists_theorem_1_12_all_perturbations_zero`: with all choices made.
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

/-! ## 1. All perturbations of an oriented sc-Fredholm section -/

section Perturbations

universe u

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z} {c : StrongPolyfoldBundle p}
  {s : FredholmSection c} {o : OrientationRep s} {k : ℕ}

/-- **The solution sets of all perturbations in general position**, index `k + 1`: the oriented solution sets of the sc⁺-multisections
`λ` which are controlled by some pair `(n, U)` controlling compactness and are in general position to the section, with the canonical
orientation of `(s, o)`.  It is not assumed that `λ` is structurable. -/
def canonicalPerturbations (o : OrientationRep s) (k : ℕ) : Set (OrientedPerturbation s.1 k) :=
  {P | (∃ n U, s.1.ControlsCompactness n U ∧ P.IsAdmissible n U) ∧ IsCanonicalSolutionSet o P}

/-- **The solution sets of all perturbations in general position**, index `0`. -/
def canonicalPointPerturbations (o : OrientationRep s) : Set (PointOrientedPerturbation s.1) :=
  {P | (∃ n U, s.1.ControlsCompactness n U ∧ P.IsAdmissible n U) ∧ IsCanonicalPointSolutionSet o P}

theorem admissiblePerturbations_subset : admissiblePerturbations o k ⊆ canonicalPerturbations o k :=
  fun _ h => ⟨h.1, h.2.isCanonicalSolutionSet⟩

theorem admissiblePointPerturbations_subset : admissiblePointPerturbations o ⊆ canonicalPointPerturbations o :=
  fun _ h => ⟨h.1, h.2.isCanonicalPointSolutionSet⟩

private lemma bumpInput (hbump : c.polyfold.AdmitsBumpFunctions) (H : CanonicalInput_all o k) : CanonicalBumpInput o k :=
  ⟨(c.polyfold.definition_16_1_5_one).1 hbump o.a.S.toPolyfoldStructure (toPolyfoldStructure_mem o.a.hS), H.tame, H.index⟩

variable (hbump : c.polyfold.AdmitsBumpFunctions) (hbd : c.polyfold.boundary = ∅)

section Positive

variable (H : CanonicalInput_all o (k + 1))
include hbump hbd H

/-- **Every perturbation in general position has an oriented solution set**: for every pair `(n, U)` controlling compactness and every
sc⁺-multisection `t` which is controlled by `(n, U)` and in general position there is a solution set with the canonical orientation. -/
theorem exists_canonicalPerturbation {n : Y → ℝ} {U : Set Z} (hc : s.1.ControlsCompactness n U) {t : ScPlusMultisection c}
    (ht : t.IsControlledBy n U) (hgp : s.1.IsInGeneralPositionWith t) : ∃ P ∈ canonicalPerturbations o k, P.t = t := by
  obtain ⟨P, h1, h2, h3⟩ := theorem_16_6_6_solutionSet_of_bump hbd hc.1 hc.2.1 hc (bumpInput hbump H) t ht hgp
  exact ⟨P, ⟨⟨n, U, hc, h2⟩, h3⟩, h1⟩

/-- For every pair `(n, U)` controlling compactness there are perturbations in general position controlled by it. -/
theorem exists_perturbation_of_pair (hcs : s.1.HasCompactSolutionSet) {n : Y → ℝ} {U : Set Z} (hc : s.1.ControlsCompactness n U) :
    ∃ t : ScPlusMultisection c, t.IsControlledBy n U ∧ s.1.IsInGeneralPositionWith t := by
  obtain ⟨P, a, -⟩ := (theorem_16_6_6_canonical_wellDefined_all hbump hbd hcs hc.1 hc.2.1 hc H).1
  exact ⟨P.t, a⟩

/-- **The integrals of a closed form over the solution sets of all perturbations in general position agree**, also for perturbations
controlled by different pairs `(n, U)`; `∫` and the effective integral `∮`. -/
theorem integral_eq_of_canonicalPerturbations (hcs : s.1.HasCompactSolutionSet) {P₁ P₂ : OrientedPerturbation s.1 k}
    (h₁ : P₁ ∈ canonicalPerturbations o k) (h₂ : P₂ ∈ canonicalPerturbations o k) {τ : ScForm c.polyfold (k + 1)}
    (hτ : ScForm.d τ = 0) : P₁.integral τ = P₂.integral τ ∧ P₁.integralEff τ = P₂.integralEff τ := by
  obtain ⟨⟨n₁, U₁, c₁, a₁⟩, i₁⟩ := h₁
  obtain ⟨⟨n₂, U₂, c₂, a₂⟩, i₂⟩ := h₂
  have h := controlsCompactness_add_inter c₁ c₂
  have H' := bumpInput hbump H
  obtain ⟨t, ht, hgp⟩ := exists_perturbation_of_pair hbump hbd H hcs h
  obtain ⟨P, -, a, i⟩ := theorem_16_6_6_solutionSet_of_bump hbd h.1 h.2.1 h H' t ht hgp
  have e₁ := theorem_16_6_6_integral_eq hbd c₁.1 c₁.2.1 c₁ H' a₁ i₁ ⟨isControlledBy_left c₂.1 a.1, a.2⟩ i τ hτ
  have e₂ := theorem_16_6_6_integral_eq hbd c₂.1 c₂.2.1 c₂ H' a₂ i₂ ⟨isControlledBy_right c₁.1 a.1, a.2⟩ i τ hτ
  exact ⟨e₁.1.trans e₂.1.symm, e₁.2.trans e₂.2.symm⟩

/-- **From the regular perturbations to all perturbations**: if the integral of a closed form `τ` over one solution set in
`admissiblePerturbations` is `r`, then its integral over every solution set in `canonicalPerturbations` is `r`. -/
theorem integral_canonical_eq (hcs : s.1.HasCompactSolutionSet) {τ : ScForm c.polyfold (k + 1)} (hτ : ScForm.d τ = 0) {r : ℝ}
    (h : ∃ P ∈ admissiblePerturbations o k, P.integral τ = r) {P : OrientedPerturbation s.1 k} (hP : P ∈ canonicalPerturbations o k) :
    P.integral τ = r := by
  obtain ⟨P₀, h₀, rfl⟩ := h
  exact (integral_eq_of_canonicalPerturbations hbump hbd H hcs hP (admissiblePerturbations_subset h₀) hτ).1

/-- **The integral of a closed form is defined by all perturbations in general position**: there is exactly one number which is the
integral of `τ` over the solution sets of all of them. -/
theorem existsUnique_integral_canonical (hcs : s.1.HasCompactSolutionSet) {τ : ScForm c.polyfold (k + 1)} (hτ : ScForm.d τ = 0) :
    ∃! r : ℝ, ∀ P ∈ canonicalPerturbations o k, P.integral τ = r := by
  obtain ⟨P, hP⟩ := admissiblePerturbations_nonempty hbump hbd hcs H
  have hP' := admissiblePerturbations_subset hP
  exact ⟨P.integral τ, fun P' h' => (integral_eq_of_canonicalPerturbations hbump hbd H hcs h' hP' hτ).1, fun r hr => (hr P hP').symm⟩

end Positive

include hbd in
/-- The integrals depend only on the class of the form. -/
theorem integral_add_d_canonical (P : OrientedPerturbation s.1 k) (τ : ScForm c.polyfold (k + 1)) (η : ScForm c.polyfold k) :
    P.integral (τ + ScForm.d η) = P.integral τ :=
  (P.toCompactOrientedSuborbifold.integral_add_d_of_boundary_eq_empty hbd τ η).1

section Zero

variable (H : CanonicalInput_all o 0)
include hbump hbd H

/-- **Every perturbation in general position has an oriented solution set**, index `0`. -/
theorem exists_canonicalPointPerturbation {n : Y → ℝ} {U : Set Z} (hc : s.1.ControlsCompactness n U) {t : ScPlusMultisection c}
    (ht : t.IsControlledBy n U) (hgp : s.1.IsInGeneralPositionWith t) : ∃ P ∈ canonicalPointPerturbations o, P.t = t := by
  obtain ⟨P, h1, h2, h3⟩ := theorem_16_6_6_index_zero_solutionSet_of_bump hbd hc.1 hc.2.1 hc (bumpInput hbump H) t ht hgp
  exact ⟨P, ⟨⟨n, U, hc, h2⟩, h3⟩, h1⟩

/-- For every pair `(n, U)` controlling compactness there are perturbations in general position controlled by it, index `0`. -/
theorem exists_perturbation_of_pair_zero (hcs : s.1.HasCompactSolutionSet) {n : Y → ℝ} {U : Set Z}
    (hc : s.1.ControlsCompactness n U) : ∃ t : ScPlusMultisection c, t.IsControlledBy n U ∧ s.1.IsInGeneralPositionWith t := by
  obtain ⟨P, a, -⟩ := (theorem_16_6_6_index_zero_wellDefined_all hbump hbd hcs hc.1 hc.2.1 hc H).1
  exact ⟨P.t, a⟩

/-- **The weighted signed counts of a closed `0`-form over the solution sets of all perturbations in general position agree**, also for
perturbations controlled by different pairs `(n, U)`. -/
theorem count_eq_of_canonicalPointPerturbations (hcs : s.1.HasCompactSolutionSet) {P₁ P₂ : PointOrientedPerturbation s.1}
    (h₁ : P₁ ∈ canonicalPointPerturbations o) (h₂ : P₂ ∈ canonicalPointPerturbations o) {τ : ScForm c.polyfold 0}
    (hτ : ScForm.d τ = 0) : P₁.count τ = P₂.count τ ∧ P₁.countEff τ = P₂.countEff τ := by
  obtain ⟨⟨n₁, U₁, c₁, a₁⟩, i₁⟩ := h₁
  obtain ⟨⟨n₂, U₂, c₂, a₂⟩, i₂⟩ := h₂
  have h := controlsCompactness_add_inter c₁ c₂
  have H' := bumpInput hbump H
  obtain ⟨t, ht, hgp⟩ := exists_perturbation_of_pair_zero hbump hbd H hcs h
  obtain ⟨P, -, a, i⟩ := theorem_16_6_6_index_zero_solutionSet_of_bump hbd h.1 h.2.1 h H' t ht hgp
  have e₁ := theorem_16_6_6_index_zero_count_eq hbd c₁.1 c₁.2.1 c₁ H' a₁ i₁ ⟨isControlledBy_left c₂.1 a.1, a.2⟩ i τ hτ
  have e₂ := theorem_16_6_6_index_zero_count_eq hbd c₂.1 c₂.2.1 c₂ H' a₂ i₂ ⟨isControlledBy_right c₁.1 a.1, a.2⟩ i τ hτ
  exact ⟨e₁.1.trans e₂.1.symm, e₁.2.trans e₂.2.symm⟩

/-- **From the regular perturbations to all perturbations**, index `0`. -/
theorem count_canonical_eq (hcs : s.1.HasCompactSolutionSet) {τ : ScForm c.polyfold 0} (hτ : ScForm.d τ = 0) {r : ℝ}
    (h : ∃ P ∈ admissiblePointPerturbations o, P.count τ = r) {P : PointOrientedPerturbation s.1}
    (hP : P ∈ canonicalPointPerturbations o) : P.count τ = r := by
  obtain ⟨P₀, h₀, rfl⟩ := h
  exact (count_eq_of_canonicalPointPerturbations hbump hbd H hcs hP (admissiblePointPerturbations_subset h₀) hτ).1

/-- **The count of a closed `0`-form is defined by all perturbations in general position.** -/
theorem existsUnique_count_canonical (hcs : s.1.HasCompactSolutionSet) {τ : ScForm c.polyfold 0} (hτ : ScForm.d τ = 0) :
    ∃! r : ℝ, ∀ P ∈ canonicalPointPerturbations o, P.count τ = r := by
  obtain ⟨P, hP⟩ := admissiblePointPerturbations_nonempty hbump hbd hcs H
  have hP' := admissiblePointPerturbations_subset hP
  exact ⟨P.count τ, fun P' h' => (count_eq_of_canonicalPointPerturbations hbump hbd H hcs h' hP' hτ).1, fun r hr => (hr P hP').symm⟩

end Zero

end Perturbations

/-! ## 2. The spaces of stable maps, for one covering -/

open GoodData GoodData.UniformizingDomain LiftedChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

section Covering

variable {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {g : ℤ} {c : Module.Dual ℝ (DeRhamH2 E Q)}
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  {hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB)}
  {κ : Type} {A : κ → LiftedChart om m δ J}
  {hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x)))}
  {hs : LiftedTransitionsSmooth TD A} [Nontrivial E] {hest : ∀ i, (A i).V.CRSectionEstimates (A i).short}

/-- The form `ev₁^*α₁ ∧ … ∧ ev_m^*α_m` is closed. -/
theorem d_typeProduct (n : ℕ) {d : Fin m → ℕ} (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) :
    ScForm.d (typeProduct h0 h1 g c hm A hcov hs n α) = 0 := by
  unfold typeProduct
  rw [evProduct_eq_pullback]
  exact d_pullback_eq_zero _ (closedPowProduct _ _ n α).2

/-- The section `∂̄_J` on its representative over the covering has tame germ data, and the hypotheses of Theorem 16.6.6 hold if its
index is `n`. -/
theorem canonicalInput_typeCRSection {O : OrientationRep (typeCRSection h0 h1 g c hm A hcov hs hest)}
    (hO : O.a = typeCRRep h0 h1 g c hm A hcov hs hest) {n : ℕ}
    (hidx : ∀ x ∈ O.a.S.A.X.PObj.smoothSet, O.a.S.A.B.IsIndexAt O.a.F x n) : CanonicalInput_all O n := by
  refine ⟨?_, hidx⟩
  rw [hO]
  exact (g2cCR_theorem_1_11 (isZhou_type hm) (isEffective_type hm) _ _ _ _ _ (type_crProps h0 h1 g c hm A hcov hs hest)).1

/-- **The invariant of positive index for all perturbations**: `Φ` is the invariant `IsTypeInvariant O k Φ`, and
`Φ([α₁], …, [α_m]) = ∫_{(S(∂̄_J, λ), ϑ)} ev₁^*α₁ ∧ … ∧ ev_m^*α_m` for every sc⁺-multisection `λ` which is controlled by a pair `(n, U)`
controlling compactness and is in general position, for every such pair. -/
structure IsTypeInvariantAll (O : OrientationRep (typeCRSection h0 h1 g c hm A hcov hs hest)) (k : ℕ)
    (Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ) : Prop extends IsTypeInvariant O k Φ where
  /-- Every pair controlling compactness controls perturbations in general position. -/
  exists_perturbation : ∀ n U, (typeCRSection h0 h1 g c hm A hcov hs hest).1.ControlsCompactness n U →
    ∃ t : ScPlusMultisection (typePolyfoldBundle h0 h1 g c hm A hcov hs), t.IsControlledBy n U ∧
      (typeCRSection h0 h1 g c hm A hcov hs hest).1.IsInGeneralPositionWith t
  /-- Every perturbation in general position has a solution set with the canonical orientation. -/
  exists_solutionSet : ∀ n U, (typeCRSection h0 h1 g c hm A hcov hs hest).1.ControlsCompactness n U →
    ∀ t : ScPlusMultisection (typePolyfoldBundle h0 h1 g c hm A hcov hs), t.IsControlledBy n U →
      (typeCRSection h0 h1 g c hm A hcov hs hest).1.IsInGeneralPositionWith t → ∃ P ∈ canonicalPerturbations O k, P.t = t
  /-- The integrals over the solution sets of all perturbations are the values of `Φ`. -/
  integral_eq_all : ∀ P ∈ canonicalPerturbations O k, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)),
    P.integral (typeProduct h0 h1 g c hm A hcov hs (k + 1) α) = Φ fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)
  /-- `Φ` is the only multilinear form with this property, already for one perturbation. -/
  unique_all : ∀ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ,
    (∃ P ∈ canonicalPerturbations O k, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)),
      P.integral (typeProduct h0 h1 g c hm A hcov hs (k + 1) α) =
        Φ' fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) → Φ' = Φ

/-- **The invariant of index `0` for all perturbations.** -/
structure IsTypeInvariantZeroAll (O : OrientationRep (typeCRSection h0 h1 g c hm A hcov hs hest))
    (Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ) : Prop extends IsTypeInvariantZero O Φ where
  /-- Every pair controlling compactness controls perturbations in general position. -/
  exists_perturbation : ∀ n U, (typeCRSection h0 h1 g c hm A hcov hs hest).1.ControlsCompactness n U →
    ∃ t : ScPlusMultisection (typePolyfoldBundle h0 h1 g c hm A hcov hs), t.IsControlledBy n U ∧
      (typeCRSection h0 h1 g c hm A hcov hs hest).1.IsInGeneralPositionWith t
  /-- Every perturbation in general position has a solution set with the canonical orientation. -/
  exists_solutionSet : ∀ n U, (typeCRSection h0 h1 g c hm A hcov hs hest).1.ControlsCompactness n U →
    ∀ t : ScPlusMultisection (typePolyfoldBundle h0 h1 g c hm A hcov hs), t.IsControlledBy n U →
      (typeCRSection h0 h1 g c hm A hcov hs hest).1.IsInGeneralPositionWith t → ∃ P ∈ canonicalPointPerturbations O, P.t = t
  /-- The counts over the solution sets of all perturbations are the values of `Φ`. -/
  count_eq_all : ∀ P ∈ canonicalPointPerturbations O, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)),
    P.count (typeProduct h0 h1 g c hm A hcov hs 0 α) = Φ fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)
  /-- `Φ` is the only multilinear form with this property, already for one perturbation. -/
  unique_all : ∀ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ,
    (∃ P ∈ canonicalPointPerturbations O, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)),
      P.count (typeProduct h0 h1 g c hm A hcov hs 0 α) = Φ' fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) → Φ' = Φ

variable {O : OrientationRep (typeCRSection h0 h1 g c hm A hcov hs hest)}
  {Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ}

/-- **The invariant of positive index is given by all perturbations in general position.** -/
theorem IsTypeInvariant.all {k : ℕ} (h : IsTypeInvariant O k Φ) (hO : O.a = typeCRRep h0 h1 g c hm A hcov hs hest)
    (hidx : ∀ x ∈ O.a.S.A.X.PObj.smoothSet, O.a.S.A.B.IsIndexAt O.a.F x (k + 1 : ℕ))
    (hcs : (typeCRSection h0 h1 g c hm A hcov hs hest).1.HasCompactSolutionSet) : IsTypeInvariantAll O k Φ := by
  have Ho := canonicalInput_typeCRSection hO hidx
  have b1 := type_bump h0 h1 g c hm A hcov hs
  have b2 := type_boundary h0 h1 g c hm A hcov hs
  obtain ⟨P₀, hP₀⟩ := h.nonempty
  have key : ∀ P ∈ canonicalPerturbations O k, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)),
      P.integral (typeProduct h0 h1 g c hm A hcov hs (k + 1) α) = Φ fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i) :=
    fun P hP d α => integral_canonical_eq b1 b2 Ho hcs (d_typeProduct _ α) ⟨P₀, hP₀, h.integral_eq P₀ hP₀ d α⟩ hP
  exact ⟨h, fun n U hc => exists_perturbation_of_pair b1 b2 Ho hcs hc,
    fun n U hc t ht hgp => exists_canonicalPerturbation b1 b2 Ho hc ht hgp, key,
    fun Φ' ⟨P, hP, h'⟩ => multilinear_ext_deRham fun d α => (h' d α).symm.trans (key P hP d α)⟩

/-- **The invariant of index `0` is given by all perturbations in general position.** -/
theorem IsTypeInvariantZero.all (h : IsTypeInvariantZero O Φ) (hO : O.a = typeCRRep h0 h1 g c hm A hcov hs hest)
    (hidx : ∀ x ∈ O.a.S.A.X.PObj.smoothSet, O.a.S.A.B.IsIndexAt O.a.F x (0 : ℕ))
    (hcs : (typeCRSection h0 h1 g c hm A hcov hs hest).1.HasCompactSolutionSet) : IsTypeInvariantZeroAll O Φ := by
  have Ho := canonicalInput_typeCRSection hO hidx
  have b1 := type_bump h0 h1 g c hm A hcov hs
  have b2 := type_boundary h0 h1 g c hm A hcov hs
  obtain ⟨P₀, hP₀⟩ := h.nonempty
  have key : ∀ P ∈ canonicalPointPerturbations O, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)),
      P.count (typeProduct h0 h1 g c hm A hcov hs 0 α) = Φ fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i) :=
    fun P hP d α => count_canonical_eq b1 b2 Ho hcs (d_typeProduct _ α) ⟨P₀, hP₀, h.count_eq P₀ hP₀ d α⟩ hP
  exact ⟨h, fun n U hc => exists_perturbation_of_pair_zero b1 b2 Ho hcs hc,
    fun n U hc t ht hgp => exists_canonicalPointPerturbation b1 b2 Ho hc ht hgp, key,
    fun Φ' ⟨P, hP, h'⟩ => multilinear_ext_deRham fun d α => (h' d α).symm.trans (key P hP d α)⟩

end Covering

/-! ## 3. Theorem 1.12 -/

section Final

variable [Nontrivial E] (hJ : IsCompatible om J) (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ)
  (hlt : ∀ n, δ n < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))

section OneCovering

variable (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A)

include hmono hlt in
/-- **Memoir Theorem 1.12 for all perturbations, positive index** `k + 1 = 2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m`.  Let `O` be the complex
orientation of the section `∂̄_J` of `W → Z_{g,m,A}`.  Every small sc⁺-multisection `λ` in general position has an oriented solution set,
and there is a multilinear form `Φ` on `H^*(Q; ℝ)`, unique already for one `λ`, with
`Φ([α₁], …, [α_m]) = ∫_{(S(∂̄_J, λ), ϑ)} ev₁^*α₁ ∧ … ∧ ev_m^*α_m` for all of them. -/
theorem theorem_1_12_all_perturbations {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃ Φ, IsTypeInvariantAll (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ := by
  obtain ⟨Φ, h⟩ := theorem_1_12_classes (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A hcov hest hA hd
  exact ⟨Φ, h.all rfl (isIndexAt_gwSection (theorem_2_13 Unit) h0 h1 hmono hlt g c D A hcov hest hd rfl)
    (compact_solutionSet_gwSection (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A hcov hest)⟩

include hmono hlt in
/-- **Memoir Theorem 1.12 for all perturbations, index `0`**, with weighted signed counts. -/
theorem theorem_1_12_all_perturbations_zero (hd : IsExpectedIndex m J g c 0) :
    ∃ Φ, IsTypeInvariantZeroAll (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ := by
  obtain ⟨Φ, h⟩ := theorem_1_12_classes_index_zero (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A hcov hest hA hd
  exact ⟨Φ, h.all rfl (isIndexAt_gwSection (theorem_2_13 Unit) h0 h1 hmono hlt g c D A hcov hest hd rfl)
    (compact_solutionSet_gwSection (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A hcov hest)⟩

end OneCovering

include hmono hlt in
/-- **Memoir Theorem 1.12 for all perturbations, positive index, all choices made.** -/
theorem exists_theorem_1_12_all_perturbations {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃ (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) (κ : Type) (_ : Countable κ)
      (A : κ → LiftedChart om m δ J)
      (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
      (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
      ∃ Φ, IsTypeInvariantAll (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ := by
  have D := polyfoldData_of_theorem_2_13 (om := om) (m := m) (theorem_2_13 Unit) h0 hmono hlt
  obtain ⟨κ, hκ, A, hest, hcov, hA⟩ := exists_covering_of_theorem_2_13 (m := m) (theorem_2_13 Unit) hJ h0 hmono hlt
  exact ⟨D, κ, hκ, A, hcov, hest, hA, theorem_1_12_all_perturbations hJ h0 h1 hmono hlt g c D A hcov hest hA hd⟩

include hmono hlt in
/-- **Memoir Theorem 1.12 for all perturbations, index `0`, all choices made.** -/
theorem exists_theorem_1_12_all_perturbations_zero (hd : IsExpectedIndex m J g c 0) :
    ∃ (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) (κ : Type) (_ : Countable κ)
      (A : κ → LiftedChart om m δ J)
      (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
      (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
      ∃ Φ, IsTypeInvariantZeroAll (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ := by
  have D := polyfoldData_of_theorem_2_13 (om := om) (m := m) (theorem_2_13 Unit) h0 hmono hlt
  obtain ⟨κ, hκ, A, hest, hcov, hA⟩ := exists_covering_of_theorem_2_13 (m := m) (theorem_2_13 Unit) hJ h0 hmono hlt
  exact ⟨D, κ, hκ, A, hcov, hest, hA, theorem_1_12_all_perturbations_zero hJ h0 h1 hmono hlt g c D A hcov hest hA hd⟩

end Final

end GWMemoir.General
