import GWMemoir.General.RenumberingSection
import GWMemoir.General.RenumberingEvaluation
import GWMemoir.General.JFamilyJoinedByArcs

/-!
# Theorem 1.12: super-symmetry

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.4, Theorem 1.12 (p. 10).

Let `σ` be a permutation of `{1, …, m}` and `s : Q^m → Q^m`, `s(w)_i = w_{σ(i)}`.  The renumbering `[α] ↦ [α^σ]` of `Z_{g,m,A}` carries the
section `∂̄_J` for a covering `A` to the section `∂̄_J` for the covering `A^σ`, and it respects the complex orientations; moreover
`ev([α^σ]) = s(ev([α]))`.  Since the integrals do not depend on the covering, for all admissible perturbations and all closed forms `τ`

`∫_{(S(∂̄_J, λ'), ϑ')} ev^*τ = ∫_{(S(∂̄_J, λ), ϑ)} ev^*(s^*τ)`.

For the exchange of two neighbours this gives the super-symmetry of `Φ`.

## Main results

* `PolyfoldData.renumberingFunctor`: the renumbering for transition data as in Theorem 3.13;
* `isFactorInvariant_of_equivalence`, `isFactorInvariantZero_of_equivalence`: invariance from an equivalence of two sections;
* **`isFactorInvariant_gwOrientation`**, **`isFactorInvariantZero_gwOrientation`**: the integrals are invariant under all permutations;
* **`theorem_1_12_classes_symmetric`**, **`theorem_1_12_classes_index_zero_symmetric`**: there is exactly one multilinear form `Φ` for one
  covering, and `Φ([α₁], …, [α_m]) = (-1)^{deg α_i deg α_{i+1}} Φ(…, [α_{i+1}], [α_i], …)`;
* **`theorem_1_12_unique_symmetric`**, **`theorem_1_12_unique_zero_symmetric`**: the same for the one form which belongs to all compatible
  `J`, all coverings and all perturbations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir.General

open GWMemoir GoodData GoodData.UniformizingDomain

section Functor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

/-- **The renumbering of `Z_{g,m,A}`** for transition data as in Theorem 3.13. -/
def PolyfoldData.renumberingFunctor (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) (σ : Equiv.Perm (Fin m))
    (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q)) {κ : Type} (A : κ → LiftedChart om m δ J)
    (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space), Nonempty (StableMap.Iso γ (fam (A i).hT (par x)))) :
    RenumberingFunctor σ h0 h1 g c D.metrizable_natTop A hcov (covers_permutedChart σ hcov) (D.liftedTransitionsSmooth A)
      (D.liftedTransitionsSmooth fun j => permutedChart σ (A j)) :=
  GWMemoir.General.renumberingFunctor σ h0 h1 g c D.metrizable_natTop A hcov (covers_permutedChart σ hcov) (D.liftedTransitionsSmooth A)
    (D.liftedTransitionsSmooth fun j => permutedChart σ (A j)) fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩

end Functor

section Abstract

variable {Y Z Y' Z' : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace Y'] [TopologicalSpace Z']
  {p : Y → Z} {p' : Y' → Z'} {b : StrongPolyfoldBundle p} {b' : StrongPolyfoldBundle p'}
  {s : FredholmSection b} {s' : FredholmSection b'} {o : OrientationRep s} {o' : OrientationRep s'} (H : OrientedEquivalence o o')
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {I : ModelWithCorners ℝ F K} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold I ∞ M] {m : ℕ}
  {X : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {h : X ≃ₜ (Fin m → M)}
  {ev : ScMap b.polyfold (manifoldClass (ModelWithCorners.pi fun _ : Fin m => I) (Fin m → M) h)}
  {ev' : ScMap b'.polyfold (manifoldClass (ModelWithCorners.pi fun _ : Fin m => I) (Fin m → M) h)} {σ : Equiv.Perm (Fin m)}

include H in
/-- **Invariance from an equivalence**, positive index: an equivalence from the section `s` to a section `s'` with `ev' ∘ r = s_σ ∘ ev`, where
the integrals of `ev^*τ` for `s` and of `ev'^*τ` for `s'` are equal. -/
theorem isFactorInvariant_of_equivalence (hbump : b'.polyfold.AdmitsBumpFunctions) (hbd : b'.polyfold.boundary = ∅)
    (hcs : s'.1.HasCompactSolutionSet) {k : ℕ} (hI : CanonicalInput_all o' (k + 1)) (hne : (admissiblePerturbations o k).Nonempty)
    (he : BundleHomeo.IsMapOver H.bundleMap (ScMap.comp (manifoldClass_isEffective h) ev (factorPerm (I := I) h σ)) ev')
    (hcmp : ∀ P ∈ admissiblePerturbations o k, ∀ P' ∈ admissiblePerturbations o' k, ∀ τ, ScForm.d τ = 0 →
      P.integral (ev.pullback (k + 1) τ) = P'.integral (ev'.pullback (k + 1) τ)) : IsFactorInvariant h o k ev σ := by
  obtain ⟨P, hP⟩ := hne
  obtain ⟨R, hR⟩ := admissiblePerturbations_nonempty hbump hbd hcs hI
  refine ⟨P, hP, P, hP, fun τ => ?_⟩
  rw [hcmp P hP R hR τ.1 τ.2, ← H.integral_pullback_eq hbump hbd hcs hI hP hR he τ.2, ScMap.pullback_comp, LinearMap.comp_apply]

include H in
/-- **Invariance from an equivalence**, index `0`. -/
theorem isFactorInvariantZero_of_equivalence (hbump : b'.polyfold.AdmitsBumpFunctions) (hbd : b'.polyfold.boundary = ∅)
    (hcs : s'.1.HasCompactSolutionSet) (hI : CanonicalInput_all o' 0) (hne : (admissiblePointPerturbations o).Nonempty)
    (he : BundleHomeo.IsMapOver H.bundleMap (ScMap.comp (manifoldClass_isEffective h) ev (factorPerm (I := I) h σ)) ev')
    (hcmp : ∀ P ∈ admissiblePointPerturbations o, ∀ P' ∈ admissiblePointPerturbations o', ∀ τ, ScForm.d τ = 0 →
      P.count (ev.pullback 0 τ) = P'.count (ev'.pullback 0 τ)) : IsFactorInvariantZero h o ev σ := by
  obtain ⟨P, hP⟩ := hne
  obtain ⟨R, hR⟩ := admissiblePointPerturbations_nonempty hbump hbd hcs hI
  refine ⟨P, hP, P, hP, fun τ => ?_⟩
  rw [hcmp P hP R hR τ.1 τ.2, ← H.count_pullback_eq hbump hbd hcs hI hP hR he τ.2, ScMap.pullback_comp, LinearMap.comp_apply]

end Abstract

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}
  (hJ : IsCompatible om J) (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q)) (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ))

section One

variable {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space), Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A) (σ : Equiv.Perm (Fin m))

/-! ## 1. The integrals -/

set_option maxHeartbeats 800000 in -- the two models are unfolded
include hmono hlt in
/-- **The integrals of `ev^*τ` are invariant under all permutations of the factors of `Q^m`** (positive index). -/
theorem isFactorInvariant_gwOrientation {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    IsFactorInvariant Homeomorph.ulift (gwOrientation hJ h0 h1 g c D A hcov hest hA) k (gwEvaluation h0 h1 g c D A hcov) σ := by
  have hc := covers_permutedChart σ hcov
  have he := fun j => estimates_permutedChart σ (hest j)
  have hS := coversSmoothPart_permutedChart σ hA
  have b1 := type_bump h0 h1 g c D.metrizable_natTop _ hc (D.liftedTransitionsSmooth fun j => permutedChart σ (A j))
  have b2 := type_boundary h0 h1 g c D.metrizable_natTop _ hc (D.liftedTransitionsSmooth fun j => permutedChart σ (A j))
  have hcs := compact_solutionSet_gwSection (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D _ hc he
  have hI := canonicalInput_gwOrientation h0 h1 g c D hJ _ hc he hS hmono hlt hd
  have hne := (theorem_1_12_classes (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A hcov hest hA hd).choose_spec.nonempty
  have hev := (D.renumberingFunctor σ h0 h1 g c A hcov).isMapOver_ev hJ hest hA
  have hcmp := fun P hP P' hP' τ hτ => integral_typeEv_eq_of_covers (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A _ hcov hc hest he hA hS hd
    (P := P) (P' := P') hP hP' (τ := τ) hτ
  have key := isFactorInvariant_of_equivalence (h := Homeomorph.ulift) (I := 𝓘(ℝ, E)) (M := Q) (σ := σ)
    (ev := gwEvaluation h0 h1 g c D A hcov) (ev' := gwEvaluation h0 h1 g c D _ hc)
    (o := gwOrientation hJ h0 h1 g c D A hcov hest hA) (o' := gwOrientation hJ h0 h1 g c D (fun j => permutedChart σ (A j)) hc he hS)
    (renumberingEquivalence (D.renumberingFunctor σ h0 h1 g c A hcov) hJ.isTame
      (fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩) hA hS hest he)
  have key1 := key b1 b2 hcs (k := k)
  have key2 := key1 hI
  have key3 := key2 hne
  have key4 := key3 hev
  have key5 := key4 fun P hP P' hP' τ hτ => by
    have h := hcmp P hP P' hP' τ hτ
    with_reducible exact h
  with_reducible exact key5

set_option maxHeartbeats 800000 in -- the two models are unfolded
include hmono hlt in
/-- **The counts of `ev^*τ` are invariant under all permutations of the factors of `Q^m`** (index `0`). -/
theorem isFactorInvariantZero_gwOrientation (hd : IsExpectedIndex m J g c (0 : ℕ)) :
    IsFactorInvariantZero Homeomorph.ulift (gwOrientation hJ h0 h1 g c D A hcov hest hA) (gwEvaluation h0 h1 g c D A hcov) σ := by
  have hc := covers_permutedChart σ hcov
  have he := fun j => estimates_permutedChart σ (hest j)
  have hS := coversSmoothPart_permutedChart σ hA
  have b1 := type_bump h0 h1 g c D.metrizable_natTop _ hc (D.liftedTransitionsSmooth fun j => permutedChart σ (A j))
  have b2 := type_boundary h0 h1 g c D.metrizable_natTop _ hc (D.liftedTransitionsSmooth fun j => permutedChart σ (A j))
  have hcs := compact_solutionSet_gwSection (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D _ hc he
  have hI := canonicalInput_gwOrientation h0 h1 g c D hJ _ hc he hS hmono hlt hd
  have hne := (theorem_1_12_classes_index_zero (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A hcov hest hA hd).choose_spec.nonempty
  have hev := (D.renumberingFunctor σ h0 h1 g c A hcov).isMapOver_ev hJ hest hA
  have hcmp := fun P hP P' hP' τ hτ => count_typeEv_eq_of_covers (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A _ hcov hc hest he hA hS hd
    (P := P) (P' := P') hP hP' (τ := τ) hτ
  have key := isFactorInvariantZero_of_equivalence (h := Homeomorph.ulift) (I := 𝓘(ℝ, E)) (M := Q) (σ := σ)
    (ev := gwEvaluation h0 h1 g c D A hcov) (ev' := gwEvaluation h0 h1 g c D _ hc)
    (o := gwOrientation hJ h0 h1 g c D A hcov hest hA) (o' := gwOrientation hJ h0 h1 g c D (fun j => permutedChart σ (A j)) hc he hS)
    (renumberingEquivalence (D.renumberingFunctor σ h0 h1 g c A hcov) hJ.isTame
      (fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩) hA hS hest he)
  have key1 := key b1 b2 hcs
  have key2 := key1 hI
  have key3 := key2 hne
  have key4 := key3 hev
  have key5 := key4 fun P hP P' hP' τ hτ => by
    have h := hcmp P hP P' hP' τ hτ
    with_reducible exact h
  with_reducible exact key5

end One

/-! ## 2. Super-symmetry -/

/-- **`Φ` is super-symmetric**: `Φ([α₁], …, [α_m]) = (-1)^{deg α_i deg α_{i+1}} Φ([α₁], …, [α_{i+1}], [α_i], …, [α_m])` for all `i`. -/
def IsSuperSymmetric (Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < m) (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)),
    Φ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d j) (α j)) = (-1 : ℝ) ^ (d ⟨i, by omega⟩ * d ⟨i + 1, hi⟩) *
      Φ fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j))
        (α (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j))

section Two

variable {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space), Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A)

include hmono hlt in
/-- **The invariant of positive index is super-symmetric.** -/
theorem isSuperSymmetric_of_isTypeInvariant {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ))
    {Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ}
    (hΦ : IsTypeInvariant (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ) : IsSuperSymmetric Φ :=
  fun i hi => hΦ.swap i hi (isFactorInvariant_gwOrientation hJ h0 h1 hmono hlt g c D A hcov hest hA _ hd)

include hmono hlt in
/-- **The invariant of index `0` is super-symmetric.** -/
theorem isSuperSymmetric_of_isTypeInvariantZero (hd : IsExpectedIndex m J g c (0 : ℕ))
    {Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ}
    (hΦ : IsTypeInvariantZero (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ) : IsSuperSymmetric Φ :=
  fun i hi => hΦ.swap i hi (isFactorInvariantZero_gwOrientation hJ h0 h1 hmono hlt g c D A hcov hest hA _ hd)

include hmono hlt in
/-- **Memoir Theorem 1.12 in the multilinear form with super-symmetry, positive index**, for one covering. -/
theorem theorem_1_12_classes_symmetric {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃ Φ, IsTypeInvariant (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ ∧ IsSuperSymmetric Φ :=
  let ⟨Φ, h⟩ := theorem_1_12_classes (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A hcov hest hA hd
  ⟨Φ, h, isSuperSymmetric_of_isTypeInvariant hJ h0 h1 hmono hlt g c D A hcov hest hA hd h⟩

include hmono hlt in
/-- **Memoir Theorem 1.12 in the multilinear form with super-symmetry, index `0`**, for one covering. -/
theorem theorem_1_12_classes_index_zero_symmetric (hd : IsExpectedIndex m J g c (0 : ℕ)) :
    ∃ Φ, IsTypeInvariantZero (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ ∧ IsSuperSymmetric Φ :=
  let ⟨Φ, h⟩ := theorem_1_12_classes_index_zero (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A hcov hest hA hd
  ⟨Φ, h, isSuperSymmetric_of_isTypeInvariantZero hJ h0 h1 hmono hlt g c D A hcov hest hA hd h⟩

end Two

include hJ hmono hlt in
/-- **Memoir Theorem 1.12, positive index: one super-symmetric form for all choices.**  There is exactly one multilinear form `Φ` on
`H^*(Q; ℝ)` whose values are the integrals of `ev₁^*α₁ ∧ … ∧ ev_m^*α_m` for all compatible `J'`, all coverings and all perturbations, and
it is super-symmetric. -/
theorem theorem_1_12_unique_symmetric {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃ Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ, IsSuperSymmetric Φ ∧
      (∀ (J' : AlmostComplexStructure E Q) (hJ' : IsCompatible om J') (κ : Type) (A : κ → LiftedChart om m δ J')
        (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ'.isTame A),
        IsTypeInvariantAll (gwOrientation hJ' h0 h1 g c D A hcov hest hA) k Φ) ∧
      ∀ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ,
        (∀ (J' : AlmostComplexStructure E Q) (hJ' : IsCompatible om J') (κ : Type) (A : κ → LiftedChart om m δ J')
          (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ'.isTame A),
          IsTypeInvariantAll (gwOrientation hJ' h0 h1 g c D A hcov hest hA) k Φ') → Φ' = Φ := by
  obtain ⟨Φ, h, hu⟩ := theorem_1_12_unique hJ h0 h1 hmono hlt g c D hd
  obtain ⟨κ, -, A, hest, hcov, hA⟩ := exists_covering_of_theorem_2_13 (om := om) (m := m) (theorem_2_13 Unit) hJ h0 hmono hlt
  exact ⟨Φ, isSuperSymmetric_of_isTypeInvariant hJ h0 h1 hmono hlt g c D A hcov hest hA hd (h J hJ κ A hcov hest hA).toIsTypeInvariant, h, hu⟩

include hJ hmono hlt in
/-- **Memoir Theorem 1.12, index `0`: one super-symmetric form for all choices.** -/
theorem theorem_1_12_unique_zero_symmetric (hd : IsExpectedIndex m J g c (0 : ℕ)) :
    ∃ Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ, IsSuperSymmetric Φ ∧
      (∀ (J' : AlmostComplexStructure E Q) (hJ' : IsCompatible om J') (κ : Type) (A : κ → LiftedChart om m δ J')
        (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ'.isTame A),
        IsTypeInvariantZeroAll (gwOrientation hJ' h0 h1 g c D A hcov hest hA) Φ) ∧
      ∀ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ,
        (∀ (J' : AlmostComplexStructure E Q) (hJ' : IsCompatible om J') (κ : Type) (A : κ → LiftedChart om m δ J')
          (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ'.isTame A),
          IsTypeInvariantZeroAll (gwOrientation hJ' h0 h1 g c D A hcov hest hA) Φ') → Φ' = Φ := by
  obtain ⟨Φ, h, hu⟩ := theorem_1_12_unique_zero hJ h0 h1 hmono hlt g c D hd
  obtain ⟨κ, -, A, hest, hcov, hA⟩ := exists_covering_of_theorem_2_13 (om := om) (m := m) (theorem_2_13 Unit) hJ h0 hmono hlt
  exact ⟨Φ, isSuperSymmetric_of_isTypeInvariantZero hJ h0 h1 hmono hlt g c D A hcov hest hA hd
    (h J hJ κ A hcov hest hA).toIsTypeInvariantZero, h, hu⟩

end GWMemoir.General
