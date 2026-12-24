import GWMemoir.General.IndependenceForms
import GWMemoir.General.JFamilyInvariants

/-!
# Independence of the almost complex structure for all closed forms, and for the invariants with `γ^*β`

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §1.4,
Theorem 1.12 and the paragraph after Remark 1.13.

An arc of Cauchy–Riemann sections from `J₀` to `J₁` (`CRSectionArc`) lies over the identity of `Z_{g,m,A}`.  Hence the integrals of an
arbitrary closed form on `Z_{g,m,A}` over the solution sets for `J₀` and for `J₁` agree.  The maps `γ` and `ev` do not depend on the
almost complex structure, so that this applies to `γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m`.

## Main results

* **`CRSectionArc.integral_eq_closed`**, **`CRSectionArc.count_eq_closed`**: `∫_{(S(∂̄_{J₀}, λ), ϑ)} θ = ∫_{(S(∂̄_{J₁}, λ'), ϑ')} θ` for every
  closed form `θ` on `Z_{g,m,A}`;
* `CRSectionArc.isGWPairing_unique`, `CRSectionArc.isGWPairingZero_unique`: the multilinear map `H^*(Q)^m → H^*(M̄_{g,m})'` is the same
  for `J₀` and `J₁`;
* **`existsUnique_pairing_of_arcs`**, **`existsUnique_pairing_zero_of_arcs`**: if any two compatible almost complex structures are joined
  by arcs (`JoinedByArcs`), there is exactly one multilinear map `H^*(Q; ℝ)^m → H^*(M̄_{g,m}; ℝ)'` which is the invariant of Theorem 1.12
  for all compatible `J`, all coverings, and all admissible perturbations.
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

/-! ## 1. An arc -/

namespace CRSectionArc

variable {J₀ J₁ : AlmostComplexStructure E Q} {hJ₀ : IsCompatible om J₀} {hJ₁ : IsCompatible om J₁}
  {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  {g : ℤ} {c : Module.Dual ℝ (DeRhamH2 E Q)} {D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)}
  {κ₀ κ₁ : Type} {A₀ : κ₀ → LiftedChart om m δ J₀} {A₁ : κ₁ → LiftedChart om m δ J₁}
  {hcov₀ : CoversStableMaps A₀} {hcov₁ : CoversStableMaps A₁}
  {hest₀ : ∀ i, (A₀ i).V.CRSectionEstimates (A₀ i).short} {hest₁ : ∀ i, (A₁ i).V.CRSectionEstimates (A₁ i).short}
  {hA₀ : CoversSmoothPart hJ₀.isTame A₀} {hA₁ : CoversSmoothPart hJ₁.isTame A₁}
  (𝒜 : CRSectionArc hJ₀ hJ₁ h0 h1 g c D A₀ A₁ hcov₀ hcov₁ hest₀ hest₁ hA₀ hA₁)

include 𝒜 hmono hlt in
set_option maxHeartbeats 1600000 in -- the section and its orientation are unfolded
/-- **The integrals of a closed form `θ` on `Z_{g,m,A}` for `J₀` and `J₁` agree**, index `k + 1`. -/
theorem integral_eq_closed {k : ℕ} (hd : IsExpectedIndex m J₀ g c (k + 1 : ℕ))
    {P : OrientedPerturbation (gwSection h0 h1 g c D A₀ hcov₀ hest₀).1 k}
    {P' : OrientedPerturbation (gwSection h0 h1 g c D A₁ hcov₁ hest₁).1 k}
    (hP : P ∈ admissiblePerturbations (gwOrientation hJ₀ h0 h1 g c D A₀ hcov₀ hest₀ hA₀) k)
    (hP' : P' ∈ admissiblePerturbations (gwOrientation hJ₁ h0 h1 g c D A₁ hcov₁ hest₁ hA₁) k)
    {θ : ScForm (gwBase h0 h1 g c D A₀ hcov₀) (k + 1)} (hθ : ScForm.d θ = 0) :
    P.integral θ = P'.integral (castForm (gwBase_eq h0 h1 g c D A₀ A₁ hcov₀ hcov₁) (k + 1) θ) := by
  have b1 := gw_bump h0 h1 g c D A₀ hcov₀
  have b2 := gw_boundary h0 h1 g c D A₀ hcov₀
  have hI := canonicalInput_gwOrientation h0 h1 g c D hJ₀ A₀ hcov₀ hest₀ hA₀ hmono hlt hd
  have hI' := canonicalInput_gwOrientation h0 h1 g c D hJ₁ A₁ hcov₁ hest₁ hA₁ hmono hlt
      ((isExpectedIndex_iff_of_isCompatible hJ₀ hJ₁ m g c _).2 hd)
  have hcs := (pullbackSectionRep _ (gwOrientation hJ₀ h0 h1 g c D A₀ hcov₀ hest₀ hA₀).a.hS
    (gwOrientation hJ₁ h0 h1 g c D A₁ hcov₁ hest₁ hA₁).a 𝒜.Ψ 𝒜.isEquivalence 𝒜.F 𝒜.isFredholm 𝒜.comm).hasCompactSolutionSet_iff.2
      𝒜.arc.H.isCompact_one
  obtain ⟨P₁, hP₁⟩ := admissiblePerturbations_nonempty b1 b2 hcs (𝒜.arc.canonicalInput_one b1 b2 hI)
  refine (𝒜.arc.integral_eq b1 b2 hI hP hP₁ hθ).trans ?_
  exact (pullbackEquivalence _ _ _ 𝒜.Ψ 𝒜.isEquivalence 𝒜.F 𝒜.isFredholm 𝒜.comm 𝒜.isTame
    (isTame_gwOrientation h0 h1 g c D hJ₁ A₁ hcov₁ hest₁ hA₁) b1 b2 (gw_bump h0 h1 g c D A₁ hcov₁)
    (gw_boundary h0 h1 g c D A₁ hcov₁)).integral_eq (gw_bump h0 h1 g c D A₁ hcov₁) (gw_boundary h0 h1 g c D A₁ hcov₁)
      (gwSection_hasCompactSolutionSet hJ₁ h0 h1 hmono hlt g c D A₁ hcov₁ hest₁) hI' hP₁ hP'
      (isFormMap_castForm 𝒜.base_eq _ _ θ) (d_castForm_eq_zero _ hθ)

include 𝒜 hmono hlt in
set_option maxHeartbeats 1600000 in -- the section and its orientation are unfolded
/-- **The counts of a closed function on `Z_{g,m,A}` for `J₀` and `J₁` agree**, index `0`. -/
theorem count_eq_closed (hd : IsExpectedIndex m J₀ g c (0 : ℕ))
    {P : PointOrientedPerturbation (gwSection h0 h1 g c D A₀ hcov₀ hest₀).1}
    {P' : PointOrientedPerturbation (gwSection h0 h1 g c D A₁ hcov₁ hest₁).1}
    (hP : P ∈ admissiblePointPerturbations (gwOrientation hJ₀ h0 h1 g c D A₀ hcov₀ hest₀ hA₀))
    (hP' : P' ∈ admissiblePointPerturbations (gwOrientation hJ₁ h0 h1 g c D A₁ hcov₁ hest₁ hA₁))
    {θ : ScForm (gwBase h0 h1 g c D A₀ hcov₀) 0} (hθ : ScForm.d θ = 0) :
    P.count θ = P'.count (castForm (gwBase_eq h0 h1 g c D A₀ A₁ hcov₀ hcov₁) 0 θ) := by
  have b1 := gw_bump h0 h1 g c D A₀ hcov₀
  have b2 := gw_boundary h0 h1 g c D A₀ hcov₀
  have hI := canonicalInput_gwOrientation h0 h1 g c D hJ₀ A₀ hcov₀ hest₀ hA₀ hmono hlt hd
  have hI' := canonicalInput_gwOrientation h0 h1 g c D hJ₁ A₁ hcov₁ hest₁ hA₁ hmono hlt
      ((isExpectedIndex_iff_of_isCompatible hJ₀ hJ₁ m g c _).2 hd)
  have hcs := (pullbackSectionRep _ (gwOrientation hJ₀ h0 h1 g c D A₀ hcov₀ hest₀ hA₀).a.hS
    (gwOrientation hJ₁ h0 h1 g c D A₁ hcov₁ hest₁ hA₁).a 𝒜.Ψ 𝒜.isEquivalence 𝒜.F 𝒜.isFredholm 𝒜.comm).hasCompactSolutionSet_iff.2
      𝒜.arc.H.isCompact_one
  obtain ⟨P₁, hP₁⟩ := admissiblePointPerturbations_nonempty b1 b2 hcs (𝒜.arc.canonicalInput_one b1 b2 hI)
  refine (𝒜.arc.count_eq b1 b2 hI hP hP₁ hθ).trans ?_
  exact (pullbackEquivalence _ _ _ 𝒜.Ψ 𝒜.isEquivalence 𝒜.F 𝒜.isFredholm 𝒜.comm 𝒜.isTame
    (isTame_gwOrientation h0 h1 g c D hJ₁ A₁ hcov₁ hest₁ hA₁) b1 b2 (gw_bump h0 h1 g c D A₁ hcov₁)
    (gw_boundary h0 h1 g c D A₁ hcov₁)).count_eq (gw_bump h0 h1 g c D A₁ hcov₁) (gw_boundary h0 h1 g c D A₁ hcov₁)
      (gwSection_hasCompactSolutionSet hJ₁ h0 h1 hmono hlt g c D A₁ hcov₁ hest₁) hI' hP₁ hP'
      (isFormMap_castForm 𝒜.base_eq _ _ θ) (d_castForm_eq_zero _ hθ)

include 𝒜 in
/-- **The evaluation maps for `J₀` and `J₁` are the same.** -/
theorem castMap_typeEv : castMap (gwBase_eq h0 h1 g c D A₀ A₁ hcov₀ hcov₁)
    (typeEv h0 h1 g c D.metrizable_natTop A₀ hcov₀ (D.liftedTransitionsSmooth A₀)) =
      typeEv h0 h1 g c D.metrizable_natTop A₁ hcov₁ (D.liftedTransitionsSmooth A₁) :=
  castMap_eq_of_isMapOver 𝒜.base_eq _ 𝒜.isMapOver

variable {hmono hlt} {h3 : 3 ≤ 2 * g + m}
  {Φ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ)}

include 𝒜 in
/-- **The multilinear map of Theorem 1.12 with the factor `γ^*β` is the same for `J₀` and `J₁`** (positive index). -/
theorem isGWPairing_unique {k : ℕ} (hd : IsExpectedIndex m J₀ g c (k + 1 : ℕ))
    (hΦ : IsGWPairing hmono hlt h3 (gwOrientation hJ₀ h0 h1 g c D A₀ hcov₀ hest₀ hA₀) k Φ)
    (hΦ' : IsGWPairing hmono hlt h3 (gwOrientation hJ₁ h0 h1 g c D A₁ hcov₁ hest₁ hA₁) k Φ') : Φ = Φ' := by
  obtain ⟨P, hP⟩ := hΦ.nonempty
  obtain ⟨P', hP'⟩ := hΦ'.nonempty
  refine hΦ'.unique Φ ⟨P', hP', fun d α l β => ?_⟩
  refine Eq.trans ?_ (hΦ.integral_eq P hP d α l β)
  have h := 𝒜.integral_eq_closed hmono hlt hd hP hP' (d_gwGammaProduct h0 h1 hmono hlt g h3 c D A₀ hcov₀ (k + 1) β α)
  rw [castForm_gwGammaProduct h0 h1 hmono hlt g h3 c D A₀ A₁ hcov₀ hcov₁ 𝒜.castMap_typeEv] at h
  exact h.symm

include 𝒜 in
/-- **The multilinear map of Theorem 1.12 with the factor `γ^*β` is the same for `J₀` and `J₁`** (index `0`). -/
theorem isGWPairingZero_unique (hd : IsExpectedIndex m J₀ g c (0 : ℕ))
    (hΦ : IsGWPairingZero hmono hlt h3 (gwOrientation hJ₀ h0 h1 g c D A₀ hcov₀ hest₀ hA₀) Φ)
    (hΦ' : IsGWPairingZero hmono hlt h3 (gwOrientation hJ₁ h0 h1 g c D A₁ hcov₁ hest₁ hA₁) Φ') : Φ = Φ' := by
  obtain ⟨P, hP⟩ := hΦ.nonempty
  obtain ⟨P', hP'⟩ := hΦ'.nonempty
  refine hΦ'.unique Φ ⟨P', hP', fun d α l β => ?_⟩
  refine Eq.trans ?_ (hΦ.count_eq P hP d α l β)
  have h := 𝒜.count_eq_closed hmono hlt hd hP hP' (d_gwGammaProduct h0 h1 hmono hlt g h3 c D A₀ hcov₀ 0 β α)
  rw [castForm_gwGammaProduct h0 h1 hmono hlt g h3 c D A₀ A₁ hcov₀ hcov₁ 𝒜.castMap_typeEv] at h
  exact h.symm

end CRSectionArc

/-! ## 2. One multilinear map for all choices -/

section Choices

variable {J₀ : AlmostComplexStructure E Q} (hJ₀ : IsCompatible om J₀)
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  (g : ℤ) (h3 : 3 ≤ 2 * g + m) (c : Module.Dual ℝ (DeRhamH2 E Q)) (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ))

include hJ₀ in
set_option maxHeartbeats 1600000 in
/-- **Memoir Theorem 1.12 with the factor `γ^*β`, positive index, one multilinear map for all choices.**  Let
`k + 1 = 2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m` and `2g + m ≥ 3`.  If the Cauchy–Riemann sections are joined by arcs, there is exactly one
multilinear map `Φ : H^*(Q; ℝ)^m → H^*(M̄_{g,m}; ℝ)'` such that for every compatible `J`, every covering by lifted families adapted to
the maps on surfaces without nodes, and every admissible perturbation, for any control pair,
`Φ([α₁], …, [α_m])([β]) = ∫_{(S(∂̄_J, λ), ϑ)} γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m`. -/
theorem existsUnique_pairing_of_arcs (harc : JoinedByArcs om m δ) {k : ℕ} (hd : IsExpectedIndex m J₀ g c (k + 1 : ℕ)) :
    ∃! Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ),
      ∀ (J : AlmostComplexStructure E Q) (hJ : IsCompatible om J) (κ : Type) (A : κ → LiftedChart om m δ J)
        (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
        IsGWPairing hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ := by
  obtain ⟨κ₀, -, A₀, hest₀, hcov₀, hA₀⟩ := exists_gwCovering hJ₀ h0 hmono hlt
  obtain ⟨Φ, hΦ⟩ := theorem_1_12_pairing hJ₀ h0 h1 hmono hlt g h3 c D A₀ hcov₀ hest₀ hA₀ hd
  have key : ∀ (J : AlmostComplexStructure E Q) (hJ : IsCompatible om J) (κ : Type) (A : κ → LiftedChart om m δ J)
      (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
      IsGWPairing hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ := by
    intro J hJ κ A hcov hest hA
    have hd' := (isExpectedIndex_iff_of_isCompatible hJ₀ hJ m g c _).2 hd
    obtain ⟨Φ', hΦ'⟩ := theorem_1_12_pairing hJ h0 h1 hmono hlt g h3 c D A hcov hest hA hd'
    obtain ⟨_, _, B₀, B₁, k₀, k₁, e₀, e₁, b₀, b₁, ⟨𝒜⟩⟩ := harc J₀ J hJ₀ hJ h0 h1 g c D
    obtain ⟨Φ₀, hΦ₀⟩ := theorem_1_12_pairing hJ₀ h0 h1 hmono hlt g h3 c D B₀ k₀ e₀ b₀ hd
    obtain ⟨Φ₁, hΦ₁⟩ := theorem_1_12_pairing hJ h0 h1 hmono hlt g h3 c D B₁ k₁ e₁ b₁ hd'
    have a1 := isGWPairing_unique_of_covers hJ₀ h0 h1 hmono hlt g h3 c D A₀ B₀ hcov₀ k₀ hest₀ e₀ hA₀ b₀ hd hΦ hΦ₀
    have a2 := 𝒜.isGWPairing_unique hd hΦ₀ hΦ₁
    have a3 := isGWPairing_unique_of_covers hJ h0 h1 hmono hlt g h3 c D B₁ A k₁ hcov e₁ hest b₁ hA hd' hΦ₁ hΦ'
    rw [a1.trans (a2.trans a3)]
    exact hΦ'
  exact ⟨Φ, key, fun Φ' h => isGWPairing_unique_of_covers hJ₀ h0 h1 hmono hlt g h3 c D A₀ A₀
    hcov₀ hcov₀ hest₀ hest₀ hA₀ hA₀ hd (h J₀ hJ₀ κ₀ A₀ hcov₀ hest₀ hA₀) hΦ⟩

include hJ₀ in
set_option maxHeartbeats 1600000 in
/-- **Memoir Theorem 1.12 with the factor `γ^*β`, index `0`, one multilinear map for all choices**, with the weighted signed counts of
`γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m`. -/
theorem existsUnique_pairing_zero_of_arcs (harc : JoinedByArcs om m δ) (hd : IsExpectedIndex m J₀ g c (0 : ℕ)) :
    ∃! Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ),
      ∀ (J : AlmostComplexStructure E Q) (hJ : IsCompatible om J) (κ : Type) (A : κ → LiftedChart om m δ J)
        (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
        IsGWPairingZero hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ := by
  obtain ⟨κ₀, -, A₀, hest₀, hcov₀, hA₀⟩ := exists_gwCovering hJ₀ h0 hmono hlt
  obtain ⟨Φ, hΦ⟩ := theorem_1_12_pairing_zero hJ₀ h0 h1 hmono hlt g h3 c D A₀ hcov₀ hest₀ hA₀ hd
  have key : ∀ (J : AlmostComplexStructure E Q) (hJ : IsCompatible om J) (κ : Type) (A : κ → LiftedChart om m δ J)
      (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
      IsGWPairingZero hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ := by
    intro J hJ κ A hcov hest hA
    have hd' := (isExpectedIndex_iff_of_isCompatible hJ₀ hJ m g c _).2 hd
    obtain ⟨Φ', hΦ'⟩ := theorem_1_12_pairing_zero hJ h0 h1 hmono hlt g h3 c D A hcov hest hA hd'
    obtain ⟨_, _, B₀, B₁, k₀, k₁, e₀, e₁, b₀, b₁, ⟨𝒜⟩⟩ := harc J₀ J hJ₀ hJ h0 h1 g c D
    obtain ⟨Φ₀, hΦ₀⟩ := theorem_1_12_pairing_zero hJ₀ h0 h1 hmono hlt g h3 c D B₀ k₀ e₀ b₀ hd
    obtain ⟨Φ₁, hΦ₁⟩ := theorem_1_12_pairing_zero hJ h0 h1 hmono hlt g h3 c D B₁ k₁ e₁ b₁ hd'
    have a1 := isGWPairingZero_unique_of_covers hJ₀ h0 h1 hmono hlt g h3 c D A₀ B₀ hcov₀ k₀ hest₀ e₀ hA₀ b₀ hd hΦ hΦ₀
    have a2 := 𝒜.isGWPairingZero_unique hd hΦ₀ hΦ₁
    have a3 := isGWPairingZero_unique_of_covers hJ h0 h1 hmono hlt g h3 c D B₁ A k₁ hcov e₁ hest b₁ hA hd' hΦ₁ hΦ'
    rw [a1.trans (a2.trans a3)]
    exact hΦ'
  exact ⟨Φ, key, fun Φ' h => isGWPairingZero_unique_of_covers hJ₀ h0 h1 hmono hlt g h3 c D A₀ A₀
    hcov₀ hcov₀ hest₀ hest₀ hA₀ hA₀ hd (h J₀ hJ₀ κ₀ A₀ hcov₀ hest₀ hA₀) hΦ⟩

end Choices

end GWMemoir.General
