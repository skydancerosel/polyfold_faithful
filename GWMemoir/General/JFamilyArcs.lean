import GWMemoir.General.JFamilyChernNumber
import GWMemoir.General.JFamilyModelPullback
import GWMemoir.General.Theorem112Unconditional

/-!
# Arcs of Cauchy–Riemann sections between two compatible almost complex structures

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §1.4,
Theorem 1.12 and the paragraph after Remark 1.13.

A deformation of `J` gives an arc of Cauchy–Riemann sections.  Let `J₀` and `J₁` be compatible with `ω`.  An arc of oriented
sc-Fredholm sections with compact solution set from `∂̄_{J₀}` to the section of `W_{J₀}` which corresponds to `∂̄_{J₁}` gives the
equality of the integrals over the solution sets of the admissible perturbations.

## Main definitions and results

* `CRSectionArc`: such an arc, for two coverings `A₀`, `A₁` by lifted families for `J₀`, `J₁`;
* `CRSectionArc.integral_eq`, `CRSectionArc.count_eq`: the integrals, resp. the counts for index `0`, agree;
* `CRSectionArc.isTypeInvariant_unique`, `CRSectionArc.isTypeInvariantZero_unique`: the invariants for `A₀` and for `A₁` agree.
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

/-- The family `A` covers the space of stable maps. -/
abbrev CoversStableMaps {J : AlmostComplexStructure E Q} {κ : Type} (A : κ → LiftedChart om m δ J) : Prop :=
  ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space), Nonempty (StableMap.Iso γ (fam (A i).hT (par x)))

section Tame

variable (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) {J : AlmostComplexStructure E Q} (hJ : IsCompatible om J)
  {κ : Type} (A : κ → LiftedChart om m δ J) (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)
  (hA : CoversSmoothPart hJ.isTame A)

/-- `∂̄_J` has tame germs. -/
theorem isTame_gwOrientation : (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A.B.IsScFredholmSectionTame
    (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.F :=
  (g2cCR_theorem_1_11 (isZhou_type D.metrizable_natTop) (isEffective_type D.metrizable_natTop) _ _ _ _ _
    (type_crProps h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest)).1

theorem gw_bump : (typePolyfoldBundle h0 h1 g c D.metrizable_natTop A hcov
    (D.liftedTransitionsSmooth A)).polyfold.AdmitsBumpFunctions :=
  type_bump h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)

theorem gw_boundary : (typePolyfoldBundle h0 h1 g c D.metrizable_natTop A hcov
    (D.liftedTransitionsSmooth A)).polyfold.boundary = ∅ :=
  type_boundary h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)

theorem canonicalInput_gwOrientation (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) {n : ℕ} (hd : IsExpectedIndex m J g c n) :
    CanonicalInput_all (gwOrientation hJ h0 h1 g c D A hcov hest hA) n :=
  ⟨isTame_gwOrientation h0 h1 g c D hJ A hcov hest hA, gwSection_isIndexAt h0 h1 hmono hlt g c D A hcov hest hd rfl⟩

end Tame

/-! ## 1. An arc for two coverings -/

variable {J₀ J₁ : AlmostComplexStructure E Q} (hJ₀ : IsCompatible om J₀) (hJ₁ : IsCompatible om J₁)
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q)) (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ))
  {κ₀ κ₁ : Type} (A₀ : κ₀ → LiftedChart om m δ J₀) (A₁ : κ₁ → LiftedChart om m δ J₁)
  (hcov₀ : CoversStableMaps A₀) (hcov₁ : CoversStableMaps A₁)
  (hest₀ : ∀ i, (A₀ i).V.CRSectionEstimates (A₀ i).short) (hest₁ : ∀ i, (A₁ i).V.CRSectionEstimates (A₁ i).short)
  (hA₀ : CoversSmoothPart hJ₀.isTame A₀) (hA₁ : CoversSmoothPart hJ₁.isTame A₁)

/-- **An arc of Cauchy–Riemann sections from `J₀` to `J₁`** over `Z_{g,m,A}`: a strong bundle equivalence `Ψ` from the model of `W_{J₀}`
to the model of `W_{J₁}` over the identity of `Z`, the section functor `F = Ψ^*∂̄_{J₁}`, and an arc of oriented sc-Fredholm sections
with compact solution set from `∂̄_{J₀}` to `F`, for the complex orientations. -/
structure CRSectionArc where
  /-- the strong bundle equivalence -/
  Ψ : (gwOrientation hJ₀ h0 h1 g c D A₀ hcov₀ hest₀ hA₀).a.S.A ⟶ (gwOrientation hJ₁ h0 h1 g c D A₁ hcov₁ hest₁ hA₁).a.S.A
  isEquivalence : SEP.equivalences Ψ
  /-- the section `Ψ^*∂̄_{J₁}` -/
  F : (gwOrientation hJ₀ h0 h1 g c D A₀ hcov₀ hest₀ hA₀).a.S.A.Obj → (gwOrientation hJ₀ h0 h1 g c D A₀ hcov₀ hest₀ hA₀).a.S.A.W
  isFredholm : (gwOrientation hJ₀ h0 h1 g c D A₀ hcov₀ hest₀ hA₀).a.S.A.E.IsScFredholmSectionFunctor F
  isTame : (gwOrientation hJ₀ h0 h1 g c D A₀ hcov₀ hest₀ hA₀).a.S.A.B.IsScFredholmSectionTame F
  comm : ∀ x, (SEP.Hom.Φ Ψ).obj (F x) = (gwOrientation hJ₁ h0 h1 g c D A₁ hcov₁ hest₁ hA₁).a.F ((SEP.Hom.ϕ Ψ).obj x)
  isMapOver : BundleHomeo.IsMapOver (bundleMap_equivalenceHomeo _ _ Ψ isEquivalence
    (gwOrientation hJ₀ h0 h1 g c D A₀ hcov₀ hest₀ hA₀).a.hS (gwOrientation hJ₁ h0 h1 g c D A₁ hcov₁ hest₁ hA₁).a.hS)
    (typeEv h0 h1 g c D.metrizable_natTop A₀ hcov₀ (D.liftedTransitionsSmooth A₀)) (typeEv h0 h1 g c D.metrizable_natTop A₁ hcov₁ (D.liftedTransitionsSmooth A₁))
  /-- `Ψ` lies over the identity of `Z` -/
  base_eq : ∀ z, (equivalenceHomeo (gwOrientation hJ₀ h0 h1 g c D A₀ hcov₀ hest₀ hA₀).a.S
    (gwOrientation hJ₁ h0 h1 g c D A₁ hcov₁ hest₁ hA₁).a.S Ψ isEquivalence).base z = z
  /-- the arc of oriented sections -/
  arc : ModelOrientation.Arc (ModelOrientation.ofRep (gwOrientation hJ₀ h0 h1 g c D A₀ hcov₀ hest₀ hA₀))
    (pullbackOrientation _ (gwOrientation hJ₀ h0 h1 g c D A₀ hcov₀ hest₀ hA₀).a.hS
      (gwOrientation hJ₁ h0 h1 g c D A₁ hcov₁ hest₁ hA₁) Ψ isEquivalence F isFredholm comm isTame
      (isTame_gwOrientation h0 h1 g c D hJ₁ A₁ hcov₁ hest₁ hA₁) (gw_bump h0 h1 g c D A₀ hcov₀) (gw_boundary h0 h1 g c D A₀ hcov₀)
      (gw_bump h0 h1 g c D A₁ hcov₁) (gw_boundary h0 h1 g c D A₁ hcov₁))

namespace CRSectionArc

variable {hJ₀ hJ₁ h0 h1 g c D A₀ A₁ hcov₀ hcov₁ hest₀ hest₁ hA₀ hA₁}
  (𝒜 : CRSectionArc hJ₀ hJ₁ h0 h1 g c D A₀ A₁ hcov₀ hcov₁ hest₀ hest₁ hA₀ hA₁)

include 𝒜 hmono hlt in
/-- **The integrals for `J₀` and `J₁` agree**: for a closed form `τ` on `Q^m`, index `k + 1`. -/
theorem integral_eq {k : ℕ} (hd : IsExpectedIndex m J₀ g c (k + 1 : ℕ))
    {P : OrientedPerturbation (gwSection h0 h1 g c D A₀ hcov₀ hest₀).1 k}
    {P' : OrientedPerturbation (gwSection h0 h1 g c D A₁ hcov₁ hest₁).1 k}
    (hP : P ∈ admissiblePerturbations (gwOrientation hJ₀ h0 h1 g c D A₀ hcov₀ hest₀ hA₀) k)
    (hP' : P' ∈ admissiblePerturbations (gwOrientation hJ₁ h0 h1 g c D A₁ hcov₁ hest₁ hA₁) k)
    {τ : ScForm (powClass E Q m) (k + 1)} (hτ : ScForm.d τ = 0) :
    P.integral ((typeEv h0 h1 g c D.metrizable_natTop A₀ hcov₀ (D.liftedTransitionsSmooth A₀)).pullback (k + 1) τ) =
      P'.integral ((typeEv h0 h1 g c D.metrizable_natTop A₁ hcov₁ (D.liftedTransitionsSmooth A₁)).pullback (k + 1) τ) :=
  integral_pullback_eq_of_arc _ _ _ 𝒜.Ψ 𝒜.isEquivalence 𝒜.F 𝒜.isFredholm 𝒜.comm 𝒜.isTame
    (isTame_gwOrientation h0 h1 g c D hJ₁ A₁ hcov₁ hest₁ hA₁) (gw_bump h0 h1 g c D A₀ hcov₀) (gw_boundary h0 h1 g c D A₀ hcov₀)
    (gw_bump h0 h1 g c D A₁ hcov₁) (gw_boundary h0 h1 g c D A₁ hcov₁) 𝒜.arc 𝒜.isMapOver
    (gwSection_hasCompactSolutionSet hJ₁ h0 h1 hmono hlt g c D A₁ hcov₁ hest₁)
    (canonicalInput_gwOrientation h0 h1 g c D hJ₀ A₀ hcov₀ hest₀ hA₀ hmono hlt hd)
    (canonicalInput_gwOrientation h0 h1 g c D hJ₁ A₁ hcov₁ hest₁ hA₁ hmono hlt
      ((isExpectedIndex_iff_of_isCompatible hJ₀ hJ₁ m g c _).2 hd)) hP hP' hτ

include 𝒜 hmono hlt in
/-- **The counts for `J₀` and `J₁` agree**, index `0`. -/
theorem count_eq (hd : IsExpectedIndex m J₀ g c (0 : ℕ))
    {P : PointOrientedPerturbation (gwSection h0 h1 g c D A₀ hcov₀ hest₀).1}
    {P' : PointOrientedPerturbation (gwSection h0 h1 g c D A₁ hcov₁ hest₁).1}
    (hP : P ∈ admissiblePointPerturbations (gwOrientation hJ₀ h0 h1 g c D A₀ hcov₀ hest₀ hA₀))
    (hP' : P' ∈ admissiblePointPerturbations (gwOrientation hJ₁ h0 h1 g c D A₁ hcov₁ hest₁ hA₁))
    {τ : ScForm (powClass E Q m) 0} (hτ : ScForm.d τ = 0) :
    P.count ((typeEv h0 h1 g c D.metrizable_natTop A₀ hcov₀ (D.liftedTransitionsSmooth A₀)).pullback 0 τ) = P'.count ((typeEv h0 h1 g c D.metrizable_natTop A₁ hcov₁ (D.liftedTransitionsSmooth A₁)).pullback 0 τ) :=
  count_pullback_eq_of_arc _ _ _ 𝒜.Ψ 𝒜.isEquivalence 𝒜.F 𝒜.isFredholm 𝒜.comm 𝒜.isTame
    (isTame_gwOrientation h0 h1 g c D hJ₁ A₁ hcov₁ hest₁ hA₁) (gw_bump h0 h1 g c D A₀ hcov₀) (gw_boundary h0 h1 g c D A₀ hcov₀)
    (gw_bump h0 h1 g c D A₁ hcov₁) (gw_boundary h0 h1 g c D A₁ hcov₁) 𝒜.arc 𝒜.isMapOver
    (gwSection_hasCompactSolutionSet hJ₁ h0 h1 hmono hlt g c D A₁ hcov₁ hest₁)
    (canonicalInput_gwOrientation h0 h1 g c D hJ₀ A₀ hcov₀ hest₀ hA₀ hmono hlt hd)
    (canonicalInput_gwOrientation h0 h1 g c D hJ₁ A₁ hcov₁ hest₁ hA₁ hmono hlt
      ((isExpectedIndex_iff_of_isCompatible hJ₀ hJ₁ m g c _).2 hd)) hP hP' hτ

include 𝒜 hmono hlt in
set_option maxHeartbeats 1600000 in
/-- **The multilinear forms for `J₀` and `J₁` agree**, positive index. -/
theorem isTypeInvariant_unique {k : ℕ} (hd : IsExpectedIndex m J₀ g c (k + 1 : ℕ))
    {Φ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ}
    (hΦ : IsTypeInvariant (gwOrientation hJ₀ h0 h1 g c D A₀ hcov₀ hest₀ hA₀) k Φ)
    (hΦ' : IsTypeInvariant (gwOrientation hJ₁ h0 h1 g c D A₁ hcov₁ hest₁ hA₁) k Φ') : Φ = Φ' := by
  obtain ⟨P, hP⟩ := hΦ.nonempty
  obtain ⟨P', hP'⟩ := hΦ'.nonempty
  refine hΦ'.unique Φ ⟨P', hP', fun d α => ?_⟩
  refine Eq.trans ?_ (hΦ.integral_eq P hP d α)
  have h := 𝒜.integral_eq hmono hlt hd hP hP' (τ := (closedPowProduct Homeomorph.ulift Homeomorph.ulift (k + 1) α).1)
    (closedPowProduct Homeomorph.ulift Homeomorph.ulift (k + 1) α).2
  rw [← evProduct_eq_pullback, ← evProduct_eq_pullback] at h
  exact h.symm

include 𝒜 hmono hlt in
set_option maxHeartbeats 1600000 in
/-- **The multilinear forms for `J₀` and `J₁` agree**, index `0`. -/
theorem isTypeInvariantZero_unique (hd : IsExpectedIndex m J₀ g c (0 : ℕ))
    {Φ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ}
    (hΦ : IsTypeInvariantZero (gwOrientation hJ₀ h0 h1 g c D A₀ hcov₀ hest₀ hA₀) Φ)
    (hΦ' : IsTypeInvariantZero (gwOrientation hJ₁ h0 h1 g c D A₁ hcov₁ hest₁ hA₁) Φ') : Φ = Φ' := by
  obtain ⟨P, hP⟩ := hΦ.nonempty
  obtain ⟨P', hP'⟩ := hΦ'.nonempty
  refine hΦ'.unique Φ ⟨P', hP', fun d α => ?_⟩
  refine Eq.trans ?_ (hΦ.count_eq P hP d α)
  have h := 𝒜.count_eq hmono hlt hd hP hP' (τ := (closedPowProduct Homeomorph.ulift Homeomorph.ulift 0 α).1)
    (closedPowProduct Homeomorph.ulift Homeomorph.ulift 0 α).2
  rw [← evProduct_eq_pullback, ← evProduct_eq_pullback] at h
  exact h.symm

end CRSectionArc

end GWMemoir.General
