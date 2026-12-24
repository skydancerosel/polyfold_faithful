import GWMemoir.General.JFamilyHomotopyPolyfold
import GWMemoir.General.IndependenceCovers

/-!
# Oriented sections of two bundles which are joined by an arc after an isomorphism

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 and the paragraph after Remark 1.13; HWZ,
*Polyfold and Fredholm Theory*, Theorems 12.5.7, 16.6.6.

For two almost complex structures `J₀`, `J₁` the sections `∂̄_{J₀}` and `∂̄_{J₁}` belong to two strong bundles `W_{J₀}` and `W_{J₁}` over
the same `Z`.  An isomorphism of the bundles carries the second section to a section of the first bundle, and there the two sections
are joined by an arc.  In general let `s` and `s'` be oriented sc-Fredholm sections of strong polyfold bundles `p : Y → Z` and
`p' : Y' → Z'`, let `S` be a model of the first bundle, and let `Ψ : S → S'` be a strong bundle equivalence to the model of `s'`.
Then the section `F = Ψ^*F'` with the orientation `Ψ^*o'` defines an oriented section of `p`, whose invariants are those of `s'`.

## Main definitions and results

* `pullbackSectionRep`, `pullbackFredholmSection`, `pullbackOrientation`: the section `Ψ^*F'` of the bundle on `p`, oriented by `Ψ^*o'`;
* `pullbackEquivalence`: the oriented equivalence to `s'`;
* **`integral_pullback_eq_of_arc`**, **`count_pullback_eq_of_arc`**: if an arc of oriented sc-Fredholm sections joins `s₀` and
  `Ψ^*s'`, then the invariants of `s₀` and `s'` agree.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology CategoryTheory
open Polyfold Polyfold.EPLocalization Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization Polyfold.StrongPolyfoldBundleStructure

noncomputable section

namespace GWMemoir.General

universe u

variable {Y Z Y' Z' : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace Y'] [TopologicalSpace Z']
  {p : Y → Z} {p' : Y' → Z'} {c : StrongPolyfoldBundle p} {c' : StrongPolyfoldBundle p'}

/-! ## 1. The pull-back -/

section Rep

variable (S : StrongPolyfoldBundleStructure p) (hS : ⟦S⟧ = c) (a' : SectionRep c') (Ψ : S.A ⟶ a'.S.A) (hΨ : SEP.equivalences Ψ)
  (F : S.A.Obj → S.A.W) (hF : S.A.E.IsScFredholmSectionFunctor F)
  (hcomm : ∀ x, (SEP.Hom.Φ Ψ).obj (F x) = a'.F ((SEP.Hom.ϕ Ψ).obj x))

/-- **The section of `p` which corresponds to a section of `p'`**, with the section functor `F = Ψ^*F'`. -/
def pullbackSectionRep : SectionRep c where
  S := S
  hS := hS
  F := F
  hF := hF.1
  f := (equivalenceHomeo S a'.S Ψ hΨ).total.symm ∘ a'.f ∘ (equivalenceHomeo S a'.S Ψ hΨ).base
  continuous_f := (Homeomorph.continuous _).comp (a'.continuous_f.comp (Homeomorph.continuous _))
  isSection z := by
    apply (equivalenceHomeo S a'.S Ψ hΨ).base.injective
    rw [← (equivalenceHomeo S a'.S Ψ hΨ).comm]
    change p' ((equivalenceHomeo S a'.S Ψ hΨ).total ((equivalenceHomeo S a'.S Ψ hΨ).total.symm _)) = _
    rw [Homeomorph.apply_symm_apply]
    exact a'.isSection _
  comm x := by
    apply (equivalenceHomeo S a'.S Ψ hΨ).total.injective
    change (equivalenceHomeo S a'.S Ψ hΨ).total ((equivalenceHomeo S a'.S Ψ hΨ).total.symm
      (a'.f ((equivalenceHomeo S a'.S Ψ hΨ).base (S.γ (S.A.X.π x))))) = _
    rw [Homeomorph.apply_symm_apply, equivalenceHomeo_base, equivalenceHomeo_total]
    change a'.f (a'.S.γ (a'.S.A.X.π ((SEP.Hom.ϕ Ψ).obj x))) = a'.S.Γ (a'.S.A.E.toEpGroupoid.π ((SEP.Hom.Φ Ψ).obj (F x)))
    rw [a'.comm, hcomm]

/-- The corresponding sc-Fredholm section. -/
def pullbackFredholmSection : FredholmSection c :=
  ⟨⟦pullbackSectionRep S hS a' Ψ hΨ F hF hcomm⟧, ⟨pullbackSectionRep S hS a' Ψ hΨ F hF hcomm, rfl, hF⟩⟩

end Rep

section Orientation

variable {s' : FredholmSection c'} (S : StrongPolyfoldBundleStructure p) (hS : ⟦S⟧ = c) (O' : OrientationRep s')
  (Ψ : S.A ⟶ O'.a.S.A) (hΨ : SEP.equivalences Ψ) (F : S.A.Obj → S.A.W) (hF : S.A.E.IsScFredholmSectionFunctor F)
  (hcomm : ∀ x, (SEP.Hom.Φ Ψ).obj (F x) = O'.a.F ((SEP.Hom.ϕ Ψ).obj x)) (hft : S.A.B.IsScFredholmSectionTame F)
  (hft' : O'.a.S.A.B.IsScFredholmSectionTame O'.a.F)
  (hbump : c.polyfold.AdmitsBumpFunctions) (hbd : c.polyfold.boundary = ∅)
  (hbump' : c'.polyfold.AdmitsBumpFunctions) (hbd' : c'.polyfold.boundary = ∅)

include hS hbd in
lemma isTame_of_model_boundary : S.A.X.PObj.IsTame :=
  S.A.X.isTame_of_degIndex_eq_zero (degIndex_eq_zero_of_boundary_eq_empty hbd hS)

include hS hbump in
lemma admitsBumpFunctions_of_model : S.A.X.PObj.AdmitsBumpFunctions :=
  (c.polyfold.definition_16_1_5_one).1 hbump S.toPolyfoldStructure (toPolyfoldStructure_mem hS)

/-- The pulled back orientation `Ψ^*o'`. -/
def pullbackOr : ∀ x (hs : x ∈ S.A.X.PObj.smoothSet), Orx F hF.2 x hs :=
  (sbe hΨ).pullOr hF O'.hF (eq_pullback_of_comm hΨ hF.1.1.1 O'.hF.1.1.1 hcomm)
    (admitsBumpFunctions_of_model S hS hbump).hasScPlusSectionsThrough O'.hsec O'.o

include hbd hft hft' hbump' hbd' in
theorem isSectionOrientation_pullbackOr : P1onIsSectionOr hft (pullbackOr S hS O' Ψ hΨ F hF hcomm hbump) := by
  have := paracompactSpace_rn_prod S.A.X.PObj
  have := paracompactSpace_rn_pullback S.A.B
  have := paracompactSpace_rn_rn_prod S.A.X.PObj
  have := paracompactSpace_rn_rn_pullback S.A.B
  have := paracompactSpace_rn_prod O'.a.S.A.X.PObj
  have := paracompactSpace_rn_pullback O'.a.S.A.B
  have := paracompactSpace_rn_rn_prod O'.a.S.A.X.PObj
  have := paracompactSpace_rn_rn_pullback O'.a.S.A.B
  have hX := isTame_of_model_boundary S hS hbd
  have hb := admitsBumpFunctions_of_model S hS hbump
  have h2 := O'.tame_bump_of_boundary_eq_empty_all hbump' hbd'
  have c2 := (isContOrOn_univ_iff_continuous h2.1 h2.2.1 hft' O'.hsec O'.isOrientationTopology).1 O'.isOrientation.1
  exact (p1on_isSectionOr_iff hX hb hft _).2 ((sbe hΨ).isContOrOn_pullOr_hyp hF O'.hF
    (eq_pullback_of_comm hΨ hF.1.1.1 O'.hF.1.1.1 hcomm) hb.hasScPlusSectionsThrough O'.hsec hX hb hft h2.1 h2.2.1 hft' c2)

/-- **The pulled back section with the pulled back orientation**, on the model `S`. -/
def pullbackOrientation : ModelOrientation S hS (pullbackFredholmSection S hS O'.a Ψ hΨ F hF hcomm) :=
  ModelOrientation.ofRep (orientationRepOfSectionOrientation (s := pullbackFredholmSection S hS O'.a Ψ hΨ F hF hcomm)
    (pullbackSectionRep S hS O'.a Ψ hΨ F hF hcomm) rfl hF (isTame_of_model_boundary S hS hbd)
    (admitsBumpFunctions_of_model S hS hbump) hft (pullbackOr S hS O' Ψ hΨ F hF hcomm hbump)
    (isSectionOrientation_pullbackOr S hS O' Ψ hΨ F hF hcomm hft hft' hbump hbd hbump' hbd')
    ((sbe hΨ).isOrInvariant_pullOr hF O'.hF (eq_pullback_of_comm hΨ hF.1.1.1 O'.hF.1.1.1 hcomm)
      (admitsBumpFunctions_of_model S hS hbump).hasScPlusSectionsThrough O'.hsec O'.isOrientation.2))

/-- **`Ψ` is an equivalence of the oriented sections.** -/
def pullbackEquivalence :
    OrientedEquivalence (pullbackOrientation S hS O' Ψ hΨ F hF hcomm hft hft' hbump hbd hbump' hbd').toRep O' where
  Ψ := Ψ
  isEquivalence := hΨ
  comm := hcomm
  R := univ
  T := univ
  thin := p1ohThin_univ S.A.X.PObj
  meets x _ _ := ⟨S.A.X.unit x, mem_univ _, S.A.X.tgt_unit x⟩
  orientation _ _ _ := rfl

/-! ## 2. The invariants -/

variable {s₀ : FredholmSection c} {O₀ : ModelOrientation S hS s₀}
  (𝒜 : ModelOrientation.Arc O₀ (pullbackOrientation S hS O' Ψ hΨ F hF hcomm hft hft' hbump hbd hbump' hbd'))
  {W : Type u} [TopologicalSpace W] {d : PolyfoldClass W} {e : ScMap c.polyfold d} {e' : ScMap c'.polyfold d}
  (he : BundleHomeo.IsMapOver (bundleMap_equivalenceHomeo S O'.a.S Ψ hΨ hS O'.a.hS) e e')
  (hcs' : s'.1.HasCompactSolutionSet)

include 𝒜 hcs' he in
/-- **The invariants of `s₀` and `s'` agree if an arc joins `s₀` and `Ψ^*s'`**, index `k + 1`: for a closed form `τ` and all admissible
perturbations `P₀` of `s₀` and `P'` of `s'`, `∫ e^*τ = ∫ e'^*τ`. -/
theorem integral_pullback_eq_of_arc {k : ℕ} (hI₀ : CanonicalInput_all O₀.toRep (k + 1)) (hI' : CanonicalInput_all O' (k + 1))
    {P₀ : OrientedPerturbation s₀.1 k} {P' : OrientedPerturbation s'.1 k} (hP₀ : P₀ ∈ admissiblePerturbations O₀.toRep k)
    (hP' : P' ∈ admissiblePerturbations O' k) {τ : ScForm d (k + 1)} (hτ : ScForm.d τ = 0) :
    P₀.integral (e.pullback (k + 1) τ) = P'.integral (e'.pullback (k + 1) τ) := by
  have hcs : (pullbackFredholmSection S hS O'.a Ψ hΨ F hF hcomm).1.HasCompactSolutionSet :=
    (pullbackSectionRep S hS O'.a Ψ hΨ F hF hcomm).hasCompactSolutionSet_iff.2 𝒜.H.isCompact_one
  obtain ⟨P₁, hP₁⟩ := admissiblePerturbations_nonempty hbump hbd hcs (𝒜.canonicalInput_one hbump hbd hI₀)
  exact (𝒜.integral_eq hbump hbd hI₀ hP₀ hP₁ (d_pullback_eq_zero e hτ)).trans
    ((pullbackEquivalence S hS O' Ψ hΨ F hF hcomm hft hft' hbump hbd hbump' hbd').integral_pullback_eq hbump' hbd' hcs' hI'
      hP₁ hP' he hτ)

include 𝒜 hcs' he in
/-- **The counts agree if an arc joins `s₀` and `Ψ^*s'`**, index `0`. -/
theorem count_pullback_eq_of_arc (hI₀ : CanonicalInput_all O₀.toRep 0) (hI' : CanonicalInput_all O' 0)
    {P₀ : PointOrientedPerturbation s₀.1} {P' : PointOrientedPerturbation s'.1} (hP₀ : P₀ ∈ admissiblePointPerturbations O₀.toRep)
    (hP' : P' ∈ admissiblePointPerturbations O') {τ : ScForm d 0} (hτ : ScForm.d τ = 0) :
    P₀.count (e.pullback 0 τ) = P'.count (e'.pullback 0 τ) := by
  have hcs : (pullbackFredholmSection S hS O'.a Ψ hΨ F hF hcomm).1.HasCompactSolutionSet :=
    (pullbackSectionRep S hS O'.a Ψ hΨ F hF hcomm).hasCompactSolutionSet_iff.2 𝒜.H.isCompact_one
  obtain ⟨P₁, hP₁⟩ := admissiblePointPerturbations_nonempty hbump hbd hcs (𝒜.canonicalInput_one hbump hbd hI₀)
  exact (𝒜.count_eq hbump hbd hI₀ hP₀ hP₁ (d_pullback_eq_zero e hτ)).trans
    ((pullbackEquivalence S hS O' Ψ hΨ F hF hcomm hft hft' hbump hbd hbump' hbd').count_pullback_eq hbump' hbd' hcs' hI'
      hP₁ hP' he hτ)

end Orientation

end GWMemoir.General
