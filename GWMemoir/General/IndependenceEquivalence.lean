import GWMemoir.General.RenumberingTransport
import GWMemoir.General.OrientationThinLocus
import GWMemoir.TorusOrientRep
import Polyfold.Chapter16.CorrespondenceUnconditional
import Polyfold.Chapter18.Orientations

/-!
# The invariants of equivalent oriented sections agree

H. Hofer, K. Wysocki, E. Zehnder, *Polyfold and Fredholm Theory*, Definitions 16.3.3, 16.6.5, Theorems 12.5.7, 16.6.6;
*Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12.

Let `s` and `s'` be oriented sc-Fredholm sections of strong polyfold bundles `p : Y → Z` and `p' : Y' → Z'`, with
representatives `(W, F, o)` and `(W', F', o')`, and let `Ψ : W → W'` be a strong bundle equivalence with `Ψ ∘ F = F' ∘ ψ`.
Then `Ψ` induces homeomorphisms `Y → Y'` and `Z → Z'` which carry the bundle and the section over `Z` to those over `Z'`.
If the orientations correspond at sufficiently many points, they correspond everywhere, and the integrals over the solution
sets of all admissible perturbations agree.

## Main definitions and results

* **`equivalenceHomeo`**: the homeomorphisms induced by a strong bundle equivalence; `bundleMap_equivalenceHomeo`,
  `isSectionMap_equivalenceHomeo`: they carry bundles and sections to each other;
* **`eq_pullOr_of_thin`**: `o = Ψ^*o'` if this holds at a set of points which meets every isomorphism class of an open set
  with thin complement;
* `OrientedEquivalence o o'`: a strong bundle equivalence under which the sections and the orientations correspond;
  `OrientedEquivalence.correspondence`: the correspondence of the orientations (Definition 16.6.5);
* **`OrientedEquivalence.integral_eq`**, **`OrientedEquivalence.count_eq`**: the integrals (for index `0` the counts) of
  corresponding closed forms over the solution sets of admissible perturbations agree;
  `OrientedEquivalence.integral_pullback_eq`, `OrientedEquivalence.count_pullback_eq`: the same for the pull-backs of a
  form by corresponding maps.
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
  {p : Y → Z} {p' : Y' → Z'}

/-! ## 1. The homeomorphisms induced by an equivalence -/

section Homeo

variable (S : StrongPolyfoldBundleStructure p) (S' : StrongPolyfoldBundleStructure p') (Ψ : S.A ⟶ S'.A)
  (hΨ : SEP.equivalences Ψ)

/-- **The homeomorphisms `Γ' ∘ |Ψ| ∘ Γ⁻¹ : Y → Y'` and `γ' ∘ |ψ| ∘ γ⁻¹ : Z → Z'`** of a strong bundle equivalence. -/
def equivalenceHomeo : BundleHomeo p p' where
  total := S.Γ.symm.trans (((sbe hΨ).isEquivalence.isHomeomorph_orbitMap.homeomorph _).trans S'.Γ)
  base := S.γ.symm.trans (((sbe hΨ).isEquivalence_base.isHomeomorph_orbitMap.homeomorph _).trans S'.γ)
  comm y := by
    obtain ⟨q, rfl⟩ := S.Γ.surjective y
    obtain ⟨w, rfl⟩ := S.A.E.toEpGroupoid.surjective_π q
    change p' (S'.Γ ((SEP.Hom.Φ Ψ).orbitMap (S.Γ.symm (S.Γ _)))) =
      S'.γ ((SEP.Hom.ϕ Ψ).orbitMap (S.γ.symm (p (S.Γ _))))
    rw [Homeomorph.symm_apply_apply, S.p_Γ, Homeomorph.symm_apply_apply, S'.p_Γ]
    refine congrArg S'.γ ?_
    exact congrArg S'.A.X.π ((sbe hΨ).covers w)

theorem equivalenceHomeo_total (q : S.A.E.toEpGroupoid.OrbitSpace) :
    (equivalenceHomeo S S' Ψ hΨ).total (S.Γ q) = S'.Γ ((SEP.Hom.Φ Ψ).orbitMap q) :=
  congrArg (fun q => S'.Γ ((SEP.Hom.Φ Ψ).orbitMap q)) (S.Γ.symm_apply_apply q)

theorem equivalenceHomeo_base (q : S.A.X.OrbitSpace) :
    (equivalenceHomeo S S' Ψ hΨ).base (S.γ q) = S'.γ ((SEP.Hom.ϕ Ψ).orbitMap q) :=
  congrArg (fun q => S'.γ ((SEP.Hom.ϕ Ψ).orbitMap q)) (S.γ.symm_apply_apply q)

theorem orbitMap_ofHom_equivalence :
    ⇑S'.Γ ∘ (SDiagram.ofHom Ψ).orbitMap = ⇑((equivalenceHomeo S S' Ψ hΨ).structureMap S).Γ := by
  rw [SDiagram.orbitMap_ofHom]
  exact funext fun q => (equivalenceHomeo_total S S' Ψ hΨ q).symm

/-- **The bundle on `p'` is the image of the bundle on `p`.** -/
theorem bundleMap_equivalenceHomeo {c : StrongPolyfoldBundle p} {c' : StrongPolyfoldBundle p'} (hS : ⟦S⟧ = c)
    (hS' : ⟦S'⟧ = c') : (equivalenceHomeo S S' Ψ hΨ).bundleMap c = c' := by
  rw [← hS, ← hS', BundleHomeo.bundleMap_mk]
  refine Quotient.sound (equiv_iff_exists_Γ.2 ⟨(SDiagram.ofHom Ψ).cls, GenSBMap.isGeneralizedIso_ofHom hΨ, ?_⟩)
  exact orbitMap_ofHom_equivalence S S' Ψ hΨ

end Homeo

/-- **Sections with corresponding representatives correspond.** -/
theorem isSectionMap_equivalenceHomeo {c : StrongPolyfoldBundle p} {c' : StrongPolyfoldBundle p'} (a : SectionRep c)
    (a' : SectionRep c') (Ψ : a.S.A ⟶ a'.S.A) (hΨ : SEP.equivalences Ψ)
    (hF : ∀ x, (SEP.Hom.Φ Ψ).obj (a.F x) = a'.F ((SEP.Hom.ϕ Ψ).obj x)) :
    BundleHomeo.IsSectionMap (equivalenceHomeo a.S a'.S Ψ hΨ) ⟦a⟧ ⟦a'⟧ := by
  intro z
  obtain ⟨q, rfl⟩ := a.S.γ.surjective z
  obtain ⟨x, rfl⟩ := a.S.A.X.surjective_π q
  change a'.f _ = (equivalenceHomeo a.S a'.S Ψ hΨ).total (a.f _)
  rw [a.comm, equivalenceHomeo_total, equivalenceHomeo_base]
  change a'.f (a'.S.γ (a'.S.A.X.π ((SEP.Hom.ϕ Ψ).obj x))) =
    a'.S.Γ (a'.S.A.E.toEpGroupoid.π ((SEP.Hom.Φ Ψ).obj (a.F x)))
  rw [a'.comm, hF]

/-! ## 2. Orientations which correspond at sufficiently many points -/

section Orientation

variable {A A' : SEP.{u}}

/-- The pull-back of orientations by the identity is the identity. -/
theorem pullOr_id {f : A.Obj → A.W} (hF : A.E.IsScFredholmSectionFunctor f)
    (hpb : f = (sbe (SEP.equivalences.id_mem A)).pullback f) (hsec : A.B.HasScPlusSectionsThrough)
    (o : ∀ x (hs : x ∈ A.X.PObj.smoothSet), Orx f hF.2 x hs) :
    (sbe (SEP.equivalences.id_mem A)).pullOr hF hF hpb hsec hsec o = o := by
  have h := pullOr_sbe_of_comp_eq (Category.id_comp (𝟙 A)) (SEP.equivalences.id_mem A) (SEP.equivalences.id_mem A)
    (SEP.equivalences.id_mem A) hF hF hF hpb hpb hpb hsec hsec hsec o
  funext x hs
  exact ((sbe (SEP.equivalences.id_mem A)).orEqv hF hF hpb hsec hsec x hs).injective (congrFun (congrFun h x) hs).symm

variable {Ψ : A ⟶ A'} (hΨ : SEP.equivalences Ψ) {f : A.Obj → A.W} {f' : A'.Obj → A'.W}

/-- `f = Ψ^*f'` if `Ψ ∘ f = f' ∘ ψ`. -/
theorem eq_pullback_of_comm (hf : IsSection A.P f) (hf' : IsSection A'.P f')
    (h : ∀ x, (SEP.Hom.Φ Ψ).obj (f x) = f' ((SEP.Hom.ϕ Ψ).obj x)) : f = (sbe hΨ).pullback f' :=
  funext fun x => ((sbe hΨ).pullback_eq hf' (hf x) (h x)).symm

variable (hF : A.E.IsScFredholmSectionFunctor f) (hF' : A'.E.IsScFredholmSectionFunctor f')
  (hpb : f = (sbe hΨ).pullback f') (hsec : A.B.HasScPlusSectionsThrough) (hsec' : A'.B.HasScPlusSectionsThrough)

/-- **Orientations which correspond at sufficiently many points correspond everywhere.**  Let `o` and `o'` be orientations of
`f = Ψ^*f'` and of `f'` (Definition 12.5.4), let `R` be an open set of objects with thin complement and `T` a set of objects
which meets the isomorphism class of every smooth point of `R`.  If `o = Ψ^*o'` at the smooth points of `T`, then
`o = Ψ^*o'`. -/
theorem eq_pullOr_of_thin (hX : A.X.PObj.IsTame) (hb : A.X.PObj.AdmitsBumpFunctions)
    (hft : A.B.IsScFredholmSectionTame f) (hX' : A'.X.PObj.IsTame) (hb' : A'.X.PObj.AdmitsBumpFunctions)
    (hft' : A'.B.IsScFredholmSectionTame f') {t : TopologicalSpace (OrSpace f hF.2)}
    {t' : TopologicalSpace (OrSpace f' hF'.2)}
    (ht : haveI := paracompactSpace_rn_prod A.X.PObj
      haveI := paracompactSpace_rn_pullback A.B
      IsOrientationTopology f hF.2 t)
    (ht' : haveI := paracompactSpace_rn_prod A'.X.PObj
      haveI := paracompactSpace_rn_pullback A'.B
      IsOrientationTopology f' hF'.2 t')
    {o : ∀ x (hs : x ∈ A.X.PObj.smoothSet), Orx f hF.2 x hs} {o' : ∀ x (hs : x ∈ A'.X.PObj.smoothSet), Orx f' hF'.2 x hs}
    (ho : A.E.definition_12_5_4 hF hsec t o) (ho' : A'.E.definition_12_5_4 hF' hsec' t' o') {R T : Set A.Obj}
    (hR : P1ohThin R)
    (hT : ∀ x ∈ R, x ∈ A.X.PObj.smoothSet → ∃ σ : A.Mor, A.X.src σ ∈ T ∧ A.X.tgt σ = x)
    (h : ∀ x ∈ T, ∀ hs, o x hs = (sbe hΨ).pullOr hF hF' hpb hsec hsec' o' x hs) :
    o = (sbe hΨ).pullOr hF hF' hpb hsec hsec' o' := by
  have := paracompactSpace_rn_prod A.X.PObj
  have := paracompactSpace_rn_pullback A.B
  have := paracompactSpace_rn_rn_prod A.X.PObj
  have := paracompactSpace_rn_rn_pullback A.B
  have := paracompactSpace_rn_prod A'.X.PObj
  have := paracompactSpace_rn_pullback A'.B
  have := paracompactSpace_rn_rn_prod A'.X.PObj
  have := paracompactSpace_rn_rn_pullback A'.B
  have c1 := (isContOrOn_univ_iff_continuous hX hb hft hsec ht).1 ho.1
  have c2 := (isContOrOn_univ_iff_continuous hX' hb' hft' hsec' ht').1 ho'.1
  have c3 := (sbe hΨ).isContOrOn_pullOr_hyp hF hF' hpb hsec hsec' hX hb hft hX' hb' hft' c2
  have i3 := (sbe hΨ).isOrInvariant_pullOr hF hF' hpb hsec hsec' ho'.2
  refine p1zb_or_eq_of_thin hX hb hft hR ((p1on_isSectionOr_iff hX hb hft _).2 c1)
    ((p1on_isSectionOr_iff hX hb hft _).2 c3) fun x hx hs => ?_
  obtain ⟨σ, hσ, e⟩ := hT x hx hs
  have hs0 : A.X.src σ ∈ A.X.PObj.smoothSet := p1ori6_src_smooth e hs
  rw [← ho.2 σ rfl e hs0 hs, h _ hσ hs0]
  exact i3 σ rfl e hs0 hs

end Orientation

/-! ## 3. The correspondence and the integrals -/

section Integrals

variable {c : StrongPolyfoldBundle p} {c' : StrongPolyfoldBundle p'} {s : FredholmSection c} {s' : FredholmSection c'}

/-- **The correspondence of two orientations of one section** (Definition 16.6.5) from a strong bundle equivalence `Ψ` over
the identity of `Y` with `F = Ψ^*F'` and `o = Ψ^*o'`. -/
def correspondenceOfEquivalence {o o' : OrientationRep s} (Ψ : o.a.S.A ⟶ o'.a.S.A) (hΨ : SEP.equivalences Ψ)
    (hΓ : ⇑o'.a.S.Γ ∘ (SDiagram.ofHom Ψ).orbitMap = ⇑o.a.S.Γ) (hpb : o.a.F = (sbe hΨ).pullback o'.a.F)
    (ho : o.o = (sbe hΨ).pullOr o.hF o'.hF hpb o.hsec o'.hsec o'.o) : OrientationRep.Correspondence o o' :=
  have hid : o.a.F = (sbe (SEP.equivalences.id_mem o.a.S.A)).pullback o.a.F :=
    eq_pullback_of_comm (SEP.equivalences.id_mem o.a.S.A) o.hF.1.1.1 o.hF.1.1.1 fun _ => rfl
  { D := SDiagram.ofHom Ψ
    hΨ := hΨ
    hΓ := hΓ
    f'' := o.a.F
    hF'' := o.hF
    hpb₁ := hid
    hpb₂ := hpb
    hsec'' := o.hsec
    ho := (pullOr_id o.hF hid o.hsec o.o).trans ho }

/-- **Orientations of `s` and `s'` which correspond under a strong bundle equivalence `Ψ`**: `Ψ ∘ F = F' ∘ ψ`, and
`o = Ψ^*o'` at the smooth points of a set which meets every isomorphism class of an open set `R` with thin complement. -/
structure OrientedEquivalence (o : OrientationRep s) (o' : OrientationRep s') where
  /-- the strong bundle equivalence -/
  Ψ : o.a.S.A ⟶ o'.a.S.A
  isEquivalence : SEP.equivalences Ψ
  comm : ∀ x, (SEP.Hom.Φ Ψ).obj (o.a.F x) = o'.a.F ((SEP.Hom.ϕ Ψ).obj x)
  /-- the open set with thin complement -/
  R : Set o.a.S.A.Obj
  /-- the points at which the orientations are compared -/
  T : Set o.a.S.A.Obj
  thin : P1ohThin R
  meets : ∀ x ∈ R, x ∈ o.a.S.A.X.PObj.smoothSet → ∃ σ : o.a.S.A.Mor, o.a.S.A.X.src σ ∈ T ∧ o.a.S.A.X.tgt σ = x
  orientation : ∀ x ∈ T, ∀ hs, o.o x hs = (sbe isEquivalence).pullOr o.hF o'.hF
    (eq_pullback_of_comm isEquivalence o.hF.1.1.1 o'.hF.1.1.1 comm) o.hsec o'.hsec o'.o x hs

namespace OrientedEquivalence

variable {o : OrientationRep s} {o' : OrientationRep s'} (H : OrientedEquivalence o o')

/-- The homeomorphisms induced by the equivalence. -/
abbrev homeo : BundleHomeo p p' := equivalenceHomeo o.a.S o'.a.S H.Ψ H.isEquivalence

theorem bundleMap : H.homeo.bundleMap c = c' := bundleMap_equivalenceHomeo _ _ _ _ o.a.hS o'.a.hS

theorem isSectionMap : BundleHomeo.IsSectionMap H.homeo s.1 s'.1 := by
  have h := isSectionMap_equivalenceHomeo o.a o'.a H.Ψ H.isEquivalence H.comm
  rwa [o.ha, o'.ha] at h

/-- **The image of `o` and `o'` correspond in the sense of Definition 16.6.5.** -/
def correspondence (hbump : c'.polyfold.AdmitsBumpFunctions) (hbd : c'.polyfold.boundary = ∅)
    (hft' : o'.a.S.A.B.IsScFredholmSectionTame o'.a.F) :
    OrientationRep.Correspondence (H.homeo.orientationMap H.bundleMap H.isSectionMap o) o' :=
  have hpb := eq_pullback_of_comm H.isEquivalence o.hF.1.1.1 o'.hF.1.1.1 H.comm
  have h1 := (H.homeo.orientationMap H.bundleMap H.isSectionMap o).tame_bump_of_boundary_eq_empty_all hbump hbd
  have h2 := o'.tame_bump_of_boundary_eq_empty_all hbump hbd
  have hft : o.a.S.A.B.IsScFredholmSectionTame o.a.F := by
    rw [hpb]; exact (sbe H.isEquivalence).isScFredholmSectionTame_pullback hft'
  correspondenceOfEquivalence (o := H.homeo.orientationMap H.bundleMap H.isSectionMap o) H.Ψ H.isEquivalence
    (orbitMap_ofHom_equivalence _ _ _ _) hpb
    (eq_pullOr_of_thin H.isEquivalence o.hF o'.hF hpb o.hsec o'.hsec h1.1 h1.2.1 hft h2.1 h2.2.1 hft'
      o.isOrientationTopology o'.isOrientationTopology o.isOrientation o'.isOrientation H.thin H.meets H.orientation)

/-- **The integrals over the solution sets of admissible perturbations agree** (Theorem 16.6.6, index `k + 1`): `ω` and `ω'`
are corresponding forms on `Z` and `Z'`, and `ω'` is closed. -/
theorem integral_eq (hbump : c'.polyfold.AdmitsBumpFunctions) (hbd : c'.polyfold.boundary = ∅)
    (hcs : s'.1.HasCompactSolutionSet) {k : ℕ} (hI : CanonicalInput_all o' (k + 1)) {P : OrientedPerturbation s.1 k}
    {P' : OrientedPerturbation s'.1 k} (hP : P ∈ admissiblePerturbations o k) (hP' : P' ∈ admissiblePerturbations o' k)
    {ω : ScForm c.polyfold (k + 1)} {ω' : ScForm c'.polyfold (k + 1)}
    (hω : BundleHomeo.IsFormMap H.bundleMap o.a.S o.a.hS ω ω') (hd : ScForm.d ω' = 0) :
    P.integral ω = P'.integral ω' := by
  obtain ⟨P₁, ⟨⟨n, U, hn, ha⟩, hi⟩, h⟩ := BundleHomeo.exists_admissiblePerturbation_map H.bundleMap H.isSectionMap hP
  obtain ⟨⟨n', U', hn', ha'⟩, hi'⟩ := hP'
  let C := H.correspondence hbump hbd hI.tame
  rw [← h ω ω' hω]
  exact integral_eq_of_control_pairs hbump hbd hcs hI hn hn' ha
    (isInheritedFrom_of_correspondence_of_boundary_eq_empty_all hbump hbd C hI.tame hI.index (C.middleCanonical k) hi)
    ha' hi' hd

/-- **The counts agree** (Theorem 16.6.6, index `0`). -/
theorem count_eq (hbump : c'.polyfold.AdmitsBumpFunctions) (hbd : c'.polyfold.boundary = ∅)
    (hcs : s'.1.HasCompactSolutionSet) (hI : CanonicalInput_all o' 0) {P : PointOrientedPerturbation s.1}
    {P' : PointOrientedPerturbation s'.1} (hP : P ∈ admissiblePointPerturbations o)
    (hP' : P' ∈ admissiblePointPerturbations o') {ω : ScForm c.polyfold 0} {ω' : ScForm c'.polyfold 0}
    (hω : BundleHomeo.IsFormMap H.bundleMap o.a.S o.a.hS ω ω') (hd : ScForm.d ω' = 0) : P.count ω = P'.count ω' := by
  obtain ⟨P₁, ⟨⟨n, U, hn, ha⟩, hi⟩, h⟩ :=
    BundleHomeo.exists_admissiblePointPerturbation_map H.bundleMap H.isSectionMap hP
  obtain ⟨⟨n', U', hn', ha'⟩, hi'⟩ := hP'
  let C := H.correspondence hbump hbd hI.tame
  rw [← h ω ω' hω]
  exact count_eq_of_control_pairs hbump hbd hcs hI hn hn' ha
    (isInheritedFromPoint_of_correspondence_of_boundary_eq_empty_all hbump hbd C hI.tame hI.index hi) ha' hi' hd

variable {W : Type u} [TopologicalSpace W] {d : PolyfoldClass W} {e : ScMap c.polyfold d} {e' : ScMap c'.polyfold d}

/-- **The integrals of the pull-backs of a closed form by corresponding maps agree.** -/
theorem integral_pullback_eq (hbump : c'.polyfold.AdmitsBumpFunctions) (hbd : c'.polyfold.boundary = ∅)
    (hcs : s'.1.HasCompactSolutionSet) {k : ℕ} (hI : CanonicalInput_all o' (k + 1)) {P : OrientedPerturbation s.1 k}
    {P' : OrientedPerturbation s'.1 k} (hP : P ∈ admissiblePerturbations o k) (hP' : P' ∈ admissiblePerturbations o' k)
    (he : BundleHomeo.IsMapOver H.bundleMap e e') {τ : ScForm d (k + 1)} (hτ : ScForm.d τ = 0) :
    P.integral (e.pullback (k + 1) τ) = P'.integral (e'.pullback (k + 1) τ) :=
  H.integral_eq hbump hbd hcs hI hP hP' (he.isFormMap o.a.hS τ) (d_pullback_eq_zero e' hτ)

/-- **The counts of the pull-backs of a closed function by corresponding maps agree.** -/
theorem count_pullback_eq (hbump : c'.polyfold.AdmitsBumpFunctions) (hbd : c'.polyfold.boundary = ∅)
    (hcs : s'.1.HasCompactSolutionSet) (hI : CanonicalInput_all o' 0) {P : PointOrientedPerturbation s.1}
    {P' : PointOrientedPerturbation s'.1} (hP : P ∈ admissiblePointPerturbations o)
    (hP' : P' ∈ admissiblePointPerturbations o') (he : BundleHomeo.IsMapOver H.bundleMap e e') {τ : ScForm d 0}
    (hτ : ScForm.d τ = 0) : P.count (e.pullback 0 τ) = P'.count (e'.pullback 0 τ) :=
  H.count_eq hbump hbd hcs hI hP hP' (he.isFormMap o.a.hS τ) (d_pullback_eq_zero e' hτ)

end OrientedEquivalence

end Integrals

end GWMemoir.General
