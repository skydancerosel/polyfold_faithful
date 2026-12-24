import GWMemoir.General.JFamilyHomotopyCount
import GWMemoir.General.JFamilyOrientationGerms
import GWMemoir.General.JFamilyOrientationLines
import GWMemoir.General.Theorem112Classes
import Polyfold.Chapter15.CanonicalOrientationOrientedSection
import Polyfold.Chapter16.CorrespondenceUnconditional

/-!
# The invariants along an arc of oriented sections of a strong polyfold bundle

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 and the paragraph after Remark 1.13; HWZ,
*Polyfold and Fredholm Theory*, Corollary 15.4.4, Theorem 16.6.6.

Let `c` be a strong polyfold bundle over `Z` with `∂Z = ∅`, and let `s₀`, `s₁` be oriented sc-Fredholm sections of `c`, given by
section functors `F₀`, `F₁` on one model `W → X` of `c`.  An arc of oriented sc-Fredholm sections over `[0, 1] × X` from `F₀` to
`F₁` with compact solution set gives the equality of the integrals of closed forms on `Z` over the solution sets of all admissible
perturbations of `s₀` and of `s₁`.

## Main definitions and results

* `ModelOrientation S hS s`: an orientation of `s` on the given model `S`; `ModelOrientation.toRep`, `ModelOrientation.ofRep`;
* `ModelOrientation.Arc`: an arc of oriented sc-Fredholm sections;
* **`SectionHomotopy.isIndexAt`**: the index of the arc is the index of `f₀` plus `1`;
  `SectionHomotopy.isIndexAt_one`: the index of `f₁` is the index of `f₀`;
* `SectionHomotopy.isCompact_one`: the solution set of `f₁` is compact;
* **`ModelOrientation.Arc.integral_eq`**, **`ModelOrientation.Arc.count_eq`**: the equality of the invariants.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter Module

noncomputable section

namespace GWMemoir.General

open Polyfold Polyfold.SBLocalization Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold
  Polyfold.Linearization15 Polyfold.EpGroupoid Polyfold.SEP Polyfold.UnitCube

universe u

/-! ## 1. The index along an arc -/

section Index

/-- The index at `x` depends only on the section near `x`. -/
theorem isIndexAt_of_eqOn {X Y : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
    [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X} [∀ x, AddCommGroup (P ⁻¹' {x})]
    [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {f g : X → Y} {V : Set X} (hf : B.IsScFredholmSection f)
    (hg : B.IsScFredholmSection g) (hsec : B.HasScPlusSectionsThrough) (hV : IsOpen V) (hfg : EqOn f g V) {x : X}
    (hx : x ∈ V) (hxs : x ∈ PX.smoothSet) {i : ℤ} (h : B.IsIndexAt f x i) : B.IsIndexAt g x i := by
  obtain ⟨c, hc', hxc⟩ := StrongBundle.exists_chart_mem B x
  have hc : B.IsChart c := B.isChart_of_mem hc'
  let p : ChartPoint B x := chartPtOf c hc hxc hxs
  obtain ⟨L, hL⟩ := p.linSet_nonempty hf hxs hsec
  obtain ⟨-, hi⟩ := p.fredholmIndex_of_mem_linSet hf h hL
  rw [linSet_eq_of_eqOn hf.isScSmooth hg.isScSmooth hV hfg hx p] at hL
  rw [← hi]
  exact (p.isFredholm_isIndexAt_of_mem_linSet hg hL).2

variable {A : SEP.{u}} {f₀ f₁ : A.Obj → A.W} {h₀ : IsSection A.P f₀} {h₁ : IsSection A.P f₁} (H : SectionHomotopy h₀ h₁)

/-- **The index of the arc** is `ind(f₀) + 1`. -/
theorem SectionHomotopy.isIndexAt (hft₀ : A.B.IsScFredholmSectionTame f₀) (hbump : A.X.PObj.AdmitsBumpFunctions) {i : ℤ}
    (h : ∀ x ∈ A.X.PObj.smoothSet, A.B.IsIndexAt f₀ x i) :
    ∀ z ∈ (A.cubeSEP 1).X.PObj.smoothSet, (A.cubeSEP 1).B.IsIndexAt H.F z (i + 1) := by
  intro z hz
  have := MPolyfold.paracompactSpace_prod (cubePolyfold 1) A.X.PObj
  have := A.B.paracompactSpace_pullback ((cubePolyfold 1).prod A.X.PObj)
    (Prod.snd : (Fin 1 → unitInterval) × A.Obj → A.Obj)
  have hbC : (A.cubeSEP 1).X.PObj.AdmitsBumpFunctions := admitsBumpFunctions_prod_cube hbump
  have hx : z.2 ∈ A.X.PObj.smoothSet := (prod_cube_mem_smoothSet_iff (PX := A.X.PObj) (z := z)).1 hz
  have h0s : ((0 : Fin 1 → unitInterval), z.2) ∈ (A.cubeSEP 1).X.PObj.smoothSet := mem_smoothSet_line (q := z.1) hz
  have e : (A.cubeSEP 1).B.IsIndexAt H.F ((0 : Fin 1 → unitInterval), z.2) (i + 1) := by
    have hC := isScFredholmSectionTame_cubeLiftEp (n := 1) hft₀
    refine isIndexAt_of_eqOn hC.toIsScFredholmSection H.isTame.toIsScFredholmSection hbC.hasScPlusSectionsThrough
      (isOpen_cubeT_lt (1 / 3)) (fun z hz => (H.eq_zero z hz).symm) ?_ h0s
      (isIndexAt_cubeLift_interval hft₀.toIsScFredholmSection hC.toIsScFredholmSection hx hbump.hasScPlusSectionsThrough
        (h _ hx) 0)
    change ((0 : unitInterval) : ℝ) < 1 / 3
    norm_num
  have h1 := isIndexAt_of_scPath (A := A.cubeSEP 1) (φ := scaleLine z) hbC H.isTame (isScSmoothMap_scaleLine hz)
    (i := i + 1) (by exact (scaleLine_zero z).symm ▸ e)
  exact (scaleLine_one z) ▸ h1

include H in
/-- **The index of `f₁`** is the index of `f₀`. -/
theorem SectionHomotopy.isIndexAt_one (hft₀ : A.B.IsScFredholmSectionTame f₀) (hft₁ : A.B.IsScFredholmSectionTame f₁)
    (hbump : A.X.PObj.AdmitsBumpFunctions) {i : ℤ} (h : ∀ x ∈ A.X.PObj.smoothSet, A.B.IsIndexAt f₀ x i) :
    ∀ x ∈ A.X.PObj.smoothSet, A.B.IsIndexAt f₁ x i := by
  have key := fun x (hx : x ∈ A.X.PObj.smoothSet) => H.isIndexAt hft₀ hbump h ((1 : Fin 1 → unitInterval), x)
  intro x hx
  have := MPolyfold.paracompactSpace_prod (cubePolyfold 1) A.X.PObj
  have := A.B.paracompactSpace_pullback ((cubePolyfold 1).prod A.X.PObj)
    (Prod.snd : (Fin 1 → unitInterval) × A.Obj → A.Obj)
  have hbC : (A.cubeSEP 1).X.PObj.AdmitsBumpFunctions := admitsBumpFunctions_prod_cube hbump
  have hs : ((1 : Fin 1 → unitInterval), x) ∈ (A.cubeSEP 1).X.PObj.smoothSet :=
    (prod_cube_mem_smoothSet_iff (PX := A.X.PObj) (z := ((1 : Fin 1 → unitInterval), x))).2 hx
  have hC := isScFredholmSectionTame_cubeLiftEp (n := 1) hft₁
  have e := isIndexAt_of_eqOn H.isTame.toIsScFredholmSection hC.toIsScFredholmSection hbC.hasScPlusSectionsThrough
    (isOpen_lt_cubeT (2 / 3)) (fun z hz => H.eq_one z hz) (by change 2 / 3 < ((1 : unitInterval) : ℝ); norm_num) hs
    (key x hx hs)
  obtain ⟨c, hc', hxc⟩ := StrongBundle.exists_chart_mem A.B x
  have hc : A.B.IsChart c := A.B.isChart_of_mem hc'
  let p : ChartPoint A.B x := chartPtOf c hc hxc hx
  obtain ⟨L, hL⟩ := p.linSet_nonempty hft₁.toIsScFredholmSection hx hbump.hasScPlusSectionsThrough
  have hj := (p.isFredholm_isIndexAt_of_mem_linSet hft₁.toIsScFredholmSection hL).2
  have e' := isIndexAt_cubeLift_interval hft₁.toIsScFredholmSection hC.toIsScFredholmSection hx
    hbump.hasScPlusSectionsThrough hj 1
  have := e'.unique hC.toIsScFredholmSection e
  rwa [add_right_cancel this] at hj

include H in
/-- **The solution set of `f₁` is compact** if an arc of sections with compact solution set ends at `f₁`. -/
theorem SectionHomotopy.isCompact_one : A.E.HasCompactSolutionSetEp f₁ := by
  have hK : IsCompact ((A.cubeSEP 1).X.π '' solutionSet (A.cubeSEP 1).P H.F) := H.isCompact
  have hc : IsClosed {o | A.X.cylOrbitTime o = 1} := isClosed_eq A.X.continuous_cylOrbitTime continuous_const
  have h := (hK.inter_right hc).image (continuous_snd.comp (A.X.cubeOrbitHomeomorph 1).symm.continuous)
  have e1 : ∀ z : (A.cubeSEP 1).Obj, ((A.X.cubeOrbitHomeomorph 1).symm ((A.X.cubeProd 1).π z)).2 = A.X.π z.2 := fun z => by
    have e : (A.X.cubeOrbitHomeomorph 1) (z.1, A.X.π z.2) = (A.X.cubeProd 1).π z := rfl
    rw [← e, Homeomorph.symm_apply_apply]
  have e2 : ∀ z : (A.cubeSEP 1).Obj, cubeT z = 1 → (z ∈ solutionSet (A.cubeSEP 1).P H.F ↔ z.2 ∈ solutionSet A.P f₁) :=
    fun z hz => by
      change H.F z = _ ↔ f₁ z.2 = _
      rw [H.eq_one z (by rw [hz]; norm_num)]
      exact ⟨fun h => congrArg (fun q : (A.cubeSEP 1).W => (cubeVal q).2) h, fun h => Subtype.ext (Prod.ext rfl h)⟩
  change IsCompact (A.X.π '' solutionSet A.P f₁)
  convert h using 1
  ext o
  constructor
  · rintro ⟨x, hx, rfl⟩
    have ht : cubeT (((1 : Fin 1 → unitInterval), x) : (A.cubeSEP 1).Obj) = 1 := rfl
    exact ⟨_, ⟨⟨_, (e2 _ ht).2 hx, rfl⟩, (A.X.cylOrbitTime_π _).trans ht⟩, e1 _⟩
  · rintro ⟨-, ⟨⟨z, hz, rfl⟩, ht⟩, rfl⟩
    have ht' : cubeT z = 1 := (A.X.cylOrbitTime_π z).symm.trans ht
    exact ⟨z.2, (e2 z ht').1 hz, (e1 z).symm⟩

end Index

/-! ## 2. Orientations on a given model -/

section Model

open StrongPolyfoldBundle StrongPolyfoldBundleStructure PolyfoldClass

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z} {c : StrongPolyfoldBundle p}

/-- **An orientation of `s` on the model `S`** (Definition 16.6.5): the data of an `OrientationRep` whose structure is `S`. -/
structure ModelOrientation (S : StrongPolyfoldBundleStructure p) (hS : ⟦S⟧ = c) (s : FredholmSection c) where
  /-- The section functor. -/
  F : S.A.Obj → S.A.W
  isSectionFunctor : F ∈ S.A.E.sectionFunctors
  /-- The section of `p`. -/
  f : Z → Y
  continuous_f : Continuous f
  isSection : ∀ z, p (f z) = z
  comm : ∀ x : S.A.Obj, f (S.γ (S.A.X.π x)) = S.Γ (S.A.E.toEpGroupoid.π (F x))
  represents : (⟦⟨S, hS, F, isSectionFunctor, f, continuous_f, isSection, comm⟩⟧ : ScSection c) = s.1
  hF : S.A.E.IsScFredholmSectionFunctor F
  hsec : S.A.B.HasScPlusSectionsThrough
  /-- The topology of Theorem 12.5.3. -/
  t : TopologicalSpace (OrSpace F hF.2)
  isOrientationTopology :
    haveI := paracompactSpace_rn_prod S.A.X.PObj
    haveI := paracompactSpace_rn_pullback S.A.B
    IsOrientationTopology F hF.2 t
  /-- The orientation. -/
  o : ∀ x (hs : x ∈ S.A.X.PObj.smoothSet), Orx F hF.2 x hs
  isOrientation : S.A.E.definition_12_5_4 hF hsec t o

namespace ModelOrientation

variable {S : StrongPolyfoldBundleStructure p} {hS : ⟦S⟧ = c} {s s₀ s₁ : FredholmSection c}

/-- The underlying representative of the section. -/
abbrev sectionRep (O : ModelOrientation S hS s) : SectionRep c :=
  ⟨S, hS, O.F, O.isSectionFunctor, O.f, O.continuous_f, O.isSection, O.comm⟩

/-- The orientation as an `OrientationRep`. -/
def toRep (O : ModelOrientation S hS s) : OrientationRep s :=
  ⟨O.sectionRep, O.represents, O.hF, O.hsec, O.t, O.isOrientationTopology, O.o, O.isOrientation⟩

/-- Every `OrientationRep` is an orientation on its own model. -/
def ofRep (O : OrientationRep s) : ModelOrientation O.a.S O.a.hS s where
  F := O.a.F
  isSectionFunctor := O.a.hF
  f := O.a.f
  continuous_f := O.a.continuous_f
  isSection := O.a.isSection
  comm := O.a.comm
  represents := O.ha
  hF := O.hF
  hsec := O.hsec
  t := O.t
  isOrientationTopology := O.isOrientationTopology
  o := O.o
  isOrientation := O.isOrientation

theorem toRep_ofRep (O : OrientationRep s) : (ofRep O).toRep = O := rfl

/-- **An arc of oriented sc-Fredholm sections from `O₀` to `O₁`**: a section `F` over `[0, 1] × X` as in `SectionHomotopy`, with an
orientation which near the ends is the product orientation. -/
structure Arc (O₀ : ModelOrientation S hS s₀) (O₁ : ModelOrientation S hS s₁) where
  tame₀ : S.A.B.IsScFredholmSectionTame O₀.F
  tame₁ : S.A.B.IsScFredholmSectionTame O₁.F
  /-- The arc of sections. -/
  H : SectionHomotopy O₀.hF.1.1.1 O₁.hF.1.1.1
  hsec : (S.A.cubeSEP 1).B.HasScPlusSectionsThrough
  /-- The orientation of the arc. -/
  o : ∀ z (hz : z ∈ (S.A.cubeSEP 1).X.PObj.smoothSet), Orx H.F H.isFredholm.2 z hz
  isSectionOrientation : haveI := paracompactSpace_rn_prod (S.A.cubeSEP 1).X.PObj
    haveI := paracompactSpace_rn_pullback (S.A.cubeSEP 1).B
    IsSectionOrientation H.F H.isFredholm.2 o
  isOrInvariant : (S.A.cubeSEP 1).E.IsOrInvariant H.isFredholm hsec o
  agree₀ : OrientationsAgreeOn {z : (S.A.cubeSEP 1).Obj | cubeT z < 1 / 3}
    (isScFredholmSectionFunctor_cubeLiftEp (n := 1) O₀.hF tame₀).2 H.isFredholm.2 (cubeOrientation O₀.hF tame₀ O₀.hsec O₀.o) o
  agree₁ : OrientationsAgreeOn {z : (S.A.cubeSEP 1).Obj | 2 / 3 < cubeT z}
    (isScFredholmSectionFunctor_cubeLiftEp (n := 1) O₁.hF tame₁).2 H.isFredholm.2 (cubeOrientation O₁.hF tame₁ O₁.hsec O₁.o) o

namespace Arc

variable {O₀ : ModelOrientation S hS s₀} {O₁ : ModelOrientation S hS s₁} (𝒜 : Arc O₀ O₁)

include 𝒜 in
/-- The index of `s₁` is the index of `s₀`. -/
theorem canonicalInput_one (hbump : c.polyfold.AdmitsBumpFunctions) (hbd : c.polyfold.boundary = ∅) {k : ℕ}
    (hI : CanonicalInput_all O₀.toRep k) : CanonicalInput_all O₁.toRep k :=
  ⟨𝒜.tame₁, 𝒜.H.isIndexAt_one 𝒜.tame₀ 𝒜.tame₁ (O₀.toRep.tame_bump_of_boundary_eq_empty_all hbump hbd).2.1 hI.index⟩

include 𝒜 in
set_option maxHeartbeats 1600000 in
/-- **The integrals along an arc of oriented sections agree** (Theorem 1.12; Corollary 15.4.4, Theorem 16.6.6): the index is
`k + 1`, `P₀` and `P₁` are admissible perturbations of `s₀` and `s₁`, each for some pair controlling compactness, and `τ` is closed. -/
theorem integral_eq (hbump : c.polyfold.AdmitsBumpFunctions) (hbd : c.polyfold.boundary = ∅) {k : ℕ}
    (hI : CanonicalInput_all O₀.toRep (k + 1)) {P₀ : OrientedPerturbation s₀.1 k} {P₁ : OrientedPerturbation s₁.1 k}
    (hP₀ : P₀ ∈ admissiblePerturbations O₀.toRep k) (hP₁ : P₁ ∈ admissiblePerturbations O₁.toRep k)
    {τ : ScForm c.polyfold (k + 1)} (hτ : ScForm.d τ = 0) : P₀.integral τ = P₁.integral τ := by
  obtain ⟨⟨n₀, U₀, hn₀, a₀⟩, i₀⟩ := hP₀
  obtain ⟨⟨n₁, U₁, hn₁, a₁⟩, i₁⟩ := hP₁
  obtain ⟨M₀, hT₀, rfl⟩ := i₀.isCanonicalSolutionSet
  obtain ⟨M₁, hT₁, rfl⟩ := i₁.isCanonicalSolutionSet
  have hd : ∀ x, S.A.X.PObj.degIndex x = 0 := degIndex_eq_zero_of_boundary_eq_empty hbd hS
  obtain ⟨hX, hb, -⟩ := O₀.toRep.tame_bump_of_boundary_eq_empty_all hbump hbd
  have ho₀ := O₀.toRep.isSectionOrientation hX hb 𝒜.tame₀
  have ho₁ := O₁.toRep.isSectionOrientation hX hb 𝒜.tame₁
  have hr₀ := M₀.isTransversalPerturbation hn₀.1 hn₀.2.1 hn₀ a₀
  have hr₁ := M₁.isTransversalPerturbation hn₁.1 hn₁.2.1 hn₁ a₁
  have hq := toPolyfoldStructure_mem hS
  have hω : S.A.baseEP.epFormsInftyD (k + 1) (ScForm.toStructure S.toPolyfoldStructure hq τ) = 0 := by
    have h : S.toPolyfoldStructure.X.epFormsInftyD (k + 1) (ScForm.toStructure S.toPolyfoldStructure hq τ) = 0 := by
      rw [← ScForm.toStructure_dFun, ← ScForm.d_apply, hτ, ScForm.toStructure_zero]
    exact h
  have hidx' := 𝒜.H.isIndexAt 𝒜.tame₀ hb hI.index
  have e := integral_eq_of_homotopy O₀.hF 𝒜.tame₀ O₁.hF 𝒜.tame₁ 𝒜.H hd S.paracompact (S.A.X.theorem_12_3_2_1.2 hb) O₀.hsec
    𝒜.hsec O₀.o O₁.o ho₀ ho₁ 𝒜.o 𝒜.isSectionOrientation 𝒜.isOrInvariant 𝒜.agree₀ 𝒜.agree₁ hI.index
    (𝒜.canonicalInput_one hbump hbd hI).index (by exact_mod_cast hidx') (S₀ := M₀.toSolution) (S₁ := M₁.toSolution)
    hr₀ hr₁ hT₀ hT₁ _ hω
  have hm : ScForm.mk S.toPolyfoldStructure hq (ScForm.toStructure S.toPolyfoldStructure hq τ) = τ := ScForm.mk_toStructure _ _ _
  have i₀ : M₀.toCompact.integral (ScForm.mk S.toPolyfoldStructure hq (ScForm.toStructure S.toPolyfoldStructure hq τ)) = _ :=
    M₀.integral_toCompact (ScForm.toStructure S.toPolyfoldStructure hq τ)
  have i₁ : M₁.toCompact.integral (ScForm.mk S.toPolyfoldStructure hq (ScForm.toStructure S.toPolyfoldStructure hq τ)) = _ :=
    M₁.integral_toCompact (ScForm.toStructure S.toPolyfoldStructure hq τ)
  rw [hm] at i₀ i₁
  exact i₀.trans (e.trans i₁.symm)

include 𝒜 in
set_option maxHeartbeats 1600000 in
/-- **The counts along an arc of oriented sections of index `0` agree.** -/
theorem count_eq (hbump : c.polyfold.AdmitsBumpFunctions) (hbd : c.polyfold.boundary = ∅)
    (hI : CanonicalInput_all O₀.toRep 0) {P₀ : PointOrientedPerturbation s₀.1} {P₁ : PointOrientedPerturbation s₁.1}
    (hP₀ : P₀ ∈ admissiblePointPerturbations O₀.toRep) (hP₁ : P₁ ∈ admissiblePointPerturbations O₁.toRep)
    {τ : ScForm c.polyfold 0} (hτ : ScForm.d τ = 0) : P₀.count τ = P₁.count τ := by
  obtain ⟨⟨n₀, U₀, hn₀, a₀⟩, i₀⟩ := hP₀
  obtain ⟨⟨n₁, U₁, hn₁, a₁⟩, i₁⟩ := hP₁
  obtain ⟨M₀, hT₀, rfl⟩ := i₀.isCanonicalPointSolutionSet
  obtain ⟨M₁, hT₁, rfl⟩ := i₁.isCanonicalPointSolutionSet
  have hd : ∀ x, S.A.X.PObj.degIndex x = 0 := degIndex_eq_zero_of_boundary_eq_empty hbd hS
  obtain ⟨hX, hb, -⟩ := O₀.toRep.tame_bump_of_boundary_eq_empty_all hbump hbd
  have ho₀ := O₀.toRep.isSectionOrientation hX hb 𝒜.tame₀
  have ho₁ := O₁.toRep.isSectionOrientation hX hb 𝒜.tame₁
  have hr₀ := isTransversalPerturbation_of_isAdmissible_point hn₀.1 hn₀.2.1 hn₀ M₀ a₀
  have hr₁ := isTransversalPerturbation_of_isAdmissible_point hn₁.1 hn₁.2.1 hn₁ M₁ a₁
  have hq := toPolyfoldStructure_mem hS
  have hω : S.A.baseEP.epFormsInftyD 0 (ScForm.toStructure S.toPolyfoldStructure hq τ) = 0 := by
    have h : S.toPolyfoldStructure.X.epFormsInftyD 0 (ScForm.toStructure S.toPolyfoldStructure hq τ) = 0 := by
      rw [← ScForm.toStructure_dFun, ← ScForm.d_apply, hτ, ScForm.toStructure_zero]
    exact h
  have hidx' := 𝒜.H.isIndexAt 𝒜.tame₀ hb hI.index
  have e := count_eq_of_homotopy O₀.hF 𝒜.tame₀ O₁.hF 𝒜.tame₁ 𝒜.H hd S.paracompact (S.A.X.theorem_12_3_2_1.2 hb) O₀.hsec
    𝒜.hsec O₀.o O₁.o ho₀ ho₁ 𝒜.o 𝒜.isSectionOrientation 𝒜.isOrInvariant 𝒜.agree₀ 𝒜.agree₁ (by exact_mod_cast hidx')
    (S₀ := M₀) (S₁ := M₁) hr₀ hr₁ hT₀ hT₁ _ hω
  change (solutionPointSuborbifold O₀.toRep.a M₀).count τ = (solutionPointSuborbifold O₁.toRep.a M₁).count τ
  rw [count_solutionPointSuborbifold, count_solutionPointSuborbifold]
  exact e

end Arc

end ModelOrientation

end Model

end GWMemoir.General
