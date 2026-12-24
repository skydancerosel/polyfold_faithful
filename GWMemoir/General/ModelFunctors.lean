import GWMemoir.General.StabilizationPolyfoldMap
import GWMemoir.General.IndependenceForms

/-!
# Forms on the models of a polyfold and functors which depend on choices

H. Hofer, K. Wysocki, E. Zehnder, *Polyfold and Fredholm Theory*, Definitions 16.1.6, 16.2.1 and §17.1; *Applications of Polyfold
Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 (the map `γ`).

A form on the orbit space of a polyfold construction is a form on the model `X_Ψ` of every covering family `Ψ`, and the inclusion of a
subfamily restricts the one to the other.  A functor which depends on choices, with lifts on the whole of each uniformizer, is a functor
of the models, and the pull-back of forms is the pull-back by this functor.  It depends only on the map of the objects.

* `epFormsInftyPullback_congr`, `epFormsInftyPullback_injective`: the pull-back depends on the objects only, and is injective for an
  equivalence;
* **`toStructure_eq_pullback`**: the form on two structures related by an equivalence;
* `FamilyLift`: lifts of an anafunctor on the uniformizers of a family; **`FamilyLift.functor`**: the functor of the models;
* **`FamilyLift.scMap`**, **`FamilyLift.toStructure_pullback_scMap`**: the sc-smooth map of polyfolds and its pull-back;
* **`FamilyLift.toStructure_pullback_scMapTo`**: the pull-back by the map `Anafunctor.scMapTo` given by a covering subfamily.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter CategoryTheory
open Polyfold Polyfold.EPLocalization Polyfold.EPLocalization.EPLoc Polyfold.PolyfoldClass GCT GroupoidStr

noncomputable section

namespace GWMemoir.General

universe u v

/-! ## 1. Forms on ep-groupoids -/

section Forms

variable {A B : EP.{u}} {k : ℕ}

private lemma liftFunctor_obj_congr {F G : EpFunctor A.X B.X} (h : ∀ x, F.obj x = G.obj x) :
    ∀ (i : ℕ) (y : (A.lift i).Obj), (EP.liftFunctor F i).obj y = (EP.liftFunctor G i).obj y
  | 0, y => h y
  | i + 1, y => MPolyfold.level_ext (liftFunctor_obj_congr h i ((A.lift i).X.PObj.levelVal 1 y))

/-- **The pull-back of forms by a functor depends only on the map of the objects.** -/
theorem epFormsInftyPullback_congr {F G : EpFunctor A.X B.X} (h : ∀ x, F.obj x = G.obj x) (ω : B.epFormsInfty k) :
    EP.epFormsInftyPullback F k ω = EP.epFormsInftyPullback G k ω := by
  obtain ⟨i, ω, rfl⟩ := B.exists_epFormsInftyOf_eq k ω
  rw [EP.epFormsInftyPullback_of, EP.epFormsInftyPullback_of]
  exact congrArg _ (Subtype.ext (MPolyfold.formPullback_congr _ _ (liftFunctor_obj_congr h i) ω.1))

/-- The pull-backs in a square of functors which commutes on the objects. -/
theorem epFormsInftyPullback_square {B' D : EP.{u}} {F : EpFunctor A.X B.X} {G : EpFunctor B.X D.X} {F' : EpFunctor A.X B'.X}
    {G' : EpFunctor B'.X D.X} (h : ∀ x, G.obj (F.obj x) = G'.obj (F'.obj x)) (ω : D.epFormsInfty k) :
    EP.epFormsInftyPullback F k (EP.epFormsInftyPullback G k ω) = EP.epFormsInftyPullback F' k (EP.epFormsInftyPullback G' k ω) :=
  (LinearMap.congr_fun (EP.epFormsInftyPullback_comp F k G) ω).symm.trans
    ((epFormsInftyPullback_congr h ω).trans (LinearMap.congr_fun (EP.epFormsInftyPullback_comp F' k G') ω))

/-- The pull-backs in a triangle of functors which commutes on the objects. -/
theorem epFormsInftyPullback_triangle {D : EP.{u}} {F : EpFunctor A.X B.X} {G : EpFunctor B.X D.X} {K : EpFunctor A.X D.X}
    (h : ∀ x, G.obj (F.obj x) = K.obj x) (ω : D.epFormsInfty k) :
    EP.epFormsInftyPullback F k (EP.epFormsInftyPullback G k ω) = EP.epFormsInftyPullback K k ω :=
  (LinearMap.congr_fun (EP.epFormsInftyPullback_comp F k G) ω).symm.trans (epFormsInftyPullback_congr h ω)

/-- The pull-back by a functor which is the identity on the objects. -/
theorem epFormsInftyPullback_of_obj_eq {F : EpFunctor A.X A.X} (h : ∀ x, F.obj x = x) (ω : A.epFormsInfty k) :
    EP.epFormsInftyPullback F k ω = ω :=
  (epFormsInftyPullback_congr (G := EpFunctor.id A.X) h ω).trans (LinearMap.congr_fun (EP.epFormsInftyPullback_id (A := A) k) ω)

/-- **The pull-back by an equivalence is injective.** -/
theorem epFormsInftyPullback_injective {F : EpFunctor A.X B.X} (hF : F.IsEquivalence) :
    Injective (EP.epFormsInftyPullback F k) := fun ω ω' h => by
  rw [← EP.epFormsInftyPush_epFormsInftyPullback hF k ω, h, EP.epFormsInftyPush_epFormsInftyPullback]

variable {Z : Type u} [TopologicalSpace Z] {c : PolyfoldClass Z}

/-- **A form on two structures which are related by an equivalence**: `ω_p = F^* ω_q`. -/
theorem toStructure_eq_pullback {p q : PolyfoldStructure Z} (hp : (⟦p⟧ : PolyfoldClass Z) = c) (hq : (⟦q⟧ : PolyfoldClass Z) = c)
    {F : EpFunctor p.X.X q.X.X} (hF : F.IsEquivalence) (hβ : ∀ x, p.β (p.X.X.π x) = q.β (q.X.X.π (F.obj x))) (ω : ScForm c k) :
    ScForm.toStructure p hp ω = EP.epFormsInftyPullback F k (ScForm.toStructure q hq ω) := by
  have hg : IsGeneralizedIso (localizationFunctor.map (X := p.X) (Y := q.X) F) := (theorem_10_3_14.2.2 (X := p.X) (Y := q.X) F hF).1
  have h1 : ScForm.toStructure q hq ω =
      formsPush (localizationFunctor.map (X := p.X) (Y := q.X) F) hg k (ScForm.toStructure p hp ω) := by
    conv_lhs => rw [← ScForm.mk_toStructure p hp ω]
    refine ScForm.toStructure_mk_of hp hq _ hg (funext fun z => ?_)
    obtain ⟨x, rfl⟩ := p.X.X.surjective_π z
    exact (hβ x).trans (congrArg q.β (GWMemoir.orbitMap_localizationFunctor_map_π (A := p.X) (B := q.X) F x).symm)
  rw [h1]
  have h2 := LinearMap.congr_fun (theorem_11_2_1_three _ hg k).2.2 (ScForm.toStructure p hp ω)
  rw [formsPullback_localizationFunctor_map] at h2
  exact h2.symm

end Forms

/-! ## 2. The models of a covering subfamily -/

section Model

variable {C : GCT.{u}} {S : C.PolyfoldConstruction} (hZ : S.IsZhou) {W : Type u} [TopologicalSpace W]
  (e : C.toGroupoidStr.OrbitSpace ≃ₜ W) {d : PolyfoldClass W} (hd : (S.polyfoldClass hZ).alongHomeo e = d) {k : ℕ}

/-- The structure `X_Ψ` on a space homeomorphic to the orbit space. -/
abbrev modelStructure (c : S.CoveringFamily) : PolyfoldStructure W := (S.modelPolyfoldStructure c (hZ.model c)).alongHomeo e

include hd in
theorem mk_modelStructure (c : S.CoveringFamily) : (⟦modelStructure hZ e c⟧ : PolyfoldClass W) = d :=
  (congrArg (PolyfoldClass.alongHomeo e) (S.polyfoldClass_eq hZ c)).trans hd

/-- **The form on the model `X_Ψ`.** -/
def formOn (c : S.CoveringFamily) (ω : ScForm d k) : (S.modelEP c.Ψ).epFormsInfty k :=
  ScForm.toStructure (modelStructure hZ e c) (mk_modelStructure hZ e hd c) ω

/-- A form is determined by its form on a model. -/
theorem formOn_injective (c : S.CoveringFamily) : Injective (formOn hZ e hd (k := k) c) := fun ω ω' h => by
  rw [← ScForm.mk_toStructure (modelStructure hZ e c) (mk_modelStructure hZ e hd c) ω,
    ← ScForm.mk_toStructure (modelStructure hZ e c) (mk_modelStructure hZ e hd c) ω']
  exact congrArg _ h

/-- The covering subfamily. -/
def subFamily (c : S.CoveringFamily) {ι : Type u} (j : ι → c.ι) (h : S.IsCoveringFamily (c.Ψ ∘ j)) : S.CoveringFamily :=
  ⟨ι, c.Ψ ∘ j, h⟩

/-- **The form on the model of a covering subfamily is the restriction.** -/
theorem formOn_subFamily (c : S.CoveringFamily) {ι : Type u} (j : ι → c.ι) (h : S.IsCoveringFamily (c.Ψ ∘ j)) (ω : ScForm d k) :
    formOn hZ e hd (subFamily c j h) ω = EP.epFormsInftyPullback (S.modelMap c.Ψ j) k (formOn hZ e hd c ω) :=
  toStructure_eq_pullback (p := modelStructure hZ e (subFamily c j h)) (q := modelStructure hZ e c) _ _
    (S.isEquivalence_modelMap h) (fun _ => rfl) ω

end Model

/-! ## 3. Functors of the models -/

variable {C C' : GCT.{u}} (A : Anafunctor.{u, v} C.toGroupoidStr C'.toGroupoidStr) {S : C.PolyfoldConstruction}
  {S' : C'.PolyfoldConstruction}

/-- **Lifts on the uniformizers of a family**: sc-smooth maps `f_i : O_i → O'_{e(i)}` and choices on `Ψ_i(q)` with the values
`Ψ'_{e(i)}(f_i(q))`, such that the values on the transitions are continuous. -/
structure FamilyLift {ι ι' : Type u} (Ψ : ι → S.Unif) (Ψ' : ι' → S'.Unif) where
  /-- The map of the indices. -/
  e : ι → ι'
  /-- The maps of the parameters. -/
  f : ∀ i, (Ψ i).1.O → (Ψ' (e i)).1.O
  smooth : ∀ i, (Ψ i).1.P.IsScSmoothMap (Ψ' (e i)).1.P (f i)
  /-- The choices. -/
  s : ∀ i, (Ψ i).1.O → A.St
  base_s : ∀ i q, A.base (s i q) = (Ψ i).1.obj q
  obj_s : ∀ i q, A.obj (s i q) = (Ψ' (e i)).1.obj (f i q)
  continuous : ∀ i j, Continuous (X := S.Tr (Ψ i) (Ψ j)) (Y := S'.Tr (Ψ' (e i)) (Ψ' (e j))) fun a =>
    (⟨f i a.src, A.mor a.mor (s i a.src) (s j a.tgt), f j a.tgt,
      (A.src_mor _ _ _ ((base_s i _).trans a.src_mor.symm) ((base_s j _).trans a.tgt_mor.symm)).trans (obj_s i _),
      (A.tgt_mor _ _ _ ((base_s i _).trans a.src_mor.symm) ((base_s j _).trans a.tgt_mor.symm)).trans (obj_s j _)⟩ :
      S'.Tr (Ψ' (e i)) (Ψ' (e j)))

namespace FamilyLift

variable {A} {ι ι' : Type u} {Ψ : ι → S.Unif} {Ψ' : ι' → S'.Unif} (F : FamilyLift A Ψ Ψ')

/-- The value on a transition. -/
def tr {i j : ι} (a : S.Tr (Ψ i) (Ψ j)) : S'.Tr (Ψ' (F.e i)) (Ψ' (F.e j)) :=
  ⟨F.f i a.src, A.mor a.mor (F.s i a.src) (F.s j a.tgt), F.f j a.tgt,
    (A.src_mor _ _ _ ((F.base_s i _).trans a.src_mor.symm) ((F.base_s j _).trans a.tgt_mor.symm)).trans (F.obj_s i _),
    (A.tgt_mor _ _ _ ((F.base_s i _).trans a.src_mor.symm) ((F.base_s j _).trans a.tgt_mor.symm)).trans (F.obj_s j _)⟩

/-- The functor of the models, without smoothness. -/
def groupoidFunctor : GroupoidFunctor (S.modelEP Ψ).X.toGroupoidStr (S'.modelEP Ψ').X.toGroupoidStr where
  obj x := ⟨F.e x.1, F.f x.1 x.2⟩
  mor φ := ⟨(F.e φ.1.1, F.e φ.1.2), F.tr φ.2⟩
  src_mor _ := rfl
  tgt_mor _ := rfl
  mor_comp φ ψ h := by
    obtain ⟨⟨j', k⟩, a⟩ := φ
    obtain ⟨⟨i, j⟩, b⟩ := ψ
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    dsimp only at h1
    subst h1
    have h3 : a.src = b.tgt := eq_of_heq h2
    have hc : C.toGroupoidStr.src a.mor = C.toGroupoidStr.tgt b.mor := by rw [a.src_mor, b.tgt_mor, h3]
    have hc' : C'.toGroupoidStr.src (F.tr a).mor = C'.toGroupoidStr.tgt (F.tr b).mor := by
      rw [(F.tr a).src_mor, (F.tr b).tgt_mor]
      exact congrArg (fun q => (Ψ' (F.e j')).1.obj (F.f j' q)) h3
    have e₁ := PolyfoldConstruction.modelGroupoid_comp_of (Ψ := Ψ) a b hc
    have e₂ := PolyfoldConstruction.modelGroupoid_comp_of (Ψ := Ψ') (F.tr a) (F.tr b) hc'
    refine (congrArg (fun φ : S.ModelMor Ψ => (⟨(F.e φ.1.1, F.e φ.1.2), F.tr φ.2⟩ : S'.ModelMor Ψ')) e₁).trans (Eq.trans ?_ e₂.symm)
    refine congrArg (Sigma.mk (β := fun p : ι' × ι' => S'.Tr (Ψ' p.1) (Ψ' p.2)) (F.e i, F.e k)) (TransitionSet.ext rfl ?_ rfl)
    change A.mor (C.toGroupoidStr.comp a.mor b.mor) (F.s i b.src) (F.s k a.tgt) =
      C'.toGroupoidStr.comp (A.mor a.mor (F.s j' a.src) (F.s k a.tgt)) (A.mor b.mor (F.s i b.src) (F.s j' b.tgt))
    rw [h3]
    exact A.mor_comp _ _ _ _ _ hc ((F.base_s i _).trans b.src_mor.symm) ((F.base_s j' _).trans b.tgt_mor.symm)
      ((F.base_s k _).trans a.tgt_mor.symm)
  mor_unit x := by
    refine congrArg (Sigma.mk (β := fun p : ι' × ι' => S'.Tr (Ψ' p.1) (Ψ' p.2)) (F.e x.1, F.e x.1)) (TransitionSet.ext rfl ?_ rfl)
    change A.mor (C.toGroupoidStr.unit ((Ψ x.1).1.obj x.2)) (F.s x.1 x.2) (F.s x.1 x.2) =
      C'.toGroupoidStr.unit ((Ψ' (F.e x.1)).1.obj (F.f x.1 x.2))
    rw [← F.base_s, ← F.obj_s]
    exact A.mor_unit _

private theorem isScSmoothMap_obj :
    (S.modelEP Ψ).X.PObj.IsScSmoothMap (S'.modelEP Ψ').X.PObj F.groupoidFunctor.obj := by
  change (MPolyfold.sigma fun i => (Ψ i).1.P).IsScSmoothMap (MPolyfold.sigma fun i => (Ψ' i).1.P) (Sigma.map F.e F.f)
  exact MPolyfold.isScSmoothMap_sigmaMap _ F.smooth

/-- **The functor of the models.** -/
def functor : EpFunctor (S.modelEP Ψ).X (S'.modelEP Ψ').X where
  toGroupoidFunctor := F.groupoidFunctor
  isScSmoothMap_obj := F.isScSmoothMap_obj
  isScSmoothMap_mor := EpGroupoid.isScSmoothMap_mor_of_continuous F.isScSmoothMap_obj (by
    refine continuous_sigma_iff.2 fun p => ?_
    exact (continuous_sigmaMk (σ := fun p : ι' × ι' => S'.Tr (Ψ' p.1) (Ψ' p.2)) (i := (F.e p.1, F.e p.2))).comp
      (F.continuous p.1 p.2))

lemma functor_obj (i : ι) (q : (Ψ i).1.O) : F.functor.obj ⟨i, q⟩ = ⟨F.e i, F.f i q⟩ := rfl

/-- The local lift on the whole uniformizer. -/
def localLift (i : ι) : LocalLift A S' (Ψ i) where
  target := Ψ' (F.e i)
  V := univ
  isOpen := isOpen_univ
  f := F.f i
  smooth := F.smooth i
  s := F.s i
  base_s q _ := F.base_s i q
  obj_s q _ := F.obj_s i q

theorem isContinuous_localLift (i j : ι) : (F.localLift i).IsContinuous (F.localLift j) :=
  (F.continuous i j).comp continuous_subtype_val

end FamilyLift

/-! ## 4. Corresponding forms and maps of polyfolds -/

section Maps

variable {A} (hZ : S.IsZhou) (hZ' : S'.IsZhou) {W W' : Type u} [TopologicalSpace W] [TopologicalSpace W']
  (e : C.toGroupoidStr.OrbitSpace ≃ₜ W) (e' : C'.toGroupoidStr.OrbitSpace ≃ₜ W') {d : PolyfoldClass W} {d' : PolyfoldClass W'}
  (hd : (S.polyfoldClass hZ).alongHomeo e = d) (hd' : (S'.polyfoldClass hZ').alongHomeo e' = d') {k : ℕ}

/-- **The form `ω` is the pull-back of `β` by the functor of the models.** -/
def FamilyLift.IsPullback {c : S.CoveringFamily} {c' : S'.CoveringFamily} (F : FamilyLift A c.Ψ c'.Ψ) (ω : ScForm d k) (β : ScForm d' k) :
    Prop :=
  formOn hZ e hd c ω = EP.epFormsInftyPullback F.functor k (formOn hZ' e' hd' c' β)

variable {hZ hZ' e e' hd hd'}

/-- **Subfamilies**: the form is the pull-back for the whole family if and only if it is so for a covering subfamily. -/
theorem FamilyLift.isPullback_subFamily_iff {c : S.CoveringFamily} {c' : S'.CoveringFamily} (F : FamilyLift A c.Ψ c'.Ψ)
    {ι ι' : Type u} (j : ι → c.ι) (h : S.IsCoveringFamily (c.Ψ ∘ j)) (j' : ι' → c'.ι) (h' : S'.IsCoveringFamily (c'.Ψ ∘ j'))
    (F₁ : FamilyLift A (subFamily c j h).Ψ (subFamily c' j' h').Ψ)
    (he : ∀ x, (S'.modelMap c'.Ψ j').obj (F₁.functor.obj x) = F.functor.obj ((S.modelMap c.Ψ j).obj x)) (ω : ScForm d k)
    (β : ScForm d' k) : F₁.IsPullback hZ hZ' e e' hd hd' ω β ↔ F.IsPullback hZ hZ' e e' hd hd' ω β := by
  unfold FamilyLift.IsPullback
  have h1 := formOn_subFamily hZ e hd c j h ω
  have h2 := formOn_subFamily hZ' e' hd' c' j' h' β
  have h3 : EP.epFormsInftyPullback F₁.functor k (formOn hZ' e' hd' (subFamily c' j' h') β) =
      EP.epFormsInftyPullback (S.modelMap c.Ψ j) k (EP.epFormsInftyPullback F.functor k (formOn hZ' e' hd' c' β)) :=
    (congrArg (EP.epFormsInftyPullback F₁.functor k) h2).trans
      (epFormsInftyPullback_square (A := S.modelEP (c.Ψ ∘ j)) (B := S'.modelEP (c'.Ψ ∘ j')) (B' := S.modelEP c.Ψ)
        (D := S'.modelEP c'.Ψ) he _)
  rw [h1, h3]
  exact ⟨fun h0 => epFormsInftyPullback_injective (S.isEquivalence_modelMap h) h0, fun h0 => congrArg _ h0⟩

variable (hZ hZ' e e' hd hd')

/-- **The sc-smooth map of polyfolds** given by a functor of the models. -/
def FamilyLift.scMap {c : S.CoveringFamily} {c' : S'.CoveringFamily} (F : FamilyLift A c.Ψ c'.Ψ) {f : W → W'}
    (hf : ∀ i q, f (e (C.toGroupoidStr.π ((c.Ψ i).1.obj q))) = e' (C'.toGroupoidStr.π ((c'.Ψ (F.e i)).1.obj (F.f i q)))) :
    ScMap d d' :=
  ScMap.mk (modelStructure hZ e c) (mk_modelStructure hZ e hd c) (modelStructure hZ' e' c') (mk_modelStructure hZ' e' hd' c')
    { f := f
      gen := localizationFunctor.map (X := S.modelEP c.Ψ) (Y := S'.modelEP c'.Ψ) F.functor
      comm := by
        funext z
        obtain ⟨⟨i, q⟩, rfl⟩ := (S.modelEP c.Ψ).X.surjective_π z
        exact (hf i q).trans (congrArg (fun z => (modelStructure hZ' e' c').β z)
          (GWMemoir.orbitMap_localizationFunctor_map_π (A := S.modelEP c.Ψ) (B := S'.modelEP c'.Ψ) F.functor ⟨i, q⟩)).symm }

variable {c : S.CoveringFamily} {c' : S'.CoveringFamily} (F : FamilyLift A c.Ψ c'.Ψ) {f : W → W'}
    (hf : ∀ i q, f (e (C.toGroupoidStr.π ((c.Ψ i).1.obj q))) = e' (C'.toGroupoidStr.π ((c'.Ψ (F.e i)).1.obj (F.f i q))))

theorem FamilyLift.toFun_scMap : (F.scMap hZ hZ' e e' hd hd' hf).toFun = f := rfl

/-- **The pull-back of a form by the map is the pull-back by the functor.** -/
theorem FamilyLift.isPullback_scMap (β : ScForm d' k) :
    F.IsPullback hZ hZ' e e' hd hd' ((F.scMap hZ hZ' e e' hd hd' hf).pullback k β) β := by
  unfold FamilyLift.IsPullback formOn
  conv_lhs => rw [← ScForm.mk_toStructure (modelStructure hZ' e' c') (mk_modelStructure hZ' e' hd' c') β]
  unfold FamilyLift.scMap
  rw [ScMap.pullback_mk, ScForm.toStructure_mk]
  exact LinearMap.congr_fun (formsPullback_localizationFunctor_map (X := S.modelEP c.Ψ) (Y := S'.modelEP c'.Ψ) F.functor k) _

end Maps

/-! ## 5. The maps given by local lifts -/

section ScMapTo

private lemma isEmpty_lift {X : EP.{u}} (h : IsEmpty X.Obj) : ∀ i : ℕ, IsEmpty (X.lift i).Obj
  | 0 => h
  | i + 1 => ⟨fun y => (isEmpty_lift h i).elim ((X.lift i).X.PObj.levelVal 1 y)⟩

private lemma subsingleton_forms {X : EP.{u}} (h : IsEmpty X.Obj) (k : ℕ) (ω ω' : X.epFormsInfty k) : ω = ω' := by
  obtain ⟨i, ω, rfl⟩ := X.exists_epFormsInftyOf_eq k ω
  obtain ⟨j, ω', rfl⟩ := X.exists_epFormsInftyOf_eq k ω'
  have h0 : ∀ (i : ℕ) (ω : X.epForms k i), ω = 0 := fun i ω =>
    Subtype.ext (funext fun y => (isEmpty_lift h i).elim ((X.lift i).X.PObj.levelVal 1 y))
  rw [h0 i ω, h0 j ω', map_zero, map_zero]

/-- **The pull-back by the generalized map of local lifts**: if a functor `G : X → D` agrees on the objects with the local lifts
`f_i : U_i → Y`, followed by an equivalence `I : Y → D`, then `𝔣^* I^* ω = G^* ω`. -/
theorem LocalLifts.pullback_gen {X Y D : EP.{u}} {ι : Type u} (L : LocalLifts X Y ι) {I : EpFunctor Y.X D.X} {G : EpFunctor X.X D.X}
    (h : ∀ i, ∀ x ∈ L.cover.set i, I.obj (L.obj i x) = G.obj x) {k : ℕ} (ω : D.epFormsInfty k) :
    formsPullback L.gen k (EP.epFormsInftyPullback I k ω) = EP.epFormsInftyPullback G k ω := by
  by_cases hX : Nonempty X.Obj
  · letI : TopologicalSpace ι := ⊥
    haveI : DiscreteTopology ι := ⟨rfl⟩
    have hg : L.gen = L.genOfNonempty := by rw [LocalLifts.gen, dif_pos hX]
    rw [hg]
    have hF := L.cover.proposition_10_1_3
    refine epFormsInftyPullback_injective (A := L.refinement) (B := X) hF ?_
    refine (EP.epFormsInftyPullback_epFormsInftyPush (A := L.refinement) (B := X) hF k _).trans ?_
    exact epFormsInftyPullback_square (A := L.refinement) (B := Y) (B' := X) (D := D) (F := L.functor) (F' := L.cover.functor)
      (fun x => h x.1.1 x.1.2 x.2) ω
  · exact subsingleton_forms (not_nonempty_iff.1 hX) k _ _

variable {A} (hZ : S.IsZhou) (hZ' : S'.IsZhou) {W' : Type u} [TopologicalSpace W']
  (e' : C'.toGroupoidStr.OrbitSpace ≃ₜ W') {c₁ : PolyfoldClass C.toGroupoidStr.OrbitSpace} (hc₁ : S.polyfoldClass hZ = c₁)

/-- The structure on the orbit space itself. -/
theorem alongHomeo_refl {Z : Type u} [TopologicalSpace Z] (c : PolyfoldClass Z) : c.alongHomeo (Homeomorph.refl Z) = c := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep c
  rfl

private lemma incl_obj_eq {ι κ : Type u} {Ψ : κ → S'.Unif} {Φ : ι → S'.Unif} {σ : κ → ι} (h : Φ ∘ σ = Ψ) (i : κ) (q : (Ψ i).1.O)
    (q' : (Φ (σ i)).1.O) (hq : HEq q q') : (S'.incl Ψ Φ σ h).obj ⟨i, q⟩ = ⟨σ i, q'⟩ := by
  subst h
  rw [PolyfoldConstruction.incl_rfl]
  obtain rfl := eq_of_heq hq
  rfl

/-- Two covering families together. -/
def joinCovering (c c' : S'.CoveringFamily) : S'.CoveringFamily where
  ι := c.ι ⊕ c'.ι
  Ψ := Sum.elim c.Ψ c'.Ψ
  cover := PolyfoldConstruction.IsCoveringFamily.of_comp (Φ := Sum.elim c.Ψ c'.Ψ) (σ := Sum.inl) c.cover

set_option maxHeartbeats 1600000 in
/-- **The pull-back by the map `Anafunctor.scMapTo` which is given by the lifts of a family.** -/
theorem FamilyLift.isPullback_scMapTo {c : S.CoveringFamily} {c' : S'.CoveringFamily} (F : FamilyLift A c.Ψ c'.Ψ) (c₀ : S'.CoveringFamily)
    (hx : ∀ x : S.ModelObj c.Ψ, x.2 ∈ (F.localLift x.1).V) (hl : ∀ x x' : S.ModelObj c.Ψ, (F.localLift x.1).IsContinuous (F.localLift x'.1))
    {f : C.toGroupoidStr.OrbitSpace → W'} (hf : ∀ s, f (C.toGroupoidStr.π (A.base s)) = e' (C'.toGroupoidStr.π (A.obj s))) {k : ℕ}
    (β : ScForm ((S'.polyfoldClass hZ').alongHomeo e') k) :
    F.IsPullback hZ hZ' (Homeomorph.refl _) e' ((alongHomeo_refl _).trans hc₁) rfl
      ((Anafunctor.scMapTo c₀ (fun x : S.ModelObj c.Ψ => F.localLift x.1) hx hl hZ hZ' e' hf hc₁).pullback k β) β := by
  let l : ∀ x : S.ModelObj c.Ψ, LocalLift A S' (c.Ψ x.1) := fun x => F.localLift x.1
  let c₂ := Anafunctor.enlarge c c₀ l
  let c₃ := joinCovering c₀ c'
  let j : c₂.ι → c₃.ι := Sum.map id fun x : S.ModelObj c.Ψ => F.e x.1
  have hj : c₃.Ψ ∘ j = c₂.Ψ := funext fun i => by
    obtain i | x := i <;> rfl
  have q₂ := mk_modelStructure hZ' e' rfl c₂
  -- the form on the enlarged family
  have h2 : ScForm.toStructure (modelStructure hZ' e' c₂) q₂ β =
      EP.epFormsInftyPullback (S'.incl c₂.Ψ c₃.Ψ j hj) k (formOn hZ' e' rfl c₃ β) := by
    refine toStructure_eq_pullback (p := modelStructure hZ' e' c₂) (q := modelStructure hZ' e' c₃) _ _
      (S'.isEquivalence_incl hj c₂.cover) (fun x => ?_) β
    exact congrArg (fun a => e' (C'.toGroupoidStr.π a)) (S'.incl_obj hj x).symm
  have h3 : formOn hZ' e' rfl c' β = EP.epFormsInftyPullback (S'.modelMap c₃.Ψ (Sum.inr : c'.ι → c₃.ι)) k (formOn hZ' e' rfl c₃ β) :=
    formOn_subFamily hZ' e' rfl c₃ (Sum.inr : c'.ι → c₃.ι) c'.cover β
  unfold FamilyLift.IsPullback
  rw [h3]
  have h1 : formOn hZ (Homeomorph.refl _) ((alongHomeo_refl _).trans hc₁) c
      ((Anafunctor.scMapTo c₀ l hx hl hZ hZ' e' hf hc₁).pullback k β) =
      formsPullback (X := S.modelEP c.Ψ) (Y := S'.modelEP c₂.Ψ) (Anafunctor.localLifts c₀ l hx hl).gen k
        (ScForm.toStructure (modelStructure hZ' e' c₂) q₂ β) := by
    conv_lhs => rw [← ScForm.mk_toStructure (modelStructure hZ' e' c₂) q₂ β]
    refine (congrArg _ (ScMap.pullback_mk _ _ _ _ _ _)).trans ?_
    exact ScForm.toStructure_mk _ _ _
  rw [h1, h2]
  refine (LocalLifts.pullback_gen (X := S.modelEP c.Ψ) (Y := S'.modelEP c₂.Ψ) (D := S'.modelEP c₃.Ψ) (Anafunctor.localLifts c₀ l hx hl)
    (I := S'.incl c₂.Ψ c₃.Ψ j hj) (G := (S'.modelMap c₃.Ψ (Sum.inr : c'.ι → c₃.ι)).comp F.functor) ?_ _).trans
      (LinearMap.congr_fun (EP.epFormsInftyPullback_comp (A := S.modelEP c.Ψ) (B := S'.modelEP c'.Ψ) (C := S'.modelEP c₃.Ψ)
        F.functor k (S'.modelMap c₃.Ψ (Sum.inr : c'.ι → c₃.ι))) _)
  rintro x _ ⟨q, -, rfl⟩
  refine (incl_obj_eq hj (Sum.inr x) _ (F.f x.1 (Anafunctor.pt c x ⟨x.1, q⟩)) HEq.rfl).trans ?_
  rw [Anafunctor.pt_mk]
  rfl

end ScMapTo

end GWMemoir.General
