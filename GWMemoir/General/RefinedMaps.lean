import GWMemoir.Evaluation
import Polyfold.Chapter10.EquivalenceRefinement
import Polyfold.Chapter16.FormsPullback

/-!
# Maps of polyfolds from local lifts

H. Hofer, K. Wysocki, E. Zehnder, *Polyfold and Fredholm Theory*, §10.1 (Proposition 10.1.3), Definitions 16.1.6 and
16.1.8; *Applications of Polyfold Theory I*, Theorem 1.8 (the map `γ : Z_{g,m,A} → M̄_{g,m}`).

A map of polyfolds is given by a functor of ep-groupoids which is defined on a refinement `X_𝒰` of the ep-groupoid `X`
of the source.  Such a functor consists of sc-smooth maps `f_i : U_i → Y` on the sets of an open covering of the
objects, and of a morphism `f_i(x) → f_j(y)` for every morphism `x → y` with `x ∈ U_i`, `y ∈ U_j`.

* `LocalLifts X Y ι`: these data; `LocalLifts.functor`: the functor `X_𝒰 → Y`.
* **`LocalLifts.scMap`**: the sc-smooth map of polyfolds; `LocalLifts.toFun_scMap`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology Filter CategoryTheory
open Polyfold Polyfold.EPLocalization Polyfold.EPLocalization.EPLoc

noncomputable section

namespace GWMemoir.General

universe u

/-- **Local lifts** of a map of polyfolds: sc-smooth maps on the sets of an open covering of the objects of `X`, with
their values on the morphisms. -/
structure LocalLifts (X Y : EP.{u}) (ι : Type u) where
  /-- the covering -/
  cover : X.X.OpenCover ι
  /-- the maps `f_i` on the objects -/
  obj : ι → X.Obj → Y.Obj
  smooth : ∀ i, X.X.PObj.IsScSmoothOn Y.X.PObj (obj i) (cover.set i)
  /-- the morphism `f_i(x) → f_j(y)` -/
  mor : cover.morSet → Y.Mor
  src_mor : ∀ q, Y.X.src (mor q) = obj q.1.1.1 (X.X.src q.1.2)
  tgt_mor : ∀ q, Y.X.tgt (mor q) = obj q.1.1.2 (X.X.tgt q.1.2)
  mor_comp : ∀ q q' : cover.morSet, cover.src q = cover.tgt q' →
    mor (cover.comp q q') = Y.X.comp (mor q) (mor q')
  mor_unit : ∀ p : cover.objSet, mor (cover.unit p) = Y.X.unit (obj p.1.1 p.1.2)
  /-- the value on the morphisms is continuous -/
  continuous_mor : ∀ (i j : ι), Continuous fun φ : {φ : X.Mor // X.X.src φ ∈ cover.set i ∧ X.X.tgt φ ∈ cover.set j} =>
    mor ⟨((i, j), φ.1), φ.2⟩

namespace LocalLifts

variable {X Y : EP.{u}} {ι : Type u} (F : LocalLifts X Y ι)

section Functor

variable [Nonempty X.Obj] [TopologicalSpace ι] [DiscreteTopology ι]

/-- The functor on the refinement, without smoothness. -/
def groupoidFunctor : GroupoidFunctor F.cover.epGroupoid.toGroupoidStr Y.X.toGroupoidStr where
  obj p := F.obj p.1.1 p.1.2
  mor := F.mor
  src_mor := F.src_mor
  tgt_mor := F.tgt_mor
  mor_comp := F.mor_comp
  mor_unit := F.mor_unit

theorem isScSmoothMap_obj : F.cover.epGroupoid.PObj.IsScSmoothMap Y.X.PObj F.groupoidFunctor.obj := by
  refine MPolyfold.IsScSmoothOn.of_locally isOpen_univ fun p _ => ?_
  have hc : Continuous fun p' : F.cover.objSet => p'.1.1 := continuous_fst.comp continuous_subtype_val
  have hO : IsOpen ((fun p' : F.cover.objSet => p'.1.1) ⁻¹' {p.1.1}) := (isOpen_discrete _).preimage hc
  refine ⟨_, hO, rfl, subset_univ _, ?_⟩
  refine ((F.smooth p.1.1).comp (F.cover.functor.isScSmoothMap_obj.mono hO (subset_univ _)) ?_).congr ?_
  · rintro ⟨⟨i, x⟩, hx⟩ (rfl : i = p.1.1)
    exact hx
  · rintro ⟨⟨i, x⟩, hx⟩ (rfl : i = p.1.1)
    rfl

omit [Nonempty X.Obj] [TopologicalSpace ι] [DiscreteTopology ι] in
private lemma mem_cover_of_eq {a b : ι × ι} (e : a = b) {φ : X.Mor}
    (h : X.X.src φ ∈ F.cover.set a.1 ∧ X.X.tgt φ ∈ F.cover.set a.2) :
    X.X.src φ ∈ F.cover.set b.1 ∧ X.X.tgt φ ∈ F.cover.set b.2 := e ▸ h

theorem continuous_groupoidFunctor_mor : Continuous F.groupoidFunctor.mor := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  have hO : IsOpen {q' : F.cover.morSet | q'.1.1 = q.1.1} :=
    (isOpen_discrete {q.1.1}).preimage (continuous_fst.comp continuous_subtype_val)
  refine ContinuousOn.continuousAt (s := {q' : F.cover.morSet | q'.1.1 = q.1.1}) ?_ (hO.mem_nhds rfl)
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have h1 : Continuous fun q' : {q' : F.cover.morSet | q'.1.1 = q.1.1} =>
      (⟨q'.1.1.2, mem_cover_of_eq F q'.2 q'.1.2⟩ :
        {φ : X.Mor // X.X.src φ ∈ F.cover.set q.1.1.1 ∧ X.X.tgt φ ∈ F.cover.set q.1.1.2}) :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  refine ((F.continuous_mor q.1.1.1 q.1.1.2).comp h1).congr ?_
  rintro ⟨⟨⟨⟨i, j⟩, φ⟩, hφ⟩, h⟩
  obtain ⟨⟨⟨i', j'⟩, φ'⟩, hφ'⟩ := q
  cases h
  rfl

/-- **The sc-smooth functor `X_𝒰 → Y`.** -/
def functor : EpFunctor F.cover.epGroupoid Y.X where
  toGroupoidFunctor := F.groupoidFunctor
  isScSmoothMap_obj := F.isScSmoothMap_obj
  isScSmoothMap_mor := EpGroupoid.isScSmoothMap_mor_of_continuous F.isScSmoothMap_obj F.continuous_groupoidFunctor_mor

/-- The refinement as an object of `EP`. -/
abbrev refinement : EP.{u} := ⟨F.cover.objSet, F.cover.morSet, F.cover.epGroupoid⟩

/-- **The generalized map `X ← X_𝒰 → Y`.** -/
def genOfNonempty : EPLoc.of X ⟶ EPLoc.of Y :=
  EPLoc.homMk ⟨F.refinement, F.cover.functor, F.cover.proposition_10_1_3, F.functor⟩

theorem orbitMap_genOfNonempty {i : ι} {x : X.Obj} (hx : x ∈ F.cover.set i) :
    EPLoc.orbitMap F.genOfNonempty (X.X.π x) = Y.X.π (F.obj i x) :=
  Diagram.orbitMap_orbitMap_F (d := ⟨F.refinement, F.cover.functor, F.cover.proposition_10_1_3, F.functor⟩)
    (F.cover.epGroupoid.π ⟨(i, x), hx⟩)

end Functor

/-- The functor on an empty ep-groupoid. -/
def emptyFunctor (h : IsEmpty X.Obj) : EpFunctor X.X Y.X where
  obj x := h.elim x
  mor φ := h.elim (X.X.src φ)
  src_mor φ := h.elim (X.X.src φ)
  tgt_mor φ := h.elim (X.X.src φ)
  mor_comp φ := h.elim (X.X.src φ)
  mor_unit x := h.elim x
  isScSmoothMap_obj := MPolyfold.IsScSmoothOn.of_locally isOpen_univ fun x _ => h.elim x
  isScSmoothMap_mor := MPolyfold.IsScSmoothOn.of_locally isOpen_univ fun φ _ => h.elim (X.X.src φ)

open Classical in
/-- **The generalized map of ep-groupoids.** -/
def gen : EPLoc.of X ⟶ EPLoc.of Y :=
  if h : Nonempty X.Obj then
    letI : TopologicalSpace ι := ⊥
    haveI : DiscreteTopology ι := ⟨rfl⟩
    F.genOfNonempty
  else EPLoc.homMk (Diagram.ofFunctor (emptyFunctor (not_nonempty_iff.1 h)))

/-- **The map on the orbit spaces** is `|x| ↦ |f_i(x)|`. -/
theorem orbitMap_gen {i : ι} {x : X.Obj} (hx : x ∈ F.cover.set i) :
    EPLoc.orbitMap F.gen (X.X.π x) = Y.X.π (F.obj i x) := by
  have h : Nonempty X.Obj := ⟨x⟩
  rw [gen, dif_pos h]
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  exact F.orbitMap_genOfNonempty hx

end LocalLifts

section ScMap

variable {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W] {p : PolyfoldStructure Z} {q : PolyfoldStructure W}
  {ι : Type u} (F : LocalLifts p.X q.X ι) {f : Z → W}

/-- The morphism of polyfold structures given by local lifts. -/
def LocalLifts.psHom (hf : ∀ i, ∀ x ∈ F.cover.set i, f (p.β (p.X.X.π x)) = q.β (q.X.X.π (F.obj i x))) : PSHom p q where
  f := f
  gen := F.gen
  comm := by
    funext z
    obtain ⟨x, rfl⟩ := p.X.X.surjective_π z
    obtain ⟨i, hi⟩ := F.cover.exists_mem x
    exact (hf i x hi).trans (congrArg q.β (F.orbitMap_gen hi).symm)

/-- **The sc-smooth map of polyfolds given by local lifts** (Definition 16.1.8). -/
def LocalLifts.scMap {c : PolyfoldClass Z} {d : PolyfoldClass W} (hp : (⟦p⟧ : PolyfoldClass Z) = c)
    (hq : (⟦q⟧ : PolyfoldClass W) = d)
    (hf : ∀ i, ∀ x ∈ F.cover.set i, f (p.β (p.X.X.π x)) = q.β (q.X.X.π (F.obj i x))) : PolyfoldClass.ScMap c d :=
  PolyfoldClass.ScMap.mk p hp q hq (F.psHom hf)

/-- The continuous map of `LocalLifts.scMap` is `f`. -/
theorem LocalLifts.toFun_scMap {c : PolyfoldClass Z} {d : PolyfoldClass W} (hp : (⟦p⟧ : PolyfoldClass Z) = c)
    (hq : (⟦q⟧ : PolyfoldClass W) = d)
    (hf : ∀ i, ∀ x ∈ F.cover.set i, f (p.β (p.X.X.π x)) = q.β (q.X.X.π (F.obj i x))) :
    (F.scMap hp hq hf).toFun = f := rfl

end ScMap

end GWMemoir.General
