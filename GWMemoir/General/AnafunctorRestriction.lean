import GWMemoir.General.AnafunctorLifts
import GWMemoir.General.Theorem112Restriction

/-!
# Maps which depend on choices, on open parts of the orbit spaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8: the map `γ` is defined on the parts
`Z_{g,m,A}` of `Z` and has its values in the parts `M̄_{g,m}` of the space of all stable noded surfaces.

* `Anafunctor.restrict`: an anafunctor which maps the objects in `A` to objects in `A'`, between the full subcategories.
* `SubGCT.unifOn`: a uniformizer of a polyfold construction with values in `A`, as a uniformizer of the subcategory.
* `LocalLift.restrict`, **`LocalLift.IsContinuous.restrict`**: the local lifts, and their continuity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology Filter
open Polyfold Polyfold.GCT GroupoidStr

noncomputable section

namespace GWMemoir.General

universe u v

variable {C C' : GCT.{u}} {A : Set C.Obj} {A' : Set C'.Obj}

/-! ## 1. The restricted functor -/

namespace Anafunctor

variable (F : Anafunctor.{u, v} C.toGroupoidStr C'.toGroupoidStr) (h : ∀ s, F.base s ∈ A → F.obj s ∈ A')

/-- The value on a morphism between objects of `A`. -/
def morRestrict (φ : C.toGroupoidStr.morOn A) (s t : {s : F.St // F.base s ∈ A}) : C'.toGroupoidStr.morOn A' := by
  classical
  exact if e : F.base s.1 = C.toGroupoidStr.src φ.1 ∧ F.base t.1 = C.toGroupoidStr.tgt φ.1 then
    ⟨F.mor φ.1 s.1 t.1, by rw [F.src_mor _ _ _ e.1 e.2]; exact h _ s.2, by rw [F.tgt_mor _ _ _ e.1 e.2]; exact h _ t.2⟩
  else (C'.toGroupoidStr.fullSub A').unit ⟨F.obj s.1, h _ s.2⟩

lemma morRestrict_val {φ : C.toGroupoidStr.morOn A} {s t : {s : F.St // F.base s ∈ A}}
    (e : F.base s.1 = C.toGroupoidStr.src φ.1) (e' : F.base t.1 = C.toGroupoidStr.tgt φ.1) :
    (morRestrict F h φ s t).1 = F.mor φ.1 s.1 t.1 := by
  unfold morRestrict
  rw [dif_pos ⟨e, e'⟩]

/-- **The restriction to full subcategories.** -/
def restrict : Anafunctor.{u, v} (C.sub A).toGroupoidStr (C'.sub A').toGroupoidStr where
  St := {s : F.St // F.base s ∈ A}
  base s := (⟨F.base s.1, s.2⟩ : A)
  obj s := (⟨F.obj s.1, h _ s.2⟩ : A')
  mor φ s t := morRestrict F h φ s t
  src_mor φ s t hs ht := by
    have e := congrArg Subtype.val hs
    have e' := congrArg Subtype.val ht
    exact Subtype.ext ((congrArg C'.toGroupoidStr.src (morRestrict_val F h e e')).trans (F.src_mor _ _ _ e e'))
  tgt_mor φ s t hs ht := by
    have e := congrArg Subtype.val hs
    have e' := congrArg Subtype.val ht
    exact Subtype.ext ((congrArg C'.toGroupoidStr.tgt (morRestrict_val F h e e')).trans (F.tgt_mor _ _ _ e e'))
  mor_comp φ ψ s t r hc hs ht hr := by
    have c := congrArg Subtype.val hc
    have e₁ := congrArg Subtype.val hs
    have e₂ := congrArg Subtype.val ht
    have e₃ := congrArg Subtype.val hr
    have hcoe := C.toGroupoidStr.fullSub_comp_coe A φ ψ c
    have hψ : (morRestrict F h ψ s t).1 = F.mor ψ.1 s.1 t.1 := morRestrict_val F h e₁ e₂
    have hφ : (morRestrict F h φ t r).1 = F.mor φ.1 t.1 r.1 := morRestrict_val F h (e₂.trans c.symm) e₃
    have hs' : F.base s.1 = C.toGroupoidStr.src ((C.toGroupoidStr.fullSub A).comp φ ψ).1 := by
      rw [hcoe, C.toGroupoidStr.src_comp _ _ c]; exact e₁
    have hr' : F.base r.1 = C.toGroupoidStr.tgt ((C.toGroupoidStr.fullSub A).comp φ ψ).1 := by
      rw [hcoe, C.toGroupoidStr.tgt_comp _ _ c]; exact e₃
    refine Subtype.ext ((morRestrict_val F h hs' hr').trans ?_)
    refine Eq.trans ?_ (C'.toGroupoidStr.fullSub_comp_coe A' _ _ ?_).symm
    · rw [hψ, hφ, hcoe]
      exact F.mor_comp _ _ _ _ _ c e₁ e₂ e₃
    · rw [hψ, hφ, F.src_mor _ _ _ (e₂.trans c.symm) e₃, F.tgt_mor _ _ _ e₁ e₂]
  mor_unit s := Subtype.ext ((morRestrict_val F h (C.toGroupoidStr.src_unit _).symm (C.toGroupoidStr.tgt_unit _).symm).trans
    (F.mor_unit s.1))

end Anafunctor

/-! ## 2. The uniformizers with values in `A` -/

variable (hA : IsOpen (C.toGroupoidStr.π '' A)) (hA' : IsOpen (C'.toGroupoidStr.π '' A')) (S : C.PolyfoldConstruction)
  (S' : C'.PolyfoldConstruction)

/-- **A uniformizer with values in `A`**, as a uniformizer of the full subcategory. -/
def SubGCT.unifOn (Ψ : S.Unif) (h : ∀ q, Ψ.1.obj q ∈ A) : (SubGCT.construction hA S).Unif :=
  ⟨SubGCT.corestrict hA Ψ.1 h, by
    obtain ⟨α, hα⟩ := Ψ.2
    obtain ⟨q, hq⟩ := S.isAt α Ψ.1 hα
    exact ⟨⟨α, hq ▸ h q⟩, hα⟩⟩

lemma SubGCT.unif_unifOn (Ψ : S.Unif) (h : ∀ q, Ψ.1.obj q ∈ A) :
    SubGCT.unif hA S (SubGCT.unifOn hA S Ψ h) = Ψ := rfl

/-! ## 3. The local lifts -/

namespace LocalLift

variable {S S' hA hA'} {F : Anafunctor.{u, v} C.toGroupoidStr C'.toGroupoidStr} {hF : ∀ s, F.base s ∈ A → F.obj s ∈ A'}
  {Ψ Ψ₁ Ψ₂ : S.Unif}

variable (hA hA' hF) in
/-- **The restriction of a local lift.** -/
def restrict (l : LocalLift F S' Ψ) (h : ∀ q, Ψ.1.obj q ∈ A) (h' : ∀ q, l.target.1.obj q ∈ A')
    (hs : ∀ q, F.base (l.s q) ∈ A) :
    LocalLift (F.restrict hF) (SubGCT.construction hA' S') (SubGCT.unifOn hA S Ψ h) where
  target := SubGCT.unifOn hA' S' l.target h'
  V := l.V
  isOpen := l.isOpen
  f := l.f
  smooth := l.smooth
  s q := ⟨l.s q, hs q⟩
  base_s q hq := Subtype.ext (l.base_s q hq)
  obj_s q hq := Subtype.ext (l.obj_s q hq)

/-- **The restrictions of continuous lifts are continuous.** -/
theorem IsContinuous.restrict {l₁ : LocalLift F S' Ψ₁} {l₂ : LocalLift F S' Ψ₂} (hc : l₁.IsContinuous l₂)
    (h₁ : ∀ q, Ψ₁.1.obj q ∈ A) (h₁' : ∀ q, l₁.target.1.obj q ∈ A') (hs₁ : ∀ q, F.base (l₁.s q) ∈ A)
    (h₂ : ∀ q, Ψ₂.1.obj q ∈ A) (h₂' : ∀ q, l₂.target.1.obj q ∈ A') (hs₂ : ∀ q, F.base (l₂.s q) ∈ A) :
    (l₁.restrict hA hA' hF h₁ h₁' hs₁).IsContinuous (l₂.restrict hA hA' hF h₂ h₂' hs₂) := by
  let e := SubGCT.trH hA S (SubGCT.unifOn hA S Ψ₁ h₁) (SubGCT.unifOn hA S Ψ₂ h₂)
  let e' := SubGCT.trH hA' S' (SubGCT.unifOn hA' S' l₁.target h₁') (SubGCT.unifOn hA' S' l₂.target h₂')
  refine e'.isInducing.continuous_iff.2 ?_
  have h3 : Continuous fun a : {a : (SubGCT.construction hA S).Tr (SubGCT.unifOn hA S Ψ₁ h₁) (SubGCT.unifOn hA S Ψ₂ h₂) //
      a.src ∈ l₁.V ∧ a.tgt ∈ l₂.V} => (⟨e a.1, a.2⟩ : {a : S.Tr Ψ₁ Ψ₂ // a.src ∈ l₁.V ∧ a.tgt ∈ l₂.V}) :=
    (e.continuous.comp continuous_subtype_val).subtype_mk _
  refine (hc.comp h3).congr fun a => ?_
  refine TransitionSet.ext rfl ?_ rfl
  have e₁ : F.base (l₁.s a.1.src) = C.toGroupoidStr.src (show C.toGroupoidStr.morOn A from a.1.mor).1 :=
    (l₁.base_s _ a.2.1).trans (congrArg Subtype.val a.1.src_mor).symm
  have e₂ : F.base (l₂.s a.1.tgt) = C.toGroupoidStr.tgt (show C.toGroupoidStr.morOn A from a.1.mor).1 :=
    (l₂.base_s _ a.2.2).trans (congrArg Subtype.val a.1.tgt_mor).symm
  exact (Anafunctor.morRestrict_val F hF (s := ⟨_, hs₁ _⟩) (t := ⟨_, hs₂ _⟩) e₁ e₂).symm

end LocalLift

end GWMemoir.General
