import GWMemoir.P1CornerAutDom
import GWMemoir.P1CornerObjMap

/-!
# Proposition 3.12 at the corner charts: automorphisms and isomorphisms of the objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69)
and Definition 3.9 (p. 70), for the corner charts of `M̄₀,₃(ℙ¹, 1)` on the chain `chain3` and
the object map `p1CObj hR hβ q` of `GWMemoir.P1CornerObjMap`.  With the stabilization points
`σ₁, σ₂` marked, an isomorphism of two objects is an isomorphism of their domains; domains of
different types are not isomorphic (`GWMemoir.P1CornerDomIso`), and an isomorphism between two
domains of one type forces equal gluing parameters and is the identity
(`GWMemoir.P1CornerAutDom`).  The maps then agree, so the two objects are equal.

## Main results

* `p1ca_sm_ext`: stable maps with equal domains and equal maps are equal;
* `p1ca00_obj`, `p1ca10_obj`, `p1ca01_obj`, `p1ca11_obj`: the statements for each type;
* **`p1c_aut`**: every automorphism of `p1CObj hR hβ q` is the identity;
* **`p1c_iso_param`**: an isomorphism `p1CObj hR hβ q ≅ p1CObj hR hβ q'` gives equal gluing
  parameters `(a₁, a₂)` and equal objects; **`p1c_iso_id`**: it is the identity of the domain;
* **`p1c_iso_eq`**: there is at most one isomorphism between two objects.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. Equal domains and equal maps -/

section Ext

variable {m k : ℕ} {d : ℝ}

/-- **Stable maps with equal domains and equal maps are equal.** -/
theorem p1ca_sm_ext {α β : StableMap omS2 m k d} (hd : α.dom = β.dom) (hu : HEq α.u β.u) :
    α = β := by
  cases α
  cases β
  cases hd
  cases hu
  rfl

/-- **If `α = β` and every automorphism of `α` is the identity, there is at most one
isomorphism `α → β`.** -/
theorem p1ca_iso_eq_of {α β : StableMap omS2 m k d} (e : α = β)
    (haut : ∀ g : α.Iso α, g = StableMap.Iso.refl α) (f g : α.Iso β) : f = g := by
  subst e
  rw [haut f, haut g]

/-- **If `α = β` and every automorphism of `α` is the identity, every isomorphism `α → β` is the
identity of the domain.** -/
theorem p1ca_iso_heq_of {α β : StableMap omS2 m k d} (e : α = β)
    (haut : ∀ g : α.Iso α, g = StableMap.Iso.refl α) (f : α.Iso β) (z : α.dom.S) :
    HEq (f.φ.φ z) z := by
  subst e
  rw [haut f]
  rfl

end Ext

/-! ## 2. The objects of each type -/

/-- **Type `00`**: an isomorphism of objects on the chain is the identity, so the maps agree. -/
theorem p1ca00_obj {d : ℝ} {u u' : chain3.X.S → S2} {hr : NTOCReg (T := chain3) d u}
    {har : P1coArea00 u} {hr' : NTOCReg (T := chain3) d u'} {har' : P1coArea00 u'}
    (f : (p1CObj00 d u hr har).Iso (p1CObj00 d u' hr' har')) : u = u' :=
  funext fun x => ((congrArg u' (p1ca00_iso_id f.φ x)).symm.trans (f.comm x)).symm

section Glued

variable {C : NTChart chain3 ntCentre3} {η η' : Section E2 chain3.X} (h : P1CornerAdm C η)
  (h' : P1CornerAdm C η') {β : ℝ → ℝ} (hβ : IsCutoff β) (κ : p1Conf3)

/-- **Type `10`**: an isomorphism of objects forces `a₁ = a₁'` and equal objects. -/
theorem p1ca10_obj {a₁ a₁' : ℂ} {ha0 : a₁ ≠ 0} {ha : ‖a₁‖ < 1 / 2} {ha0' : a₁' ≠ 0}
    {ha' : ‖a₁'‖ < 1 / 2} (f : (p1CObj10 h hβ κ ha0 ha).Iso (p1CObj10 h' hβ κ ha0' ha')) :
    a₁ = a₁' ∧ p1CObj10 h hβ κ ha0 ha = p1CObj10 h' hβ κ ha0' ha' := by
  obtain ⟨rfl, hid⟩ := p1ca10_iso_id (h0 := ha0) (h := ha) (h0' := ha0') (h' := ha') f.φ
  refine ⟨rfl, p1ca_sm_ext rfl (heq_of_eq (funext fun x => ?_))⟩
  have e : p1CMap10 C.L κ β a₁ η' (f.φ.φ x) = p1CMap10 C.L κ β a₁ η x := f.comm x
  have e2 : p1CMap10 C.L κ β a₁ η' (f.φ.φ x) = p1CMap10 C.L κ β a₁ η' x :=
    congrArg (p1CMap10 C.L κ β a₁ η') (hid x)
  exact e.symm.trans e2

/-- **Type `01`**: an isomorphism of objects forces `a₂ = a₂'` and equal objects. -/
theorem p1ca01_obj {a₂ a₂' : ℂ} {ha0 : a₂ ≠ 0} {ha : ‖a₂‖ < 1 / 2} {ha0' : a₂' ≠ 0}
    {ha' : ‖a₂'‖ < 1 / 2} (f : (p1CObj01 h hβ κ ha0 ha).Iso (p1CObj01 h' hβ κ ha0' ha')) :
    a₂ = a₂' ∧ p1CObj01 h hβ κ ha0 ha = p1CObj01 h' hβ κ ha0' ha' := by
  obtain ⟨rfl, hid⟩ := p1ca01_iso_id (h0 := ha0) (h := ha) (h0' := ha0') (h' := ha') f.φ
  refine ⟨rfl, p1ca_sm_ext rfl (heq_of_eq (funext fun x => ?_))⟩
  have e : p1CMap01 C.L κ β a₂ η' (f.φ.φ x) = p1CMap01 C.L κ β a₂ η x := f.comm x
  have e2 : p1CMap01 C.L κ β a₂ η' (f.φ.φ x) = p1CMap01 C.L κ β a₂ η' x :=
    congrArg (p1CMap01 C.L κ β a₂ η') (hid x)
  exact e.symm.trans e2

/-- **Type `11`**: an isomorphism of objects forces `a₁ = a₁'`, `a₂ = a₂'` and equal
objects. -/
theorem p1ca11_obj {a₁ a₂ a₁' a₂' : ℂ} {ha0₁ : a₁ ≠ 0} {ha₁ : ‖a₁‖ < 1 / 2} {ha0₂ : a₂ ≠ 0}
    {ha₂ : ‖a₂‖ < 1 / 2} {ka0₁ : a₁' ≠ 0} {ka₁ : ‖a₁'‖ < 1 / 2} {ka0₂ : a₂' ≠ 0}
    {ka₂ : ‖a₂'‖ < 1 / 2}
    (f : (p1CObj11 h hβ κ ha0₁ ha₁ ha0₂ ha₂).Iso (p1CObj11 h' hβ κ ka0₁ ka₁ ka0₂ ka₂)) :
    a₁ = a₁' ∧ a₂ = a₂' ∧
      p1CObj11 h hβ κ ha0₁ ha₁ ha0₂ ha₂ = p1CObj11 h' hβ κ ka0₁ ka₁ ka0₂ ka₂ := by
  obtain ⟨rfl, rfl, hid⟩ := p1ca11_iso_id (h01 := ha0₁) (h1 := ha₁) (h02 := ha0₂) (h2 := ha₂)
    (k01 := ka0₁) (k1 := ka₁) (k02 := ka0₂) (k2 := ka₂) f.φ
  refine ⟨rfl, rfl, p1ca_sm_ext ((p1CObj11_dom h hβ κ ha0₁ ha₁ ha0₂ ha₂).trans
    (p1CObj11_dom h' hβ κ ka0₁ ka₁ ka0₂ ka₂).symm) (heq_of_eq (funext fun x => ?_))⟩
  have e : p1CMap11 C.L κ β a₁ a₂ η' (f.φ.φ x) = p1CMap11 C.L κ β a₁ a₂ η x := f.comm x
  have e2 : p1CMap11 C.L κ β a₁ a₂ η' (f.φ.φ x) = p1CMap11 C.L κ β a₁ a₂ η' x :=
    congrArg (p1CMap11 C.L κ β a₁ a₂ η') (hid x)
  exact e.symm.trans e2

end Glued

/-! ## 3. The object map -/

section Map

variable {C : NTChart chain3 ntCentre3} {κ : p1Conf3} {r : ℝ} (hR : P1coRad C κ r)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **Every automorphism of an object of the corner chart is the identity** (Proposition 3.12:
the isotropy of the chart is trivial). -/
theorem p1c_aut (q : p1coO C r) (g : (p1CObj hR hβ q).Iso (p1CObj hR hβ q)) :
    g = StableMap.Iso.refl _ := by
  by_cases h₁ : q.1.1.1 = 0 <;> by_cases h₂ : q.1.1.2 = 0
  · revert g
    rw [p1CObj_of_00 hR hβ q h₁ h₂]
    intro g
    exact StableMap.Iso.ext fun z => p1ca00_iso_id g.φ z
  · revert g
    rw [p1CObj_of_01 hR hβ q h₁ h₂]
    intro g
    exact StableMap.Iso.ext fun z => (p1ca01_iso_id (h0 := h₂) (h := p1co_half₂ q) (h0' := h₂)
      (h' := p1co_half₂ q) g.φ).2 z
  · revert g
    rw [p1CObj_of_10 hR hβ q h₁ h₂]
    intro g
    exact StableMap.Iso.ext fun z => (p1ca10_iso_id (h0 := h₁) (h := p1co_half₁ q) (h0' := h₁)
      (h' := p1co_half₁ q) g.φ).2 z
  · revert g
    rw [p1CObj_of_11 hR hβ q h₁ h₂]
    intro g
    exact StableMap.Iso.ext fun z => (p1ca11_iso_id (h01 := h₁) (h1 := p1co_half₁ q)
      (h02 := h₂) (h2 := p1co_half₂ q) (k01 := h₁) (k1 := p1co_half₁ q) (k02 := h₂)
      (k2 := p1co_half₂ q) g.φ).2.2 z

/-- **Proposition 3.12 at the corner charts, injectivity**: an isomorphism
`p1CObj hR hβ q ≅ p1CObj hR hβ q'` forces equal gluing parameters `(a₁, a₂)` and equal
objects. -/
theorem p1c_iso_param (q q' : p1coO C r) (f : (p1CObj hR hβ q).Iso (p1CObj hR hβ q')) :
    q.1.1 = q'.1.1 ∧ p1CObj hR hβ q = p1CObj hR hβ q' := by
  by_cases h₁ : q.1.1.1 = 0 <;> by_cases h₂ : q.1.1.2 = 0 <;>
    by_cases h₁' : q'.1.1.1 = 0 <;> by_cases h₂' : q'.1.1.2 = 0
  -- `00 → ·`
  · revert f
    rw [p1CObj_of_00 hR hβ q h₁ h₂, p1CObj_of_00 hR hβ q' h₁' h₂']
    intro f
    exact ⟨Prod.ext (h₁.trans h₁'.symm) (h₂.trans h₂'.symm),
      p1CObj00_congr _ _ _ _ (p1ca00_obj f) _ _⟩
  · revert f
    rw [p1CObj_of_00 hR hβ q h₁ h₂, p1CObj_of_01 hR hβ q' h₁' h₂']
    intro f
    exact (p1cd_not_iso_00_01 (hc := p1cdPar_c h₂' (p1co_half₂ q')) f.φ).elim
  · revert f
    rw [p1CObj_of_00 hR hβ q h₁ h₂, p1CObj_of_10 hR hβ q' h₁' h₂']
    intro f
    exact (p1cd_not_iso_00_10 (hc := p1cdPar_c h₁' (p1co_half₁ q')) f.φ).elim
  · revert f
    rw [p1CObj_of_00 hR hβ q h₁ h₂, p1CObj_of_11 hR hβ q' h₁' h₂']
    intro f
    exact (p1cd_not_iso_00_11 (h₁ := p1cdPar_c h₁' (p1co_half₁ q'))
      (h₂ := p1cdPar_c h₂' (p1co_half₂ q')) f.φ).elim
  -- `01 → ·`
  · revert f
    rw [p1CObj_of_01 hR hβ q h₁ h₂, p1CObj_of_00 hR hβ q' h₁' h₂']
    intro f
    exact (p1cd_not_iso_00_01 (hc := p1cdPar_c h₂ (p1co_half₂ q)) f.symm.φ).elim
  · revert f
    rw [p1CObj_of_01 hR hβ q h₁ h₂, p1CObj_of_01 hR hβ q' h₁' h₂']
    intro f
    obtain ⟨ha, he⟩ := p1ca01_obj _ _ hβ κ f
    exact ⟨Prod.ext (h₁.trans h₁'.symm) ha, he⟩
  · revert f
    rw [p1CObj_of_01 hR hβ q h₁ h₂, p1CObj_of_10 hR hβ q' h₁' h₂']
    intro f
    exact (p1cd_not_iso_10_01 (hc := p1cdPar_c h₁' (p1co_half₁ q'))
      (hc' := p1cdPar_c h₂ (p1co_half₂ q)) f.symm.φ).elim
  · revert f
    rw [p1CObj_of_01 hR hβ q h₁ h₂, p1CObj_of_11 hR hβ q' h₁' h₂']
    intro f
    exact (p1cd_not_iso_01_11 (hc := p1cdPar_c h₂ (p1co_half₂ q))
      (h₁ := p1cdPar_c h₁' (p1co_half₁ q')) (h₂ := p1cdPar_c h₂' (p1co_half₂ q')) f.φ).elim
  -- `10 → ·`
  · revert f
    rw [p1CObj_of_10 hR hβ q h₁ h₂, p1CObj_of_00 hR hβ q' h₁' h₂']
    intro f
    exact (p1cd_not_iso_00_10 (hc := p1cdPar_c h₁ (p1co_half₁ q)) f.symm.φ).elim
  · revert f
    rw [p1CObj_of_10 hR hβ q h₁ h₂, p1CObj_of_01 hR hβ q' h₁' h₂']
    intro f
    exact (p1cd_not_iso_10_01 (hc := p1cdPar_c h₁ (p1co_half₁ q))
      (hc' := p1cdPar_c h₂' (p1co_half₂ q')) f.φ).elim
  · revert f
    rw [p1CObj_of_10 hR hβ q h₁ h₂, p1CObj_of_10 hR hβ q' h₁' h₂']
    intro f
    obtain ⟨ha, he⟩ := p1ca10_obj _ _ hβ κ f
    exact ⟨Prod.ext ha (h₂.trans h₂'.symm), he⟩
  · revert f
    rw [p1CObj_of_10 hR hβ q h₁ h₂, p1CObj_of_11 hR hβ q' h₁' h₂']
    intro f
    exact (p1cd_not_iso_10_11 (hc := p1cdPar_c h₁ (p1co_half₁ q))
      (h₁ := p1cdPar_c h₁' (p1co_half₁ q')) (h₂ := p1cdPar_c h₂' (p1co_half₂ q')) f.φ).elim
  -- `11 → ·`
  · revert f
    rw [p1CObj_of_11 hR hβ q h₁ h₂, p1CObj_of_00 hR hβ q' h₁' h₂']
    intro f
    exact (p1cd_not_iso_00_11 (h₁ := p1cdPar_c h₁ (p1co_half₁ q))
      (h₂ := p1cdPar_c h₂ (p1co_half₂ q)) f.symm.φ).elim
  · revert f
    rw [p1CObj_of_11 hR hβ q h₁ h₂, p1CObj_of_01 hR hβ q' h₁' h₂']
    intro f
    exact (p1cd_not_iso_01_11 (hc := p1cdPar_c h₂' (p1co_half₂ q'))
      (h₁ := p1cdPar_c h₁ (p1co_half₁ q)) (h₂ := p1cdPar_c h₂ (p1co_half₂ q)) f.symm.φ).elim
  · revert f
    rw [p1CObj_of_11 hR hβ q h₁ h₂, p1CObj_of_10 hR hβ q' h₁' h₂']
    intro f
    exact (p1cd_not_iso_10_11 (hc := p1cdPar_c h₁' (p1co_half₁ q'))
      (h₁ := p1cdPar_c h₁ (p1co_half₁ q)) (h₂ := p1cdPar_c h₂ (p1co_half₂ q)) f.symm.φ).elim
  · revert f
    rw [p1CObj_of_11 hR hβ q h₁ h₂, p1CObj_of_11 hR hβ q' h₁' h₂']
    intro f
    obtain ⟨ha₁, ha₂, he⟩ := p1ca11_obj _ _ hβ κ f
    exact ⟨Prod.ext ha₁ ha₂, he⟩

/-- **There is at most one isomorphism between two objects of the corner chart.** -/
theorem p1c_iso_eq (q q' : p1coO C r) (f g : (p1CObj hR hβ q).Iso (p1CObj hR hβ q')) :
    f = g :=
  p1ca_iso_eq_of (p1c_iso_param hR hβ q q' f).2 (p1c_aut hR hβ q) f g

/-- **An isomorphism of objects of the corner chart is the identity of the domain.** -/
theorem p1c_iso_id (q q' : p1coO C r) (f : (p1CObj hR hβ q).Iso (p1CObj hR hβ q'))
    (z : (p1CObj hR hβ q).dom.S) : HEq (f.φ.φ z) z :=
  p1ca_iso_heq_of (p1c_iso_param hR hβ q q' f).2 (p1c_aut hR hβ q) f z

/-- **Isomorphic objects of the corner chart have equal maps.** -/
theorem p1c_iso_u (q q' : p1coO C r) (f : (p1CObj hR hβ q).Iso (p1CObj hR hβ q')) :
    HEq (p1CObj hR hβ q).u (p1CObj hR hβ q').u := by
  rw [(p1c_iso_param hR hβ q q' f).2]

end Map

end GWMemoir
