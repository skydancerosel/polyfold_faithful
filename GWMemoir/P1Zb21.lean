import GWMemoir.P1Zb18

/-!
# Orientations which correspond over an open part

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 6.6.16, 12.5.4 and 16.6.5.

Let `s`, `s'` be sc-Fredholm sections of strong bundles `Y → Z`, `Y' → Z'` over polyfolds and
`L : Z → Z'`, `L' : Y → Y'` maps which carry `s` to `s'`.

* `P1zbOrMatch o o' L L'`: near every object of the representative of `s` there is a local strong
  bundle isomorphism to the representative of `s'` which is `L` and `L'` on the classes, carries the
  section functors to each other, and carries `o'` to `o` at the smooth objects;
* `p1zb_via_of_res`: two orientations with the same reading over a chart are carried to each other
  by the composite of the two embeddings of the chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

universe u v u₁ v₁ u₂ v₂

/-! ## 1. Two embeddings of a chart -/

section Two

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}
  {X₁ : Type u₁} [TopologicalSpace X₁] [T2Space X₁] [ParacompactSpace X₁] {PX₁ : MPolyfold X₁}
  {Y₁ : Type v₁} [TopologicalSpace Y₁] [T2Space Y₁] [ParacompactSpace Y₁] {P₁ : Y₁ → X₁}
  [∀ x, AddCommGroup (P₁ ⁻¹' {x})] [∀ x, Module ℝ (P₁ ⁻¹' {x})] {B₁ : StrongBundle PX₁ P₁}
  {f₁ : X₁ → Y₁} {U₁ : Set X₁}
  {X₂ : Type u₂} [TopologicalSpace X₂] [T2Space X₂] [ParacompactSpace X₂] {PX₂ : MPolyfold X₂}
  {Y₂ : Type v₂} [TopologicalSpace Y₂] [T2Space Y₂] [ParacompactSpace Y₂] {P₂ : Y₂ → X₂}
  [∀ x, AddCommGroup (P₂ ⁻¹' {x})] [∀ x, Module ℝ (P₂ ⁻¹' {x})] {B₂ : StrongBundle PX₂ P₂}
  {f₂ : X₂ → Y₂} {U₂ : Set X₂}
  (Λ₁ : StrongBundle.LocalIso B B₁ univ U₁) (Λ₂ : StrongBundle.LocalIso B B₂ univ U₂)
  (hf : B.IsScFredholmSection f) (hf₁ : B₁.IsScFredholmSection f₁)
  (hf₂ : B₂.IsScFredholmSection f₂) (h₁ : EqOn f (Λ₁.Ψ ∘ f₁ ∘ Λ₁.ϕ) univ)
  (h₁' : EqOn f₁ (Λ₁.symm.Ψ ∘ f ∘ Λ₁.symm.ϕ) U₁)
  (h₂ : EqOn f (Λ₂.Ψ ∘ f₂ ∘ Λ₂.ϕ) univ) (hsec : B.HasScPlusSectionsThrough)
  (hsec₁ : B₁.HasScPlusSectionsThrough) (hsec₂ : B₂.HasScPlusSectionsThrough)

include h₁' h₂ in
/-- The composite carries the section to the section. -/
theorem p1zb_trans_eqOn : EqOn f₁ ((Λ₁.symm.trans Λ₂).Ψ ∘ f₂ ∘ (Λ₁.symm.trans Λ₂).ϕ)
    (U₁ ∩ Λ₁.symm.ϕ ⁻¹' univ) := fun y hy =>
  (h₁' hy.1).trans (congrArg Λ₁.symm.Ψ (h₂ (mem_univ (Λ₁.symm.ϕ y))))

/-- **Two orientations with the same reading over a chart are carried to each other** by the
composite of the two embeddings of the chart. -/
theorem p1zb_via_of_res {o₁ : ∀ x (hs : x ∈ PX₁.smoothSet), Orx f₁ hf₁ x hs}
    {o₂ : ∀ x (hs : x ∈ PX₂.smoothSet), Orx f₂ hf₂ x hs} {x : X} (hx : x ∈ PX.smoothSet)
    (h : p1zbRes Λ₁ hf hf₁ h₁ hsec hsec₁ o₁ x hx = p1zbRes Λ₂ hf hf₂ h₂ hsec hsec₂ o₂ x hx)
    {y : X₁} (hy : Λ₁.ϕ x = y) (hyU : y ∈ U₁ ∩ Λ₁.symm.ϕ ⁻¹' univ) (hys : y ∈ PX₁.smoothSet) :
    o₁ y hys = (Λ₁.symm.trans Λ₂).orxVia hf₁ hf₂ (p1zb_trans_eqOn Λ₁ Λ₂ h₁' h₂) hsec₁ hsec₂ hyU hys
      (o₂ _ (((Λ₁.symm.trans Λ₂).mem_smoothSet_iff hyU).1 hys)) := by
  subst hy
  have hg : Λ₁.symm.ϕ (Λ₁.ϕ x) = x := Λ₁.base.left_inv x (mem_univ x)
  have hx2 : (Λ₁.symm.trans Λ₂).ϕ (Λ₁.ϕ x) = Λ₂.ϕ x := congrArg Λ₂.ϕ hg
  have key := StrongBundle.LocalIso.orxViaAt_triangle (L := Λ₂) (L₂ := Λ₁.symm)
    (N := Λ₁.symm.trans Λ₂) hf₁ hf hf₂ h₂ h₁' (p1zb_trans_eqOn Λ₁ Λ₂ h₁' h₂) hsec₁ hsec hsec₂
    hyU.1 hyU hys hg (mem_univ x) rfl hx2
    ⟨univ, isOpen_univ, mem_univ _, fun _ _ => rfl, fun _ _ => rfl⟩
  have k2 : ∀ (z : X₂) (hz : (Λ₁.symm.trans Λ₂).ϕ (Λ₁.ϕ x) = z) (hzs : z ∈ PX₂.smoothSet),
      (Λ₁.symm.trans Λ₂).orxViaAt hf₁ hf₂ (p1zb_trans_eqOn Λ₁ Λ₂ h₁' h₂) hsec₁ hsec₂ hyU hys hz
        (o₂ z hzs) = (Λ₁.symm.trans Λ₂).orxVia hf₁ hf₂ (p1zb_trans_eqOn Λ₁ Λ₂ h₁' h₂) hsec₁ hsec₂
          hyU hys (o₂ _ (((Λ₁.symm.trans Λ₂).mem_smoothSet_iff hyU).1 hys)) := by
    rintro _ rfl hzs
    rfl
  rw [← k2 (Λ₂.ϕ x) hx2 ((Λ₂.mem_smoothSet_iff (mem_univ x)).1 hx)]
  have k3 := congrArg (fun e => e (o₂ (Λ₂.ϕ x) ((Λ₂.mem_smoothSet_iff (mem_univ x)).1 hx))) key
  refine Eq.trans ?_ k3
  rw [Equiv.trans_apply]
  have k4 := StrongBundle.LocalIso.orxViaAt_symm (L := Λ₁) hf hf₁ h₁ h₁' hsec hsec₁ (mem_univ x) hx
    rfl hg
  have k5 : o₁ (Λ₁.ϕ x) hys = Λ₁.symm.orxViaAt hf₁ hf h₁' hsec₁ hsec hyU.1 hys hg
      (p1zbRes Λ₁ hf hf₁ h₁ hsec hsec₁ o₁ x hx) := by
    refine Eq.trans ?_ (congrArg (fun e => e (p1zbRes Λ₁ hf hf₁ h₁ hsec hsec₁ o₁ x hx)) k4).symm
    exact ((Equiv.symm_apply_eq _).2 rfl).symm
  rw [k5, h]
  rfl

end Two

/-! ## 2. Orientations of two sections of polyfold bundles -/

section Match

variable {Y Z Y' Z' : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace Y']
  [TopologicalSpace Z'] {p : Y → Z} {p' : Y' → Z'} {c : StrongPolyfoldBundle p}
  {c' : StrongPolyfoldBundle p'} {s : FredholmSection c} {s' : FredholmSection c'}

/-- **The orientation `o` of `s` is that of `s'` along `L : Z → Z'`, `L' : Y → Y'`.**  Through every
object `x` of the representative `(W, F)` of `s` there is a local strong bundle isomorphism
`Λ` from an open neighbourhood `U` of `x` to an open part of the representative `(W', F')` of `s'`
which is `L` on the classes of objects and `L'` on the classes of vectors, with `Λ_* F = F'`, and
`o_x` is `o'_{Λ(x)}` carried by `Λ` if `x` is smooth.  In particular `L` and `L'` are, near every
point, given by a local strong bundle isomorphism of the representatives. -/
def P1zbOrMatch (o : OrientationRep s) (o' : OrientationRep s') (L : Z → Z') (L' : Y → Y') :
    Prop :=
  ∀ x : o.a.S.A.Obj, ∃ (U : Set o.a.S.A.Obj) (U' : Set o'.a.S.A.Obj)
    (Λ : StrongBundle.LocalIso o.a.S.A.B o'.a.S.A.B U U') (hx : x ∈ U)
    (hf : EqOn o.a.F (Λ.Ψ ∘ o'.a.F ∘ Λ.ϕ) U),
    (∀ y ∈ U, o'.a.S.γ (o'.a.S.A.X.π (Λ.ϕ y)) = L (o.a.S.γ (o.a.S.A.X.π y))) ∧
    (∀ w, o.a.S.A.P w ∈ U →
      o'.a.S.Γ (o'.a.S.A.E.toEpGroupoid.π (Λ.Φ w)) = L' (o.a.S.Γ (o.a.S.A.E.toEpGroupoid.π w))) ∧
    haveI := paracompactSpace_rn_prod o.a.S.A.X.PObj
    haveI := paracompactSpace_rn_pullback o.a.S.A.B
    haveI := paracompactSpace_rn_prod o'.a.S.A.X.PObj
    haveI := paracompactSpace_rn_pullback o'.a.S.A.B
    ∀ hs : x ∈ o.a.S.A.X.PObj.smoothSet, o.o x hs = Λ.orxVia o.hF.2 o'.hF.2 hf o.hsec o'.hsec hx hs
      (o'.o (Λ.ϕ x) ((Λ.mem_smoothSet_iff hx).1 hs))

end Match

end GWMemoir
