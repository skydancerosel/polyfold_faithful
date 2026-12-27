import SFT.Lift.LocalSystem

/-!
# Isomorphisms of functors to sets and the categories of elements

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (2021), Definitions 17.1.1 and 17.1.6. Let `D`, `D'` be functors from a groupoidal category `C` to sets and `e : D → D'` a natural isomorphism.

* `FiberIso`: natural isomorphisms. `FiberIso.functor`: the functor `(α, d) ↦ (α, e d)` from `∫D` to `∫D'`; it is bijective on the objects and on the morphisms, and it is a functor over `C`.
* `SystemIso L L' e`: for two local systems along the uniformizers of a polyfold structure, equivariant bijections `σ : Sh Ψ → Sh' Ψ` with `T'_x (σ d) = e (T_x d)`.
* **`SystemIso.isHomeomorph`**: in this case the functor induces a homeomorphism `|∫D| → |∫D'|`. **`SystemIso.functor_pt`**: it carries the uniformizer `Ψ_d : x ↦ (Ψ(x), T_x d)` of `∫D` to the uniformizer
  `Ψ_{σ d}` of `∫D'`, with the same M-polyfold, and `σ` preserves the stabilizers. So the uniformizer constructions of `∫D` and of `∫D'` correspond.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology TopologicalSpace
open Polyfold

noncomputable section

universe u

namespace SFT

section Functor

variable {C : GroupoidalCategory.{u}}

/-- **A natural isomorphism** of functors to sets. -/
structure FiberIso (D D' : FiberFunctor C) where
  /-- The bijections `D(α) → D'(α)`. -/
  e : ∀ α, D.V α ≃ D'.V α
  /-- They commute with the maps `D(φ)`, `D'(φ)`. -/
  nat : ∀ (φ : C.Mor) (d : D.V (C.toGroupoidStr.src φ)), e _ (D.map φ d) = D'.map φ (e _ d)

namespace FiberIso

variable {D D' : FiberFunctor C} (i : FiberIso D D')

/-- `(α, d) ↦ (α, e d)`. -/
def objMap (x : D.EObj) : D'.EObj := D'.objMk x.1 (i.e x.1 x.2)

theorem objMap_mk {α : C.Obj} (d : D.V α) : i.objMap (D.objMk α d) = D'.objMk α (i.e α d) := rfl

theorem objMap_act (φ : C.Mor) (x : D.EObj) (h : D.base x = C.toGroupoidStr.src φ) : i.objMap (D.act φ x h) = D'.act φ (i.objMap x) h := by
  obtain ⟨a, d⟩ := x
  obtain rfl : a = C.toGroupoidStr.src φ := h
  exact congrArg (D'.objMk _) (i.nat φ d)

theorem bijective_objMap : Bijective i.objMap := by
  refine ⟨?_, fun y => ⟨D.objMk y.1 ((i.e y.1).symm y.2), Sigma.ext rfl (heq_of_eq ((i.e y.1).apply_symm_apply y.2))⟩⟩
  rintro ⟨a, d⟩ ⟨a', d'⟩ h
  obtain rfl : a = a' := congrArg D'.base h
  exact congrArg (D.objMk a) ((i.e a).injective (FiberFunctor.mk_injective h))

/-- **The functor `∫D → ∫D'`**, `(α, d) ↦ (α, e d)`, `(φ, d) ↦ (φ, e d)`. -/
def functor : GroupoidFunctor D.groupoid D'.groupoid where
  obj := i.objMap
  mor a := ⟨(a.φ, i.objMap a.e), a.2⟩
  src_mor _ := rfl
  tgt_mor a := (i.objMap_act a.φ a.e a.2).symm
  mor_comp a b h := by
    have h' : D'.groupoid.src ⟨(a.φ, i.objMap a.e), a.2⟩ = D'.groupoid.tgt ⟨(b.φ, i.objMap b.e), b.2⟩ := (congrArg i.objMap h).trans (i.objMap_act b.φ b.e b.2)
    exact FiberFunctor.EMor.ext ((FiberFunctor.groupoid_comp_of h).1.trans (FiberFunctor.groupoid_comp_of h').1.symm)
      ((congrArg i.objMap (FiberFunctor.groupoid_comp_of h).2).trans (FiberFunctor.groupoid_comp_of h').2.symm)
  mor_unit _ := rfl

theorem bijective_obj : Bijective i.functor.obj := i.bijective_objMap

theorem bijective_mor : Bijective i.functor.mor := by
  refine ⟨fun a b h => FiberFunctor.EMor.ext (congrArg (fun q => q.φ) h) (i.bijective_objMap.1 (congrArg (fun q => q.e) h)), fun b => ?_⟩
  obtain ⟨x, hx⟩ := i.bijective_objMap.2 b.e
  exact ⟨⟨(b.φ, x), (congrArg D'.base hx).trans b.2⟩, FiberFunctor.EMor.ext rfl hx⟩

/-- The functor is a functor over `C`. -/
theorem proj_functor (x : D.EObj) : D'.proj.obj (i.functor.obj x) = D.proj.obj x := rfl

theorem bijective_orbitMap : Bijective i.functor.orbitMap := by
  constructor
  · intro z z' h
    induction z using Quotient.inductionOn with | h x => ?_
    induction z' using Quotient.inductionOn with | h x' => ?_
    obtain ⟨φ, h1, h2⟩ := FiberFunctor.isomorphic_iff.1 (D'.groupoid.π_eq_π_iff.1 h)
    exact D.groupoid.π_eq_π_iff.2 (FiberFunctor.isomorphic_iff.2 ⟨φ, h1, i.bijective_objMap.1 ((i.objMap_act φ x h1).trans h2)⟩)
  · intro z
    induction z using Quotient.inductionOn with | h y => ?_
    obtain ⟨x, rfl⟩ := i.bijective_objMap.2 y
    exact ⟨D.groupoid.π x, rfl⟩

end FiberIso

end Functor

variable {C : GCT.{u}} {S : C.PolyfoldConstruction} {D D' : FiberFunctor C.toGroupoidalCategory}

/-- **An isomorphism of local systems** over a natural isomorphism `e : D → D'`: equivariant bijections `σ : Sh Ψ → Sh' Ψ` with `T'_x (σ d) = e (T_x d)`. -/
structure SystemIso (L : LocalSystem S D) (L' : LocalSystem S D') (i : FiberIso D D') where
  /-- The bijections of the models of the fibres. -/
  σ : ∀ Ψ : S.Unif, L.Sh Ψ ≃ L'.Sh Ψ
  /-- They commute with the action of the group of `Ψ`. -/
  equivariant : ∀ (Ψ : S.Unif) (g : Ψ.1.G) (d : L.Sh Ψ), σ Ψ (g • d) = g • σ Ψ d
  /-- `T'_x (σ d) = e (T_x d)`. -/
  compat : ∀ (Ψ : S.Unif) (x : Ψ.1.O) (d : L.Sh Ψ), L'.T Ψ x (σ Ψ d) = i.e _ (L.T Ψ x d)

namespace SystemIso

variable {L : LocalSystem S D} {L' : LocalSystem S D'} {i : FiberIso D D'} (j : SystemIso L L' i)

/-- **The functor carries `Ψ_d` to `Ψ_{σ d}`.** -/
theorem functor_pt (Ψ : S.Unif) (d : L.Sh Ψ) (x : Ψ.1.O) : i.functor.obj (L.pt Ψ d x) = L'.pt Ψ (j.σ Ψ d) x := congrArg (D'.objMk _) (j.compat Ψ x d).symm

/-- The bijection `σ` preserves the stabilizers. -/
theorem stabilizer_eq (Ψ : S.Unif) (d : L.Sh Ψ) : MulAction.stabilizer Ψ.1.G (j.σ Ψ d) = MulAction.stabilizer Ψ.1.G d := by
  ext g
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← j.equivariant]
  exact (j.σ Ψ).injective.eq_iff

theorem orbitMap_q (Ψ : S.Unif) (d : L.Sh Ψ) (x : Ψ.1.O) : i.functor.orbitMap (L.q Ψ d x) = L'.q Ψ (j.σ Ψ d) x := congrArg D'.groupoid.π (j.functor_pt Ψ d x)

include j in
/-- **The functor induces a homeomorphism `|∫D| → |∫D'|`.** -/
theorem isHomeomorph : @IsHomeomorph _ _ L.topE L'.topE i.functor.orbitMap := by
  let _ := L.topE
  let _ := L'.topE
  have h1 : ∀ W, IsOpen (i.functor.orbitMap ⁻¹' W) ↔ IsOpen W := fun W => by
    refine L.isOpen_topE_iff.trans (Iff.trans ?_ L'.isOpen_topE_iff.symm)
    have h2 : ∀ Ψ d, L.q Ψ d ⁻¹' (i.functor.orbitMap ⁻¹' W) = L'.q Ψ (j.σ Ψ d) ⁻¹' W := fun Ψ d => by
      ext x
      simp only [mem_preimage, j.orbitMap_q]
    refine ⟨fun h Ψ d => ?_, fun h Ψ d => ?_⟩
    · obtain ⟨d, rfl⟩ := (j.σ Ψ).surjective d
      exact h2 Ψ d ▸ h Ψ d
    · rw [h2]; exact h Ψ _
  refine ⟨⟨fun W hW => (h1 W).2 hW⟩, fun W hW => ?_, i.bijective_orbitMap⟩
  rw [← h1, preimage_image_eq W i.bijective_orbitMap.1]
  exact hW

end SystemIso

end SFT
