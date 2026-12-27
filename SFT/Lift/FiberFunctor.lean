import Polyfold.Chapter17.ProperCoveringPolyfold
import Polyfold.Chapter17.VectorBundleGCT

/-!
# The category of elements of a functor with finite values

A groupoidal category `C` (Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, 2021, Definition 17.1.1) and a functor `D` from `C` to finite sets: for every object `α` a set `D(α)`, for every
morphism `φ : α → α'` a bijection `D(φ) : D(α) → D(α')`. In the application (Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, the groupoid `S̃` at the end of Part 1)
`C` is the category of stable buildings and `D(α)` the set of the decorations of `α`: numberings of the punctures and of the marked points, and asymptotic markers.

* `FiberFunctor C`: the functor, with the laws stated on the pairs `(α, d)`, as for the functors to Banach spaces of Section 17.7 (`GroupoidalCategory.BanachFunctor`).
* **`FiberFunctor.elements`**: the groupoidal category `∫D` of the pairs `(α, d)`, `d ∈ D(α)`, with the morphisms `(φ, d) : (α, d) → (α', D(φ) d)`.
* **`FiberFunctor.proj`**: the functor `∫D → C`, `(α, d) ↦ α`, with `finite_fiber`, `surjective_obj` and **`bijective_fibredMor`**: the algebraic part of a proper covering functor (Definition 17.8.1 (2), (4)).
* `isomorphic_iff`, `isomorphic_mk_iff`: the isomorphism classes of `∫D` over the class of `α` are the orbits of the automorphisms of `α` on `D(α)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology
open Polyfold

noncomputable section

universe u

namespace SFT

/-- **A functor `D` from a groupoidal category to sets**: sets `D(α) = V α` and bijections `D(φ) : V (s φ) → V (t φ)` with `D(1_α) = 1` and `D(φ ∘ ψ) = D(φ) ∘ D(ψ)`, stated on the pairs `(α, d)`. -/
structure FiberFunctor (C : GroupoidalCategory.{u}) : Type (u + 1) where
  /-- The set `D(α)`. -/
  V : C.Obj → Type u
  /-- The bijection `D(φ)`. -/
  map : ∀ φ : C.Mor, V (C.toGroupoidStr.src φ) ≃ V (C.toGroupoidStr.tgt φ)
  /-- `D(1_α) = 1`. -/
  act_unit : ∀ (e : Σ a, V a) (h : e.1 = C.toGroupoidStr.src (C.toGroupoidStr.unit e.1)),
    GroupoidalCategory.sigmaAct C.toGroupoidStr.src C.toGroupoidStr.tgt (fun φ => map φ) (C.toGroupoidStr.unit e.1) e h = e
  /-- `D(φ ∘ ψ) = D(φ) ∘ D(ψ)`. -/
  act_comp : ∀ (φ ψ : C.Mor) (hφψ : C.toGroupoidStr.src φ = C.toGroupoidStr.tgt ψ) (e : Σ a, V a) (h : e.1 = C.toGroupoidStr.src ψ),
    GroupoidalCategory.sigmaAct C.toGroupoidStr.src C.toGroupoidStr.tgt (fun φ => map φ) (C.toGroupoidStr.comp φ ψ) e (h.trans (C.toGroupoidStr.src_comp φ ψ hφψ).symm) =
      GroupoidalCategory.sigmaAct C.toGroupoidStr.src C.toGroupoidStr.tgt (fun φ => map φ) φ
        (GroupoidalCategory.sigmaAct C.toGroupoidStr.src C.toGroupoidStr.tgt (fun φ => map φ) ψ e h) hφψ.symm

namespace FiberFunctor

variable {C : GroupoidalCategory.{u}} (D : FiberFunctor C)

/-- The objects `(α, d)`, `d ∈ D(α)`, of `∫D`. -/
def EObj : Type u := Σ α, D.V α

/-- The object `(α, d)`. -/
abbrev objMk (α : C.Obj) (d : D.V α) : D.EObj := ⟨α, d⟩

/-- `(α, d) ↦ α`. -/
abbrev base (e : D.EObj) : C.Obj := Sigma.fst e

/-- The morphisms `(φ, e)` of `∫D`, `e` over `s φ`. -/
abbrev EMor : Type u := {p : C.Mor × D.EObj // D.base p.2 = C.toGroupoidStr.src p.1}

variable {D}

/-- The morphism `φ` of `(φ, e)`. -/
abbrev EMor.φ (a : D.EMor) : C.Mor := a.1.1

/-- The source `e` of `(φ, e)`. -/
abbrev EMor.e (a : D.EMor) : D.EObj := a.1.2

@[ext] theorem EMor.ext {a b : D.EMor} (h₁ : a.φ = b.φ) (h₂ : a.e = b.e) : a = b := Subtype.ext (Prod.ext h₁ h₂)

variable (D)

/-- `(t φ, D(φ) e)`. -/
def act (φ : C.Mor) (e : D.EObj) (h : D.base e = C.toGroupoidStr.src φ) : D.EObj :=
  GroupoidalCategory.sigmaAct C.toGroupoidStr.src C.toGroupoidStr.tgt (fun φ => D.map φ) φ e h

variable {D}

@[simp] theorem base_act (φ : C.Mor) (e : D.EObj) (h : D.base e = C.toGroupoidStr.src φ) : D.base (D.act φ e h) = C.toGroupoidStr.tgt φ := rfl

theorem act_mk (φ : C.Mor) (d : D.V (C.toGroupoidStr.src φ)) : D.act φ (D.objMk _ d) rfl = D.objMk _ (D.map φ d) := rfl

theorem act_congr {φ φ' : C.Mor} {e e' : D.EObj} (hφ : φ = φ') (he : e = e') (h : D.base e = C.toGroupoidStr.src φ) (h' : D.base e' = C.toGroupoidStr.src φ') :
    D.act φ e h = D.act φ' e' h' := by subst hφ he; rfl

theorem act_unit' {α : C.Obj} (e : D.EObj) (h : D.base e = C.toGroupoidStr.src (C.toGroupoidStr.unit α)) : D.act (C.toGroupoidStr.unit α) e h = e := by
  have hα : D.base e = α := h.trans (C.toGroupoidStr.src_unit α)
  calc D.act (C.toGroupoidStr.unit α) e h = D.act (C.toGroupoidStr.unit e.1) e (C.toGroupoidStr.src_unit _).symm := act_congr (by rw [show e.1 = α from hα]) rfl _ _
    _ = e := D.act_unit e _

theorem act_comp' (φ ψ : C.Mor) (hφψ : C.toGroupoidStr.src φ = C.toGroupoidStr.tgt ψ) (e : D.EObj) (h : D.base e = C.toGroupoidStr.src (C.toGroupoidStr.comp φ ψ)) :
    D.act (C.toGroupoidStr.comp φ ψ) e h = D.act φ (D.act ψ e (h.trans (C.toGroupoidStr.src_comp φ ψ hφψ))) hφψ.symm :=
  D.act_comp φ ψ hφψ e (h.trans (C.toGroupoidStr.src_comp φ ψ hφψ))

theorem act_inv_act (φ : C.Mor) (e : D.EObj) (h : D.base e = C.toGroupoidStr.src φ) :
    D.act (C.toGroupoidStr.inv φ) (D.act φ e h) (C.toGroupoidStr.src_inv φ).symm = e := by
  have h1 : D.base e = C.toGroupoidStr.src (C.toGroupoidStr.comp (C.toGroupoidStr.inv φ) φ) := by
    rw [C.toGroupoidStr.src_comp _ _ (C.toGroupoidStr.src_inv φ)]; exact h
  have h2 := C.toGroupoidStr.inv_comp φ
  rw [← act_comp' _ φ (C.toGroupoidStr.src_inv φ) e h1, act_congr h2 rfl h1 (by rw [← h2]; exact h1)]
  exact act_unit' e _

theorem act_injective {φ : C.Mor} {e e' : D.EObj} (h : D.base e = C.toGroupoidStr.src φ) (h' : D.base e' = C.toGroupoidStr.src φ) (he : D.act φ e h = D.act φ e' h') : e = e' := by
  rw [← act_inv_act φ e h, ← act_inv_act φ e' h']
  exact act_congr rfl he _ _

theorem mk_injective {α : C.Obj} {d d' : D.V α} (h : D.objMk α d = D.objMk α d') : d = d' := eq_of_heq (Sigma.mk.inj h).2

/-- Every object over `α` is `(α, d)` for some `d`. -/
theorem exists_mk {α : C.Obj} {e : D.EObj} (h : D.base e = α) : ∃ d, D.objMk α d = e := by subst h; exact ⟨e.2, rfl⟩

/-- `(φ, e') ∘ (ψ, e) = (φ ∘ ψ, e)` for `e' = D(ψ) e`. -/
def compMor (a b : D.EMor) (h : a.e = D.act b.φ b.e b.2) : D.EMor :=
  ⟨(C.toGroupoidStr.comp a.φ b.φ, b.e), b.2.trans (C.toGroupoidStr.src_comp _ _ (a.2.symm.trans (congrArg D.base h))).symm⟩

theorem composable_of {a b : D.EMor} (h : a.e = D.act b.φ b.e b.2) : C.toGroupoidStr.src a.φ = C.toGroupoidStr.tgt b.φ := a.2.symm.trans (congrArg D.base h)

variable (D)

open scoped Classical in
/-- The composition of `∫D`, with the value `b` for pairs which are not composable. -/
def compE (a b : D.EMor) : D.EMor := if h : a.e = D.act b.φ b.e b.2 then compMor a b h else b

/-- `1_{(α, d)} = (1_α, d)`. -/
def unitE (e : D.EObj) : D.EMor := ⟨(C.toGroupoidStr.unit e.1, e), (C.toGroupoidStr.src_unit _).symm⟩

/-- `(φ, e)⁻¹ = (φ⁻¹, D(φ) e)`. -/
def invE (a : D.EMor) : D.EMor := ⟨(C.toGroupoidStr.inv a.φ, D.act a.φ a.e a.2), (C.toGroupoidStr.src_inv _).symm⟩

variable {D} in
theorem compE_of {a b : D.EMor} (h : a.e = D.act b.φ b.e b.2) : D.compE a b = compMor a b h := by
  classical
  unfold compE; exact dif_pos h

/-- The groupoid of the pairs `(α, d)`, `d ∈ D(α)`. -/
def groupoid : GroupoidStr D.EObj D.EMor where
  src a := a.e
  tgt a := D.act a.φ a.e a.2
  comp := D.compE
  unit := D.unitE
  inv := D.invE
  src_comp a b h := by rw [compE_of h]; rfl
  tgt_comp a b h := by
    rw [compE_of h]
    exact (act_comp' _ _ (composable_of h) _ _).trans (act_congr rfl h.symm _ _)
  comp_assoc a b c h₁ h₂ := by
    have h₄ : a.e = D.act (compMor b c h₂).φ (compMor b c h₂).e (compMor b c h₂).2 :=
      Eq.trans h₁ ((act_congr rfl h₂ _ _).trans (act_comp' _ _ (composable_of h₂) _ _).symm)
    have h₅ : (compMor a b h₁).e = D.act c.φ c.e c.2 := h₂
    rw [compE_of h₁, compE_of h₂, compE_of h₅, compE_of h₄]
    exact EMor.ext (C.toGroupoidStr.comp_assoc _ _ _ (composable_of h₁) (composable_of h₂)) rfl
  src_unit _ := rfl
  tgt_unit e := act_unit' e _
  comp_unit a := by
    have h : a.e = D.act (D.unitE a.e).φ (D.unitE a.e).e (D.unitE a.e).2 := (act_unit' _ _).symm
    rw [compE_of h]
    exact EMor.ext (GroupoidStr.comp_unit_of_eq a.2.symm) rfl
  unit_comp a := by
    have h : (D.unitE (D.act a.φ a.e a.2)).e = D.act a.φ a.e a.2 := rfl
    rw [compE_of h]
    exact EMor.ext (GroupoidStr.unit_comp_of_eq rfl) rfl
  src_inv _ := rfl
  tgt_inv a := act_inv_act a.φ a.e a.2
  comp_inv a := by
    have h : a.e = D.act (D.invE a).φ (D.invE a).e (D.invE a).2 := (act_inv_act a.φ a.e a.2).symm
    rw [compE_of h]
    exact EMor.ext (C.toGroupoidStr.comp_inv a.φ) rfl
  inv_comp a := by
    have h : (D.invE a).e = D.act a.φ a.e a.2 := rfl
    rw [compE_of h]
    exact EMor.ext ((C.toGroupoidStr.inv_comp a.φ).trans (congrArg C.toGroupoidStr.unit a.2.symm)) rfl

variable {D}

@[simp] theorem groupoid_src (a : D.EMor) : D.groupoid.src a = a.e := rfl

@[simp] theorem groupoid_tgt (a : D.EMor) : D.groupoid.tgt a = D.act a.φ a.e a.2 := rfl

theorem groupoid_comp_of {a b : D.EMor} (h : D.groupoid.src a = D.groupoid.tgt b) :
    (D.groupoid.comp a b).φ = C.toGroupoidStr.comp a.φ b.φ ∧ (D.groupoid.comp a b).e = b.e := by
  have h' : a.e = D.act b.φ b.e b.2 := h
  change (D.compE a b).φ = _ ∧ (D.compE a b).e = _
  rw [compE_of h']
  exact ⟨rfl, rfl⟩

/-- The morphism sets of `∫D` are finite: a morphism with given source is determined by its underlying morphism of `C`. -/
theorem finite_mor (e e' : D.EObj) : (D.groupoid.mor e e').Finite := by
  refine Set.Finite.of_finite_image (f := fun a : D.EMor => a.φ) ?_ ?_
  · refine (C.finite_mor e.1 e'.1).subset ?_
    rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩
    exact ⟨a.2.symm.trans (congrArg D.base ha), congrArg D.base ha'⟩
  · intro a ha b hb hab
    exact EMor.ext hab (ha.1.trans hb.1.symm)

variable (D)

/-- **The category `∫D` of elements of `D`**, a groupoidal category (Definition 17.1.1 (1)–(3)). -/
def elements : GroupoidalCategory.{u} := ⟨D.EObj, D.EMor, D.groupoid, D.finite_mor⟩

/-- **The projection `∫D → C`**, `(α, d) ↦ α`, `(φ, d) ↦ φ`. -/
def proj : GroupoidFunctor D.groupoid C.toGroupoidStr where
  obj := D.base
  mor a := a.φ
  src_mor a := a.2.symm
  tgt_mor _ := rfl
  mor_comp _ _ h := (groupoid_comp_of h).1
  mor_unit _ := rfl

@[simp] theorem proj_obj (e : D.EObj) : D.proj.obj e = e.1 := rfl

@[simp] theorem proj_mor (a : D.EMor) : D.proj.mor a = a.φ := rfl

/-- **Definition 17.8.1 (2) for `∫D → C`**: the fibres are finite if the sets `D(α)` are. -/
theorem finite_fiber [∀ α, Finite (D.V α)] (α : C.Obj) : (D.proj.obj ⁻¹' {α}).Finite :=
  (finite_range fun d => D.objMk α d).subset fun _ he => exists_mk he

/-- **Definition 17.8.1 (2) for `∫D → C`**: the projection is onto if no `D(α)` is empty. -/
theorem surjective_obj [∀ α, Nonempty (D.V α)] : Surjective D.proj.obj := fun α => ⟨D.objMk α (Classical.arbitrary _), rfl⟩

theorem surjective_orbitMap [∀ α, Nonempty (D.V α)] : Surjective D.proj.orbitMap := fun z => by
  induction z using Quotient.inductionOn with
  | h α => obtain ⟨e, rfl⟩ := D.surjective_obj α; exact ⟨D.groupoid.π e, rfl⟩

/-- **Definition 17.8.1 (4) for `∫D → C`**: `φ ↦ (P(φ), s(φ))` is a bijection of the morphisms of `∫D` onto the pairs `(φ, e)` with `e` over `s φ`. -/
theorem bijective_fibredMor : Bijective fun a : D.EMor => (⟨(a.φ, a.e), a.2.symm⟩ : {p : C.Mor × D.EObj // C.toGroupoidStr.src p.1 = D.proj.obj p.2}) := by
  refine ⟨fun a b h => ?_, fun q => ⟨⟨q.1, q.2.symm⟩, rfl⟩⟩
  exact EMor.ext (congrArg (fun q => q.1.1) h) (congrArg (fun q => q.1.2) h)

variable {D}

/-- Two objects of `∫D` are isomorphic if and only if some morphism of `C` carries the one to the other. -/
theorem isomorphic_iff {e e' : D.EObj} : D.groupoid.Isomorphic e e' ↔ ∃ (φ : C.Mor) (h : D.base e = C.toGroupoidStr.src φ), D.act φ e h = e' := by
  constructor
  · rintro ⟨a, rfl, ha⟩; exact ⟨a.φ, a.2, ha⟩
  · rintro ⟨φ, h, he⟩; exact ⟨⟨(φ, e), h⟩, rfl, he⟩

/-- **The classes of `∫D` over the class of `α`** are the orbits of the automorphisms of `α` on `D(α)`. -/
theorem isomorphic_mk_iff {α : C.Obj} {d d' : D.V α} :
    D.groupoid.Isomorphic (D.objMk α d) (D.objMk α d') ↔ ∃ (φ : C.Mor) (h : C.toGroupoidStr.src φ = α), C.toGroupoidStr.tgt φ = α ∧ D.act φ (D.objMk α d) h.symm = D.objMk α d' := by
  rw [isomorphic_iff]
  constructor
  · rintro ⟨φ, h, he⟩; exact ⟨φ, h.symm, congrArg D.base he, he⟩
  · rintro ⟨φ, h, -, he⟩; exact ⟨φ, h.symm, he⟩

end FiberFunctor

end SFT
