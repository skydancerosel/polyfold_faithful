import SFT.Lift.LocalSystem
import Polyfold.Chapter17.SubpolyfoldStructure

/-!
# The category of elements as a proper polyfold covering

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (2021), Definitions 17.8.10, 17.8.12 and 17.8.13. In the situation of `LocalSystem`: a polyfold structure `S` of `C`, a functor `D` to finite nonempty
sets, and equivariant, locally constant bijections `T_x : Sh Ψ → D(Ψ(x))` for the uniformizers `Ψ : G ⋉ O → C` of `S`.

* `LocalSystem.HTr Ψ Ψ'`: the transition set of the functors `Ψ̂ : G ⋉ (Sh Ψ × O) → ∫D` and `Ψ̂'`. It is `Sh Ψ × M(Ψ, Ψ')` (`hatEquiv`), with the M-polyfold structure of the product (`hatPolyfold`); the structure
  maps have the properties of Definition 17.8.13 (`hat_isLocalScDiffeo_src`, `hat_isLocalScDiffeo_tgt`, `hat_isLocalScDiffeo_base`, `hat_isScSmoothMap_unit`, `hat_isScSmoothMap_inv`, `hat_isScSmoothMap_mul`).
* **`LocalSystem.uniformizer`**: for a uniformizer `Ψ` with a fixed point `o` the proper covering uniformizer `(Ψ̂, Ψ)` at `Ψ(o)`; its model is `G ⋉ (Sh Ψ × O) → G ⋉ O`.
* `LocalSystem.coveringStructure`, **`LocalSystem.coveringFunctor`**: if every object has a uniformizer in `S` and all uniformizers in `F(β)` are centred at `β`, then `∫D → C` is a proper polyfold covering functor
  over the given polyfold structure of `C`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology TopologicalSpace
open Polyfold Polyfold.EpGroupoid.Examples

noncomputable section

universe u

namespace SFT

namespace LocalSystem

variable {C : GCT.{u}} {S : C.PolyfoldConstruction} {D : FiberFunctor C.toGroupoidalCategory} (L : LocalSystem S D)

/-! ## 1. The transition sets -/

section Transitions

variable (Ψ Ψ' Ψ'' : S.Unif)

/-- **The transition set of `Ψ̂` and `Ψ̂'`** of (17.101). -/
def HTr : Type u := D.groupoid.TransitionSet (L.hat Ψ).obj (L.hat Ψ').obj

variable {L Ψ Ψ'} in
/-- The map `(e, φ, e') ↦ (τ̂(e), P(φ), τ̂'(e'))` of (17.102) to `M(Ψ, Ψ')`. -/
def HTr.base (b : L.HTr Ψ Ψ') : S.Tr Ψ Ψ' := S.toTr ⟨b.src.2, b.mor.φ, b.tgt.2, b.mor.2.symm.trans (congrArg D.base b.src_mor), congrArg D.base b.tgt_mor⟩

variable {L Ψ Ψ'} in
theorem HTr.tr_base (b : L.HTr Ψ Ψ') : L.tr b.base b.src.1 = b.tgt.1 := by
  refine L.tr_eq_iff.2 (Eq.trans ?_ b.tgt_mor)
  exact FiberFunctor.act_congr rfl b.src_mor.symm _ b.mor.2

/-- **`Sh Ψ × M(Ψ, Ψ')` is the transition set of `Ψ̂` and `Ψ̂'`.** -/
def hatEquiv : L.Sh Ψ × S.Tr Ψ Ψ' ≃ L.HTr Ψ Ψ' where
  toFun p := ⟨(p.1, p.2.src), ⟨(p.2.mor, L.pt Ψ p.1 p.2.src), p.2.src_mor.symm⟩, (L.tr p.2 p.1, p.2.tgt), rfl, L.tr_spec p.2 p.1⟩
  invFun b := (b.src.1, b.base)
  left_inv _ := rfl
  right_inv b := GroupoidStr.TransitionSet.ext rfl (FiberFunctor.EMor.ext rfl b.src_mor.symm) (Prod.ext b.tr_base rfl)

instance : ParacompactSpace (L.Sh Ψ × S.Tr Ψ Ψ') := MPolyfold.paracompactSpace_prod (discretePolyfold (L.Sh Ψ)) (S.transPolyfold Ψ Ψ')

instance : TopologicalSpace (L.HTr Ψ Ψ') := TopologicalSpace.induced (L.hatEquiv Ψ Ψ').symm inferInstance

/-- `hatEquiv` as a homeomorphism. -/
def hatHomeomorph : L.Sh Ψ × S.Tr Ψ Ψ' ≃ₜ L.HTr Ψ Ψ' := (Equiv.toHomeomorphOfIsInducing (L.hatEquiv Ψ Ψ').symm ⟨rfl⟩).symm

instance : T2Space (L.HTr Ψ Ψ') := (L.hatHomeomorph Ψ Ψ').symm.isEmbedding.t2Space

instance : ParacompactSpace (L.HTr Ψ Ψ') := (L.hatHomeomorph Ψ Ψ').symm.isClosedEmbedding.paracompactSpace

/-- **The M-polyfold structure of the transition set of `Ψ̂` and `Ψ̂'`**: that of the product `Sh Ψ × M(Ψ, Ψ')`. -/
def hatPolyfold : MPolyfold (L.HTr Ψ Ψ') := ((discretePolyfold (L.Sh Ψ)).prod (S.transPolyfold Ψ Ψ')).transport (L.hatHomeomorph Ψ Ψ')

/-- The M-polyfold `Sh Ψ × O`. -/
abbrev objPolyfold : MPolyfold (L.Sh Ψ × Ψ.1.O) := (discretePolyfold (L.Sh Ψ)).prod Ψ.1.P

theorem isLocalScDiffeo_snd {F X : Type u} [TopologicalSpace F] [DiscreteTopology F] [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [ParacompactSpace (F × X)] (P : MPolyfold X) :
    ((discretePolyfold F).prod P).IsLocalScDiffeo P Prod.snd := fun p => ⟨{p.1} ×ˢ univ, univ, fun y => (p.1, y), ⟨rfl, mem_univ _⟩, isScDiffeoOn_snd_sheet p.1⟩

/-- **`p : M(Ψ̂, Ψ̂') → M(Ψ, Ψ')` is a local sc-diffeomorphism.** -/
theorem hat_isLocalScDiffeo_base : (L.hatPolyfold Ψ Ψ').IsLocalScDiffeo (S.transPolyfold Ψ Ψ') HTr.base :=
  (isLocalScDiffeo_snd _).comp (MPolyfold.isLocalScDiffeo_transport_symm _ (L.hatHomeomorph Ψ Ψ'))

theorem continuous_sheet : Continuous fun b : L.HTr Ψ Ψ' => b.src.1 := by
  have h : Continuous fun b : L.HTr Ψ Ψ' => ((L.hatHomeomorph Ψ Ψ').symm b).1 := continuous_fst.comp (L.hatHomeomorph Ψ Ψ').symm.continuous
  exact h

theorem continuous_sheet_tgt : Continuous fun b : L.HTr Ψ Ψ' => b.tgt.1 := by
  have h : Continuous fun p : L.Sh Ψ × S.Tr Ψ Ψ' => L.tr p.2 p.1 := continuous_prod_of_discrete_left.2 fun d => L.continuous_tr d
  exact (h.comp (L.hatHomeomorph Ψ Ψ').symm.continuous).congr fun b => b.tr_base

/-- **Definition 17.8.13 (a)**: `s` is a local sc-diffeomorphism. -/
theorem hat_isLocalScDiffeo_src : (L.hatPolyfold Ψ Ψ').IsLocalScDiffeo (L.objPolyfold Ψ) fun b : L.HTr Ψ Ψ' => b.src :=
  MPolyfold.isLocalScDiffeo_of_comp_eq ((S.isLocalScDiffeo_trSrc Ψ Ψ').comp (L.hat_isLocalScDiffeo_base Ψ Ψ')) (isLocalScDiffeo_snd _)
    ((L.continuous_sheet Ψ Ψ').prodMk ((S.continuous_trSrc Ψ Ψ').comp (L.hat_isLocalScDiffeo_base Ψ Ψ').continuous)) fun _ => rfl

/-- **Definition 17.8.13 (a)**: `t` is a local sc-diffeomorphism; this uses that the maps `tr a` are locally constant in `a`. -/
theorem hat_isLocalScDiffeo_tgt : (L.hatPolyfold Ψ Ψ').IsLocalScDiffeo (L.objPolyfold Ψ') fun b : L.HTr Ψ Ψ' => b.tgt :=
  MPolyfold.isLocalScDiffeo_of_comp_eq ((S.isLocalScDiffeo_trTgt Ψ Ψ').comp (L.hat_isLocalScDiffeo_base Ψ Ψ')) (isLocalScDiffeo_snd _)
    ((L.continuous_sheet_tgt Ψ Ψ').prodMk ((S.continuous_trTgt Ψ Ψ').comp (L.hat_isLocalScDiffeo_base Ψ Ψ').continuous)) fun _ => rfl

variable {L Ψ Ψ'} in
/-- A map to `M(Ψ̂, Ψ̂')` is sc-smooth if its image in `M(Ψ, Ψ')` is sc-smooth and the sheet of the source is continuous. -/
theorem isScSmoothMap_hat {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {f : X → L.HTr Ψ Ψ'}
    (h1 : P.IsScSmoothMap (S.transPolyfold Ψ Ψ') fun x => (f x).base) (h2 : Continuous fun x => (f x).src.1) : P.IsScSmoothMap (L.hatPolyfold Ψ Ψ') f := by
  have h3 : P.IsScSmoothMap ((discretePolyfold (L.Sh Ψ)).prod (S.transPolyfold Ψ Ψ')) fun x => ((f x).src.1, (f x).base) := MPolyfold.IsScSmoothOn.prodMk (isScSmoothMap_discrete_of_continuous h2) h1
  exact ((MPolyfold.isScSmoothMap_transport _ (L.hatHomeomorph Ψ Ψ')).comp h3).congr fun x _ => ((L.hatEquiv Ψ Ψ').apply_symm_apply (f x))

/-- **Definition 17.8.13 (b)**: the unit map is sc-smooth. -/
theorem hat_isScSmoothMap_unit : (L.objPolyfold Ψ).IsScSmoothMap (L.hatPolyfold Ψ Ψ) fun p => (GroupoidStr.TransitionSet.unit p : D.groupoid.TransitionSet (L.hat Ψ).obj (L.hat Ψ).obj) :=
  isScSmoothMap_hat (f := fun p => (GroupoidStr.TransitionSet.unit p : D.groupoid.TransitionSet (L.hat Ψ).obj (L.hat Ψ).obj))
    ((S.isScSmoothMap_trUnit Ψ).comp (MPolyfold.isScSmoothMap_snd _ _)) continuous_fst

/-- **Definition 17.8.13 (b)**: the inversion is sc-smooth. -/
theorem hat_isScSmoothMap_inv : (L.hatPolyfold Ψ Ψ').IsScSmoothMap (L.hatPolyfold Ψ' Ψ) fun b => GroupoidStr.TransitionSet.inv b :=
  isScSmoothMap_hat (f := fun b : L.HTr Ψ Ψ' => GroupoidStr.TransitionSet.inv b) ((S.isScSmoothMap_trInv Ψ Ψ').comp (L.hat_isLocalScDiffeo_base Ψ Ψ').isScSmoothMap) (L.continuous_sheet_tgt Ψ Ψ')

/-- **Definition 17.8.13 (c)**: the multiplication is sc-smooth. -/
theorem hat_isScSmoothMap_mul : MPolyfold.IsScSmoothOnFibredProduct (L.hatPolyfold Ψ' Ψ'') (L.hatPolyfold Ψ Ψ') (L.hatPolyfold Ψ Ψ'') (L.hat_isLocalScDiffeo_src Ψ' Ψ'')
    (L.hat_isLocalScDiffeo_tgt Ψ Ψ').isScSmoothMap fun x => GroupoidStr.TransitionSet.mul x := by
  let P₁ := L.hatPolyfold Ψ' Ψ''
  let P₂ := L.hatPolyfold Ψ Ψ'
  let _ := MPolyfold.paracompactSpace_prod P₁ P₂
  let _ := (P₁.prod P₂).paracompactSpace_subtype (MPolyfold.fibredProduct (fun a : L.HTr Ψ' Ψ'' => a.src) (fun a : L.HTr Ψ Ψ' => a.tgt))
  let _ := MPolyfold.paracompactSpace_prod (S.transPolyfold Ψ' Ψ'') (S.transPolyfold Ψ Ψ')
  let _ := ((S.transPolyfold Ψ' Ψ'').prod (S.transPolyfold Ψ Ψ')).paracompactSpace_subtype (MPolyfold.fibredProduct (fun a : S.Tr Ψ' Ψ'' => a.src) (fun a : S.Tr Ψ Ψ' => a.tgt))
  have hF := MPolyfold.isSubMPolyfold_fibredProduct (S.isLocalScDiffeo_trSrc Ψ' Ψ'') (S.isLocalScDiffeo_trTgt Ψ Ψ').isScSmoothMap
  have hF' := MPolyfold.isSubMPolyfold_fibredProduct (L.hat_isLocalScDiffeo_src Ψ' Ψ'') (L.hat_isLocalScDiffeo_tgt Ψ Ψ').isScSmoothMap
  have hm : (MPolyfold.subPolyfold hF).IsScSmoothMap (S.transPolyfold Ψ Ψ'') fun x => S.toTr (GroupoidStr.TransitionSet.mul x) := S.isScSmoothMap_trMul Ψ Ψ' Ψ''
  let j : MPolyfold.fibredProduct (fun a : L.HTr Ψ' Ψ'' => a.src) (fun a : L.HTr Ψ Ψ' => a.tgt) → MPolyfold.fibredProduct (fun a : S.Tr Ψ' Ψ'' => a.src) (fun a : S.Tr Ψ Ψ' => a.tgt) :=
    fun x => ⟨(x.1.1.base, x.1.2.base), congrArg Prod.snd x.2⟩
  have hi := MPolyfold.subPolyfold_inclusion_isScSmooth hF'
  have h1 : (MPolyfold.subPolyfold hF').IsScSmoothMap (S.transPolyfold Ψ' Ψ'') fun x => x.1.1.base :=
    (L.hat_isLocalScDiffeo_base Ψ' Ψ'').isScSmoothMap.comp ((MPolyfold.isScSmoothMap_fst P₁ P₂).comp hi)
  have h2 : (MPolyfold.subPolyfold hF').IsScSmoothMap (S.transPolyfold Ψ Ψ') fun x => x.1.2.base :=
    (L.hat_isLocalScDiffeo_base Ψ Ψ').isScSmoothMap.comp ((MPolyfold.isScSmoothMap_snd P₁ P₂).comp hi)
  have hj : (MPolyfold.subPolyfold hF').IsScSmoothMap (MPolyfold.subPolyfold hF) j := MPolyfold.isScSmoothOn_subPolyfold_of_val hF (MPolyfold.IsScSmoothOn.prodMk h1 h2)
  change (MPolyfold.subPolyfold hF').IsScSmoothMap (L.hatPolyfold Ψ Ψ'') fun x => GroupoidStr.TransitionSet.mul x
  have hs : Continuous fun x : MPolyfold.fibredProduct (fun a : L.HTr Ψ' Ψ'' => a.src) (fun a : L.HTr Ψ Ψ' => a.tgt) => x.1.2.src.1 :=
    (L.continuous_sheet Ψ Ψ').comp (f := fun x : MPolyfold.fibredProduct (fun a : L.HTr Ψ' Ψ'' => a.src) (fun a : L.HTr Ψ Ψ' => a.tgt) => x.1.2)
      ((continuous_snd (X := L.HTr Ψ' Ψ'') (Y := L.HTr Ψ Ψ')).comp continuous_subtype_val)
  refine isScSmoothMap_hat (f := fun x : MPolyfold.fibredProduct (fun a : L.HTr Ψ' Ψ'' => a.src) (fun a : L.HTr Ψ Ψ' => a.tgt) => GroupoidStr.TransitionSet.mul x)
    ((hm.comp hj).congr fun x _ => ?_) hs
  exact GroupoidStr.TransitionSet.ext rfl (FiberFunctor.groupoid_comp_of (GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt x.2)).1.symm rfl

end Transitions

/-! ## 2. The proper covering uniformizers -/

theorem nonempty_Sh [∀ α, Nonempty (D.V α)] (Ψ : S.Unif) (o : Ψ.1.O) : Nonempty (L.Sh Ψ) := ⟨(L.T Ψ o).symm (Classical.arbitrary _)⟩

theorem isEmbedding_hat (Ψ : S.Unif) : @IsEmbedding _ _ _ L.topE (L.hat Ψ).orbitMap := by
  let _ := L.topE
  exact (L.isOpenEmbedding_hat Ψ).isEmbedding

/-- **The proper covering uniformizer `(Ψ̂, Ψ)` at `Ψ(o)`** (Definition 17.8.10) of a uniformizer `Ψ : G ⋉ O → C` with a fixed point `o`: the model is `G ⋉ (Sh Ψ × O) → G ⋉ O`, with the given action of `G` on `Sh Ψ`. -/
def uniformizer [∀ α, Nonempty (D.V α)] (hcov : S.HasCoveringUniformizers) (Ψ : S.Unif) (o : Ψ.1.O) (ho : Ψ.1.toUniformizer.FixesPoint o) :
    ProperCoveringUniformizer (L.totalProj hcov) (Ψ.1.obj o) where
  Ψ := Ψ.1.toUniformizer
  ObjE := L.Sh Ψ × Ψ.1.O
  MorE := Ψ.1.G × (L.Sh Ψ × Ψ.1.O)
  E := sheetEp Ψ.1.smooth_smul (L.Sh Ψ)
  τ := sheetFunctor Ψ.1.smooth_smul (L.Sh Ψ)
  model := haveI := L.nonempty_Sh Ψ o; sheetModel Ψ.1.smooth_smul (L.Sh Ψ) o ho
  hat := L.hat Ψ
  obj_pt := rfl
  bijOn_fiber := by
    refine ⟨fun p hp => ?_, (L.injective_hat Ψ).injOn, fun e he => ?_⟩
    · exact congrArg Ψ.1.obj (show p.2 = o from hp)
    · obtain ⟨d, rfl⟩ := exists_pt (L := L) (Ψ := Ψ) (x := o) (e := e) he
      exact ⟨(d, o), rfl, rfl⟩
  injective_hat := L.injective_hat Ψ
  full_hat := L.full_hat Ψ
  faithful_hat := L.faithful_hat Ψ
  obj_comm _ := rfl
  mor_comm _ := rfl
  preimage_range := by
    ext e
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨d, rfl⟩ := exists_pt (L := L) (Ψ := Ψ) (x := x) (e := e) hx.symm
      exact ⟨(d, x), rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p.2, rfl⟩
  orbit_homeomorph := ⟨Ψ.1.footprint, Ψ.1.isOpen_footprint, Ψ.1.π_obj_mem_footprint o, Ψ.1.isOpenEmbedding_orbitMap.isEmbedding, rfl, L.isEmbedding_hat Ψ, L.range_hat Ψ⟩

theorem uniformizer_toLocalUniformizer [∀ α, Nonempty (D.V α)] (hcov : S.HasCoveringUniformizers) (Ψ : S.Unif) (o : Ψ.1.O) (ho : Ψ.1.toUniformizer.FixesPoint o) :
    (L.uniformizer hcov Ψ o ho).toLocalUniformizer = Ψ.1 := rfl

/-! ## 3. The proper polyfold covering structure -/

/-- A uniformizer `Ψ` of `S` with a fixed point `o` such that `Ψ ∈ F(Ψ(o))`. -/
structure Centred (S : C.PolyfoldConstruction) : Type (u + 1) where
  Ψ : S.Unif
  o : Ψ.1.O
  fixes : Ψ.1.toUniformizer.FixesPoint o
  mem : Ψ.1 ∈ S.F (Ψ.1.obj o)

section Structure

variable [∀ α, Nonempty (D.V α)] (hcov : S.HasCoveringUniformizers)

/-- The proper covering uniformizer of a centred uniformizer, together with its object. -/
def centredUniformizer (i : Centred S) : Σ β : C.Obj, ProperCoveringUniformizer (L.totalProj hcov) β := ⟨i.Ψ.1.obj i.o, L.uniformizer hcov i.Ψ i.o i.fixes⟩

/-- **The proper covering uniformizer construction** (Definition 17.8.12): `F(β)` consists of the pairs `(Ψ̂, Ψ)`, `Ψ ∈ F(β)`, at the fixed points `o` with `Ψ(o) = β`. -/
def coveringConstruction : ProperCoveringUniformizerConstruction (L.totalProj hcov) where
  F β := {U | ∃ i : Centred S, (⟨β, U⟩ : Σ β : C.Obj, ProperCoveringUniformizer (L.totalProj hcov) β) = L.centredUniformizer hcov i}

theorem coveringConstruction_F (hcent : ∀ β, ∀ Ψ ∈ S.F β, Ψ.toUniformizer.IsCentredAt β) (β : C.Obj) : S.F β = (L.coveringConstruction hcov).toUniformizerConstruction.F β := by
  ext Ψ
  constructor
  · intro hΨ
    obtain ⟨o, rfl, ho⟩ := hcent β Ψ hΨ
    exact ⟨L.uniformizer hcov ⟨Ψ, _, hΨ⟩ o ho, ⟨⟨⟨Ψ, _, hΨ⟩, o, ho, hΨ⟩, rfl⟩, rfl⟩
  · rintro ⟨U, ⟨i, hi⟩, rfl⟩
    have key : ∀ p : Σ β : C.Obj, ProperCoveringUniformizer (L.totalProj hcov) β, p = L.centredUniformizer hcov i → p.2.toLocalUniformizer ∈ S.F p.1 := by
      rintro _ rfl; exact i.mem
    exact key _ hi

/-- The centred uniformizer chosen for an element of the construction. -/
def idx (U : (L.coveringConstruction hcov).Unif) : Centred S := U.2.choose

theorem idx_spec (U : (L.coveringConstruction hcov).Unif) : U.1 = L.centredUniformizer hcov (L.idx hcov U) := U.2.choose_spec

/-- A pair of an object and a proper covering uniformizer at it. -/
abbrev PairU : Type (u + 1) := Σ β : C.Obj, ProperCoveringUniformizer (L.totalProj hcov) β

variable (i j k : Centred S)

/-- The topology of the transition set of two of the uniformizers. -/
@[instance_reducible]
def topOf : ∀ p p' : L.PairU hcov, p = L.centredUniformizer hcov i → p' = L.centredUniformizer hcov j → TopologicalSpace (ProperCoveringUniformizer.HatTrans p.2 p'.2)
  | _, _, rfl, rfl => (inferInstance : TopologicalSpace (L.HTr i.Ψ j.Ψ))

theorem t2Of : ∀ (p p' : L.PairU hcov) (h : p = L.centredUniformizer hcov i) (h' : p' = L.centredUniformizer hcov j), @T2Space (ProperCoveringUniformizer.HatTrans p.2 p'.2) (L.topOf hcov i j p p' h h')
  | _, _, rfl, rfl => (inferInstance : T2Space (L.HTr i.Ψ j.Ψ))

theorem paraOf : ∀ (p p' : L.PairU hcov) (h : p = L.centredUniformizer hcov i) (h' : p' = L.centredUniformizer hcov j), @ParacompactSpace (ProperCoveringUniformizer.HatTrans p.2 p'.2) (L.topOf hcov i j p p' h h')
  | _, _, rfl, rfl => (inferInstance : ParacompactSpace (L.HTr i.Ψ j.Ψ))

/-- The M-polyfold structure of the transition set of two of the uniformizers. -/
def mOf : ∀ (p p' : L.PairU hcov) (h : p = L.centredUniformizer hcov i) (h' : p' = L.centredUniformizer hcov j),
    @MPolyfold (ProperCoveringUniformizer.HatTrans p.2 p'.2) (L.topOf hcov i j p p' h h') (L.t2Of hcov i j p p' h h') (L.paraOf hcov i j p p' h h')
  | _, _, rfl, rfl => L.hatPolyfold i.Ψ j.Ψ

theorem srcOf : ∀ (p p' : L.PairU hcov) (h : p = L.centredUniformizer hcov i) (h' : p' = L.centredUniformizer hcov j),
    letI := L.topOf hcov i j p p' h h'; letI := L.t2Of hcov i j p p' h h'; letI := L.paraOf hcov i j p p' h h'
    (L.mOf hcov i j p p' h h').IsLocalScDiffeo p.2.E.PObj GroupoidStr.TransitionSet.src
  | _, _, rfl, rfl => L.hat_isLocalScDiffeo_src i.Ψ j.Ψ

theorem tgtOf : ∀ (p p' : L.PairU hcov) (h : p = L.centredUniformizer hcov i) (h' : p' = L.centredUniformizer hcov j),
    letI := L.topOf hcov i j p p' h h'; letI := L.t2Of hcov i j p p' h h'; letI := L.paraOf hcov i j p p' h h'
    (L.mOf hcov i j p p' h h').IsLocalScDiffeo p'.2.E.PObj GroupoidStr.TransitionSet.tgt
  | _, _, rfl, rfl => L.hat_isLocalScDiffeo_tgt i.Ψ j.Ψ

theorem unitOf : ∀ (p : L.PairU hcov) (h : p = L.centredUniformizer hcov i),
    letI := L.topOf hcov i i p p h h; letI := L.t2Of hcov i i p p h h; letI := L.paraOf hcov i i p p h h
    p.2.E.PObj.IsScSmoothMap (L.mOf hcov i i p p h h) GroupoidStr.TransitionSet.unit
  | _, rfl => L.hat_isScSmoothMap_unit i.Ψ

theorem invOf : ∀ (p p' : L.PairU hcov) (h : p = L.centredUniformizer hcov i) (h' : p' = L.centredUniformizer hcov j),
    letI := L.topOf hcov i j p p' h h'; letI := L.t2Of hcov i j p p' h h'; letI := L.paraOf hcov i j p p' h h'
    letI := L.topOf hcov j i p' p h' h; letI := L.t2Of hcov j i p' p h' h; letI := L.paraOf hcov j i p' p h' h
    (L.mOf hcov i j p p' h h').IsScSmoothMap (L.mOf hcov j i p' p h' h) GroupoidStr.TransitionSet.inv
  | _, _, rfl, rfl => L.hat_isScSmoothMap_inv i.Ψ j.Ψ

theorem mulOf : ∀ (p p' p'' : L.PairU hcov) (h : p = L.centredUniformizer hcov i) (h' : p' = L.centredUniformizer hcov j) (h'' : p'' = L.centredUniformizer hcov k),
    letI := L.topOf hcov j k p' p'' h' h''; letI := L.t2Of hcov j k p' p'' h' h''; letI := L.paraOf hcov j k p' p'' h' h''
    letI := L.topOf hcov i j p p' h h'; letI := L.t2Of hcov i j p p' h h'; letI := L.paraOf hcov i j p p' h h'
    letI := L.topOf hcov i k p p'' h h''; letI := L.t2Of hcov i k p p'' h h''; letI := L.paraOf hcov i k p p'' h h''
    MPolyfold.IsScSmoothOnFibredProduct (L.mOf hcov j k p' p'' h' h'') (L.mOf hcov i j p p' h h') (L.mOf hcov i k p p'' h h'') (L.srcOf hcov j k p' p'' h' h'')
      (L.tgtOf hcov i j p p' h h').isScSmoothMap GroupoidStr.TransitionSet.mul
  | _, _, _, rfl, rfl, rfl => L.hat_isScSmoothMap_mul i.Ψ j.Ψ k.Ψ

/-- The uniformizer `Ψ` of a pair as a uniformizer of `S`. -/
def pairBase (p : L.PairU hcov) (m : ∃ α, p.2.toLocalUniformizer ∈ S.F α) : S.Unif := ⟨p.2.toLocalUniformizer, m⟩

theorem baseOf : ∀ (p p' : L.PairU hcov) (h : p = L.centredUniformizer hcov i) (h' : p' = L.centredUniformizer hcov j)
    (m : ∃ α, p.2.toLocalUniformizer ∈ S.F α) (m' : ∃ α, p'.2.toLocalUniformizer ∈ S.F α),
    letI := L.topOf hcov i j p p' h h'; letI := L.t2Of hcov i j p p' h h'; letI := L.paraOf hcov i j p p' h h'
    (L.mOf hcov i j p p' h h').IsLocalScDiffeo (S.transPolyfold (L.pairBase hcov p m) (L.pairBase hcov p' m'))
      fun a => (ProperCoveringUniformizer.transMap p.2 p'.2 a : S.Tr (L.pairBase hcov p m) (L.pairBase hcov p' m'))
  | _, _, rfl, rfl, _, _ => L.hat_isLocalScDiffeo_base i.Ψ j.Ψ

/-- **The proper polyfold covering structure of `∫D → C`** (Definition 17.8.13) over the given polyfold structure `S` of `C`. -/
def coveringStructure (hcent : ∀ β, ∀ Ψ ∈ S.F β, Ψ.toUniformizer.IsCentredAt β) : ProperPolyfoldCoveringStructure (L.totalProj hcov) where
  toC := L.coveringConstruction hcov
  SB := S
  SB_F := L.coveringConstruction_F hcov hcent
  topH U U' := L.topOf hcov _ _ U.1 U'.1 (L.idx_spec hcov U) (L.idx_spec hcov U')
  t2H U U' := L.t2Of hcov _ _ U.1 U'.1 (L.idx_spec hcov U) (L.idx_spec hcov U')
  paraH U U' := L.paraOf hcov _ _ U.1 U'.1 (L.idx_spec hcov U) (L.idx_spec hcov U')
  MH U U' := L.mOf hcov _ _ U.1 U'.1 (L.idx_spec hcov U) (L.idx_spec hcov U')
  isLocalScDiffeo_src U U' := L.srcOf hcov _ _ U.1 U'.1 (L.idx_spec hcov U) (L.idx_spec hcov U')
  isLocalScDiffeo_tgt U U' := L.tgtOf hcov _ _ U.1 U'.1 (L.idx_spec hcov U) (L.idx_spec hcov U')
  isScSmoothMap_unit U := L.unitOf hcov _ U.1 (L.idx_spec hcov U)
  isScSmoothMap_inv U U' := L.invOf hcov _ _ U.1 U'.1 (L.idx_spec hcov U) (L.idx_spec hcov U')
  isScSmoothMap_mul U U' U'' := L.mulOf hcov _ _ _ U.1 U'.1 U''.1 (L.idx_spec hcov U) (L.idx_spec hcov U') (L.idx_spec hcov U'')
  isLocalScDiffeo_p U U' := L.baseOf hcov _ _ U.1 U'.1 (L.idx_spec hcov U) (L.idx_spec hcov U') _ _

end Structure

theorem hasCentredUniformizers (hU : S.HasUniformizers) (hcent : ∀ β, ∀ Ψ ∈ S.F β, Ψ.toUniformizer.IsCentredAt β) : HasCentredUniformizers S := fun z => by
  induction z using Quotient.inductionOn with | h β => ?_
  obtain ⟨Ψ, hΨ⟩ := hU β
  obtain ⟨o, ho, hf⟩ := hcent β Ψ hΨ
  exact ⟨⟨Ψ, β, hΨ⟩, o, hf, congrArg C.toGroupoidStr.π ho⟩

/-- **`∫D → C` is a proper polyfold covering functor** (Definition 17.8.13), over the given polyfold structure `S` of `C`. Hypotheses: every object `β` has a uniformizer in `F(β)`, all uniformizers in `F(β)` are
centred at `β`, the sets `D(α)` are not empty, and `D` is locally trivial along the uniformizers (`L`). -/
def coveringFunctor [∀ α, Nonempty (D.V α)] (hU : S.HasUniformizers) (hcent : ∀ β, ∀ Ψ ∈ S.F β, Ψ.toUniformizer.IsCentredAt β) :
    ProperPolyfoldCoveringFunctor (L.total (S.hasCoveringUniformizers_of_hasUniformizers hU)) C where
  P := L.totalProj _
  isProperCovering := L.isProperCoveringGCT _ (hasCentredUniformizers hU hcent)
  S := L.coveringStructure _ hcent

/-- Every object of `C` has a proper covering uniformizer in the structure of `coveringFunctor`. -/
theorem coveringFunctor_nonempty [∀ α, Nonempty (D.V α)] (hU : S.HasUniformizers) (hcent : ∀ β, ∀ Ψ ∈ S.F β, Ψ.toUniformizer.IsCentredAt β) (β : C.Obj) :
    ((L.coveringFunctor hU hcent).S.toC.F β).Nonempty := by
  obtain ⟨Ψ, hΨ⟩ := hU β
  have h : Ψ ∈ (L.coveringConstruction (S.hasCoveringUniformizers_of_hasUniformizers hU)).toUniformizerConstruction.F β := L.coveringConstruction_F _ hcent β ▸ hΨ
  obtain ⟨U, h, -⟩ := h
  exact ⟨U, h⟩

end LocalSystem

end SFT
