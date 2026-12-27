import SFT.Lift.CoveringPolyfold
import Polyfold.Chapter17.ProperCoveringModelRestrict
import Polyfold.Chapter17.PolyfoldLevels

/-!
# The polyfold structure of the category of elements

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (2021), Definitions 17.1.3, 17.1.6 and 17.1.8. In the situation of `LocalSystem` (a polyfold structure `S` of `C`, a functor `D` to finite sets, equivariant and
locally constant bijections `T_x : Sh Ψ → D(Ψ(x))`) the category `∫D` has a polyfold structure. No uniformizer of `S` needs a centre here.

* **`LocalSystem.sheet Ψ d`**: the local uniformizer `Ψ_d : G_d ⋉ O → ∫D`, `x ↦ (Ψ(x), T_x d)`, with `G_d` the stabilizer of `d ∈ Sh Ψ`.
* `LocalSystem.STr`: the transition set of `Ψ_d` and `Ψ'_{d'}`; it is the open and closed subset `{a : tr a d = d'}` of `M(Ψ, Ψ')` (`sheetEquiv`), with the induced M-polyfold structure (`sheetPolyfold`).
* **`LocalSystem.totalPolyfold`**: the polyfold structure of `∫D` with `F(α, e) = {Ψ_d : Ψ ∈ F(α), Ψ_d(x) = (α, e) for some x}`. A uniformizer of `∫D` may come from several pairs `(Ψ, d)`; one pair is chosen.
* `totalPolyfold_hasUniformizers`, **`totalPolyfold_isTame`**, **`degIndex_totalPolyfold`**: every object has a uniformizer if this holds for `C`, the structure is tame if `S` is, and the degeneracy index of `(α, e)` is that of `α`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology TopologicalSpace
open Polyfold Polyfold.EpGroupoid.Examples

noncomputable section

universe u

namespace SFT

namespace LocalSystem

/-! ## 1. Open subsets of M-polyfolds -/

section OpenSubsets

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : MPolyfold X} {Q : MPolyfold Y}

/-- The inclusion of an open subset is a local sc-diffeomorphism. -/
theorem isLocalScDiffeo_val {A : Set Y} [ParacompactSpace A] (hA : IsOpen A) (hs : Q.IsSubMPolyfold A) : (MPolyfold.subPolyfold hs).IsLocalScDiffeo Q (Subtype.val : A → Y) := fun a => by
  classical
  let g : Y → A := fun y => if h : y ∈ A then ⟨y, h⟩ else a
  have hg : ∀ y ∈ A, (g y : Y) = y := fun y hy => by simp only [g, dif_pos hy]
  refine ⟨univ, A, g, mem_univ _, MPolyfold.subPolyfold_inclusion_isScSmooth hs, ?_, fun x _ => x.2, fun _ _ => mem_univ _, fun x _ => Subtype.ext (hg x.1 x.2), hg⟩
  exact MPolyfold.isScSmoothOn_subPolyfold_of_val hs ((MPolyfold.isScSmoothMap_id.mono hA (subset_univ _)).congr fun y hy => (hg y hy).symm)

end OpenSubsets

variable {C : GCT.{u}} {S : C.PolyfoldConstruction} {D : FiberFunctor C.toGroupoidalCategory} (L : LocalSystem S D)

/-! ## 2. The local uniformizers `Ψ_d` -/

/-- The functor `Ψ_d : G_d ⋉ O → ∫D`, `x ↦ (Ψ(x), T_x d)`, `(g, x) ↦ (Ψ(g, x), T_x d)`. -/
def sheetHat (Ψ : S.Unif) (d : L.Sh Ψ) : GroupoidFunctor (GroupoidStr.translation (MulAction.stabilizer Ψ.1.G d) Ψ.1.O) D.groupoid where
  obj := L.pt Ψ d
  mor p := (L.hat Ψ).mor (p.1.1, (d, p.2))
  src_mor _ := rfl
  tgt_mor p := by
    refine ((L.hat Ψ).tgt_mor (p.1.1, (d, p.2))).trans ?_
    change L.pt Ψ (p.1.1 • d) (p.1.1 • p.2) = _
    rw [show p.1.1 • d = d from p.1.2]; rfl
  mor_comp p r h := by
    refine (L.hat Ψ).mor_comp (p.1.1, (d, p.2)) (r.1.1, (d, r.2)) ?_
    exact Prod.ext (show r.1.1 • d = d from r.1.2).symm h
  mor_unit x := (L.hat Ψ).mor_unit (d, x)

/-- **The local uniformizer `Ψ_d : G_d ⋉ O → ∫D`** (Definition 17.1.3) for `d ∈ Sh Ψ`, with `G_d` the stabilizer of `d`. -/
def sheet (hcov : S.HasCoveringUniformizers) (Ψ : S.Unif) (d : L.Sh Ψ) : (L.total hcov).LocalUniformizer where
  O := Ψ.1.O
  P := Ψ.1.P
  G := MulAction.stabilizer Ψ.1.G d
  smooth_smul g := Ψ.1.smooth_smul g.1
  functor := L.sheetHat Ψ d
  injective_obj _ _ h := (pt_injective h).2
  full := (GroupoidFunctor.full_iff _).2 fun x x' b hs ht => by
    obtain ⟨g, hg, h⟩ := L.exists_hat_mor (p := (d, x)) (p' := (d, x')) hs ht
    exact ⟨(⟨g, congrArg Prod.fst hg⟩, x), rfl, congrArg Prod.snd hg, h⟩
  faithful := (GroupoidFunctor.faithful_iff _).2 fun p r hs _ h => by
    have h1 : p.2 = r.2 := hs
    have h2 : (p.1.1, p.2) = (r.1.1, r.2) := Ψ.1.toUniformizer.mor_injective (congrArg (fun b : D.EMor => b.φ) h)
    exact Prod.ext (Subtype.ext (congrArg (fun r : Ψ.1.G × Ψ.1.O => r.1) h2)) h1
  isOpenEmbedding_orbitMap := by
    let _ := L.topE
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ((L.continuous_q Ψ d).quotient_lift _) (fun z z' h => ?_) fun W hW => ?_
    · induction z using Quotient.inductionOn with | h x => ?_
      induction z' using Quotient.inductionOn with | h x' => ?_
      obtain ⟨b, hs, ht⟩ := D.groupoid.π_eq_π_iff.1 h
      obtain ⟨g, hg, -⟩ := L.exists_hat_mor (p := (d, x)) (p' := (d, x')) hs ht
      exact (GroupoidStr.π_eq_π_iff _).2 ⟨(⟨g, congrArg Prod.fst hg⟩, x), rfl, congrArg Prod.snd hg⟩
    · have h : (L.sheetHat Ψ d).orbitMap '' W = L.q Ψ d '' {x | (GroupoidStr.translation (MulAction.stabilizer Ψ.1.G d) Ψ.1.O).π x ∈ W} := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          induction z using Quotient.inductionOn with | h x => exact ⟨x, hz, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨_, hx, rfl⟩
      exact h ▸ L.isOpenMap_q Ψ d _ (hW.preimage continuous_quot_mk)

@[simp] theorem sheet_obj (hcov : S.HasCoveringUniformizers) (Ψ : S.Unif) (d : L.Sh Ψ) (x : Ψ.1.O) : (L.sheet hcov Ψ d).obj x = L.pt Ψ d x := rfl

/-! ## 3. The transition sets of the `Ψ_d` -/

section Transitions

variable (Ψ Ψ' Ψ'' : S.Unif) (d : L.Sh Ψ) (d' : L.Sh Ψ') (d'' : L.Sh Ψ'')

/-- The transition set of `Ψ_d` and `Ψ'_{d'}`. -/
def STr : Type u := D.groupoid.TransitionSet (L.pt Ψ d) (L.pt Ψ' d')

/-- The elements `a` of `M(Ψ, Ψ')` with `tr a d = d'`. -/
def trSet : Set (S.Tr Ψ Ψ') := (fun a => L.tr a d) ⁻¹' {d'}

theorem isOpen_trSet : IsOpen (L.trSet Ψ Ψ' d d') := (L.isLocallyConstant_tr d).isOpen_fiber d'

theorem isClosed_trSet : IsClosed (L.trSet Ψ Ψ' d d') := (L.isLocallyConstant_tr d).isClosed_fiber d'

instance : ParacompactSpace (L.trSet Ψ Ψ' d d') := (L.isClosed_trSet Ψ Ψ' d d').isClosedEmbedding_subtypeVal.paracompactSpace

theorem isSub_trSet : (S.transPolyfold Ψ Ψ').IsSubMPolyfold (L.trSet Ψ Ψ' d d') := MPolyfold.isSubMPolyfold_of_isOpen' (L.isOpen_trSet Ψ Ψ' d d')

variable {L Ψ Ψ' d d'} in
/-- The underlying element of `M(Ψ, Ψ')`. -/
def STr.base (b : L.STr Ψ Ψ' d d') : S.Tr Ψ Ψ' := S.toTr ⟨b.src, b.mor.φ, b.tgt, b.mor.2.symm.trans (congrArg D.base b.src_mor), congrArg D.base b.tgt_mor⟩

variable {L Ψ Ψ' d d'} in
theorem STr.tr_base (b : L.STr Ψ Ψ' d d') : L.tr b.base d = d' := by
  refine L.tr_eq_iff.2 (Eq.trans ?_ b.tgt_mor)
  exact FiberFunctor.act_congr rfl b.src_mor.symm _ b.mor.2

/-- **The transition set of `Ψ_d` and `Ψ'_{d'}` is the set of the `a ∈ M(Ψ, Ψ')` with `tr a d = d'`.** -/
def sheetEquiv : L.trSet Ψ Ψ' d d' ≃ L.STr Ψ Ψ' d d' where
  toFun a := ⟨a.1.src, ⟨(a.1.mor, L.pt Ψ d a.1.src), a.1.src_mor.symm⟩, a.1.tgt, rfl, L.tr_eq_iff.1 a.2⟩
  invFun b := ⟨b.base, b.tr_base⟩
  left_inv _ := rfl
  right_inv b := GroupoidStr.TransitionSet.ext rfl (FiberFunctor.EMor.ext rfl b.src_mor.symm) rfl

instance : TopologicalSpace (L.STr Ψ Ψ' d d') := TopologicalSpace.induced (L.sheetEquiv Ψ Ψ' d d').symm inferInstance

/-- `sheetEquiv` as a homeomorphism. -/
def sheetHomeomorph : L.trSet Ψ Ψ' d d' ≃ₜ L.STr Ψ Ψ' d d' := (Equiv.toHomeomorphOfIsInducing (L.sheetEquiv Ψ Ψ' d d').symm ⟨rfl⟩).symm

instance : T2Space (L.STr Ψ Ψ' d d') := (L.sheetHomeomorph Ψ Ψ' d d').symm.isEmbedding.t2Space

instance : ParacompactSpace (L.STr Ψ Ψ' d d') := (L.sheetHomeomorph Ψ Ψ' d d').symm.isClosedEmbedding.paracompactSpace

/-- **The M-polyfold structure of the transition set of `Ψ_d` and `Ψ'_{d'}`**: that of the open subset `{a : tr a d = d'}` of `M(Ψ, Ψ')`. -/
def sheetPolyfold : MPolyfold (L.STr Ψ Ψ' d d') := (MPolyfold.subPolyfold (L.isSub_trSet Ψ Ψ' d d')).transport (L.sheetHomeomorph Ψ Ψ' d d')

theorem sheet_isLocalScDiffeo_base : (L.sheetPolyfold Ψ Ψ' d d').IsLocalScDiffeo (S.transPolyfold Ψ Ψ') STr.base :=
  (isLocalScDiffeo_val (L.isOpen_trSet Ψ Ψ' d d') (L.isSub_trSet Ψ Ψ' d d')).comp (MPolyfold.isLocalScDiffeo_transport_symm _ (L.sheetHomeomorph Ψ Ψ' d d'))

/-- **Definition 17.1.8 (a)** for `s`. -/
theorem sheet_isLocalScDiffeo_src : (L.sheetPolyfold Ψ Ψ' d d').IsLocalScDiffeo Ψ.1.P fun b : L.STr Ψ Ψ' d d' => b.src := (S.isLocalScDiffeo_trSrc Ψ Ψ').comp (L.sheet_isLocalScDiffeo_base Ψ Ψ' d d')

/-- **Definition 17.1.8 (a)** for `t`. -/
theorem sheet_isLocalScDiffeo_tgt : (L.sheetPolyfold Ψ Ψ' d d').IsLocalScDiffeo Ψ'.1.P fun b : L.STr Ψ Ψ' d d' => b.tgt := (S.isLocalScDiffeo_trTgt Ψ Ψ').comp (L.sheet_isLocalScDiffeo_base Ψ Ψ' d d')

variable {L Ψ Ψ' d d'} in
/-- A map to the transition set is sc-smooth if its composition with the inclusion into `M(Ψ, Ψ')` is sc-smooth. -/
theorem isScSmoothMap_sheet_of_base {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {f : X → L.STr Ψ Ψ' d d'}
    (h : P.IsScSmoothMap (S.transPolyfold Ψ Ψ') fun x => (f x).base) : P.IsScSmoothMap (L.sheetPolyfold Ψ Ψ' d d') f := by
  have h3 : P.IsScSmoothMap (MPolyfold.subPolyfold (L.isSub_trSet Ψ Ψ' d d')) fun x => ⟨(f x).base, (f x).tr_base⟩ := MPolyfold.isScSmoothOn_subPolyfold_of_val _ h
  exact ((MPolyfold.isScSmoothMap_transport _ (L.sheetHomeomorph Ψ Ψ' d d')).comp h3).congr fun x _ => (L.sheetEquiv Ψ Ψ' d d').apply_symm_apply (f x)

/-- **Definition 17.1.8 (b)** for the unit map. -/
theorem sheet_isScSmoothMap_unit : Ψ.1.P.IsScSmoothMap (L.sheetPolyfold Ψ Ψ d d) fun x => (GroupoidStr.TransitionSet.unit x : D.groupoid.TransitionSet (L.pt Ψ d) (L.pt Ψ d)) :=
  isScSmoothMap_sheet_of_base (f := fun x => (GroupoidStr.TransitionSet.unit x : D.groupoid.TransitionSet (L.pt Ψ d) (L.pt Ψ d))) (S.isScSmoothMap_trUnit Ψ)

/-- **Definition 17.1.8 (b)** for the inversion. -/
theorem sheet_isScSmoothMap_inv : (L.sheetPolyfold Ψ Ψ' d d').IsScSmoothMap (L.sheetPolyfold Ψ' Ψ d' d) fun b => GroupoidStr.TransitionSet.inv b :=
  isScSmoothMap_sheet_of_base (f := fun b : L.STr Ψ Ψ' d d' => GroupoidStr.TransitionSet.inv b) ((S.isScSmoothMap_trInv Ψ Ψ').comp (L.sheet_isLocalScDiffeo_base Ψ Ψ' d d').isScSmoothMap)

/-- **Definition 17.1.8 (c)** for the multiplication. -/
theorem sheet_isScSmoothMap_mul : MPolyfold.IsScSmoothOnFibredProduct (L.sheetPolyfold Ψ' Ψ'' d' d'') (L.sheetPolyfold Ψ Ψ' d d') (L.sheetPolyfold Ψ Ψ'' d d'')
    (L.sheet_isLocalScDiffeo_src Ψ' Ψ'' d' d'') (L.sheet_isLocalScDiffeo_tgt Ψ Ψ' d d').isScSmoothMap fun x => GroupoidStr.TransitionSet.mul x := by
  let P₁ := L.sheetPolyfold Ψ' Ψ'' d' d''
  let P₂ := L.sheetPolyfold Ψ Ψ' d d'
  let _ := MPolyfold.paracompactSpace_prod P₁ P₂
  let _ := (P₁.prod P₂).paracompactSpace_subtype (MPolyfold.fibredProduct (fun a : L.STr Ψ' Ψ'' d' d'' => a.src) (fun a : L.STr Ψ Ψ' d d' => a.tgt))
  let _ := MPolyfold.paracompactSpace_prod (S.transPolyfold Ψ' Ψ'') (S.transPolyfold Ψ Ψ')
  let _ := ((S.transPolyfold Ψ' Ψ'').prod (S.transPolyfold Ψ Ψ')).paracompactSpace_subtype (MPolyfold.fibredProduct (fun a : S.Tr Ψ' Ψ'' => a.src) (fun a : S.Tr Ψ Ψ' => a.tgt))
  have hF := MPolyfold.isSubMPolyfold_fibredProduct (S.isLocalScDiffeo_trSrc Ψ' Ψ'') (S.isLocalScDiffeo_trTgt Ψ Ψ').isScSmoothMap
  have hF' := MPolyfold.isSubMPolyfold_fibredProduct (L.sheet_isLocalScDiffeo_src Ψ' Ψ'' d' d'') (L.sheet_isLocalScDiffeo_tgt Ψ Ψ' d d').isScSmoothMap
  have hm : (MPolyfold.subPolyfold hF).IsScSmoothMap (S.transPolyfold Ψ Ψ'') fun x => S.toTr (GroupoidStr.TransitionSet.mul x) := S.isScSmoothMap_trMul Ψ Ψ' Ψ''
  let j : MPolyfold.fibredProduct (fun a : L.STr Ψ' Ψ'' d' d'' => a.src) (fun a : L.STr Ψ Ψ' d d' => a.tgt) → MPolyfold.fibredProduct (fun a : S.Tr Ψ' Ψ'' => a.src) (fun a : S.Tr Ψ Ψ' => a.tgt) :=
    fun x => ⟨(x.1.1.base, x.1.2.base), x.2⟩
  have hi := MPolyfold.subPolyfold_inclusion_isScSmooth hF'
  have h1 : (MPolyfold.subPolyfold hF').IsScSmoothMap (S.transPolyfold Ψ' Ψ'') fun x => x.1.1.base :=
    (L.sheet_isLocalScDiffeo_base Ψ' Ψ'' d' d'').isScSmoothMap.comp ((MPolyfold.isScSmoothMap_fst P₁ P₂).comp hi)
  have h2 : (MPolyfold.subPolyfold hF').IsScSmoothMap (S.transPolyfold Ψ Ψ') fun x => x.1.2.base :=
    (L.sheet_isLocalScDiffeo_base Ψ Ψ' d d').isScSmoothMap.comp ((MPolyfold.isScSmoothMap_snd P₁ P₂).comp hi)
  have hj : (MPolyfold.subPolyfold hF').IsScSmoothMap (MPolyfold.subPolyfold hF) j := MPolyfold.isScSmoothOn_subPolyfold_of_val hF (MPolyfold.IsScSmoothOn.prodMk h1 h2)
  change (MPolyfold.subPolyfold hF').IsScSmoothMap (L.sheetPolyfold Ψ Ψ'' d d'') fun x => GroupoidStr.TransitionSet.mul x
  refine isScSmoothMap_sheet_of_base (f := fun x : MPolyfold.fibredProduct (fun a : L.STr Ψ' Ψ'' d' d'' => a.src) (fun a : L.STr Ψ Ψ' d d' => a.tgt) => GroupoidStr.TransitionSet.mul x)
    ((hm.comp hj).congr fun x _ => ?_)
  exact GroupoidStr.TransitionSet.ext rfl (FiberFunctor.groupoid_comp_of (GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt x.2)).1.symm rfl

end Transitions

/-! ## 4. The polyfold structure of `∫D` -/

section Structure

variable (hcov : S.HasCoveringUniformizers)

/-- The pairs `(Ψ, d)`, `d ∈ Sh Ψ`. -/
abbrev Idx : Type (u + 1) := Σ Ψ : S.Unif, L.Sh Ψ

/-- **The uniformizer construction of `∫D`** (Definition 17.1.6): `F(α, e)` consists of the `Ψ_d` with `Ψ ∈ F(α)` and `Ψ_d(x) = (α, e)` for some `x`. -/
def totalF (e : D.EObj) : Set (L.total hcov).LocalUniformizer := {Φ | ∃ i : L.Idx, i.1.1 ∈ S.F e.1 ∧ (∃ x, L.pt i.1 i.2 x = e) ∧ Φ = L.sheet hcov i.1 i.2}

/-- The uniformizers of `∫D`. -/
abbrev TUnif : Type (u + 1) := GCT.Unif (C := L.total hcov) (L.totalF hcov)

theorem exists_sheetIdx (Φ : L.TUnif hcov) : ∃ i : L.Idx, Φ.1 = L.sheet hcov i.1 i.2 := by
  obtain ⟨Φ, e, i, -, -, h⟩ := Φ
  exact ⟨i, h⟩

/-- The pair `(Ψ, d)` chosen for a uniformizer of `∫D`. -/
def sheetIdx (Φ : L.TUnif hcov) : L.Idx := (L.exists_sheetIdx hcov Φ).choose

theorem sheetIdx_spec (Φ : L.TUnif hcov) : Φ.1 = L.sheet hcov (L.sheetIdx hcov Φ).1 (L.sheetIdx hcov Φ).2 := (L.exists_sheetIdx hcov Φ).choose_spec

variable (i j k : L.Idx)

/-- The topology of the transition set of two uniformizers of the form `Ψ_d`. -/
@[instance_reducible]
def stopOf : ∀ Φ Φ' : (L.total hcov).LocalUniformizer, Φ = L.sheet hcov i.1 i.2 → Φ' = L.sheet hcov j.1 j.2 → TopologicalSpace (Φ.Trans Φ')
  | _, _, rfl, rfl => (inferInstance : TopologicalSpace (L.STr i.1 j.1 i.2 j.2))

theorem st2Of : ∀ (Φ Φ' : (L.total hcov).LocalUniformizer) (h : Φ = L.sheet hcov i.1 i.2) (h' : Φ' = L.sheet hcov j.1 j.2), @T2Space (Φ.Trans Φ') (L.stopOf hcov i j Φ Φ' h h')
  | _, _, rfl, rfl => (inferInstance : T2Space (L.STr i.1 j.1 i.2 j.2))

theorem sparaOf : ∀ (Φ Φ' : (L.total hcov).LocalUniformizer) (h : Φ = L.sheet hcov i.1 i.2) (h' : Φ' = L.sheet hcov j.1 j.2), @ParacompactSpace (Φ.Trans Φ') (L.stopOf hcov i j Φ Φ' h h')
  | _, _, rfl, rfl => (inferInstance : ParacompactSpace (L.STr i.1 j.1 i.2 j.2))

/-- The M-polyfold structure of the transition set of two uniformizers of the form `Ψ_d`. -/
def smOf : ∀ (Φ Φ' : (L.total hcov).LocalUniformizer) (h : Φ = L.sheet hcov i.1 i.2) (h' : Φ' = L.sheet hcov j.1 j.2),
    @MPolyfold (Φ.Trans Φ') (L.stopOf hcov i j Φ Φ' h h') (L.st2Of hcov i j Φ Φ' h h') (L.sparaOf hcov i j Φ Φ' h h')
  | _, _, rfl, rfl => L.sheetPolyfold i.1 j.1 i.2 j.2

theorem ssrcOf : ∀ (Φ Φ' : (L.total hcov).LocalUniformizer) (h : Φ = L.sheet hcov i.1 i.2) (h' : Φ' = L.sheet hcov j.1 j.2),
    letI := L.stopOf hcov i j Φ Φ' h h'; letI := L.st2Of hcov i j Φ Φ' h h'; letI := L.sparaOf hcov i j Φ Φ' h h'
    (L.smOf hcov i j Φ Φ' h h').IsLocalScDiffeo Φ.P GroupoidStr.TransitionSet.src
  | _, _, rfl, rfl => L.sheet_isLocalScDiffeo_src i.1 j.1 i.2 j.2

theorem stgtOf : ∀ (Φ Φ' : (L.total hcov).LocalUniformizer) (h : Φ = L.sheet hcov i.1 i.2) (h' : Φ' = L.sheet hcov j.1 j.2),
    letI := L.stopOf hcov i j Φ Φ' h h'; letI := L.st2Of hcov i j Φ Φ' h h'; letI := L.sparaOf hcov i j Φ Φ' h h'
    (L.smOf hcov i j Φ Φ' h h').IsLocalScDiffeo Φ'.P GroupoidStr.TransitionSet.tgt
  | _, _, rfl, rfl => L.sheet_isLocalScDiffeo_tgt i.1 j.1 i.2 j.2

theorem sunitOf : ∀ (Φ : (L.total hcov).LocalUniformizer) (h : Φ = L.sheet hcov i.1 i.2),
    letI := L.stopOf hcov i i Φ Φ h h; letI := L.st2Of hcov i i Φ Φ h h; letI := L.sparaOf hcov i i Φ Φ h h
    Φ.P.IsScSmoothMap (L.smOf hcov i i Φ Φ h h) GroupoidStr.TransitionSet.unit
  | _, rfl => L.sheet_isScSmoothMap_unit i.1 i.2

theorem sinvOf : ∀ (Φ Φ' : (L.total hcov).LocalUniformizer) (h : Φ = L.sheet hcov i.1 i.2) (h' : Φ' = L.sheet hcov j.1 j.2),
    letI := L.stopOf hcov i j Φ Φ' h h'; letI := L.st2Of hcov i j Φ Φ' h h'; letI := L.sparaOf hcov i j Φ Φ' h h'
    letI := L.stopOf hcov j i Φ' Φ h' h; letI := L.st2Of hcov j i Φ' Φ h' h; letI := L.sparaOf hcov j i Φ' Φ h' h
    (L.smOf hcov i j Φ Φ' h h').IsScSmoothMap (L.smOf hcov j i Φ' Φ h' h) GroupoidStr.TransitionSet.inv
  | _, _, rfl, rfl => L.sheet_isScSmoothMap_inv i.1 j.1 i.2 j.2

theorem smulOf : ∀ (Φ Φ' Φ'' : (L.total hcov).LocalUniformizer) (h : Φ = L.sheet hcov i.1 i.2) (h' : Φ' = L.sheet hcov j.1 j.2) (h'' : Φ'' = L.sheet hcov k.1 k.2),
    letI := L.stopOf hcov j k Φ' Φ'' h' h''; letI := L.st2Of hcov j k Φ' Φ'' h' h''; letI := L.sparaOf hcov j k Φ' Φ'' h' h''
    letI := L.stopOf hcov i j Φ Φ' h h'; letI := L.st2Of hcov i j Φ Φ' h h'; letI := L.sparaOf hcov i j Φ Φ' h h'
    letI := L.stopOf hcov i k Φ Φ'' h h''; letI := L.st2Of hcov i k Φ Φ'' h h''; letI := L.sparaOf hcov i k Φ Φ'' h h''
    MPolyfold.IsScSmoothOnFibredProduct (L.smOf hcov j k Φ' Φ'' h' h'') (L.smOf hcov i j Φ Φ' h h') (L.smOf hcov i k Φ Φ'' h h'') (L.ssrcOf hcov j k Φ' Φ'' h' h'')
      (L.stgtOf hcov i j Φ Φ' h h').isScSmoothMap GroupoidStr.TransitionSet.mul
  | _, _, _, rfl, rfl, rfl => L.sheet_isScSmoothMap_mul i.1 j.1 k.1 i.2 j.2 k.2

/-- **The polyfold structure of `∫D`** (Definition 17.1.8). -/
def totalPolyfold : (L.total hcov).PolyfoldConstruction where
  F := L.totalF hcov
  isAt e := by
    rintro _ ⟨i, -, ⟨x, hx⟩, rfl⟩
    exact ⟨x, hx⟩
  topM Φ Φ' := L.stopOf hcov _ _ Φ.1 Φ'.1 (L.sheetIdx_spec hcov Φ) (L.sheetIdx_spec hcov Φ')
  t2M Φ Φ' := L.st2Of hcov _ _ Φ.1 Φ'.1 (L.sheetIdx_spec hcov Φ) (L.sheetIdx_spec hcov Φ')
  paraM Φ Φ' := L.sparaOf hcov _ _ Φ.1 Φ'.1 (L.sheetIdx_spec hcov Φ) (L.sheetIdx_spec hcov Φ')
  M Φ Φ' := L.smOf hcov _ _ Φ.1 Φ'.1 (L.sheetIdx_spec hcov Φ) (L.sheetIdx_spec hcov Φ')
  isLocalScDiffeo_src Φ Φ' := L.ssrcOf hcov _ _ Φ.1 Φ'.1 (L.sheetIdx_spec hcov Φ) (L.sheetIdx_spec hcov Φ')
  isLocalScDiffeo_tgt Φ Φ' := L.stgtOf hcov _ _ Φ.1 Φ'.1 (L.sheetIdx_spec hcov Φ) (L.sheetIdx_spec hcov Φ')
  isScSmoothMap_unit Φ := L.sunitOf hcov _ Φ.1 (L.sheetIdx_spec hcov Φ)
  isScSmoothMap_inv Φ Φ' := L.sinvOf hcov _ _ Φ.1 Φ'.1 (L.sheetIdx_spec hcov Φ) (L.sheetIdx_spec hcov Φ')
  isScSmoothMap_mul Φ Φ' Φ'' := L.smulOf hcov _ _ _ Φ.1 Φ'.1 Φ''.1 (L.sheetIdx_spec hcov Φ) (L.sheetIdx_spec hcov Φ') (L.sheetIdx_spec hcov Φ'')

/-- Every object of `∫D` has a uniformizer if this holds for `C`. -/
theorem totalPolyfold_hasUniformizers (hU : S.HasUniformizers) : (L.totalPolyfold hcov).HasUniformizers := fun e => by
  obtain ⟨Ψ, hΨ⟩ := hU e.1
  obtain ⟨x, hx⟩ := S.isAt _ Ψ hΨ
  obtain ⟨d, hd⟩ := exists_pt (L := L) (Ψ := ⟨Ψ, _, hΨ⟩) (x := x) (e := e) hx.symm
  exact ⟨_, ⟨⟨Ψ, _, hΨ⟩, d⟩, hΨ, ⟨x, hd⟩, rfl⟩

/-- **The polyfold structure of `∫D` is tame if that of `C` is.** -/
theorem totalPolyfold_isTame (hS : S.IsTame) : (L.totalPolyfold hcov).IsTame := by
  rintro e _ ⟨i, hi, -, rfl⟩
  exact hS _ _ hi

variable {hcov} in
/-- `Ψ_d` is a uniformizer of the polyfold structure of `∫D`. -/
theorem exists_sheet_mem (Ψ : S.Unif) (d : L.Sh Ψ) : ∃ e, L.sheet hcov Ψ d ∈ (L.totalPolyfold hcov).F e := by
  obtain ⟨α, hα⟩ := Ψ.2
  obtain ⟨x, rfl⟩ := S.isAt α Ψ.1 hα
  exact ⟨L.pt Ψ d x, ⟨Ψ, d⟩, hα, ⟨x, rfl⟩, rfl⟩

/-- **The degeneracy index of `(α, e)` is that of `α`** (Definition 17.1.30). -/
theorem degIndex_totalPolyfold (e : D.EObj) : (L.totalPolyfold hcov).degIndex e = S.degIndex e.1 := by
  obtain ⟨Ψ, hΨ⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ (C.toGroupoidStr.π e.1))
  obtain ⟨x, hx⟩ := Ψ.1.mem_footprint_iff.1 hΨ
  obtain ⟨φ, h1, h2⟩ := (C.toGroupoidStr.π_eq_π_iff).1 hx.symm
  obtain ⟨d, hd⟩ := exists_pt (L := L) (Ψ := Ψ) (x := x) (e := D.act φ e h1.symm) h2
  have hi : D.groupoid.Isomorphic (L.pt Ψ d x) e := (FiberFunctor.isomorphic_iff.2 ⟨φ, h1.symm, hd.symm⟩).symm
  rw [GCT.PolyfoldConstruction.degIndex_eq Ψ ((C.toGroupoidStr.π_eq_π_iff).1 hx)]
  exact GCT.PolyfoldConstruction.degIndex_eq (S := L.totalPolyfold hcov) ⟨L.sheet hcov Ψ d, L.exists_sheet_mem Ψ d⟩ (q := x) hi

/-- The uniformizers in `F(α, e)` which come from uniformizers with a fixed point over `α` are centred at `(α, e)`. -/
theorem totalPolyfold_isCentredAt (hcent : ∀ β, ∀ Ψ ∈ S.F β, Ψ.toUniformizer.IsCentredAt β) (e : D.EObj) :
    ∀ Φ ∈ (L.totalPolyfold hcov).F e, Φ.toUniformizer.IsCentredAt e := by
  rintro _ ⟨i, hi, ⟨x, hx⟩, rfl⟩
  obtain ⟨o, ho, hf⟩ := hcent _ _ hi
  have h : x = o := i.1.1.injective_obj ((congrArg D.base hx).trans ho.symm)
  exact ⟨x, hx, fun g => h ▸ hf g.1⟩

end Structure

end LocalSystem

end SFT
