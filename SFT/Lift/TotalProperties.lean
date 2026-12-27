import SFT.Lift.CoveringExamples
import Polyfold.Chapter10.EquivalenceZhou
import Polyfold.Chapter17.ModelPropertiesExamples
import Polyfold.Chapter17.BundleModelStructure

/-!
# The Zhou condition and effectivity for the category of elements

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (2021), Definitions 7.2.1, 7.4.5 and 17.1.22, Proposition 10.1.17. In the situation of `LocalSystem` the category `∫D` has a polyfold structure
(`LocalSystem.totalPolyfold`). Here it is shown that it satisfies the Zhou condition if `C` does, and that it is effective if `C` is.

* **`isZhou_of_isLocalScDiffeo`**, **`isEffective_of_injective`**: let `F : X → Y` be an sc-smooth functor of ep-groupoids which is a local sc-diffeomorphism on the objects. If `Y` satisfies the Zhou condition,
  so does `X`. If `Y` is effective and `F` is injective on the isotropy groups, `X` is effective. No surjectivity on the objects is needed.
* `isZhou_modelEP`, `isEffective_modelEP`: if `S` has one of the two properties, then so has the model of every family of uniformizers, also if the family does not cover `|C|`.
* **`LocalSystem.Choice.polyfold`**: the polyfold structure of `∫D` for any choice of a pair `(Ψ, d)` for each uniformizer; `totalPolyfold` is the case of `defaultChoice`
  (`polyfold_defaultChoice`). `LocalSystem.exists_choice`: the pairs can be chosen in a given set of pairs whenever this is possible.
* `LocalSystem.Choice.downFunctor`: the functor from a model of `∫D` to a model of `C`.
* **`LocalSystem.totalPolyfold_isZhou`**, **`LocalSystem.totalPolyfold_isEffective`**, and the same for every choice (`Choice.isZhou`, `Choice.isEffective`). The fibres of `D` may be empty.
* `reflectionTotal_isZhou`, `reflectionTotal_isEffective`: an example.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology TopologicalSpace
open Polyfold Polyfold.EpGroupoid.Examples

noncomputable section

universe u v

namespace SFT

/-! ## 1. Functors which are local sc-diffeomorphisms on the objects -/

section Functors

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor]
  {Obj' Mor' : Type v} [TopologicalSpace Obj'] [T2Space Obj'] [ParacompactSpace Obj'] [TopologicalSpace Mor'] [T2Space Mor'] [ParacompactSpace Mor']
  {X : EpGroupoid Obj Mor} {Y : EpGroupoid Obj' Mor'} {F : EpFunctor X Y}

/-- **The Zhou condition passes to the source of a functor which is a local sc-diffeomorphism on the objects.** -/
theorem isZhou_of_isLocalScDiffeo (hd : X.PObj.IsLocalScDiffeo Y.PObj F.obj) (hY : Y.IsZhou) : X.IsZhou := by
  intro x' g hg
  have hxS : X.PObj.smoothVal x' ∈ X.PObj.smoothSet := X.PObj.smoothVal_mem x'
  have hFxS : F.obj (X.PObj.smoothVal x') ∈ Y.PObj.smoothSet := (hd.mem_smoothSet_iff _).2 hxS
  rw [EpGroupoid.mem_trivialSubgroup, ← F.isotropyHom_mem_trivialSet_iff hd]
  refine hY (Y.PObj.smoothMk _ hFxS) (F.isotropyHom _ g) fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := hd.tangentFiber_subset_image (X.PObj.smoothIncl x' 1) (Y.PObj.smoothIncl (Y.PObj.smoothMk _ hFxS) 1) rfl hb
  have hg1 : g.val ∈ X.PMor.levelSet 1 := (X.mem_levelSet_src_iff _ 1).1 (by rw [g.src_val]; exact mem_iInter.1 hxS 1)
  have hab : X.PObj.levelVal 1 (X.PObj.tangentProj a) = X.src g.val := by
    rw [g.src_val, ha]
    rfl
  change Y.tangentMor (F.mor g.val) (F.tangent.obj a) = F.tangent.obj a
  rw [F.tangentMor_mor hg1 hab, hg a ha]

/-- **Effectivity passes to the source of a functor which is a local sc-diffeomorphism on the objects and injective on the isotropy groups.** -/
theorem isEffective_of_injective (hd : X.PObj.IsLocalScDiffeo Y.PObj F.obj) (hi : ∀ x, Injective (F.isotropyHom x)) (hY : Y.IsEffective) : X.IsEffective := by
  rw [X.isEffective_iff_trivialSubgroup_eq_bot]
  refine fun x => (Subgroup.eq_bot_iff_forall _).2 fun g hg => hi x ?_
  rw [map_one]
  refine (Subgroup.eq_bot_iff_forall _).1 (Y.isEffective_iff_trivialSubgroup_eq_bot.1 hY (F.obj x)) _ ?_
  rw [EpGroupoid.mem_trivialSubgroup] at hg ⊢
  exact (F.isotropyHom_mem_trivialSet_iff hd g).2 hg

end Functors

/-! ## 2. Families of uniformizers which need not cover -/

section Families

variable {C : GCT.{u}} {S : C.PolyfoldConstruction}

/-- The functor from the model of a family of uniformizers to the model of a larger family. -/
def familyFunctor {ι κ : Type u} (Ψ : κ → S.Unif) (f : ι → κ) : EpFunctor (S.modelEP (Ψ ∘ f)).X (S.modelEP Ψ).X where
  obj x := ⟨f x.1, x.2⟩
  mor a := ⟨(f a.1.1, f a.1.2), a.2⟩
  src_mor _ := rfl
  tgt_mor _ := rfl
  mor_comp a b h := by
    obtain ⟨⟨j', k⟩, a⟩ := a
    obtain ⟨⟨i, j⟩, b⟩ := b
    have hc : C.toGroupoidStr.src a.mor = C.toGroupoidStr.tgt b.mor := by
      rw [a.src_mor, b.tgt_mor]
      exact congrArg (S.modelObjMap (Ψ ∘ f)) h
    have h1 : (S.modelEP (Ψ ∘ f)).X.comp ⟨(j', k), a⟩ ⟨(i, j), b⟩ = ⟨(i, k), GroupoidStr.TransitionSet.comp a b hc⟩ :=
      GCT.PolyfoldConstruction.modelGroupoid_comp_of (S := S) (Ψ := Ψ ∘ f) a b hc
    rw [h1]
    exact (GCT.PolyfoldConstruction.modelGroupoid_comp_of (S := S) (Ψ := Ψ) (i := f i) (j := f j) (j' := f j') (k := f k) a b hc).symm
  mor_unit _ := rfl
  isScSmoothMap_obj := MPolyfold.isScSmoothMap_sigmaMap (R := fun j => (Ψ j).1.P) (σ := f) _ (g := fun _ x => x) fun _ => MPolyfold.isScSmoothMap_id
  isScSmoothMap_mor := MPolyfold.isScSmoothMap_sigmaMap (R := fun p : κ × κ => S.transPolyfold (Ψ p.1) (Ψ p.2)) (σ := fun p : ι × ι => (f p.1, f p.2)) _ (g := fun _ x => x)
    fun _ => MPolyfold.isScSmoothMap_id

theorem isLocalScDiffeo_familyFunctor {ι κ : Type u} (Ψ : κ → S.Unif) (f : ι → κ) : (S.modelEP (Ψ ∘ f)).X.PObj.IsLocalScDiffeo (S.modelEP Ψ).X.PObj (familyFunctor Ψ f).obj :=
  MPolyfold.isLocalScDiffeo_sigmaMap (R := fun j => (Ψ j).1.P) (σ := f) _ (g := fun _ x => x) fun _ => MPolyfold.isLocalScDiffeo_id

theorem familyFunctor_injective_isotropy {ι κ : Type u} (Ψ : κ → S.Unif) (f : ι → κ) (x) : Injective ((familyFunctor Ψ f).isotropyHom x) := by
  rintro ⟨⟨⟨i, j⟩, a⟩, h1, h2⟩ ⟨⟨⟨i', j'⟩, a'⟩, h1', h2'⟩ h
  obtain ⟨k, x⟩ := x
  obtain rfl : i = k := congrArg Sigma.fst h1
  obtain rfl : j = i := congrArg Sigma.fst h2
  obtain rfl : i' = j := congrArg Sigma.fst h1'
  obtain rfl : j' = i' := congrArg Sigma.fst h2'
  have h3 := congrArg GroupoidStr.Isotropy.val h
  have h4 : a = a' := eq_of_heq (Sigma.mk.inj h3).2
  subst h4
  rfl

/-- **The Zhou condition holds for the model of every family of uniformizers**, also if the family does not cover `|C|`. -/
theorem isZhou_modelEP (hS : S.IsZhou) {ι : Type u} (Ψ : ι → S.Unif) : (S.modelEP Ψ).X.IsZhou := by
  have hS' := hS
  obtain ⟨c, -⟩ := hS'
  let c' : S.CoveringFamily := ⟨ι ⊕ c.ι, Sum.elim Ψ c.Ψ, eq_univ_of_forall fun z => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (c.cover.symm ▸ mem_univ z)
    exact mem_iUnion.2 ⟨Sum.inr i, hi⟩⟩
  exact isZhou_of_isLocalScDiffeo (isLocalScDiffeo_familyFunctor c'.Ψ (Sum.inl : ι → c'.ι)) (hS.model c')

/-- **The model of every family of uniformizers is effective** if `S` is, also if the family does not cover `|C|`. -/
theorem isEffective_modelEP (hS : S.IsEffective) {ι : Type u} (Ψ : ι → S.Unif) : (S.modelEP Ψ).X.IsEffective := by
  have hS' := hS
  obtain ⟨c, -⟩ := hS'
  let c' : S.CoveringFamily := ⟨ι ⊕ c.ι, Sum.elim Ψ c.Ψ, eq_univ_of_forall fun z => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (c.cover.symm ▸ mem_univ z)
    exact mem_iUnion.2 ⟨Sum.inr i, hi⟩⟩
  exact isEffective_of_injective (isLocalScDiffeo_familyFunctor c'.Ψ (Sum.inl : ι → c'.ι)) (familyFunctor_injective_isotropy c'.Ψ (Sum.inl : ι → c'.ι)) (hS.model c')

end Families

namespace LocalSystem

variable {C : GCT.{u}} {S : C.PolyfoldConstruction} {D : FiberFunctor C.toGroupoidalCategory} (L : LocalSystem S D) (hcov : S.HasCoveringUniformizers)

/-! ## 3. The polyfold structure for a choice of pairs -/

/-- A choice of a pair `(Ψ, d)` with `Φ = Ψ_d` for each uniformizer `Φ` of `∫D`. -/
structure Choice where
  /-- The pair `(Ψ, d)`. -/
  idx : L.TUnif hcov → L.Idx
  spec : ∀ Φ, Φ.1 = L.sheet hcov (idx Φ).1 (idx Φ).2

/-- The choice in the definition of `totalPolyfold`. -/
def defaultChoice : L.Choice hcov := ⟨L.sheetIdx hcov, L.sheetIdx_spec hcov⟩

/-- **The pairs can be chosen in a given set `A` of pairs whenever this is possible.** -/
theorem exists_choice (A : Set L.Idx) : ∃ c : L.Choice hcov, ∀ Φ, (∃ i ∈ A, Φ.1 = L.sheet hcov i.1 i.2) → c.idx Φ ∈ A := by
  have key : ∀ Φ : L.TUnif hcov, ∃ i : L.Idx, Φ.1 = L.sheet hcov i.1 i.2 ∧ ((∃ i ∈ A, Φ.1 = L.sheet hcov i.1 i.2) → i ∈ A) := fun Φ => by
    by_cases h : ∃ i ∈ A, Φ.1 = L.sheet hcov i.1 i.2
    · obtain ⟨i, hi, e⟩ := h; exact ⟨i, e, fun _ => hi⟩
    · exact ⟨L.sheetIdx hcov Φ, L.sheetIdx_spec hcov Φ, fun h' => absurd h' h⟩
  choose f hf using key
  exact ⟨⟨f, fun Φ => (hf Φ).1⟩, fun Φ => (hf Φ).2⟩

variable {L hcov} (c : L.Choice hcov)

/-- **The polyfold structure of `∫D`** (Definition 17.1.8) for a choice of pairs. The category, its topology and the set of uniformizers do not depend on the choice. -/
def Choice.polyfold : (L.total hcov).PolyfoldConstruction where
  F := L.totalF hcov
  isAt := (L.totalPolyfold hcov).isAt
  topM Φ Φ' := L.stopOf hcov _ _ Φ.1 Φ'.1 (c.spec Φ) (c.spec Φ')
  t2M Φ Φ' := L.st2Of hcov _ _ Φ.1 Φ'.1 (c.spec Φ) (c.spec Φ')
  paraM Φ Φ' := L.sparaOf hcov _ _ Φ.1 Φ'.1 (c.spec Φ) (c.spec Φ')
  M Φ Φ' := L.smOf hcov _ _ Φ.1 Φ'.1 (c.spec Φ) (c.spec Φ')
  isLocalScDiffeo_src Φ Φ' := L.ssrcOf hcov _ _ Φ.1 Φ'.1 (c.spec Φ) (c.spec Φ')
  isLocalScDiffeo_tgt Φ Φ' := L.stgtOf hcov _ _ Φ.1 Φ'.1 (c.spec Φ) (c.spec Φ')
  isScSmoothMap_unit Φ := L.sunitOf hcov _ Φ.1 (c.spec Φ)
  isScSmoothMap_inv Φ Φ' := L.sinvOf hcov _ _ Φ.1 Φ'.1 (c.spec Φ) (c.spec Φ')
  isScSmoothMap_mul Φ Φ' Φ'' := L.smulOf hcov _ _ _ Φ.1 Φ'.1 Φ''.1 (c.spec Φ) (c.spec Φ') (c.spec Φ'')

variable (L hcov) in
theorem polyfold_defaultChoice : (L.defaultChoice hcov).polyfold = L.totalPolyfold hcov := rfl

theorem Choice.hasUniformizers (hU : S.HasUniformizers) : c.polyfold.HasUniformizers := L.totalPolyfold_hasUniformizers hcov hU

theorem Choice.isTame (hS : S.IsTame) : c.polyfold.IsTame := L.totalPolyfold_isTame hcov hS

theorem Choice.sheet_mem (Ψ : S.Unif) (d : L.Sh Ψ) : ∃ e, L.sheet hcov Ψ d ∈ c.polyfold.F e := L.exists_sheet_mem Ψ d

theorem Choice.hasCoveringUniformizers : c.polyfold.HasCoveringUniformizers := by
  refine eq_univ_of_forall fun z => ?_
  induction z using Quotient.inductionOn with | h e => ?_
  obtain ⟨Ψ, hΨ⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ (C.toGroupoidStr.π e.1))
  obtain ⟨x, hx⟩ := Ψ.1.mem_footprint_iff.1 hΨ
  obtain ⟨φ, h1, h2⟩ := (C.toGroupoidStr.π_eq_π_iff).1 hx.symm
  obtain ⟨d, hd⟩ := exists_pt (L := L) (Ψ := Ψ) (x := x) (e := D.act φ e h1.symm) h2
  have hi : D.groupoid.Isomorphic (L.pt Ψ d x) e := (FiberFunctor.isomorphic_iff.2 ⟨φ, h1.symm, hd.symm⟩).symm
  exact mem_iUnion.2 ⟨⟨L.sheet hcov Ψ d, L.exists_sheet_mem Ψ d⟩, GCT.LocalUniformizer.mem_footprint_iff _ |>.2 ⟨x, (GroupoidStr.π_eq_π_iff _).2 hi⟩⟩

/-! ## 4. The functor to the model of `C` -/

section Down

variable (L hcov) (i j k : L.Idx)

/-- The identity of `O`, as a map from the domain of a uniformizer `Φ = Ψ_d` to that of `Ψ`. -/
def downO : ∀ Φ : (L.total hcov).LocalUniformizer, Φ = L.sheet hcov i.1 i.2 → Φ.O → i.1.1.O
  | _, rfl => fun x => x

/-- The map of the transition sets of `Φ = Ψ_d`, `Φ' = Ψ'_{d'}` to `M(Ψ, Ψ')`. -/
def downTr : ∀ Φ Φ' : (L.total hcov).LocalUniformizer, Φ = L.sheet hcov i.1 i.2 → Φ' = L.sheet hcov j.1 j.2 → Φ.Trans Φ' → S.Tr i.1 j.1
  | _, _, rfl, rfl => fun b => STr.base (L := L) (d := i.2) (d' := j.2) b

theorem isLocalScDiffeo_downO : ∀ (Φ : (L.total hcov).LocalUniformizer) (h : Φ = L.sheet hcov i.1 i.2), Φ.P.IsLocalScDiffeo i.1.1.P (L.downO hcov i Φ h)
  | _, rfl => MPolyfold.isLocalScDiffeo_id

theorem isLocalScDiffeo_downTr : ∀ (Φ Φ' : (L.total hcov).LocalUniformizer) (h : Φ = L.sheet hcov i.1 i.2) (h' : Φ' = L.sheet hcov j.1 j.2),
    letI := L.stopOf hcov i j Φ Φ' h h'; letI := L.st2Of hcov i j Φ Φ' h h'; letI := L.sparaOf hcov i j Φ Φ' h h'
    (L.smOf hcov i j Φ Φ' h h').IsLocalScDiffeo (S.transPolyfold i.1 j.1) (L.downTr hcov i j Φ Φ' h h')
  | _, _, rfl, rfl => L.sheet_isLocalScDiffeo_base i.1 j.1 i.2 j.2

theorem src_downTr : ∀ (Φ Φ' : (L.total hcov).LocalUniformizer) (h : Φ = L.sheet hcov i.1 i.2) (h' : Φ' = L.sheet hcov j.1 j.2) (b : Φ.Trans Φ'),
    (L.downTr hcov i j Φ Φ' h h' b).src = L.downO hcov i Φ h b.src
  | _, _, rfl, rfl, _ => rfl

theorem tgt_downTr : ∀ (Φ Φ' : (L.total hcov).LocalUniformizer) (h : Φ = L.sheet hcov i.1 i.2) (h' : Φ' = L.sheet hcov j.1 j.2) (b : Φ.Trans Φ'),
    (L.downTr hcov i j Φ Φ' h h' b).tgt = L.downO hcov j Φ' h' b.tgt
  | _, _, rfl, rfl, _ => rfl

theorem mor_downTr : ∀ (Φ Φ' : (L.total hcov).LocalUniformizer) (h : Φ = L.sheet hcov i.1 i.2) (h' : Φ' = L.sheet hcov j.1 j.2) (b : Φ.Trans Φ'),
    (L.downTr hcov i j Φ Φ' h h' b).mor = FiberFunctor.EMor.φ (D := D) b.mor
  | _, _, rfl, rfl, _ => rfl

theorem downTr_injective : ∀ (Φ Φ' : (L.total hcov).LocalUniformizer) (h : Φ = L.sheet hcov i.1 i.2) (h' : Φ' = L.sheet hcov j.1 j.2), Injective (L.downTr hcov i j Φ Φ' h h')
  | _, _, rfl, rfl => fun b b' h => by
    have h1 : (L.sheetEquiv i.1 j.1 i.2 j.2).symm b = (L.sheetEquiv i.1 j.1 i.2 j.2).symm b' := Subtype.ext h
    exact (L.sheetEquiv i.1 j.1 i.2 j.2).symm.injective h1

theorem downTr_unit : ∀ (Φ : (L.total hcov).LocalUniformizer) (h : Φ = L.sheet hcov i.1 i.2) (x : Φ.O),
    L.downTr hcov i i Φ Φ h h (GroupoidStr.TransitionSet.unit x) = GroupoidStr.TransitionSet.unit (L.downO hcov i Φ h x)
  | _, rfl, _ => rfl

end Down

/-- The uniformizer `Ψ` of `C` in the chosen pair `(Ψ, d)`. -/
def Choice.under (Φ : c.polyfold.Unif) : S.Unif := (c.idx Φ).1

/-- The identity of `O`, from the domain of `Φ` to that of `Ψ`. -/
def Choice.toO (Φ : c.polyfold.Unif) : Φ.1.O → (c.under Φ).1.O := L.downO hcov _ _ (c.spec Φ)

/-- The map `(x, (φ, e), y) ↦ (x, φ, y)` of the transition sets. -/
def Choice.toTr (Φ Φ' : c.polyfold.Unif) : c.polyfold.Tr Φ Φ' → S.Tr (c.under Φ) (c.under Φ') := L.downTr hcov _ _ _ _ (c.spec Φ) (c.spec Φ')

theorem Choice.isLocalScDiffeo_toO (Φ : c.polyfold.Unif) : Φ.1.P.IsLocalScDiffeo (c.under Φ).1.P (c.toO Φ) := L.isLocalScDiffeo_downO hcov _ _ (c.spec Φ)

theorem Choice.isLocalScDiffeo_toTr (Φ Φ' : c.polyfold.Unif) : (c.polyfold.transPolyfold Φ Φ').IsLocalScDiffeo (S.transPolyfold (c.under Φ) (c.under Φ')) (c.toTr Φ Φ') :=
  L.isLocalScDiffeo_downTr hcov _ _ _ _ (c.spec Φ) (c.spec Φ')

theorem Choice.src_toTr {Φ Φ' : c.polyfold.Unif} (b : c.polyfold.Tr Φ Φ') : (c.toTr Φ Φ' b).src = c.toO Φ b.src := L.src_downTr hcov _ _ _ _ _ _ b

theorem Choice.tgt_toTr {Φ Φ' : c.polyfold.Unif} (b : c.polyfold.Tr Φ Φ') : (c.toTr Φ Φ' b).tgt = c.toO Φ' b.tgt := L.tgt_downTr hcov _ _ _ _ _ _ b

theorem Choice.mor_toTr {Φ Φ' : c.polyfold.Unif} (b : c.polyfold.Tr Φ Φ') : (c.toTr Φ Φ' b).mor = FiberFunctor.EMor.φ (D := D) b.mor := L.mor_downTr hcov _ _ _ _ _ _ b

theorem Choice.toTr_injective (Φ Φ' : c.polyfold.Unif) : Injective (c.toTr Φ Φ') := L.downTr_injective hcov _ _ _ _ (c.spec Φ) (c.spec Φ')

theorem Choice.toTr_comp {Φ₁ Φ₂ Φ₃ : c.polyfold.Unif} (a : c.polyfold.Tr Φ₂ Φ₃) (b : c.polyfold.Tr Φ₁ Φ₂) (h : D.groupoid.src a.mor = D.groupoid.tgt b.mor)
    (h' : C.toGroupoidStr.src (c.toTr _ _ a).mor = C.toGroupoidStr.tgt (c.toTr _ _ b).mor) :
    c.toTr Φ₁ Φ₃ (GroupoidStr.TransitionSet.comp a b h) = GroupoidStr.TransitionSet.comp (c.toTr _ _ a) (c.toTr _ _ b) h' := by
  refine GroupoidStr.TransitionSet.ext ?_ ?_ ?_
  · exact (c.src_toTr _).trans (c.src_toTr b).symm
  · refine (c.mor_toTr _).trans ((FiberFunctor.groupoid_comp_of h).1.trans ?_)
    exact congrArg₂ C.toGroupoidStr.comp (c.mor_toTr a).symm (c.mor_toTr b).symm
  · exact (c.tgt_toTr _).trans (c.tgt_toTr a).symm

/-- **The functor from the model of a family of uniformizers of `∫D` to the model of `C`** for the family of the underlying uniformizers. -/
def Choice.downFunctor {ι : Type u} (Φ : ι → c.polyfold.Unif) : EpFunctor (c.polyfold.modelEP Φ).X (S.modelEP fun i => c.under (Φ i)).X where
  obj := Sigma.map id fun i => c.toO (Φ i)
  mor := Sigma.map id fun p : ι × ι => c.toTr (Φ p.1) (Φ p.2)
  src_mor b := congrArg (Sigma.mk b.1.1) (c.src_toTr b.2)
  tgt_mor b := congrArg (Sigma.mk b.1.2) (c.tgt_toTr b.2)
  mor_comp a b h := by
    obtain ⟨⟨j', k⟩, a⟩ := a
    obtain ⟨⟨i, j⟩, b⟩ := b
    obtain rfl : j' = j := congrArg Sigma.fst h
    have hab : a.src = b.tgt := eq_of_heq (Sigma.mk.inj h).2
    have hc : D.groupoid.src a.mor = D.groupoid.tgt b.mor := GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt hab
    have h1 : (c.polyfold.modelEP Φ).X.comp ⟨(j', k), a⟩ ⟨(i, j'), b⟩ = ⟨(i, k), GroupoidStr.TransitionSet.comp a b hc⟩ :=
      GCT.PolyfoldConstruction.modelGroupoid_comp_of (S := c.polyfold) (Ψ := Φ) a b hc
    have hc' : C.toGroupoidStr.src (c.toTr (Φ j') (Φ k) a).mor = C.toGroupoidStr.tgt (c.toTr (Φ i) (Φ j') b).mor :=
      GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt ((c.src_toTr a).trans ((congrArg _ hab).trans (c.tgt_toTr b).symm))
    refine (congrArg _ h1).trans (Eq.trans ?_ (GCT.PolyfoldConstruction.modelGroupoid_comp_of (S := S) (Ψ := fun i => c.under (Φ i)) (i := i) (j := j') (j' := j') (k := k) _ _ hc').symm)
    exact congrArg (Sigma.mk (i, k)) (c.toTr_comp a b hc hc')
  mor_unit x := congrArg (Sigma.mk (x.1, x.1)) (L.downTr_unit hcov _ _ (c.spec (Φ x.1)) x.2)
  isScSmoothMap_obj := MPolyfold.isScSmoothMap_sigmaMap (R := fun i => (c.under (Φ i)).1.P) (σ := id) _ (g := fun i => c.toO (Φ i)) fun i => (c.isLocalScDiffeo_toO (Φ i)).isScSmoothMap
  isScSmoothMap_mor := MPolyfold.isScSmoothMap_sigmaMap (R := fun p : ι × ι => S.transPolyfold (c.under (Φ p.1)) (c.under (Φ p.2))) (σ := id) _ (g := fun p => c.toTr (Φ p.1) (Φ p.2))
    fun p => (c.isLocalScDiffeo_toTr (Φ p.1) (Φ p.2)).isScSmoothMap

theorem Choice.isLocalScDiffeo_downFunctor {ι : Type u} (Φ : ι → c.polyfold.Unif) :
    (c.polyfold.modelEP Φ).X.PObj.IsLocalScDiffeo (S.modelEP fun i => c.under (Φ i)).X.PObj (c.downFunctor Φ).obj :=
  MPolyfold.isLocalScDiffeo_sigmaMap (R := fun i => (c.under (Φ i)).1.P) (σ := id) _ (g := fun i => c.toO (Φ i)) fun i => c.isLocalScDiffeo_toO (Φ i)

/-- The functor to the model of `C` is injective on the morphisms. -/
theorem Choice.downFunctor_injective {ι : Type u} (Φ : ι → c.polyfold.Unif) : Injective (c.downFunctor Φ).mor :=
  fun a b h => by
  obtain ⟨p, a⟩ := a
  obtain ⟨p', b⟩ := b
  obtain rfl : p = p' := congrArg Sigma.fst h
  exact congrArg (Sigma.mk p) (c.toTr_injective (Φ p.1) (Φ p.2) (eq_of_heq (Sigma.mk.inj h).2))

/-! ## 5. The Zhou condition and effectivity -/

/-- **`∫D` satisfies the Zhou condition if `C` does** (Definition 17.1.22), for every choice of the pairs. -/
theorem Choice.isZhou (hS : S.IsZhou) : c.polyfold.IsZhou := by
  obtain ⟨c'⟩ := (GCT.UniformizerConstruction.exists_coveringFamily_iff _).2 c.hasCoveringUniformizers
  exact ⟨c', isZhou_of_isLocalScDiffeo (c.isLocalScDiffeo_downFunctor c'.Ψ) (isZhou_modelEP hS _)⟩

/-- **`∫D` is effective if `C` is**, for every choice of the pairs. -/
theorem Choice.isEffective (hS : S.IsEffective) : c.polyfold.IsEffective := by
  obtain ⟨c'⟩ := (GCT.UniformizerConstruction.exists_coveringFamily_iff _).2 c.hasCoveringUniformizers
  exact ⟨c', isEffective_of_injective (c.isLocalScDiffeo_downFunctor c'.Ψ) (fun _ _ _ h => GroupoidStr.Isotropy.ext (c.downFunctor_injective c'.Ψ (congrArg GroupoidStr.Isotropy.val h)))
    (isEffective_modelEP hS _)⟩

variable (L hcov) in
/-- **The polyfold structure of `∫D` satisfies the Zhou condition if that of `C` does.** -/
theorem totalPolyfold_isZhou (hS : S.IsZhou) : (L.totalPolyfold hcov).IsZhou := (L.defaultChoice hcov).isZhou hS

variable (L hcov) in
/-- **The polyfold structure of `∫D` is effective if that of `C` is.** -/
theorem totalPolyfold_isEffective (hS : S.IsEffective) : (L.totalPolyfold hcov).IsEffective := (L.defaultChoice hcov).isEffective hS

/-! ## 6. An example -/

/-- `∫D` over `ℤ/2 ⋉ ℝ` with fibre `{1, -1}` satisfies the Zhou condition. -/
theorem reflectionTotal_isZhou : reflectionTotal.IsZhou := reflectionSystem.totalPolyfold_isZhou _ GCT.PolyfoldConstruction.reflection_isZhou

/-- `∫D` over `ℤ/2 ⋉ ℝ` with fibre `{1, -1}` is effective. -/
theorem reflectionTotal_isEffective : reflectionTotal.IsEffective := reflectionSystem.totalPolyfold_isEffective _ GCT.PolyfoldConstruction.reflection_isEffective

end LocalSystem

end SFT
