import GWMemoir.G1WA6
import Polyfold.Examples.OrbifoldSquareInfNorm

/-!
# The ep-groupoid of `P(4,6)` with a parameter M-polyfold `M`

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 7.1.3,
7.2.1, 7.4.5, 8.3.1, 8.3.4, 15.3.1.

The objects are `(p, m)` with `p = (i, z, w)` an object of `g1wX` and `m ∈ M`, the morphisms
`(q, m)` with `q = (p, j, λ)` a morphism of `g1wX`; `λ` acts trivially on `M`.  The bundle has the
total space `G1wTot × M`, with fibre `ℂ²` over `(p, m)` and `λ` acting by `conj λ`.

`M` is any second countable M-polyfold locally sc-diffeomorphic to `ℝⁿ` (`IsLocallyRn PM n`),
compact for the statements on compactness.

## What is formalized (namespace `GWMemoir`)

* `isEffective_prod_trivial`, `isZhou_prod_trivial`: `X × M` is effective, and satisfies (ZHOU),
  if `X` is effective and satisfies (ZHOU).
* `g1wXM PM`, `g1wBM PM`, `g1wEM PM`, `g1wAM PM`: the ep-groupoid, the strong bundle over the
  objects, the strong bundle over the ep-groupoid, the object of `SEP`.
* `g1wXM_isomorphic_iff`, `g1wIsoLamM`, `mem_range_g1wIsoLamM_iff`, `g1wXM_isotropy_one`.
* `g1wFM`: the section `(p, m) ↦ ((p, (0, w)), m)`; `isScFredholmSectionFunctor_g1wFM`,
  `isScFredholmSectionTame_g1wFM`, `isIndexAt_g1wFM` (index `n = dim M`), `isZeroAt_g1wFM_iff`,
  `isCompact_solutionSet_g1wFM`.
* `g1wNM`, `isAuxNorm_g1wNM`, `controlsCompactness_g1wFM`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Polyfold Polyfold.MPolyfold Filter

open scoped ContDiff ComplexConjugate

noncomputable section

namespace GWMemoir

open Polyfold.StrongBundle Polyfold.SBLocalization

/-! ### Products with a trivial ep-groupoid -/

section ProdTrivial

variable {Obj Mor : Type} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] (X : EpGroupoid Obj Mor)
  {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M] (PM : MPolyfold M)
  [ParacompactSpace (Obj × M)] [ParacompactSpace (Mor × M)]

variable {X PM}

/-- The first component of an isotropy element. -/
def isoFst {p : Obj} {m : M} (g : (X.prod (EpGroupoid.trivial PM)).Isotropy (p, m)) :
    X.Isotropy p :=
  ⟨g.val.1, congrArg Prod.fst g.src_val, congrArg Prod.fst g.tgt_val⟩

@[simp] theorem isoFst_val {p : Obj} {m : M}
    (g : (X.prod (EpGroupoid.trivial PM)).Isotropy (p, m)) : (isoFst g).val = g.val.1 := rfl

theorem iso_snd {p : Obj} {m : M} (g : (X.prod (EpGroupoid.trivial PM)).Isotropy (p, m)) :
    g.val.2 = m := congrArg Prod.snd g.src_val

theorem isoFst_injective {p : Obj} {m : M} :
    Injective (isoFst : (X.prod (EpGroupoid.trivial PM)).Isotropy (p, m) → X.Isotropy p) :=
  fun g h e => GroupoidStr.Isotropy.ext
    (Prod.ext (congrArg GroupoidStr.Isotropy.val e) ((iso_snd g).trans (iso_snd h).symm))

theorem isoFst_eq_one_iff {p : Obj} {m : M}
    (g : (X.prod (EpGroupoid.trivial PM)).Isotropy (p, m)) : isoFst g = 1 ↔ g = 1 :=
  ⟨fun h => isoFst_injective (h.trans rfl), fun h => by rw [h]; rfl⟩

/-- **`X × M` is effective if `X` is** (Definition 7.2.1). -/
theorem isEffective_prod_trivial (hX : X.IsEffective) :
    (X.prod (EpGroupoid.trivial PM)).IsEffective := by
  rintro ⟨p, m⟩ g hg W hW hgW
  have hg' : isoFst g ≠ 1 := fun h => hg ((isoFst_eq_one_iff g).1 h)
  have hW' : IsOpen {q : Mor | (q, m) ∈ W} :=
    hW.preimage (continuous_id.prodMk continuous_const)
  have hmem : (isoFst g).val ∈ {q : Mor | (q, m) ∈ W} := by
    change (g.val.1, m) ∈ W
    have e : (g.val.1, m) = g.val := Prod.ext rfl (iso_snd g).symm
    rw [e]; exact hgW
  obtain ⟨ψ, hψ, hne⟩ := hX p (isoFst g) hg' _ hW' hmem
  exact ⟨(ψ, m), hψ, fun h => hne (congrArg Prod.fst h)⟩

/-- The inclusion `X → X × M` at a smooth point of `M`, an sc-smooth functor. -/
def inclFunctorAt {m : M} (hm : m ∈ PM.smoothSet) :
    EpFunctor X (X.prod (EpGroupoid.trivial PM)) where
  obj p := (p, m)
  mor q := (q, m)
  src_mor _ := rfl
  tgt_mor _ := rfl
  mor_comp _ _ _ := rfl
  mor_unit _ := rfl
  isScSmoothMap_obj := IsScSmoothOn.prodMk (isScSmoothMap_id (P := X.PObj))
    (isScSmoothMap_const_of_mem_smoothSet_poly hm)
  isScSmoothMap_mor := IsScSmoothOn.prodMk (isScSmoothMap_id (P := X.PMor))
    (isScSmoothMap_const_of_mem_smoothSet_poly hm)

/-- **(ZHOU) for `X × M`** (2021 Definition 7.4.5, p. 331), for an effective `X` with (ZHOU). -/
theorem isZhou_prod_trivial (hE : X.IsEffective) (hX : X.IsZhou) :
    (X.prod (EpGroupoid.trivial PM)).IsZhou := by
  intro y g hg
  have hxs0 := (X.prod (EpGroupoid.trivial PM)).PObj.smoothVal_mem y
  generalize hx : (X.prod (EpGroupoid.trivial PM)).PObj.smoothVal y = x at g hxs0
  obtain ⟨p, m⟩ := x
  have hps : p ∈ X.PObj.smoothSet := (MPolyfold.mem_smoothSet_prod.1 hxs0).1
  have hms : m ∈ PM.smoothSet := (MPolyfold.mem_smoothSet_prod.1 hxs0).2
  let y' : X.PObj.SmoothLevel := X.PObj.smoothMk p hps
  have hy' : X.PObj.smoothVal y' = p := X.PObj.smoothVal_smoothMk p hps
  let g' : X.Isotropy (X.PObj.smoothVal y') :=
    ⟨g.val.1, (isoFst g).src_val.trans hy'.symm, (isoFst g).tgt_val.trans hy'.symm⟩
  have h5 := hX y' g' fun v hv => by
    let F := inclFunctorAt (X := X) hms
    have hv' : X.PObj.tangentProj v = X.PObj.smoothIncl y' 1 := hv
    have hvz : X.PObj.levelVal 1 (X.PObj.tangentProj v) = p := by rw [hv']; exact hy'
    have hφ1 : g.val.1 ∈ X.PMor.levelSet 1 :=
      (X.mem_levelSet_src_iff _ 1).1 (mem_iInter.1 (by
        rw [show X.src g.val.1 = p from (isoFst g).src_val]; exact hps) 1)
    have ha : X.PObj.levelVal 1 (X.PObj.tangentProj v) = X.src g.val.1 :=
      hvz.trans (isoFst g).src_val.symm
    have nat := F.tangentMor_mor hφ1 ha
    have hmor : F.mor g.val.1 = g.val := Prod.ext rfl (iso_snd g).symm
    rw [hmor] at nat
    have hfib : F.tangent.obj v ∈ (X.prod (EpGroupoid.trivial PM)).PObj.tangentFiber
        ((X.prod (EpGroupoid.trivial PM)).PObj.smoothIncl y 1) := by
      change (X.prod (EpGroupoid.trivial PM)).PObj.tangentProj
        (MPolyfold.tangentMap F.isScSmoothMap_obj v) = _
      refine level_ext ?_
      rw [levelVal_tangentProj_tangentMap]
      exact (Prod.ext hvz rfl : (_, m) = (p, m)).trans hx.symm
    have e1 : MPolyfold.tangentMap F.isScSmoothMap_obj v =
        MPolyfold.tangentMap F.isScSmoothMap_obj (X.tangentMor g.val.1 v) :=
      (hg _ hfib).symm.trans nat
    have hfst := MPolyfold.isScSmoothMap_fst X.PObj (EpGroupoid.trivial PM).PObj
    have hc := MPolyfold.tangentMap_comp hfst F.isScSmoothMap_obj
    have hid : MPolyfold.tangentMap (hfst.comp F.isScSmoothMap_obj) = id :=
      MPolyfold.tangentMap_id (P := X.PObj)
    have e2 := congrArg (MPolyfold.tangentMap hfst) e1
    have k1 := congrFun hc v
    have k2 := congrFun hc (X.tangentMor g.val.1 v)
    rw [hid] at k1 k2
    change X.tangentMor g.val.1 v = v
    exact k2.trans (e2.symm.trans k1.symm)
  rw [X.isEffective_iff_trivialSubgroup_eq_bot.1 hE] at h5
  have h6 : g' = 1 := Subgroup.mem_bot.1 h5
  have h7 : g.val.1 = X.unit p :=
    (congrArg GroupoidStr.Isotropy.val h6).trans (congrArg X.unit hy')
  have h8 : g = 1 := GroupoidStr.Isotropy.ext (Prod.ext h7 (iso_snd g))
  rw [h8]
  exact Subgroup.one_mem _

end ProdTrivial

/-! ### The model with a parameter -/

section Model

instance instParacompactObjM {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
    [SecondCountableTopology M] : ParacompactSpace (G1wObj × M) := by
  let _ := TopologicalSpace.metrizableSpaceMetric (G1wObj × M)
  infer_instance

instance instSecondCountableG1wMor : SecondCountableTopology G1wMor :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance instParacompactMorM {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
    [SecondCountableTopology M] : ParacompactSpace (G1wMor × M) := by
  let _ := TopologicalSpace.metrizableSpaceMetric (G1wMor × M)
  infer_instance

instance instParacompactTotM {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
    [SecondCountableTopology M] : ParacompactSpace (G1wTot × M) := by
  let _ := TopologicalSpace.metrizableSpaceMetric (G1wTot × M)
  infer_instance

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [SecondCountableTopology M] (PM : MPolyfold M)

/-- The zero bundle over `M`, over the trivial ep-groupoid, as an object of `SEP`. -/
abbrev g1wAZ : SEP.{0} :=
  ⟨_, _, EpGroupoid.trivial PM, _, (g1wPM : M → M), g1wZ0 PM, EpStrongBundle.trivial (g1wZ0 PM)⟩

/-- **The object of `SEP`**: the bundle `G1wTot × M → G1wObj × M` with fibre `ℂ²` over the
ep-groupoid with objects `(i, z, w, m)` and morphisms `(p, j, λ, m)`. -/
abbrev g1wAM : SEP.{0} := g1wA.prod (g1wAZ PM)

/-- **The ep-groupoid** with objects `(p, m)` and morphisms `(q, m)`. -/
abbrev g1wXM : EpGroupoid (G1wObj × M) (G1wMor × M) := g1wX.prod (EpGroupoid.trivial PM)

theorem g1wAM_X : (g1wAM PM).X = g1wXM PM := rfl

variable {PM}

@[simp] theorem g1wXM_src (q : G1wMor × M) : (g1wXM PM).src q = (g1wSrc q.1, q.2) := rfl

@[simp] theorem g1wXM_tgt (q : G1wMor × M) : (g1wXM PM).tgt q = (g1wTgt q.1, q.2) := rfl

/-- **Two objects `(p, m)`, `(p', m')` are isomorphic** iff `m = m'` and some `λ` carries `p` to
`p'`. -/
theorem g1wXM_isomorphic_iff {p p' : G1wObj} {m m' : M} :
    (g1wXM PM).Isomorphic (p, m) (p', m') ↔
      (∃ l : ℂ, (∀ k, g1wSl p' k = l ^ g1wd k * g1wSl p k) ∧ g1wW p' = conj l * g1wW p) ∧
        m = m' := by
  rw [← g1w_isomorphic_iff]
  constructor
  · rintro ⟨q, hs, ht⟩
    exact ⟨⟨q.1, congrArg Prod.fst hs, congrArg Prod.fst ht⟩,
      (congrArg Prod.snd hs).symm.trans (congrArg Prod.snd ht)⟩
  · rintro ⟨⟨q, hs, ht⟩, rfl⟩
    exact ⟨(q, m), Prod.ext hs rfl, Prod.ext ht rfl⟩

theorem g1wXM_π_eq_iff {p p' : G1wObj} {m m' : M} :
    (g1wXM PM).π (p, m) = (g1wXM PM).π (p', m') ↔
      (∃ l : ℂ, (∀ k, g1wSl p' k = l ^ g1wd k * g1wSl p k) ∧ g1wW p' = conj l * g1wW p) ∧
        m = m' :=
  (g1wXM PM).π_eq_π_iff.trans g1wXM_isomorphic_iff

/-! ### Isotropy -/

/-- **`λ` of an isotropy element** of `(p, m)`. -/
def g1wIsoLamM (p : G1wObj) (m : M) : (g1wXM PM).Isotropy (p, m) →* ℂˣ where
  toFun g := g1wIsoLam p (isoFst g)
  map_one' := (congrArg (g1wIsoLam p) ((isoFst_eq_one_iff 1).2 rfl)).trans (map_one _)
  map_mul' g h := (congrArg (g1wIsoLam p) (show isoFst (g * h) = isoFst g * isoFst h from
    GroupoidStr.Isotropy.ext rfl)).trans (map_mul _ _ _)

theorem g1wIsoLamM_injective (p : G1wObj) (m : M) : Injective (g1wIsoLamM (PM := PM) p m) :=
  (g1wIsoLam_injective p).comp isoFst_injective

theorem range_g1wIsoLamM (p : G1wObj) (m : M) :
    (g1wIsoLamM (PM := PM) p m).range = (g1wIsoLam p).range := by
  ext l
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨isoFst g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨⟨(g.val, m), Prod.ext g.src_val rfl, Prod.ext g.tgt_val rfl⟩, rfl⟩

/-- **The isotropy group of `(p, m)`** is the group of the `λ` which fix `p`. -/
theorem mem_range_g1wIsoLamM_iff {p : G1wObj} {m : M} {l : ℂˣ} :
    l ∈ (g1wIsoLamM (PM := PM) p m).range ↔
      (∀ k, (l : ℂ) ^ g1wd k * g1wSl p k = g1wSl p k) ∧ conj (l : ℂ) * g1wW p = g1wW p := by
  rw [range_g1wIsoLamM]; exact mem_range_g1wIsoLam_iff

/-- **The isotropy group at `(1, z = 1, w = 0, m)` is `{1, -1}`.** -/
theorem g1wXM_isotropy_one {m : M} {l : ℂˣ} :
    l ∈ (g1wIsoLamM (PM := PM) g1wOne m).range ↔ l = 1 ∨ l = -1 := by
  rw [range_g1wIsoLamM]; exact g1w_isotropy_one

theorem card_isotropy_g1wXM_one (m : M) : Nat.card ((g1wXM PM).Isotropy (g1wOne, m)) = 2 := by
  have e1 := Nat.card_congr ((g1wIsoLamM (PM := PM) g1wOne m).ofInjective
    (g1wIsoLamM_injective _ _)).toEquiv
  have e2 := Nat.card_congr ((g1wIsoLam g1wOne).ofInjective (g1wIsoLam_injective _)).toEquiv
  rw [range_g1wIsoLamM] at e1
  exact e1.trans (e2.symm.trans card_isotropy_g1wOne)

/-! ### Effectivity, (ZHOU), the orbit space, the boundary -/

/-- **The ep-groupoid is effective** (Definition 7.2.1). -/
theorem isEffective_g1wXM : (g1wXM PM).IsEffective :=
  isEffective_prod_trivial (X := g1wX) (PM := PM) isEffective_g1wX

/-- **(ZHOU)** (2021 Definition 7.4.5, p. 331). -/
theorem isZhou_g1wXM : (g1wXM PM).IsZhou :=
  isZhou_prod_trivial (X := g1wX) (PM := PM) isEffective_g1wX isZhou_g1wX

/-- **The orbit space is paracompact** (Definition 7.5.1). -/
theorem hasParacompactOrbitSpace_g1wXM :
    (g1wXM PM).HasParacompactOrbitSpace := (g1wXM PM).remark_7_5_2

variable {n : ℕ}

theorem isTame_g1wXM (hM : IsLocallyRn PM n) : (g1wXM PM).PObj.IsTame :=
  EpGroupoid.isTame_prod g1wX (EpGroupoid.trivial PM) isTame_g1wPObj hM.isTame

/-- **The object space has no boundary.** -/
theorem degIndex_g1wXM (hM : IsLocallyRn PM n) (x : G1wObj × M) :
    (g1wXM PM).PObj.degIndex x = 0 := by
  have h := EpGroupoid.degIndex_prod g1wX (EpGroupoid.trivial PM) isTame_g1wPObj hM.isTame x.1 x.2
  have h1 : g1wX.PObj.degIndex x.1 = 0 := degIndex_g1wPObj x.1
  have h2 : (EpGroupoid.trivial PM).PObj.degIndex x.2 = 0 := hM.degIndex x.2
  rw [h1, h2] at h
  exact h

/-! ### The section -/

variable (PM) in
/-- **The section `f(p, m) = ((p, (0, w)), m)`.** -/
abbrev g1wFM : (g1wAM PM).Obj → (g1wAM PM).W := Prod.map g1wF (g1wPM : M → M)

theorem g1wFM_apply (p : G1wObj) (m : M) :
    g1wFM PM (p, m) = (g1wTM p (g1wMk 0 (g1wW p)), m) := Prod.ext (g1wF_apply p) rfl

theorem isScFredholmSectionFunctor_g1wPM (hM : IsLocallyRn PM n) :
    (g1wAZ PM).E.IsScFredholmSectionFunctor (g1wPM : M → M) :=
  ⟨⟨isScSmoothSection_g1wPM, fun _ => rfl⟩,
    (isScFredholmSectionTame_g1wPM hM).toIsScFredholmSection⟩

/-- **`f` is an sc-Fredholm section functor** (Definition 8.3.4). -/
theorem isScFredholmSectionFunctor_g1wFM (hM : IsLocallyRn PM n) :
    (g1wAM PM).E.IsScFredholmSectionFunctor (g1wFM PM) :=
  (isScFredholmSectionFunctor_prodMap (A := g1wA) (A' := g1wAZ PM)
    isScFredholmSectionFunctor_g1wF isScFredholmSectionTame_g1wF
    (isScFredholmSectionFunctor_g1wPM hM) (isScFredholmSectionTame_g1wPM hM)).1

/-- **`f` has tame germ data** (Definition 3.6.4). -/
theorem isScFredholmSectionTame_g1wFM (hM : IsLocallyRn PM n) :
    (g1wAM PM).B.IsScFredholmSectionTame (g1wFM PM) :=
  (isScFredholmSectionFunctor_prodMap (A := g1wA) (A' := g1wAZ PM)
    isScFredholmSectionFunctor_g1wF isScFredholmSectionTame_g1wF
    (isScFredholmSectionFunctor_g1wPM hM) (isScFredholmSectionTame_g1wPM hM)).2

/-- **The solution set is `{w = 0}`.** -/
theorem solutionSet_g1wFM :
    solutionSet (g1wAM PM).P (g1wFM PM) = {x : G1wObj × M | g1wW x.1 = 0} := by
  refine (solutionSet_prodMap (A := g1wA) (A' := g1wAZ PM) g1wF g1wPM).trans ?_
  ext x
  constructor
  · rintro ⟨h, -⟩
    exact isZeroAt_g1wF_iff.1 h
  · intro h
    exact ⟨isZeroAt_g1wF_iff.2 h, (fiberZero_g1wPM x.2).symm⟩

theorem isZeroAt_g1wFM_iff {x : (g1wAM PM).Obj} :
    IsZeroAt (g1wAM PM).P (g1wFM PM) x ↔ g1wW x.1 = 0 :=
  Set.ext_iff.1 solutionSet_g1wFM x

/-! ### The index -/

theorem smoothSet_g1wAM (hM : IsLocallyRn PM n) : (g1wAM PM).X.PObj.smoothSet = univ :=
  eq_univ_of_forall fun x => (MPolyfold.mem_smoothSet_prod (PX := g1wPObj) (PX' := PM)).2
    ⟨by rw [smoothSet_g1wPObj]; exact mem_univ _, by rw [hM.smoothSet]; exact mem_univ _⟩

/-- `G1wObj × M` admits sc-smooth bump functions. -/
theorem admitsBumpFunctions_g1wAM (hM : IsLocallyRn PM n) :
    (g1wAM PM).X.PObj.AdmitsBumpFunctions := by
  rintro ⟨p, m⟩ U hU hpU
  obtain ⟨U₁, U₂, hU₁, hU₂, hp, hm, hsub⟩ := isOpen_prod_iff.1 hU p m hpU
  obtain ⟨β₁, hβ₁, hβ₁p, hβ₁s⟩ := admitsBumpFunctions_g1wPObj p U₁ hU₁ hp
  obtain ⟨β₂, hβ₂, hβ₂m, hβ₂s⟩ := hM.admitsBumpFunctions m U₂ hU₂ hm
  exact ⟨fun x => β₁ x.1 * β₂ x.2,
    (hβ₁.comp (MPolyfold.isScSmoothMap_fst g1wPObj PM)).mul
      (hβ₂.comp (MPolyfold.isScSmoothMap_snd g1wPObj PM)),
    mul_ne_zero hβ₁p hβ₂m,
    (tsupport_prod_mul_subset β₁ β₂).trans ((prod_mono hβ₁s hβ₂s).trans hsub)⟩

/-- The bundle has flat charts of dimensions `4 + n` and `4 + 0`. -/
theorem hasFlatChart_g1wAM (hM : IsLocallyRn PM n) (p : G1wObj) (m : M) :
    HasFlatChart (g1wAM PM).B ((p, m) : G1wObj × M) (4 + n) (4 + 0) :=
  (hasFlatChart_g1wB p).prod (hasFlatChart_g1wZ0 hM m)

/-- **The Fredholm index of `f` is `n = dim M`** at every point (Definition 6.2.1). -/
theorem isIndexAt_g1wFM (hM : IsLocallyRn PM n) (x : (g1wAM PM).Obj) :
    (g1wAM PM).B.IsIndexAt (g1wFM PM) x n := by
  obtain ⟨p, m⟩ := x
  have h := isIndexAt_of_hasFlatChart (hasFlatChart_g1wAM hM p m)
    (isScFredholmSectionFunctor_g1wFM hM).2
    (by rw [smoothSet_g1wAM hM]; exact mem_univ _)
    (MPolyfold.AdmitsBumpFunctions.hasScPlusSectionsThrough (admitsBumpFunctions_g1wAM hM))
  have e : (((4 + n : ℕ) : ℤ) - ((4 + 0 : ℕ) : ℤ)) = n := by push_cast; ring
  rwa [e] at h

/-! ### The norm and compactness -/

variable (PM) in
/-- **The auxiliary norm** `N((p, v), m) = ρ(p) |v|`. -/
def g1wNM : (g1wAM PM).B.One → ℝ := g1wB.prodAuxNorm (g1wZ0 PM) g1wN fun _ => 0

/-- `N((p, v), m) = ρ(p) max(|v₁|, |v₂|)`. -/
theorem g1wNM_eq (w : (g1wAM PM).B.One) : g1wNM PM w = g1wNv ((g1wAM PM).B.oneVal w).1 := by
  have h : 0 ≤ g1wNv ((g1wAM PM).B.oneVal w).1 :=
    mul_nonneg (g1wRhoP_pos _).le (norm_nonneg _)
  exact max_eq_left h

theorem isAuxNorm_g1wAZ : (g1wAZ PM).E.IsAuxNorm fun _ => 0 :=
  ⟨isAuxNorm_g1wZ0, fun _ _ _ _ _ => rfl⟩

/-- **`N` is an auxiliary norm** (Definition 8.3.5). -/
theorem isAuxNorm_g1wNM : (g1wAM PM).E.IsAuxNorm (g1wNM PM) :=
  EpStrongBundle.isAuxNorm_prodAuxNorm isAuxNorm_g1wN isAuxNorm_g1wAZ

theorem controlsCompactness_g1wPM [CompactSpace M] :
    ControlsCompactness (g1wAZ PM) (g1wPM : M → M) (fun _ => 0) univ :=
  ⟨isAuxNorm_g1wAZ, isOpen_univ, GroupoidStr.isSaturated_univ _, subset_univ _,
    (isCompact_univ.image (g1wAZ PM).X.continuous_π).closure_of_subset (image_mono (subset_univ _))⟩

/-- **`(N, everything)` controls the compactness of `f`** (Definition 15.3.1), for compact `M`. -/
theorem controlsCompactness_g1wFM [CompactSpace M] :
    ControlsCompactness (g1wAM PM) (g1wFM PM) (g1wNM PM) univ := by
  have h := ControlsCompactness.prod (A := g1wA) (A' := g1wAZ PM) controlsCompactness_g1wF
    controlsCompactness_g1wPM
  rw [univ_prod_univ] at h
  exact h

/-- **The solution set has compact orbit space**, for compact `M`. -/
theorem isCompact_solutionSet_g1wFM [CompactSpace M] :
    IsCompact ((g1wAM PM).X.π '' solutionSet (g1wAM PM).P (g1wFM PM)) := by
  have hK : IsCompact (g1wK 0 ×ˢ (univ : Set M)) := (isCompact_g1wK 0).prod isCompact_univ
  have e : (g1wAM PM).X.π '' solutionSet (g1wAM PM).P (g1wFM PM) =
      (g1wXM PM).π '' (g1wK 0 ×ˢ (univ : Set M)) := by
    rw [solutionSet_g1wFM]
    refine Subset.antisymm ?_ (image_mono ?_)
    · rintro _ ⟨⟨p, m⟩, hp, rfl⟩
      obtain ⟨q, rfl, hz⟩ := g1w_exists_isomorphic_le_one p
      have hw : g1wW (g1wSrc q) = 0 := hp
      refine ⟨(g1wTgt q, m), ⟨mem_g1wK hz ?_, mem_univ _⟩, ?_⟩
      · rw [g1wW_tgt, hw, mul_zero, norm_zero]
      · exact ((g1wXM PM).π_eq_π_iff.2 ⟨(q, m), rfl, rfl⟩).symm
    · rintro ⟨p, m⟩ ⟨hp, -⟩
      obtain ⟨i, x, ⟨c, ⟨-, hc⟩, rfl⟩, hx⟩ := mem_iUnion.1 hp
      have h1 : c.2 = 0 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hc
        exact norm_le_zero_iff.1 hc
      have h2 : g1wW p = g1wW (⟨i, g1wCE.symm c⟩ : G1wObj) := congrArg g1wW hx.symm
      exact h2.trans h1
  rw [e]
  exact hK.image (g1wXM PM).continuous_π

end Model

end GWMemoir
