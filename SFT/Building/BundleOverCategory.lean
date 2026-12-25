import GWMemoir.G2C3
import GWMemoir.G2C5

/-!
# Strong bundles over a polyfold from charts for a functor into Banach spaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (the lifted families and Proposition 3.39); HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 17.7.1–17.7.4;
Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3; blueprint for the stable buildings, 14.5.

Let `C` be a category with a polyfold construction `S`, and `μ : C → Ban` a functor, for example `μ(α)` = the space of the `(0,1)`-forms along `α`. The objects of the category `E_μ` are the pairs
`(α, e)`, `e ∈ μ(α)`. Here the strong bundle `|E_μ| → |C|` is constructed from charts of the following kind.

* **`BundleChartOver μ Ψ`**: a strong bundle `p : K → O` over the domain of a uniformizer `Ψ`, with an action of `G` by strong bundle maps, and isomorphisms `Ψ̄(q, ·) : K_q → μ(Ψ(q))` which carry the
  action of `g` to `μ(Ψ(g, q))`.
* `BundleChartOver.obj`, `lift`, `trans`: `Ψ̄(k) = (Ψ(p k), Ψ̄(p k, k))`; the action of a transition `a = (q, φ, q')` on `K_q`.
* **`HasBundleTransitions`**: near every transition `a₀` the transitions `a` are given by their source, `t(a) = θ(s(a))`, and their action on the fibres by a local strong bundle isomorphism over `θ`.
* `topE`: the topology of `|E_μ|`, the finest one for which all `K_i → |E_μ|` are continuous. For a covering family with `HasBundleTransitions`: `isOpenEmbedding_quotE`, **`metrizable_topE`**,
  **`bundleGCT`** (Definition 17.7.1), **`bundleUnif`** (Definition 17.7.2), `bundleConstruction` (17.7.3), **`proposition_3_39`** and **`strongPolyfoldBundle`**, `bundleClass` (17.7.4 and 16.3.4).
* **`existsUnique_scSection`**, `naturalSection`: a family `σ(α) ∈ μ(α)` with `μ(φ) σ(s φ) = σ(t φ)`, given in the charts by sc-smooth sections, defines exactly one sc-smooth section
  `[α] ↦ [(α, σ(α))]`; **`mem_solutionSet_naturalSection`**: its zero set is the set of the classes with `σ(α) = 0`.

In the family of charts the index set is arbitrary, so that all charts of a given kind may be used, and the topology does not depend on choices. The proofs follow `GWMemoir.G2C1`–`GWMemoir.G2C3`, where
the functor is constructed from a cocycle.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace

noncomputable section

namespace SFT

open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle
open GWMemoir

/-! ## 1. Charts -/

/-- `μ(α) = μ(β)` for `α = β`. -/
def castV {C : GroupoidalCategory.{1}} (μ : BanachFunctor C) {α β : C.Obj} (h : α = β) : μ.V α ≃L[ℝ] μ.V β where
  toFun := cast (congrArg μ.V h)
  invFun := cast (congrArg μ.V h.symm)
  map_add' x y := by subst h; rfl
  map_smul' c x := by subst h; rfl
  left_inv x := by subst h; rfl
  right_inv x := by subst h; rfl
  continuous_toFun := by subst h; exact continuous_id
  continuous_invFun := by subst h; exact continuous_id

/-- **A chart for the bundle over the uniformizer `Ψ`**: a strong bundle `p : K → O` with an action of `G` by strong bundle maps over the action on `O`, and isomorphisms `K_q → μ(Ψ(q))` of Banach spaces
which carry the action of `g` to `μ(Ψ(g, q))`. -/
structure BundleChartOver {C : GCT.{1}} (μ : BanachFunctor C.toGroupoidalCategory) (Ψ : C.LocalUniformizer) where
  /-- The total space `K`. -/
  K : Type 1
  [topK : TopologicalSpace K]
  [t2K : T2Space K]
  [paraK : ParacompactSpace K]
  /-- The projection `p : K → O`. -/
  p : K → Ψ.O
  [addK : ∀ q, AddCommGroup (p ⁻¹' {q})]
  [modK : ∀ q, Module ℝ (p ⁻¹' {q})]
  /-- The strong bundle structure. -/
  B : StrongBundle Ψ.P p
  [actK : MulAction Ψ.G K]
  p_smul : ∀ (g : Ψ.G) (k : K), p (g • k) = g • p k
  isStrongBundleMap_smul : ∀ g : Ψ.G, B.IsStrongBundleMap B (fun q => g • q) fun k => g • k
  /-- The isomorphisms `K_q → μ(Ψ(q))`. -/
  fiber : ∀ q, (p ⁻¹' {q}) ≃L[ℝ] μ.V (Ψ.obj q)
  obj_smul : ∀ (g : Ψ.G) (k : K), μ.act (Ψ.mor (g, p k)) (μ.objMk (Ψ.obj (p k)) (fiber (p k) ⟨k, rfl⟩)) (Ψ.src_mor (g, p k)).symm = μ.objMk (Ψ.obj (p (g • k))) (fiber (p (g • k)) ⟨g • k, rfl⟩)

attribute [instance] BundleChartOver.topK BundleChartOver.t2K BundleChartOver.paraK BundleChartOver.addK BundleChartOver.modK BundleChartOver.actK

namespace BundleChartOver

variable {C : GCT.{1}} {μ : BanachFunctor C.toGroupoidalCategory} {Ψ Ψ' : C.LocalUniformizer} (D : BundleChartOver μ Ψ) (D' : BundleChartOver μ Ψ')

/-- `Ψ̄(k) = (Ψ(p k), Ψ̄(p k, k))`. -/
def obj (k : D.K) : μ.EObj := μ.objMk (Ψ.obj (D.p k)) (D.fiber (D.p k) ⟨k, rfl⟩)

theorem obj_of_eq {k : D.K} {q : Ψ.O} (hk : D.p k = q) : D.obj k = μ.objMk (Ψ.obj q) (D.fiber q ⟨k, hk⟩) := by subst hk; rfl

theorem obj_injective : Injective D.obj := by
  intro k k' h
  have hq : D.p k = D.p k' := Ψ.injective_obj (congrArg Sigma.fst h)
  rw [D.obj_of_eq hq, D.obj_of_eq (rfl : D.p k' = D.p k')] at h
  exact congrArg Subtype.val ((D.fiber (D.p k')).injective (objMk_eq_iff.1 h))

/-- The point `k ∈ K_q` with `Ψ̄(k) = e`. -/
def lift (q : Ψ.O) (e : μ.EObj) (he : μ.base e = Ψ.obj q) : D.K := ((D.fiber q).symm (cast (congrArg μ.V he) e.2)).1

theorem p_lift (q : Ψ.O) (e : μ.EObj) (he : μ.base e = Ψ.obj q) : D.p (D.lift q e he) = q := ((D.fiber q).symm (cast (congrArg μ.V he) e.2)).2

theorem obj_lift (q : Ψ.O) (e : μ.EObj) (he : μ.base e = Ψ.obj q) : D.obj (D.lift q e he) = e := by
  rw [D.obj_of_eq (D.p_lift q e he)]
  have : (⟨D.lift q e he, D.p_lift q e he⟩ : D.p ⁻¹' {q}) = (D.fiber q).symm (cast (congrArg μ.V he) e.2) := rfl
  rw [this, ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨β, v⟩ := e
  change β = Ψ.obj q at he
  subst he; rfl

variable {D D'}

/-- **The action of the transition `a = (q, φ, q')` on `K_q`**: the point `k' ∈ K'_{q'}` with `Ψ̄'(k') = μ(φ)(Ψ̄(k))`. -/
def trans (D : BundleChartOver μ Ψ) (D' : BundleChartOver μ Ψ') (a : Ψ.Trans Ψ') (k : D.K) (hk : D.p k = a.src) : D'.K :=
  D'.lift a.tgt (μ.act a.mor (D.obj k) ((congrArg Ψ.obj hk).trans a.src_mor.symm)) a.tgt_mor

theorem p_trans (a : Ψ.Trans Ψ') (k : D.K) (hk : D.p k = a.src) : D'.p (trans D D' a k hk) = a.tgt := D'.p_lift _ _ _

theorem obj_trans (a : Ψ.Trans Ψ') (k : D.K) (hk : D.p k = a.src) : D'.obj (trans D D' a k hk) = μ.act a.mor (D.obj k) ((congrArg Ψ.obj hk).trans a.src_mor.symm) := D'.obj_lift _ _ _

/-- The point `trans a k` from its value. -/
theorem eq_trans_of (a : Ψ.Trans Ψ') (k : D.K) (k' : D'.K) (hk : D.p k = a.src) (hk' : D'.p k' = a.tgt)
    (h : μ.act a.mor (μ.objMk (Ψ.obj a.src) (D.fiber a.src ⟨k, hk⟩)) a.src_mor.symm = μ.objMk (Ψ'.obj a.tgt) (D'.fiber a.tgt ⟨k', hk'⟩)) : k' = trans D D' a k hk := by
  refine D'.obj_injective ?_
  rw [obj_trans, D'.obj_of_eq hk', ← h]
  have key : ∀ (e e' : μ.EObj) (_ : e = e') (h1 : μ.base e = C.toGroupoidStr.src a.mor) (h2 : μ.base e' = C.toGroupoidStr.src a.mor), μ.act a.mor e h1 = μ.act a.mor e' h2 := by
    rintro e _ rfl _ _; rfl
  exact key _ _ (D.obj_of_eq hk).symm _ _

theorem π_act (φ : C.Mor) (e : μ.EObj) (h : μ.base e = C.toGroupoidStr.src φ) : μ.groupoid.π (μ.act φ e h) = μ.groupoid.π e :=
  ((GroupoidStr.π_eq_π_iff _).2 ⟨(⟨(φ, e), h⟩ : μ.EMor), rfl, rfl⟩).symm

/-- **Equality of classes in `|E_μ|`**: `[Ψ̄(k)] = [Ψ̄'(k')]` if and only if a transition from `p(k)` to `p(k')` carries `k` to `k'`. -/
theorem π_eq_iff (k : D.K) (k' : D'.K) : μ.groupoid.π (D.obj k) = μ.groupoid.π (D'.obj k') ↔ ∃ (a : Ψ.Trans Ψ') (h : D.p k = a.src), trans D D' a k h = k' := by
  constructor
  · intro h
    obtain ⟨⟨⟨φ, e⟩, he⟩, ha, hb⟩ := (GroupoidStr.π_eq_π_iff _).1 h
    change e = _ at ha
    subst ha
    have hb' : μ.act φ (D.obj k) he = D'.obj k' := hb
    refine ⟨⟨D.p k, φ, D'.p k', he.symm, congrArg Sigma.fst hb'⟩, rfl, D'.obj_injective ?_⟩
    exact (obj_trans _ _ _).trans hb'
  · rintro ⟨a, h, rfl⟩
    exact ((congrArg μ.groupoid.π (obj_trans a k h)).trans (π_act _ _ _)).symm

/-- For one chart: `[Ψ̄(k)] = [Ψ̄(k')]` if and only if `k' = g ∗ k` for some `g ∈ G`. -/
theorem π_eq_iff_self (k k' : D.K) : μ.groupoid.π (D.obj k) = μ.groupoid.π (D.obj k') ↔ ∃ g : Ψ.G, g • k = k' := by
  constructor
  · intro h
    obtain ⟨a, hk, h1⟩ := (π_eq_iff k k').1 h
    obtain ⟨g, hg, hφ⟩ := Ψ.toUniformizer.exists_smul_eq_mor a.src_mor a.tgt_mor
    refine ⟨g, D.obj_injective ?_⟩
    rw [← h1, obj_trans]
    refine (D.obj_smul g k).symm.trans (act_congr ?_ rfl _ _)
    rw [hk]; exact hφ
  · rintro ⟨g, rfl⟩
    exact (π_act _ _ _).symm.trans (congrArg _ (D.obj_smul g k))

theorem isLinearMap_trans (a : Ψ.Trans Ψ') : ∃ L : (D.p ⁻¹' {a.src}) →ₗ[ℝ] D'.p ⁻¹' {a.tgt}, ∀ v, (L v).1 = trans D D' a v.1 v.2 := by
  obtain ⟨q, φ, q', hs, ht⟩ := a
  refine ⟨(D'.fiber q').symm.toLinearEquiv.toLinearMap.comp ((castV μ ht).toLinearEquiv.toLinearMap.comp ((μ.map φ).toLinearEquiv.toLinearMap.comp
    ((castV μ hs.symm).toLinearEquiv.toLinearMap.comp (D.fiber q).toLinearEquiv.toLinearMap))), ?_⟩
  rintro ⟨k, hk⟩
  change D.p k = q at hk
  subst hk
  rfl

end BundleChartOver

/-! ## 2. The transitions and the topology of `|E_μ|` -/

section Family

variable {C : GCT.{1}} {μ : BanachFunctor C.toGroupoidalCategory} {S : C.PolyfoldConstruction} {κ : Type*} {Ψ : κ → S.Unif} (D : ∀ i, BundleChartOver μ (Ψ i).1)

open BundleChartOver

/-- **The transitions of the bundle are local strong bundle isomorphisms**: near every transition `a₀` from `Ψ_i` to `Ψ_j` there are a local strong bundle isomorphism `Θ : K_i|V → K_j|V'` over `θ`
such that `t(a) = θ(s(a))` and `a` acts on the fibre over `s(a)` by `Θ`. -/
def HasBundleTransitions : Prop := ∀ (i j : κ) (a₀ : S.Tr (Ψ i) (Ψ j)), ∃ (N : Set (S.Tr (Ψ i) (Ψ j))) (V : Set (Ψ i).1.O) (V' : Set (Ψ j).1.O) (θ : (Ψ i).1.O → (Ψ j).1.O) (Θ : (D i).K → (D j).K),
  IsOpen N ∧ a₀ ∈ N ∧ MBLocIso (D i).B (D j).B θ Θ V V' ∧ ∀ b ∈ N, b.src ∈ V ∧ b.tgt = θ b.src ∧ ∀ (k : (D i).K) (hk : (D i).p k = b.src), Θ k = trans (D i) (D j) b k hk

/-- The map `K_i → |E_μ|`, `k ↦ [Ψ̄_i(k)]`. -/
abbrev mapE (i : κ) (k : (D i).K) : μ.groupoid.OrbitSpace := μ.groupoid.π ((D i).obj k)

/-- **The topology of `|E_μ|`**: the finest one for which all `K_i → |E_μ|` are continuous. -/
@[reducible] def topE : TopologicalSpace μ.groupoid.OrbitSpace := ⨆ i, TopologicalSpace.coinduced (mapE D i) inferInstance

theorem continuous_mapE (i : κ) : @Continuous _ _ _ (topE D) (mapE D i) := continuous_iSup_rng (i := i) continuous_coinduced_rng

theorem isOpen_topE_iff (U : Set μ.groupoid.OrbitSpace) : IsOpen[topE D] U ↔ ∀ i, IsOpen (mapE D i ⁻¹' U) := by simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- The pull-back `s*K_i` over the transitions from `Ψ_i` to `Ψ_j`. -/
abbrev PullTr (i j : κ) : Type 1 := pullbackSpace (D i).p fun a : S.Tr (Ψ i) (Ψ j) => a.src

instance paracompactSpace_pullTr (i j : κ) : ParacompactSpace (PullTr D i j) := (D i).B.paracompactSpace_pullback (S.transPolyfold _ _) _

/-- The map `(a, k) ↦ a ∗ k` of `s*K_i` into `K_j`. -/
def tauE (i j : κ) (z : PullTr D i j) : (D j).K := trans (D i) (D j) z.1.1 z.1.2 z.2

/-- **Proposition 3.39 (1) on the transitions**: every `tauE i j` is a strong bundle map over `t` and a local strong bundle isomorphism. -/
def IsBundleTrans : Prop := ∀ i j, ∃ h : ((D i).B.pullback (S.isLocalScDiffeo_trSrc (Ψ i) (Ψ j)).isScSmoothMap).IsStrongBundleMap (D j).B (fun a : S.Tr (Ψ i) (Ψ j) => a.tgt) (tauE D i j),
  ∀ a : S.Tr (Ψ i) (Ψ j), ∃ (W : Set (S.Tr (Ψ i) (Ψ j))) (W' : Set (Ψ j).1.O), a ∈ W ∧
    ((D i).B.pullback (S.isLocalScDiffeo_trSrc (Ψ i) (Ψ j)).isScSmoothMap).IsStrongBundleIsoOn (D j).B h W W'

variable {D}

theorem tauE_covers (i j : κ) (z : PullTr D i j) : (D j).p (tauE D i j z) = (fun a : S.Tr (Ψ i) (Ψ j) => a.tgt) (pullbackProj (D i).p (fun a : S.Tr (Ψ i) (Ψ j) => a.src) z) := p_trans _ _ _

theorem tauE_isLinear (i j : κ) (x : S.Tr (Ψ i) (Ψ j)) : IsLinearMap ℝ (fiberRestrict (pullbackProj (D i).p (fun a : S.Tr (Ψ i) (Ψ j) => a.src)) (D j).p (fun a : S.Tr (Ψ i) (Ψ j) => a.tgt)
    (tauE D i j) (tauE_covers i j) x) := by
  have hpp := (D i).B.isStrongBundleMap_pullbackProj' (S.isLocalScDiffeo_trSrc (Ψ i) (Ψ j)).isScSmoothMap
  obtain ⟨L₀, hL₀⟩ := isLinearMap_trans (D := D i) (D' := D j) x
  let L : _ →ₗ[ℝ] (D j).p ⁻¹' {x.tgt} := L₀.comp (hpp.fiberLinearMap x)
  refine isLinearMap_fiber_of_eq rfl _ L (fun v => ?_) L.isLinear
  obtain ⟨z, hz⟩ := v
  change _ = x at hz
  subst hz
  exact (hL₀ ⟨z.1.2, z.2⟩).symm

theorem HasBundleTransitions.mapsTo_one (H : HasBundleTransitions D) (i j : κ) : MapsTo (tauE D i j) ((D i).B.pullback (S.isLocalScDiffeo_trSrc (Ψ i) (Ψ j)).isScSmoothMap).oneSet (D j).B.oneSet := by
  have hpp := (D i).B.isStrongBundleMap_pullbackProj' (S.isLocalScDiffeo_trSrc (Ψ i) (Ψ j)).isScSmoothMap
  intro z hz
  obtain ⟨N, V, V', θ, Θ, hNo, haN, hl, hΘ⟩ := H i j z.1.1
  obtain ⟨Φ₁, Ψ₁, hΦ₁, -⟩ := hl.one
  obtain ⟨haV, -, h3⟩ := hΘ _ haN
  have e : tauE D i j z = Θ z.1.2 := (h3 z.1.2 z.2).symm
  rw [e]
  have h1 := hpp.mapsTo_oneSet hz
  have hu : (D i).p ((D i).B.oneVal ((D i).B.oneMk _ h1)) ∈ V := by
    rw [StrongBundle.oneVal_oneMk]; change (D i).p z.1.2 ∈ V; rw [z.2]; exact haV
  have := hΦ₁ _ hu
  rw [StrongBundle.oneVal_oneMk] at this
  change Θ (pullbackProj' (D i).p (fun a : S.Tr (Ψ i) (Ψ j) => a.src) z) ∈ _
  rw [← this]
  exact (D j).B.oneVal_mem _

/-- **The local form of the transitions gives Proposition 3.39 (1).** -/
theorem HasBundleTransitions.isBundleTrans (H : HasBundleTransitions D) : IsBundleTrans D := by
  intro i j
  have hsd := S.isLocalScDiffeo_trSrc (Ψ i) (Ψ j)
  have hpp := (D i).B.isStrongBundleMap_pullbackProj' hsd.isScSmoothMap
  have hmo := H.mapsTo_one i j
  have h : ((D i).B.pullback hsd.isScSmoothMap).IsStrongBundleMap (D j).B (fun a : S.Tr (Ψ i) (Ψ j) => a.tgt) (tauE D i j) := by
    refine isStrongBundleMap_of_local (tauE_covers i j) (tauE_isLinear i j) hmo fun a => ?_
    obtain ⟨N, V, V', θ, Θ, hNo, haN, hl, hΘ⟩ := H i j a
    obtain ⟨Ψ0, hΨ0⟩ := hl.zero
    obtain ⟨Φ₁, Ψ₁, hΦ₁, hd⟩ := hl.one
    refine ⟨N, hNo, haN, ?_, ?_⟩
    · have hpre := hNo.preimage ((D i).B.pullback hsd.isScSmoothMap).continuous
      refine (hΨ0.isScSmoothOn.comp (hpp.isScSmoothMap.mono hpre (subset_univ _)) fun z hz => ?_).congr fun z hz => (hΘ _ hz).2.2 z.1.2 z.2
      change (D i).p z.1.2 ∈ V
      rw [z.2]; exact (hΘ _ hz).1
    · have hpre := hNo.preimage (((D i).B.pullback hsd.isScSmoothMap).continuous.comp ((D i).B.pullback hsd.isScSmoothMap).continuous_oneVal)
      refine (hd.isScSmoothOn.comp (hpp.isScSmoothMap_one.mono hpre (subset_univ _)) fun u hu => ?_).congr fun u hu => ?_
      · change (D i).p ((D i).B.oneVal (oneRestrict _ _ _ hpp.mapsTo_oneSet u)) ∈ V
        rw [oneVal_oneRestrict]
        exact ((((D i).B.pullback hsd.isScSmoothMap).oneVal u).2).symm ▸ (hΘ _ hu).1
      · apply (D j).B.oneVal_injective
        have hu' : (D i).p ((D i).B.oneVal (oneRestrict _ _ _ hpp.mapsTo_oneSet u)) ∈ V := by
          rw [oneVal_oneRestrict]
          exact ((((D i).B.pullback hsd.isScSmoothMap).oneVal u).2).symm ▸ (hΘ _ hu).1
        rw [Function.comp_apply, hΦ₁ _ hu', oneVal_oneRestrict, oneVal_oneRestrict]
        exact (hΘ _ hu).2.2 _ (((D i).B.pullback hsd.isScSmoothMap).oneVal u).2
  refine ⟨h, fun a => ?_⟩
  obtain ⟨N, V, V', θ, Θ, hNo, haN, hl, hΘ⟩ := H i j a
  obtain ⟨W, W', σ, haW, hd⟩ := hsd a
  have hd₀ := hd.restrict (hd.isOpen_source.inter hNo) inter_subset_left
  have hi₁ := MBLocIso.of_isoOn ((D i).B.isStrongBundleIsoOn_pullbackProj' hsd.isScSmoothMap hd₀ a)
  have hsub : W' ∩ σ ⁻¹' (W ∩ N) ⊆ V := fun x hx => by
    have h2 := (hΘ _ hx.2.2).1
    rw [hd₀.right_inv x hx] at h2
    exact h2
  have hi := (hl.restrict hd₀.isOpen_target hsub).comp hi₁
  have hi' := hi.congr (f₁ := fun b : S.Tr (Ψ i) (Ψ j) => b.tgt) (Φ₁ := tauE D i j) (fun b hb => ((hΘ b hb.2).2.1).symm) fun z hz => (hΘ _ hz.2).2.2 z.1.2 z.2
  exact ⟨W ∩ N, _, ⟨haW, haN⟩, hi'.toIsoOn h⟩

variable (hB : IsBundleTrans D)

include hB in
/-- **The maps `K_i → |E_μ|` are open.** -/
theorem isOpenMap_mapE (i : κ) : @IsOpenMap _ _ _ (topE D) (mapE D i) := by
  intro W hW
  rw [isOpen_topE_iff]
  intro j
  have he : mapE D j ⁻¹' (mapE D i '' W) = pullbackProj' (D j).p (fun a : S.Tr (Ψ j) (Ψ i) => a.src) '' (tauE D j i ⁻¹' W) := by
    ext k'
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨k, hk, hkk⟩
      obtain ⟨a, h, rfl⟩ := (π_eq_iff k' k).1 hkk.symm
      exact ⟨⟨(a, k'), h⟩, hk, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hz, ((π_eq_iff _ _).2 ⟨z.1.1, z.2, rfl⟩).symm⟩
  rw [he]
  exact mb_isOpenMap_pullbackProj' (D j).B.continuous (S.isLocalScDiffeo_trSrc _ _).isOpenMap _ (hW.preimage (hB j i).choose.continuous)

/-- The map `G_i \ K_i → |E_μ|`. -/
def quotE (i : κ) : (GroupoidStr.translation (Ψ i).1.G (D i).K).OrbitSpace → μ.groupoid.OrbitSpace :=
  Quotient.lift (mapE D i) fun k k' h => by
    obtain ⟨⟨g, k₁⟩, h1, h2⟩ := h
    change k₁ = k at h1
    subst h1
    exact (π_eq_iff_self k₁ k').2 ⟨g, h2⟩

theorem quotE_injective (i : κ) : Injective (quotE (D := D) i) := by
  intro z z' h
  induction z using Quotient.inductionOn with | h k => ?_
  induction z' using Quotient.inductionOn with | h k' => ?_
  obtain ⟨g, hg⟩ := (π_eq_iff_self k k').1 h
  exact (GroupoidStr.π_eq_π_iff _).2 ⟨(g, k), rfl, hg⟩

theorem range_quotE (i : κ) : range (quotE (D := D) i) = range (mapE D i) := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    induction z using Quotient.inductionOn with | h k => ?_
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(GroupoidStr.translation (Ψ i).1.G (D i).K).π k, rfl⟩

include hB in
/-- **`G_i \ K_i → |E_μ|` is an open embedding.** -/
theorem isOpenEmbedding_quotE (i : κ) : @IsOpenEmbedding _ _ _ (topE D) (quotE (D := D) i) := by
  let _ := topE D
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_coinduced_dom.2 (continuous_mapE D i)) (quotE_injective i) fun U hU => ?_
  have hU' : IsOpen ((GroupoidStr.translation (Ψ i).1.G (D i).K).π ⁻¹' U) := hU
  have : quotE (D := D) i '' U = mapE D i '' ((GroupoidStr.translation (Ψ i).1.G (D i).K).π ⁻¹' U) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      induction z using Quotient.inductionOn with | h k => ?_
      exact ⟨k, hz, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(GroupoidStr.translation (Ψ i).1.G (D i).K).π k, hk, rfl⟩
  rw [this]
  exact isOpenMap_mapE hB i _ hU'

/-! ## 3. The projection -/

theorem continuous_projE : @Continuous _ _ (topE D) _ μ.proj.orbitMap :=
  continuous_iSup_dom.2 fun i => continuous_coinduced_dom.2 ((Ψ i).1.continuous_π_obj.comp (D i).B.continuous)

/-- Every point of `|E_μ|` over `[Ψ_i(q)]` is `[Ψ̄_i(k)]` for some `k ∈ K_q`. -/
theorem exists_mapE (e : μ.EObj) {i : κ} {q : (Ψ i).1.O} (hq : C.toGroupoidStr.π e.1 = C.toGroupoidStr.π ((Ψ i).1.obj q)) : ∃ k, (D i).p k = q ∧ mapE D i k = μ.groupoid.π e := by
  obtain ⟨φ, hs, ht⟩ := (GroupoidStr.π_eq_π_iff _).1 hq
  refine ⟨(D i).lift q (μ.act φ e hs.symm) ht, (D i).p_lift _ _ _, ?_⟩
  exact (congrArg μ.groupoid.π ((D i).obj_lift _ _ _)).trans (π_act φ e hs.symm)

theorem range_mapE (i : κ) : range (mapE D i) = μ.proj.orbitMap ⁻¹' (Ψ i).1.footprint := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    exact (Ψ i).1.π_obj_mem_footprint _
  · intro hz
    induction z using Quotient.inductionOn with | h e => ?_
    obtain ⟨x, hx⟩ := (Ψ i).1.mem_footprint_iff.1 hz
    obtain ⟨k, -, hk⟩ := exists_mapE (D := D) e (q := x) hx.symm
    exact ⟨k, hk⟩

/-- **The family covers `|C|`.** -/
def IsCovering (Ψ : κ → S.Unif) : Prop := ∀ α : C.Obj, ∃ i q, C.toGroupoidStr.π α = C.toGroupoidStr.π ((Ψ i).1.obj q)

variable (hcov : IsCovering Ψ)

include hcov

/-- **Uniqueness of the topology**: `topE` is the only topology for which all the maps `K_i → |E_μ|` are continuous and open. -/
theorem topE_unique {𝒯 : TopologicalSpace μ.groupoid.OrbitSpace} (h1 : ∀ i, @Continuous _ _ _ 𝒯 (mapE D i)) (h2 : ∀ i, @IsOpenMap _ _ _ 𝒯 (mapE D i)) : 𝒯 = topE D := by
  refine TopologicalSpace.ext_iff.2 fun W => ⟨fun hW => (isOpen_topE_iff D W).2 fun i => (h1 i).isOpen_preimage W hW, fun hW => ?_⟩
  have e : W = ⋃ i, mapE D i '' (mapE D i ⁻¹' W) := by
    ext z
    constructor
    · intro hz
      induction z using Quotient.inductionOn with | h e => ?_
      obtain ⟨i, x, hx⟩ := hcov e.1
      obtain ⟨k, -, hk⟩ := exists_mapE (D := D) e hx
      exact mem_iUnion.2 ⟨i, k, by rw [mem_preimage, hk]; exact hz, hk⟩
    · intro hz
      obtain ⟨i, k, hk, rfl⟩ := mem_iUnion.1 hz
      exact hk
  rw [e]
  exact isOpen_iUnion fun i => h2 i _ ((isOpen_topE_iff D W).1 hW i)

theorem isOpenMap_projE : @IsOpenMap _ _ (topE D) _ μ.proj.orbitMap := by
  intro U hU
  have he : μ.proj.orbitMap '' U = ⋃ i, ((fun q : (Ψ i).1.O => C.toGroupoidStr.π ((Ψ i).1.obj q)) ∘ (D i).p) '' (mapE D i ⁻¹' U) := by
    ext z
    simp only [mem_image, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      induction w using Quotient.inductionOn with | h e => ?_
      obtain ⟨i, x, hx⟩ := hcov e.1
      obtain ⟨k, hk, hke⟩ := exists_mapE (D := D) e hx
      refine ⟨i, k, by rw [hke]; exact hw, ?_⟩
      change C.toGroupoidStr.π ((Ψ i).1.obj ((D i).p k)) = C.toGroupoidStr.π e.1
      rw [hk]
      exact hx.symm
    · rintro ⟨i, k, hk, rfl⟩
      exact ⟨_, hk, rfl⟩
  rw [he]
  exact isOpen_iUnion fun i => ((Ψ i).1.isOpenMap_π_obj.comp (D i).B.isOpenMap_proj) _ ((isOpen_topE_iff D U).1 hU i)

theorem continuous_fiberE (α : C.Obj) : @Continuous _ _ _ (topE D) fun v : μ.V α => μ.groupoid.π (μ.objMk α v) := by
  let _ := topE D
  obtain ⟨i, q, h⟩ := hcov α
  obtain ⟨φ, hs, ht⟩ := (GroupoidStr.π_eq_π_iff _).1 h
  subst hs
  refine ((continuous_mapE D i).comp ((continuous_subtype_val.comp ((D i).fiber q).symm.continuous).comp ((castV μ ht).continuous.comp (μ.map φ).continuous))).congr fun v => ?_
  exact (congrArg μ.groupoid.π ((D i).obj_lift q (μ.act φ (μ.objMk _ v) rfl) ht)).trans (π_act _ _ _)

include hB in
/-- **`|E_μ|` is metrizable.** -/
theorem metrizable_topE : @MetrizableSpace μ.groupoid.OrbitSpace (topE D) := by
  let _ := topE D
  refine metrizableSpace_of_pullback μ.proj.orbitMap (continuous_projE (D := D)) fun z => ?_
  induction z using Quotient.inductionOn with | h α => ?_
  obtain ⟨i, x, hx⟩ := hcov α
  refine ⟨(Ψ i).1.footprint, (Ψ i).1.isOpen_footprint, (Ψ i).1.mem_footprint_iff.2 ⟨x, hx.symm⟩, ?_⟩
  rw [← range_mapE (D := D) i, ← range_quotE (D := D) i]
  have h1 : MetrizableSpace (D i).K := (D i).B.toMPolyfold0.metrizableSpace
  have : MetrizableSpace (GroupoidStr.translation (Ψ i).1.G (D i).K).OrbitSpace :=
    metrizableSpace_translation_orbitSpace fun g => ((D i).isStrongBundleMap_smul g).isScSmoothMap
  exact (isOpenEmbedding_quotE hB i).isEmbedding.toHomeomorph.symm.isEmbedding.metrizableSpace

/-! ## 4. The strong bundle -/

variable (D) in
/-- **The vector bundle `E_μ → C`** (Definition 17.7.1 of the book). -/
def bundleGCT : C.VectorBundle where
  toBanachFunctor := μ
  topE := topE D
  metrizableE := metrizable_topE hB hcov
  continuous_fiber := continuous_fiberE hcov
  surjective_orbitProj z := by
    induction z using Quotient.inductionOn with | h α => ?_
    exact ⟨μ.groupoid.π (μ.objMk α 0), rfl⟩
  continuous_orbitProj := continuous_projE
  isOpenMap_orbitProj := isOpenMap_projE hcov

variable (D) in
/-- **The strong bundle uniformizer `Ψ̄_i : G_i ⋉ K_i → E_μ`** (Definition 17.7.2 of the book). -/
def bundleUnif (i : κ) : (bundleGCT D hB hcov).StrongBundleUniformizer where
  base := (Ψ i).1
  K := (D i).K
  p := (D i).p
  B := (D i).B
  p_smul := (D i).p_smul
  isStrongBundleMap_smul := (D i).isStrongBundleMap_smul
  fiber := (D i).fiber
  obj_smul := (D i).obj_smul
  isOpenEmbedding_orbitMap := by
    refine (congrArg (@IsOpenEmbedding _ _ _ (topE D)) ?_).mp (isOpenEmbedding_quotE hB i)
    funext z
    induction z using Quotient.inductionOn with | h k => ?_
    rfl
  range_orbitMap := by
    refine Eq.trans (congrArg range ?_) ((range_quotE (D := D) i).trans (range_mapE i))
    funext z
    induction z using Quotient.inductionOn with | h k => ?_
    rfl

variable (D) in
/-- The strong bundle uniformizers over `Ψ_i ∈ F(α)` (Definition 17.7.3 of the book). -/
def bundleConstruction : (bundleGCT D hB hcov).StrongBundleUniformizerConstruction S where
  F α := {Ψb | ∃ i, Ψb = bundleUnif D hB hcov i ∧ (Ψ i).1 ∈ S.F α}
  base_mem α Ψb h := by
    obtain ⟨i, rfl, hi⟩ := h
    exact hi

theorem transT_eq (i j : κ) (hi : ∃ α, bundleUnif D hB hcov i ∈ (bundleConstruction D hB hcov).F α) (hj : ∃ α, bundleUnif D hB hcov j ∈ (bundleConstruction D hB hcov).F α) :
    (bundleConstruction D hB hcov).transT ⟨_, hi⟩ ⟨_, hj⟩ = tauE D i j := rfl

/-- **Proposition 3.39 (1) of the memoir** for the family. -/
theorem proposition_3_39 : Proposition_3_39 (bundleConstruction D hB hcov) := by
  have key : ∀ Ψb : (bundleConstruction D hB hcov).Unif, ∃ i h, Ψb = ⟨bundleUnif D hB hcov i, h⟩ := by
    rintro ⟨_, α, i, rfl, hi⟩
    exact ⟨i, _, rfl⟩
  refine ⟨fun Ψb Ψb' => ?_, fun Ψb Ψb' a => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := key Ψb
    obtain ⟨j, hj, rfl⟩ := key Ψb'
    exact (hB i j).choose
  · obtain ⟨i, hi, rfl⟩ := key Ψb
    obtain ⟨j, hj, rfl⟩ := key Ψb'
    exact (hB i j).choose_spec a

theorem hasBundleUniformizersOnClasses (hF : ∀ i q, (Ψ i).1 ∈ S.F ((Ψ i).1.obj q)) : HasBundleUniformizersOnClasses (bundleConstruction D hB hcov) := fun z => by
  induction z using Quotient.inductionOn with | h α => ?_
  obtain ⟨i, q, h⟩ := hcov α
  exact ⟨_, h.symm, _, i, rfl, hF i q⟩

/-- **The strong polyfold bundle `|E_μ| → |C|`** over the polyfold `|C|`, independent of the covering family of uniformizers. -/
theorem strongPolyfoldBundle (hZ : S.IsZhou) (hE : S.IsEffective) (hF : ∀ i q, (Ψ i).1 ∈ S.F ((Ψ i).1.obj q)) :
    ∃ W : StrongPolyfoldBundle (bundleGCT D hB hcov).proj.orbitMap, W.polyfold = S.polyfoldClass hZ ∧
      ∀ c : (ofProposition_3_39 (bundleConstruction D hB hcov) (proposition_3_39 hB hcov)).BundleCoveringFamily,
        W = bundleOf hZ hE (ofProposition_3_39 (bundleConstruction D hB hcov) (proposition_3_39 hB hcov)) c :=
  strongPolyfoldBundle_of_3_39 hZ hE _ _ (hasBundleUniformizersOnClasses hB hcov hF)

variable (D) in
/-- The strong polyfold bundle construction (Definition 17.7.4 of the book) of the family. -/
abbrev bundlePre : (bundleGCT D hB hcov).StrongPolyfoldBundleConstruction S := ofProposition_3_39 (bundleConstruction D hB hcov) (proposition_3_39 hB hcov)

variable (hZ : S.IsZhou) (hE : S.IsEffective) (hF : ∀ i q, (Ψ i).1 ∈ S.F ((Ψ i).1.obj q))

variable (D) in
/-- **The strong polyfold bundle structure of `|E_μ| → |C|`.** -/
def bundleClass : StrongPolyfoldBundle (bundleGCT D hB hcov).proj.orbitMap :=
  bundleOf hZ hE (bundlePre D hB hcov) (exists_bundleCoveringFamily (bundlePre D hB hcov) (hasBundleUniformizersOnClasses hB hcov hF)).some

/-- It is given by every covering family of the uniformizers `Ψ̄_i`. -/
theorem bundleClass_eq (c : (bundlePre D hB hcov).BundleCoveringFamily) : bundleClass D hB hcov hZ hE hF = bundleOf hZ hE (bundlePre D hB hcov) c := bundleOf_eq hZ hE _ _ c

/-- It lies over the polyfold structure of `|C|`. -/
theorem polyfold_bundleClass : (bundleClass D hB hcov hZ hE hF).polyfold = S.polyfoldClass hZ := polyfold_bundleOf hZ hE _ _

/-! ## 5. Sections given by natural families of vectors -/

section Sections

variable {σ : ∀ α : C.Obj, μ.V α} (hσ : ∀ φ : C.Mor, μ.map φ (σ (C.toGroupoidStr.src φ)) = σ (C.toGroupoidStr.tgt φ))
  {s : ∀ i, (Ψ i).1.O → (D i).K} (hs : ∀ i, (D i).B.IsScSmoothSection (s i)) (hsσ : ∀ i q, (D i).obj (s i q) = μ.objMk _ (σ ((Ψ i).1.obj q)))

omit hcov in
include hσ in
/-- The class `[(α, σ(α))]` depends only on the class of `α`. -/
theorem π_natural {α β : C.Obj} (h : C.toGroupoidStr.π α = C.toGroupoidStr.π β) : μ.groupoid.π (μ.objMk α (σ α)) = μ.groupoid.π (μ.objMk β (σ β)) := by
  obtain ⟨φ, rfl, rfl⟩ := (GroupoidStr.π_eq_π_iff _).1 h
  refine (π_act φ (μ.objMk _ (σ _)) rfl).symm.trans (congrArg μ.groupoid.π ?_)
  rw [act_objMk, hσ φ]

omit hcov in
include hσ in
/-- The vanishing of `σ(α)` depends only on the class of `α`. -/
theorem natural_eq_zero_iff {α β : C.Obj} (h : C.toGroupoidStr.π α = C.toGroupoidStr.π β) : σ α = 0 ↔ σ β = 0 := by
  obtain ⟨φ, rfl, rfl⟩ := (GroupoidStr.π_eq_π_iff _).1 h
  rw [← hσ φ]
  exact (μ.map φ).map_eq_zero_iff.symm

include hs hsσ in
/-- In every model the section functor `x ↦ (x, σ(Ψ(x)))` is sc-smooth. -/
theorem isScSmoothSection_modelSection {ι : Type 1} (Ψb : ι → (bundlePre D hB hcov).Unif) :
    ((bundlePre D hB hcov).modelSEP Ψb).B.IsScSmoothSection (modelSection (bundlePre D hB hcov) Ψb σ) := by
  rw [eq_sigmaSection_pieces (p := fun i => (Ψb i).1.p) (modelSection (bundlePre D hB hcov) Ψb σ) (isSection_modelSection (bundlePre D hB hcov) Ψb σ)]
  refine (isScSmoothSection_sigma_iff (fun i => (Ψb i).1.B) _).2 fun j => ?_
  have hobj : ∀ z, (Ψb j).1.obj (sectionPiece (p := fun i => (Ψb i).1.p) (modelSection (bundlePre D hB hcov) Ψb σ) (isSection_modelSection (bundlePre D hB hcov) Ψb σ) j z) =
      μ.objMk _ (σ ((Ψb j).1.base.obj z)) := fun z => by
    have h1 := bundleModelObj_modelSection (bundlePre D hB hcov) Ψb σ ⟨j, z⟩
    have h2 := mk_sigmaLift (Y := fun i => (Ψb i).1.K) j (modelSection (bundlePre D hB hcov) Ψb σ ⟨j, z⟩) (congrArg Sigma.fst (modelP_modelSection (bundlePre D hB hcov) Ψb σ ⟨j, z⟩))
    rw [← h2] at h1
    exact h1
  revert hobj
  generalize sectionPiece (p := fun i => (Ψb i).1.p) (modelSection (bundlePre D hB hcov) Ψb σ) (isSection_modelSection (bundlePre D hB hcov) Ψb σ) j = f
  revert f
  obtain ⟨Φ, α, i, rfl, hi⟩ := Ψb j
  intro f hobj
  have : f = s i := funext fun z => (D i).obj_injective ((hobj z).trans (hsσ i z).symm)
  rw [this]
  exact hs i

include hσ hs hsσ in
/-- **A natural family of vectors `σ(α) ∈ μ(α)`, which is given by sc-smooth sections in the charts, defines exactly one sc-smooth section `f` of the strong polyfold bundle, with
`f([α]) = [(α, σ(α))]`.** So `f` is independent of the representatives and of the charts. -/
theorem existsUnique_scSection : ∃! f : StrongPolyfoldBundle.ScSection (bundleClass D hB hcov hZ hE hF), ∀ α : C.Obj, f.toFun (C.toGroupoidStr.π α) = μ.groupoid.π (μ.objMk α (σ α)) := by
  let c := (exists_bundleCoveringFamily (bundlePre D hB hcov) (hasBundleUniformizersOnClasses hB hcov hF)).some
  have hF' := modelSection_mem_sectionFunctors (bundlePre D hB hcov) c.Ψ (σ := σ) hσ (isScSmoothSection_modelSection hB hcov hs hsσ c.Ψ)
  let a : StrongPolyfoldBundle.SectionRep (bundleClass D hB hcov hZ hE hF) := sectionRepOfFunctor (g2cStructure hZ hE (bundleConstruction D hB hcov) (proposition_3_39 hB hcov) c) rfl _ hF'
  have key : ∀ α : C.Obj, a.f (C.toGroupoidStr.π α) = μ.groupoid.π (μ.objMk α (σ α)) := fun α => by
    obtain ⟨x, hx⟩ := a.S.surjective_γπ (C.toGroupoidStr.π α)
    have h1 := a.comm x
    have hx' : a.S.γ (a.S.A.X.π x) = C.toGroupoidStr.π α := hx
    rw [hx'] at h1
    refine h1.trans ?_
    have h2 : a.S.Γ (a.S.A.E.toEpGroupoid.π (a.F x)) = μ.groupoid.π ((bundlePre D hB hcov).bundleModelObj c.Ψ (modelSection (bundlePre D hB hcov) c.Ψ σ x)) := rfl
    refine h2.trans ((congrArg μ.groupoid.π (bundleModelObj_modelSection (bundlePre D hB hcov) c.Ψ σ x)).trans ?_)
    exact π_natural hσ hx
  refine ⟨Quotient.mk _ a, key, fun f hf => ?_⟩
  refine StrongPolyfoldBundle.ScSection.ext_toFun (funext fun z => ?_)
  induction z using Quotient.inductionOn with | h α => ?_
  exact (hf α).trans (key α).symm

variable (D) in
/-- **The section `[α] ↦ [(α, σ(α))]`** of the strong polyfold bundle. -/
def naturalSection : StrongPolyfoldBundle.ScSection (bundleClass D hB hcov hZ hE hF) := (existsUnique_scSection hB hcov hZ hE hF hσ hs hsσ).choose

theorem naturalSection_apply (α : C.Obj) : (naturalSection D hB hcov hZ hE hF hσ hs hsσ).toFun (C.toGroupoidStr.π α) = μ.groupoid.π (μ.objMk α (σ α)) :=
  (existsUnique_scSection hB hcov hZ hE hF hσ hs hsσ).choose_spec.1 α

/-- **The zero set of the section consists of the classes `[α]` with `σ(α) = 0`.** -/
theorem mem_solutionSet_naturalSection (α : C.Obj) : C.toGroupoidStr.π α ∈ (naturalSection D hB hcov hZ hE hF hσ hs hsσ).solutionSet ↔ σ α = 0 := by
  let c := (exists_bundleCoveringFamily (bundlePre D hB hcov) (hasBundleUniformizersOnClasses hB hcov hF)).some
  have hF' := modelSection_mem_sectionFunctors (bundlePre D hB hcov) c.Ψ (σ := σ) hσ (isScSmoothSection_modelSection hB hcov hs hsσ c.Ψ)
  let a : StrongPolyfoldBundle.SectionRep (bundleClass D hB hcov hZ hE hF) := sectionRepOfFunctor (g2cStructure hZ hE (bundleConstruction D hB hcov) (proposition_3_39 hB hcov) c) rfl _ hF'
  have e : naturalSection D hB hcov hZ hE hF hσ hs hsσ = Quotient.mk _ a := by
    refine StrongPolyfoldBundle.ScSection.ext_toFun (funext fun z => ?_)
    obtain ⟨x, rfl⟩ := a.S.surjective_γπ z
    refine Eq.trans ?_ (a.comm x).symm
    refine (naturalSection_apply hB hcov hZ hE hF hσ hs hsσ _).trans ?_
    exact congrArg μ.groupoid.π (bundleModelObj_modelSection (bundlePre D hB hcov) c.Ψ σ x).symm
  rw [e, a.solutionSet_eq]
  constructor
  · rintro ⟨x, hx, h⟩
    exact (natural_eq_zero_iff hσ h).1 ((modelSection_eq_fiberZero_iff (bundlePre D hB hcov) c.Ψ σ x).1 hx)
  · intro h
    obtain ⟨x, hx⟩ := a.S.surjective_γπ (C.toGroupoidStr.π α)
    exact ⟨x, (modelSection_eq_fiberZero_iff (bundlePre D hB hcov) c.Ψ σ x).2 ((natural_eq_zero_iff hσ hx).2 h), hx⟩

end Sections

end Family

end SFT
