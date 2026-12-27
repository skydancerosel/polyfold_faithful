import SFT.Invariance.GermCross
import SFT.Invariance.FloorGermCompare
import SFT.Invariance.FloorCoordChange
import SFT.Invariance.FloorGluing
import SFT.Hamiltonian.FaceBlockChart
import SFT.Hamiltonian.FaceCoordinates
import SFT.Perturbation.ProductPositionVariations

/-!
# The coordinates of the floors for all germs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14, 15 and §18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 2.4.1 and §13.5.

Let `𝔤` be any germ of variations of a building with two floors whose parts are the floors (`IsFloorGerm`), and let `F.germ` be the germ which is made from compatible charts. Both parametrize variations with the same interface, so `𝔤` factors through `F.germ` near `0`. The two parts then differ by one morphism each.

* **`FaceSetup.exists_factor`**: a germ with constant degeneracy index factors through `F.germ` by an sc¹-map `κ`.
* **`IsFloorGerm.eventually_degIndex`**: along a germ whose parts are the floors the degeneracy index is constant.
* `eventually_mor_of_restrictsToFloor`: the parts of two germs with the same floors are isomorphic, with the restrictions of the forms.
* **`IsFloorGerm.exists_change`**: the derivatives and the restrictions of two germs with the same floors differ by the transition of the charts at `x` and by one morphism `x'_u → x_u`, `x'_v → x_v` for each floor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section Factor

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) {ι : Type} [Fintype ι] (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))

/-- The projection to the parameters without `r`. -/
def FaceSetup.varOp (F : FaceSetup a x 𝒥) : ScOperator F.X.Sp F.X.Var where
  lvl m := (ContinuousLinearMap.snd ℝ (Fin F.X.B.top → ℝ) (((ScBanach.const (FloorNode F.X.B → ℂ)).prod (ZSp δ F.X.hB F.X.N)) m)).prodMap (ContinuousLinearMap.id ℝ F.X.𝓕.DefPar)
  incl_comm _ _ := rfl

theorem FaceSetup.varOp_apply (p : F.X.Sp 0) : F.varOp 0 p = (p.1.2, p.2) := rfl

/-- **A germ with constant degeneracy index factors through the germ of compatible charts.** -/
theorem FaceSetup.exists_factor (hx : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet) {B : Type} {xb : B → a.S.A.X.PObj.Level 1} {Y : Type} {G₁ : Y → ScBanach} (𝔤 : VarGerm a.S.A x xb G₁)
    (hd : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), a.S.A.X.PObj.degIndex (𝔤.pt u) = a.S.A.X.PObj.degIndex (a.S.A.X.PObj.levelVal 1 x)) :
    ∃ (U₁ : Set (𝔤.V 0)) (κ : 𝔤.V 0 → F.X.Var 0), IsOpen U₁ ∧ (0 : 𝔤.V 0) ∈ U₁ ∧ U₁ ⊆ 𝔤.U ∧ IsSc1 (E := 𝔤.V) (F := F.X.Var) U₁ κ ∧ MapsTo κ U₁ U ∧ κ 0 = 0 ∧ ∀ u ∈ U₁, (F.germ G Λ).pt (κ u) = 𝔤.pt u := by
  obtain ⟨U₂, a1, a2, a3, a4, -⟩ := 𝔤.exists_isSc1_read hx ((F.germ G Λ).point hx)
  let rd : 𝔤.V 0 → F.X.Sp 0 := fun u => F.T.chart.φ (𝔤.pt u)
  have hrd : IsSc1 (E := 𝔤.V) (F := F.X.Sp) U₂ rd := a4
  have hrd0 : rd 0 = F.X.center := (congrArg F.T.chart.φ 𝔤.pt_zero).trans (congrArg Subtype.val F.pt_center)
  let κ : 𝔤.V 0 → F.X.Var 0 := fun u => F.varOp 0 (rd u) - F.varOp 0 F.X.center
  have hsm : F.varOp 0 F.X.center ∈ F.X.Var.smooth := by
    refine (F.X.Var.mem_smooth_iff).2 fun m => ?_
    obtain ⟨y, hy⟩ := (F.X.Sp.mem_smooth_iff).1 (F.X.center_smooth F.smooth_center) m
    have hy' : F.X.Sp.toBase m y = F.X.center := hy
    exact ⟨F.varOp.lvl m y, (F.varOp.toBase_comm m y).trans (congrArg (F.varOp 0) hy')⟩
  have hκ : IsSc1 (E := 𝔤.V) (F := F.X.Var) U₂ κ := by
    have h1 : IsScSmooth (E := F.X.Sp) (F := F.X.Var) univ fun p => F.varOp 0 p - F.varOp 0 F.X.center := ((F.varOp).isScSmooth (isScDomain_univ _)).sub (isScDomain_univ _) (isScSmooth_const_of_mem_smooth (isScDomain_univ _) hsm)
    exact (theorem_1_3_1' (relOpen_univ a2).isScDomain (isScDomain_univ _) hrd h1.isSc1 (mapsTo_univ _ _)).1
  have hκ0 : κ 0 = 0 := by change F.varOp 0 (rd 0) - _ = 0; rw [hrd0, sub_self]
  have cκ : Tendsto κ (𝓝 0) (𝓝 0) := by
    have h1 := (hκ.choose_spec.isSc0.continuousOn_base.continuousAt (a2.mem_nhds a3)).tendsto
    rwa [hκ0] at h1
  have cp : Tendsto 𝔤.pt (𝓝 0) (𝓝 (a.S.A.X.PObj.levelVal 1 x)) := by
    have cg : ContinuousAt 𝔤.g 0 := 𝔤.smooth_g.isSc1.isSc0.continuousOn_base.continuousAt (𝔤.isOpen.mem_nhds 𝔤.zero_mem)
    have h1 := (𝔤.c.φ.continuousOn_invFun (𝔤.g 0) (𝔤.maps_g 𝔤.zero_mem)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨cg.tendsto, mem_of_superset (𝔤.isOpen.mem_nhds 𝔤.zero_mem) 𝔤.maps_g⟩)
    exact (congrArg 𝓝 𝔤.pt_zero) ▸ h1
  obtain ⟨U₁, b1, b2, b3⟩ := _root_.mem_nhds_iff.1 ((a2.eventually_mem a3).and (hd.and ((cκ.eventually (G.isOpen.eventually_mem G.zero_mem)).and (cp.eventually (F.t.iso.base.isOpen_source.eventually_mem F.t.mem)))))
  have hx1 : a.S.A.X.PObj.degIndex (a.S.A.X.PObj.levelVal 1 x) = F.T.i.X.B.top := (F.T.degIndex_eq_top_iff F.t.mem).2 fun m => (congrArg (fun p : F.X.O => p.1.1.1 m) F.pt_center).trans (center_r (X := F.X) m)
  refine ⟨U₁, κ, b2, b3, fun u hu => a1 (b1 hu).1, hκ.of_subset fun u hu => (b1 hu).1, fun u hu => (b1 hu).2.2.1, hκ0, fun u hu => ?_⟩
  obtain ⟨-, c2, -, c4⟩ := b1 hu
  have hr := (F.T.degIndex_eq_top_iff c4).1 (c2.trans hx1)
  have h4 : F.X.center + F.X.ins 0 (κ u) = (F.T.pt (𝔤.pt u)).1 := by
    refine Prod.ext (Prod.ext (funext fun m => ?_) (Prod.ext ?_ ?_)) ?_
    · exact (add_zero _).trans ((center_r (X := F.X) m).trans (hr m).symm)
    · exact add_sub_cancel _ _
    · exact add_sub_cancel _ _
    · exact add_sub_cancel _ _
  have h5 : F.X.var (κ u) = (F.T.pt (𝔤.pt u)).1 := (congrArg F.X.retr h4).trans (F.X.retr.apply_eq_self_of_mem_retract (F.T.pt (𝔤.pt u)).2)
  exact (congrArg F.T.chart.φ.symm h5).trans (F.T.chart.φ.symm_apply_apply (F.T.chart_source.symm.subset c4))

end Factor

section Floors

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {x : R.S.A.X.PObj.Level 1} {T T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥 𝒥' : Type} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {xb' : 𝒥' → R.S.A.X.PObj.Level 1}
  {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Tb' : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb' b))} {Y Y' : Type} {G : Y → ScBanach} {G' : Y' → ScBanach} {bv bu : 𝒥} {bv' bu' : 𝒥'}

/-- The degeneracy index is the number of the interfaces of the building. -/
theorem ChartTriv.degIndex_eq_top {y₀ y : R.S.A.Obj} (T : ChartTriv R y₀) (hy : y ∈ T.V) : R.S.A.X.PObj.degIndex y = (T.bld y).data.top := (T.degIndex_eq hy).trans (T.i.X.degIndex_eq (T.ψ y))

/-- The degeneracy index is upper semicontinuous. -/
theorem ChartTriv.eventually_degIndex_le {y₀ : R.S.A.Obj} (T : ChartTriv R y₀) : ∀ᶠ y in 𝓝 y₀, R.S.A.X.PObj.degIndex y ≤ R.S.A.X.PObj.degIndex y₀ := by
  have h1 : ContinuousAt (fun y => (T.pt y).1.1.1) y₀ :=
    (continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown))).continuousAt.comp (T.iso.base.isScSmoothOn.continuousOn.continuousAt (T.iso.base.isOpen_source.mem_nhds T.mem))
  have h2 : ∀ᶠ y in 𝓝 y₀, ∀ m, (T.pt y₀).1.1.1 m ≠ 0 → (T.pt y).1.1.1 m ≠ 0 := eventually_all.2 fun m => by
    by_cases h : (T.pt y₀).1.1.1 m = 0
    · exact Eventually.of_forall fun y hc => absurd h hc
    · exact (((continuous_apply m).continuousAt.comp h1).eventually_ne h).mono fun y hy _ => hy
  filter_upwards [h2, T.iso.base.isOpen_source.mem_nhds T.mem] with y a1 a2
  rw [T.degIndex_eq a2, T.degIndex_eq T.mem, T.i.X.polyfold_isTame.2, T.i.X.polyfold_isTame.2]
  exact Finset.card_le_card fun m hm => by
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, by_contra fun hc => a1 m hc hm.2⟩

/-- **Along a germ whose parts are the floors the degeneracy index is constant.** -/
theorem IsFloorGerm.eventually_degIndex {𝔤 : VarGerm R.S.A x xb G} (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) : ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), R.S.A.X.PObj.degIndex (𝔤.pt w) = R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) := by
  have cp : Tendsto 𝔤.pt (𝓝 0) (𝓝 (R.S.A.X.PObj.levelVal 1 x)) := 𝔤.pt_zero ▸ 𝔤.continuousAt_pt.tendsto
  have h1 : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = 1 := (T.degIndex_eq_top T.mem).trans (hg.iso.some.top.trans (top_join ..))
  filter_upwards [cp.eventually T.eventually_degIndex_le, hg.upp, cp.eventually (T.iso.base.isOpen_source.mem_nhds T.mem)] with w a1 a2 a3
  refine le_antisymm a1 ?_
  rw [h1, T.degIndex_eq_top a3]
  exact a2.choose

variable {f : R.S.A.Obj → R.S.A.W}

/-- **The parts of two germs with the same floor are isomorphic**, with the restrictions of the forms. -/
theorem eventually_mor_of_restrictsToFloor {𝔤 : VarGerm R.S.A x xb G} {𝔤' : VarGerm R.S.A x xb' G'} {b : 𝒥} {b' : 𝒥'} {s : ℕ} {κ : 𝔤.V 0 → 𝔤'.V 0} (cκ : Tendsto κ (𝓝 0) (𝓝 0)) (hκ : ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), 𝔤'.pt (κ w) = 𝔤.pt w)
    (h : ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), RestrictsToFloor T (Tb b) (𝔤.pt w) (𝔤.ptb b w) s fun a a' => ((𝔤.cb b) a').2 = 𝔤.n b w (𝔤.c a).2) (h' : ∀ᶠ w in 𝓝 (0 : 𝔤'.V 0), RestrictsToFloor T' (Tb' b') (𝔤'.pt w) (𝔤'.ptb b' w) s fun a a' => ((𝔤'.cb b') a').2 = 𝔤'.n b' w (𝔤'.c a).2) :
    ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), 𝔤'.pt (κ w) = 𝔤.pt w ∧ ∃ φ : R.S.A.Mor, R.S.A.X.src φ = 𝔤'.ptb b' (κ w) ∧ R.S.A.X.tgt φ = 𝔤.ptb b w ∧ ∀ a, R.S.A.P a = 𝔤.pt w →
      ∃ (w₁ w₂ : R.S.A.W) (h2 : R.S.A.P w₂ = R.S.A.X.src φ), ((𝔤.cb b) w₁).2 = 𝔤.n b w (𝔤.c a).2 ∧ ((𝔤'.cb b') w₂).2 = 𝔤'.n b' (κ w) (𝔤'.c a).2 ∧ R.S.A.E.μ ⟨(φ, w₂), h2⟩ = w₁ := by
  have cp : Tendsto 𝔤.pt (𝓝 0) (𝓝 (R.S.A.X.PObj.levelVal 1 x)) := 𝔤.pt_zero ▸ 𝔤.continuousAt_pt.tendsto
  have cb : Tendsto (𝔤.ptb b) (𝓝 0) (𝓝 (R.S.A.X.PObj.levelVal 1 (xb b))) := 𝔤.ptb_zero b ▸ (((𝔤.cb b).φ.continuousOn_invFun.comp (𝔤.smooth_gb b).isSc1.isSc0.continuousOn_base (𝔤.maps_gb b)).continuousAt (𝔤.isOpen.mem_nhds 𝔤.zero_mem)).tendsto
  have cb' : Tendsto (𝔤'.ptb b') (𝓝 0) (𝓝 (R.S.A.X.PObj.levelVal 1 (xb' b'))) := 𝔤'.ptb_zero b' ▸ (((𝔤'.cb b').φ.continuousOn_invFun.comp (𝔤'.smooth_gb b').isSc1.isSc0.continuousOn_base (𝔤'.maps_gb b')).continuousAt (𝔤'.isOpen.mem_nhds 𝔤'.zero_mem)).tendsto
  filter_upwards [hκ, h, cκ.eventually h', cp.eventually (T.iso.base.isOpen_source.mem_nhds T.mem), cp.eventually (T'.iso.base.isOpen_source.mem_nhds T'.mem), cb.eventually ((Tb b).iso.base.isOpen_source.mem_nhds (Tb b).mem), (cb'.comp cκ).eventually ((Tb' b').iso.base.isOpen_source.mem_nhds (Tb' b').mem)] with w a1 a2 a3 a4 a5 a6 a7
  rw [a1] at a3
  exact ⟨a1, RestrictsToFloor.exists_mor a4 a5 a6 a7 a2 a3⟩

/-- **The change of the germ.** Let `𝔤`, `𝔤'` be germs over the same object whose parts are the same floors, let `𝔤` factor through `𝔤'` by `κ`, and let `ρ'` be a functional `≠ 0` with the kernel `Dg'(0)(V')`. Then there are morphisms `σ_u : x'_u → x_u`, `σ_v : x'_v → x_v` with

`Dg(0) = Dg'(0) ∘ Dκ(0)`, `Dg_u(0) = Tσ_u ∘ Dg'_u(0) ∘ Dκ(0)`, `n_u(0) = μ(σ_u, ·) ∘ n'_u(0)`, and the same for `v`,

up to the transition of the charts at `x`, and `ρ`, `ρ'` are proportional. -/
theorem IsFloorGerm.exists_change (𝔤 : PartGerm R.S.A f x xb G) (𝔤' : PartGerm R.S.A f x xb' G') (hg : IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv bu) (hg' : IsFloorGerm hv hu M T' Tb' 𝔤'.toVarGerm bv' bu')
    {U₁ : Set (𝔤.V 0)} (hU₁ : IsOpen U₁) (h0U : (0 : 𝔤.V 0) ∈ U₁) (hs : U₁ ⊆ 𝔤.U) {κ : 𝔤.V 0 → 𝔤'.V 0} (hκ : IsSc1 (E := 𝔤.V) (F := 𝔤'.V) U₁ κ) (hκU : MapsTo κ U₁ 𝔤'.U) (hκ0 : κ 0 = 0) (hκp : ∀ w ∈ U₁, 𝔤'.pt (κ w) = 𝔤.pt w)
    (hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) (hxb' : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) ∈ R.S.A.X.PObj.smoothSet)
    (ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t) (ρ' : ↥(𝔤'.point hx).T →L[ℝ] ℝ) (hρ' : ∀ t, ρ' t = 0 ↔ ∃ v, 𝔤'.dg hx v = t) (hne : ρ' ≠ 0) :
    ∃ (j : 𝔤.V 0 →L[ℝ] 𝔤'.V 0) (σu : R.S.A.Mor) (u1 : R.S.A.X.src σu = R.S.A.X.PObj.levelVal 1 (xb' bu')) (u2 : R.S.A.X.tgt σu = R.S.A.X.PObj.levelVal 1 (xb bu)) (σv : R.S.A.Mor) (v1 : R.S.A.X.src σv = R.S.A.X.PObj.levelVal 1 (xb' bv')) (v2 : R.S.A.X.tgt σv = R.S.A.X.PObj.levelVal 1 (xb bv)),
      (∀ w, 𝔤.dg hx w = (𝔤'.point hx).transferT (𝔤.point hx) (𝔤'.dg hx (j w))) ∧
      (∀ w, 𝔤.dgb hxb bu w = crossT R.S.A.E σu u1 u2 (hxb' bu') (hxb bu) (𝔤'.pointb hxb' bu') (𝔤.pointb hxb bu) (𝔤'.dgb hxb' bu' (j w))) ∧
      (∀ w, 𝔤.dgb hxb bv w = crossT R.S.A.E σv v1 v2 (hxb' bv') (hxb bv) (𝔤'.pointb hxb' bv') (𝔤.pointb hxb bv) (𝔤'.dgb hxb' bv' (j w))) ∧
      (∀ k, 𝔤.res hx hxb bu ((𝔤'.point hx).transferK (𝔤.point hx) k) = crossK R.S.A.E σu u1 u2 (hxb' bu') (hxb bu) (𝔤'.pointb hxb' bu') (𝔤.pointb hxb bu) (𝔤'.res hx hxb' bu' k)) ∧
      (∀ k, 𝔤.res hx hxb bv ((𝔤'.point hx).transferK (𝔤.point hx) k) = crossK R.S.A.E σv v1 v2 (hxb' bv') (hxb bv) (𝔤'.pointb hxb' bv') (𝔤.pointb hxb bv) (𝔤'.res hx hxb' bv' k)) ∧
      ∃ c : ℝ, c ≠ 0 ∧ ∀ t, ρ ((𝔤'.point hx).transferT (𝔤.point hx) t) = c * ρ' t := by
  have cκ : Tendsto κ (𝓝 0) (𝓝 0) := by
    have h1 := (hκ.choose_spec.isSc0.continuousOn_base.continuousAt (hU₁.mem_nhds h0U)).tendsto
    rwa [hκ0] at h1
  have hp : ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), 𝔤'.pt (κ w) = 𝔤.pt w := eventually_of_mem (hU₁.mem_nhds h0U) hκp
  have mu := eventually_mor_of_restrictsToFloor (𝔤 := 𝔤.toVarGerm) (𝔤' := 𝔤'.toVarGerm) (T := T) (T' := T') (Tb := Tb) (Tb' := Tb') (b := bu) (b' := bu') (s := 1) (κ := κ) cκ hp hg.upp hg'.upp
  have mv := eventually_mor_of_restrictsToFloor (𝔤 := 𝔤.toVarGerm) (𝔤' := 𝔤'.toVarGerm) (T := T) (T' := T') (Tb := Tb) (Tb' := Tb') (b := bv) (b' := bv') (s := 0) (κ := κ) cκ hp hg.low hg'.low
  exact PartGerm.exists_change 𝔤 𝔤' hU₁ h0U hs hκ hκU hκ0 hx hxb hxb' mu mv ρ hρ ρ' hρ' hne

end Floors

end SFT

/-! The statement of this theorem is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/
run_cmd
  for n in ["exists_change"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
