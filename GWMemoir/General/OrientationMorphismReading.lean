import GWMemoir.General.OrientationAtlas
import GWMemoir.General.OrientationSlices
import GWMemoir.General.OrientationFullCharts

/-!
# The tangent maps of the morphisms in full charts

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Appendix 5.11; HWZ, *Polyfold and Fredholm Theory*, Chapters 7, 12.

For a morphism `σ : x → x'` of an ep-groupoid the map `Tφ : T_x X → T_{x'} X` is the derivative of the local
diffeomorphism `t ∘ s⁻¹`.  In two charts in which the retractions are the identity it is the derivative of the
coordinate map.

* `cutPt`, `transferT_cutPt`: the restriction of a chart point to an open set;
* `morTq`, `morTx_eq_morTq`: the map `Tφ` read in two arbitrary chart points;
* **`morTq_apply_eq`**: it is the derivative of the coordinate map;
* **`preservesComplexOrientation_morTx`**: the condition on the orientations may be checked in the two charts;
* `exists_equiv_morTq`, **`preservesComplexOrientation_of_full`**: the same for charts in which the retractions are the
  identity, with operators on the whole model spaces.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Function Filter
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir.General

open GWMemoir

universe u

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}

/-- The restriction of a chart point to an open set. -/
def cutPt {x : Obj} (q : ChartPoint B x) (hs : x ∈ X.PObj.smoothSet) {V : Set Obj} (hV : IsOpen V) (hxV : x ∈ V) :
    ChartPoint B x :=
  chartPtOf (q.c.restrict (s := q.c.φ.source ∩ V) inter_subset_left (q.c.φ.isOpen_source.inter hV))
    (q.isChart.restrict _ _) ⟨q.mem_source, hxV⟩ hs

section Cut

variable {x : Obj} (q : ChartPoint B x) (hs : x ∈ X.PObj.smoothSet) {V : Set Obj} (hV : IsOpen V) (hxV : x ∈ V)

lemma cutPt_sub : (cutPt q hs hV hxV).c.φ.source ⊆ V := fun _ h => h.2

lemma cutPt_z : (cutPt q hs hV hxV).z = q.z :=
  q.c.φ.model.E.toBase_injective 1 ((cutPt q hs hV hxV).toBase_z.trans q.toBase_z.symm)

lemma transferT_cutPt (v : ↥q.T) : (q.transferT (cutPt q hs hV hxV) v).1 = v.1 := by
  set a := cutPt q hs hV hxV
  have h1 : (q.transferT q v).1 = v.1 := congrArg Subtype.val (q.transferT_self_apply v)
  rw [← h1]
  change q.baseDeriv a v.1 = q.baseDeriv q v.1
  refine congrArg (fun L : q.c.φ.model.E 0 →L[ℝ] q.c.φ.model.E 0 => L v.1) ?_
  refine scDeriv_eq_of_eqOn_relOpen (q.baseRet a).relOpen (q.isSc1_transition a) (q.isSc1_transition q) subset_rfl
    (fun u hu => ?_) (fun u hu => ?_) (q.z_mem_baseRet a)
  · obtain ⟨y, hy, -, hyu⟩ := q.exists_eq_of_mem_baseRet a hu
    refine ⟨hu.1, ?_⟩
    have h : q.c.φ y ∈ q.c.φ.overlap q.c.φ := ⟨y, ⟨hy, hy⟩, rfl⟩
    rw [q.overlap_eq q] at h
    change r q.c.R u ∈ q.overlapW q
    rw [hyu]; exact h.2
  · obtain ⟨y, hy, hy', hyu⟩ := q.exists_eq_of_mem_baseRet a hu
    change q.c.φ.transition a.c.φ (r q.c.R u) = q.c.φ.transition q.c.φ (r q.c.R u)
    rw [hyu, q.c.φ.transition_apply a.c.φ hy, q.c.φ.transition_apply q.c.φ hy]
    rfl

end Cut

variable [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B)

/-- The map `Tφ : T_x X → T_{x'} X` of a morphism `σ : x → x'`, read in the chart points `q` at `x` and `q'` at `x'`. -/
def morTq (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') (hs : x ∈ X.PObj.smoothSet)
    (q : ChartPoint B x) (q' : ChartPoint B x') : ↥q.T ≃L[ℝ] ↥q'.T :=
  (E.morIso σ).morT q q' (cutPt q hs (EpStrongBundle.isOpen_srcSet σ) (EpStrongBundle.mem_srcSet hx)) (cutPt_sub _ _ _ _)
    (EpStrongBundle.mem_tgtSet hx') (E.morIso_ϕ_eq hx hx')

/-- The map `Tφ` between two chart points is the one between the chosen chart points. -/
theorem morTx_eq_morTq (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') (hs : x ∈ X.PObj.smoothSet)
    (hs' : x' ∈ X.PObj.smoothSet) (q : ChartPoint B x) (q' : ChartPoint B x') (v : ↥(orPt B x hs).T) :
    E.morTx σ hx hx' hs hs' v =
      q'.transferT (orPt B x' hs') (morTq E σ hx hx' hs q q' ((orPt B x hs).transferT q v)) := by
  rw [E.morTx_eq σ hx hx' hs hs' (cutPt q hs (EpStrongBundle.isOpen_srcSet σ) (EpStrongBundle.mem_srcSet hx))
    (cutPt_sub _ _ _ _) v]
  refine (StrongBundle.LocalIso.morT_apply _ _ _ _ _ _ _ v).trans ?_
  refine Eq.trans ?_ (congrArg (q'.transferT (orPt B x' hs'))
    (StrongBundle.LocalIso.morT_apply _ _ _ _ _ _ _ ((orPt B x hs).transferT q v)).symm)
  rw [ChartPoint.transferT_trans_apply (orPt B x hs) q]
  exact (ChartPoint.transferT_trans_apply _ q' _ _).symm

/-- **The map `Tφ` in two charts is the derivative of the coordinate map** `F` of the local diffeomorphism
`y ↦ t(s(y))`, where `s` is a continuous family of morphisms with `s(x) = σ`. -/
theorem morTq_apply_eq (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') (hs : x ∈ X.PObj.smoothSet)
    (q : ChartPoint B x) (q' : ChartPoint B x') (hfull : ∀ u ∈ q.c.U, r q.c.R u = u)
    {F : q.c.φ.model.E 0 → q'.c.φ.model.E 0} {W₀ : Set (q.c.φ.model.E 0)} (hW₀ : IsOpen W₀) (hxW : q.c.φ x ∈ W₀)
    (hF : IsSc1 W₀ F) {s : Obj → Mor} (hsc : ContinuousAt s x) (hsx : s x = σ)
    (hev : ∀ᶠ y in 𝓝 x, X.src (s y) = y ∧ q'.c.φ (X.tgt (s y)) = F (q.c.φ y)) (v : ↥q.T) :
    (morTq E σ hx hx' hs q q' v).1 = scDeriv W₀ F q.z v.1 := by
  have hφ : ContinuousAt q.c.φ x := q.c.φ.continuousOn_toFun.continuousAt (q.c.φ.isOpen_source.mem_nhds q.mem_source)
  have hcar : (X.sheetAt σ).carrier ∈ 𝓝 (s x) := by
    rw [hsx]; exact (X.sheetAt σ).isScDiffeoOn_src.isOpen_source.mem_nhds (X.mem_sheetAt σ)
  have hall := (hev.and ((hsc.eventually hcar).and ((hφ.eventually (hW₀.mem_nhds hxW)).and
    ((EpStrongBundle.isOpen_srcSet σ).mem_nhds (EpStrongBundle.mem_srcSet hx)))))
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 hall
  set a := cutPt q hs hVo hxV with ha
  have haV : a.c.φ.source ⊆ (X.sheetAt σ).srcSet := fun y hy => (hV y hy.2).2.2.2
  have h1 : morTq E σ hx hx' hs q q' v = ((E.morIso σ).pullPt a haV (EpStrongBundle.mem_tgtSet hx')
      (E.morIso_ϕ_eq hx hx')).transferT q' (q.transferT a v) :=
    (StrongBundle.LocalIso.morT_eq _ _ _ _ haV _ _ v).trans (StrongBundle.LocalIso.morT_apply _ _ _ _ _ _ _ v)
  rw [h1]
  set b := (E.morIso σ).pullPt a haV (EpStrongBundle.mem_tgtSet hx') (E.morIso_ϕ_eq hx hx') with hb
  change b.baseDeriv q' (q.transferT a v).1 = _
  rw [transferT_cutPt]
  refine congrArg (fun L : q.c.φ.model.E 0 →L[ℝ] q'.c.φ.model.E 0 => L v.1) ?_
  have key : ∀ u ∈ (b.baseRet q').U, ∃ w ∈ a.c.φ.source, q.c.φ w = u ∧ ∃ y ∈ b.c.φ.source, r b.c.R u = b.c.φ y ∧
      y = X.tgt (s w) := fun u hu => by
    obtain ⟨y, hy, hy', hyu⟩ := b.exists_eq_of_mem_baseRet q' hu
    have h2 : u ∈ q.c.U := hu.1.1
    refine ⟨(E.morIso σ).ϕ y, hy.2, (hyu.symm.trans (hfull u h2)), y, hy, hyu, ?_⟩
    have ht := (X.sheetAt σ).isScDiffeoOn_tgt
    have h3 : (X.sheetAt σ).tgtInv y ∈ (X.sheetAt σ).carrier := ht.mapsTo_inv hy.1
    have h4 := hV _ hy.2.2
    have h5 := (X.sheetAt σ).isScDiffeoOn_src.left_inv _ h3
    have h6 := (X.sheetAt σ).isScDiffeoOn_src.left_inv _ h4.2.1
    rw [h4.1.1] at h6
    exact (ht.right_inv y hy.1).symm.trans (congrArg X.tgt (h5.symm.trans h6))
  have hz : (b.z : q.c.φ.model.E 1) = q.z := cutPt_z q hs hVo hxV
  have h3 : scDeriv (b.baseRet q').U (b.c.φ.transition q'.c.φ ∘ b.baseRet q') b.z = scDeriv W₀ F b.z := by
    refine scDeriv_eq_of_eqOn_relOpen (b.baseRet q').relOpen (b.isSc1_transition q') hF subset_rfl
      (fun u hu => ?_) (fun u hu => ?_) (b.z_mem_baseRet q')
    · obtain ⟨w, hw, rfl, -⟩ := key u hu
      exact (hV w hw.2).2.2.1
    · obtain ⟨w, hw, hwu, y, hy, hyu, e⟩ := key u hu
      change b.c.φ.transition q'.c.φ (r b.c.R u) = F u
      rw [hyu, b.c.φ.transition_apply q'.c.φ hy, e, (hV w hw.2).1.2, hwu]
  exact h3.trans (congrArg (scDeriv W₀ F) hz)

/-- **The orientations may be compared in two charts**: with the readings `ρ`, `ρ'` of the tangent spaces in chart points
`q`, `q'`, as in `PreservesComplexOrientation.of_read`. -/
theorem preservesComplexOrientation_morTx (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x')
    (hs : x ∈ X.PObj.smoothSet) (hs' : x' ∈ X.PObj.smoothSet) (q : ChartPoint B x) (q' : ChartPoint B x')
    {JT : ↥q.T →L[ℝ] ↥q.T} {JT' : ↥q'.T →L[ℝ] ↥q'.T} (hJ : ∀ v, JT (JT v) = -v) (hJ' : ∀ v, JT' (JT' v) = -v)
    (hsm : ∀ v, morTq E σ hx hx' hs q q' v ∈ smoothT q' ↔ v ∈ smoothT q)
    {U U' : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [AddCommGroup U'] [Module ℝ U']
    [FiniteDimensional ℝ U'] {JU : Module.End ℝ U} {JU' : Module.End ℝ U'} {hU : JU * JU = -1}
    {hU' : JU' * JU' = -1} {ρ : ↥q.T →ₗ[ℝ] U} {ρ' : ↥q'.T →ₗ[ℝ] U'} (h1 : ∀ v, ρ (JT v) = JU (ρ v))
    (h1' : ∀ v, ρ' (JT' v) = JU' (ρ' v)) (h2 : Surjective ρ) (h2' : ∀ w, ∃ v ∈ smoothT q', ρ' v = w)
    {K : U ≃ₗ[ℝ] U'} (hK : PreservesRay hU hU' K) (hA : ∀ v, ρ' (morTq E σ hx hx' hs q q' v) = K (ρ v))
    (hZ : ∀ v, ρ v = 0 → morTq E σ hx hx' hs q q' (JT v) = JT' (morTq E σ hx hx' hs q q' v)) :
    PreservesComplexOrientation (orPt B x hs) (orPt B x' hs') (p1ohCj (q.transferT (orPt B x hs)) JT)
      (p1ohCj (q'.transferT (orPt B x' hs')) JT') (E.morTx σ hx hx' hs hs') := by
  set p := orPt B x hs
  set p' := orPt B x' hs'
  have e1 : ∀ v, p.transferT q (q.transferT p v) = v := fun v => (q.transferT_trans_apply p q v).trans (q.transferT_self_apply v)
  have e2 : ∀ v, p'.transferT q' (q'.transferT p' v) = v := fun v =>
    (q'.transferT_trans_apply p' q' v).trans (q'.transferT_self_apply v)
  have e3 : ∀ v, E.morTx σ hx hx' hs hs' (q.transferT p v) = q'.transferT p' (morTq E σ hx hx' hs q q' v) := fun v => by
    rw [morTx_eq_morTq E σ hx hx' hs hs' q q', e1]
  refine PreservesComplexOrientation.of_read (ρ := ρ ∘ₗ ((p.transferT q : ↥p.T →L[ℝ] ↥q.T) : ↥p.T →ₗ[ℝ] ↥q.T))
    (ρ' := ρ' ∘ₗ ((p'.transferT q' : ↥p'.T →L[ℝ] ↥q'.T) : ↥p'.T →ₗ[ℝ] ↥q'.T)) (p1ohCj_sq _ hJ) (p1ohCj_sq _ hJ')
    (fun v => ?_) (fun v => ?_) (fun v => ?_) (fun w => ?_) (fun w => ?_) hK (fun v => ?_) (fun v hv => ?_)
  · obtain ⟨v, rfl⟩ := (q.transferT p).surjective v
    rw [e3, transferT_mem_smoothT_iff hs', hsm, transferT_mem_smoothT_iff hs]
  · obtain ⟨v, rfl⟩ := (q.transferT p).surjective v
    rw [p1ohCj_apply]
    change ρ (p.transferT q (q.transferT p (JT v))) = JU (ρ (p.transferT q (q.transferT p v)))
    rw [e1, e1, h1]
  · obtain ⟨v, rfl⟩ := (q'.transferT p').surjective v
    rw [p1ohCj_apply]
    change ρ' (p'.transferT q' (q'.transferT p' (JT' v))) = JU' (ρ' (p'.transferT q' (q'.transferT p' v)))
    rw [e2, e2, h1']
  · obtain ⟨v, hv⟩ := h2 w
    exact ⟨q.transferT p v, by change ρ (p.transferT q (q.transferT p v)) = w; rw [e1, hv]⟩
  · obtain ⟨v, hvs, hv⟩ := h2' w
    exact ⟨q'.transferT p' v, transferT_mem_smoothT hs' q' p' hvs, by
      change ρ' (p'.transferT q' (q'.transferT p' v)) = w; rw [e2, hv]⟩
  · obtain ⟨v, rfl⟩ := (q.transferT p).surjective v
    rw [e3]
    change ρ' (p'.transferT q' (q'.transferT p' _)) = K (ρ (p.transferT q (q.transferT p v)))
    rw [e1, e2, hA]
  · obtain ⟨v, rfl⟩ := (q.transferT p).surjective v
    have hv' : ρ v = 0 := by rw [← e1 v]; exact hv
    rw [p1ohCj_apply, e3, e3, p1ohCj_apply, hZ v hv']

/-- The map `Tφ` preserves the smooth vectors, in both directions. -/
theorem morTq_mem_smoothT_iff (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') (hs : x ∈ X.PObj.smoothSet)
    (hs' : x' ∈ X.PObj.smoothSet) (q : ChartPoint B x) (q' : ChartPoint B x') (v : ↥q.T) :
    morTq E σ hx hx' hs q q' v ∈ smoothT q' ↔ v ∈ smoothT q := by
  have h1 : morTq E σ hx hx' hs q q' v = _ := StrongBundle.LocalIso.morT_apply _ _ _ _ _ _ _ v
  rw [h1]
  exact (transferT_mem_smoothT_iff hs' _ q' _).trans (transferT_mem_smoothT_iff hs q _ v)

section Full

variable {x x' : Obj} (hs : x ∈ X.PObj.smoothSet) (hs' : x' ∈ X.PObj.smoothSet) (q : ChartPoint B x) (q' : ChartPoint B x')
  (hc : P1olFull q.c) (hc' : P1olFull q'.c) (σ : Mor) (hx : X.src σ = x) (hx' : X.tgt σ = x')

include hs' hc hc' in
/-- **The map `Tφ` as an isomorphism of the model spaces.** -/
theorem exists_equiv_morTq : ∃ A : q.c.φ.model.E 0 ≃L[ℝ] q'.c.φ.model.E 0,
    (∀ v, (morTq E σ hx hx' hs q q' v).1 = A v.1) ∧ ∀ v, A v ∈ q'.c.φ.model.E.smooth ↔ v ∈ q.c.φ.model.E.smooth := by
  refine ⟨((fullT q hc).symm.trans (morTq E σ hx hx' hs q q')).trans (fullT q' hc'), fun v => ?_, fun v => ?_⟩
  · have h : (fullT q hc).symm v.1 = v := (fullT q hc).symm_apply_apply v
    change _ = (morTq E σ hx hx' hs q q' ((fullT q hc).symm v.1)).1
    rw [h]
  · have h : ((fullT q hc).symm v).1 = v := (fullT q hc).apply_symm_apply v
    refine (morTq_mem_smoothT_iff E σ hx hx' hs hs' q q' ((fullT q hc).symm v)).trans ?_
    change ((fullT q hc).symm v).1 ∈ q.c.φ.model.E.smooth ↔ v ∈ q.c.φ.model.E.smooth
    rw [h]

/-- **The condition on the orientations in charts in which the retractions are the identity.** -/
theorem preservesComplexOrientation_of_full {A : q.c.φ.model.E 0 ≃L[ℝ] q'.c.φ.model.E 0}
    (hA : ∀ v, (morTq E σ hx hx' hs q q' v).1 = A v.1)
    {J : q.c.φ.model.E 0 →L[ℝ] q.c.φ.model.E 0} {J' : q'.c.φ.model.E 0 →L[ℝ] q'.c.φ.model.E 0}
    (hJ : ∀ v, J (J v) = -v) (hJ' : ∀ v, J' (J' v) = -v)
    {U U' : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [AddCommGroup U'] [Module ℝ U']
    [FiniteDimensional ℝ U'] {JU : Module.End ℝ U} {JU' : Module.End ℝ U'} {hU : JU * JU = -1}
    {hU' : JU' * JU' = -1} {ρ : q.c.φ.model.E 0 →ₗ[ℝ] U} {ρ' : q'.c.φ.model.E 0 →ₗ[ℝ] U'}
    (h1 : ∀ v, ρ (J v) = JU (ρ v)) (h1' : ∀ v, ρ' (J' v) = JU' (ρ' v)) (h2 : Surjective ρ)
    (h2' : ∀ w, ∃ v ∈ q'.c.φ.model.E.smooth, ρ' v = w) {K : U ≃ₗ[ℝ] U'} (hK : PreservesRay hU hU' K)
    (hρ : ∀ v, ρ' (A v) = K (ρ v)) (hZ : ∀ v, ρ v = 0 → A (J v) = J' (A v)) :
    PreservesComplexOrientation (orPt B x hs) (orPt B x' hs')
      (p1ohCj (q.transferT (orPt B x hs)) (p1okRT q (p1ol_full_pT q hc) J))
      (p1ohCj (q'.transferT (orPt B x' hs')) (p1okRT q' (p1ol_full_pT q' hc') J')) (E.morTx σ hx hx' hs hs') := by
  refine preservesComplexOrientation_morTx E σ hx hx' hs hs' q q' (p1okRT_sq _ _ hJ) (p1okRT_sq _ _ hJ')
    (morTq_mem_smoothT_iff E σ hx hx' hs hs' q q') (ρ := ρ ∘ₗ q.T.subtype) (ρ' := ρ' ∘ₗ q'.T.subtype)
    (fun v => h1 v.1) (fun v => h1' v.1) (fun w => ?_) (fun w => ?_) hK (fun v => ?_) (fun v hv => Subtype.ext ?_)
  · obtain ⟨v, hv⟩ := h2 w
    exact ⟨⟨v, p1ol_full_pT q hc v⟩, hv⟩
  · obtain ⟨v, hvs, hv⟩ := h2' w
    exact ⟨⟨v, p1ol_full_pT q' hc' v⟩, hvs, hv⟩
  · change ρ' (morTq E σ hx hx' hs q q' v).1 = K (ρ v.1)
    rw [hA, hρ]
  · rw [hA]
    refine (hZ v.1 hv).trans (congrArg J' (hA v).symm)

end Full

end GWMemoir.General
