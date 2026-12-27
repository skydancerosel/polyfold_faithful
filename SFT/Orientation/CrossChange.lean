import SFT.Orientation.CentreMor
import SFT.Orientation.CentreParam
import SFT.Lift.MorphismGerm

/-!
# The derivative of a morphism in charts

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 7.1.4 and §12.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10 and 17.

A morphism `σ : x → x'` of an ep-groupoid has the derivative `Tσ`, which is read in chart points at `x` and `x'` as `crossT`, and it acts on the fibres by `μ(σ, ·)`, read as `crossK`.

* **`crossT_eq_scDeriv`**: if the map `σ̂` near `x`, read in the two charts, is the restriction of an sc¹-map `g` on a relatively open set of the partial quadrant, then `crossT v = Dg(z) v`.
* **`ChartTriv.crossT_eq_change`**: for two trivializations by charts at buildings, the first one centred at `x`, `crossT` is the derivative of the map `f` of the transition between the two charts.
* **`crossK_apply`**, `crossK_snd`: `μ(σ, ·)`, read in the fibre coordinates as `crossK`, carries the coordinate of `w` to that of `μ(σ, w)`.
* **`ChartTriv.crossK_eq_morIso`**: on the forms, `crossK` is the action of the isomorphism of buildings which belongs to `σ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle

noncomputable section

namespace SFT

universe u

/-! ## 1. The derivative through an extension of the map -/

section Abstract

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj} [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B) (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') (hs : x ∈ X.PObj.smoothSet) (hs' : x' ∈ X.PObj.smoothSet) (p : ChartPoint B x) (p' : ChartPoint B x')

/-- **`Tσ` is the derivative of every extension of `σ̂`**, read in the charts. -/
theorem crossT_eq_scDeriv {C U₀ : Set (p.c.φ.model.E 0)} (hU : IsRelOpenInQuadrant p.c.φ.model.E C U₀) {g : p.c.φ.model.E 0 → p'.c.φ.model.E 0} (hg : IsSc1 U₀ g)
    (h : ∀ᶠ y in 𝓝 x, p.c.φ y ∈ U₀ ∧ p'.c.φ (X.tgt ((X.sheetAt σ).srcInv y)) = g (p.c.φ y)) (v : ↥p.T) :
    (crossT E σ hx hx' hs hs' p p' v : p'.c.φ.model.E 0) = scDeriv U₀ g p.z v := by
  set S := X.sheetAt σ
  have hxS : x ∈ S.srcSet := EpStrongBundle.mem_srcSet hx
  let a : ChartPoint B x := restrPt B x (EpStrongBundle.isOpen_srcSet σ) hxS hs
  have ha : a.c.φ.source ⊆ S.srcSet := restrPt_sub _ _ _ _
  rw [crossT_eq E σ hx hx' hs hs' p p' a ha v]
  set a' := (E.morIso σ).pullPt a ha (EpStrongBundle.mem_tgtSet hx') (E.morIso_ϕ_eq hx hx') with ha'
  change a'.baseDeriv p' (p.baseDeriv a v) = _
  -- a neighbourhood of `x` on which all maps are defined
  have hhat : S.hat x = x' := by
    subst hx hx'
    exact congrArg X.tgt (S.isScDiffeoOn_src.left_inv σ (X.mem_sheetAt σ))
  have hc : ContinuousAt S.hat x := S.isScDiffeoOn_hat.isScSmoothOn.continuousOn.continuousAt (S.isScDiffeoOn_hat.isOpen_source.mem_nhds hxS)
  have hc' : Tendsto S.hat (𝓝 x) (𝓝 x') := by have := hc.tendsto; rwa [hhat] at this
  obtain ⟨N, n1, n2, n3⟩ := _root_.mem_nhds_iff.1 ((h.and (hc'.eventually (p'.c.φ.isOpen_source.eventually_mem p'.mem_source))).and ((p.c.φ.isOpen_source.eventually_mem p.mem_source).and (a.c.φ.isOpen_source.eventually_mem a.mem_source)))
  have hNs : N ⊆ p.c.φ.source := fun y hy => (n1 hy).2.1
  obtain ⟨O, o1, o2⟩ := p.c.φ.exists_isOpen_image_eq hNs n2
  let R := (p.baseRet a).restrict o1
  have hzO : p.c.φ.model.E.toBase 1 p.z ∈ O := by
    have h1 : p.c.φ x ∈ p.c.φ.model.O ∩ O := o2 ▸ mem_image_of_mem _ n3
    rw [p.toBase_z]; exact h1.2
  have hzR : p.z ∈ p.c.φ.model.E.lvlSet R.U 1 := ⟨p.z_mem_baseRet a, by
    change r p.c.R (p.c.φ.model.E.toBase 1 p.z) ∈ O
    rw [p.r_toBase_z]; exact hzO⟩
  have hsub : R.U ⊆ (p.baseRet a).U := inter_subset_left
  have hpts : ∀ u ∈ R.U, ∃ y ∈ N, r p.c.R u = p.c.φ y := fun u hu => by
    obtain ⟨y, hy, -, hyu⟩ := p.exists_eq_of_mem_baseRet a (hsub hu)
    have h1 : p.c.φ y ∈ p.c.φ.model.O ∩ O := ⟨p.c.φ.mapsTo_model y hy, by rw [← hyu]; exact hu.2⟩
    rw [← o2] at h1
    obtain ⟨y', hy', e⟩ := h1
    exact ⟨y', hy', hyu.trans e.symm⟩
  have hyS : ∀ y ∈ N, y ∈ S.srcSet := fun y hy => ha (n1 hy).2.2
  -- the transition of the carried chart
  have hat : ∀ y ∈ N, S.hat y ∈ a'.c.φ.source ∧ a'.c.φ (S.hat y) = a.c.φ y := fun y hy => by
    have h1 : (E.morIso σ).ϕ (S.hat y) = y := (E.morIso σ).base.right_inv y (hyS y hy)
    refine ⟨⟨S.isScDiffeoOn_hat.mapsTo (hyS y hy), ?_⟩, congrArg a.c.φ h1⟩
    change (E.morIso σ).ϕ (S.hat y) ∈ a.c.φ.source
    rw [h1]; exact (n1 hy).2.2
  have hf := (p.isSc1_transition a).of_subset hsub
  have hG := a'.isSc1_transition p'
  have hmaps : MapsTo (p.c.φ.transition a.c.φ ∘ p.baseRet a) R.U (a'.baseRet p').U := fun u hu => by
    obtain ⟨y, hy, e⟩ := hpts u hu
    refine (a'.baseRet p').retract_subset ?_
    rw [ChartPoint.baseRet_retract]
    change p.c.φ.transition a.c.φ (r p.c.R u) ∈ _
    rw [e, p.c.φ.transition_apply a.c.φ (hNs hy)]
    have h1 := a'.c.φ.mem_overlap p'.c.φ (hat y hy).1 (n1 hy).1.2
    rwa [(hat y hy).2] at h1
  have heq : EqOn ((a'.c.φ.transition p'.c.φ ∘ a'.baseRet p') ∘ (p.c.φ.transition a.c.φ ∘ p.baseRet a)) (g ∘ r p.c.R) R.U := fun u hu => by
    obtain ⟨y, hy, e⟩ := hpts u hu
    have h1 : a'.baseRet p' (a.c.φ y) = a.c.φ y := (a'.baseRet p').apply_eq_self_of_mem_retract (by
      rw [ChartPoint.baseRet_retract, ← (hat y hy).2]; exact a'.c.φ.mem_overlap p'.c.φ (hat y hy).1 (n1 hy).1.2)
    change a'.c.φ.transition p'.c.φ (a'.baseRet p' (p.c.φ.transition a.c.φ (r p.c.R u))) = g (r p.c.R u)
    rw [e, p.c.φ.transition_apply a.c.φ (hNs hy), h1, ← (hat y hy).2, a'.c.φ.transition_apply p'.c.φ (hat y hy).1]
    exact (n1 hy).1.1.2
  have hr1 : IsSc1 R.U (r p.c.R) := ((r_isScSmooth p.c.relOpen p.c.isRetraction).isSc1).of_subset (hsub.trans (p.baseRet_U_subset a))
  have hrU : MapsTo (r p.c.R) R.U U₀ := fun u hu => by
    obtain ⟨y, hy, e⟩ := hpts u hu
    rw [e]; exact (n1 hy).1.1.1
  have hgr := (theorem_1_3_1' R.isScDomain hU.isScDomain hr1 hg hrU).1
  have hcomp := (theorem_1_3_1' R.isScDomain (a'.baseRet p').isScDomain hf hG hmaps).1
  have k1 := scDeriv_comp_apply' R.relOpen (a'.baseRet p').relOpen hf hG hmaps hzR v
  have k2 := scDeriv_comp_apply' R.relOpen hU hr1 hg hrU hzR v
  have k3 : levelMap (p.c.φ.transition a.c.φ ∘ p.baseRet a) 1 p.z = a'.z := p.levelMap_transition a
  have k4 : levelMap (r p.c.R) 1 p.z = p.z := levelMap_eq_of_toBase_eq p.r_toBase_z.symm
  replace k1 := (congrArg (fun w : a'.c.φ.model.E 1 => scDeriv (a'.baseRet p').U (a'.c.φ.transition p'.c.φ ∘ a'.baseRet p') w (scDeriv R.U (p.c.φ.transition a.c.φ ∘ p.baseRet a) p.z v)) k3).symm.trans k1
  rw [k4] at k2
  have k5 : scDeriv R.U (p.c.φ.transition a.c.φ ∘ p.baseRet a) p.z = p.baseDeriv a := scDeriv_eq_of_eqOn_relOpen R.relOpen hf (p.isSc1_transition a) subset_rfl hsub (fun _ _ => rfl) hzR
  have k6 : scDeriv R.U (r p.c.R) p.z (v : p.c.φ.model.E 0) = v := by
    have e1 : scDeriv R.U (r p.c.R) p.z = p.baseDeriv p := by
      refine ContinuousLinearMap.ext fun w => ?_
      rw [p.baseDeriv_self]
      exact congrArg (fun L : p.c.φ.model.E 0 →L[ℝ] p.c.φ.model.E 0 => L w) (scDeriv_eq_of_eqOn_relOpen R.relOpen hr1 (r_isScSmooth p.c.relOpen p.c.isRetraction).isSc1 subset_rfl (hsub.trans (p.baseRet_U_subset a)) (fun _ _ => rfl) hzR)
    rw [e1]
    have e2 := p.baseDeriv_baseDeriv p v.2
    rwa [← p.baseDeriv_trans p p] at e2
  rw [k5] at k1
  rw [k6] at k2
  refine k1.trans (Eq.trans ?_ k2.symm)
  exact congrArg (fun L : p.c.φ.model.E 0 →L[ℝ] p'.c.φ.model.E 0 => L v) (scDeriv_eq_of_eqOn_relOpen R.relOpen hcomp hgr subset_rfl subset_rfl heq hzR)

/-- The fibre coordinate of a vector over `x` is in `K`, and the change of the chart carries it to the coordinate in the second chart. -/
theorem fiberMap_snd {B : StrongBundle X.PObj P} (p q : ChartPoint B x) {w : W} (hw : P w = x) : (p.c w).2 ∈ p.K ∧ p.fiberMap q (p.c w).2 = (q.c w).2 := by
  have h1 : w ∈ p.c.toPartialEquiv.source := by rw [p.c.source_eq, mem_preimage, hw]; exact p.mem_source
  have h2 : (p.c.φ.model.E.toBase 1 p.z, (p.c w).2) = p.c w := Prod.ext (by rw [p.toBase_z, p.c.covers w h1, hw]) rfl
  have h3 : (p.c.φ.model.E.toBase 1 p.z, (p.c w).2) ∈ p.c.K := by rw [h2, ← p.c.image_source]; exact mem_image_of_mem _ h1
  have h4 : (p.c w).2 ∈ p.K := ⟨(p.c w).2, ρ_eq_self_of_mem_K p.c.isRetraction p.mem_U h3⟩
  refine ⟨h4, ?_⟩
  rw [p.fiberMap_apply_of_mem q h4, h2]
  change (q.c (p.c.toPartialEquiv.symm (p.c w))).2 = _
  rw [p.c.toPartialEquiv.left_inv h1]

/-- **`μ(σ, ·)` in the fibre coordinates**: the coordinate of `w` goes to the coordinate of `μ(σ, w)`. -/
theorem crossK_apply {w : W} (h : P w = X.src σ) (hw : (p.c w).2 ∈ p.K) : (crossK E σ hx hx' hs hs' p p' ⟨(p.c w).2, hw⟩ : p'.c.F 0) = (p'.c (E.μ ⟨(σ, w), h⟩)).2 := by
  have hxS : x ∈ (X.sheetAt σ).srcSet := EpStrongBundle.mem_srcSet hx
  let a : ChartPoint B x := restrPt B x (EpStrongBundle.isOpen_srcSet σ) hxS hs
  have ha : a.c.φ.source ⊆ (X.sheetAt σ).srcSet := restrPt_sub _ _ _ _
  rw [crossK_eq E σ hx hx' hs hs' p p' a ha]
  change ((E.morIso σ).pullPt a ha (EpStrongBundle.mem_tgtSet hx') (E.morIso_ϕ_eq hx hx')).fiberMap p' (p.fiberMap a (p.c w).2) = _
  rw [(fiberMap_snd p a (h.trans hx)).2]
  have h3 : (E.morIso σ).Φ (E.μ ⟨(σ, w), h⟩) = w := by
    have h5 : (X.sheetAt σ).srcInv (P w) = σ := (congrArg _ h).trans ((X.sheetAt σ).isScDiffeoOn_src.left_inv _ (X.mem_sheetAt σ))
    have h6 : P w = X.src ((X.sheetAt σ).srcInv (P w)) := by rw [h5]; exact h
    have h4 : E.μ ⟨(σ, w), h⟩ = (E.morIso σ).Ψ w := ((E.sectionAct_of_eq _ h6).trans (E.μ_congr (q' := ⟨(σ, w), h⟩) (Prod.ext h5 rfl))).symm
    rw [h4]
    refine (E.morIso σ).zero.right_inv _ ?_
    change P w ∈ (X.sheetAt σ).srcSet
    rw [h, hx]; exact hxS
  have h4 := (fiberMap_snd ((E.morIso σ).pullPt a ha (EpStrongBundle.mem_tgtSet hx') (E.morIso_ϕ_eq hx hx')) p' (w := E.μ ⟨(σ, w), h⟩) ((E.P_μ _).trans hx')).2
  rw [← h4]
  exact congrArg (fun u : W => ((E.morIso σ).pullPt a ha (EpStrongBundle.mem_tgtSet hx') (E.morIso_ϕ_eq hx hx')).fiberMap p' (a.c u).2) h3.symm

/-- The same for an element of `K` which is the coordinate of `w`. -/
theorem crossK_snd {w : W} (h : P w = X.src σ) (k : ↥p.K) (hk : k.1 = (p.c w).2) : (crossK E σ hx hx' hs hs' p p' k).1 = (p'.c (E.μ ⟨(σ, w), h⟩)).2 := by
  obtain ⟨k, hk₀⟩ := k
  obtain rfl : k = (p.c w).2 := hk
  exact crossK_apply E σ hx hx' hs hs' p p' h hk₀

end Abstract

/-! ## 2. Charts at buildings -/

section Buildings

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData Building GWMemoir GWMemoir.General Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {σ : a.S.A.Mor} {T : ChartTriv a (a.S.A.X.src σ)} {T' : ChartTriv a (a.S.A.X.tgt σ)}

namespace ChartTriv

attribute [local instance] Perturbation.marksFintype

/-- **`Tσ` is the derivative of the map `f` of the transition** between the charts, at the centre of the first chart. -/
theorem crossT_eq_change (hs : a.S.A.X.src σ ∈ a.S.A.X.PObj.smoothSet) (hs' : a.S.A.X.tgt σ ∈ a.S.A.X.PObj.smoothSet)
    {p₀' : T'.i.X.Sp 0} {hp' : p₀' ∈ T'.i.X.O} {Φ₀ : Building.Iso (T.i.X.glued T.i.X.center T.i.X.center_mem) (T'.i.X.glued p₀' hp')} (C : Perturbation.Change T.i.X T'.i.X hp' Φ₀)
    (h : transOf T.i.full T'.i.full (T.ψ (a.S.A.X.src σ)) (T'.ψ (a.S.A.X.tgt σ)) (morIso σ rfl rfl T.mem T'.mem) = transOf T.i.full T'.i.full ⟨⟨T.i.X.center, T.i.X.center_mem⟩⟩ ⟨⟨p₀', hp'⟩⟩ Φ₀)
    (v : ↥(T.centrePt T.mem hs).T) :
    (show T'.i.X.Sp 0 from (crossT a.S.A.E σ rfl rfl hs hs' (T.centrePt T.mem hs) (T'.centrePt T'.mem hs') v : (T'.centrePt T'.mem hs').c.φ.model.E 0)) =
      scDeriv (E := T.i.X.Sp) (F := T'.i.X.Sp) (C.O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) C.f (T.centrePt T.mem hs).z (show T.i.X.Sp 0 from (v : (T.centrePt T.mem hs).c.φ.model.E 0)) := by
  have e0 : T.ψ (a.S.A.X.src σ) = ⟨⟨T.i.X.center, T.i.X.center_mem⟩⟩ := congrArg trSrc h
  have hc : (T.pt (a.S.A.X.src σ)).1 = T.i.X.center := congrArg (fun p => p.down.1) e0
  have hU : IsRelOpenInQuadrant T.i.X.Sp T.i.X.quad (C.O ∩ T.i.X.quad) := by
    refine ⟨T.i.X.retr.relOpen.isPartialQuadrant, C.O, C.tr.isOpen, rfl⟩
  refine crossT_eq_scDeriv a.S.A.E σ rfl rfl hs hs' (T.centrePt T.mem hs) (T'.centrePt T'.mem hs') (U₀ := C.O ∩ T.i.X.quad) hU (g := C.f) C.tr.smooth.isSc1 ?_ v
  set S := a.S.A.X.sheetAt σ
  have hxS : a.S.A.X.src σ ∈ S.srcSet := a.S.A.X.src_mem_sheetAt σ
  have h1 : Tendsto S.srcInv (𝓝 (a.S.A.X.src σ)) (𝓝 σ) := by
    have h2 := (S.isScDiffeoOn_src.isScSmoothOn_inv.continuousOn.continuousAt (S.isScDiffeoOn_src.isOpen_target.mem_nhds hxS)).tendsto
    rwa [S.isScDiffeoOn_src.left_inv σ (a.S.A.X.mem_sheetAt σ)] at h2
  have hψ : ContinuousAt (fun y => (T.pt y).1) (a.S.A.X.src σ) :=
    T.i.X.isInducing_val.continuous.continuousAt.comp (T.iso.base.isScSmoothOn.continuousOn.continuousAt (T.iso.base.isOpen_source.mem_nhds T.mem))
  have h3 : ∀ᶠ y in 𝓝 (a.S.A.X.src σ), (T.pt y).1 ∈ C.O := hψ.eventually (C.tr.isOpen.eventually_mem (show (T.pt (a.S.A.X.src σ)).1 ∈ C.O by rw [hc]; exact C.tr.mem))
  filter_upwards [h1.eventually (eventually_change C h), h3, S.isScDiffeoOn_src.isOpen_target.mem_nhds hxS] with y b1 b2 b3
  refine ⟨⟨b2, r_nonneg (T.pt y).2⟩, ?_⟩
  rw [S.isScDiffeoOn_src.right_inv y b3] at b1
  exact b1

/-- The fibre coordinate is in the fibre of the model. -/
theorem snd_mem {y₀ y : a.S.A.Obj} (U : ChartTriv a y₀) (hy : y ∈ U.V) (w : a.S.A.P ⁻¹' {y}) : (show U.i.X.Fm 0 from (U.chart w).2) ∈ U.i.X.Fm.levelSub (U.i.D.model.fib (U.ψ y).down) 0 :=
  (U.i.D.fibLvl (U.ψ y) ⟨U.Φ w, proj_Φ hy w⟩).2

/-- The form of a vector is that of its fibre coordinate. -/
theorem form_eq_fibreEquiv {y₀ y : a.S.A.Obj} (U : ChartTriv a y₀) (hy : y ∈ U.V) (w : a.S.A.P ⁻¹' {y}) (h : (show U.i.X.Fm 0 from (U.chart w).2) ∈ U.i.X.Fm.levelSub (U.i.D.model.fib (U.ψ y).down) 0) :
    U.form y w = U.i.D.fibreEquiv₀ (U.ψ y).down (m := 0) (Nat.zero_le 1) ⟨(U.chart w).2, h⟩ :=
  (U.form_apply hy w (proj_Φ hy w)).trans (congrArg (U.i.D.fibreEquiv₀ (U.ψ y).down (m := 0) (Nat.zero_le 1)) (Subtype.ext rfl))

/-- Every element of the fibre of the model is a fibre coordinate. -/
theorem exists_snd_eq {y₀ y : a.S.A.Obj} (U : ChartTriv a y₀) (hy : y ∈ U.V) (ξ : U.i.X.Fm 0) (hξ : ξ ∈ U.i.X.Fm.levelSub (U.i.D.model.fib (U.ψ y).down) 0) :
    ∃ w : a.S.A.P ⁻¹' {y}, (show U.i.X.Fm 0 from (U.chart w).2) = ξ := by
  let e : ↥(U.i.X.Fm.levelSub (U.i.D.model.fib (U.ψ y).down) 0) := ⟨ξ, hξ⟩
  obtain ⟨w, hw⟩ := exists_form_eq hy (U.i.D.fibreEquiv₀ (U.ψ y).down (m := 0) (Nat.zero_le 1) e)
  have h1 := (U.i.D.fibreEquiv₀ (U.ψ y).down (m := 0) (Nat.zero_le 1)).injective ((U.form_eq_fibreEquiv hy w (U.snd_mem hy w)).symm.trans hw)
  exact ⟨w, congrArg Subtype.val h1⟩

/-- The form of a vector is that of its fibre coordinate `ξ`. -/
theorem form_eq_of_snd {y₀ y : a.S.A.Obj} (U : ChartTriv a y₀) (hy : y ∈ U.V) (w : a.S.A.P ⁻¹' {y}) (ξ : U.i.X.Fm 0) (hξ : ξ ∈ U.i.X.Fm.levelSub (U.i.D.model.fib (U.ψ y).down) 0) (h : (show U.i.X.Fm 0 from (U.chart w).2) = ξ) :
    U.form y w = U.i.D.fibreEquiv₀ (U.ψ y).down (m := 0) (Nat.zero_le 1) ⟨ξ, hξ⟩ := by
  subst h
  exact U.form_eq_fibreEquiv hy w hξ

/-- **`μ(σ, ·)` on the fibres is the action of the isomorphism of `σ`** on the forms: for `ξ' = μ(σ, ξ)` in the fibre coordinates, the form of `ξ'` is `f · (the form of ξ)`, where `f` is the isomorphism of `σ`. -/
theorem crossK_eq_morIso (hs : a.S.A.X.src σ ∈ a.S.A.X.PObj.smoothSet) (hs' : a.S.A.X.tgt σ ∈ a.S.A.X.PObj.smoothSet) (k : ↥(T.centrePt T.mem hs).K)
    (ξ : T.i.X.Fm 0) (hξ : ξ ∈ T.i.X.Fm.levelSub (T.i.D.model.fib (T.ψ (a.S.A.X.src σ)).down) 0) (hk : (k.1 : (T.centrePt T.mem hs).c.F 0) = ξ)
    (ξ' : T'.i.X.Fm 0) (hξ' : ξ' ∈ T'.i.X.Fm.levelSub (T'.i.D.model.fib (T'.ψ (a.S.A.X.tgt σ)).down) 0) (hk' : ((crossK a.S.A.E σ rfl rfl hs hs' (T.centrePt T.mem hs) (T'.centrePt T'.mem hs') k).1 : (T'.centrePt T'.mem hs').c.F 0) = ξ') :
    T'.i.D.fibreEquiv₀ (T'.ψ (a.S.A.X.tgt σ)).down (m := 0) (Nat.zero_le 1) ⟨ξ', hξ'⟩ = (morIso σ rfl rfl T.mem T'.mem).act 0 (T.i.D.fibreEquiv₀ (T.ψ (a.S.A.X.src σ)).down (m := 0) (Nat.zero_le 1) ⟨ξ, hξ⟩) := by
  have h0 := T.exists_snd_eq (y := a.S.A.X.src σ) T.mem ξ hξ
  obtain ⟨w, hw⟩ := h0
  have e1 : k.1 = ((T.centrePt T.mem hs).c w.1).2 := hk.trans hw.symm
  have e2 := crossK_snd a.S.A.E σ rfl rfl hs hs' (T.centrePt T.mem hs) (T'.centrePt T'.mem hs') w.2 k e1
  have e3 : (show T'.i.X.Fm 0 from (T'.chart (a.S.A.E.μ ⟨(σ, w.1), w.2⟩)).2) = ξ' := e2.symm.trans hk'
  have h5 := isMorIso_morIso (T := T) (T' := T') (φ := σ) (h1 := rfl) (h2 := rfl) (hy := T.mem) (hy' := T'.mem) w.1 w.2 w.2 (a.S.A.E.P_μ _)
  have h6 := T'.form_eq_of_snd T'.mem ⟨_, a.S.A.E.P_μ _⟩ ξ' hξ' e3
  have h7 := T.form_eq_of_snd T.mem w ξ hξ hw
  refine h6.symm.trans ?_
  refine h5.symm.trans ?_
  congr 1

end ChartTriv

end Buildings

end SFT
