import SFT.Marked.CutMap
import SFT.Invariance.KernelSplitting

/-!
# The derivative of the cut map

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Theorems 1.3.1, 2.3.16, Definition 2.5.8.

* `MPolyfold.fiberCoord_tangentMapOnCLM_of_eqOn`: the tangent map of `f` in charts is the derivative of any sc¹ map on an open set of the sc-Banach space which represents `f` in the charts;
* **`VarGerm.IsCut.fiberCoord_tangentMap_cut`**: if `α = Dg(0)v` is the tangent vector of a variation, the derivative of the cut map takes it to `Dg_b(0)v`, the tangent vector of the variation of the part `b`;
* `MPolyfold.redFiber`: the reduced tangent space `T^R_xX` as a subspace.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open Polyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15 Polyfold.SBLocalization

noncomputable section

universe u v

namespace Polyfold.MPolyfold

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {Z : Type v} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {Q : MPolyfold Z}

/-- **The tangent map in charts from a representative.** Let `h` be sc¹ on the open set `W` of the sc-Banach space of the chart `φ`, and `ψ ∘ f = h ∘ φ` near `x`. Then `Tf(x)` is in the charts `Dh(φ(x))`. -/
theorem fiberCoord_tangentMapOnCLM_of_eqOn {f : X → Z} {U : Set X} (hf : P.IsScSmoothOn Q f U) {φ : MChart X} (hφ : P.IsChart φ) {ψ : MChart Z} (hψ : Q.IsChart ψ) {x : P.Level 1} {y : Q.Level 1} (hxU : P.levelVal 1 x ∈ U) (hxy : f (P.levelVal 1 x) = Q.levelVal 1 y)
    (hxφ : P.levelVal 1 x ∈ φ.source) (hyψ : Q.levelVal 1 y ∈ ψ.source) {W : Set (φ.model.E 0)} (hW : IsOpen W) {h : φ.model.E 0 → ψ.model.E 0} (hh : IsSc1 W h) (heq : ∀ z ∈ U ∩ φ.source, f z ∈ ψ.source → φ z ∈ W ∧ ψ (f z) = h (φ z)) (α : P.tangentFiber x) :
    fiberCoord hψ hyψ (tangentMapOnCLM hf hxU hxy α) = scDeriv W h (levelLift φ 1 (P.levelVal 1 x)) (fiberCoord hφ hxφ α) := by
  rw [fiberCoord_apply, fiberCoord_apply, tangentMapOnCLM_apply]
  set V := TangentPre.fdomOn U φ f ψ with hV
  have hVo : IsOpen V := TangentPre.isOpen_fdomOn hf φ ψ
  have hVφ : V ⊆ φ.source := TangentPre.fdomOn_subset _ _ _ _
  have hxV : P.levelVal 1 x ∈ V := by
    refine ⟨⟨hxU, hxφ⟩, ?_⟩
    change f (P.levelVal 1 x) ∈ ψ.source
    rw [hxy]; exact hyψ
  have hmem : α.1 ∈ P.tangentPreimage V := by
    rw [mem_tangentPreimage, tangentProj_eq_of_mem_fiber α.2]; exact hxV
  have hsm : IsScSmoothRetractMap φ.model.E φ.model.C (φ '' V) ψ.model.E ψ.model.C ψ.model.O (ψ ∘ f ∘ φ.symm) := hf.smooth φ ψ hφ hψ _ hVo (fun _ h => h.1) (fun _ h => h.2)
  obtain ⟨R, hR⟩ := φ.isScRetract_image hVφ hVo
  set a := levelLift φ 1 (P.levelVal 1 x)
  have haV : φ.model.E.toBase 1 a ∈ φ '' V := by
    rw [P.toBase_levelLift hφ hxφ (levelVal_mem x)]; exact ⟨_, hxV, rfl⟩
  have haO : a ∈ φ.model.E.lvlSet R.retract 1 := by rw [ScBanach.mem_lvlSet, hR]; exact haV
  have haU : a ∈ φ.model.E.lvlSet R.U 1 := R.lvlSet_retract_subset 1 haO
  have hαV : tangentChartMap hφ α.1 ∈ retractTangent φ.model.E φ.model.C (φ '' V) := by
    refine (TangentPre.mem_retractTangent_image_iff hVφ hVo ?_).2 (tangentChartMap_mem hφ (mem_tangentChartSet_of_mem_fiber hxφ α.2))
    rw [tangentChartMap_fst_of_mem_fiber hφ hxφ α.2]
    exact haV
  rw [tangentChartMap_tangentMapOn hf hφ hψ hmem, retractTangentMap_apply hsm R hR hαV]
  change scDeriv R.U _ (tangentChartMap hφ α.1).1 _ = _
  rw [tangentChartMap_fst_of_mem_fiber hφ hxφ α.2]
  have hVeq : ∀ z ∈ V, φ z ∈ W ∧ ψ (f z) = h (φ z) := fun z hz => heq z hz.1 hz.2
  have h1 : MapsTo R R.U W := fun p hp => by
    obtain ⟨z, hz, h2⟩ := hR.subset (R.apply_mem_retract hp)
    rw [← h2]; exact (hVeq z hz).1
  have h2 : EqOn ((ψ ∘ f ∘ φ.symm) ∘ R) (h ∘ R) R.U := fun p hp => by
    obtain ⟨z, hz, h3⟩ := hR.subset (R.apply_mem_retract hp)
    change ψ (f (φ.symm (R p))) = h (R p)
    rw [← h3, φ.symm_apply_apply (hVφ hz)]
    exact (hVeq z hz).2
  have h3 : scDeriv R.U R a (tangentChartMap hφ α.1).2 = (tangentChartMap hφ α.1).2 := R.scDeriv_apply_eq_self_of_mem_range haO (fiberCoord_mem_range_scDeriv hφ hxφ hVφ hVo hxV R hR α)
  have h4 : scDeriv R.U ((ψ ∘ f ∘ φ.symm) ∘ R) a = scDeriv R.U (h ∘ R) a := (Polyfold.scDeriv_congr R.isScDomain (hsm.comp_isScSmooth R hR).isSc1 h2 haU).symm
  rw [scDeriv_comp R.isScDomain (relOpen_univ hW).isScDomain R.isSc1 hh h1 haU, R.levelMap_one_eq_self haO] at h4
  refine (congrArg (fun L : φ.model.E 0 →L[ℝ] ψ.model.E 0 => L (tangentChartMap hφ α.1).2) h4).trans ?_
  exact congrArg (scDeriv W h a) h3

variable (P) in
/-- **The reduced tangent space `T^R_xX`** (Definition 2.5.8), as a subspace. -/
def redFiber (x : P.Level 1) : Submodule ℝ (P.tangentFiber x) :=
  reducedTangentFiber (P.nonempty_presentedChart (P.levelVal 1 x)).some.isChart (P.nonempty_presentedChart (P.levelVal 1 x)).some.mem_source (P.nonempty_presentedChart (P.levelVal 1 x)).some.T

theorem mem_redFiber {x : P.Level 1} {α : P.tangentFiber x} : α ∈ P.redFiber x ↔ P.IsReducedVec (P.levelVal 1 x) α.1 :=
  (P.isReducedVec_iff (P.nonempty_presentedChart (P.levelVal 1 x)).some (congrArg _ α.2)).symm

end Polyfold.MPolyfold

namespace Polyfold.SBLocalization.VarGerm

variable {A : SEP.{u}} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} {𝔤 : VarGerm A x xb G} {S : ScOperator 𝔤.c.φ.model.E 𝔤.V}

/-- An affine sc-map: its smoothness, and its derivative. -/
theorem _root_.Polyfold.ScOperator.scDeriv_sub_const {E F : ScBanach} (S : ScOperator E F) {q : F 0} (hq : q ∈ F.smooth) {U : Set (E 0)} (hU : IsScDomain E U) {z : E 1} (hz : z ∈ E.lvlSet U 1) :
    IsScSmooth (E := E) (F := F) U (fun p => S 0 p - q) ∧ scDeriv (E := E) (F := F) U (fun p => S 0 p - q) z = S 0 := by
  have h1 : IsScSmooth (E := E) (F := F) U (fun p => S 0 p - q) := by
    refine (IsScSmooth.comp hU (isScDomain_univ _) (isScSmooth_add_const (F.smooth.neg_mem hq) (isScDomain_univ _)) (S.isScSmooth hU) (mapsTo_univ _ _)).congr hU fun p _ => (sub_eq_add_neg _ _).symm
  refine ⟨h1, ContinuousLinearMap.ext_of_comp_toBase_one (E := E) ((hU.uniqueDiffWithinAt_one z hz).eq (h1.isSc1.isSc1With_scDeriv.hasFDerivWithinAt z hz) ?_)⟩
  exact ((S 0).comp (E.toBase 1)).hasFDerivWithinAt.sub_const q

/-- The point `S(φ(x))` is smooth. -/
theorem IsCut.smooth_S (h : 𝔤.IsCut S) : S 0 (𝔤.c.φ (A.X.PObj.levelVal 1 x)) ∈ 𝔤.V.smooth := (S.isScSmooth (isScDomain_univ _)).isSc1.isSc0.mem_smooth (mem_univ _) h.smooth

/-- **To first order the variation `u(g(v))` leads to `g(v)`**: `Dg(0) S Dg(0) v = Dg(0) v`, if the objects over the germ have the degeneracy index of `x`. -/
theorem IsCut.scDeriv_g (h : 𝔤.IsCut S) (hd : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), A.X.PObj.degIndex (𝔤.pt u) = A.X.PObj.degIndex (A.X.PObj.levelVal 1 x)) (v : 𝔤.V 0) :
    scDeriv 𝔤.U 𝔤.g 0 (S 0 (scDeriv 𝔤.U 𝔤.g 0 v)) = scDeriv 𝔤.U 𝔤.g 0 v := by
  let κ : 𝔤.c.φ.model.E 0 → 𝔤.V 0 := fun p => S 0 p - S 0 (𝔤.c.φ (A.X.PObj.levelVal 1 x))
  have hpt := 𝔤.continuousAt_pt.tendsto
  rw [𝔤.pt_zero] at hpt
  obtain ⟨U', h1, hU', h0'⟩ := mem_nhds_iff.1 ((hpt.eventually (h.face.and ((𝔤.isOpen_cutDom S).mem_nhds (𝔤.mem_cutDom S)))).and (hd.and (𝔤.isOpen.mem_nhds 𝔤.zero_mem)))
  have hs : U' ⊆ 𝔤.U := fun u hu => (h1 hu).2.2
  have hUd := (relOpen_univ hU').isScDomain
  have h00 : (0 : 𝔤.V 1) ∈ 𝔤.V.lvlSet U' 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0'
  have hg : IsScSmooth U' 𝔤.g := 𝔤.smooth_g.of_subset hUd hs
  have hφ : ∀ u ∈ U', 𝔤.c.φ (𝔤.pt u) = 𝔤.g u := fun u hu => 𝔤.c.φ.toPartialEquiv.right_inv (𝔤.c.φ.target_eq.symm.subset (𝔤.maps_g (hs hu)))
  have hκU : MapsTo (κ ∘ 𝔤.g) U' 𝔤.U := fun u hu => by
    have h2 := (h1 hu).1.2.2
    change S 0 (𝔤.c.φ (𝔤.pt u)) - _ ∈ 𝔤.U at h2
    rw [hφ u hu] at h2
    exact h2
  have heq : EqOn (𝔤.g ∘ κ ∘ 𝔤.g) 𝔤.g U' := fun u hu => by
    have h2 := (h1 hu).1.1 (h1 hu).2.1
    change 𝔤.g (S 0 (𝔤.c.φ (𝔤.pt u)) - _) = _ at h2
    rw [hφ u hu] at h2
    exact h2
  have hκ := fun z => S.scDeriv_sub_const (z := z) h.smooth_S (isScDomain_univ _) (mem_univ _)
  have h2 : IsScSmooth U' (κ ∘ 𝔤.g) := IsScSmooth.comp hUd (isScDomain_univ _) (hκ 0).1 hg (mapsTo_univ _ _)
  have h3 : levelMap (κ ∘ 𝔤.g) 1 0 = 0 := levelMap_eq_of_toBase_eq (by rw [map_zero]; change _ = κ (𝔤.g 0); rw [𝔤.g_zero]; exact (sub_self _).symm)
  have h4 := Polyfold.scDeriv_congr hUd (IsScSmooth.comp hUd (relOpen_univ 𝔤.isOpen).isScDomain 𝔤.smooth_g h2 hκU).isSc1 heq h00
  rw [scDeriv_comp hUd (relOpen_univ 𝔤.isOpen).isScDomain h2.isSc1 𝔤.smooth_g.isSc1 hκU h00, h3, scDeriv_comp hUd (isScDomain_univ _) hg.isSc1 (hκ 0).1.isSc1 (mapsTo_univ _ _) h00, (hκ _).2, scDeriv_shrink hU' hs h0' 𝔤.smooth_g.isSc1] at h4
  exact congrArg (fun L : 𝔤.V 0 →L[ℝ] 𝔤.c.φ.model.E 0 => L v) h4.symm

/-- **The derivative of the cut map**: it takes the tangent vector `Dg(0)v` of a variation to the tangent vector `Dg_b(0)v` of the variation of the part `b`. -/
theorem IsCut.fiberCoord_tangentMap_cut (h : 𝔤.IsCut S) (hd : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), A.X.PObj.degIndex (𝔤.pt u) = A.X.PObj.degIndex (A.X.PObj.levelVal 1 x)) (b : B) (h0 : ∀ w, scDeriv 𝔤.U 𝔤.g 0 w = 0 → scDeriv 𝔤.U (𝔤.gb b) 0 w = 0)
    {α : A.X.PObj.tangentFiber x} {v : 𝔤.V 0} (hα : fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v) :
    fiberCoord (𝔤.cb b).isChart (𝔤.memb b) (tangentMapOnCLM (h.isScSmoothOn_cut b) (𝔤.mem_cutDom S) (cut_center b) α) = scDeriv 𝔤.U (𝔤.gb b) 0 v := by
  let κ : 𝔤.c.φ.model.E 0 → 𝔤.V 0 := fun p => S 0 p - S 0 (𝔤.c.φ (A.X.PObj.levelVal 1 x))
  have hκc : Continuous κ := (S 0).continuous.sub continuous_const
  have hW : IsOpen (κ ⁻¹' 𝔤.U) := 𝔤.isOpen.preimage hκc
  have hWd := (relOpen_univ hW).isScDomain
  have hκ := fun z (hz : z ∈ 𝔤.c.φ.model.E.lvlSet (κ ⁻¹' 𝔤.U) 1) => S.scDeriv_sub_const (z := z) h.smooth_S hWd hz
  have ha : 𝔤.c.φ.model.E.toBase 1 (levelLift 𝔤.c.φ 1 (A.X.PObj.levelVal 1 x)) = 𝔤.c.φ (A.X.PObj.levelVal 1 x) := A.X.PObj.toBase_levelLift 𝔤.c.isChart 𝔤.mem (levelVal_mem x)
  have hκa : κ (𝔤.c.φ (A.X.PObj.levelVal 1 x)) = 0 := sub_self _
  have haW : levelLift 𝔤.c.φ 1 (A.X.PObj.levelVal 1 x) ∈ 𝔤.c.φ.model.E.lvlSet (κ ⁻¹' 𝔤.U) 1 := by
    rw [ScBanach.mem_lvlSet, ha, mem_preimage, hκa]; exact 𝔤.zero_mem
  have hh : IsScSmooth (κ ⁻¹' 𝔤.U) (𝔤.gb b ∘ κ) := IsScSmooth.comp hWd (relOpen_univ 𝔤.isOpen).isScDomain (𝔤.smooth_gb b) (hκ _ haW).1 fun _ hp => hp
  have h1 := fiberCoord_tangentMapOnCLM_of_eqOn (h.isScSmoothOn_cut b) 𝔤.c.isChart (𝔤.cb b).isChart (𝔤.mem_cutDom S) (cut_center b) 𝔤.mem (𝔤.memb b) hW hh.isSc1
    (fun z hz _ => ⟨hz.1.2, (𝔤.cb b).φ.toPartialEquiv.right_inv ((𝔤.cb b).φ.target_eq.symm.subset (𝔤.maps_gb b hz.1.2))⟩) α
  have h2 : levelMap κ 1 (levelLift 𝔤.c.φ 1 (A.X.PObj.levelVal 1 x)) = 0 := levelMap_eq_of_toBase_eq (by rw [ha, map_zero]; exact hκa.symm)
  rw [scDeriv_comp hWd (relOpen_univ 𝔤.isOpen).isScDomain (hκ _ haW).1.isSc1 (𝔤.smooth_gb b).isSc1 (fun _ hp => hp) haW, h2, (hκ _ haW).2, hα] at h1
  refine h1.trans (sub_eq_zero.1 ?_)
  change scDeriv 𝔤.U (𝔤.gb b) 0 (S 0 (scDeriv 𝔤.U 𝔤.g 0 v)) - _ = 0
  rw [← map_sub]
  exact h0 _ (by rw [map_sub, h.scDeriv_g hd, sub_self])

end Polyfold.SBLocalization.VarGerm
