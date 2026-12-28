import SFT.Marked.CutTangent
import SFT.Marked.TangentNumbering
import SFT.Invariance.FloorGermCompare

/-!
# Two maps whose values are isomorphic have the same tangent map, up to a morphism

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 2.3.8, 7.1.3, 7.1.4, Theorem 2.3.16.

Let `f`, `f'` be sc-smooth maps from an open set of the M-polyfold of objects of an ep-groupoid to itself, let `a` be a point, and let `g(v)`, `v` near `0` in an sc-Banach space, be an sc-smooth family of points with `g(0) = a`. Suppose that for every `v` near `0` there is a morphism `f'(g(v)) → f(g(v))` with a property `C(v, ·)`.

* `MPolyfold.fiberCoord_tangentMapOnCLM_along`: in charts, the tangent map of `f` at the tangent vectors of the family `g` is the derivative of `v ↦ f(g(v))`;
* **`EpGroupoid.exists_mor_tangentMap_eq`**: there is one morphism `φ : f'(a) → f(a)` with `Tf = Tφ ∘ Tf'` on all tangent vectors of the family, and the morphisms of the sheet of `φ` have the property for arbitrarily small `v`.

The morphisms at the points `g(v)` may jump. Proof: they lie in the sheets of the finitely many morphisms `f'(a) → f(a)`; along a ray `t ↦ g(tv)` one of the sheets occurs for arbitrarily small `t`, so the vectors `v` are covered by finitely many subspaces, one for each morphism, and one of them is the whole space.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open Polyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15 Polyfold.SBLocalization

noncomputable section

universe u v

/-! ## 1. The tangent map along a family of points -/

namespace Polyfold.MPolyfold

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {Z : Type v} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {Q : MPolyfold Z}

/-- **The tangent map along a family**: if `α` is the tangent vector `Dg(0)v` of the family `g` in the chart `φ`, then `Tf(α)` is in the chart `ψ` the derivative of `ψ ∘ f ∘ φ⁻¹ ∘ g` at `0` in the direction `v`. -/
theorem fiberCoord_tangentMapOnCLM_along {f : X → Z} {U : Set X} (hf : P.IsScSmoothOn Q f U) {φ : MChart X} (hφ : P.IsChart φ) {ψ : MChart Z} (hψ : Q.IsChart ψ) {x : P.Level 1} {y : Q.Level 1} (hxU : P.levelVal 1 x ∈ U) (hxy : f (P.levelVal 1 x) = Q.levelVal 1 y)
    (hxφ : P.levelVal 1 x ∈ φ.source) (hyψ : Q.levelVal 1 y ∈ ψ.source) {V : ScBanach} {W : Set (V 0)} (hW : IsOpen W) (h0 : (0 : V 0) ∈ W) {g : V 0 → φ.model.E 0} (hg : IsScSmooth W g) (hgO : MapsTo g W φ.model.O) (hg0 : g 0 = φ (P.levelVal 1 x))
    (hm : ∀ w ∈ W, φ.symm (g w) ∈ U ∧ f (φ.symm (g w)) ∈ ψ.source) :
    IsScSmooth W (ψ ∘ f ∘ φ.symm ∘ g) ∧ ∀ (α : P.tangentFiber x) (v : V 0), fiberCoord hφ hxφ α = scDeriv W g 0 v → fiberCoord hψ hyψ (tangentMapOnCLM hf hxU hxy α) = scDeriv W (ψ ∘ f ∘ φ.symm ∘ g) 0 v := by
  set V' := TangentPre.fdomOn U φ f ψ with hV
  have hVo : IsOpen V' := TangentPre.isOpen_fdomOn hf φ ψ
  have hVφ : V' ⊆ φ.source := TangentPre.fdomOn_subset _ _ _ _
  have hgt : ∀ w ∈ W, g w ∈ φ.toPartialEquiv.target := fun w hw => φ.target_eq.symm.subset (hgO hw)
  have hgV : ∀ w ∈ W, φ.symm (g w) ∈ V' := fun w hw => ⟨⟨(hm w hw).1, φ.toPartialEquiv.map_target (hgt w hw)⟩, (hm w hw).2⟩
  have hgg : ∀ w ∈ W, φ (φ.symm (g w)) = g w := fun w hw => φ.toPartialEquiv.right_inv (hgt w hw)
  have hxV : P.levelVal 1 x ∈ V' := ⟨⟨hxU, hxφ⟩, by change f (P.levelVal 1 x) ∈ ψ.source; rw [hxy]; exact hyψ⟩
  have hsm : IsScSmoothRetractMap φ.model.E φ.model.C (φ '' V') ψ.model.E ψ.model.C ψ.model.O (ψ ∘ f ∘ φ.symm) := hf.smooth φ ψ hφ hψ _ hVo (fun _ h => h.1) (fun _ h => h.2)
  obtain ⟨R, hR⟩ := φ.isScRetract_image hVφ hVo
  have hgR : ∀ w ∈ W, g w ∈ R.retract := fun w hw => hR.symm ▸ (⟨_, hgV w hw, hgg w hw⟩ : g w ∈ φ '' V')
  have hWd := (relOpen_univ hW).isScDomain
  have hgU : MapsTo g W R.U := fun w hw => R.retract_subset (hgR w hw)
  have hc := hsm.comp_isScSmooth R hR
  have hEq : EqOn (ψ ∘ f ∘ φ.symm ∘ g) (((ψ ∘ f ∘ φ.symm) ∘ R) ∘ g) W := fun w hw => by
    change _ = ψ (f (φ.symm (R (g w))))
    rw [R.apply_eq_self_of_mem_retract (hgR w hw)]; rfl
  have h1 : IsScSmooth W (((ψ ∘ f ∘ φ.symm) ∘ R) ∘ g) := IsScSmooth.comp hWd R.isScDomain hc hg hgU
  have h2 := h1.congr hWd hEq.symm
  refine ⟨h2, fun α v hα => ?_⟩
  have h0' : (0 : V 1) ∈ V.lvlSet W 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  set a := levelLift φ 1 (P.levelVal 1 x)
  have ha : φ.model.E.toBase 1 a = φ (P.levelVal 1 x) := P.toBase_levelLift hφ hxφ (levelVal_mem x)
  have h3 : levelMap g 1 (0 : V 1) = a := levelMap_eq_of_toBase_eq (by rw [ha, map_zero]; exact hg0.symm)
  have haV : φ.model.E.toBase 1 a ∈ φ '' V' := by rw [ha]; exact ⟨_, hxV, rfl⟩
  have hαV : tangentChartMap hφ α.1 ∈ retractTangent φ.model.E φ.model.C (φ '' V') := by
    refine (TangentPre.mem_retractTangent_image_iff hVφ hVo ?_).2 (tangentChartMap_mem hφ (mem_tangentChartSet_of_mem_fiber hxφ α.2))
    rw [tangentChartMap_fst_of_mem_fiber hφ hxφ α.2]
    exact haV
  have hmem : α.1 ∈ P.tangentPreimage V' := by
    rw [mem_tangentPreimage, tangentProj_eq_of_mem_fiber α.2]; exact hxV
  rw [fiberCoord_apply, tangentMapOnCLM_apply, tangentChartMap_tangentMapOn hf hφ hψ hmem, retractTangentMap_apply hsm R hR hαV]
  change scDeriv R.U _ (tangentChartMap hφ α.1).1 _ = _
  rw [tangentChartMap_fst_of_mem_fiber hφ hxφ α.2, Polyfold.scDeriv_congr hWd h1.isSc1 hEq.symm h0', scDeriv_comp hWd R.isScDomain hg.isSc1 hc.isSc1 hgU h0', h3]
  exact congrArg _ hα

end Polyfold.MPolyfold

/-! ## 2. One morphism -/

namespace Polyfold.EpGroupoid

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] (X : EpGroupoid Obj Mor)

/-- **Two maps with isomorphic values have the same tangent map, up to one morphism.** The map `g` is a family of points near `a` in a chart, with parameters in an open set of an sc-Banach space. -/
theorem exists_mor_tangentMap_eq {f f' : Obj → Obj} {U U' : Set Obj} (hf : X.PObj.IsScSmoothOn X.PObj f U) (hf' : X.PObj.IsScSmoothOn X.PObj f' U') {a b b' : X.PObj.Level 1} (ha : X.PObj.levelVal 1 a ∈ U) (ha' : X.PObj.levelVal 1 a ∈ U')
    (hb : f (X.PObj.levelVal 1 a) = X.PObj.levelVal 1 b) (hb' : f' (X.PObj.levelVal 1 a) = X.PObj.levelVal 1 b') {φ : MChart Obj} (hφ : X.PObj.IsChart φ) (haφ : X.PObj.levelVal 1 a ∈ φ.source) {V : ScBanach} {W : Set (V 0)} (hW : IsOpen W) (h0 : (0 : V 0) ∈ W)
    {g : V 0 → φ.model.E 0} (hg : IsScSmooth W g) (hgO : MapsTo g W φ.model.O) (hg0 : g 0 = φ (X.PObj.levelVal 1 a)) {C : V 0 → Mor → Prop} (hmor : ∀ᶠ w in 𝓝 (0 : V 0), ∃ ψ : Mor, X.src ψ = f' (φ.symm (g w)) ∧ X.tgt ψ = f (φ.symm (g w)) ∧ C w ψ) :
    ∃ (σ : Mor) (hσ : σ ∈ X.PMor.levelSet 1) (h1 : X.PObj.levelVal 1 b' = X.src σ) (h2 : X.PObj.levelVal 1 b = X.tgt σ), (∃ᶠ w in 𝓝 (0 : V 0), C w ((X.sheetAt σ).srcInv (f' (φ.symm (g w))))) ∧ ∀ (α : X.PObj.tangentFiber a) (v : V 0), fiberCoord hφ haφ α = scDeriv W g 0 v →
      tangentMapOnCLM hf ha hb α = X.tangentMorCLE hσ h1 h2 (tangentMapOnCLM hf' ha' hb' α) := by
  obtain ⟨ψ, hψ, hbψ⟩ := X.PObj.exists_isChart_mem_source (X.PObj.levelVal 1 b)
  let J := {σ | (X.src σ = X.PObj.levelVal 1 b' ∧ X.tgt σ = X.PObj.levelVal 1 b) ∧ ∃ᶠ w in 𝓝 (0 : V 0), C w ((X.sheetAt σ).srcInv (f' (φ.symm (g w))))}
  have hfin₀ : Finite {σ | X.src σ = X.PObj.levelVal 1 b' ∧ X.tgt σ = X.PObj.levelVal 1 b} := (X.finite_mor _ _).to_subtype
  have hfin : Finite J := ((X.finite_mor _ _).subset fun σ hσ => hσ.1).to_subtype
  -- the points of the family
  let p : V 0 → Obj := fun w => φ.symm (g w)
  have hp0 : p 0 = X.PObj.levelVal 1 a := by change φ.symm (g 0) = _; rw [hg0]; exact φ.symm_apply_apply haφ
  have hpc : ContinuousAt p 0 :=
    ((φ.continuousOn_invFun.comp hg.isSc1.isSc0.continuousOn_base fun w hw => hgO hw) 0 h0).continuousAt (hW.mem_nhds h0)
  have hpt : Tendsto p (𝓝 0) (𝓝 (X.PObj.levelVal 1 a)) := hp0 ▸ hpc.tendsto
  have hft : Tendsto (fun w => f (p w)) (𝓝 0) (𝓝 (X.PObj.levelVal 1 b)) := hb ▸ (hf.continuousOn.continuousAt (hf.isOpen.mem_nhds ha)).tendsto.comp hpt
  have hft' : Tendsto (fun w => f' (p w)) (𝓝 0) (𝓝 (X.PObj.levelVal 1 b')) := hb' ▸ (hf'.continuousOn.continuousAt (hf'.isOpen.mem_nhds ha')).tendsto.comp hpt
  -- the comparison with the sheets
  have hsh : ∀ᶠ w in 𝓝 (0 : V 0), ∃ σ : J, f (p w) = X.hat σ.1 (f' (p w)) := by
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_inf_iff.1 (X.eventually_mem_sheets (X.PObj.levelVal 1 b') (X.PObj.levelVal 1 b))
    obtain ⟨A', hA', hAA⟩ := mem_comap.1 hA
    obtain ⟨B', hB', hBB⟩ := mem_comap.1 hB
    have e3 : ∀ᶠ w in 𝓝 (0 : V 0), f' (p w) ∈ A' := hft'.eventually hA'
    have e4 : ∀ᶠ w in 𝓝 (0 : V 0), f (p w) ∈ B' := hft.eventually hB'
    have e5 : ∀ᶠ w in 𝓝 (0 : V 0), ∀ σ : {σ | X.src σ = X.PObj.levelVal 1 b' ∧ X.tgt σ = X.PObj.levelVal 1 b}, C w ((X.sheetAt σ.1).srcInv (f' (φ.symm (g w)))) → σ.1 ∈ J := eventually_all.2 fun σ => by
      by_cases h : ∃ᶠ w in 𝓝 (0 : V 0), C w ((X.sheetAt σ.1).srcInv (f' (φ.symm (g w))))
      · exact .of_forall fun w _ => ⟨σ.2, h⟩
      · exact (not_frequently.1 h).mono fun w hw hc => absurd hc hw
    filter_upwards [hmor, e3, e4, e5] with w ⟨ψ, e1, e2, hc⟩ h3 h4 h6
    have h5 : ψ ∈ A ∩ B := ⟨hAA (show X.src ψ ∈ A' by rw [e1]; exact h3), hBB (show X.tgt ψ ∈ B' by rw [e2]; exact h4)⟩
    rw [← hAB] at h5
    obtain ⟨σ, hσ⟩ := h5
    rw [hσ, e1] at hc
    refine ⟨⟨σ.1, h6 σ hc⟩, e2.symm.trans ?_⟩
    change _ = X.hat σ.1 (f' (φ.symm (g w)))
    rw [← e1]; exact congrArg X.tgt hσ
  -- composite maps
  have hcomp : ∀ σ : J, X.PObj.IsScSmoothOn X.PObj (X.hat σ.1 ∘ f') (U' ∩ f' ⁻¹' (X.sheetAt σ.1).srcSet) := fun σ =>
    ((X.isScDiffeoOn_hat σ.1).isScSmoothOn).comp (hf'.mono (hf'.continuousOn.isOpen_inter_preimage hf'.isOpen (X.sheetAt σ.1).isScDiffeoOn_hat.isScSmoothOn.isOpen) inter_subset_left) fun z hz => hz.2
  have haσ : ∀ σ : J, X.PObj.levelVal 1 a ∈ U' ∩ f' ⁻¹' (X.sheetAt σ.1).srcSet := fun σ => ⟨ha', by rw [mem_preimage, hb', ← σ.2.1.1]; exact X.src_mem_sheetAt σ.1⟩
  have hbσ : ∀ σ : J, (X.hat σ.1 ∘ f') (X.PObj.levelVal 1 a) = X.PObj.levelVal 1 b := fun σ => by
    rw [comp_apply, hb', ← σ.2.1.1, X.hat_src]; exact σ.2.1.2
  have hψn : ψ.source ∈ 𝓝 (X.PObj.levelVal 1 b) := ψ.isOpen_source.mem_nhds hbψ
  have hgood : ∀ᶠ w in 𝓝 (0 : V 0), w ∈ W ∧ (p w ∈ U ∧ f (p w) ∈ ψ.source) ∧ ∀ σ : J, p w ∈ U' ∩ f' ⁻¹' (X.sheetAt σ.1).srcSet ∧ (X.hat σ.1 ∘ f') (p w) ∈ ψ.source := by
    have c1 : ∀ᶠ w in 𝓝 (0 : V 0), w ∈ W := hW.mem_nhds h0
    have c2 : ∀ᶠ w in 𝓝 (0 : V 0), p w ∈ U := hpt.eventually (hf.isOpen.mem_nhds ha)
    have c3 : ∀ᶠ w in 𝓝 (0 : V 0), f (p w) ∈ ψ.source := hft.eventually hψn
    have c4 : ∀ σ : J, ∀ᶠ w in 𝓝 (0 : V 0), p w ∈ U' ∩ f' ⁻¹' (X.sheetAt σ.1).srcSet := fun σ => hpt.eventually ((hcomp σ).isOpen.mem_nhds (haσ σ))
    have c5 : ∀ σ : J, ∀ᶠ w in 𝓝 (0 : V 0), (X.hat σ.1 ∘ f') (p w) ∈ ψ.source := fun σ => by
      have h3 : Tendsto (fun w => (X.hat σ.1 ∘ f') (p w)) (𝓝 0) (𝓝 (X.PObj.levelVal 1 b)) := hbσ σ ▸ ((hcomp σ).continuousOn.continuousAt ((hcomp σ).isOpen.mem_nhds (haσ σ))).tendsto.comp hpt
      exact h3.eventually hψn
    exact c1.and ((c2.and c3).and (eventually_all.2 fun σ => (c4 σ).and (c5 σ)))
  obtain ⟨W₁, hW₁, hW₁o, h01⟩ := mem_nhds_iff.1 (hgood.and hsh)
  have hsub : W₁ ⊆ W := fun w hw => (hW₁ hw).1.1
  have hWd := (relOpen_univ hW₁o).isScDomain
  have hg₁ : IsScSmooth W₁ g := IsScSmooth.of_subset hWd hsub hg
  have h0' : (0 : V 1) ∈ V.lvlSet W₁ 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h01
  have hD : scDeriv W₁ g 0 = scDeriv W g 0 := scDeriv_shrink hW₁o hsub h01 hg.isSc1
  obtain ⟨k1, k2⟩ := fiberCoord_tangentMapOnCLM_along hf hφ hψ ha hb haφ hbψ hW₁o h01 hg₁ (hgO.mono_left hsub) hg0 fun w hw => (hW₁ hw).1.2.1
  have k3 := fun σ : J => fiberCoord_tangentMapOnCLM_along (hcomp σ) hφ hψ (haσ σ) (hbσ σ) haφ hbψ hW₁o h01 hg₁ (hgO.mono_left hsub) hg0 fun w hw => (hW₁ hw).1.2.2 σ
  let F : V 0 → ψ.model.E 0 := ψ ∘ f ∘ φ.symm ∘ g
  let F' : J → V 0 → ψ.model.E 0 := fun σ => ψ ∘ (X.hat σ.1 ∘ f') ∘ φ.symm ∘ g
  let S : J → Submodule ℝ (V 1) := fun σ => LinearMap.ker (((scDeriv W₁ F 0 - scDeriv W₁ (F' σ) 0).comp (V.toBase 1) : V 1 →L[ℝ] ψ.model.E 0) : V 1 →ₗ[ℝ] ψ.model.E 0)
  have hder : ∀ {G : V 0 → ψ.model.E 0}, IsScSmooth W₁ G → ∀ c : V 1, HasDerivWithinAt (fun t : ℝ => G (V.toBase 1 (t • c))) (scDeriv W₁ G 0 (V.toBase 1 c)) (Ioi 0) 0 := fun {G} hG c => by
    have h1 := hG.isSc1.isSc1With_scDeriv.hasFDerivWithinAt 0 h0'
    have h2 : HasDerivWithinAt (fun t : ℝ => t • c) c {t : ℝ | t • c ∈ V.lvlSet W₁ 1} 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).hasDerivWithinAt
    have h3 := HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (0 : ℝ) h1 h2 (fun t ht => ht) (by simp)
    refine h3.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ?_)
    have h4 : Continuous fun t : ℝ => t • c := by fun_prop
    exact h4.continuousAt.eventually_mem ((V.isOpen_lvlSet hW₁o 1).mem_nhds (by simpa using h0'))
  have hcov : ∀ c : V 1, ∃ σ, c ∈ S σ := fun c => by
    have hc : Tendsto (fun t : ℝ => V.toBase 1 (t • c)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => V.toBase 1 (t • c) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 : ∃ σ : J, ∃ᶠ t in 𝓝[>] (0 : ℝ), F (V.toBase 1 (t • c)) = F' σ (V.toBase 1 (t • c)) := by
      by_contra hn
      push Not at hn
      have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), False := by
        filter_upwards [hc.eventually (hW₁o.mem_nhds h01), eventually_all.2 hn] with t ht1 ht2
        obtain ⟨σ, hσ⟩ := (hW₁ ht1).2
        exact ht2 σ (congrArg ψ hσ)
      exact h2.exists.elim fun _ h => h
    obtain ⟨σ, hσ⟩ := h1
    refine ⟨σ, LinearMap.mem_ker.2 (sub_eq_zero.2 (SFT.derivs_eq_of_frequently (hder k1 c) (hder (k3 σ).1 c) ?_ hσ))⟩
    change F (V.toBase 1 ((0 : ℝ) • c)) = F' σ (V.toBase 1 ((0 : ℝ) • c))
    rw [zero_smul, map_zero]
    change ψ (f (p 0)) = ψ ((X.hat σ.1 ∘ f') (p 0))
    rw [hp0, hb, hbσ σ]
  obtain ⟨σ, hσ⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := S) (eq_univ_of_forall fun c => mem_iUnion.2 (hcov c))
  have hL : scDeriv W₁ F 0 = scDeriv W₁ (F' σ) 0 := by
    refine ContinuousLinearMap.coeFn_injective ((V.denseRange_inclK 0 1).equalizer (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun c => ?_))
    have h1 : c ∈ S σ := hσ ▸ Submodule.mem_top
    exact sub_eq_zero.1 h1
  have hσ1 : σ.1 ∈ X.PMor.levelSet 1 := (X.mem_levelSet_src_iff σ.1 1).1 (σ.2.1.1 ▸ levelVal_mem b')
  refine ⟨σ.1, hσ1, σ.2.1.1.symm, σ.2.1.2.symm, σ.2.2, fun α v hα => ?_⟩
  have hα₁ : fiberCoord hφ haφ α = scDeriv W₁ g 0 v := by rw [hD]; exact hα
  have h5 : tangentMapOnCLM hf ha hb α = tangentMapOnCLM (hcomp σ) (haσ σ) (hbσ σ) α := by
    refine (tangentFiberEquiv hψ hbψ).injective (Subtype.ext ?_)
    exact ((k2 α v hα₁).trans ((congrArg (fun L : V 0 →L[ℝ] ψ.model.E 0 => L v) hL).trans ((k3 σ).2 α v hα₁).symm))
  rw [h5]
  refine Subtype.ext ?_
  rw [tangentMapOnCLM_apply, X.tangentMorCLE_apply, tangentMapOnCLM_apply]
  have hαm : α.1 ∈ X.PObj.tangentPreimage (U' ∩ f' ⁻¹' (X.sheetAt σ.1).srcSet) := by
    rw [mem_tangentPreimage, tangentProj_eq_of_mem_fiber α.2]; exact haσ σ
  have hO := (hcomp σ).isOpen
  refine (tangentMapOn_comp (X.isScDiffeoOn_hat σ.1).isScSmoothOn (hf'.mono hO inter_subset_left) (fun z hz => hz.2) hαm).trans ?_
  rw [comp_apply, tangentMapOn_mono hf' hO inter_subset_left hαm]
  refine (X.tangentMor_eq_tangentMapOn_hat hσ1 ?_).symm
  have h6 := (tangentMapOnCLM hf' ha' hb' α).2
  rw [tangentMapOnCLM_apply] at h6
  rw [σ.2.1.1]
  exact congrArg (X.PObj.levelVal 1) h6

end Polyfold.EpGroupoid
