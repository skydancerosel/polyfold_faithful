import Polyfold.Chapter15.EmbeddedSubmanifolds
import Polyfold.Chapter2.ReducedTangentIntrinsic

/-!
# Maps which are given in one chart

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 2.1.14 and 2.3.8, §2.4.

* **`MPolyfold.isScSmoothOn_of_chart`**: a map `f` with `ψ(f(y)) = T(ψ(y))` for an sc-smooth map `T` of the sc-Banach space is sc-smooth.
* **`MPolyfold.chartVec_tangentMapOn_of_chart`**: if `T` is differentiable at `ψ(y)`, the tangent map is `T'(ψ(y))` in the chart.
* `MPolyfold.exists_linearSection`: a linear map into a tangent space with given values in a chart.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set Function Filter Topology
open Polyfold Polyfold.MPolyfold

noncomputable section

namespace SFT

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : MPolyfold Y}

/-- The sc-derivative of `T ∘ R` for a map `T` with a derivative on the lowest level. -/
theorem scDeriv_comp_of_hasFDerivAt {A B : ScBanach} {C : Set (A 0)} (R : ScRetraction A C) {T : A 0 → B 0} (hT : IsScSmooth R.U (T ∘ R)) {z : A 1} (hz : z ∈ A.lvlSet R.U 1) {T' : A 0 →L[ℝ] B 0}
    (hD : HasFDerivAt T T' (R (A.toBase 1 z))) : scDeriv R.U (T ∘ R) z = T'.comp (scDeriv R.U R z) := by
  refine ContinuousLinearMap.ext_of_comp_toBase_one (E := A) ?_
  have d₁ := hT.isSc1.isSc1With_scDeriv.hasFDerivWithinAt z hz
  have d₂ := R.isScSmooth.isSc1.isSc1With_scDeriv.hasFDerivWithinAt z hz
  have d₃ : HasFDerivWithinAt ((T ∘ R) ∘ A.toBase 1) (T'.comp ((scDeriv R.U R z).comp (A.toBase 1))) (A.lvlSet R.U 1) z := HasFDerivAt.comp_hasFDerivWithinAt (g := T) (f := R ∘ A.toBase 1) z hD d₂
  exact (R.relOpen.isScDomain.uniqueDiffWithinAt 1 z hz).eq d₁ d₃

variable {ψ : MChart Y} (hψ : P.IsChart ψ) {T : ψ.model.E 0 → ψ.model.E 0} (hT : IsScSmooth univ T) {V : Set Y} (hV : IsOpen V) (hVs : V ⊆ ψ.source) {f : Y → Y} (hf : ∀ y ∈ V, f y ∈ ψ.source ∧ ψ (f y) = T (ψ y))

include hψ hT hV hVs hf in
/-- **A map which is given in a chart by an sc-smooth map** is sc-smooth. -/
theorem MPolyfold.isScSmoothOn_of_chart : P.IsScSmoothOn P f V := by
  have hc : ContinuousOn f V := by
    have h1 : ContinuousOn (fun y => ψ.symm (T (ψ y))) V := by
      refine ψ.continuousOn_invFun.comp (t := ψ.model.O) ?_ fun y hy => (hf y hy).2 ▸ ψ.mapsTo_model _ (hf y hy).1
      exact ((hT 0).continuousOn_base.comp (ψ.continuousOn_toFun.mono hVs) fun _ _ => mem_univ _)
    refine h1.congr fun y hy => ?_
    exact ((congrArg ψ.symm (hf y hy).2).symm.trans (ψ.symm_apply_apply (hf y hy).1)).symm
  refine IsScSmoothOn.of_exists_charts hV hc fun x hx => ⟨ψ, ψ, V, hψ, hψ, hV, hx, subset_inter subset_rfl hVs, fun y hy => (hf y hy).1, ?_⟩
  have heq : EqOn (ψ ∘ f ∘ ψ.symm) T (ψ '' V) := by
    rintro _ ⟨y, hy, rfl⟩
    change ψ (f (ψ.symm (ψ y))) = _
    rw [ψ.symm_apply_apply (hVs hy)]; exact (hf y hy).2
  have h2 : IsScSmoothRetractMap ψ.model.E ψ.model.C (ψ '' V) ψ.model.E ψ.model.C ψ.model.O T := by
    refine ⟨?_, fun R hR => IsScSmooth.comp R.isScDomain (isScDomain_univ _) hT R.isScSmooth (mapsTo_univ _ _)⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hf y hy).2 ▸ ψ.mapsTo_model _ (hf y hy).1
  exact h2.congr heq.symm

include hT hf in
/-- **The tangent map of a map which is given in a chart** is the derivative in the chart. -/
theorem MPolyfold.chartVec_tangentMapOn_of_chart (hfs : P.IsScSmoothOn P f V) (hVs : V ⊆ ψ.source) {α : P.TangentSpace} (hα : P.levelVal 1 (P.tangentProj α) ∈ V) {T' : ψ.model.E 0 →L[ℝ] ψ.model.E 0} (hD : HasFDerivAt T T' (ψ (P.levelVal 1 (P.tangentProj α)))) :
    chartVec hψ (tangentMapOn hfs α) = T' (chartVec hψ α) := by
  have hdom : TangentPre.fdomOn V ψ f ψ = V := by
    ext x
    simp only [TangentPre.fdomOn, mem_inter_iff, mem_preimage]
    exact ⟨fun h => h.1.1, fun h => ⟨⟨h, hVs h⟩, (hf x h).1⟩⟩
  have hαW : α ∈ P.tangentPreimage (TangentPre.fdomOn V ψ f ψ) := by rw [hdom]; exact hα
  have h1 := tangentChartMap_tangentMapOn hfs hψ hψ hαW
  have hO : IsScRetract ψ.model.E ψ.model.C (ψ '' TangentPre.fdomOn V ψ f ψ) := ψ.isScRetract_image (TangentPre.fdomOn_subset V ψ f ψ) (TangentPre.isOpen_fdomOn hfs ψ ψ)
  have hsm := TangentPre.isScSmoothRetractMap_coordOn hfs hψ hψ subset_rfl (TangentPre.isOpen_fdomOn hfs ψ ψ)
  have heq : EqOn (ψ ∘ f ∘ ψ.symm) T (ψ '' TangentPre.fdomOn V ψ f ψ) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxψ := TangentPre.fdomOn_subset V ψ f ψ hx
    change ψ (f (ψ.symm (ψ x))) = _
    rw [ψ.symm_apply_apply hxψ]
    exact (hf x (hdom ▸ hx)).2
  have hαψ : α ∈ tangentChartSet ψ := hVs hα
  have hfst : ψ.model.E.toBase 1 (tangentChartMap hψ α).1 = ψ (P.levelVal 1 (P.tangentProj α)) := by
    rw [tangentChartMap_fst hψ hαψ, P.toBase_levelLift hψ hαψ (levelVal_mem _)]
  have hmem : tangentChartMap hψ α ∈ retractTangent ψ.model.E ψ.model.C (ψ '' TangentPre.fdomOn V ψ f ψ) := by
    refine (TangentPre.mem_retractTangent_image_iff (TangentPre.fdomOn_subset V ψ f ψ) (TangentPre.isOpen_fdomOn hfs ψ ψ) ?_).2 (tangentChartMap_mem hψ hαψ)
    rw [hfst]
    exact ⟨_, hαW, rfl⟩
  obtain ⟨R, hR⟩ := hO
  have h2 := hsm.congr heq
  have h3 := retractTangentMap_apply h2 R hR hmem
  have h4 := retractTangentMap_id ⟨R, hR⟩ (f := _root_.id) (fun _ _ => rfl) hmem
  rw [retractTangentMap_apply (isScSmoothRetractMap_id _) R hR hmem] at h4
  have h5 : scDeriv R.U R (tangentChartMap hψ α).1 (tangentChartMap hψ α).2 = (tangentChartMap hψ α).2 := congrArg Prod.snd h4
  have h6 : (tangentChartMap hψ α).1 ∈ ψ.model.E.lvlSet R.retract 1 := by
    change ψ.model.E.toBase 1 (tangentChartMap hψ α).1 ∈ R.retract
    rw [hfst, hR]; exact ⟨_, hαW, rfl⟩
  have h7 : R (ψ.model.E.toBase 1 (tangentChartMap hψ α).1) = ψ.model.E.toBase 1 (tangentChartMap hψ α).1 := R.apply_eq_self_of_mem_retract h6
  unfold chartVec
  rw [h1, retractTangentMap_congr hsm ⟨R, hR⟩ heq hmem, h3]
  change scDeriv R.U (T ∘ R) _ _ = _
  rw [scDeriv_comp_of_hasFDerivAt R (h2.comp_isScSmooth R hR) (R.retract_subset h6) (by rw [h7, hfst]; exact hD)]
  exact congrArg T' h5

/-- **A linear map into a tangent space with given values in a chart.** -/
theorem MPolyfold.exists_linearSection {G : Type*} [AddCommGroup G] [Module ℝ G] {x : P.Level 1} (hx : P.levelVal 1 x ∈ ψ.source) (B : G →ₗ[ℝ] ψ.model.E 0) :
    ∃ S : G →ₗ[ℝ] P.tangentFiber x, ∀ (g : G) (β : P.tangentFiber x), chartVec hψ β.1 = B g → S g = β := by
  have h1 : LinearMap.ker (fiberCoord hψ hx) = ⊥ := LinearMap.ker_eq_bot.2 fun a b h => Subtype.ext (chartVec_injOn hψ hx (congrArg _ a.2) (congrArg _ b.2) h)
  obtain ⟨L, hL⟩ := (fiberCoord hψ hx).exists_leftInverse_of_injective h1
  refine ⟨L ∘ₗ B, fun g β h => ?_⟩
  change L (B g) = β
  rw [← h]
  exact LinearMap.congr_fun hL β

/-- The same for a continuous linear map and for all points, without conditions if the point does not lie in the chart. -/
theorem MPolyfold.exists_linearSection_all {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (x : P.Level 1) (B : G →L[ℝ] ψ.model.E 0) :
    ∃ S : G →ₗ[ℝ] P.tangentFiber x, P.levelVal 1 x ∈ ψ.source → ∀ (g : G) (β : P.tangentFiber x), chartVec hψ β.1 = B g → S g = β := by
  by_cases hx : P.levelVal 1 x ∈ ψ.source
  · obtain ⟨S, hS⟩ := MPolyfold.exists_linearSection hψ hx (B : G →ₗ[ℝ] ψ.model.E 0)
    exact ⟨S, fun _ => hS⟩
  · exact ⟨0, fun h => absurd h hx⟩

end SFT
