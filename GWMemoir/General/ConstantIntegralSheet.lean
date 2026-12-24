import GWMemoir.General.ConstantIntegralManifold
import Polyfold.Chapter9.MathlibManifoldBridge
import Polyfold.Chapter9.ManifoldIntegralBridge
import Polyfold.Chapter6.InvariantProductEndCharts

/-!
# The integral over a sheet which is mapped injectively into a manifold

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12; in the book *Polyfold and Fredholm Theory*, Section 9.5
(the integral over a sheet, formula (9.21)).

Let `N` be an oriented `n`-dimensional sheet in an M-polyfold `X`, `f` an sc-smooth map from `X` to the M-polyfold of a manifold `M` of dimension `n`,
injective on `N`, whose tangent map takes the positive frames of `N` to positive bases of `TM`, and `ω` a form whose values on frames of `N` are the
values of `η` on their images.  Then `∫_{A ⊆ N} ω = ∫_{f(A)} η`.

* `imageVec hf v`: the vector `Tf(v)` of `T_{f(y)}M = F`, read as in `formFamily_apply`;
* **`exists_hasFDerivWithinAt_corner`**: in corner coordinates of `N` and a chart `e` of `M` the map `f` is differentiable with derivative `Tf`;
* **`chartInteg_eq_chartMass`**: the integral over a part of `N` inside one corner chart, with image in the domain of one chart of `M`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module Polyfold Polyfold.MPolyfold

local notation "𝓠" => modelWithCornersEuclideanQuadrant

noncomputable section

namespace GWMemoir.General

universe u v

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Z : Type v} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] (h : Z ≃ₜ M)

/-! ## 1. The tangent map into a manifold -/

section Image

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {f : X → Z}
  (hf : P.IsScSmoothMap (manifoldMPolyfold I M h) f)

/-- **The vector `Tf(v)` of `T_{f(y)}M = F`**, for `v ∈ T_yX`, read in the chart of `M` at `f(y)`. -/
def imageVec (v : P.TangentSpace) : F :=
  (tangentChartMap (isChart_baseChart h (liftLevelOneMap hf (P.tangentProj v))) (tangentMap hf v)).2

lemma imageVec_eq {v : P.TangentSpace} {y : X} (hv : P.levelVal 1 (P.tangentProj v) = y) :
    imageVec h hf v = (tangentChartMap (isChart_manifoldChart h (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) (h (f y)))) (tangentMap hf v)).2 := by
  subst hv; rfl

variable {N : Set X} [ParacompactSpace N] {n : ℕ} {hY : P.IsSubMPolyfold N} (hcs : (subPolyfold hY).HasCornerStructureOfDim n)

/-- In a chart `e` of `M` the map `f` on `N` has the derivative `Tf` in corner coordinates. -/
private lemma hasFDeriv_aux (κ : CornerCoords (subPolyfold hY) n) {y : N} (hy : y ∈ κ.s) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) (hye : h (f y.1) ∈ e.source) :
    ∃ D : EuclideanSpace ℝ (Fin n) →L[ℝ] F,
      HasFDerivWithinAt (fun u => e.extend I (h (f ((κ.toQuadrantChart.extend (𝓠 n)).symm u).1))) D (range (𝓠 n)) (κ.toQuadrantChart.extend (𝓠 n) y) ∧
      ∀ v, D v = (tangentChartMap (isChart_manifoldChart h he) (tangentMap hf (incFrame hcs κ hy v))).2 := by
  have hι := subPolyfold_inclusion_isScSmooth hY
  have hG := hf.comp hι
  have hx : (subPolyfold hY).levelVal 1 (hcs.levelOne y) ∈ κ.χ.source := κ.s_subset hy
  have hGx : (f ∘ Subtype.val) ((subPolyfold hY).levelVal 1 (hcs.levelOne y)) ∈ (manifoldChart I h e).source := hye
  obtain ⟨D₀, hD₀⟩ := exists_hasFDerivWithinAt_coord hG κ.isChart κ.isCornerChart (isChart_manifoldChart h he) hx hGx
  refine ⟨D₀.comp κ.lin, ?_, fun v => ?_⟩
  · set T := (κ.toQuadrantChart.extend (𝓠 n)).target ∩ (κ.toQuadrantChart.extend (𝓠 n)).symm ⁻¹' ((f ∘ Subtype.val) ⁻¹' (manifoldChart I h e).source)
    have hys : y ∈ κ.toQuadrantChart.source := hy
    have hfc : Continuous (f ∘ (Subtype.val : N → X)) := continuousOn_univ.1 (hG.continuousOn.mono (subset_univ _))
    have hT : T ∈ 𝓝[range (𝓠 n)] (κ.toQuadrantChart.extend (𝓠 n) y) := by
      refine inter_mem (κ.toQuadrantChart.extend_target_mem_nhdsWithin hys) (nhdsWithin_le_nhds ?_)
      refine (κ.toQuadrantChart.continuousAt_extend_symm hys).preimage_mem_nhds ?_
      rw [κ.toQuadrantChart.extend_left_inv hys]
      exact ((manifoldChart I h e).isOpen_source.preimage hfc).mem_nhds hye
    have hax : κ.aff (κ.toQuadrantChart.extend (𝓠 n) y) = κ.χ y := κ.aff_extend hy
    have hmaps : MapsTo κ.aff T (κ.χ '' TangentPre.fdom κ.χ (f ∘ Subtype.val) (manifoldChart I h e)) := fun u hu => by
      obtain ⟨h1, h2⟩ := κ.symm_mem_and_aff_eq hu.1
      rw [h2]; exact ⟨_, ⟨κ.s_subset h1, hu.2⟩, rfl⟩
    have hD₁ : HasFDerivWithinAt (manifoldChart I h e ∘ (f ∘ Subtype.val) ∘ κ.χ.symm) D₀
        (κ.χ '' TangentPre.fdom κ.χ (f ∘ Subtype.val) (manifoldChart I h e)) (κ.aff (κ.toQuadrantChart.extend (𝓠 n) y)) := by
      rw [hax]; exact hD₀
    have hc := hD₁.comp _ (κ.hasFDerivAt_aff _).hasFDerivWithinAt hmaps
    refine (HasFDerivWithinAt.congr' hc (fun u hu => ?_) ?_).mono_of_mem_nhdsWithin hT
    · obtain ⟨h1, h2⟩ := κ.symm_mem_and_aff_eq hu.1
      simp only [Function.comp_apply]
      rw [h2, κ.χ.symm_apply_apply (κ.s_subset h1)]
      rfl
    · exact ⟨(κ.toQuadrantChart.extend (𝓠 n)).map_source (by rwa [κ.toQuadrantChart.extend_source]),
        by rw [mem_preimage, κ.toQuadrantChart.extend_left_inv hys]; exact hye⟩
  · have h1 := tangentChartMap_tangentMap_eq_of_hasFDerivWithinAt hG κ.isChart κ.isCornerChart (isChart_manifoldChart h he)
      (κ.fiberMap hx v).2 hx hGx hD₀
    rw [κ.tangentChartMap_fiberMap hx v] at h1
    change D₀ (κ.lin v) = _
    rw [tangentMap_comp hf hι] at h1
    exact h1.symm

/-- **The derivative of `f` in corner coordinates of `N` and in a chart `e` of `M`**: there is `D` with `Tf(Tι(v)) = D(c ∘ e⁻¹) D(v)`, where `c` is the
chart of `M` at `f(y)`. -/
theorem exists_hasFDerivWithinAt_corner (κ : CornerCoords (subPolyfold hY) n) {y : N} (hy : y ∈ κ.s) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) (hye : h (f y.1) ∈ e.source) :
    ∃ D : EuclideanSpace ℝ (Fin n) →L[ℝ] F,
      HasFDerivWithinAt (fun u => e.extend I (h (f ((κ.toQuadrantChart.extend (𝓠 n)).symm u).1))) D (range (𝓠 n)) (κ.toQuadrantChart.extend (𝓠 n) y) ∧
      ∀ v, imageVec h hf (incFrame hcs κ hy v) = chartChangeDeriv I e (chartAt H (h (f y.1))) (h (f y.1)) (D v) := by
  have hc := IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) (h (f y.1))
  have hyc := mem_chart_source H (h (f y.1))
  obtain ⟨D, hD, hDv⟩ := hasFDeriv_aux h hf hcs κ hy he hye
  obtain ⟨D', hD', hDv'⟩ := hasFDeriv_aux h hf hcs κ hy hc hyc
  refine ⟨D, hD, fun v => ?_⟩
  rw [imageVec_eq h hf (levelVal_tangentProj_incFrame κ hy v), ← hDv']
  have hys : y ∈ κ.toQuadrantChart.source := hy
  have hsy : (κ.toQuadrantChart.extend (𝓠 n)).symm (κ.toQuadrantChart.extend (𝓠 n) y) = y := κ.toQuadrantChart.extend_left_inv hys
  have h1 := hasFDerivWithinAt_chartChangeDeriv (I := I) (n := ∞) (by simp) he hc hye hyc
  rw [I.range_eq_univ, hasFDerivWithinAt_univ] at h1
  have h1' : HasFDerivAt (I.extendCoordChange e (chartAt H (h (f y.1)))) (chartChangeDeriv I e (chartAt H (h (f y.1))) (h (f y.1)))
      (e.extend I (h (f ((κ.toQuadrantChart.extend (𝓠 n)).symm (κ.toQuadrantChart.extend (𝓠 n) y)).1))) := by rw [hsy]; exact h1
  have h2 := HasFDerivAt.comp_hasFDerivWithinAt (f := fun u => e.extend I (h (f ((κ.toQuadrantChart.extend (𝓠 n)).symm u).1))) _ h1' hD
  have hfc : Continuous (f ∘ (Subtype.val : N → X)) := (continuousOn_univ.1 (hf.continuousOn.mono (subset_univ _))).comp continuous_subtype_val
  have hO : (κ.toQuadrantChart.extend (𝓠 n)).symm ⁻¹' ((fun a : N => h (f a.1)) ⁻¹' e.source) ∈ 𝓝 (κ.toQuadrantChart.extend (𝓠 n) y) := by
    refine (κ.toQuadrantChart.continuousAt_extend_symm hys).preimage_mem_nhds ?_
    rw [hsy]
    exact (e.open_source.preimage (h.continuous.comp hfc)).mem_nhds hye
  have h3 : HasFDerivWithinAt (fun u => (chartAt H (h (f y.1))).extend I (h (f ((κ.toQuadrantChart.extend (𝓠 n)).symm u).1)))
      ((chartChangeDeriv I e (chartAt H (h (f y.1))) (h (f y.1))).comp D) (range (𝓠 n)) (κ.toQuadrantChart.extend (𝓠 n) y) := by
    refine h2.congr_of_eventuallyEq (Filter.mem_of_superset (nhdsWithin_le_nhds hO) fun u hu => ?_) ?_
    · change _ = (chartAt H (h (f y.1))).extend I ((e.extend I).symm (e.extend I _))
      rw [e.extend_left_inv hu]
    · change _ = (chartAt H (h (f y.1))).extend I ((e.extend I).symm (e.extend I _))
      rw [e.extend_left_inv (by rw [hsy]; exact hye)]
  have hu : UniqueDiffWithinAt ℝ (range (𝓠 n)) (κ.toQuadrantChart.extend (𝓠 n) y) := by
    rw [OpenPartialHomeomorph.extend_coe]; exact (𝓠 n).uniqueDiffWithinAt_image
  rw [hu.eq hD' h3]; rfl

end Image

/-! ## 2. The integral over a part of a sheet -/

section Sheet

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {n : ℕ} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] (𝓕 : X.FormEval n Ω) {f : Obj → Z} (hf : X.PObj.IsScSmoothMap (manifoldMPolyfold I M h) f)
  {N : Set Obj} [ParacompactSpace N]

/-- A tuple of vectors of `F` is a positive basis for `o`. -/
def IsPositiveBasis (o : Orientation ℝ F (Fin n)) (v : Fin n → F) : Prop := ∃ b : Basis (Fin n) ℝ F, ⇑b = v ∧ b.orientation = o

open Classical in
lemma frameSign_eq_ite (o : Orientation ℝ F (Fin n)) (v : Fin n → F) : frameSign o v = if IsPositiveBasis o v then 1 else -1 := by
  unfold frameSign IsPositiveBasis
  congr

/-- The coordinate image of a Borel set is measurable. -/
lemma measurableSet_extend_image {m : ℕ} {N : Type*} [TopologicalSpace N] (e : OpenPartialHomeomorph N (EuclideanQuadrant m)) {A : Set N}
    (hA : A ⊆ e.source) (hAm : MeasurableSet[borel N] A) : MeasurableSet (e.extend (𝓠 m) '' A) := by
  let _ := borel N
  have : BorelSpace N := ⟨rfl⟩
  have h0 : e.extend (𝓠 m) '' A = (e.extend (𝓠 m)).target ∩ (e.extend (𝓠 m)).symm ⁻¹' A := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(e.extend (𝓠 m)).map_source (by rw [e.extend_source]; exact hA hx), by rw [mem_preimage, e.extend_left_inv (hA hx)]; exact hx⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, h2, (e.extend (𝓠 m)).right_inv h1⟩
  rw [h0]
  have h := (continuousOn_iff_continuous_domRestrict.1 (e.continuousOn_extend_symm (I := 𝓠 m))).measurable hAm
  have h1 := (ManifoldForm.measurableSet_extend_target e).subtype_image h
  convert h1 using 1
  ext u
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨u, h1⟩, h2, rfl⟩
  · rintro ⟨⟨v, hv⟩, h2, rfl⟩; exact ⟨hv, h2⟩

/-- **The integral over a part `A` of a sheet `N`** which lies in one corner chart of `N` and is mapped injectively into the domain of one chart `e` of
`M`: if the values of `ω` on the frames of `N` are those of `η` on their images, and the positive frames of `N` are those with positive image, then
`∫_A ω|(N, o) = ∫_{f(A)} η`. -/
theorem chartInteg_eq_chartMass (hn : 0 < n) (hN : X.PObj.IsSubmanifoldOfDim N n) (hcs : (subPolyfold hN.1.isSubMPolyfold).HasCornerStructureOfDim n)
    (c : X.PObj.GraphChart n N) (oN : X.PObj.SubmanifoldOrientation N n) (w : Ω)
    (b : Basis (Fin n) ℝ F) (o : TangentOrientation I M n) (η : ManifoldForm I M n)
    (κ : CornerCoords (subPolyfold hN.1.isSubMPolyfold) n) {A : Set N} (hA : A ⊆ κ.s) (hAm : MeasurableSet[borel N] A)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I ∞ M) (hAe : ∀ y ∈ A, h (f y.1) ∈ e.source)
    (hinj : ∀ y ∈ A, ∀ y' ∈ A, f y.1 = f y'.1 → y = y')
    (hev : ∀ y ∈ A, ∀ v : Fin n → X.PObj.TangentSpace, (∀ i, v i ∈ X.PObj.submanifoldTangent N y.1) →
      𝓕.ev w v = valueAt η (h (f y.1)) (fun i => imageVec h hf (v i)))
    (hor : ∀ y ∈ A, ∀ v : Fin n → X.PObj.TangentSpace, (∀ i, v i ∈ X.PObj.submanifoldTangent N y.1) →
      (v ∈ oN.frames y.1 ↔ IsPositiveBasis (tangentOrToModel (o (h (f y.1)))) (fun i => imageVec h hf (v i)))) :
    𝓕.chartInteg c w oN.tangent (Subtype.val '' A) = chartMass b o η e ((fun y => h (f y)) '' (Subtype.val '' A)) := by
  classical
  set ext := κ.toQuadrantChart.extend (𝓠 n) with hext
  have hAs : A ⊆ κ.toQuadrantChart.source := hA
  have hleft : ∀ y ∈ A, ext.symm (ext y) = y := fun y hy => κ.toQuadrantChart.extend_left_inv (I := 𝓠 n) (hA hy)
  have hm : MeasurableSet (ext '' A) := measurableSet_extend_image _ hAs hAm
  rw [𝓕.chartInteg_eq_setIntegral_corner (hcs := hcs) hN c oN w κ hA hm]
  choose D hD hDv using fun y : A => exists_hasFDerivWithinAt_corner h hf hcs κ (hA y.2) he (hAe y.1 y.2)
  let D' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun u =>
    if hu : ext.symm u ∈ A then ((basisCoords b).symm : F →L[ℝ] EuclideanSpace ℝ (Fin n)).comp (D ⟨_, hu⟩) else 0
  let W : EuclideanSpace ℝ (Fin n) → Fin n → F := fun u i =>
    if hu : ext.symm u ∈ A then imageVec h hf (incFrame hcs κ (hA hu) (unitVec n i)) else 0
  have hmem : ∀ u ∈ ext '' A, ext.symm u ∈ A := by
    rintro _ ⟨y, hy, rfl⟩; rw [hleft y hy]; exact hy
  have hr : ext '' A ⊆ range (𝓠 n) := by
    rintro _ ⟨y, -, rfl⟩
    rw [hext, OpenPartialHomeomorph.extend_coe]; exact mem_range_self _
  have key := chartMass_image_eq b o η (e := e) (A := ext '' A) (G := fun u => h (f (ext.symm u).1)) (W := W) (D := D') hn hm
    (fun u hu => hAe _ (hmem u hu)) ?_ ?_ ?_
  · have himg : (fun u => h (f (ext.symm u).1)) '' (ext '' A) = (fun y => h (f y)) '' (Subtype.val '' A) := by
      rw [image_image, image_image]
      exact image_congr fun y hy => by rw [hleft y hy]
    rw [← himg, key]
    refine setIntegral_congr_fun hm fun u hu => ?_
    have hu' := hmem u hu
    have hv : ∀ i, incFrame hcs κ (hA hu') (unitVec n i) ∈ X.PObj.submanifoldTangent N (ext.symm u).1 := fun i => incFrame_mem hN.1 κ (hA hu') _
    have hW : W u = fun i => imageVec h hf (incFrame hcs κ (hA hu') (unitVec n i)) := funext fun i => dif_pos hu'
    simp only [EpGroupoid.FormEval.cornerDensity]
    rw [dif_pos (hA hu')]
    unfold signedValue
    rw [hW, frameSign_eq_ite, hev _ hu' _ hv]
    congr 1
    exact if_congr (hor _ hu' _ hv) rfl rfl
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ hyy
    simp only [hleft y hy, hleft y' hy'] at hyy
    rw [hinj y hy y' hy' (h.injective hyy)]
  · rintro _ ⟨y, hy, rfl⟩
    have h1 : D' (ext y) = ((basisCoords b).symm : F →L[ℝ] EuclideanSpace ℝ (Fin n)).comp (D ⟨y, hy⟩) := by
      have : ∀ z (hz : z ∈ A), z = y → D ⟨z, hz⟩ = D ⟨y, hy⟩ := by rintro _ _ rfl; rfl
      rw [show D' (ext y) = _ from dif_pos (hmem _ ⟨y, hy, rfl⟩), this _ _ (hleft y hy)]
    rw [h1]
    exact ((basisCoords b).symm.hasFDerivAt.comp_hasFDerivWithinAt _ (hD ⟨y, hy⟩)).mono hr
  · intro u hu i
    have hu' := hmem u hu
    rw [show W u i = _ from dif_pos hu', show D' u = _ from dif_pos hu', hDv ⟨_, hu'⟩]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

end Sheet

end GWMemoir.General
