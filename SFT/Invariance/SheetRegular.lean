import SFT.Invariance.SheetSard
import Polyfold.Chapter9.BoundaryOrientation
import Polyfold.Chapter9.FaceChange

/-!
# Regular points of a smooth map on a sheet

HWZ, *Polyfold and Fredholm Theory*, Definition 9.3.6 and Definition 9.3.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15.

Let `N` be a `k`-dimensional sheet with a corner structure in an M-polyfold `X`, and `f : X → V` an sc-smooth map into a vector space. The derivative of `f` is `imageVec`, a map on the tangent vectors of `X`.

* `exists_incFrame_eq`: every tangent vector of `N` is given by a vector of `ℝᵏ` in corner coordinates;
* `exists_deriv_incFrame`: the derivative of `f` in corner coordinates;
* `imageVec_eq_of_eventually_comp`: the chain rule along `N`, if `f₂ = g ∘ f₁` holds on `N` near `y` only;
* **`exists_null_injOn`**: near every point of `N` the values at which `Tf` is not injective on `T_yN` form a null set, if `k ≤ dim V`;
* **`exists_null_injOn_boundary`**: the same for `Tf` on `T_y∂N` at the points `y` with `d_N(y) = 1`, if `k = dim V + 1`;
* `eventually_eq_of_injOn`: a point where `Tf` is injective on `T_yN` is isolated in its fibre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module Polyfold Polyfold.MPolyfold GWMemoir GWMemoir.General

local notation "𝓠" => modelWithCornersEuclideanQuadrant

noncomputable section

namespace SFT

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}

section Coord

variable {N : Set X} [ParacompactSpace N] {k : ℕ} {hY : P.IsSubMPolyfold N} (hcs : (subPolyfold hY).HasCornerStructureOfDim k)

include hcs in
/-- **Every tangent vector of `N` is `Tι(v)`** in corner coordinates. -/
theorem exists_incFrame_eq (hN : P.IsSubmanifoldOfDim N k) (κ : CornerCoords (subPolyfold hY) k) {y : N} (hy : y ∈ κ.s) {α : P.TangentSpace} (hα : α ∈ P.submanifoldTangent N y.1) : ∃ v, incFrame hcs κ hy v = α := by
  obtain ⟨φ, hφ, hyφ⟩ := P.exists_isChart_mem_source y.1
  set d := (hN.1.data y.2).toSubData
  have hyσ : y ∈ (subChart d hφ y).source := d.mem_shrink φ y.2 (hN.1.mem_data_V y.2) hyφ
  have hz : κ.χ.model.E.toBase 1 (levelLift κ.χ 1 y) = κ.χ y := (subPolyfold hY).toBase_levelLift κ.isChart (κ.s_subset hy) (levelVal_mem (hcs.levelOne y))
  set D := modelDeriv κ hφ d y (levelLift κ.χ 1 y)
  have hinj : Injective D := modelDeriv_injective κ hφ d y hy hyσ hz
  obtain ⟨M, hM, hfin⟩ := exists_submodule_chartTangent hφ hN.1 y.2 hyφ
  have hr : LinearMap.range (D : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] φ.model.E 0) ≤ M := by
    rintro _ ⟨v, rfl⟩
    rw [← SetLike.mem_coe, hM]
    exact modelDeriv_mem_chartTangent (hcs := hcs) hN.1 κ hy v hφ hyφ
  have h1 : LinearMap.range (D : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] φ.model.E 0) = M := by
    refine Submodule.eq_of_le_of_finrank_eq hr ?_
    rw [LinearMap.finrank_range_of_inj (show Injective (D : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] φ.model.E 0) from hinj), finrank_euclideanSpace_fin, finrank_chartTangent hφ (hN.2 y.1 y.2) hN.1 hyφ hM]
  have h2 : chartVec hφ α ∈ (M : Set (φ.model.E 0)) := by rw [hM]; exact ⟨α, hα, rfl⟩
  rw [← h1] at h2
  obtain ⟨v, hv⟩ := h2
  refine ⟨v, chartVec_injOn hφ hyφ (levelVal_tangentProj_incFrame κ hy v) hα.1 ?_⟩
  rw [chartVec_incFrame (hcs := hcs) κ hy v hφ d y hyσ]
  exact hv

variable {hcs}

/-- `Tι` is injective. -/
theorem incFrame_injective (hN : P.IsSmoothSubmanifold N) (κ : CornerCoords (subPolyfold hY) k) {y : N} (hy : y ∈ κ.s) : Injective (incFrame hcs κ hy) := by
  obtain ⟨φ, hφ, hyφ⟩ := P.exists_isChart_mem_source y.1
  set d := (hN.data y.2).toSubData
  have hyσ : y ∈ (subChart d hφ y).source := d.mem_shrink φ y.2 (hN.mem_data_V y.2) hyφ
  have hz : κ.χ.model.E.toBase 1 (levelLift κ.χ 1 y) = κ.χ y := (subPolyfold hY).toBase_levelLift κ.isChart (κ.s_subset hy) (levelVal_mem (hcs.levelOne y))
  intro v w h
  refine modelDeriv_injective κ hφ d y hy hyσ hz ?_
  rw [← chartVec_incFrame (hcs := hcs) κ hy v hφ d y hyσ, ← chartVec_incFrame (hcs := hcs) κ hy w hφ d y hyσ, h]

/-- At a point of the face `{uₗ = 0}` the vectors of `T_y∂N` have `vₗ = 0`. -/
theorem apply_eq_zero_of_incFrame_mem {m : ℕ} {hcs : (subPolyfold hY).HasCornerStructureOfDim (m + 1)} (hN : P.IsSubmanifoldOfDim N (m + 1)) (ht : P.HasTameInducedStructure N) (κ : CornerCoords (subPolyfold hY) (m + 1)) {l : Fin (m + 1)} {y : N}
    (hy : y ∈ κ.facePiece l) (hyl : κ.coord y l = 0) {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : incFrame hcs κ hy.1 v ∈ P.boundaryCarrier (P.submanifoldTangent N y.1)) : v l = 0 := by
  have h1 : P.IsReducedVec y.1 (incFrame hcs κ hy.1 v) := by
    have h2 := hv.2
    unfold IsReducedTangent at h2
    rwa [levelVal_tangentProj_incFrame κ hy.1 v] at h2
  obtain ⟨c⟩ := P.nonempty_presentedChart y.1
  set d := (hN.1.data y.2).toSubData
  have hyσ : y ∈ (subChart d c.isChart y).source := d.mem_shrink c.φ y.2 (hN.1.mem_data_V y.2) c.mem_source
  have hvec : ∀ w, c.vec (incFrame hcs κ hy.1 w) = modelDeriv κ c.isChart d y (levelLift κ.χ 1 y) w := fun w => chartVec_incFrame (hcs := hcs) κ hy.1 w c.isChart d y hyσ
  have h3 : 0 ≤ v l := (isInwardVec_incFrame_iff hcs hN ht κ hy hyl v).1 ((isInwardVec_iff c (levelVal_tangentProj_incFrame κ hy.1 v)).2 (c.red_subset_cone (h1 c)))
  have h4 : 0 ≤ (-v) l := (isInwardVec_incFrame_iff hcs hN ht κ hy hyl (-v)).1 ((isInwardVec_iff c (levelVal_tangentProj_incFrame κ hy.1 (-v))).2 (by
    rw [hvec, map_neg, ← hvec]
    exact c.red_subset_cone (c.red.neg_mem (h1 c))))
  have h5 : (-v) l = -(v l) := rfl
  linarith

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : X → ULift.{u} V} (hf : P.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, V) V Homeomorph.ulift.{u}) f)

variable (hcs) in
/-- **The derivative of `f` in corner coordinates.** -/
theorem exists_deriv_incFrame (κ : CornerCoords (subPolyfold hY) k) {y : N} (hy : y ∈ κ.s) :
    ∃ D : EuclideanSpace ℝ (Fin k) →L[ℝ] V, HasFDerivWithinAt (fun u => (f ((κ.toQuadrantChart.extend (𝓠 k)).symm u).1).down) D (range (𝓠 k)) (κ.toQuadrantChart.extend (𝓠 k) y) ∧
      ∀ v, imageVec Homeomorph.ulift.{u} hf (incFrame hcs κ hy v) = D v := by
  obtain ⟨D, hD, h1⟩ := exists_hasFDerivWithinAt_corner (I := 𝓘(ℝ, V)) (M := V) Homeomorph.ulift.{u} hf hcs κ hy (e := OpenPartialHomeomorph.refl V) (IsManifold.subset_maximalAtlas rfl) (mem_univ _)
  refine ⟨D, hD, fun v => (h1 v).trans ?_⟩
  have h2 : chartAt V (Homeomorph.ulift.{u} (f y.1)) = OpenPartialHomeomorph.refl V := chartAt_self_eq
  rw [h2, chartChangeDeriv_self (mem_univ _)]
  rfl

/-- **The chain rule along `N`**: if `f₂ = g ∘ f₁` at the points of `N` near `y`, then `Tf₂ = Dg ∘ Tf₁` on `T_yN`. -/
theorem imageVec_eq_of_eventually_comp (hcs : (subPolyfold hY).HasCornerStructureOfDim k) (hN : P.IsSubmanifoldOfDim N k) {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {f' : X → ULift.{u} V'} (hf' : P.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, V') V' Homeomorph.ulift.{u}) f')
    {y : X} (hy : y ∈ N) {g : V → V'} {g' : V →L[ℝ] V'} (hg : HasFDerivAt g g' (f y).down) (h : ∀ᶠ z in 𝓝 y, z ∈ N → (f' z).down = g (f z).down) {α : P.TangentSpace} (hα : α ∈ P.submanifoldTangent N y) :
    imageVec Homeomorph.ulift.{u} hf' α = g' (imageVec Homeomorph.ulift.{u} hf α) := by
  obtain ⟨κ, hκ⟩ := hcs.exists_cornerCoords ⟨y, hy⟩
  obtain ⟨v, rfl⟩ := exists_incFrame_eq hcs hN κ hκ hα
  obtain ⟨D, hD, h1⟩ := exists_deriv_incFrame hcs hf κ hκ
  obtain ⟨D', hD', h1'⟩ := exists_deriv_incFrame hcs hf' κ hκ
  rw [h1, h1']
  have hs : (κ.toQuadrantChart.extend (𝓠 k)).symm (κ.toQuadrantChart.extend (𝓠 k) ⟨y, hy⟩) = ⟨y, hy⟩ := κ.toQuadrantChart.extend_left_inv hκ
  have h2 : HasFDerivWithinAt (fun u => g (f ((κ.toQuadrantChart.extend (𝓠 k)).symm u).1).down) (g'.comp D) (range (𝓠 k)) (κ.toQuadrantChart.extend (𝓠 k) ⟨y, hy⟩) :=
    HasFDerivAt.comp_hasFDerivWithinAt (f := fun u => (f ((κ.toQuadrantChart.extend (𝓠 k)).symm u).1).down) _ (by rw [hs]; exact hg) hD
  have h3 : ∀ᶠ u in 𝓝 (κ.toQuadrantChart.extend (𝓠 k) ⟨y, hy⟩), (f' ((κ.toQuadrantChart.extend (𝓠 k)).symm u).1).down = g (f ((κ.toQuadrantChart.extend (𝓠 k)).symm u).1).down := by
    have h4 : Tendsto (fun u => ((κ.toQuadrantChart.extend (𝓠 k)).symm u).1) (𝓝 (κ.toQuadrantChart.extend (𝓠 k) ⟨y, hy⟩)) (𝓝 y) := by
      have h5 := κ.toQuadrantChart.continuousAt_extend_symm (I := 𝓠 k) hκ
      have h6 := continuous_subtype_val.continuousAt.comp h5
      have h7 : (Subtype.val ∘ (κ.toQuadrantChart.extend (𝓠 k)).symm) (κ.toQuadrantChart.extend (𝓠 k) ⟨y, hy⟩) = y := congrArg Subtype.val hs
      unfold ContinuousAt at h6
      rwa [h7] at h6
    filter_upwards [h4.eventually h] with u hu
    exact hu (Subtype.property _)
  have h4 := h2.congr_of_eventuallyEq (nhdsWithin_le_nhds h3) h3.self_of_nhds
  have hu : UniqueDiffWithinAt ℝ (range (𝓠 k)) (κ.toQuadrantChart.extend (𝓠 k) ⟨y, hy⟩) := by
    rw [OpenPartialHomeomorph.extend_coe]; exact (𝓠 k).uniqueDiffWithinAt_image
  exact congrArg (fun T : EuclideanSpace ℝ (Fin k) →L[ℝ] V' => T v) (hu.eq hD' h4)

/-- **A point where `Tf` is injective on `T_yN` is isolated in its fibre.** -/
theorem eventually_eq_of_injOn (hcs : (subPolyfold hY).HasCornerStructureOfDim k) (hN : P.IsSubmanifoldOfDim N k) {y : X} (hy : y ∈ N) (h : InjOn (imageVec Homeomorph.ulift.{u} hf) (P.submanifoldTangent N y)) : ∀ᶠ z in 𝓝 y, z ∈ N → f z = f y → z = y := by
  obtain ⟨κ, hyκ⟩ := hcs.exists_cornerCoords ⟨y, hy⟩
  set ext := κ.toQuadrantChart.extend (𝓠 k) with hext
  obtain ⟨D, hD, h1⟩ := exists_deriv_incFrame hcs hf κ hyκ
  let G : EuclideanSpace ℝ (Fin k) → V := fun u => (f (ext.symm u).1).down
  have hleft : ∀ y ∈ κ.s, ext.symm (ext y) = y := fun y hy => κ.toQuadrantChart.extend_left_inv (I := 𝓠 k) hy
  have hrg : ∀ y, ext y ∈ range (𝓠 k) := fun y => by rw [hext, OpenPartialHomeomorph.extend_coe]; exact mem_range_self _
  have hGy : ∀ z : N, z ∈ κ.s → G (ext z) = (f z.1).down := fun z hz => congrArg (fun w : N => (f w.1).down) (hleft z hz)
  have hinj : Injective (D : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] V) := fun v w hvw => by
    refine incFrame_injective (hcs := hcs) hN.1 κ hyκ (h (incFrame_mem hN.1 κ hyκ v) (incFrame_mem hN.1 κ hyκ w) ?_)
    rw [h1, h1]
    exact hvw
  obtain ⟨C, -, hC⟩ := (D : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] V).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  have h2 : ∀ᶠ u in 𝓝[range (𝓠 k) \ {ext ⟨y, hy⟩}] ext ⟨y, hy⟩, G u ≠ G (ext ⟨y, hy⟩) := hD.eventually_ne ⟨C, hC⟩
  have h3 : Tendsto ext (𝓝 ⟨y, hy⟩) (𝓝 (ext ⟨y, hy⟩)) := κ.toQuadrantChart.continuousAt_extend (I := 𝓠 k) hyκ
  have h4 : ∀ᶠ z : N in 𝓝 ⟨y, hy⟩, f z.1 = f y → z.1 = y := by
    filter_upwards [h3.eventually (eventually_nhdsWithin_iff.1 h2), κ.isOpen_s.mem_nhds hyκ] with z h5 h6 h7
    by_contra h8
    refine h5 ⟨hrg z, fun h9 => h8 ?_⟩ ((hGy z h6).trans ((congrArg ULift.down h7).trans (hGy _ hyκ).symm))
    have h10 := congrArg ext.symm (h9 : ext z = ext ⟨y, hy⟩)
    rw [hleft z h6, hleft _ hyκ] at h10
    exact congrArg Subtype.val h10
  exact eventually_nhdsWithin_iff.1 ((eventually_nhds_subtype_iff N ⟨y, hy⟩ fun z => f z = f y → z = y).1 h4)

/-! ## Null sets -/

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- **Regular values on a sheet.** Near each point `x` of a `k`-dimensional sheet `N`, `k ≤ dim V`, there is a null set `Z ⊆ V` such that at the points `y ∈ N` with `f(y) ∉ Z` the dimension `k` is `dim V`, and `Tf` is injective on `T_yN`. -/
theorem exists_null_injOn (hcs : (subPolyfold hY).HasCornerStructureOfDim k) (hN : P.IsSubmanifoldOfDim N k) (hk : k ≤ finrank ℝ V) {x : X} (hx : x ∈ N) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∃ Z : Set V, μ Z = 0 ∧ ∀ y ∈ N, y ∈ O → (f y).down ∉ Z → k = finrank ℝ V ∧ InjOn (imageVec Homeomorph.ulift.{u} hf) (P.submanifoldTangent N y) := by
  classical
  obtain ⟨κ, hκ⟩ := hcs.exists_cornerCoords ⟨x, hx⟩
  obtain ⟨O, hO, hOκ⟩ := isOpen_induced_iff.1 κ.isOpen_s
  set ext := κ.toQuadrantChart.extend (𝓠 k) with hext
  let G : EuclideanSpace ℝ (Fin k) → V := fun u => (f (ext.symm u).1).down
  choose D hD hDv using fun (y : N) (hy : y ∈ κ.s) => exists_deriv_incFrame hcs hf κ hy
  have hleft : ∀ y ∈ κ.s, ext.symm (ext y) = y := fun y hy => κ.toQuadrantChart.extend_left_inv (I := 𝓠 k) hy
  have hrg : ∀ y, ext y ∈ range (𝓠 k) := fun y => by rw [hext, OpenPartialHomeomorph.extend_coe]; exact mem_range_self _
  let S : Set (EuclideanSpace ℝ (Fin k)) := {u | ∃ (y : N) (hy : y ∈ κ.s), ext y = u ∧ ¬ Surjective (D y hy)}
  let D' : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) →L[ℝ] V := fun u => if hu : ext.symm u ∈ κ.s then D _ hu else 0
  have hD' : ∀ y (hy : y ∈ κ.s), D' (ext y) = D y hy := fun y hy => by
    have h1 : ∀ (z : N) (hz : z ∈ κ.s), z = y → D z hz = D y hy := by rintro z hz rfl; rfl
    have h2 : ext.symm (ext y) ∈ κ.s := by rw [hleft y hy]; exact hy
    exact (dif_pos h2).trans (h1 _ _ (hleft y hy))
  refine ⟨O, hO, (hOκ.symm ▸ hκ : (⟨x, hx⟩ : N) ∈ Subtype.val ⁻¹' O), G '' S, addHaar_image_eq_zero_of_not_surjective μ hk (D := D') ?_ ?_, fun y hy hyO hyZ => ?_⟩
  · rintro _ ⟨y, hy, rfl, -⟩
    rw [hD' y hy]
    exact (hD y hy).mono (by rintro _ ⟨z, -, rfl, -⟩; exact hrg z)
  · rintro _ ⟨y, hy, rfl, h⟩
    rwa [hD' y hy]
  · have hyκ : (⟨y, hy⟩ : N) ∈ κ.s := hOκ ▸ (hyO : (⟨y, hy⟩ : N) ∈ Subtype.val ⁻¹' O)
    have hsurj : Surjective (D _ hyκ) := by
      by_contra h
      exact hyZ ⟨_, ⟨_, hyκ, rfl, h⟩, congrArg (fun w : N => (f w.1).down) (hleft _ hyκ)⟩
    have hke : k = finrank ℝ V := le_antisymm hk (by
      have h1 := LinearMap.finrank_le_finrank_of_surjective (f := (D _ hyκ : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] V)) hsurj
      rwa [finrank_euclideanSpace_fin] at h1)
    have hinj : Injective (D _ hyκ : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] V) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_euclideanSpace_fin, ← hke])).2 hsurj
    refine ⟨hke, fun α hα β hβ h => ?_⟩
    obtain ⟨v, rfl⟩ := exists_incFrame_eq hcs hN κ hyκ hα
    obtain ⟨w, rfl⟩ := exists_incFrame_eq hcs hN κ hyκ hβ
    rw [hDv, hDv] at h
    rw [show v = w from hinj h]

/-- **Regular values on the boundary of a sheet.** Near each point `x` of a sheet `N` of dimension `dim V + 1` there is a null set `Z ⊆ V` such that at the points `y ∈ N` with `d_N(y) = 1` and `f(y) ∉ Z` the map `Tf` is injective on `T_y∂N`. -/
theorem exists_null_injOn_boundary {m : ℕ} (hcs : (subPolyfold hY).HasCornerStructureOfDim (m + 1)) (hN : P.IsSubmanifoldOfDim N (m + 1)) (ht : P.HasTameInducedStructure N) (hk : m = finrank ℝ V) {x : X} (hx : x ∈ N) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∃ Z : Set V, μ Z = 0 ∧ ∀ y ∈ P.boundaryStratum N, y ∈ O → (f y).down ∉ Z → InjOn (imageVec Homeomorph.ulift.{u} hf) (P.boundaryCarrier (P.submanifoldTangent N y)) := by
  classical
  obtain ⟨κ, hκ⟩ := hcs.exists_cornerCoords ⟨x, hx⟩
  obtain ⟨O, hO, hOκ⟩ := isOpen_induced_iff.1 κ.isOpen_s
  set ext := κ.toQuadrantChart.extend (𝓠 (m + 1)) with hext
  let G : EuclideanSpace ℝ (Fin (m + 1)) → V := fun u => (f (ext.symm u).1).down
  choose D hD hDv using fun (y : N) (hy : y ∈ κ.s) => exists_deriv_incFrame hcs hf κ hy
  have hrg : ∀ y, ext y ∈ range (𝓠 (m + 1)) := fun y => by rw [hext, OpenPartialHomeomorph.extend_coe]; exact mem_range_self _
  let S : Fin (m + 1) → Set (EuclideanSpace ℝ (Fin m)) := fun l => {u | ∃ hu : u ∈ κ.faceSet l, ¬ Surjective ((D _ (CornerCoords.facePt_mem_s hu)).comp (Polyfold.faceEmbedding l))}
  let D' : Fin (m + 1) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] V := fun l u => if hu : u ∈ κ.faceSet l then (D _ (CornerCoords.facePt_mem_s hu)).comp (Polyfold.faceEmbedding l) else 0
  refine ⟨O, hO, (hOκ.symm ▸ hκ : (⟨x, hx⟩ : N) ∈ Subtype.val ⁻¹' O), ⋃ l, (G ∘ Polyfold.faceEmbedding l) '' S l, measure_iUnion_null fun l => addHaar_image_eq_zero_of_not_surjective μ hk.le (D := D' l) ?_ ?_, fun y hy hyO hyZ => ?_⟩
  · rintro u ⟨hu, -⟩
    rw [show D' l u = _ from dif_pos hu]
    have h1 := hD _ (CornerCoords.facePt_mem_s hu)
    rw [CornerCoords.extend_facePt hu] at h1
    refine h1.comp u (Polyfold.faceEmbedding l).hasFDerivWithinAt ?_
    rintro w ⟨hw, -⟩
    rw [← CornerCoords.extend_facePt hw]
    exact hrg _
  · rintro u ⟨hu, h⟩
    rwa [show D' l u = _ from dif_pos hu]
  · have hyκ : (⟨y, hy.1⟩ : N) ∈ κ.s := hOκ ▸ (hyO : (⟨y, hy.1⟩ : N) ∈ Subtype.val ⁻¹' O)
    obtain ⟨l, u, hu, huy⟩ := exists_facePt_of_mem_boundaryStratum hN.1 ht κ hyκ hy
    have hyu : y = (κ.facePt l u).1 := (congrArg Subtype.val huy).symm
    subst hyu
    have hyp := CornerCoords.facePt_mem_facePiece hu
    have hsurj : Surjective ((D _ hyp.1).comp (Polyfold.faceEmbedding l)) := by
      by_contra h
      exact hyZ (mem_iUnion.2 ⟨l, u, ⟨hu, h⟩, rfl⟩)
    have hinj : Injective ((D _ hyp.1).comp (Polyfold.faceEmbedding l) : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] V) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_euclideanSpace_fin, ← hk])).2 hsurj
    have key : ∀ α ∈ P.boundaryCarrier (P.submanifoldTangent N (κ.facePt l u).1), ∃ w, incFrame hcs κ hyp.1 (Polyfold.faceEmbedding l w) = α := fun α hα => by
      obtain ⟨v, rfl⟩ := exists_incFrame_eq hcs hN κ hyp.1 hα.1
      have h1 := apply_eq_zero_of_incFrame_mem hN ht κ hyp (CornerCoords.coord_facePt_self hu) hα
      refine ⟨WithLp.toLp 2 fun j => v (l.succAbove j), congrArg _ ?_⟩
      ext j
      rcases Fin.eq_self_or_eq_succAbove l j with rfl | ⟨i, rfl⟩
      · rw [h1]; simp
      · simp
    intro α hα β hβ h
    obtain ⟨v, rfl⟩ := key α hα
    obtain ⟨w, rfl⟩ := key β hβ
    rw [hDv, hDv] at h
    rw [show v = w from hinj h]

end Coord

end SFT
