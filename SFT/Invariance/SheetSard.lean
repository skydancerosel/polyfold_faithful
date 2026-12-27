import GWMemoir.General.ConstantIntegralSheet
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Compactness.Lindelof

/-!
# Regular values of a smooth map on a sheet

HWZ, *Polyfold and Fredholm Theory*, Definition 9.3.6 (the sheets of a tame branched ep⁺-subgroupoid are manifolds with boundary with corners); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15.

Let `N` be a `k`-dimensional sheet with a corner structure in an M-polyfold `X`, and `f : X → E` an sc-smooth map into a vector space with `k ≤ dim E`.

* `addHaar_image_eq_zero_of_not_surjective`: for a map on a subset of `ℝᵏ`, `k ≤ dim E`, the image of the points where the derivative is not onto is a null set;
* **`exists_null_of_sheet`**: every point of `N` has a neighbourhood `V` and a null set `Z ⊆ E` such that at the points `y ∈ N ∩ V` with `f(y) ∉ Z` the dimension of `N` is `dim E`, and `y` is isolated in `{z ∈ N | f(z) = f(y)}`.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The easy case of Sard's theorem**, `k ≤ dim E`: the image of a set of points where the derivative is not onto is a null set. -/
theorem addHaar_image_eq_zero_of_not_surjective [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {k : ℕ} (hk : k ≤ finrank ℝ E) {F : EuclideanSpace ℝ (Fin k) → E} {S : Set (EuclideanSpace ℝ (Fin k))}
    {D : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) →L[ℝ] E} (hD : ∀ u ∈ S, HasFDerivWithinAt F (D u) S u) (hs : ∀ u ∈ S, ¬ Surjective (D u)) : μ (F '' S) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E, Injective j := by
    refine Module.Free.exists_linearMap_injective_of_linearIndependent_of_rank_le (finBasis ℝ E).linearIndependent ?_
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin, Cardinal.mk_fin]
    exact_mod_cast hk
  obtain ⟨p, hp⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hj)
  have hp' : ∀ u, p (j u) = u := fun u => LinearMap.congr_fun hp u
  let P := LinearMap.toContinuousLinearMap p
  have h1 : F '' S = (F ∘ P) '' (j '' S) := by
    rw [image_image]
    exact image_congr fun u _ => (congrArg F (hp' u)).symm
  rw [h1]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fun w => (D (P w)).comp P) ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    have h2 : P (j u) = u := hp' u
    refine HasFDerivWithinAt.comp (t := S) _ (by rw [h2]; exact hD u hu) P.hasFDerivWithinAt ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (show P (j v) = v from hp' v).symm ▸ hv
  · rintro _ ⟨u, hu, rfl⟩
    have h2 : P (j u) = u := hp' u
    by_contra h3
    refine hs u hu fun w => ?_
    have h4 : Surjective ((D (P (j u))).comp P) := by
      exact ((LinearMap.equivOfDetNeZero (((D (P (j u))).comp P : E →L[ℝ] E) : E →ₗ[ℝ] E) h3).surjective)
    obtain ⟨v, hv⟩ := h4 w
    exact ⟨P v, by rw [← hv, h2]; rfl⟩

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}

/-- **Regular values on a sheet.** Near each point `x` of a `k`-dimensional sheet `N`, `k ≤ dim E`, there is a null set `Z ⊆ E`, such that at the points `y ∈ N` with `f(y) ∉ Z` the map `f` is a local diffeomorphism of `N`: so `k = dim E`, and `y` is isolated in its fibre. -/
theorem exists_null_of_sheet [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {f : X → ULift.{u} E} (hf : P.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, E) E Homeomorph.ulift.{u}) f) {N : Set X} [ParacompactSpace N] {k : ℕ} {hY : P.IsSubMPolyfold N}
    (hcs : (subPolyfold hY).HasCornerStructureOfDim k) (hk : k ≤ finrank ℝ E) {x : X} (hx : x ∈ N) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ Z : Set E, μ Z = 0 ∧ ∀ y ∈ N, y ∈ V → (f y).down ∉ Z → k = finrank ℝ E ∧ ∀ᶠ z in 𝓝 y, z ∈ N → f z = f y → z = y := by
  classical
  obtain ⟨κ, hκ⟩ := hcs.exists_cornerCoords ⟨x, hx⟩
  obtain ⟨V, hV, hVκ⟩ := isOpen_induced_iff.1 κ.isOpen_s
  set ext := κ.toQuadrantChart.extend (𝓠 k) with hext
  let G : EuclideanSpace ℝ (Fin k) → E := fun u => (f (ext.symm u).1).down
  have hd : ∀ y : N, y ∈ κ.s → ∃ D : EuclideanSpace ℝ (Fin k) →L[ℝ] E, HasFDerivWithinAt G D (range (𝓠 k)) (ext y) := fun y hy => by
    obtain ⟨D, hD, -⟩ := exists_hasFDerivWithinAt_corner (I := 𝓘(ℝ, E)) (M := E) Homeomorph.ulift.{u} hf hcs κ hy (e := OpenPartialHomeomorph.refl E) (IsManifold.subset_maximalAtlas rfl) (mem_univ _)
    exact ⟨D, hD⟩
  choose D hD using hd
  have hleft : ∀ y ∈ κ.s, ext.symm (ext y) = y := fun y hy => κ.toQuadrantChart.extend_left_inv (I := 𝓠 k) hy
  have hrg : ∀ y, ext y ∈ range (𝓠 k) := fun y => by rw [hext, OpenPartialHomeomorph.extend_coe]; exact mem_range_self _
  let S : Set (EuclideanSpace ℝ (Fin k)) := {u | ∃ (y : N) (hy : y ∈ κ.s), ext y = u ∧ ¬ Surjective (D y hy)}
  let D' : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) →L[ℝ] E := fun u => if hu : ext.symm u ∈ κ.s then D _ hu else 0
  have hD' : ∀ y (hy : y ∈ κ.s), D' (ext y) = D y hy := fun y hy => by
    have h1 : ∀ (z : N) (hz : z ∈ κ.s), z = y → D z hz = D y hy := by rintro z hz rfl; rfl
    have h2 : ext.symm (ext y) ∈ κ.s := by rw [hleft y hy]; exact hy
    exact (dif_pos h2).trans (h1 _ _ (hleft y hy))
  refine ⟨V, hV, (hVκ.symm ▸ hκ : (⟨x, hx⟩ : N) ∈ Subtype.val ⁻¹' V), G '' S, addHaar_image_eq_zero_of_not_surjective μ hk (D := D') ?_ ?_, fun y hy hyV hyZ => ?_⟩
  · rintro _ ⟨y, hy, rfl, -⟩
    rw [hD' y hy]
    exact (hD y hy).mono (by rintro _ ⟨z, -, rfl, -⟩; exact hrg z)
  · rintro _ ⟨y, hy, rfl, h⟩
    rwa [hD' y hy]
  · have hyκ : (⟨y, hy⟩ : N) ∈ κ.s := hVκ ▸ (hyV : (⟨y, hy⟩ : N) ∈ Subtype.val ⁻¹' V)
    have hGy : ∀ z : N, z ∈ κ.s → G (ext z) = (f z.1).down := fun z hz => congrArg (fun w : N => (f w.1).down) (hleft z hz)
    have hsurj : Surjective (D _ hyκ) := by
      by_contra h
      exact hyZ ⟨_, ⟨_, hyκ, rfl, h⟩, hGy _ hyκ⟩
    have hke : k = finrank ℝ E := le_antisymm hk (by
      have h1 := LinearMap.finrank_le_finrank_of_surjective (f := (D _ hyκ : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E)) hsurj
      rwa [finrank_euclideanSpace_fin] at h1)
    refine ⟨hke, ?_⟩
    have hinj : Injective (D _ hyκ : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_euclideanSpace_fin, ← hke])).2 hsurj
    obtain ⟨C, -, hC⟩ := (D _ hyκ : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
    have h2 : ∀ᶠ u in 𝓝[range (𝓠 k) \ {ext ⟨y, hy⟩}] ext ⟨y, hy⟩, G u ≠ G (ext ⟨y, hy⟩) := (hD _ hyκ).eventually_ne ⟨C, hC⟩
    have h3 : Tendsto ext (𝓝 ⟨y, hy⟩) (𝓝 (ext ⟨y, hy⟩)) := κ.toQuadrantChart.continuousAt_extend (I := 𝓠 k) hyκ
    have h4 : ∀ᶠ z : N in 𝓝 ⟨y, hy⟩, f z.1 = f y → z.1 = y := by
      filter_upwards [h3.eventually (eventually_nhdsWithin_iff.1 h2), κ.isOpen_s.mem_nhds hyκ] with z h5 h6 h7
      by_contra h8
      refine h5 ⟨hrg z, fun h9 => h8 ?_⟩ ((hGy z h6).trans ((congrArg ULift.down h7).trans (hGy _ hyκ).symm))
      have h10 := congrArg ext.symm (h9 : ext z = ext ⟨y, hy⟩)
      rw [hleft z h6, hleft _ hyκ] at h10
      exact congrArg Subtype.val h10
    exact eventually_nhdsWithin_iff.1 ((eventually_nhds_subtype_iff N ⟨y, hy⟩ fun z => f z = f y → z = y).1 h4)

end SFT
