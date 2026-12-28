import SFT.Invariance.SheetRegular
import SFT.Invariance.FaceCoordinates
import Polyfold.Chapter9.EndFaceChartPairs
import Polyfold.Vendor.MilnorSard.Sard

/-!
# Sard's theorem on a sheet of any dimension

Milnor, *Topology from the Differentiable Viewpoint*, §3; HWZ, *Polyfold and Fredholm Theory*, Definition 9.3.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15.

Let `N` be a `k`-dimensional sheet with a corner structure in an M-polyfold `X`, and `f : X → V` an sc-smooth map into a vector space. There is no condition on `k`.

* **`exists_null_surjOn`**: near every point of `N` the values of `f` at the points `y` of `N` with `d_X(y) = 0` at which `Tf` does not map `T_yN` onto `V` form a null set.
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
  {N : Set X} [ParacompactSpace N] {k : ℕ} {hY : P.IsSubMPolyfold N} (hcs : (subPolyfold hY).HasCornerStructureOfDim k)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : X → ULift.{u} V} (hf : P.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, V) V Homeomorph.ulift.{u}) f)

/-- The parameters of the points of a chart of `N` in corner coordinates which lie on no face. -/
def inSet (κ : CornerCoords (subPolyfold hY) k) : Set (EuclideanSpace ℝ (Fin k)) := {u | u ∈ (κ.toQuadrantChart.extend (𝓠 k)).target ∧ ∀ j, 0 < u j}

theorem isOpen_inSet (κ : CornerCoords (subPolyfold hY) k) : IsOpen (inSet κ) := by
  have e : inSet κ = ((𝓠 k).symm ⁻¹' κ.toQuadrantChart.target) ∩ {u | ∀ j, 0 < u j} := by
    ext u
    simp only [inSet, mem_ofPred_eq, mem_inter_iff, mem_preimage, OpenPartialHomeomorph.extend_target]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, ⟨⟨u, fun j => (h2 j).le⟩, rfl⟩⟩, h2⟩
  rw [e]
  refine (κ.toQuadrantChart.open_target.preimage (𝓠 k).continuous_symm).inter ?_
  rw [show {u : EuclideanSpace ℝ (Fin k) | ∀ j, 0 < u j} = ⋂ j, {u | 0 < u j} from by ext; simp]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop)

include hf in
/-- `f` is smooth in corner coordinates off the faces. -/
theorem contDiffOn_inSet (κ : CornerCoords (subPolyfold hY) k) : ContDiffOn ℝ ∞ (fun u => (f ((κ.toQuadrantChart.extend (𝓠 k)).symm u).1).down) (inSet κ) := by
  have hG := hf.comp (subPolyfold_inclusion_isScSmooth hY)
  have hφ := isChart_manifoldChart (I := 𝓘(ℝ, V)) (M := V) Homeomorph.ulift.{u} (e := OpenPartialHomeomorph.refl V) (IsManifold.subset_maximalAtlas (n := ∞) rfl)
  set φ := manifoldChart 𝓘(ℝ, V) (M := V) Homeomorph.ulift.{u} (OpenPartialHomeomorph.refl V)
  have := κ.isCornerChart.finiteDimensional
  have : FiniteDimensional ℝ (φ.model.E 0) := inferInstanceAs (FiniteDimensional ℝ V)
  have hso := TangentPre.isOpen_fdom hG κ.χ φ
  have hU := relOpen_image_fdom κ.isCornerChart inter_subset_left hso
  have hsc : IsScSmooth (κ.χ '' TangentPre.fdom κ.χ (f ∘ Subtype.val) φ) (φ ∘ (f ∘ Subtype.val) ∘ κ.χ.symm) :=
    (TangentPre.isScSmoothRetractMap_coord hG κ.isChart hφ subset_rfl hso).comp_isScSmooth (ScRetraction.id hU) (image_id _)
  have hcd := contDiffOn_of_finiteDim hU.isScDomain hsc
  have haff : ContDiff ℝ ∞ κ.aff := by
    have : κ.aff = fun y => κ.lin y + κ.aff 0 := funext κ.aff_eq
    rw [this]
    exact κ.lin.contDiff.add contDiff_const
  refine (hcd.comp haff.contDiffOn fun u hu => ?_).congr fun u hu => ?_
  · obtain ⟨h1, h2⟩ := κ.symm_mem_and_aff_eq hu.1
    exact ⟨_, ⟨κ.s_subset h1, mem_univ _⟩, h2.symm⟩
  · obtain ⟨h1, h2⟩ := κ.symm_mem_and_aff_eq hu.1
    simp only [Function.comp_apply]
    rw [h2, κ.χ.symm_apply_apply (κ.s_subset h1)]
    rfl

include hcs in
/-- **Sard's theorem on a sheet.** Near each point `x` of a `k`-dimensional sheet `N` there is a null set `Z ⊆ V` such that at the points `y ∈ N` with `d_X(y) = 0` and `f(y) ∉ Z` the derivative of `f` maps `T_yN` onto `V`. -/
theorem exists_null_surjOn [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (hN : P.IsSmoothSubmanifold N) {x : X} (hx : x ∈ N) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∃ Z : Set V, μ Z = 0 ∧ ∀ y ∈ N, y ∈ O → P.degIndex y = 0 → (f y).down ∉ Z → imageVec Homeomorph.ulift.{u} hf '' P.submanifoldTangent N y = univ := by
  obtain ⟨κ, hκ⟩ := hcs.exists_cornerCoords ⟨x, hx⟩
  obtain ⟨O, hO, hOκ⟩ := isOpen_induced_iff.1 κ.isOpen_s
  set ext := κ.toQuadrantChart.extend (𝓠 k) with hext
  let G : EuclideanSpace ℝ (Fin k) → V := fun u => (f (ext.symm u).1).down
  refine ⟨O, hO, (hOκ.symm ▸ hκ : (⟨x, hx⟩ : N) ∈ Subtype.val ⁻¹' O), _, MilnorSard.sard μ (isOpen_inSet κ) (contDiffOn_inSet hf κ), fun y hy hyO hy0 hyZ => ?_⟩
  have hyκ : (⟨y, hy⟩ : N) ∈ κ.s := hOκ ▸ (hyO : (⟨y, hy⟩ : N) ∈ Subtype.val ⁻¹' O)
  have h0 : (subPolyfold hY).degIndex ⟨y, hy⟩ = 0 := Nat.eq_zero_of_le_zero ((lemma_2_4_6 hY ⟨y, hy⟩).trans_eq hy0)
  have h1 : ext ⟨y, hy⟩ ∈ inSet κ := by
    refine ⟨ext.map_source (by rw [hext, κ.toQuadrantChart.extend_source]; exact hyκ), fun j => ?_⟩
    have e1 : ext ⟨y, hy⟩ = WithLp.toLp 2 (κ.coord ⟨y, hy⟩) := by
      rw [hext, OpenPartialHomeomorph.extend_coe, Function.comp_apply, κ.toQuadrantChart_apply]
      exact CornerCoords.quadrant_right_inv fun i => κ.coord_nonneg hyκ i
    rw [e1]
    refine lt_of_le_of_ne (κ.coord_nonneg hyκ j) fun h => ?_
    rw [κ.degIndex_eq_card hyκ, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 (Finset.mem_univ j) h.symm
  obtain ⟨D, hD, hDv⟩ := exists_deriv_incFrame hcs hf κ hyκ
  have h2 : HasFDerivAt G D (ext ⟨y, hy⟩) := hD.hasFDerivAt (Filter.mem_of_superset ((isOpen_inSet κ).mem_nhds h1) fun u hu => ⟨⟨u, fun j => (hu.2 j).le⟩, rfl⟩)
  have h3 : Surjective D := by
    by_contra h
    refine hyZ ⟨ext ⟨y, hy⟩, ⟨h1, ?_⟩, congrArg (fun w : N => (f w.1).down) (κ.toQuadrantChart.extend_left_inv (I := 𝓠 k) hyκ)⟩
    change ¬ Surjective (fderiv ℝ G _)
    rwa [h2.fderiv]
  refine eq_univ_of_forall fun w => ?_
  obtain ⟨v, hv⟩ := h3 w
  exact ⟨_, incFrame_mem hN κ hyκ v, (hDv v).trans hv⟩

end SFT
