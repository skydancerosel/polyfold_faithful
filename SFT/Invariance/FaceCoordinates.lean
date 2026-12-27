import SFT.Invariance.SheetRegular
import Polyfold.Chapter9.BoundarySheets

/-!
# A smooth map on a face of a sheet

HWZ, *Polyfold and Fredholm Theory*, §9.3 and §9.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15.

Let `M` be a sheet of dimension `m + 1` with corner coordinates `κ`, and `f` an sc-smooth map into a vector space. On an open face `{y_l = 0}` of `κ` the map `f` is a smooth function `faceFun` of `m` coordinates.

* `contDiffOn_faceFun`: it is smooth;
* `imageVec_faceFrame`: its derivative is `Tf` on the vectors of the face;
* `eventually_mem_face`: the points of the boundary stratum near a point of the face lie on the same face, near this point.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Polyfold Polyfold.MPolyfold GWMemoir GWMemoir.General

local notation "𝓠" => modelWithCornersEuclideanQuadrant

noncomputable section

namespace SFT

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
  {N : Set X} [ParacompactSpace N] {m : ℕ} {hY : P.IsSubMPolyfold N} (hcs : (subPolyfold hY).HasCornerStructureOfDim (m + 1))
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : X → ULift.{u} V}

/-- **The map `f` on the face `{y_l = 0}`** in the corner coordinates `κ`. -/
def faceFun (f : X → ULift.{u} V) (κ : CornerCoords (subPolyfold hY) (m + 1)) (l : Fin (m + 1)) (u : EuclideanSpace ℝ (Fin m)) : V := (f (κ.facePt l u).1).down

variable (hf : P.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, V) V Homeomorph.ulift.{u}) f)

include hf in
/-- `f` is smooth on a face. -/
theorem contDiffOn_faceFun (κ : CornerCoords (subPolyfold hY) (m + 1)) (l : Fin (m + 1)) : ContDiffOn ℝ ∞ (faceFun f κ l) (κ.faceSet l) := by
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
  refine (hcd.comp (haff.comp (Polyfold.faceEmbedding l).contDiff).contDiffOn fun u hu => ?_).congr fun u hu => ?_
  · obtain ⟨h1, h2⟩ := κ.symm_mem_and_aff_eq hu.1
    exact ⟨_, ⟨κ.s_subset h1, mem_univ _⟩, h2.symm⟩
  · obtain ⟨h1, h2⟩ := κ.symm_mem_and_aff_eq hu.1
    simp only [Function.comp_apply]
    rw [h2, κ.χ.symm_apply_apply (κ.s_subset h1)]
    rfl

/-- **The derivative of `f` on a face is `Tf`.** -/
theorem imageVec_incFrame_face (κ : CornerCoords (subPolyfold hY) (m + 1)) (l : Fin (m + 1)) {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ κ.faceSet l) (w : EuclideanSpace ℝ (Fin m)) :
    imageVec Homeomorph.ulift.{u} hf (incFrame hcs κ (CornerCoords.facePt_mem_s hu) (Polyfold.faceEmbedding l w)) = fderiv ℝ (faceFun f κ l) u w := by
  obtain ⟨D, hD, h1⟩ := exists_deriv_incFrame hcs hf κ (CornerCoords.facePt_mem_s hu)
  rw [h1]
  rw [CornerCoords.extend_facePt hu] at hD
  have h2 : HasFDerivWithinAt (faceFun f κ l) (D.comp (Polyfold.faceEmbedding l)) (κ.faceSet l) u := by
    refine hD.comp u (Polyfold.faceEmbedding l).hasFDerivWithinAt fun w hw => ?_
    rw [← CornerCoords.extend_facePt hw, OpenPartialHomeomorph.extend_coe]
    exact mem_range_self _
  rw [(h2.hasFDerivAt ((κ.isOpen_faceSet l).mem_nhds hu)).fderiv]
  rfl

/-- The derivative of `f` on the frame of a face. -/
theorem imageVec_faceFrame (κ : CornerCoords (subPolyfold hY) (m + 1)) (l : Fin (m + 1)) {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ κ.faceSet l) (k : Fin m) :
    imageVec Homeomorph.ulift.{u} hf (faceFrame hcs κ (CornerCoords.facePt_mem_s hu) l k) = fderiv ℝ (faceFun f κ l) u (stdFrame m k) := imageVec_incFrame_face hcs hf κ l hu _

/-- **Near a point of a face the boundary stratum is this face.** For an open set `U` of parameters around `u₀` the points of `∂₁N` near `κ⁻¹(u₀)` are of the form `κ⁻¹(u)`, `u ∈ U`. -/
theorem eventually_mem_face (hN : P.IsSmoothSubmanifold N) (ht : P.HasTameInducedStructure N) (κ : CornerCoords (subPolyfold hY) (m + 1)) (l : Fin (m + 1)) {u₀ : EuclideanSpace ℝ (Fin m)} (hu₀ : u₀ ∈ κ.faceSet l) {U : Set (EuclideanSpace ℝ (Fin m))} (hU : U ∈ 𝓝 u₀) :
    ∀ᶠ y in 𝓝 (κ.facePt l u₀).1, y ∈ P.boundaryStratum N → ∃ u ∈ κ.faceSet l ∩ U, (κ.facePt l u).1 = y := by
  set y₀ := κ.facePt l u₀ with hy₀
  let r : N → EuclideanSpace ℝ (Fin m) := fun y => WithLp.toLp 2 fun k => κ.coord y (l.succAbove k)
  have hcoord : ContinuousAt κ.coord y₀ := by
    have h1 : ContinuousAt κ.χ y₀ := κ.χ.continuousOn_toFun.continuousAt (κ.χ.isOpen_source.mem_nhds (κ.s_subset (CornerCoords.facePt_mem_s hu₀)))
    exact (κ.Ψ.continuous.continuousAt.comp h1).add continuousAt_const
  have hr : ContinuousAt r y₀ := by
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp ?_
    exact continuousAt_pi.2 fun k => (continuousAt_pi.1 hcoord) _
  have hr0 : r y₀ = u₀ := by
    ext k
    exact CornerCoords.coord_facePt_succAbove hu₀ k
  have h1 : ∀ᶠ y : N in 𝓝 y₀, y.1 ∈ P.boundaryStratum N → ∃ u ∈ κ.faceSet l ∩ U, (κ.facePt l u).1 = y.1 := by
    filter_upwards [(κ.isOpen_facePiece (i := l)).mem_nhds (CornerCoords.facePt_mem_facePiece hu₀), hr.preimage_mem_nhds (hr0.symm ▸ hU)] with y hy1 hy2 hy3
    obtain ⟨l', u, hu, rfl⟩ := exists_facePt_of_mem_boundaryStratum hN ht κ hy1.1 hy3
    have h2 : l' = l := by
      by_contra hne
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
      have h3 := (κ.degIndex_eq_one_iff hy1).1 (CornerCoords.degIndex_facePt hu)
      rw [← hk, CornerCoords.coord_facePt_succAbove hu] at h3
      exact (hu.2 k).ne' h3
    subst h2
    refine ⟨u, ⟨hu, ?_⟩, rfl⟩
    have h4 : r (κ.facePt l' u) = u := by
      ext k
      exact CornerCoords.coord_facePt_succAbove hu k
    rw [← h4]
    exact hy2
  have h2 := (eventually_nhds_subtype_iff N y₀ fun z => z ∈ P.boundaryStratum N → ∃ u ∈ κ.faceSet l ∩ U, (κ.facePt l u).1 = z).1 h1
  filter_upwards [eventually_nhdsWithin_iff.1 h2] with y h3 h4
  exact h3 h4.1 h4

end SFT
