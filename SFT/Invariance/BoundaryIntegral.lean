import SFT.Invariance.PulledForm
import SFT.Invariance.DegreeSign

/-!
# The integral of a bump form over the boundary of a sheet

HWZ, *Polyfold and Fredholm Theory*, §9.5 (Theorems 9.5.15 to 9.5.17).

Let `M` be an oriented tame sheet of dimension `m + 1`, and `ψ = (β, f) : X → ℝ × ℝᵐ` an sc-smooth invariant map. Let `y₀` be a point of the boundary stratum `∂₁M` with `β(y₀) = 1` at which `Tf` is injective on `T_{y₀}∂M`. Then for all small neighbourhoods `V` of `y₀`, and all functions `g` with support in a sufficiently small ball around `f(y₀)`,
`∫_{∂₁M ∩ V} ψ^*(h(t) g(v) dv) = ± ∫ g`,
where the sign is the sign of `Tf` on the oriented tangent space of the boundary (`exists_msInteg_eq`). Here `h = 1` on `[3/4, ∞)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory Polyfold Polyfold.MPolyfold Polyfold.EpGroupoid GWMemoir GWMemoir.General

local notation "𝓠" => modelWithCornersEuclideanQuadrant

noncomputable section

namespace SFT

universe u

/-! ## 1. The sign of the frame of a face -/

section Frame

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
  {N : Set X} [ParacompactSpace N] {m : ℕ} {hY : P.IsSubMPolyfold N}

/-- **The frame of a face is positive near a point if and only if it is positive at the point.** -/
theorem eventually_faceFrame_mem_iff (hcs : (subPolyfold hY).HasCornerStructureOfDim (m + 1)) (hN : P.IsSubmanifoldOfDim N (m + 1)) (ht : P.HasTameInducedStructure N) (o : P.SubmanifoldOrientation N (m + 1)) (κ : CornerCoords (subPolyfold hY) (m + 1)) (l : Fin (m + 1)) {u₀ : EuclideanSpace ℝ (Fin m)} (hu₀ : u₀ ∈ κ.faceSet l) :
    ∀ᶠ u in 𝓝 u₀, ∀ hu : u ∈ κ.faceSet l, faceFrame hcs κ (CornerCoords.facePt_mem_s hu) l ∈ (o.stratumOrientation hN ht).frames (κ.facePt l u).1 ↔ faceFrame hcs κ (CornerCoords.facePt_mem_s hu₀) l ∈ (o.stratumOrientation hN ht).frames (κ.facePt l u₀).1 := by
  classical
  have hc : ContinuousAt (κ.facePt l) u₀ := (κ.continuousOn_facePt l).continuousAt ((κ.isOpen_faceSet l).mem_nhds hu₀)
  have hiff : ∀ {u} (hu : u ∈ κ.faceSet l), faceFrame hcs κ (CornerCoords.facePt_mem_s hu) l ∈ (o.stratumOrientation hN ht).frames (κ.facePt l u).1 ↔ (decide (orIn hcs o κ (CornerCoords.facePt_mem_s hu) = stdOrientation (m + 1)) == faceBool l) = true := fun {u} hu =>
    faceFrame_mem_stratumOrientation_iff hN ht o κ (CornerCoords.facePt_mem_facePiece hu) (CornerCoords.coord_facePt_self hu) _ ((eq_signedOr_std_iff _ _).2 rfl)
  filter_upwards [hc.eventually (eventually_orIn_eq (hcs := hcs) (Nat.succ_pos m) hN o κ (CornerCoords.facePt_mem_s hu₀))] with u ⟨h1, h2⟩ hu
  rw [hiff hu, hiff hu₀, h2]

end Frame

/-! ## 2. The integral -/

section Integral

variable {A : EP.{1}} {m : ℕ} {ψ : A.Obj → ULift.{1} (ℝ × EuclideanSpace ℝ (Fin m))} (hψ : A.X.PObj.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) (ℝ × EuclideanSpace ℝ (Fin m)) Homeomorph.ulift.{1}) ψ) (hinv : ∀ φ : A.Mor, ψ (A.X.src φ) = ψ (A.X.tgt φ))

/-- The derivative of the second component of `ψ`. -/
def sndVec (v : A.X.PObj.TangentSpace) : EuclideanSpace ℝ (Fin m) := (imageVec Homeomorph.ulift.{1} hψ v).2

/-- The form `ψ^*(h(t) g(v) dv)`. -/
abbrev bumpForm {h : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin m) → ℝ} (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g) : A.epFormsInfty m := pulledForm hψ hinv (contDiff_cylForm hh hg (stdVol m))

variable {M : Set A.Obj} (hM : A.X.PObj.IsSubmanifoldOfDim M (m + 1)) (ht : A.X.PObj.HasTameInducedStructure M) (o : A.X.PObj.SubmanifoldOrientation M (m + 1))

/-- **The integral over the boundary near one point.** For all small neighbourhoods `V` of a point `y₀` of `∂₁M` with `β(y₀) = 1` at which `Tf` is injective on `T_{y₀}∂M`, the integral of the bump form over `∂₁M ∩ V` is the integral of `g`, with the sign of `Tf` on `T_{y₀}∂M`. Moreover `y₀` is the only point of `∂₁M` near `y₀` with this value of `f`. -/
theorem exists_msInteg_eq (hm : 0 < m) (hB : A.X.PObj.boundaryStratum M ∈ (A.epFormsInftyEval m).msheets) {y₀ : A.Obj} (hy₀ : y₀ ∈ A.X.PObj.boundaryStratum M) (h1 : (ψ y₀).down.1 = 1)
    (hinj : InjOn (sndVec hψ) (A.X.PObj.boundaryCarrier (A.X.PObj.submanifoldTangent M y₀))) :
    ∃ V₁ : Set A.Obj, IsOpen V₁ ∧ y₀ ∈ V₁ ∧ (∀ y ∈ A.X.PObj.boundaryStratum M ∩ V₁, (ψ y).down.2 = (ψ y₀).down.2 → y = y₀) ∧ ∀ V : Set A.Obj, IsOpen V → y₀ ∈ V → V ⊆ V₁ → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ (h : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ) (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g),
      (∀ t, 3 / 4 ≤ t → h t = 1) → support g ⊆ Metric.ball (ψ y₀).down.2 ρ →
        (A.epFormsInftyEval m).msInteg (bumpForm hψ hinv hh hg) (A.X.PObj.boundaryStratum M) (o.stratumOrientation hM ht).tangent (A.X.PObj.boundaryStratum M ∩ V) = degSign (sndVec hψ) ((o.stratumOrientation hM ht).frames y₀) * ∫ v, g v := by
  classical
  set F := A.epFormsInftyEval m with hF
  have := A.X.PObj.paracompactSpace_subtype M
  have hcs := hM.hasCornerStructureOfDim_of_hasTameInducedStructure ht
  obtain ⟨κ, hκ⟩ := hcs.exists_cornerCoords ⟨y₀, hy₀.1⟩
  obtain ⟨l, u₀, hu₀, huy⟩ := exists_facePt_of_mem_boundaryStratum hM.1 ht κ hκ hy₀
  have hyu : y₀ = (κ.facePt l u₀).1 := (congrArg Subtype.val huy).symm
  subst hyu
  set o' := o.stratumOrientation hM ht with ho'
  set G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun u => (faceFun ψ κ l u).2 with hGdef
  have hFo := κ.isOpen_faceSet l
  have hGs : ContDiffOn ℝ ∞ G (κ.faceSet l) := contDiff_snd.comp_contDiffOn (contDiffOn_faceFun hψ κ l)
  have hGd : ∀ u ∈ κ.faceSet l, ∀ w, fderiv ℝ G u w = (fderiv ℝ (faceFun ψ κ l) u w).2 := fun u hu w => by
    have h2 : HasFDerivAt (faceFun ψ κ l) (fderiv ℝ (faceFun ψ κ l) u) u := (((contDiffOn_faceFun hψ κ l).contDiffAt (hFo.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
    rw [(h2.snd).fderiv]
    rfl
  have hGf : ∀ {u} (hu : u ∈ κ.faceSet l) k, sndVec hψ (faceFrame hcs κ (CornerCoords.facePt_mem_s hu) l k) = fderiv ℝ G u (stdFrame m k) := fun {u} hu k => by
    rw [hGd u hu, ← imageVec_faceFrame hcs hψ κ l hu k]
    rfl
  have hT := submanifoldTangent_boundaryStratum hM ht hy₀
  have hframe : ∀ {u} (hu : u ∈ κ.faceSet l) k, faceFrame hcs κ (CornerCoords.facePt_mem_s hu) l k ∈ A.X.PObj.submanifoldTangent (A.X.PObj.boundaryStratum M) (κ.facePt l u).1 := fun {u} hu k => faceFrame_mem_tangent hM ht κ (CornerCoords.facePt_mem_facePiece hu) (CornerCoords.coord_facePt_self hu) k
  -- the determinant at `u₀`
  have hdet : (fderiv ℝ G u₀).det ≠ 0 := by
    intro h0
    have hvec : ∀ w, sndVec hψ (incFrame hcs κ (CornerCoords.facePt_mem_s hu₀) (Polyfold.faceEmbedding l w)) = fderiv ℝ G u₀ w := fun w => by
      rw [hGd u₀ hu₀, ← imageVec_incFrame_face hcs hψ κ l hu₀ w]
      rfl
    have hmem : ∀ w, incFrame hcs κ (CornerCoords.facePt_mem_s hu₀) (Polyfold.faceEmbedding l w) ∈ A.X.PObj.boundaryCarrier (A.X.PObj.submanifoldTangent M (κ.facePt l u₀).1) := fun w => by
      rw [← hT, ← stratumOne_eq_boundaryStratum hM.1 ht]
      exact incFrame_mem_submanifoldTangent_stratumOne hcs hM ht κ (CornerCoords.facePt_mem_facePiece hu₀) (CornerCoords.coord_facePt_self hu₀) (by simp [mem_coordHyperplane])
    have h2 := LinearMap.bot_lt_ker_of_det_eq_zero (f := (fderiv ℝ G u₀ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) h0
    refine h2.ne' (LinearMap.ker_eq_bot'.2 fun w hw => ?_)
    have h3 := hinj (hmem w) (hmem 0) (by rw [hvec, hvec, map_zero]; exact hw)
    have h4 := incFrame_injective (hcs := hcs) hM.1 κ _ h3
    exact faceEmbedding_injective l h4
  have hGc : ContinuousOn (fun u => (fderiv ℝ G u).det) (κ.faceSet l) := by
    have h2 : ContinuousOn (fderiv ℝ G) (κ.faceSet l) := hGs.continuousOn_fderiv_of_isOpen hFo (by simp)
    have h3 : (fun u => (fderiv ℝ G u).det) = fun u => stdVol m fun k => fderiv ℝ G u (stdFrame m k) := funext fun u => (stdVol_comp_stdFrame _).symm
    rw [h3]
    exact (stdVol m).cont.comp_continuousOn (continuousOn_pi.2 fun k => h2.clm_apply continuousOn_const)
  have hsd : HasStrictFDerivAt G (((fderiv ℝ G u₀).toContinuousLinearEquivOfDetNeZero hdet : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) u₀ := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hGs.contDiffAt (hFo.mem_nhds hu₀)).hasStrictFDerivAt (by simp)
  -- the sign of the determinant is constant near `u₀`
  have hsgn : ∀ᶠ u in 𝓝 u₀, SignType.sign (fderiv ℝ G u).det = SignType.sign (fderiv ℝ G u₀).det := by
    have h2 := hGc.continuousAt (hFo.mem_nhds hu₀)
    rcases lt_or_gt_of_ne hdet with h3 | h3
    · filter_upwards [h2.eventually (gt_mem_nhds h3)] with u hu
      rw [sign_neg hu, sign_neg h3]
    · filter_upwards [h2.eventually (lt_mem_nhds h3)] with u hu
      rw [sign_pos hu, sign_pos h3]
  -- a small set of parameters
  obtain ⟨O₀, hO₀, hO₀o, hu₀O⟩ := mem_nhds_iff.1 (inter_mem (inter_mem (hFo.mem_nhds hu₀) ((hsd.toOpenPartialHomeomorph G).open_source.mem_nhds hsd.mem_toOpenPartialHomeomorph_source)) (inter_mem hsgn (eventually_faceFrame_mem_iff hcs hM ht o κ l hu₀)))
  have hOF : O₀ ⊆ κ.faceSet l := fun u hu => (hO₀ hu).1.1
  have hOi : InjOn G O₀ := fun u hu v hv => (hsd.toOpenPartialHomeomorph G).injOn (hO₀ hu).1.2 (hO₀ hv).1.2
  obtain ⟨D, hD⟩ := hB.2
  obtain ⟨j, hj⟩ := mem_iUnion.1 (D.cover hy₀)
  have hψc : Continuous fun y => (ψ y).down.1 := continuous_fst.comp (continuous_uliftDown.comp (continuousOn_univ.1 (hψ.continuousOn.mono (subset_univ _))))
  obtain ⟨V₁, hV₁, hV₁o, hyV₁⟩ := mem_nhds_iff.1 (inter_mem (eventually_mem_face hM.1 ht κ l hu₀ (hO₀o.mem_nhds hu₀O)) (inter_mem ((D.isOpen j).mem_nhds hj) ((isOpen_lt continuous_const hψc).mem_nhds (show (3 / 4 : ℝ) < (ψ (κ.facePt l u₀).1).down.1 by rw [h1]; norm_num))))
  refine ⟨V₁, hV₁o, hyV₁, fun y hy hfy => ?_, fun V hV hyV hVV => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (hV₁ hy.2).1 hy.1
    rw [hOi hu.2 hu₀O hfy]
  -- the parameters of the points in `V`
  have hpc : ContinuousOn (fun u => (κ.facePt l u).1) (κ.faceSet l) := continuous_subtype_val.comp_continuousOn (κ.continuousOn_facePt l)
  set A₀ : Set (EuclideanSpace ℝ (Fin m)) := O₀ ∩ (fun u => (κ.facePt l u).1) ⁻¹' V with hA₀
  have hA₀o : IsOpen A₀ := (hpc.mono hOF).isOpen_inter_preimage hO₀o hV
  have hA₀F : A₀ ⊆ κ.faceSet l := fun u hu => hOF hu.1
  have hBV : A.X.PObj.boundaryStratum M ∩ V = (fun u => (κ.facePt l u).1) '' A₀ := by
    ext y
    constructor
    · rintro ⟨h2, h3⟩
      obtain ⟨u, hu, rfl⟩ := (hV₁ (hVV h3)).1 h2
      exact ⟨u, ⟨hu.2, h3⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨facePt_mem_boundaryStratum hM.1 ht κ (hA₀F hu), hu.2⟩
  have hGA : G '' A₀ ∈ 𝓝 (G u₀) := by
    rw [← hsd.map_nhds_eq_of_equiv]
    exact image_mem_map (hA₀o.mem_nhds ⟨hu₀O, hyV⟩)
  obtain ⟨ε, hε, hεG⟩ := Metric.mem_nhds_iff.1 hGA
  filter_upwards [Ioo_mem_nhdsGT hε] with ρ hρ h g hh hg hh1 hgρ
  have hgA : support g ⊆ G '' A₀ := hgρ.trans ((Metric.ball_subset_ball hρ.2.le).trans hεG)
  set ω₀ := bumpForm hψ hinv hh hg with hω₀
  have hVD : ∀ y ∈ V, y ∈ D.V j := fun y hy => (hV₁ (hVV hy)).2.1
  have hBb : MeasurableSet[borel A.Obj] (A.X.PObj.boundaryStratum M ∩ V) := @MeasurableSet.inter A.Obj (borel A.Obj) _ _ hB.1.1.measurableSet_borel (MeasurableSpace.measurableSet_generateFrom hV)
  have e1 : F.msInteg ω₀ (A.X.PObj.boundaryStratum M) o'.tangent (A.X.PObj.boundaryStratum M ∩ V) = F.msInteg ω₀ (A.X.PObj.boundaryStratum M ∩ D.V j) (o'.restrict (D.isOpen j)).tangent (A.X.PObj.boundaryStratum M ∩ V) :=
    (F.msheetIntegration hm).integ_congr ω₀ _ hB _ (FormEval.sheets_subset_msheets (D.mem j)) o' (o'.restrict (D.isOpen j)) _ (fun y hy => ⟨hy.1, hy.1, hVD y hy.2⟩) (SheetNullSets.isMeasIn_of_borel hBb) fun y hy => (SubmanifoldOrientation.restrict_tangent _ (D.isOpen j) (hVD y hy.2)).symm
  have e2 : (A.X.PObj.boundaryStratum M ∩ V) ∩ (A.X.PObj.boundaryStratum M ∩ D.V j) = (fun u => (κ.facePt l u).1) '' A₀ := by
    rw [← hBV]
    exact inter_eq_left.2 fun y hy => ⟨hy.1, hVD y hy.2⟩
  rw [e1, FormEval.msInteg_eq_integ hm (D.mem j) _ _ (SheetNullSets.isMeasIn_of_borel hBb), FormEval.integ_eq (D.mem j)]
  unfold FormEval.chartInteg
  rw [e2]
  have e3 := (F.face_change (hcs := hcs) hM ht (D.isOpen j) (FormEval.chart (D.mem j)) (o'.restrict (D.isOpen j)) ω₀ κ l (fun _ => 1) hA₀F hA₀o.measurableSet fun u hu => hVD _ hu.2).2.1
  simp only [one_mul] at e3
  rw [e3]
  -- the density
  have e4 : ∀ u ∈ A₀, F.faceDensity hcs (o'.restrict (D.isOpen j)).frames ω₀ κ l (κ.facePt l u) = (degSign (sndVec hψ) (o'.frames (κ.facePt l u₀).1) : ℝ) * (|(fderiv ℝ G u).det| • g (G u)) := fun u hu => by
    have huF := hA₀F hu
    have h2 : F.ev ω₀ (faceFrame hcs κ (CornerCoords.facePt_mem_s huF) l) = g (G u) * (fderiv ℝ G u).det := by
      refine (pulledForm_ev hψ hinv hm (contDiff_cylForm hh hg (stdVol m)) hM.1 (κ.facePt l u).2 (v := faceFrame hcs κ (CornerCoords.facePt_mem_s huF) l) fun k => incFrame_mem hM.1 κ _ _).trans ?_
      rw [cylForm_apply, hh1 _ (hV₁ (hVV hu.2)).2.2.le, one_mul]
      refine congrArg (g (G u) * ·) ?_
      rw [← stdVol_comp_stdFrame]
      exact congrArg _ (funext fun k => hGf huF k)
    obtain ⟨φ, hφ, hyφ⟩ := A.X.PObj.exists_isChart_mem_source (κ.facePt l u₀).1
    obtain ⟨Λ, hΛ⟩ := exists_clm_imageVec hψ hcs hM hy₀.1 hφ hyφ
    have h3 := degSign_eq hm (o'.isOrientedAt _ hy₀) hφ hyφ (T := sndVec hψ) (Λ := (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp Λ) (fun α hα => congrArg Prod.snd (hΛ α (hT ▸ hα : α ∈ A.X.PObj.boundaryCarrier _).1)) (by rw [hT]; exact hinj) (hframe hu₀) (by
      rw [funext (hGf hu₀), stdVol_comp_stdFrame]
      exact hdet) (Classical.dec _)
    rw [funext (hGf hu₀), stdVol_comp_stdFrame] at h3
    unfold FormEval.faceDensity
    rw [dif_pos (CornerCoords.facePt_mem_s huF), h2, h3]
    have h4 : (faceFrame hcs κ (CornerCoords.facePt_mem_s huF) l ∈ (o'.restrict (D.isOpen j)).frames (κ.facePt l u).1) = (faceFrame hcs κ (CornerCoords.facePt_mem_s hu₀) l ∈ o'.frames (κ.facePt l u₀).1) := propext ((hO₀ hu.1).2.2 huF)
    have h5 : ((SignType.sign (fderiv ℝ G u₀).det : SignType) : ℝ) * |(fderiv ℝ G u).det| = (fderiv ℝ G u).det := by
      rw [← (hO₀ hu.1).2.1]
      exact sign_mul_abs _
    rw [if_congr (iff_of_eq h4) rfl rfl, smul_eq_mul, mul_assoc, ← mul_assoc _ |_| _, h5]
    ring
  rw [setIntegral_congr_fun hA₀o.measurableSet e4, integral_const_mul]
  congr 1
  rw [← integral_image_eq_integral_abs_det_fderiv_smul volume hA₀o.measurableSet (fun u hu => ((hGs.contDiffAt (hFo.mem_nhds (hA₀F hu))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) (hOi.mono fun u hu => hu.1)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by
    by_contra h2
    exact hv (hgA h2)

end Integral

end SFT
