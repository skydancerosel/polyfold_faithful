import GWMemoir.P1Hs11
import GWMemoir.P1Hd3
import GWMemoir.P1OrjB4
import GWMemoir.S2QCRot

/-!
# `u*TS² ≅ TS²` for every smooth map `u : S² → S²` of the class `[ℙ¹]`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101) and
Proposition 4.23 (p. 118), at an arbitrary smooth centre `u` of the class `[ℙ¹]`.  The
linearization of `∂̄` at `u` acts between sections of `u*TS²`; a smooth complex isomorphism
`TS² ≅ u*TS²` (`P1olbFr`) carries it to an operator of Cauchy–Riemann type on `TS²`.

* **`p1hs_fr_rot`**: if `w(y) = M_{c(y)}(v(y))` with a smooth family `c` of rotations, the
  differentials of the `M_{c(y)}` give `v*TS² ≅ w*TS²`;
* `p1hs_exists_near`: a smooth map `u'` in the hemispheres of `u` which is near `e₂` equal to a
  rotation;
* **`p1hs_exists_fr`**: `TS² ≅ u*TS²` for every smooth `u` of the class `[ℙ¹]`, by
  `GWMemoir.p1hd_lift_rot`;
* **`p1hs_exists_gg`**: with the sc-isomorphisms of the section spaces and of the fibres.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Families of rotations -/

/-- The `i`-th unit vector as a point of `S²`. -/
def p1hsBs (i : Fin 3) : S2 := ⟨EuclideanSpace.single i 1, by simp⟩

/-- The linear map with the values `a i` at the unit vectors. -/
def p1hsLin (a : Fin 3 → E3) : E3 →L[ℝ] E3 :=
  ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).smulRight (a i)

lemma p1hsLin_rot (R : E3 ≃ₗᵢ[ℝ] E3) (x : E3) :
    p1hsLin (fun i => (rotS R (p1hsBs i) : E3)) x = R x := by
  have e : x = ∑ i, x i • (EuclideanSpace.single i (1 : ℝ) : E3) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [e, map_sum]
  simp only [p1hsLin, sum_apply, ContinuousLinearMap.smulRight_apply, map_smul]
  rfl

theorem p1hsLin_smooth {c : S2 → p1Conf3} (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c)
    {R : S2 → E3 ≃ₗᵢ[ℝ] E3} (hRc : ∀ y w, p1Mob (c y) w = rotS (R y) w) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3 →L[ℝ] E3) ∞
      fun y : S2 => p1hsLin fun i => (rotS (R y) (p1hsBs i) : E3) := by
  have h1 : ∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞
      fun y : S2 => ((rotS (R y) (p1hsBs i) : S2) : E3) := fun i => by
    have e : (fun y : S2 => rotS (R y) (p1hsBs i)) = fun y => p1Mob (c y) (p1hsBs i) :=
      funext fun y => (hRc y _).symm
    have h2 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun y : S2 => rotS (R y) (p1hsBs i) := by
      rw [e]
      exact fun y => p1hd_mob_smoothAt (hc y) contMDiffAt_const
    exact (contMDiff_coe_sphere (m := ∞) (n := 2)).comp h2
  have h3 : ∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun y : S2 =>
      (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).smulRight
        ((rotS (R y) (p1hsBs i) : S2) : E3) := fun i =>
    ((ContinuousLinearMap.smulRightL ℝ E3 E3
      (EuclideanSpace.proj (𝕜 := ℝ) i)).contDiff.contMDiff).comp (h1 i)
  exact contMDiff_finsetSum fun i _ => h3 i

/-- **`v*TS² ≅ w*TS²` for `w(y) = M_{c(y)}(v(y))`** with a smooth family `c` of rotations. -/
theorem p1hs_fr_rot {v w : sphere3.S → S2} (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v)
    (hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ w) {c : S2 → p1Conf3}
    (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c) (hr : ∀ y, P1hdIsRot (c y))
    (h : ∀ y, p1Mob (c y) (v y) = w y) : ∃ g, P1olbFr v w g := by
  choose R hR hRc using hr
  have hwR : ∀ y, rotS (R y) (v y) = w y := fun y => by rw [← hRc, h]
  have hT := p1hsLin_smooth hc hRc
  refine ⟨fun y => rotD (R y) (v y), ⟨fun y => ⟨s2GenRotU (R y) (v y), rfl⟩, fun y x => ?_,
    fun y₀ => ?_⟩⟩
  · exact (jStd_rot (hR y) (v y) x).symm.trans
      (congrArg (fun q => jStdMap q (rotD (R y) (v y) x)) (hwR y))
  · have k1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E3) ∞
        (fun y => (incD (v y)).comp (tangentCoordChange 𝓘(ℝ, E2) (v y₀) (v y) (v y))) y₀ :=
      (p1olb_incD_smooth (v y₀)).comp y₀ (hv y₀)
    have k2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3 →L[ℝ] E2) ∞
        (fun y => (tangentCoordChange 𝓘(ℝ, E2) (w y) (w y₀) (w y)).comp (retrD (w y))) y₀ :=
      (p1olb_retrD_smooth (w y₀)).comp y₀ (hw y₀)
    refine (k2.clm_comp ((hT y₀).clm_comp k1)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    ext1 x
    simp only [bunMat, ContinuousLinearMap.comp_apply]
    rw [p1hsLin_rot, rotD_eq]
    exact congrArg (fun q => tangentCoordChange 𝓘(ℝ, E2) (w y) (w y₀) (w y) (retrD q (R y
      (incD (v y) (tangentCoordChange 𝓘(ℝ, E2) (v y₀) (v y) (v y) x))))) (hwR y)

/-! ## 2. The isomorphism -/

/-- **A smooth map in the hemispheres of `u`, equal to `v` near `z`**, when `v(z) = u(z)`. -/
theorem p1hs_exists_near {u v : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v) {z : S2} (hz : v z = u z) :
    ∃ w : S2 → S2, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ w ∧ (∀ y, w y ∈ ncM_hemi (u y)) ∧
      ∀ᶠ y in 𝓝 z, w y = v y := by
  have hue : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ fun y => (u y : E3) :=
    (contMDiff_coe_sphere (m := ∞) (n := 2)).comp hu
  have hve : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ fun y => (v y : E3) :=
    (contMDiff_coe_sphere (m := ∞) (n := 2)).comp hv
  have hN : {y : S2 | 0 < inner ℝ (u y : E3) (v y : E3)} ∈ 𝓝 z := by
    refine (isOpen_lt continuous_const (hue.continuous.inner hve.continuous)).mem_nhds ?_
    change 0 < inner ℝ (u z : E3) (v z : E3)
    rw [hz, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, E2)) hN).mem_iff.1 hN
  set P : S2 → E3 := fun y => (1 - f y) • (u y : E3) + f y • (v y : E3) with hP
  have hPs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ P :=
    ((contMDiff_const.sub f.contMDiff).smul hue).add (f.contMDiff.smul hve)
  have hpos : ∀ y, 0 < inner ℝ (u y : E3) (P y) := fun y => by
    have h1 : inner ℝ (u y : E3) (P y) = (1 - f y) + f y * inner ℝ (u y : E3) (v y : E3) := by
      rw [hP]
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere]
      ring
    rw [h1]
    by_cases h0 : f y = 0
    · rw [h0]; norm_num
    · have h2 : 0 < inner ℝ (u y : E3) (v y : E3) := hf (mem_support.2 h0)
      have h3 : 0 < f y := lt_of_le_of_ne f.nonneg (Ne.symm h0)
      have h4 : f y ≤ 1 := f.le_one
      have h5 := mul_pos h3 h2
      linarith
  have hP0 : ∀ y, P y ≠ 0 := fun y h => by
    have := hpos y; rw [h, inner_zero_right] at this; exact lt_irrefl _ this
  refine ⟨fun y => retr (P y), fun y => (ncM_contMDiffAt_retr (hP0 y)).comp y (hPs y), fun y => ?_,
    ?_⟩
  · change 0 < inner ℝ (u y : E3) ((retr (P y) : S2) : E3)
    rw [ncM_retr_coe (hP0 y), inner_smul_right]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hP0 y))) (hpos y)
  · filter_upwards [f.eventuallyEq_one] with y hy
    have h1 : P y = (v y : E3) := by
      rw [hP]; simp only [hy, Pi.one_apply, sub_self, zero_smul, one_smul, zero_add]
    rw [h1, retr_coe]

/-- A rotation has the area of the identity. -/
theorem p1hs_area_rot {R : E3 ≃ₗᵢ[ℝ] E3} (hR : IsRot R) :
    sphere3.area omS2 (rotS R) (pt 0) = sphere3.area omS2 ncMU (pt 0) := by
  let φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) sphere3.S sphere3.S ∞ :=
    { toFun := rotS R
      invFun := rotS R.symm
      left_inv := rotS_symm_rotS R
      right_inv := rotS_rotS_symm R
      contMDiff_toFun := contMDiff_rotS R
      contMDiff_invFun := contMDiff_rotS R.symm }
  have hφ : P1hsHolo φ := fun y => ContinuousLinearMap.ext fun x => (jStd_rot hR y x).symm
  have h1 := (p1hs_class_iso hφ (u := ncMU) fun y =>
    (contMDiff_ncMU y).of_le (by simp)).2 p1hs_class_id
  exact ((p1hs_class_iff (pt 0)).1 h1).trans ((p1hs_class_iff (pt 0)).1 p1hs_class_id).symm

/-- **`TS² ≅ u*TS²` for every smooth map `u : S² → S²` of the class `[ℙ¹]`**, by a smooth complex
isomorphism. -/
theorem p1hs_exists_fr {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hcl : P1soClass sphere3 u) : ∃ g, P1olbFr ncMU u g := by
  obtain ⟨R, hR, hRz⟩ := S2QC.exists_rot_to (pt 2) (u (pt 2))
  obtain ⟨w, hw, hwu, hwe⟩ := p1hs_exists_near hu (contMDiff_rotS R) hRz
  have ha : sphere3.area omS2 w (pt 0) = sphere3.area omS2 (rotS R) (pt 0) :=
    (p1hs_area_hemi (hw.of_le (by simp)) (hu.of_le (by simp)) hwu (pt 0)).trans
      (((p1hs_class_iff (pt 0)).1 hcl).trans (((p1hs_class_iff (pt 0)).1 p1hs_class_id).symm.trans
        (p1hs_area_rot hR).symm))
  obtain ⟨c, hc, hcR, hce, -⟩ := p1hd_lift_rot hw (contMDiff_rotS R) hwe ha
  have h1 : P1olbFr ncMU (rotS R) _ := P1olbFr.aut (rotAut hR) contMDiff_ncMU
  obtain ⟨g, h2⟩ := p1hs_fr_rot (contMDiff_rotS R) hw hc hcR hce
  have h3 : P1olbFr u w _ := P1olbFr.hemi hu hw hwu
  exact ⟨_, P1olbFr.comp hw (h3.symm hu hw) (P1olbFr.comp (contMDiff_rotS R) h2 h1)⟩

/-- **The isomorphism with its sc-isomorphisms**, at every centre of the class `[ℙ¹]`. -/
theorem p1hs_exists_gg (C : P1ggCentre) (hcl : P1soClass sphere3 C.u) : Nonempty (P1olbGg C) := by
  obtain ⟨g, hg⟩ := p1hs_exists_fr C.hu hcl
  have hs := hg.symm contMDiff_ncMU C.hu
  obtain ⟨I, hI⟩ := exists_bunSecIsoD C.hu contMDiff_ncMU (hs.bunSmoothD C.hu contMDiff_ncMU)
    (hg.bunSmoothD contMDiff_ncMU C.hu) (fun y v => p1olb_ig hg y v) (fun y v => p1olb_gi hg y v)
    C.hA (hD := p1olb_hD0 C) C.δ C.h0 C.hmono
    (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto C.hu C.A C.hA C.δ C.h0 C.hmono)
    (ncM_sectionsDense C.δ C.h0 C.hmono (p1olbA0 C) (p1olb_hA0 C))
  obtain ⟨K, hK⟩ := exists_bunFibIsoD contMDiff_ncMU C.hu (hg.bunSmoothD contMDiff_ncMU C.hu)
    (hs.bunSmoothD C.hu contMDiff_ncMU) (fun y v => p1olb_gi hg y v) (fun y v => p1olb_ig hg y v)
    (p1olb_hA0 C) (hD := (C.hA : DiscsInChartsAt C.u (p1olbA0 C))) C.δ C.h0 C.hmono
    (fun y v => (hg.cx y v).symm) (fun y v => (hs.cx y v).symm)
    (ncM_formsDense C.δ C.h0 C.hmono jStd (p1olbA0 C) (p1olb_hA0 C))
    (formsDense_of_discsInCharts rfl sphere3_chartsOnto C.hu jStd C.A C.hA C.δ C.h0 C.hmono)
  exact ⟨⟨g, hg, I, hI, K, hK⟩⟩

end GWMemoir
