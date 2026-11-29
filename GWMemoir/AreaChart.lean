import GWMemoir.AreaLinAlg

/-!
# The chart integrals of `NodalSurface.surfaceIntegral`

The surface integral of the memoir's area (`NodalSurface.area`) is a sum of chart integrals
`NodalSurface.chartIntegral x₀ σ = ∫_{φ(U)} sign((J e₀)₁) · σ(T e₀, T e₁)`, read in the chart
`φ = extChartAt x₀`, where `T` is the change of tangent coordinates and the sign is the
orientation of `j`.  This file collects what the area computation needs about them.

* `areaDens x₀ σ`: the integrand, so `chartIntegral x₀ σ = ∫_{target} areaDens x₀ σ`.
* `areaSgn_eventually`: the orientation sign is locally constant on the chart target (it is the
  sign of a continuous function without zeros: `j` is smooth and `j² = -1`).
* `chartIntegral_change`: **the change of charts** — for an alternating field `σ` vanishing
  outside a set inside two chart sources, the chart integrals in the two charts agree (the
  change of variables formula, `area_bilin_comp` and `area_sign_conj`).
* `hasFDerivAt_comp_areaPt`: the derivative of `g ∘ φ⁻¹` is `T_x g ∘ T`.
* `chartIntegral_finsetSum`: linearity for integrable densities.
-/

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory

noncomputable section

namespace GWMemoir

namespace NodalSurface

variable {m : ℕ} (X : NodalSurface m)

/-- The point `φ⁻¹(y)` of the chart at `x₀`. -/
def areaPt (x₀ : X.S) (y : E2) : X.S := (extChartAt 𝓘(ℝ, E2) x₀).symm y

/-- The change of tangent coordinates `T` from the chart at `x₀` to the chart at `φ⁻¹(y)`. -/
def areaT (x₀ : X.S) (y : E2) : E2 →L[ℝ] E2 :=
  tangentCoordChange 𝓘(ℝ, E2) x₀ (X.areaPt x₀ y) (X.areaPt x₀ y)

/-- The almost complex structure read in the chart at `x₀`. -/
def areaJ (x₀ : X.S) (y : E2) : E2 →L[ℝ] E2 :=
  (tangentCoordChange 𝓘(ℝ, E2) (X.areaPt x₀ y) x₀ (X.areaPt x₀ y)).comp
    ((X.j.J (X.areaPt x₀ y)).comp (X.areaT x₀ y))

/-- The orientation sign of `j` in the chart at `x₀`. -/
def areaSgn (x₀ : X.S) (y : E2) : ℝ := SignType.sign (X.areaJ x₀ y (areaE 0) 1)

/-- The integrand of `chartIntegral x₀ σ`. -/
def areaDens (x₀ : X.S) (σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) (y : E2) : ℝ :=
  X.areaSgn x₀ y * σ (X.areaPt x₀ y) (X.areaT x₀ y (areaE 0)) (X.areaT x₀ y (areaE 1))

lemma chartIntegral_eq_areaDens (x₀ : X.S) (σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) :
    X.chartIntegral x₀ σ = ∫ y in (extChartAt 𝓘(ℝ, E2) x₀).target, X.areaDens x₀ σ y := rfl

lemma chartIntegral_zero (x₀ : X.S) : X.chartIntegral x₀ (fun _ => 0) = 0 := by
  simp [chartIntegral]

variable {X}

lemma areaPt_mem {x₀ : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x₀).target) :
    X.areaPt x₀ y ∈ (extChartAt 𝓘(ℝ, E2) x₀).source :=
  (extChartAt 𝓘(ℝ, E2) x₀).map_target hy

lemma areaPt_extChartAt {x₀ x : X.S} (hx : x ∈ (extChartAt 𝓘(ℝ, E2) x₀).source) :
    X.areaPt x₀ (extChartAt 𝓘(ℝ, E2) x₀ x) = x :=
  (extChartAt 𝓘(ℝ, E2) x₀).left_inv hx

lemma extChartAt_areaPt {x₀ : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x₀).target) :
    extChartAt 𝓘(ℝ, E2) x₀ (X.areaPt x₀ y) = y :=
  (extChartAt 𝓘(ℝ, E2) x₀).right_inv hy

lemma J_sq (x : X.S) (v : E2) : X.j.J x (X.j.J x v) = -v := by
  have := congrArg (fun L : E2 →L[ℝ] E2 => L v) (X.j.sq x)
  simpa using this

/-- `j² = -1` in the chart at `x₀`. -/
lemma areaJ_sq {x₀ : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x₀).target) (w : E2) :
    X.areaJ x₀ y (X.areaJ x₀ y w) = -w := by
  have hx := areaPt_mem hy
  have hxx := mem_extChartAt_source (I := 𝓘(ℝ, E2)) (X.areaPt x₀ y)
  simp only [areaJ, areaT, ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_comp ⟨⟨hxx, hx⟩, hxx⟩, tangentCoordChange_self hxx, J_sq, map_neg,
    tangentCoordChange_comp ⟨⟨hx, hxx⟩, hx⟩, tangentCoordChange_self hx]

/-! ## Two charts -/

section Change

variable {i j : X.S} {y : E2}

lemma areaT_change (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target)
    (hj : X.areaPt i y ∈ (extChartAt 𝓘(ℝ, E2) j).source) (w : E2) :
    X.areaT i y w = X.areaT j (extChartAt 𝓘(ℝ, E2) j (X.areaPt i y))
      (tangentCoordChange 𝓘(ℝ, E2) i j (X.areaPt i y) w) := by
  have hi := areaPt_mem hy
  have hxx := mem_extChartAt_source (I := 𝓘(ℝ, E2)) (X.areaPt i y)
  simp only [areaT, areaPt_extChartAt hj]
  rw [tangentCoordChange_comp ⟨⟨hi, hj⟩, hxx⟩]

lemma areaJ_change (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target)
    (hj : X.areaPt i y ∈ (extChartAt 𝓘(ℝ, E2) j).source) (w : E2) :
    X.areaJ i y w = tangentCoordChange 𝓘(ℝ, E2) j i (X.areaPt i y)
      (X.areaJ j (extChartAt 𝓘(ℝ, E2) j (X.areaPt i y))
        (tangentCoordChange 𝓘(ℝ, E2) i j (X.areaPt i y) w)) := by
  have hi := areaPt_mem hy
  have hxx := mem_extChartAt_source (I := 𝓘(ℝ, E2)) (X.areaPt i y)
  simp only [areaJ, areaT, ContinuousLinearMap.comp_apply, areaPt_extChartAt hj]
  rw [tangentCoordChange_comp ⟨⟨hi, hj⟩, hxx⟩, tangentCoordChange_comp ⟨⟨hxx, hj⟩, hi⟩]

lemma areaSgn_change (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target)
    (hj : X.areaPt i y ∈ (extChartAt 𝓘(ℝ, E2) j).source) :
    X.areaSgn i y = SignType.sign (tangentCoordChange 𝓘(ℝ, E2) i j (X.areaPt i y)).det *
      X.areaSgn j (extChartAt 𝓘(ℝ, E2) j (X.areaPt i y)) := by
  have hi := areaPt_mem hy
  have hy' : extChartAt 𝓘(ℝ, E2) j (X.areaPt i y) ∈ (extChartAt 𝓘(ℝ, E2) j).target :=
    (extChartAt 𝓘(ℝ, E2) j).map_source hj
  have hA : ∀ w, tangentCoordChange 𝓘(ℝ, E2) j i (X.areaPt i y)
      (tangentCoordChange 𝓘(ℝ, E2) i j (X.areaPt i y) w) = w := fun w => by
    rw [tangentCoordChange_comp ⟨⟨hi, hj⟩, hi⟩, tangentCoordChange_self hi]
  unfold areaSgn
  rw [areaJ_change hy hj]
  exact area_sign_conj _ _ _ (areaJ_sq hy') hA

/-- **The change of charts for the chart integral**: for an alternating field `σ` vanishing
outside a set `K` inside the sources of the charts at `i` and `j`, the chart integrals agree. -/
theorem chartIntegral_change {σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (halt : ∀ x a, σ x a a = 0)
    {K : Set X.S}
    (hK : K ⊆ (extChartAt 𝓘(ℝ, E2) i).source ∩ (extChartAt 𝓘(ℝ, E2) j).source)
    (h0 : ∀ x ∉ K, σ x = 0) :
    X.chartIntegral i σ = X.chartIntegral j σ := by
  set ei := extChartAt 𝓘(ℝ, E2) i with hei
  set ej := extChartAt 𝓘(ℝ, E2) j with hej
  set s := ei.target ∩ ei.symm ⁻¹' ej.source with hs
  have hso : IsOpen s := (continuousOn_extChartAt_symm i).isOpen_inter_preimage
    (isOpen_extChartAt_target i) (isOpen_extChartAt_source j)
  set f : E2 → E2 := ej ∘ ei.symm with hf
  set f' : E2 → E2 →L[ℝ] E2 := fun y => tangentCoordChange 𝓘(ℝ, E2) i j (ei.symm y) with hf'
  have hderiv : ∀ y ∈ s, HasFDerivWithinAt f (f' y) s y := by
    intro y hy
    have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E2)) (x := i) (y := j)
      (z := ei.symm y) ⟨ei.map_target hy.1, hy.2⟩
    rw [ei.right_inv hy.1] at h
    simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h
    exact h.hasFDerivWithinAt
  have hinj : InjOn f s := by
    intro y₁ h₁ y₂ h₂ he
    have : ei.symm y₁ = ei.symm y₂ := ej.injOn h₁.2 h₂.2 he
    exact ei.symm.injOn h₁.1 h₂.1 this
  have himg : f '' s ⊆ ej.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact ej.map_source hy.2
  have hzj : ∀ y ∈ ej.target \ f '' s, X.areaDens j σ y = 0 := by
    intro y hy
    have hK' : X.areaPt j y ∉ K := by
      intro hk
      apply hy.2
      refine ⟨ei (X.areaPt j y), ⟨ei.map_source (hK hk).1, ?_⟩, ?_⟩
      · change ei.symm (ei (X.areaPt j y)) ∈ ej.source
        rw [ei.left_inv (hK hk).1]; exact (hK hk).2
      · change ej (ei.symm (ei (X.areaPt j y))) = y
        rw [ei.left_inv (hK hk).1]; exact ej.right_inv hy.1
    simp [areaDens, h0 _ hK']
  have hzi : ∀ y ∈ ei.target \ s, X.areaDens i σ y = 0 := by
    intro y hy
    have hK' : X.areaPt i y ∉ K := fun hk => hy.2 ⟨hy.1, (hK hk).2⟩
    simp [areaDens, h0 _ hK']
  rw [chartIntegral_eq_areaDens, chartIntegral_eq_areaDens,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_extChartAt_target j).measurableSet
      himg hzj,
    integral_image_eq_integral_abs_det_fderiv_smul volume hso.measurableSet hderiv hinj,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_extChartAt_target i).measurableSet
      inter_subset_left hzi]
  refine setIntegral_congr_fun hso.measurableSet fun y hy => ?_
  have hj : X.areaPt i y ∈ ej.source := hy.2
  have hy' : ej (X.areaPt i y) ∈ ej.target := ej.map_source hj
  simp only [smul_eq_mul, hf, hf', Function.comp_apply]
  change X.areaDens i σ y =
    |(tangentCoordChange 𝓘(ℝ, E2) i j (X.areaPt i y)).det| * X.areaDens j σ (ej (X.areaPt i y))
  set A := tangentCoordChange 𝓘(ℝ, E2) i j (X.areaPt i y)
  have hB := area_bilin_comp ((σ (X.areaPt i y)).bilinearComp (X.areaT j (ej (X.areaPt i y)))
    (X.areaT j (ej (X.areaPt i y)))) (fun a => halt _ _) A
  simp only [ContinuousLinearMap.bilinearComp_apply] at hB
  unfold areaDens
  rw [areaPt_extChartAt hj, areaT_change hy.1 hj, areaT_change hy.1 hj, hB,
    areaSgn_change hy.1 hj, ← sign_mul_self A.det]
  ring

end Change

/-! ## The orientation sign is locally constant -/

lemma continuousAt_areaJ {x₀ : X.S} {y₀ : E2} (hy₀ : y₀ ∈ (extChartAt 𝓘(ℝ, E2) x₀).target) :
    ContinuousAt (fun y => X.areaJ x₀ y (areaE 0) 1) y₀ := by
  set x₁ := X.areaPt x₀ y₀
  have hx₁ : x₁ ∈ (extChartAt 𝓘(ℝ, E2) x₀).source := areaPt_mem hy₀
  have hx₁₁ := mem_extChartAt_source (I := 𝓘(ℝ, E2)) x₁
  set g : X.S → ℝ := fun x => ((tangentCoordChange 𝓘(ℝ, E2) x₁ x₀ x).comp
    ((inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id X.j.J x₁ x).comp
      (tangentCoordChange 𝓘(ℝ, E2) x₀ x₁ x))) (areaE 0) 1
  have hN : (extChartAt 𝓘(ℝ, E2) x₁).source ∩ (extChartAt 𝓘(ℝ, E2) x₀).source ∈ 𝓝 x₁ :=
    ((isOpen_extChartAt_source x₁).inter (isOpen_extChartAt_source x₀)).mem_nhds ⟨hx₁₁, hx₁⟩
  have hN' : (extChartAt 𝓘(ℝ, E2) x₀).source ∩ (extChartAt 𝓘(ℝ, E2) x₁).source ∈ 𝓝 x₁ :=
    ((isOpen_extChartAt_source x₀).inter (isOpen_extChartAt_source x₁)).mem_nhds ⟨hx₁, hx₁₁⟩
  have hg : ContinuousAt g x₁ := by
    have h1 : ContinuousAt (tangentCoordChange 𝓘(ℝ, E2) x₁ x₀) x₁ :=
      (continuousOn_tangentCoordChange x₁ x₀).continuousAt hN
    have h3 : ContinuousAt (tangentCoordChange 𝓘(ℝ, E2) x₀ x₁) x₁ :=
      (continuousOn_tangentCoordChange x₀ x₁).continuousAt hN'
    have h2 : ContinuousAt (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id X.j.J x₁) x₁ :=
      (X.j.smooth x₁).continuousAt
    have := (h1.clm_comp (h2.clm_comp h3)).clm_apply (continuousAt_const (y := areaE 0))
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp this
  have heq : ∀ x ∈ (extChartAt 𝓘(ℝ, E2) x₀).source ∩ (extChartAt 𝓘(ℝ, E2) x₁).source,
      g x = ((tangentCoordChange 𝓘(ℝ, E2) x x₀ x).comp ((X.j.J x).comp
        (tangentCoordChange 𝓘(ℝ, E2) x₀ x x))) (areaE 0) 1 := by
    intro x hx
    have hxx := mem_extChartAt_source (I := 𝓘(ℝ, E2)) x
    simp only [g]
    rw [inTangentCoordinates_eq _ _ _ (by simpa [← extChartAt_source (I := 𝓘(ℝ, E2))] using hx.2)
      (by simpa [← extChartAt_source (I := 𝓘(ℝ, E2))] using hx.2)]
    simp only [ContinuousLinearMap.comp_apply, id_eq]
    change (tangentCoordChange 𝓘(ℝ, E2) x₁ x₀ x (tangentCoordChange 𝓘(ℝ, E2) x x₁ x
      (X.j.J x (tangentCoordChange 𝓘(ℝ, E2) x₁ x x (tangentCoordChange 𝓘(ℝ, E2) x₀ x₁ x
        (areaE 0)))))) 1 = _
    rw [tangentCoordChange_comp ⟨⟨hx.1, hx.2⟩, hxx⟩, tangentCoordChange_comp ⟨⟨hxx, hx.2⟩, hx.1⟩]
  have hpre : ∀ᶠ y in 𝓝 y₀, X.areaPt x₀ y ∈
      (extChartAt 𝓘(ℝ, E2) x₀).source ∩ (extChartAt 𝓘(ℝ, E2) x₁).source := by
    have hc : ContinuousAt (X.areaPt x₀) y₀ := continuousAt_extChartAt_symm'' hy₀
    exact hc.preimage_mem_nhds (by
      exact ((isOpen_extChartAt_source x₀).inter (isOpen_extChartAt_source x₁)).mem_nhds
        ⟨hx₁, hx₁₁⟩)
  have hc : ContinuousAt (g ∘ X.areaPt x₀) y₀ :=
    hg.comp (continuousAt_extChartAt_symm'' hy₀)
  refine hc.congr ?_
  filter_upwards [hpre] with y hy
  simp only [Function.comp_apply, heq _ hy, areaJ, areaT]

lemma areaJ_ne {x₀ : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x₀).target) :
    X.areaJ x₀ y (areaE 0) 1 ≠ 0 :=
  area_J_ne _ (areaJ_sq hy)

/-- **The orientation sign is locally constant** on the chart target. -/
lemma areaSgn_eventually {x₀ : X.S} {y₀ : E2} (hy₀ : y₀ ∈ (extChartAt 𝓘(ℝ, E2) x₀).target) :
    ∀ᶠ y in 𝓝 y₀, X.areaSgn x₀ y = X.areaSgn x₀ y₀ := by
  have hc := continuousAt_areaJ hy₀
  rcases lt_or_gt_of_ne (areaJ_ne hy₀) with h | h
  · filter_upwards [hc.eventually_lt continuousAt_const h] with y hy
    simp [areaSgn, sign_neg hy, sign_neg h]
  · filter_upwards [continuousAt_const.eventually_lt hc h] with y hy
    simp [areaSgn, sign_pos hy, sign_pos h]

lemma continuousOn_areaSgn (x₀ : X.S) :
    ContinuousOn (X.areaSgn x₀) (extChartAt 𝓘(ℝ, E2) x₀).target := fun y hy =>
  (continuousAt_const.congr (Filter.EventuallyEq.symm (areaSgn_eventually hy))).continuousWithinAt

/-! ## Derivatives and smoothness in a chart -/

lemma mfderiv_areaPt {x₀ : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x₀).target) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) x₀).symm y ∧
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) x₀).symm y = X.areaT x₀ y := by
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) x₀).symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt (by simp)
  refine ⟨hd, ?_⟩
  rw [hd.mfderiv, areaT, areaPt, tangentCoordChange_def, (extChartAt 𝓘(ℝ, E2) x₀).right_inv hy]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, id_eq]
  rfl

/-- `T_x g` as a linear map `E2 →L F` (for `g` with values in a normed space). -/
def areaMD {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : X.S → F) (x : X.S) :
    E2 →L[ℝ] F :=
  mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, F) g x

/-- **The chain rule in a chart**: `D(g ∘ φ⁻¹)(y) = T_x g ∘ T`. -/
lemma hasFDerivAt_comp_areaPt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : X.S → F} {x₀ : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x₀).target)
    (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) g (X.areaPt x₀ y)) :
    HasFDerivAt (g ∘ X.areaPt x₀) ((X.areaMD g (X.areaPt x₀ y)).comp (X.areaT x₀ y)) y := by
  obtain ⟨hd, he⟩ := mfderiv_areaPt (X := X) hy
  have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (X.areaPt x₀) y (X.areaT x₀ y) := by
    rw [← he]; exact hd.hasMFDerivAt
  exact hasMFDerivAt_iff_hasFDerivAt.1 (hg.hasMFDerivAt.comp y h1)

lemma fderiv_comp_areaPt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : X.S → F} {x₀ : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x₀).target)
    (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) g (X.areaPt x₀ y)) (w : E2) :
    X.areaMD g (X.areaPt x₀ y) (X.areaT x₀ y w) = fderiv ℝ (g ∘ X.areaPt x₀) y w := by
  rw [(hasFDerivAt_comp_areaPt hy hg).fderiv]; rfl

lemma contDiffOn_comp_areaPt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} (hn : n ≤ ∞) {g : X.S → F} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) n g)
    (x₀ : X.S) : ContDiffOn ℝ n (g ∘ X.areaPt x₀) (extChartAt 𝓘(ℝ, E2) x₀).target := by
  have h := hg.comp_contMDiffOn ((contMDiffOn_extChartAt_symm (n := ∞) x₀).of_le hn)
  exact contMDiffOn_iff_contDiffOn.1 h

/-! ## Integrability and linearity -/

lemma integrableOn_target {x₀ : X.S} {h : E2 → ℝ}
    (hc : ContinuousOn h (extChartAt 𝓘(ℝ, E2) x₀).target) {K : Set X.S} (hK : IsCompact K)
    (hKs : K ⊆ (extChartAt 𝓘(ℝ, E2) x₀).source)
    (h0 : ∀ y ∈ (extChartAt 𝓘(ℝ, E2) x₀).target, X.areaPt x₀ y ∉ K → h y = 0) :
    IntegrableOn h (extChartAt 𝓘(ℝ, E2) x₀).target := by
  have hK' : IsCompact (extChartAt 𝓘(ℝ, E2) x₀ '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hKs)
  have hKt : extChartAt 𝓘(ℝ, E2) x₀ '' K ⊆ (extChartAt 𝓘(ℝ, E2) x₀).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt 𝓘(ℝ, E2) x₀).map_source (hKs hx)
  refine IntegrableOn.of_forall_diff_eq_zero ((hc.mono hKt).integrableOn_compact hK')
    (isOpen_extChartAt_target x₀).measurableSet fun y hy => h0 y hy.1 fun hk => hy.2
      ⟨_, hk, extChartAt_areaPt hy.1⟩

lemma chartIntegral_finsetSum {ι : Type*} (s : Finset ι) (x₀ : X.S)
    (σ : ι → X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ)
    (hint : ∀ k ∈ s, IntegrableOn (X.areaDens x₀ (σ k)) (extChartAt 𝓘(ℝ, E2) x₀).target) :
    X.chartIntegral x₀ (fun x => ∑ k ∈ s, σ k x) = ∑ k ∈ s, X.chartIntegral x₀ (σ k) := by
  have e : X.areaDens x₀ (fun x => ∑ k ∈ s, σ k x) = fun y => ∑ k ∈ s, X.areaDens x₀ (σ k) y := by
    funext y
    simp [areaDens, Finset.mul_sum]
  rw [chartIntegral_eq_areaDens, e, integral_finset_sum s hint]
  rfl

end NodalSurface

end GWMemoir
