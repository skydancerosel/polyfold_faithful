import GWMemoir.P1OrjB1

/-!
# Smooth complex linear isomorphisms between the pull-backs of `TS²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and p. 93 (the
transport `Γ`), for maps `S² → S²`.

* `P1olbFr v w g`: `g(y) : T_{v(y)}S² → T_{w(y)}S²` is complex linear, invertible and smooth in
  `y` (read in the charts at `v(y₀)`, `w(y₀)` near every `y₀`);
* `P1olbFr.comp`, `P1olbFr.symm`: compositions and inverses; `P1olbFr.bunSmoothD`: smoothness in
  the charts at arbitrary centres; `P1olbFr.mat`: `Ψ g Ψ⁻¹` is a smooth matrix function;
* `P1olbFr.aut`: the tangent map of a holomorphic automorphism;
* `p1olbHm`, **`P1olbFr.hemi`**: `x ↦ ½((x - ⟪e, x⟫ e) - e × (y × x))` from `T_yS²` to `T_eS²` for
  `⟪y, e⟫ > 0`;
* **`p1olb_exists_fr`**: if `u = M_p ∘ G ∘ χ` as in `P1olbHemi`, then `TS² ≅ u*TS²` as smooth
  complex bundles.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-- **Smooth complex linear isomorphisms `T_{v(y)}S² → T_{w(y)}S²`.** -/
structure P1olbFr (v w : sphere3.S → S2) (g : sphere3.S → E2 →L[ℝ] E2) : Prop where
  unit : ∀ y, IsUnit (g y)
  cx : ∀ y x, g y (jStdMap (v y) x) = jStdMap (w y) (g y x)
  smooth : ∀ y₀ : sphere3.S,
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (bunMat v w g y₀) y₀

/-- The chart changes at two points are inverse to each other. -/
theorem p1olb_tcc_inv {c y : S2} (hy : y ∈ (chartAt E2 c).source) (x : E2) :
    tangentCoordChange 𝓘(ℝ, E2) y c y (tangentCoordChange 𝓘(ℝ, E2) c y y x) = x := by
  have hy' : y ∈ (extChartAt 𝓘(ℝ, E2) c).source := by rwa [extChartAt_source]
  rw [tangentCoordChange_comp (I := 𝓘(ℝ, E2)) ⟨⟨hy', mem_extChartAt_source _⟩, hy'⟩,
    tangentCoordChange_self hy']

theorem p1olb_tcc_inv' {c y : S2} (hy : y ∈ (chartAt E2 c).source) (x : E2) :
    tangentCoordChange 𝓘(ℝ, E2) c y y (tangentCoordChange 𝓘(ℝ, E2) y c y x) = x := by
  have hy' : y ∈ (extChartAt 𝓘(ℝ, E2) c).source := by rwa [extChartAt_source]
  rw [tangentCoordChange_comp (I := 𝓘(ℝ, E2)) ⟨⟨mem_extChartAt_source _, hy'⟩,
    mem_extChartAt_source _⟩, tangentCoordChange_self (mem_extChartAt_source _)]

namespace P1olbFr

variable {u v w : sphere3.S → S2} {g g' : sphere3.S → E2 →L[ℝ] E2}

theorem near (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v) (c : sphere3.S) {y₀ : sphere3.S}
    (h : v y₀ ∈ (chartAt E2 (v c)).source) :
    ∀ᶠ y in 𝓝 y₀, v y ∈ (chartAt E2 (v c)).source :=
  hv.continuous.continuousAt.eventually_mem ((chartAt E2 (v c)).open_source.mem_nhds h)

/-- Compositions. -/
theorem comp (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v) (hg' : P1olbFr v w g')
    (hg : P1olbFr u v g) : P1olbFr u w fun y => (g' y).comp (g y) where
  unit y := (hg'.unit y).mul (hg.unit y)
  cx y x := by
    change g' y (g y (jStdMap (u y) x)) = jStdMap (w y) (g' y (g y x))
    rw [hg.cx, hg'.cx]
  smooth y₀ := by
    refine ((hg'.smooth y₀).clm_comp (hg.smooth y₀)).congr_of_eventuallyEq ?_
    filter_upwards [near hv y₀ (mem_chart_source E2 (v y₀))] with y hy
    ext1 x
    simp only [bunMat, ContinuousLinearMap.comp_apply]
    rw [p1olb_tcc_inv' hy]

/-- `Ψ g Ψ⁻¹ = bunMat` in the charts at arbitrary centres. -/
theorem bunSmoothD (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v) (hg : P1olbFr u v g) : BunSmoothD u v g := by
  intro c y₁ h1 h2
  have k1 := (s2_contMDiffAt_tcc h1 (mem_chart_source E2 (u y₁))).comp y₁ (hu y₁)
  have k2 := (s2_contMDiffAt_tcc (mem_chart_source E2 (v y₁)) h2).comp y₁ (hv y₁)
  refine (k2.clm_comp ((hg.smooth y₁).clm_comp k1)).congr_of_eventuallyEq ?_
  filter_upwards [near hu y₁ (mem_chart_source E2 (u y₁)),
    near hv y₁ (mem_chart_source E2 (v y₁)), near hu c h1, near hv c h2] with y a1 a2 a3 a4
  ext1 x
  simp only [bunMat, ContinuousLinearMap.comp_apply, Function.comp_apply]
  have b1 : ∀ {z : S2} {t : S2}, t ∈ (chartAt E2 z).source →
      t ∈ (extChartAt 𝓘(ℝ, E2) z).source := fun h => by rwa [extChartAt_source]
  have e1 : tangentCoordChange 𝓘(ℝ, E2) (u y₁) (u y) (u y)
      (tangentCoordChange 𝓘(ℝ, E2) (u c) (u y₁) (u y) x) =
      tangentCoordChange 𝓘(ℝ, E2) (u c) (u y) (u y) x :=
    tangentCoordChange_comp (I := 𝓘(ℝ, E2)) ⟨⟨b1 a3, b1 a1⟩, mem_extChartAt_source _⟩
  rw [e1]
  exact (tangentCoordChange_comp (I := 𝓘(ℝ, E2)) ⟨⟨mem_extChartAt_source _, b1 a2⟩, b1 a4⟩).symm

/-- Inverses. -/
theorem symm (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v)
    (hg : P1olbFr u v g) : P1olbFr v u fun y => Ring.inverse (g y) where
  unit y := (hg.unit y).ringInverse
  cx y x := by
    have h1 : ∀ x, Ring.inverse (g y) (g y x) = x := fun x =>
      congrArg (fun T : E2 →L[ℝ] E2 => T x) (Ring.inverse_mul_cancel _ (hg.unit y))
    have h2 : ∀ x, g y (Ring.inverse (g y) x) = x := fun x =>
      congrArg (fun T : E2 →L[ℝ] E2 => T x) (Ring.mul_inverse_cancel _ (hg.unit y))
    conv_lhs => rw [← h2 x]
    rw [← hg.cx, h1]
  smooth y₀ := by
    have hb : ∀ y, u y ∈ (chartAt E2 (u y₀)).source → v y ∈ (chartAt E2 (v y₀)).source →
        bunMat v u (fun y => Ring.inverse (g y)) y₀ y * bunMat u v g y₀ y = 1 ∧
        bunMat u v g y₀ y * bunMat v u (fun y => Ring.inverse (g y)) y₀ y = 1 := by
      intro y a1 a2
      have h1 : ∀ x, Ring.inverse (g y) (g y x) = x := fun x =>
        congrArg (fun T : E2 →L[ℝ] E2 => T x) (Ring.inverse_mul_cancel _ (hg.unit y))
      have h2 : ∀ x, g y (Ring.inverse (g y) x) = x := fun x =>
        congrArg (fun T : E2 →L[ℝ] E2 => T x) (Ring.mul_inverse_cancel _ (hg.unit y))
      constructor <;> ext1 x <;>
        simp only [bunMat, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      · rw [p1olb_tcc_inv' a2, h1, p1olb_tcc_inv a1]; rfl
      · rw [p1olb_tcc_inv' a1, h2, p1olb_tcc_inv a2]; rfl
    have h0 := hb y₀ (mem_chart_source E2 (u y₀)) (mem_chart_source E2 (v y₀))
    have hi : ContDiffAt ℝ ∞ Ring.inverse (bunMat u v g y₀ y₀) :=
      contDiffAt_ringInverse ℝ (⟨_, _, h0.2, h0.1⟩ : (E2 →L[ℝ] E2)ˣ)
    refine ((contMDiffAt_iff_contDiffAt.2 hi).comp y₀ (hg.smooth y₀)).congr_of_eventuallyEq ?_
    filter_upwards [near hu y₀ (mem_chart_source E2 (u y₀)),
      near hv y₀ (mem_chart_source E2 (v y₀))] with y a1 a2
    have h := hb y a1 a2
    exact (Ring.inverse_unit (⟨_, _, h.2, h.1⟩ : (E2 →L[ℝ] E2)ˣ)).symm

/-- **`Ψ_v g Ψ_u⁻¹` is a smooth matrix function.** -/
theorem mat (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v)
    (hg : P1olbFr u v g) :
    IsSmoothMat fun y => (s2Psi (v y)).comp ((g y).comp (s2PsiInv (u y))) := fun y₀ => by
  have k1 := S2Deg.contMDiffAt_psiInvM hu y₀ (mem_chart_source E2 (u y₀))
  have k2 := S2Deg.contMDiffAt_psiM hv y₀ (mem_chart_source E2 (v y₀))
  refine (k2.clm_comp ((hg.smooth y₀).clm_comp k1)).congr_of_eventuallyEq ?_
  filter_upwards [near hu y₀ (mem_chart_source E2 (u y₀)),
    near hv y₀ (mem_chart_source E2 (v y₀))] with y a1 a2
  ext1 x
  simp only [bunMat, ContinuousLinearMap.comp_apply]
  rw [S2Deg.psiInvM_eq a1, p1olb_tcc_inv' a1, S2Deg.psiM_tcc a2]

/-- **The tangent map of a holomorphic automorphism.** -/
theorem aut (Φ : HolAutS2) (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v) :
    P1olbFr v (fun y => Φ.φ (v y)) fun y => Φ.d (v y) where
  unit y := ⟨⟨Φ.d (v y), Φ.dinv (v y), ContinuousLinearMap.ext fun x => Φ.d_dinv _ x,
    ContinuousLinearMap.ext fun x => Φ.dinv_d _ x⟩, rfl⟩
  cx y x := (Φ.holo (v y) x).symm
  smooth y₀ := (contMDiffAt_tcMat Φ.smooth_φ (mem_chart_source E2 (v y₀))
    (mem_chart_source E2 (Φ.φ (v y₀)))).comp y₀ (hv y₀)

end P1olbFr

/-! ## The isomorphism between the tangent spaces at two points of a hemisphere -/

/-- `x ↦ (x - ⟪e, x⟫ e) - e × (y × x)` on `ℝ³`. -/
def p1olbHm (y e : E3) : E3 →L[ℝ] E3 :=
  (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ e).smulRight e) - (crossL e).comp (crossL y)

theorem p1olbHm_apply (y e x : E3) :
    p1olbHm y e x = (x - inner ℝ e x • e) - crossL e (crossL y x) := rfl

theorem p1olb_contDiff_Hm : ContDiff ℝ ∞ fun q : E3 × E3 => p1olbHm q.1 q.2 := by
  refine contDiff_clm_apply_iff.2 fun x => ?_
  simp only [p1olbHm_apply]
  have c1 : ContDiff ℝ ∞ fun q : E3 × E3 => crossL q.1 x :=
    (crossL.contDiff.comp contDiff_fst).clm_apply contDiff_const
  exact (contDiff_const.sub ((contDiff_snd.inner ℝ contDiff_const).smul contDiff_snd)).sub
    ((crossL.contDiff.comp contDiff_snd).clm_apply c1)

theorem p1olb_Hm_smooth {a b : S2 → E3} {y₀ : S2} (ha : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ a y₀)
    (hb : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ b y₀) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ (fun y => p1olbHm (a y) (b y)) y₀ :=
  ContMDiffAt.comp (g := fun q : E3 × E3 => p1olbHm q.1 q.2) (f := fun y => (a y, b y)) y₀
    p1olb_contDiff_Hm.contMDiff.contMDiffAt (ha.prodMk_space hb)

/-- The map `T_yS² → T_eS²`. -/
def p1olbHg (y e : S2) : E2 →L[ℝ] E2 := (retrD e).comp ((p1olbHm y e).comp (incD y))

theorem p1olbHm_perp (y e : S2) (x : E3) : inner ℝ (e : E3) (p1olbHm y e x) = 0 := by
  rw [p1olbHm_apply, inner_sub_right, inner_crossL_self, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
  ring

theorem p1olbHg_inc (y e : S2) (x : E2) : incD e (p1olbHg y e x) = p1olbHm y e (incD y x) :=
  incD_retrD_of_perp e (p1olbHm_perp y e _)

theorem p1olb_incD_j (y : S2) (x : E2) : incD y (jStdMap y x) = crossL y (incD y x) :=
  incD_retrD_of_perp y (inner_crossL_self _ _)

theorem p1olb_incD_inj (y : S2) {x x' : E2} (h : incD y x = incD y x') : x = x' := by
  rw [← retrD_incD y x, h, retrD_incD]

theorem p1olbHg_cx (y e : S2) (x : E2) :
    p1olbHg y e (jStdMap y x) = jStdMap e (p1olbHg y e x) := by
  refine p1olb_incD_inj e ?_
  have he : inner ℝ (e : E3) (e : E3) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have hy : inner ℝ (y : E3) (y : E3) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have hee : crossL (e : E3) (e : E3) = 0 := by
    have h := crossL_apply (e : E3) (e : E3)
    rw [h, cross_self]; rfl
  rw [p1olbHg_inc, p1olb_incD_j, p1olb_incD_j, p1olbHg_inc, p1olbHm_apply, p1olbHm_apply,
    crossL_crossL, inner_incD, hy]
  simp only [map_sub, map_smul, hee, crossL_crossL, he]
  simp only [zero_smul, one_smul, smul_zero, zero_sub, sub_zero]
  abel

theorem p1olbHg_unit {y e : S2} (h : e ∈ ncM_hemi y) : IsUnit (p1olbHg y e) := by
  have ht : 0 < inner ℝ (y : E3) (e : E3) := h
  have hi : Injective (p1olbHg y e) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    set a : E3 := incD y x with ha
    have hya : inner ℝ (y : E3) a = 0 := inner_incD y x
    have h1 : p1olbHm y e a = 0 := by rw [← p1olbHg_inc, hx, map_zero]
    have h2 := congrArg (fun b : E3 => inner ℝ b a) h1
    simp only [p1olbHm_apply, inner_sub_left, inner_smul_left, p1bvg_cross _ _ _ hya,
      inner_zero_left, conj_trivial] at h2
    have h3 : inner ℝ (e : E3) a * inner ℝ (e : E3) a ≤ inner ℝ a a := by
      have h4 := real_inner_mul_inner_self_le (e : E3) a
      rwa [real_inner_self_eq_norm_sq (e : E3), norm_eq_of_mem_sphere, one_pow, one_mul] at h4
    have h5 : inner ℝ a a = (0 : ℝ) := by
      have h6 : (0 : ℝ) ≤ inner ℝ a a := real_inner_self_nonneg
      nlinarith
    exact p1olb_incD_inj y (by rw [map_zero]; exact inner_self_eq_zero.1 h5)
  have hs : Surjective (p1olbHg y e) := LinearMap.surjective_of_injective
    (f := (p1olbHg y e : E2 →ₗ[ℝ] E2)) hi
  exact ⟨ContinuousLinearEquiv.toUnit (ContinuousLinearEquiv.ofBijective (p1olbHg y e)
    (LinearMap.ker_eq_bot.2 hi) (LinearMap.range_eq_top.2 hs)), rfl⟩

/-- `ι_* : T_yS² → ℝ³` in the chart at `x₀` is smooth. -/
theorem p1olb_incD_smooth (x₀ : S2) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E3) ∞
    (fun x : S2 => (incD x).comp (tangentCoordChange 𝓘(ℝ, E2) x₀ x x)) x₀ := by
  have hA : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E3) ∞
      (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E3) id (Subtype.val : S2 → E3) incD x₀) x₀ :=
    (contMDiff_coe_sphere (m := ∞) (n := 2) x₀).mfderiv_const top_add_one_le
  refine hA.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E2 x₀).open_source.mem_nhds (mem_chart_source E2 x₀)] with x hx
  have hy : (x : E3) ∈ (chartAt E3 (x₀ : E3)).source := by rw [chartAt_self_eq]; trivial
  rw [inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E3)) id Subtype.val incD hx hy]
  simp only [id, tangentBundleCore_coordChange_model_space, ContinuousLinearMap.id_comp]

/-- `T retr : ℝ³ → T_yS²` in the chart at `x₀` is smooth. -/
theorem p1olb_retrD_smooth (x₀ : S2) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3 →L[ℝ] E2) ∞
    (fun x : S2 => (tangentCoordChange 𝓘(ℝ, E2) x x₀ x).comp (retrD x)) x₀ := by
  have hf : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E2) ∞
      (Function.uncurry fun _ : S2 => retr) (x₀, (x₀ : E3)) :=
    (contMDiffAt_retr x₀).comp (x₀, (x₀ : E3)) contMDiffAt_snd
  have hB := ContMDiffAt.mfderiv (fun _ : S2 => retr) (Subtype.val : S2 → E3) hf
    (contMDiff_coe_sphere (m := ∞) (n := 2) x₀) top_add_one_le
  refine hB.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E2 x₀).open_source.mem_nhds (mem_chart_source E2 x₀)] with x hx
  have hy : (x : E3) ∈ (chartAt E3 (x₀ : E3)).source := by rw [chartAt_self_eq]; trivial
  have hx' : retr x ∈ (chartAt E2 (retr x₀)).source := by rw [retr_coe, retr_coe]; exact hx
  have h := inTangentCoordinates_eq (I := 𝓘(ℝ, E3)) (I' := 𝓘(ℝ, E2)) Subtype.val
    (fun x : S2 => retr x) (fun x : S2 => retrD x) hy hx'
  refine Eq.trans ?_ h.symm
  simp only [retr_coe, tangentBundleCore_coordChange_model_space, ContinuousLinearMap.comp_id]

/-- **`T_{v(y)}S² ≅ T_{w(y)}S²`** for smooth `v`, `w` with `w(y)` in the hemisphere of `v(y)`. -/
theorem P1olbFr.hemi {v w : sphere3.S → S2} (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v)
    (hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ w) (h : ∀ y, w y ∈ ncM_hemi (v y)) :
    P1olbFr v w fun y => p1olbHg (v y) (w y) where
  unit y := p1olbHg_unit (h y)
  cx y x := p1olbHg_cx _ _ x
  smooth y₀ := by
    have k1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E3) ∞
        (fun y => (incD (v y)).comp (tangentCoordChange 𝓘(ℝ, E2) (v y₀) (v y) (v y))) y₀ :=
      (p1olb_incD_smooth (v y₀)).comp y₀ (hv y₀)
    have k2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3 →L[ℝ] E2) ∞
        (fun y => (tangentCoordChange 𝓘(ℝ, E2) (w y) (w y₀) (w y)).comp (retrD (w y))) y₀ :=
      (p1olb_retrD_smooth (w y₀)).comp y₀ (hw y₀)
    have k3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3 →L[ℝ] E3) ∞
        (fun y => p1olbHm (v y : E3) (w y : E3)) y₀ := by
      have a1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (fun y => (v y : E3)) y₀ :=
        ((contMDiff_coe_sphere (m := ∞) (n := 2)) _).comp y₀ (hv y₀)
      have a2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (fun y => (w y : E3)) y₀ :=
        ((contMDiff_coe_sphere (m := ∞) (n := 2)) _).comp y₀ (hw y₀)
      exact p1olb_Hm_smooth a1 a2
    refine (k2.clm_comp (k3.clm_comp k1)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    ext1 x
    simp only [bunMat, p1olbHg, ContinuousLinearMap.comp_apply]

/-- A holomorphic diffeomorphism as an automorphism. -/
def p1olbAut {χ : S2D} (hχ : P1BvgHol χ) : HolAutS2 where
  φ := χ
  ψ := χ.symm
  smooth_φ := χ.contMDiff
  smooth_ψ := χ.symm.contMDiff
  left := χ.symm_apply_apply
  right := χ.apply_symm_apply
  holo y v := (congrArg (fun T : E2 →L[ℝ] E2 => T v) (hχ y)).symm

/-- **`TS² ≅ u*TS²`** for the maps `u = M_p ∘ G ∘ χ` of `P1olbHemi`. -/
theorem p1olb_exists_fr {C : P1ggCentre} (h : P1olbHemi C) : ∃ g, P1olbFr ncMU C.u g := by
  obtain ⟨χ, p, hχ, hh⟩ := h
  have h1 : P1olbFr ncMU χ _ := P1olbFr.aut (p1olbAut hχ) contMDiff_ncMU
  have hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun y => p1MobInv p (C.u y) :=
    (p1MobAut p).smooth_ψ.comp C.hu
  have h2 : P1olbFr χ (fun y => p1MobInv p (C.u y)) _ := P1olbFr.hemi χ.contMDiff hw hh
  have h3 := P1olbFr.aut (p1MobAut p) hw
  have e : (fun y => (p1MobAut p).φ (p1MobInv p (C.u y))) = C.u :=
    funext fun y => p1Mob_p1MobInv p _
  rw [e] at h3
  exact ⟨_, P1olbFr.comp hw h3 (P1olbFr.comp χ.contMDiff h2 h1)⟩

end GWMemoir
