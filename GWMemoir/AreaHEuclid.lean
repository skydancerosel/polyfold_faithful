import GWMemoir.AreaStokes

/-!
# Stokes on `ℝ²` for `w*ω`, `ω = dλ`, and maps of class `C¹`

A field of bilinear forms `ω` on a normed space `E` with a `C¹` primitive `λ`
(`λ'(p) a b - λ'(p) b a = ω(p) a b`, `AreaPrim`), a test function `φ` of class `C¹` with compact
support on `ℝ²` and a map `w : ℝ² → E`.  The quantity
`I(w) = ∫ φ · ω(w)(∂₀w, ∂₁w) + ∂₀φ · λ(w)(∂₁w) - ∂₁φ · λ(w)(∂₀w)` is the integral of
`d(φ · w*λ)`.

* `areaH_strong`: `I(w) = 0` for `w` of class `C²`.
* **`areaH_weak`**: `I(v) = 0` for `v` of class `C¹` with compact support (`E` finite
  dimensional): `v` is the limit of the mollified maps `ψ_n ⋆ v`, with their first derivatives,
  and the integrands converge dominatedly.
-/

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory

noncomputable section

namespace GWMemoir

/-- **A field of bilinear forms with a `C¹` primitive**: `ω = dλ`, i.e.
`λ'(p) a b - λ'(p) b a = ω(p) a b` with `λ' = Dλ` continuous. -/
structure AreaPrim (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  om : E → E →L[ℝ] E →L[ℝ] ℝ
  lam : E → E →L[ℝ] ℝ
  lam' : E → E →L[ℝ] E →L[ℝ] ℝ
  hasDeriv : ∀ p, HasFDerivAt lam (lam' p) p
  cont_lam' : Continuous lam'
  cont_om : Continuous om
  d_lam : ∀ p a b, lam' p a b - lam' p b a = om p a b

namespace AreaPrim

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : AreaPrim E)

lemma contDiff_lam : ContDiff ℝ 1 P.lam :=
  contDiff_one_iff_hasFDerivAt.2 ⟨P.lam', P.cont_lam', P.hasDeriv⟩

lemma continuous_lam : Continuous P.lam := P.contDiff_lam.continuous

/-- The integrand of `I(w)`. -/
def integrand (φ : E2 → ℝ) (w : E2 → E) (y : E2) : ℝ :=
  φ y * P.om (w y) (fderiv ℝ w y (areaE 0)) (fderiv ℝ w y (areaE 1)) +
    (fderiv ℝ φ y (areaE 0) * P.lam (w y) (fderiv ℝ w y (areaE 1)) -
      fderiv ℝ φ y (areaE 1) * P.lam (w y) (fderiv ℝ w y (areaE 0)))

/-- **`∫ d(φ · w*λ) = 0`** for `w` of class `C²` and `φ` of class `C¹` with compact support. -/
theorem areaH_strong {φ : E2 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {w : E2 → E} (hw : ContDiff ℝ 2 w) : ∫ y, P.integrand φ w y = 0 := by
  set G : Fin 2 → E2 → ℝ := fun a y => φ y * P.lam (w y) (fderiv ℝ w y (areaE a)) with hG
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hDw : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (by norm_num)
  have hGc : ∀ a, ContDiff ℝ 1 (G a) := fun a =>
    hφ.mul ((P.contDiff_lam.comp hw1).clm_apply (hDw.clm_apply contDiff_const))
  have hGs : ∀ a, HasCompactSupport (G a) := fun a => hφc.mul_right
  have hGd : ∀ a b y, fderiv ℝ (G a) y (areaE b) =
      fderiv ℝ φ y (areaE b) * P.lam (w y) (fderiv ℝ w y (areaE a)) +
        φ y * (P.lam' (w y) (fderiv ℝ w y (areaE b)) (fderiv ℝ w y (areaE a)) +
          P.lam (w y) (fderiv ℝ (fderiv ℝ w) y (areaE b) (areaE a))) := by
    intro a b y
    have hφd : HasFDerivAt φ (fderiv ℝ φ y) y :=
      (hφ.differentiable one_ne_zero y).hasFDerivAt
    have hwd : HasFDerivAt w (fderiv ℝ w y) y := (hw1.differentiable one_ne_zero y).hasFDerivAt
    have hDwd : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) y) y :=
      (hDw.differentiable one_ne_zero y).hasFDerivAt
    have hl := (P.hasDeriv (w y)).comp y hwd
    have hDa := hDwd.clm_apply (hasFDerivAt_const (areaE a) y)
    have hL := hl.clm_apply hDa
    have hm := hφd.mul hL
    rw [show fderiv ℝ (G a) y = _ from hm.fderiv]
    simp
    ring
  have hdiv : ∫ y, (fderiv ℝ (G 1) y (areaE 0) - fderiv ℝ (G 0) y (areaE 1)) = 0 := by
    rw [integral_sub (area_integrable_fderiv (hGc 1) (hGs 1) _)
      (area_integrable_fderiv (hGc 0) (hGs 0) _), area_integral_fderiv_eq_zero (hGc 1) (hGs 1),
      area_integral_fderiv_eq_zero (hGc 0) (hGs 0), sub_zero]
  rw [← hdiv]
  congr 1
  funext y
  have hsym : fderiv ℝ (fderiv ℝ w) y (areaE 0) (areaE 1) =
      fderiv ℝ (fderiv ℝ w) y (areaE 1) (areaE 0) :=
    (hw.contDiffAt.isSymmSndFDerivAt (by simp)) _ _
  have hd := P.d_lam (w y) (fderiv ℝ w y (areaE 0)) (fderiv ℝ w y (areaE 1))
  rw [hGd 1 0 y, hGd 0 1 y, hsym, integrand]
  linear_combination (-φ y) * hd

/-! ## Maps of class `C¹`: mollification -/

lemma continuous_integrand {φ : E2 → ℝ} (hφ : ContDiff ℝ 1 φ) {w : E2 → E}
    (hw : ContDiff ℝ 1 w) : Continuous (P.integrand φ w) := by
  have hDφ := hφ.continuous_fderiv one_ne_zero
  have hDw := hw.continuous_fderiv one_ne_zero
  have hDa : ∀ a : Fin 2, Continuous fun y => fderiv ℝ w y (areaE a) := fun a =>
    hDw.clm_apply continuous_const
  have hDφa : ∀ a : Fin 2, Continuous fun y => fderiv ℝ φ y (areaE a) := fun a =>
    hDφ.clm_apply continuous_const
  have hom := P.cont_om.comp hw.continuous
  have hl := P.continuous_lam.comp hw.continuous
  exact (hφ.continuous.mul ((hom.clm_apply (hDa 0)).clm_apply (hDa 1))).add
    (((hDφa 0).mul (hl.clm_apply (hDa 1))).sub ((hDφa 1).mul (hl.clm_apply (hDa 0))))

lemma integrand_eq_zero_of_notMem {φ : E2 → ℝ} (w : E2 → E) {y : E2} (hy : y ∉ tsupport φ) :
    P.integrand φ w y = 0 := by
  have h1 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
  have h2 : fderiv ℝ φ y = 0 := by
    by_contra h
    exact hy (support_fderiv_subset ℝ h)
  simp [integrand, h1, h2]

lemma abs_integrand_le {φ : E2 → ℝ} {w : E2 → E} {y : E2} {Cφ C0 C1 Cω Cl A0 A1 : ℝ}
    (hφy : |φ y| ≤ Cφ) (h0 : |fderiv ℝ φ y (areaE 0)| ≤ C0)
    (h1 : |fderiv ℝ φ y (areaE 1)| ≤ C1) (hω : ‖P.om (w y)‖ ≤ Cω) (hl : ‖P.lam (w y)‖ ≤ Cl)
    (ha : ‖fderiv ℝ w y (areaE 0)‖ ≤ A0) (hb : ‖fderiv ℝ w y (areaE 1)‖ ≤ A1) :
    |P.integrand φ w y| ≤ Cφ * (Cω * A0 * A1) + (C0 * (Cl * A1) + C1 * (Cl * A0)) := by
  have hA0 : 0 ≤ A0 := (norm_nonneg _).trans ha
  have hA1 : 0 ≤ A1 := (norm_nonneg _).trans hb
  have hCω : 0 ≤ Cω := (norm_nonneg _).trans hω
  have hCl : 0 ≤ Cl := (norm_nonneg _).trans hl
  have hCφ : 0 ≤ Cφ := (abs_nonneg _).trans hφy
  have hC0 : 0 ≤ C0 := (abs_nonneg _).trans h0
  have hC1 : 0 ≤ C1 := (abs_nonneg _).trans h1
  have e1 : |P.om (w y) (fderiv ℝ w y (areaE 0)) (fderiv ℝ w y (areaE 1))| ≤ Cω * A0 * A1 := by
    rw [← Real.norm_eq_abs]
    refine ((P.om (w y)).le_opNorm₂ _ _).trans ?_
    gcongr
  have e2 : ∀ a : Fin 2, ∀ A, ‖fderiv ℝ w y (areaE a)‖ ≤ A →
      |P.lam (w y) (fderiv ℝ w y (areaE a))| ≤ Cl * A := by
    intro a A hA
    rw [← Real.norm_eq_abs]
    refine ((P.lam (w y)).le_opNorm _).trans ?_
    gcongr
  unfold integrand
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sub _ _).trans (add_le_add ?_ ?_)))
  · rw [abs_mul]; exact mul_le_mul hφy e1 (abs_nonneg _) hCφ
  · rw [abs_mul]; exact mul_le_mul h0 (e2 1 A1 hb) (abs_nonneg _) hC0
  · rw [abs_mul]; exact mul_le_mul h1 (e2 0 A0 ha) (abs_nonneg _) hC1

end AreaPrim

/-- The mollifiers: `r_in = 1/(n+1)`, `r_out = 2/(n+1)`. -/
def areaHBump (n : ℕ) : ContDiffBump (0 : E2) where
  rIn := 1 / ((n : ℝ) + 1)
  rOut := 2 * (1 / ((n : ℝ) + 1))
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith

lemma areaHBump_rOut : Tendsto (fun n : ℕ => (areaHBump n).rOut) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  simpa [areaHBump] using h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The mollified map `ψ_n ⋆ v`. -/
def areaHMoll (n : ℕ) (v : E2 → E) : E2 → E :=
  convolution ((areaHBump n).normed volume) v (ContinuousLinearMap.lsmul ℝ ℝ) volume

lemma areaHMoll_contDiff (n : ℕ) {v : E2 → E} (hv : Continuous v) :
    ContDiff ℝ 2 (areaHMoll n v) :=
  (areaHBump n).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (n := 2) (areaHBump n).contDiff_normed hv.locallyIntegrable

lemma areaHMoll_fderiv (n : ℕ) {v : E2 → E} (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v)
    (y e : E2) :
    fderiv ℝ (areaHMoll n v) y e = areaHMoll n (fun z => fderiv ℝ v z e) y := by
  have hf : LocallyIntegrable ((areaHBump n).normed volume) volume :=
    (areaHBump n).continuous_normed.locallyIntegrable
  have h := hvc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf hv y
  unfold areaHMoll
  rw [h.fderiv]
  exact convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hf (hvc.fderiv (𝕜 := ℝ))
    (hv.continuous_fderiv one_ne_zero) y e

lemma areaHMoll_tendsto {v : E2 → E} (hv : Continuous v) (y : E2) :
    Tendsto (fun n => areaHMoll n v y) atTop (𝓝 (v y)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous areaHBump_rOut hv y

lemma norm_areaHMoll_le (n : ℕ) {v : E2 → E} (hv : Continuous v) {M : ℝ} (hM : ∀ z, ‖v z‖ ≤ M)
    (y : E2) : ‖areaHMoll n v y‖ ≤ 3 * M := by
  have h := (areaHBump n).dist_normed_convolution_le (μ := volume) (x₀ := y) (ε := 2 * M)
    hv.aestronglyMeasurable fun x _ => by
      refine (dist_le_norm_add_norm _ _).trans ?_
      linarith [hM x, hM y]
  have h' : dist (areaHMoll n v y) (v y) ≤ 2 * M := h
  rw [dist_eq_norm] at h'
  have := norm_le_norm_add_norm_sub' (areaHMoll n v y) (v y)
  linarith [hM y]

lemma area_tendsto_apply {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℕ → F →L[ℝ] G} {A : F →L[ℝ] G} {x : ℕ → F}
    {a : F} (hf : Tendsto f atTop (𝓝 A)) (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n => f n (x n)) atTop (𝓝 (A a)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := G)).continuous.tendsto (A, a)).comp
    (hf.prodMk_nhds hx)

namespace AreaPrim

variable [FiniteDimensional ℝ E] (P : AreaPrim E)

/-- **`∫ d(φ · v*λ) = 0` for `v` of class `C¹` with compact support**: the limit of the
identity for the mollified maps `ψ_n ⋆ v` (`areaH_strong`), by dominated convergence. -/
theorem areaH_weak {φ : E2 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {v : E2 → E} (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) :
    ∫ y, P.integrand φ v y = 0 := by
  set w : ℕ → E2 → E := fun n => areaHMoll n v with hw
  have hwc : ∀ n, ContDiff ℝ 2 (w n) := fun n => areaHMoll_contDiff n hv.continuous
  have hD : ∀ n y (a : Fin 2), fderiv ℝ (w n) y (areaE a) =
      areaHMoll n (fun z => fderiv ℝ v z (areaE a)) y := fun n y a =>
    areaHMoll_fderiv n hv hvc y _
  have hDc : ∀ a : Fin 2, Continuous fun z => fderiv ℝ v z (areaE a) := fun a =>
    (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDs : ∀ a : Fin 2, HasCompactSupport fun z => fderiv ℝ v z (areaE a) := fun a =>
    hvc.fderiv_apply (𝕜 := ℝ) _
  -- bounds
  obtain ⟨M, hM⟩ := hv.continuous.bounded_above_of_compact_support hvc
  obtain ⟨M0, hM0⟩ := (hDc 0).bounded_above_of_compact_support (hDs 0)
  obtain ⟨M1, hM1⟩ := (hDc 1).bounded_above_of_compact_support (hDs 1)
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hDφc : ∀ a : Fin 2, Continuous fun z => fderiv ℝ φ z (areaE a) := fun a =>
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C0, hC0⟩ := (hDφc 0).bounded_above_of_compact_support (hφc.fderiv_apply (𝕜 := ℝ) _)
  obtain ⟨C1, hC1⟩ := (hDφc 1).bounded_above_of_compact_support (hφc.fderiv_apply (𝕜 := ℝ) _)
  obtain ⟨Cω, hCω⟩ := (isCompact_closedBall (0 : E) (3 * M)).exists_bound_of_continuousOn
    P.cont_om.continuousOn
  obtain ⟨Cl, hCl⟩ := (isCompact_closedBall (0 : E) (3 * M)).exists_bound_of_continuousOn
    P.continuous_lam.continuousOn
  set B : ℝ := Cφ * (Cω * (3 * M0) * (3 * M1)) + (C0 * (Cl * (3 * M1)) + C1 * (Cl * (3 * M0)))
  set bound : E2 → ℝ := (tsupport φ).indicator fun _ => B with hbound
  have hbi : Integrable bound := by
    rw [hbound, integrable_indicator_iff (isClosed_tsupport φ).measurableSet]
    exact integrableOn_const (hφc.isCompact.measure_lt_top.ne)
  have hb : ∀ n, ∀ y, ‖P.integrand φ (w n) y‖ ≤ bound y := by
    intro n y
    by_cases hy : y ∈ tsupport φ
    · rw [hbound, indicator_of_mem hy, Real.norm_eq_abs]
      have hwy : w n y ∈ Metric.closedBall (0 : E) (3 * M) := by
        rw [mem_closedBall_zero_iff]; exact norm_areaHMoll_le n hv.continuous hM y
      refine P.abs_integrand_le (by simpa using hCφ y) (by simpa using hC0 y) (by simpa using hC1 y)
        (hCω _ hwy) (hCl _ hwy) ?_ ?_
      · rw [hD]; exact norm_areaHMoll_le n (hDc 0) hM0 y
      · rw [hD]; exact norm_areaHMoll_le n (hDc 1) hM1 y
    · rw [P.integrand_eq_zero_of_notMem _ hy, hbound, indicator_of_notMem hy]; simp
  have hlim : ∀ y, Tendsto (fun n => P.integrand φ (w n) y) atTop (𝓝 (P.integrand φ v y)) := by
    intro y
    have T : Tendsto (fun n => w n y) atTop (𝓝 (v y)) := areaHMoll_tendsto hv.continuous y
    have Ta : ∀ a : Fin 2, Tendsto (fun n => fderiv ℝ (w n) y (areaE a)) atTop
        (𝓝 (fderiv ℝ v y (areaE a))) := fun a => by
      simp_rw [hD]; exact areaHMoll_tendsto (hDc a) y
    have Tω := (P.cont_om.tendsto (v y)).comp T
    have Tl := (P.continuous_lam.tendsto (v y)).comp T
    unfold integrand
    refine (tendsto_const_nhds.mul (area_tendsto_apply (area_tendsto_apply Tω (Ta 0)) (Ta 1))).add
      ((tendsto_const_nhds.mul (area_tendsto_apply Tl (Ta 1))).sub
        (tendsto_const_nhds.mul (area_tendsto_apply Tl (Ta 0))))
  have hconv := tendsto_integral_of_dominated_convergence bound
    (fun n => (P.continuous_integrand hφ ((hwc n).of_le (by norm_num))).aestronglyMeasurable)
    hbi (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall hlim)
  have h0 : ∀ n, ∫ y, P.integrand φ (w n) y = 0 := fun n => P.areaH_strong hφ hφc (hwc n)
  simp only [h0] at hconv
  exact tendsto_nhds_unique hconv tendsto_const_nhds

end AreaPrim

end GWMemoir
