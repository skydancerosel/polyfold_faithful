import GWMemoir.CauchyTransform
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The equation `∂̄f = g` near a point, and holomorphic frames

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11):
local facts for the index formula.  `W` is a finite-dimensional complex vector space,
`∂̄ = ½ (∂_x + i ∂_y)`.

* `dbarW`: `∂̄` for functions `ℂ → W`; `dbarW_eq_zero_iff`, `dbarW_clm_apply`, `dbarW_comp_hol`.
* **`exists_dbar_near`**: `∂̄k = s` near a point has a smooth solution for smooth `s`.
* **`analyticAt_of_dbar_zero`**: a continuous function with `∂̄f = 0` off a point is holomorphic.
* **`exists_frame_near`**: for a smooth matrix function `B` there is a smooth invertible matrix function
  `G` near the point with `∂̄G + B G = 0`: a holomorphic frame for `∂̄ + B`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff Real
open Set Filter MeasureTheory Metric Function
open Complex (I)

noncomputable section

namespace GWMemoir.General

universe u

/-! ## 1. The operator -/

section Dbar

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

omit [CompleteSpace W] in
variable (W) in
/-- The multiplication by `i` as a real linear map. -/
def frameMulI : W →L[ℝ] W := (I • ContinuousLinearMap.id ℂ W).restrictScalars ℝ

omit [CompleteSpace W] in
@[simp] lemma frameMulI_apply (v : W) : frameMulI W v = I • v := rfl

omit [CompleteSpace W] in
lemma frameMulI_sq (v : W) : frameMulI W (frameMulI W v) = -v := by
  rw [frameMulI_apply, frameMulI_apply, smul_smul, Complex.I_mul_I, neg_one_smul]

lemma cmulL_frameMulI (c : ℂ) (v : W) : cmulL (frameMulI W) c v = c • v := by
  rw [cmulL_apply, frameMulI_apply]
  conv_rhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

/-- `∂̄f = ½ (∂_x f + i ∂_y f)`. -/
def dbarW (f : ℂ → W) (z : ℂ) : W := dbar (frameMulI W) f z

omit [CompleteSpace W] in
lemma dbarW_eq (f : ℂ → W) (z : ℂ) :
    dbarW f z = (1 / 2 : ℝ) • (fderiv ℝ f z 1 + I • fderiv ℝ f z I) := rfl

lemma dbarW_congr {f g : ℂ → W} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dbarW f z = dbarW g z := by
  rw [dbarW_eq, dbarW_eq, h.fderiv_eq]

lemma dbarW_add {f g : ℂ → W} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbarW (fun w => f w + g w) z = dbarW f z + dbarW g z := by
  rw [dbarW_eq, dbarW_eq, dbarW_eq, fderiv_fun_add hf hg]
  simp only [add_apply, smul_add]
  abel

lemma dbarW_sub {f g : ℂ → W} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbarW (fun w => f w - g w) z = dbarW f z - dbarW g z := by
  rw [dbarW_eq, dbarW_eq, dbarW_eq, fderiv_fun_sub hf hg]
  simp only [sub_apply, smul_add, smul_sub]
  abel

/-- **`∂̄f = 0` means that `f` is holomorphic.** -/
lemma dbarW_eq_zero_iff {f : ℂ → W} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbarW f z = 0 ↔ DifferentiableAt ℂ f z := by
  rw [differentiableAt_complex_iff_differentiableAt_real, dbarW_eq,
    smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  constructor
  · intro h
    refine ⟨hf, ?_⟩
    have h1 : fderiv ℝ f z 1 = -(I • fderiv ℝ f z I) := eq_neg_of_add_eq_zero_left h
    rw [h1, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · rintro ⟨-, h⟩
    rw [h, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel]

/-- `∂̄(h f) = h ∂̄f` for a holomorphic family `h` of linear maps. -/
lemma dbarW_clm_apply {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {h : ℂ → V →L[ℂ] W}
    {f : ℂ → V} {z : ℂ} (hh : DifferentiableAt ℂ h z) (hf : DifferentiableAt ℝ f z) :
    dbarW (fun w => h w (f w)) z = h z (dbarW f z) := by
  let Λ : (V →L[ℂ] W) →L[ℝ] (V →L[ℝ] W) := ContinuousLinearMap.restrictScalarsL ℂ V W ℝ ℝ
  have hh' : HasFDerivAt (fun w => Λ (h w)) (Λ.comp ((fderiv ℂ h z).restrictScalars ℝ)) z :=
    Λ.hasFDerivAt.comp z (hh.hasFDerivAt.restrictScalars ℝ)
  have h1 := hh'.clm_apply hf.hasFDerivAt
  have h2 : HasFDerivAt (fun w => h w (f w)) _ z := h1
  rw [dbarW_eq, dbarW_eq, h2.fderiv]
  have h3 : ∀ v, ((Λ (h z)).comp (fderiv ℝ f z) +
      (Λ.comp ((fderiv ℂ h z).restrictScalars ℝ)).flip (f z)) v =
      h z (fderiv ℝ f z v) + fderiv ℂ h z v (f z) := fun v => rfl
  rw [h3, h3]
  have h4 : fderiv ℂ h z I = I • fderiv ℂ h z 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  have h5 : ∀ v : V, h z ((1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • h z v := fun v =>
    ((h z).restrictScalars ℝ).map_smul _ v
  rw [h4, h5, map_add, map_smul, smul_apply, smul_add I, smul_smul I I, Complex.I_mul_I, neg_one_smul]
  congr 1
  abel

/-- `∂̄(f ∘ φ) = conj(φ') (∂̄f) ∘ φ` for holomorphic `φ`. -/
lemma dbarW_comp_hol {f : ℂ → W} {φ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℂ φ z)
    (hf : DifferentiableAt ℝ f (φ z)) :
    dbarW (fun w => f (φ w)) z = (starRingEnd ℂ) (deriv φ z) • dbarW f (φ z) := by
  have h1 : HasFDerivAt φ ((ContinuousLinearMap.mul ℝ ℂ) (deriv φ z)) z := by
    refine (hφ.hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => by simp [mul_comm]
  have h2 := hf.hasFDerivAt.comp z h1
  change dbar (frameMulI W) (f ∘ φ) z = _
  rw [dbar_eq_dbarL, h2.fderiv, dbarL_comp_mul frameMulI_sq, cmulL_frameMulI]
  rfl

/-- **Holomorphic extension**: a continuous function with `∂̄f = 0` off a point is holomorphic. -/
theorem analyticAt_of_dbar_zero {f : ℂ → W} {z : ℂ}
    (hc : ContinuousAt f z)
    (h : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℝ f w ∧ dbarW f w = 0) : AnalyticAt ℂ f z :=
  Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (h.mono fun _ hw => (dbarW_eq_zero_iff hw.1).1 hw.2) hc

end Dbar

/-! ## 2. The equation near a point -/

/-- A smooth cut-off function with values in `[0, 1]` around a point. -/
lemma exists_cut_ball (z₀ : ℂ) {r R : ℝ} (hr : 0 < r) (hR : r < R) : ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ z ∈ closedBall z₀ r, χ z = 1) ∧ tsupport χ ⊆ closedBall z₀ R ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) := by
  let b : ContDiffBump z₀ := ⟨r, R, hr, hR⟩
  exact ⟨b, b.contDiff, fun z hz => b.one_of_mem_closedBall hz, by rw [b.tsupport_eq],
    fun z => ⟨b.nonneg, b.le_one⟩⟩

/-- A function which is smooth near a point agrees near it with a smooth function of compact
support. -/
lemma exists_smooth_ext {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : ℂ → V} {z₀ : ℂ}
    (hs : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ s z) :
    ∃ s' : ℂ → V, ContDiff ℝ ∞ s' ∧ HasCompactSupport s' ∧ s' =ᶠ[𝓝 z₀] s := by
  obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff_ball.1 hs
  obtain ⟨χ, h1, h2, h3, -⟩ := exists_cut_ball z₀ (r := R / 4) (R := R / 2) (by positivity)
    (by linarith)
  have h4 : ∀ z, z ∈ tsupport χ → ContDiffAt ℝ ∞ s z := fun z hz =>
    h z (closedBall_subset_ball (by linarith) (h3 hz))
  refine ⟨fun z => χ z • s z, contDiff_iff_contDiffAt.2 fun z => ?_, ?_, ?_⟩
  · by_cases hz : z ∈ tsupport χ
    · exact h1.contDiffAt.smul (h4 z hz)
    · refine contDiffAt_const (c := (0 : V)) |>.congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
      rw [hw]; simp
  · exact (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ (R / 2))
      ((subset_tsupport _).trans h3)).smul_right
  · filter_upwards [closedBall_mem_nhds z₀ (by positivity : 0 < R / 4)] with z hz
    rw [h2 z hz, one_smul]

/-- **The equation `∂̄k = s` near a point.** -/
theorem exists_dbar_near {W : Type u} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {s : ℂ → W} {z₀ : ℂ} (hs : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ s z) :
    ∃ k : ℂ → W, ContDiff ℝ ∞ k ∧ ∀ᶠ z in 𝓝 z₀, dbarW k z = s z := by
  obtain ⟨s', h1, h2, h3⟩ := exists_smooth_ext hs
  exact ⟨cauchyT (frameMulI W) s', contDiff_cauchyT h1 h2, h3.mono fun z hz => by
    rw [dbarW, dbar_cauchyT frameMulI_sq (h1.of_le (by simp)) h2, hz]⟩

/-! ## 3. Bounds for the derivatives of the Cauchy transform -/

section Bounds

/-- `∫ |1/(π t)|` over the disc of radius `3`. -/
def kerBound : ℝ := ∫ t in closedBall (0 : ℂ) 3, ‖cauchyKer t‖

lemma kerBound_nonneg : 0 ≤ kerBound := integral_nonneg fun _ => norm_nonneg _

lemma norm_cmulL_le' {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (J₀ : E →L[ℝ] E) (c : ℂ) (v : E) : ‖cmulL J₀ c v‖ ≤ ‖c‖ * ((1 + ‖J₀‖) * ‖v‖) := by
  rw [cmulL_apply]
  have h1 : ‖c.re • v‖ ≤ ‖c‖ * ‖v‖ := by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm c) (norm_nonneg _)
  have h2 : ‖c.im • J₀ v‖ ≤ ‖c‖ * (‖J₀‖ * ‖v‖) := by
    rw [norm_smul]
    exact mul_le_mul (Complex.abs_im_le_norm c) (J₀.le_opNorm v) (norm_nonneg _) (norm_nonneg _)
  calc _ ≤ ‖c‖ * ‖v‖ + ‖c‖ * (‖J₀‖ * ‖v‖) := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

lemma norm_cauchyT_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (J₀ : E →L[ℝ] E) {g : ℂ → E} (hs : ∀ z ∉ closedBall (0 : ℂ) 1, g z = 0) {M : ℝ}
    (hM : ∀ z, ‖g z‖ ≤ M) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 2) :
    ‖cauchyT J₀ g z‖ ≤ kerBound * ((1 + ‖J₀‖) * M) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h0 : ∀ t ∉ closedBall (0 : ℂ) 3, cmulL J₀ (cauchyKer t) (g (z - t)) = 0 := fun t ht => by
    rw [hs, map_zero]
    intro h
    rw [mem_closedBall_zero_iff] at h hz ht
    have : ‖t‖ ≤ ‖z‖ + ‖z - t‖ := by
      calc ‖t‖ = ‖z - (z - t)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    exact ht (by linarith)
  rw [cauchyT_apply, ← setIntegral_eq_integral_of_forall_compl_eq_zero h0, kerBound,
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun t => ?_)
  · exact ((locallyIntegrable_cauchyKer.integrableOn_isCompact
      (isCompact_closedBall 0 3)).norm).mul_const _
  · refine (norm_cmulL_le' J₀ _ _).trans ?_
    gcongr
    exact hM _

/-- `D(Tg) = T(Dg)`. -/
lemma fderiv_cauchyT {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (J₀ : E →L[ℝ] E) {g : ℂ → E} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    fderiv ℝ (cauchyT J₀ g) =
      cauchyT (ContinuousLinearMap.compL ℝ ℂ E E J₀) (fderiv ℝ g) := by
  funext z
  ext1 v
  have h1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have h2 := integrable_cauchy (J₀ := ContinuousLinearMap.compL ℝ ℂ E E J₀)
    (h1.continuous_fderiv one_ne_zero) (hc.fderiv ℝ) z
  rw [fderiv_cauchyT_apply h1 hc, cauchyT_apply]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_))
    (ContinuousLinearMap.integral_apply h2 v).symm
  beta_reduce
  rw [cmulL_apply, cmulL_apply]
  rfl

theorem norm_iteratedFDeriv_cauchyT_le (k : ℕ) : ∀ {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (J₀ : E →L[ℝ] E) {g : ℂ → E}, ContDiff ℝ ∞ g →
    (∀ z ∉ closedBall (0 : ℂ) 1, g z = 0) → ∀ {M : ℝ}, (∀ z, ‖iteratedFDeriv ℝ k g z‖ ≤ M) →
    ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 2 →
      ‖iteratedFDeriv ℝ k (cauchyT J₀ g) z‖ ≤ kerBound * ((1 + ‖J₀‖) * M) := by
  induction k with
  | zero =>
    intro E _ _ _ J₀ g hg hs M hM z hz
    rw [norm_iteratedFDeriv_zero]
    exact norm_cauchyT_le J₀ hs (fun z => by rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]; exact hM z) hz
  | succ k ih =>
    intro E _ _ _ J₀ g hg hs M hM z hz
    have hc : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) hs
    have hs' : ∀ z ∉ closedBall (0 : ℂ) 1, fderiv ℝ g z = 0 := fun z hz => by
      have : g =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw using hs w hw
      rw [this.fderiv_eq, fderiv_fun_const]; rfl
    rw [← norm_iteratedFDeriv_fderiv, fderiv_cauchyT J₀ hg hc]
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    refine (ih (ContinuousLinearMap.compL ℝ ℂ E E J₀) (hg.fderiv_right (by simp)) hs' (M := M)
      (fun z => by rw [norm_iteratedFDeriv_fderiv]; exact hM z) hz).trans ?_
    have h1 : ‖ContinuousLinearMap.compL ℝ ℂ E E J₀‖ ≤ ‖J₀‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L =>
        ContinuousLinearMap.opNorm_comp_le _ _
    have := kerBound_nonneg
    gcongr

end Bounds

/-! ## 4. The series for a holomorphic frame -/

section Frame

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- `v ↦ χ T(b v)`. -/
def frameStep (χ : ℂ → ℝ) (b : ℂ → F →L[ℂ] F) (v : ℂ → F) (z : ℂ) : F :=
  χ z • cauchyT (frameMulI F) (fun w => b w (v w)) z

variable {χ : ℂ → ℝ} {b : ℂ → F →L[ℂ] F}

omit [CompleteSpace F] in
lemma contDiff_apply_smooth (hb : ContDiff ℝ ∞ b) {v : ℂ → F} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun z => b z (v z) :=
  ((ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).contDiff.comp hb).clm_apply hv

lemma contDiff_frameStep (hχ : ContDiff ℝ ∞ χ) (hb : ContDiff ℝ ∞ b)
    (hbs : ∀ z ∉ closedBall (0 : ℂ) 1, b z = 0) {v : ℂ → F} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (frameStep χ b v) :=
  hχ.smul (contDiff_cauchyT (contDiff_apply_smooth hb hv)
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz => by rw [hbs z hz]; rfl))

/-- **The derivatives of `χ T(b v)`**: the coefficient of the highest derivative of `v` is small if
`b` is small. -/
theorem exists_frameStep_bound (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ closedBall 0 2)
    (hχ1 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1) (hb : ContDiff ℝ ∞ b)
    (hbs : ∀ z ∉ closedBall (0 : ℂ) 1, b z = 0) {β : ℝ} (hβ : ∀ z, ‖b z‖ ≤ β) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℂ → F, ContDiff ℝ ∞ v → ∀ A : ℕ → ℝ,
      (∀ l ≤ n, ∀ z, ‖iteratedFDeriv ℝ l v z‖ ≤ A l) → ∀ z,
        ‖iteratedFDeriv ℝ n (frameStep χ b v) z‖ ≤
          kerBound * ((1 + ‖frameMulI F‖) * β) * A n + M * ∑ l ∈ Finset.range n, A l := by
  set c := kerBound * (1 + ‖frameMulI F‖) with hc
  have hc0 : 0 ≤ c := mul_nonneg kerBound_nonneg (by positivity)
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ 0)
  have hbc : HasCompactSupport b := HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) hbs
  have hχc : HasCompactSupport χ := (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
    (isClosed_tsupport χ) hχs
  -- bounds for the coefficients
  have hbB : ∀ l : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖iteratedFDeriv ℝ l b z‖ ≤ B := fun l => by
    obtain ⟨B, hB⟩ := (hbc.iteratedFDeriv (𝕜 := ℝ) l).exists_bound_of_continuous
      (hb.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    exact ⟨B, (norm_nonneg _).trans (hB 0), hB⟩
  have hχB : ∀ l : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖iteratedFDeriv ℝ l χ z‖ ≤ B := fun l => by
    obtain ⟨B, hB⟩ := (hχc.iteratedFDeriv (𝕜 := ℝ) l).exists_bound_of_continuous
      (hχ.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    exact ⟨B, (norm_nonneg _).trans (hB 0), hB⟩
  choose bB hbB0 hbB using hbB
  choose cB hcB0 hcB using hχB
  let Λ : F →L[ℂ] F →L[ℝ] F := 0
  let act : (F →L[ℂ] F) →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ
  have hact : ‖act‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
    rw [one_mul]; exact le_of_eq (ContinuousLinearMap.norm_restrictScalars L)
  -- one uniform constant for the lower terms
  set N : ℝ := ∑ l ∈ Finset.range (n + 1), bB l with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun l _ => hbB0 l
  have hNl : ∀ l ≤ n, bB l ≤ N := fun l hl =>
    Finset.single_le_sum (fun i _ => hbB0 i) (Finset.mem_range.2 (by omega))
  set N' : ℝ := ∑ l ∈ Finset.range (n + 1), cB l with hN'
  have hN'0 : 0 ≤ N' := Finset.sum_nonneg fun l _ => hcB0 l
  have hN'l : ∀ l ≤ n, cB l ≤ N' := fun l hl =>
    Finset.single_le_sum (fun i _ => hcB0 i) (Finset.mem_range.2 (by omega))
  set Ch : ℝ := 2 ^ n with hCh
  have hCh0 : 0 ≤ Ch := by positivity
  have hCh1 : ∀ k ≤ n, ∀ i, (k.choose i : ℝ) ≤ Ch := fun k hk i => by
    calc (k.choose i : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.choose_le_two_pow k i
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hk
  refine ⟨c * (Ch * N) + n * (Ch * N' * (c * (Ch * N))), by positivity, fun v hv A hA z => ?_⟩
  have hA0 : ∀ l ≤ n, 0 ≤ A l := fun l hl => (norm_nonneg _).trans (hA l hl 0)
  set g : ℂ → F := fun w => b w (v w) with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_apply_smooth hb hv
  have hg0 : ∀ z ∉ closedBall (0 : ℂ) 1, g z = 0 := fun z hz => by
    rw [hg]; beta_reduce; rw [hbs z hz]; rfl
  -- the derivatives of `b v`
  have hgk : ∀ k ≤ n, ∀ w, ‖iteratedFDeriv ℝ k g w‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i b w‖ *
        ‖iteratedFDeriv ℝ (k - i) v w‖ := fun k _ w =>
    act.norm_iteratedFDeriv_le_of_bilinear_of_le_one hb hv w (n := k) (by exact_mod_cast le_top) hact
  have hglow : ∀ k ≤ n, ∀ w, ‖iteratedFDeriv ℝ k g w‖ ≤
      Ch * N * ∑ l ∈ Finset.range (k + 1), A l := fun k hk w => by
    refine (hgk k hk w).trans ?_
    rw [← Finset.sum_range_reflect (fun l => A l), Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
    have e : k + 1 - 1 - i = k - i := by omega
    rw [e]
    have h1 := hA (k - i) (by omega) w
    have h2 := (hbB i w).trans (hNl i (by omega))
    have h3 := hCh1 k hk i
    gcongr
  have hgtop : ∀ w, ‖iteratedFDeriv ℝ n g w‖ ≤ β * A n + Ch * N * ∑ l ∈ Finset.range n, A l :=
    fun w => by
      refine (hgk n le_rfl w).trans ?_
      rw [Finset.sum_range_succ', add_comm]
      refine add_le_add ?_ ?_
      · rw [Nat.choose_zero_right, Nat.cast_one, one_mul, norm_iteratedFDeriv_zero, Nat.sub_zero]
        have := hA n le_rfl w
        gcongr
        exact hβ w
      · rw [← Finset.sum_range_reflect (fun l => A l), Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i < n := by simpa using hi
        have e : n - 1 - i = n - (i + 1) := by omega
        rw [e]
        have h1 := hA (n - (i + 1)) (by omega) w
        have h2 := (hbB (i + 1) w).trans (hNl (i + 1) (by omega))
        have h3 := hCh1 n le_rfl (i + 1)
        gcongr
  by_cases hz : z ∈ closedBall (0 : ℂ) 2
  swap
  · have h1 : frameStep χ b v =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hχs h)] with w hw
      rw [frameStep, hw]; simp
    rw [(h1.iteratedFDeriv ℝ n).eq_of_nhds]
    have h2 : iteratedFDeriv ℝ n (fun _ : ℂ => (0 : F)) z = 0 := by
      rw [iteratedFDeriv_fun_zero]; rfl
    rw [h2, norm_zero]
    have h3 := hA0 n le_rfl
    have h4 : 0 ≤ ∑ l ∈ Finset.range n, A l :=
      Finset.sum_nonneg fun l hl => hA0 l (Finset.mem_range.1 hl).le
    have h5 := kerBound_nonneg
    positivity
  -- the derivatives of `T(b v)`
  set S := ∑ l ∈ Finset.range n, A l with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l hl => hA0 l (Finset.mem_range.1 hl).le
  have hT : ∀ k ≤ n, ∀ M, (∀ w, ‖iteratedFDeriv ℝ k g w‖ ≤ M) →
      ‖iteratedFDeriv ℝ k (cauchyT (frameMulI F) g) z‖ ≤ c * M := fun k _ M hM => by
    refine (norm_iteratedFDeriv_cauchyT_le k (frameMulI F) hgs hg0 hM hz).trans (le_of_eq ?_)
    rw [hc]; ring
  have hTs : ContDiff ℝ ∞ (cauchyT (frameMulI F) g) := contDiff_cauchyT hgs
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) hg0)
  refine (norm_iteratedFDeriv_smul_le hχ hTs z (n := n) (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_range_succ', add_comm]
  have h1 : (n.choose 0 : ℝ) * ‖iteratedFDeriv ℝ 0 χ z‖ *
      ‖iteratedFDeriv ℝ (n - 0) (cauchyT (frameMulI F) g) z‖ ≤ c * (β * A n + Ch * N * S) := by
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul, norm_iteratedFDeriv_zero, Nat.sub_zero]
    have h2 := hT n le_rfl _ hgtop
    have h3 : ‖χ z‖ ≤ 1 := by rw [Real.norm_of_nonneg (hχ1 z).1]; exact (hχ1 z).2
    calc _ ≤ 1 * (c * (β * A n + Ch * N * S)) :=
          mul_le_mul h3 h2 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h2 : ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) * ‖iteratedFDeriv ℝ (i + 1) χ z‖ *
      ‖iteratedFDeriv ℝ (n - (i + 1)) (cauchyT (frameMulI F) g) z‖ ≤
        ∑ _i ∈ Finset.range n, Ch * N' * (c * (Ch * N * S)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i < n := by simpa using hi
    have h3 : ∀ w, ‖iteratedFDeriv ℝ (n - (i + 1)) g w‖ ≤ Ch * N * S := fun w => by
      refine (hglow (n - (i + 1)) (by omega) w).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 (by omega)) fun l hl _ => hA0 l (Finset.mem_range.1 hl).le
    have h4 := hT (n - (i + 1)) (by omega) _ h3
    have h5 := (hcB (i + 1) z).trans (hN'l (i + 1) (by omega))
    have h6 := hCh1 n le_rfl (i + 1)
    gcongr
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hc]
  ring

/-- The terms of the series: `v₀`, `v_{j+1} = -χ T(b v_j)`. -/
def frameTerm (χ : ℂ → ℝ) (b : ℂ → F →L[ℂ] F) (v₀ : ℂ → F) : ℕ → ℂ → F
  | 0 => v₀
  | j + 1 => fun z => -frameStep χ b (frameTerm χ b v₀ j) z

/-- **All derivatives of the terms decay geometrically.** -/
theorem exists_frameTerm_bound (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ closedBall 0 2)
    (hχ1 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1) (hb : ContDiff ℝ ∞ b)
    (hbs : ∀ z ∉ closedBall (0 : ℂ) 1, b z = 0) {β : ℝ} (hβ : ∀ z, ‖b z‖ ≤ β)
    (hq : kerBound * ((1 + ‖frameMulI F‖) * β) ≤ 1 / 4) {v₀ : ℂ → F} (hv₀ : ContDiff ℝ ∞ v₀)
    (hv₀b : ∀ n : ℕ, ∃ A : ℝ, ∀ z, ‖iteratedFDeriv ℝ n v₀ z‖ ≤ A) :
    (∀ j, ContDiff ℝ ∞ (frameTerm χ b v₀ j)) ∧
      ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j z,
        ‖iteratedFDeriv ℝ n (frameTerm χ b v₀ j) z‖ ≤ C * (1 / 2) ^ j := by
  have hsm : ∀ j, ContDiff ℝ ∞ (frameTerm χ b v₀ j) := fun j => by
    induction j with
    | zero => exact hv₀
    | succ j ih => exact (contDiff_frameStep hχ hb hbs ih).neg
  refine ⟨hsm, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have ih' : ∀ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (l < n → ∀ j z,
        ‖iteratedFDeriv ℝ l (frameTerm χ b v₀ j) z‖ ≤ C * (1 / 2) ^ j) := fun l => by
      by_cases hl : l < n
      · obtain ⟨C, h1, h2⟩ := ih l hl; exact ⟨C, h1, fun _ => h2⟩
      · exact ⟨0, le_rfl, fun h => absurd h hl⟩
    choose C hC0 hC using ih'
    obtain ⟨M, hM0, hM⟩ := exists_frameStep_bound hχ hχs hχ1 hb hbs hβ n
    obtain ⟨A, hA⟩ := hv₀b n
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
    set S := ∑ l ∈ Finset.range n, C l with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => hC0 l
    set C' := A + 4 * (M * S) with hC'
    have hMS : 0 ≤ M * S := mul_nonneg hM0 hS0
    have hC'0 : 0 ≤ C' := by positivity
    refine ⟨C', hC'0, fun j => ?_⟩
    induction j with
    | zero => intro z; rw [pow_zero, mul_one]; exact (hA z).trans (by rw [hC']; linarith)
    | succ j ihj =>
      intro z
      have e : iteratedFDeriv ℝ n (frameTerm χ b v₀ (j + 1)) z =
          -iteratedFDeriv ℝ n (frameStep χ b (frameTerm χ b v₀ j)) z := iteratedFDeriv_neg_apply
      rw [e, norm_neg]
      let A' : ℕ → ℝ := fun l => if l < n then C l * (1 / 2) ^ j else C' * (1 / 2) ^ j
      have hA' : ∀ l ≤ n, ∀ z, ‖iteratedFDeriv ℝ l (frameTerm χ b v₀ j) z‖ ≤ A' l := fun l hl z => by
        by_cases h : l < n
        · simp only [A', if_pos h]; exact hC l h j z
        · obtain rfl : l = n := by omega
          simp only [A', if_neg h]; exact ihj z
      refine (hM _ (hsm j) A' hA' z).trans ?_
      have e1 : A' n = C' * (1 / 2) ^ j := if_neg (lt_irrefl n)
      have e2 : ∑ l ∈ Finset.range n, A' l = S * (1 / 2) ^ j := by
        rw [hS, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l hl => if_pos (Finset.mem_range.1 hl)
      rw [e1, e2, pow_succ]
      have hp : (0 : ℝ) < (1 / 2) ^ j := by positivity
      have h1 : kerBound * ((1 + ‖frameMulI F‖) * β) * (C' * (1 / 2) ^ j) ≤ 1 / 4 * (C' * (1 / 2) ^ j) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
      have h2 : 4 * (M * S) ≤ C' := by rw [hC']; linarith
      nlinarith [mul_le_mul_of_nonneg_right h2 hp.le]

end Frame

/-- **A holomorphic frame near a point**: `G` smooth and invertible with `∂̄G + B G = 0`. -/
theorem exists_frame_near {W : Type u} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {B : ℂ → W →L[ℂ] W} {z₀ : ℂ} (hB : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ B z) :
    ∃ G : ℂ → W →L[ℂ] W, ContDiff ℝ ∞ G ∧ ∀ᶠ z in 𝓝 z₀, IsUnit (G z) ∧
      dbarW G z + (B z).comp (G z) = 0 := by
  obtain ⟨B', hB1, hB2, hB3⟩ := exists_smooth_ext hB
  obtain ⟨β', hβ'⟩ := hB2.exists_bound_of_continuous hB1.continuous
  have hβ'0 : 0 ≤ β' := (norm_nonneg _).trans (hβ' 0)
  set c := kerBound * (1 + ‖frameMulI (W →L[ℂ] W)‖) with hc
  have hc0 : 0 ≤ c := mul_nonneg kerBound_nonneg (by positivity)
  -- the scale
  obtain ⟨ε, hε, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ c * (ε * β') ≤ 1 / 4 := by
    refine ⟨1 / (4 * (c * β' + 1)), by positivity, ?_⟩
    rw [show c * (1 / (4 * (c * β' + 1)) * β') = (c * β') / (4 * (c * β' + 1)) by ring,
      div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨χ₁, hχ₁, hχ₁1, hχ₁s, hχ₁b⟩ := exists_cut_ball 0 (r := 1 / 2) (R := 1) (by norm_num)
    (by norm_num)
  obtain ⟨χ, hχ, hχ1, hχs, hχb⟩ := exists_cut_ball 0 (r := 1) (R := 2) (by norm_num) (by norm_num)
  let cL := ContinuousLinearMap.compL ℂ W W W
  have hcL : ∀ S T, cL S T = S.comp T := fun S T => rfl
  let b : ℂ → (W →L[ℂ] W) →L[ℂ] (W →L[ℂ] W) := fun z => χ₁ z • (ε • cL (B' (z₀ + ε * z)))
  have hlin : ContDiff ℝ ∞ fun z : ℂ => z₀ + ε * z := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hb' : ContDiff ℝ ∞ fun z : ℂ => cL (B' (z₀ + ε * z)) :=
    (cL.restrictScalars ℝ).contDiff.comp (hB1.comp hlin)
  have hb : ContDiff ℝ ∞ b := hχ₁.smul (hb'.const_smul ε)
  have hbs : ∀ z ∉ closedBall (0 : ℂ) 1, b z = 0 := fun z hz => by
    have : χ₁ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hχ₁s h)
    simp only [b, this, zero_smul]
  have hbβ : ∀ z, ‖b z‖ ≤ ε * β' := fun z => by
    have h1 : ‖cL (B' (z₀ + ε * z))‖ ≤ β' :=
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T =>
        ContinuousLinearMap.opNorm_comp_le _ _).trans (hβ' _)
    simp only [b]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hχ₁b z).1, Real.norm_of_nonneg hε.le]
    calc _ ≤ 1 * (ε * β') := mul_le_mul (hχ₁b z).2 (by gcongr) (by positivity) zero_le_one
      _ = _ := one_mul _
  have hq : kerBound * ((1 + ‖frameMulI (W →L[ℂ] W)‖) * (ε * β')) ≤ 1 / 4 := by
    rw [← mul_assoc]; exact hε1
  let v₀ : ℂ → W →L[ℂ] W := fun z => χ z • ContinuousLinearMap.id ℂ W
  have hv₀ : ContDiff ℝ ∞ v₀ := hχ.smul contDiff_const
  have hχc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset (isClosed_tsupport χ) hχs
  have hv₀c : HasCompactSupport v₀ := hχc.smul_right
  obtain ⟨hsm, hbd⟩ := exists_frameTerm_bound hχ hχs hχb hb hbs hbβ hq hv₀ fun n =>
    (hv₀c.iteratedFDeriv (𝕜 := ℝ) n).exists_bound_of_continuous
      (hv₀.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  set v := frameTerm χ b v₀ with hv
  choose C hC0 hC using hbd
  have hsum : ∀ n, Summable fun j => C n * (1 / 2 : ℝ) ^ j := fun n =>
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  let G₁ : ℂ → W →L[ℂ] W := fun z => ∑' j, v j z
  have hG₁ : ContDiff ℝ ∞ G₁ := contDiff_tsum (𝕜 := ℝ) (v := fun n j => C n * (1 / 2 : ℝ) ^ j) hsm
    (fun k _ => hsum k) fun k i x _ => hC k i x
  have hvs : ∀ z, Summable fun j => v j z := fun z =>
    (hsum 0).of_norm_bounded fun j => by rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]; exact hC 0 j z
  -- the equation on the disc of radius `1`
  have hdiff : ∀ j, Differentiable ℝ (v j) := fun j => (hsm j).differentiable (by simp)
  have hfd : ∀ j z, ‖fderiv ℝ (v j) z‖ ≤ C 1 * (1 / 2) ^ j := fun j z => by
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]; exact hC 1 j z
  have hfds : ∀ z, Summable fun j => fderiv ℝ (v j) z := fun z =>
    (hsum 1).of_norm_bounded fun j => hfd j z
  have hone : ∀ z ∈ ball (0 : ℂ) 1, χ =ᶠ[𝓝 z] fun _ => 1 := fun z hz => by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hχ1 w (ball_subset_closedBall hw)
  have hd0 : ∀ z ∈ ball (0 : ℂ) 1, dbarW (v 0) z = 0 := fun z hz => by
    have : v 0 =ᶠ[𝓝 z] fun _ => ContinuousLinearMap.id ℂ W := by
      filter_upwards [hone z hz] with w hw
      change χ w • _ = _
      rw [hw, one_smul]
    rw [dbarW_congr this, dbarW_eq, fderiv_fun_const]
    simp
  have hds : ∀ j, ∀ z ∈ ball (0 : ℂ) 1, dbarW (v (j + 1)) z = -b z (v j z) := fun j z hz => by
    have h1 : v (j + 1) =ᶠ[𝓝 z] fun w => -cauchyT (frameMulI _) (fun w => b w (v j w)) w := by
      filter_upwards [hone z hz] with w hw
      change -(χ w • _) = _
      rw [hw, one_smul]
    have h2 : dbarW (cauchyT (frameMulI _) (fun w => b w (v j w))) z = b z (v j z) :=
      dbar_cauchyT frameMulI_sq ((contDiff_apply_smooth hb (hsm j)).of_le (by simp))
        (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz => by
          rw [hbs z hz]; rfl) z
    rw [dbarW_congr h1, ← h2, dbarW_eq, dbarW_eq, fderiv_fun_neg]
    simp only [neg_apply, smul_neg, ← neg_add]
  have heq : ∀ z ∈ ball (0 : ℂ) 1, dbarW G₁ z = -b z (G₁ z) := fun z hz => by
    have h1 : fderiv ℝ G₁ z = ∑' j, fderiv ℝ (v j) z :=
      fderiv_tsum_apply (hsum 1) hdiff hfd (hvs 0) z
    let Λ : (ℂ →L[ℝ] (W →L[ℂ] W)) →L[ℝ] (W →L[ℂ] W) := (1 / 2 : ℝ) •
      (ContinuousLinearMap.apply ℝ _ (1 : ℂ) +
        (frameMulI _).comp (ContinuousLinearMap.apply ℝ _ I))
    have h2 : ∀ f : ℂ → W →L[ℂ] W, dbarW f z = Λ (fderiv ℝ f z) := fun f => rfl
    rw [h2, h1, Λ.map_tsum (hfds z)]
    have h3 : Summable fun j => Λ (fderiv ℝ (v j) z) := (hfds z).map Λ Λ.continuous
    rw [h3.tsum_eq_zero_add, ← h2, hd0 z hz, zero_add]
    simp only [← h2, hds _ z hz]
    rw [tsum_neg, ← (b z).map_tsum (hvs z)]
  -- the value at the centre
  have hval : ∀ j z, ‖v j z‖ ≤ (1 / 4) ^ j := fun j => by
    induction j with
    | zero =>
      intro z
      change ‖χ z • ContinuousLinearMap.id ℂ W‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (hχb z).1, pow_zero]
      exact mul_le_one₀ (hχb z).2 (norm_nonneg _) ContinuousLinearMap.norm_id_le
    | succ j ih =>
      intro z
      obtain ⟨M, -, hM⟩ := exists_frameStep_bound hχ hχs hχb hb hbs hbβ 0
      have := hM (v j) (hsm j) (fun _ => (1 / 4) ^ j) (fun l hl z => by
        obtain rfl : l = 0 := by omega
        rw [norm_iteratedFDeriv_zero]; exact ih z) z
      rw [norm_iteratedFDeriv_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at this
      change ‖-frameStep χ b (v j) z‖ ≤ _
      rw [norm_neg, pow_succ, mul_comm]
      exact this.trans (mul_le_mul_of_nonneg_right hq (by positivity))
  have hunit : IsUnit (G₁ 0) := by
    have h1 : G₁ 0 = v 0 0 + ∑' j, v (j + 1) 0 := (hvs 0).tsum_eq_zero_add
    have h2 : v 0 0 = 1 := by
      change χ 0 • ContinuousLinearMap.id ℂ W = 1
      rw [hχ1 0 (by simp), one_smul]; rfl
    have hg : Summable fun j : ℕ => (1 / 4 : ℝ) * (1 / 4) ^ j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have h3 : ‖∑' j, v (j + 1) 0‖ ≤ ∑' j : ℕ, (1 / 4 : ℝ) * (1 / 4) ^ j :=
      tsum_of_norm_bounded hg.hasSum fun j => by rw [← pow_succ']; exact hval (j + 1) 0
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h3
    have h4 : ‖-∑' j, v (j + 1) 0‖ < 1 := by rw [norm_neg]; exact h3.trans_lt (by norm_num)
    have h5 := (Units.oneSub _ h4).isUnit
    rw [Units.val_oneSub, sub_neg_eq_add] at h5
    rw [h1, h2]; exact h5
  -- the scaled solution
  let ℓ : ℂ → ℂ := fun z => (ε : ℂ)⁻¹ * (z - z₀)
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hℓ : ContDiff ℝ ∞ ℓ := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hℓ0 : ℓ z₀ = 0 := by simp [ℓ]
  have hG : ContDiff ℝ ∞ fun z => G₁ (ℓ z) := hG₁.comp hℓ
  refine ⟨fun z => G₁ (ℓ z), hG, ?_⟩
  have h1 : ∀ᶠ z in 𝓝 z₀, IsUnit (G₁ (ℓ z)) :=
    hG.continuous.continuousAt.eventually (Units.isOpen.mem_nhds (by
      change IsUnit (G₁ (ℓ z₀)); rw [hℓ0]; exact hunit))
  have h2 : ∀ᶠ z in 𝓝 z₀, ℓ z ∈ ball (0 : ℂ) (1 / 2) :=
    hℓ.continuous.continuousAt.eventually (isOpen_ball.mem_nhds (by rw [hℓ0]; simp))
  filter_upwards [h1, h2, hB3] with z h1 h2 h3
  refine ⟨h1, ?_⟩
  have hd : HasDerivAt ℓ (ε : ℂ)⁻¹ z := by
    simpa using ((hasDerivAt_id z).sub_const z₀).const_mul (ε : ℂ)⁻¹
  have h4 := dbarW_comp_hol (f := G₁) (φ := ℓ) hd.differentiableAt
    (hG₁.differentiable (by simp) _)
  rw [h4, hd.deriv, heq _ (ball_subset_ball (by norm_num) h2)]
  have h5 : b (ℓ z) (G₁ (ℓ z)) = ε • (B z).comp (G₁ (ℓ z)) := by
    have e1 : z₀ + ε * ℓ z = z := by simp only [ℓ]; field_simp; ring
    simp only [b]
    rw [hχ₁1 _ (ball_subset_closedBall h2), one_smul, e1, h3]
    rfl
  rw [h5, map_inv₀, Complex.conj_ofReal, smul_neg, ← Complex.coe_smul ε, smul_smul,
    inv_mul_cancel₀ hεc, one_smul, neg_add_cancel]

end GWMemoir.General
