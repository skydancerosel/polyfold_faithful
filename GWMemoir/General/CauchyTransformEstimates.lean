import GWMemoir.CauchyTransform
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Interior estimates for `∂̄` from the Cauchy transform

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104): the estimates behind "gradient bounds imply `C^∞`-bounds".  Here
`∂̄ = ½ (∂_s + J₀ ∂_t)` with a constant complex structure `J₀` on a finite dimensional space `F`.
The only tool is the formula of Pompeiu `g(z) = ∫ (1/(π t)) ∂̄g(z - t) dA(t)` (`GWMemoir.pompeiu`).

* `norm_le_integral_of_pompeiu`: the formula of Pompeiu as an inequality.
* `norm_fderiv_le_of_dbar_eq_zero`: Cauchy's estimate for maps with `∂̄h = 0`.
* **`exists_value_estimate`**: `|f(c)| ≤ C (r⁻² ∫_{B_r(c)} |f| + r sup |∂̄f|)`.
* **`exists_gradient_estimate`**: `|Df(c)| ≤ C (r⁻¹ sup |f| + sup |∂̄f| + r sup |D∂̄f|)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff Real
open Set Filter MeasureTheory Metric

noncomputable section

namespace GWMemoir.General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-! ## 1. Elementary bounds -/

lemma norm_cmulL_le (J₀ : F →L[ℝ] F) (c : ℂ) (v : F) :
    ‖cmulL J₀ c v‖ ≤ (1 + ‖J₀‖) * (‖c‖ * ‖v‖) := by
  rw [cmulL_apply]
  have h1 : ‖c.re • v‖ ≤ ‖c‖ * ‖v‖ := by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm c) (norm_nonneg _)
  have h2 : ‖c.im • J₀ v‖ ≤ ‖c‖ * (‖J₀‖ * ‖v‖) := by
    rw [norm_smul]
    exact mul_le_mul (Complex.abs_im_le_norm c) (J₀.le_opNorm v) (norm_nonneg _) (norm_nonneg _)
  calc _ ≤ ‖c‖ * ‖v‖ + ‖c‖ * (‖J₀‖ * ‖v‖) := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

lemma norm_dbarL_le (J₀ : F →L[ℝ] F) (L : ℂ →L[ℝ] F) : ‖dbarL J₀ L‖ ≤ (1 + ‖J₀‖) * ‖L‖ := by
  have h1 : ‖L 1‖ ≤ ‖L‖ := by simpa using L.le_opNorm 1
  have h2 : ‖L Complex.I‖ ≤ ‖L‖ := by simpa using L.le_opNorm Complex.I
  have h3 : ‖J₀ (L Complex.I)‖ ≤ ‖J₀‖ * ‖L‖ :=
    (J₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  rw [dbarL, norm_smul]
  have h4 := norm_add_le (L 1) (J₀ (L Complex.I))
  have h5 : 0 ≤ ‖J₀‖ * ‖L‖ := by positivity
  rw [show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
  nlinarith [norm_nonneg L]

lemma norm_dbar_le (J₀ : F →L[ℝ] F) (f : ℂ → F) (z : ℂ) :
    ‖dbar J₀ f z‖ ≤ (1 + ‖J₀‖) * ‖fderiv ℝ f z‖ := norm_dbarL_le J₀ _

/-- `∂̄(χ f) = χ ∂̄f + (terms in dχ)`, as an inequality. -/
lemma norm_dbar_smul_le (J₀ : F →L[ℝ] F) {χ : ℂ → ℝ} {f : ℂ → F} {z : ℂ}
    (hχ : DifferentiableAt ℝ χ z) (hf : DifferentiableAt ℝ f z) :
    ‖dbar J₀ (fun w => χ w • f w) z‖ ≤
      |χ z| * ‖dbar J₀ f z‖ + (1 + ‖J₀‖) * (‖fderiv ℝ χ z‖ * ‖f z‖) := by
  have e : dbar J₀ (fun w => χ w • f w) z =
      χ z • dbar J₀ f z + dbarL J₀ ((fderiv ℝ χ z).smulRight (f z)) := by
    rw [dbar_eq_dbarL, dbar_eq_dbarL, (hχ.hasFDerivAt.fun_smul hf.hasFDerivAt).fderiv]
    simp only [dbarL, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add,
      map_smul]
    module
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (by rw [norm_smul]; rfl)
    ((norm_dbarL_le J₀ _).trans ?_))
  rw [ContinuousLinearMap.norm_smulRight_apply]

/-- A cut-off times a function smooth on a neighbourhood of the support is smooth. -/
lemma contDiff_cutoff_smul {χ : ℂ → ℝ} {f : ℂ → F} {O : Set ℂ} {n : WithTop ℕ∞} (hO : IsOpen O)
    (hχ : ContDiff ℝ n χ) (hsupp : tsupport χ ⊆ O) (hf : ContDiffOn ℝ n f O) :
    ContDiff ℝ n fun z => χ z • f z := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ O
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hO.mem_nhds hz))
  · have h0 : χ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hsupp h)
    have h1 : (fun z => χ z • f z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [h0] with w hw
      rw [hw]; simp
    exact contDiffAt_const.congr_of_eventuallyEq h1

/-- **The formula of Pompeiu as an inequality.** -/
lemma norm_le_integral_of_pompeiu {J₀ : F →L[ℝ] F}
    (hJ : ∀ v, J₀ (J₀ v) = -v) {g : ℂ → F}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (z : ℂ) {φ : ℂ → ℝ} (hφ : Integrable φ)
    (h : ∀ t, ‖cauchyKer t‖ * ‖dbar J₀ g (z - t)‖ ≤ φ t) :
    ‖g z‖ ≤ (1 + ‖J₀‖) * ∫ t, φ t := by
  rw [← pompeiu hJ hg hc z, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hφ.const_mul _) (Eventually.of_forall fun t => ?_)
  exact (norm_cmulL_le J₀ _ _).trans (mul_le_mul_of_nonneg_left (h t) (by positivity))

lemma integrableOn_norm_cauchyKer (R : ℝ) :
    IntegrableOn (fun t => ‖cauchyKer t‖) (closedBall 0 R) :=
  (locallyIntegrable_cauchyKer.integrableOn_isCompact (isCompact_closedBall _ _)).norm

/-- The integral of the kernel over a disc. -/
def kerMass (R : ℝ) : ℝ := ∫ t in closedBall (0 : ℂ) R, ‖cauchyKer t‖

lemma kerMass_nonneg (R : ℝ) : 0 ≤ kerMass R := integral_nonneg fun _ => norm_nonneg _

/-- The potential of a function which is bounded by `B` and vanishes off a disc. -/
lemma norm_potential_le {J₀ : F →L[ℝ] F} {g : ℂ → F} {B R : ℝ} (z : ℂ)
    (h0 : ∀ t, R < ‖t‖ → g (z - t) = 0) (hB : ∀ w, ‖g w‖ ≤ B) :
    ‖∫ t, cmulL J₀ (cauchyKer t) (g (z - t))‖ ≤ (1 + ‖J₀‖) * (B * kerMass R) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hi0 : IntegrableOn (fun t => ‖cauchyKer t‖ * B) (closedBall (0 : ℂ) R) :=
    (integrableOn_norm_cauchyKer R).mul_const B
  have hi : Integrable ((closedBall (0 : ℂ) R).indicator fun t => ‖cauchyKer t‖ * B) :=
    hi0.integrable_indicator isClosed_closedBall.measurableSet
  have h1 : (1 + ‖J₀‖) * (B * kerMass R) =
      ∫ t, (1 + ‖J₀‖) * (closedBall (0 : ℂ) R).indicator (fun t => ‖cauchyKer t‖ * B) t := by
    rw [integral_const_mul, integral_indicator isClosed_closedBall.measurableSet,
      integral_mul_const, kerMass, mul_comm B]
  rw [h1]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall fun t => ?_)
  refine (norm_cmulL_le J₀ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  by_cases ht : t ∈ closedBall (0 : ℂ) R
  · rw [indicator_of_mem ht]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  · rw [indicator_of_notMem ht, h0 t (by simpa using ht)]; simp

/-! ## 2. Cauchy's estimate -/

/-- **Cauchy's estimate** for a map with `∂̄h = 0` on a disc. -/
theorem norm_fderiv_le_of_dbar_eq_zero {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {h : ℂ → F}
    {c : ℂ} {r M : ℝ} (hr : 0 < r) (hd : ∀ z ∈ closedBall c r, DifferentiableAt ℝ h z)
    (h0 : ∀ z ∈ closedBall c r, dbar J₀ h z = 0) (hM : ∀ z ∈ closedBall c r, ‖h z‖ ≤ M) :
    ‖fderiv ℝ h c‖ ≤ (1 + ‖J₀‖) * M / r := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (mem_closedBall_self hr.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  obtain ⟨l, hl1, hl2⟩ := exists_dual_vector'' ℝ (fderiv ℝ h c v)
  set L : F →L[ℝ] ℂ := l.smulRight (1 : ℂ) - (l.comp J₀).smulRight Complex.I with hL
  have hLa : ∀ w, L w = (l w : ℂ) - (l (J₀ w) : ℂ) * Complex.I := fun w => by
    simp [hL]
  have hLJ : ∀ w, L (J₀ w) = Complex.I * L w := fun w => by
    rw [hLa, hLa, hJ, map_neg]; push_cast
    linear_combination (l (J₀ w) : ℂ) * Complex.I_sq
  have hLn : ∀ w, ‖L w‖ ≤ (1 + ‖J₀‖) * ‖w‖ := fun w => by
    have a1 : ‖l w‖ ≤ ‖w‖ := (l.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) hl1)
    have a2 : ‖l (J₀ w)‖ ≤ ‖J₀‖ * ‖w‖ := ((l.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hl1)).trans (J₀.le_opNorm w)
    rw [hLa]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    linarith
  have hk : ∀ z ∈ closedBall c r, DifferentiableAt ℂ (fun w => L (h w)) z := by
    intro z hz
    have hf := L.hasFDerivAt.comp z (hd z hz).hasFDerivAt
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hf.differentiableAt, ?_⟩
    have e : fderiv ℝ (fun w => L (h w)) z = L.comp (fderiv ℝ h z) := hf.fderiv
    rw [e]
    have h1 := h0 z hz
    rw [dbar, smul_eq_zero, or_iff_right (by norm_num)] at h1
    have h2 : fderiv ℝ h z Complex.I = J₀ (fderiv ℝ h z 1) := by
      rw [eq_neg_of_add_eq_zero_left h1, map_neg, hJ, neg_neg]
    simp only [ContinuousLinearMap.comp_apply, h2, hLJ, smul_eq_mul]
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (f := fun w => L (h w)) (C := (1 + ‖J₀‖) * M)
    (DifferentiableOn.diffContOnCl_ball (U := closedBall c r)
      (fun z hz => (hk z hz).differentiableWithinAt) Subset.rfl)
    fun z hz => (hLn _).trans (mul_le_mul_of_nonneg_left (hM z (sphere_subset_closedBall hz))
      (by positivity))
  have hcc := hk c (mem_closedBall_self hr.le)
  have h3 : L (fderiv ℝ h c v) = v * deriv (fun w => L (h w)) c := by
    have a1 : fderiv ℝ (fun w => L (h w)) c = L.comp (fderiv ℝ h c) :=
      (L.hasFDerivAt.comp c (hd c (mem_closedBall_self hr.le)).hasFDerivAt).fderiv
    have a2 := (hcc.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
    have a3 := congrArg (fun A : ℂ →L[ℝ] ℂ => A v) (a1.symm.trans a2)
    simpa using a3
  have h4 : ‖fderiv ℝ h c v‖ ≤ ‖L (fderiv ℝ h c v)‖ := by
    have a1 : (L (fderiv ℝ h c v)).re = ‖fderiv ℝ h c v‖ := by
      rw [hLa]; simp [hl2]
    rw [← a1]; exact Complex.re_le_norm _
  rw [h3, norm_mul] at h4
  calc _ ≤ ‖v‖ * ((1 + ‖J₀‖) * M / r) :=
        h4.trans (mul_le_mul_of_nonneg_left hC (norm_nonneg _))
    _ = _ := mul_comm _ _

/-! ## 3. The estimates on the unit disc -/

/-- The cut-off of the unit disc: `1` on the disc of radius `1/2`. -/
def unitBump : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

lemma tsupport_unitBump : tsupport unitBump = closedBall (0 : ℂ) 1 := unitBump.tsupport_eq

lemma exists_bound_fderiv_unitBump : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖fderiv ℝ unitBump z‖ ≤ C := by
  have h : ContDiff ℝ 1 (unitBump : ℂ → ℝ) := unitBump.contDiff
  obtain ⟨C, hC⟩ := (unitBump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (h.continuous_fderiv one_ne_zero)
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

lemma fderiv_unitBump_eq_zero {z : ℂ} (hz : ‖z‖ < 1 / 2) : fderiv ℝ unitBump z = 0 := by
  have h : (unitBump : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0 : ℂ) (1 / 2) by simpa using hz)]
      with w hw
    exact unitBump.one_of_mem_closedBall (ball_subset_closedBall hw)
  rw [h.fderiv_eq]; simp

lemma unitBump_zero : unitBump (0 : ℂ) = 1 :=
  unitBump.one_of_mem_closedBall (mem_closedBall_self (by norm_num [unitBump]))

lemma abs_unitBump_le (z : ℂ) : |unitBump z| ≤ 1 := by
  rw [abs_of_nonneg unitBump.nonneg]; exact unitBump.le_one

lemma unitBump_eq_zero {z : ℂ} (hz : 1 ≤ ‖z‖) : unitBump z = 0 :=
  unitBump.zero_of_le_dist (by simpa [unitBump] using hz)

/-- The estimate of the value, on the unit disc. -/
theorem exists_value_estimate_unit {J₀ : F →L[ℝ] F}
    (hJ : ∀ v, J₀ (J₀ v) = -v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℂ → F) (O : Set ℂ), IsOpen O → closedBall 0 1 ⊆ O →
      ContDiffOn ℝ 1 f O → ∀ B : ℝ, (∀ z ∈ closedBall (0 : ℂ) 1, ‖dbar J₀ f z‖ ≤ B) →
      ‖f 0‖ ≤ C * ((∫ z in ball (0 : ℂ) 1, ‖f z‖) + B) := by
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_bound_fderiv_unitBump
  set j := 1 + ‖J₀‖ with hj
  have hj1 : 0 ≤ j := by positivity
  refine ⟨j * (kerMass 1 + j * Cχ), by have := kerMass_nonneg 1; positivity,
    fun f O hO hsub hf B hB => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_closedBall_self zero_le_one))
  set g : ℂ → F := fun z => unitBump z • f z with hg
  have hgs : ContDiff ℝ 1 g := contDiff_cutoff_smul hO unitBump.contDiff
    (by rw [tsupport_unitBump]; exact hsub) hf
  have hgc : HasCompactSupport g := unitBump.hasCompactSupport.smul_right
  have hfi : IntegrableOn (fun z => ‖f z‖) (ball (0 : ℂ) 1) :=
    ((hf.continuousOn.mono hsub).norm.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hfi' : Integrable ((ball (0 : ℂ) 1).indicator fun t => ‖f (-t)‖) := by
    have h1 : (ball (0 : ℂ) 1).indicator (fun t => ‖f (-t)‖) =
        fun t => (ball (0 : ℂ) 1).indicator (fun t => ‖f t‖) (-t) := by
      funext t; by_cases ht : t ∈ ball (0 : ℂ) 1
      · rw [indicator_of_mem ht, indicator_of_mem (by simpa using ht)]
      · rw [indicator_of_notMem ht, indicator_of_notMem (by simpa using ht)]
    rw [h1]
    exact (hfi.integrable_indicator isOpen_ball.measurableSet).comp_neg
  have hki : Integrable ((closedBall (0 : ℂ) 1).indicator fun t => ‖cauchyKer t‖) :=
    (integrableOn_norm_cauchyKer 1).integrable_indicator isClosed_closedBall.measurableSet
  set φ : ℂ → ℝ := fun t => (closedBall (0 : ℂ) 1).indicator (fun t => ‖cauchyKer t‖) t * B +
    (j * Cχ) * (ball (0 : ℂ) 1).indicator (fun t => ‖f (-t)‖) t with hφ
  have hφi : Integrable φ := (hki.mul_const B).add (hfi'.const_mul _)
  have key : ∀ t, ‖cauchyKer t‖ * ‖dbar J₀ g (0 - t)‖ ≤ φ t := by
    intro t
    rw [zero_sub]
    by_cases ht : t ∈ closedBall (0 : ℂ) 1
    · have hmt : -t ∈ closedBall (0 : ℂ) 1 := by simpa using ht
      have hd := norm_dbar_smul_le J₀ (χ := unitBump) (f := f) (z := -t)
        (unitBump.contDiff.differentiable (n := 1) one_ne_zero _)
        ((hf.contDiffAt (hO.mem_nhds (hsub hmt))).differentiableAt one_ne_zero)
      have h1 : |unitBump (-t)| * ‖dbar J₀ f (-t)‖ ≤ B :=
        (mul_le_of_le_one_left (norm_nonneg _) (abs_unitBump_le _)).trans (hB _ hmt)
      have h2 : ‖cauchyKer t‖ * (‖fderiv ℝ unitBump (-t)‖ * ‖f (-t)‖) ≤
          Cχ * (ball (0 : ℂ) 1).indicator (fun t => ‖f (-t)‖) t := by
        by_cases h3 : ‖t‖ < 1 / 2
        · rw [fderiv_unitBump_eq_zero (by simpa using h3)]
          simp only [norm_zero, zero_mul, mul_zero]
          exact mul_nonneg hCχ0 (indicator_nonneg (fun _ _ => norm_nonneg _) _)
        · push Not at h3
          have h4 : ‖cauchyKer t‖ ≤ 1 := by
            rw [norm_cauchyKer, Real.rpow_neg_one, ← mul_inv]
            refine inv_le_one_of_one_le₀ ?_
            nlinarith [Real.pi_gt_three]
          by_cases h5 : t ∈ ball (0 : ℂ) 1
          · rw [indicator_of_mem h5]
            calc _ ≤ 1 * (Cχ * ‖f (-t)‖) := mul_le_mul h4
                  (mul_le_mul_of_nonneg_right (hCχ _) (norm_nonneg _)) (by positivity) zero_le_one
              _ = _ := one_mul _
          · have h6 : fderiv ℝ unitBump (-t) = 0 := by
              have hmax : IsLocalMin (unitBump : ℂ → ℝ) (-t) := by
                refine Eventually.of_forall fun w => ?_
                rw [unitBump_eq_zero (by simpa using h5)]
                exact unitBump.nonneg
              exact hmax.fderiv_eq_zero
            rw [h6]
            simp only [norm_zero, zero_mul, mul_zero]
            exact mul_nonneg hCχ0 (indicator_nonneg (fun _ _ => norm_nonneg _) _)
      rw [hφ]
      simp only [indicator_of_mem ht]
      calc _ ≤ ‖cauchyKer t‖ * (B + j * (‖fderiv ℝ unitBump (-t)‖ * ‖f (-t)‖)) :=
            mul_le_mul_of_nonneg_left (hd.trans (by gcongr)) (norm_nonneg _)
        _ = ‖cauchyKer t‖ * B + j * (‖cauchyKer t‖ * (‖fderiv ℝ unitBump (-t)‖ * ‖f (-t)‖)) := by
            ring
        _ ≤ ‖cauchyKer t‖ * B + j * (Cχ * (ball (0 : ℂ) 1).indicator (fun t => ‖f (-t)‖) t) := by
            gcongr
        _ = _ := by ring
    · have h1 : g =ᶠ[𝓝 (-t)] fun _ => 0 := by
        have h2 : -t ∉ tsupport unitBump := by rw [tsupport_unitBump]; simpa using ht
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h2] with w hw
        simp only [hg]; rw [hw]; simp
      rw [dbar_congr h1]
      have h3 : dbar J₀ (fun _ : ℂ => (0 : F)) (-t) = 0 := by simp [dbar]
      rw [h3, norm_zero, mul_zero]
      refine add_nonneg (mul_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) _) hB0)
        (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => norm_nonneg _) _))
  have h := norm_le_integral_of_pompeiu hJ hgs hgc 0 hφi key
  have hg0 : g 0 = f 0 := by simp only [hg]; rw [unitBump_zero, one_smul]
  have hI1 : ∫ t, (ball (0 : ℂ) 1).indicator (fun t => ‖f (-t)‖) t =
      ∫ z in ball (0 : ℂ) 1, ‖f z‖ := by
    rw [← integral_indicator isOpen_ball.measurableSet, ← integral_neg_eq_self]
    congr 1; funext t
    by_cases ht : t ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem ht, indicator_of_mem (by simpa using ht), neg_neg]
    · rw [indicator_of_notMem ht, indicator_of_notMem (by simpa using ht)]
  have hI : ∫ t, φ t = kerMass 1 * B + j * Cχ * ∫ z in ball (0 : ℂ) 1, ‖f z‖ := by
    rw [hφ, integral_add (hki.mul_const B) (hfi'.const_mul _), integral_mul_const,
      integral_const_mul, hI1, integral_indicator isClosed_closedBall.measurableSet, kerMass]
  rw [hg0, hI] at h
  have hI0 : 0 ≤ ∫ z in ball (0 : ℂ) 1, ‖f z‖ := integral_nonneg fun _ => norm_nonneg _
  have hk0 := kerMass_nonneg 1
  refine h.trans ?_
  rw [← hj, mul_assoc j (kerMass 1 + j * Cχ)]
  refine mul_le_mul_of_nonneg_left ?_ hj1
  have h7 : 0 ≤ j * Cχ := by positivity
  nlinarith [mul_nonneg hk0 hI0, mul_nonneg h7 hB0]

/-- The estimate of the derivative, on the unit disc. -/
theorem exists_gradient_estimate_unit {J₀ : F →L[ℝ] F}
    (hJ : ∀ v, J₀ (J₀ v) = -v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : ℂ → F) (O : Set ℂ), IsOpen O → closedBall 0 1 ⊆ O →
      ContDiffOn ℝ 1 f O → ContDiffOn ℝ ∞ g O → (∀ z ∈ closedBall (0 : ℂ) 1, dbar J₀ f z = g z) →
      ∀ A B D : ℝ, (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ A) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖g z‖ ≤ B) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖fderiv ℝ g z‖ ≤ D) →
      ‖fderiv ℝ f 0‖ ≤ C * (A + B + D) := by
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_bound_fderiv_unitBump
  set j := 1 + ‖J₀‖ with hj
  have hj1 : 0 ≤ j := by positivity
  set k := kerMass 2 with hk
  have hk0 : 0 ≤ k := kerMass_nonneg 2
  refine ⟨2 * j + 2 * j * (j * k) + j * k * (1 + Cχ), by positivity,
    fun f g O hO hsub hf hg hfg A B D hA hB hD => ?_⟩
  have h01 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 h01)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h01)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 h01)
  set G : ℂ → F := fun z => unitBump z • g z with hG
  have hGs : ContDiff ℝ ∞ G := contDiff_cutoff_smul hO unitBump.contDiff
    (by rw [tsupport_unitBump]; exact hsub) hg
  have hGs1 : ContDiff ℝ 1 G := hGs.of_le (by simp)
  have hGc : HasCompactSupport G := unitBump.hasCompactSupport.smul_right
  have hG0 : ∀ w, 1 ≤ ‖w‖ → G w = 0 := fun w hw => by
    simp only [hG]; rw [unitBump_eq_zero hw, zero_smul]
  have hGB : ∀ w, ‖G w‖ ≤ B := by
    intro w
    by_cases hw : w ∈ closedBall (0 : ℂ) 1
    · simp only [hG]; rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_unitBump_le _)).trans (hB _ hw)
    · rw [hG0 w (by simpa using (not_le.1 (by simpa using hw)).le), norm_zero]; exact hB0
  have hDG0 : ∀ w, w ∉ closedBall (0 : ℂ) 1 → fderiv ℝ G w = 0 := by
    intro w hw
    have h1 : G =ᶠ[𝓝 w] fun _ => 0 := by
      have h2 : w ∉ tsupport unitBump := by rw [tsupport_unitBump]; exact hw
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h2] with x hx
      simp only [hG]; rw [hx]; simp
    rw [h1.fderiv_eq]; simp
  have hDG : ∀ w, ‖fderiv ℝ G w‖ ≤ D + Cχ * B := by
    intro w
    by_cases hw : w ∈ closedBall (0 : ℂ) 1
    · have h1 : HasFDerivAt G (unitBump w • fderiv ℝ g w + (fderiv ℝ unitBump w).smulRight (g w))
          w := (unitBump.contDiff.differentiable (n := 1) one_ne_zero _).hasFDerivAt.smul
            ((hg.contDiffAt (hO.mem_nhds (hsub hw))).differentiableAt (by simp)).hasFDerivAt
      rw [h1.fderiv]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (abs_unitBump_le _)).trans (hD _ hw)
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hCχ _) (hB _ hw) (norm_nonneg _) hCχ0
    · rw [hDG0 w hw, norm_zero]; positivity
  set P := cauchyT J₀ G with hP
  have hPs : ContDiff ℝ ∞ P := contDiff_cauchyT hGs hGc
  have hPB : ∀ z ∈ closedBall (0 : ℂ) 1, ‖P z‖ ≤ j * (B * k) := by
    intro z hz
    rw [hP, cauchyT_apply]
    refine norm_potential_le z (fun t ht => hG0 _ ?_) hGB
    have h1 := norm_sub_norm_le t z
    rw [norm_sub_rev] at h1
    have h2 : ‖z‖ ≤ 1 := by simpa using hz
    linarith
  have hDP : ‖fderiv ℝ P 0‖ ≤ j * ((D + Cχ * B) * k) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [hP, fderiv_cauchyT_apply hGs1 hGc]
    have h1 := norm_potential_le (J₀ := J₀) (g := fun w => fderiv ℝ G w v)
      (B := (D + Cχ * B) * ‖v‖) (R := 2) 0 (fun t ht => by
        rw [hDG0 (0 - t) (by simp; linarith)]; simp)
      fun w => ((fderiv ℝ G w).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hDG w) (norm_nonneg _))
    refine h1.trans (le_of_eq ?_); ring
  have hfd : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℝ f z := fun z hz =>
    (hf.contDiffAt (hO.mem_nhds (hsub hz))).differentiableAt one_ne_zero
  have hPd : ∀ z, DifferentiableAt ℝ P z := fun z => hPs.differentiable (by simp) z
  have hsm : closedBall (0 : ℂ) (1 / 2) ⊆ closedBall 0 1 :=
    closedBall_subset_closedBall (by norm_num)
  have hh := norm_fderiv_le_of_dbar_eq_zero hJ (h := fun z => f z - P z) (c := 0) (r := 1 / 2)
    (M := A + j * (B * k)) (by norm_num) (fun z hz => (hfd z (hsm hz)).sub (hPd z))
    (fun z hz => by
      have e : dbar J₀ (fun z => f z - P z) z = dbar J₀ f z - dbar J₀ P z := by
        rw [dbar, ((hfd z (hsm hz)).hasFDerivAt.fun_sub (hPd z).hasFDerivAt).fderiv]
        simp only [dbar, sub_apply, map_sub]; module
      rw [e, hfg z (hsm hz), hP, dbar_cauchyT hJ hGs1 hGc]
      simp only [hG]
      rw [unitBump.one_of_mem_closedBall (by simpa [unitBump] using hz), one_smul, sub_self])
    fun z hz => (norm_sub_le _ _).trans (add_le_add (hA z (hsm hz)) (hPB z (hsm hz)))
  have e : fderiv ℝ f 0 = fderiv ℝ (fun z => f z - P z) 0 + fderiv ℝ P 0 := by
    rw [((hfd 0 h01).hasFDerivAt.fun_sub (hPd 0).hasFDerivAt).fderiv, sub_add_cancel]
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add hh hDP).trans ?_)
  rw [← hj]
  have e2 : j * (A + j * (B * k)) / (1 / 2) + j * ((D + Cχ * B) * k) =
      2 * j * A + (2 * j * (j * k) + j * k * Cχ) * B + j * k * D := by ring
  rw [e2]
  have p1 : 0 ≤ j * k := by positivity
  have p2 : 0 ≤ j * (j * k) := by positivity
  have p3 : 0 ≤ j * k * Cχ := by positivity
  nlinarith [mul_nonneg hj1 hB0, mul_nonneg hj1 hD0, mul_nonneg p1 hA0, mul_nonneg p1 hB0,
    mul_nonneg p2 hA0, mul_nonneg p2 hD0, mul_nonneg p3 hA0, mul_nonneg p3 hD0]

/-! ## 4. The estimates on a disc of radius `r` -/

lemma hasFDerivAt_affine (c : ℂ) (r : ℝ) (z : ℂ) :
    HasFDerivAt (fun z : ℂ => c + r • z) (r • ContinuousLinearMap.id ℝ ℂ) z :=
  ((hasFDerivAt_id z).const_smul r).const_add c

lemma fderiv_comp_affine {f : ℂ → F} {c : ℂ} {r : ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (c + r • z)) :
    fderiv ℝ (fun z => f (c + r • z)) z = r • fderiv ℝ f (c + r • z) := by
  have h : fderiv ℝ (fun z => f (c + r • z)) z = _ :=
    (hf.hasFDerivAt.comp z (hasFDerivAt_affine c r z)).fderiv
  rw [h]
  ext v; simp

lemma dbar_comp_affine (J₀ : F →L[ℝ] F) {f : ℂ → F} {c : ℂ} {r : ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (c + r • z)) :
    dbar J₀ (fun z => f (c + r • z)) z = r • dbar J₀ f (c + r • z) := by
  rw [dbar, fderiv_comp_affine hf]
  simp only [dbar, smul_apply, map_smul]; module

lemma affine_mem_closedBall {c z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ∈ closedBall (0 : ℂ) 1) :
    c + r • z ∈ closedBall c r := by
  have h1 : ‖z‖ ≤ 1 := by simpa using hz
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  nlinarith

lemma affine_mem_ball {c z : ℂ} {r : ℝ} (hr : 0 < r) :
    c + r • z ∈ ball c r ↔ z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
    mem_ball_zero_iff]
  constructor <;> intro h <;> nlinarith

lemma contDiff_affine (c : ℂ) (r : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n fun z : ℂ => c + r • z :=
  contDiff_const.add (contDiff_id.const_smul r)

/-- The integral over a disc, rescaled to the unit disc. -/
lemma integral_comp_affine (f : ℂ → ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ z in ball (0 : ℂ) 1, f (c + r • z) = r⁻¹ ^ 2 * ∫ z in ball c r, f z := by
  rw [← integral_indicator isOpen_ball.measurableSet,
    ← integral_indicator isOpen_ball.measurableSet]
  have h1 : (ball (0 : ℂ) 1).indicator (fun z => f (c + r • z)) =
      fun z => (fun w => (ball c r).indicator f (c + w)) (r • z) := by
    funext z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem hz]; simp only; rw [indicator_of_mem ((affine_mem_ball hr).2 hz)]
    · rw [indicator_of_notMem hz]; simp only
      rw [indicator_of_notMem fun h => hz ((affine_mem_ball hr).1 h)]
  rw [h1, Measure.integral_comp_smul, integral_add_left_eq_self]
  rw [Complex.finrank_real_complex, abs_of_nonneg (by positivity), smul_eq_mul, inv_pow]

/-- **The value at the centre**: `|f(c)| ≤ C (r⁻² ∫_{B_r(c)} |f| + r sup |∂̄f|)`, with a constant
that depends on `J₀` only. -/
theorem exists_value_estimate {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℂ → F) (O : Set ℂ) (c : ℂ) (r : ℝ), 0 < r → IsOpen O →
      closedBall c r ⊆ O → ContDiffOn ℝ 1 f O →
      ∀ B : ℝ, (∀ z ∈ closedBall c r, ‖dbar J₀ f z‖ ≤ B) →
      ‖f c‖ ≤ C * (r⁻¹ ^ 2 * (∫ z in ball c r, ‖f z‖) + r * B) := by
  obtain ⟨C, hC0, hC⟩ := exists_value_estimate_unit hJ
  refine ⟨C, hC0, fun f O c r hr hO hsub hf B hB => ?_⟩
  have hm : ∀ z ∈ closedBall (0 : ℂ) 1, c + r • z ∈ O := fun z hz =>
    hsub (affine_mem_closedBall hr hz)
  have h := hC (fun z => f (c + r • z)) ((fun z => c + r • z) ⁻¹' O)
    (hO.preimage (contDiff_affine c r (n := 1)).continuous) hm
    (hf.comp (contDiff_affine c r).contDiffOn fun z hz => hz) (r * B) fun z hz => by
      rw [dbar_comp_affine J₀ ((hf.contDiffAt (hO.mem_nhds (hm z hz))).differentiableAt
        one_ne_zero), norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left (hB _ (affine_mem_closedBall hr hz)) hr.le
  rw [integral_comp_affine (fun z => ‖f z‖) c hr] at h
  simpa using h

/-- **The derivative at the centre**: `|Df(c)| ≤ C (r⁻¹ sup |f| + sup |g| + r sup |Dg|)` for
`g = ∂̄f`, with a constant that depends on `J₀` only. -/
theorem exists_gradient_estimate {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : ℂ → F) (O : Set ℂ) (c : ℂ) (r : ℝ), 0 < r → IsOpen O →
      closedBall c r ⊆ O → ContDiffOn ℝ 1 f O → ContDiffOn ℝ ∞ g O →
      (∀ z ∈ closedBall c r, dbar J₀ f z = g z) →
      ∀ A B D : ℝ, (∀ z ∈ closedBall c r, ‖f z‖ ≤ A) → (∀ z ∈ closedBall c r, ‖g z‖ ≤ B) →
      (∀ z ∈ closedBall c r, ‖fderiv ℝ g z‖ ≤ D) →
      ‖fderiv ℝ f c‖ ≤ C * (r⁻¹ * A + B + r * D) := by
  obtain ⟨C, hC0, hC⟩ := exists_gradient_estimate_unit hJ
  refine ⟨C, hC0, fun f g O c r hr hO hsub hf hg hfg A B D hA hB hD => ?_⟩
  have hm : ∀ z ∈ closedBall (0 : ℂ) 1, c + r • z ∈ O := fun z hz =>
    hsub (affine_mem_closedBall hr hz)
  have hcont := (contDiff_affine c r (n := 1)).continuous
  have hfd : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℝ f (c + r • z) := fun z hz =>
    (hf.contDiffAt (hO.mem_nhds (hm z hz))).differentiableAt one_ne_zero
  have hgd : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℝ g (c + r • z) := fun z hz =>
    (hg.contDiffAt (hO.mem_nhds (hm z hz))).differentiableAt (by simp)
  have h01 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have h := hC (fun z => f (c + r • z)) (fun z => r • g (c + r • z))
    ((fun z => c + r • z) ⁻¹' O) (hO.preimage hcont) hm
    (hf.comp (contDiff_affine c r).contDiffOn fun z hz => hz)
    ((hg.comp (contDiff_affine c r).contDiffOn fun z hz => hz).const_smul r)
    (fun z hz => by
      rw [dbar_comp_affine J₀ (hfd z hz), hfg _ (affine_mem_closedBall hr hz)])
    A (r * B) (r * (r * D)) (fun z hz => hA _ (affine_mem_closedBall hr hz))
    (fun z hz => by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left (hB _ (affine_mem_closedBall hr hz)) hr.le)
    fun z hz => by
      have e : fderiv ℝ (fun z => r • g (c + r • z)) z = r • (r • fderiv ℝ g (c + r • z)) := by
        rw [← fderiv_comp_affine (hgd z hz)]
        exact fderiv_const_smul ((hgd z hz).comp z (hasFDerivAt_affine c r z).differentiableAt) r
      rw [e, norm_smul, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hD _ (affine_mem_closedBall hr hz)) hr.le) hr.le
  rw [fderiv_comp_affine (hfd 0 h01), norm_smul, Real.norm_of_nonneg hr.le] at h
  simp only [smul_zero, add_zero] at h
  have h2 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hr.le)
  rw [inv_mul_cancel_left₀ hr.ne'] at h2
  refine h2.trans (le_of_eq ?_)
  field_simp

end GWMemoir.General
