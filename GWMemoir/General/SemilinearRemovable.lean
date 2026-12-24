import GWMemoir.General.SemilinearCauchyRiemann
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Removal of a point for the equations `∂̄U = H(U)`

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104): the local step at a puncture.  `∂̄ = ½ (∂_s + J₀ ∂_t)`.

* **`norm_le_of_singular`**: the inequality of Pompeiu for a function with a singularity at `0`
  weaker than `1/|z|`.
* **`exists_bound_of_singular`**: if `f` and `∂̄f` are bounded by `A |z|^{-a}` off `0`, `a < 1`,
  then `f` is bounded near `0`.
* **`exists_holder_of_bounded`**: if `f` and `∂̄f` are bounded off `0`, then `f` is Hölder
  continuous near `0`, with exponent `1/2`.
* **`exists_gradient_bound_punctured`**: a bounded solution of `∂̄U = H(U)` on a punctured disc has
  a bounded derivative near the puncture.
* **`exists_smooth_extension`**: such a solution extends smoothly over the puncture.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff Real
open Set Filter MeasureTheory Metric

noncomputable section

namespace GWMemoir.General

universe u

/-! ## 1. Powers of the distance -/

/-- `|w|^{-b}` on a disc, `0` outside. -/
def powInd (b R : ℝ) : ℂ → ℝ := (closedBall (0 : ℂ) R).indicator fun w => ‖w‖ ^ (-b)

lemma powInd_nonneg (b R : ℝ) (w : ℂ) : 0 ≤ powInd b R w :=
  indicator_nonneg (fun w _ => Real.rpow_nonneg (norm_nonneg w) _) _

lemma powInd_of_le {b R : ℝ} {w : ℂ} (h : ‖w‖ ≤ R) : powInd b R w = ‖w‖ ^ (-b) :=
  indicator_of_mem (by simpa using h) _

lemma integrable_powInd {b : ℝ} (hb : b < 2) (R : ℝ) : Integrable (powInd b R) := by
  have h : LocallyIntegrable (fun w : ℂ => ‖w‖ ^ (-b)) volume := by
    refine locallyIntegrable_of_norm_le_rpow (E := ℂ) (C := 1) (α := b) (by simp) (by simpa)
      (Eventually.of_forall fun w => ?_) (measurable_norm.pow_const _).aestronglyMeasurable
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)]
  exact (h.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator
    isClosed_closedBall.measurableSet

lemma integrable_powInd_sub {b : ℝ} (hb : b < 2) (R : ℝ) (z : ℂ) :
    Integrable fun w => powInd b R (z - w) := (integrable_powInd hb R).comp_sub_left z

lemma integral_powInd_sub (b R : ℝ) (z : ℂ) :
    ∫ w, powInd b R (z - w) = ∫ w, powInd b R w := integral_sub_left_eq_self _ volume z

/-- `x^{-a} y^{-1} ≤ x^{-(1+a)} + y^{-(1+a)}`. -/
lemma rpow_mul_inv_le {x y a : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (ha : 0 ≤ a) :
    x ^ (-a) * y ^ (-1 : ℝ) ≤ x ^ (-(1 + a)) + y ^ (-(1 + a)) := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [Real.zero_rpow (by norm_num), mul_zero]
    exact add_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg le_rfl _)
  rcases le_total x y with h | h
  · have h1 : y ^ (-1 : ℝ) ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_nonpos hx h (by norm_num)
    calc _ ≤ x ^ (-a) * x ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx.le _)
      _ = x ^ (-(1 + a)) := by rw [← Real.rpow_add hx]; ring_nf
      _ ≤ _ := le_add_of_nonneg_right (Real.rpow_nonneg hy.le _)
  · have h1 : x ^ (-a) ≤ y ^ (-a) := Real.rpow_le_rpow_of_nonpos hy h (by linarith)
    calc _ ≤ y ^ (-a) * y ^ (-1 : ℝ) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hy.le _)
      _ = y ^ (-(1 + a)) := by rw [← Real.rpow_add hy]; ring_nf
      _ ≤ _ := le_add_of_nonneg_left (Real.rpow_nonneg hx.le _)

lemma norm_cauchyKer' (w : ℂ) : ‖cauchyKer w‖ = π⁻¹ * ‖w‖⁻¹ := by
  rw [norm_cauchyKer, Real.rpow_neg_one]

/-- The difference of two kernels: Hölder continuity with exponent `1/2`. -/
lemma norm_cauchyKer_sub_le (u v : ℂ) :
    ‖cauchyKer u - cauchyKer v‖ ≤
      2 * π⁻¹ * ‖u - v‖ ^ (1 / 2 : ℝ) * (‖u‖ ^ (-(3 / 2) : ℝ) + ‖v‖ ^ (-(3 / 2) : ℝ)) := by
  have hpi : 0 < π⁻¹ := inv_pos.2 Real.pi_pos
  have h0 : cauchyKer 0 = 0 := by simp [cauchyKer]
  have aux : ∀ w : ℂ, w ≠ 0 → ‖cauchyKer w‖ ≤
      2 * π⁻¹ * ‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ (-(3 / 2) : ℝ) := by
    intro w hw
    have hw' := norm_pos_iff.2 hw
    rw [norm_cauchyKer, mul_assoc, ← Real.rpow_add hw',
      show (1 / 2 : ℝ) + -(3 / 2) = -1 by norm_num]
    nlinarith [mul_nonneg hpi.le (Real.rpow_nonneg hw'.le (-1))]
  have h32 : (0 : ℝ) ^ (-(3 / 2) : ℝ) = 0 := Real.zero_rpow (by norm_num)
  by_cases hu : u = 0
  · subst hu
    by_cases hv : v = 0
    · subst hv; simp [h0]
    · simpa [h0, h32] using aux v hv
  by_cases hv : v = 0
  · subst hv; simpa [h0, h32] using aux u hu
  have hu' := norm_pos_iff.2 hu
  have hv' := norm_pos_iff.2 hv
  have e : cauchyKer u - cauchyKer v = (π : ℂ)⁻¹ * ((v - u) * (u⁻¹ * v⁻¹)) := by
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [cauchyKer]; field_simp
  rw [e, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_sub_rev v u]
  set x := ‖u‖ with hx
  set y := ‖v‖ with hy
  set d := ‖u - v‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have h1 : d ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) + y ^ (1 / 2 : ℝ) :=
    (Real.rpow_le_rpow hd0 (norm_sub_le u v) (by norm_num)).trans
      (Real.rpow_add_le_add_rpow hu'.le hv'.le (by norm_num) (by norm_num))
  have h2 : d = d ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add_of_nonneg hd0 (by norm_num) (by norm_num)]; norm_num
  have h3 := rpow_mul_inv_le (a := 1 / 2) hu' hv'.le (by norm_num)
  have h4 := rpow_mul_inv_le (a := 1 / 2) hv' hu'.le (by norm_num)
  norm_num at h3 h4
  have h5 : x ^ (1 / 2 : ℝ) * x⁻¹ = x ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hu']; norm_num
  have h6 : y ^ (1 / 2 : ℝ) * y⁻¹ = y ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hv']; norm_num
  have h7 : (x ^ (1 / 2 : ℝ) + y ^ (1 / 2 : ℝ)) * (x⁻¹ * y⁻¹) ≤
      2 * (x ^ (-(3 / 2) : ℝ) + y ^ (-(3 / 2) : ℝ)) := by
    have e1 : (x ^ (1 / 2 : ℝ) + y ^ (1 / 2 : ℝ)) * (x⁻¹ * y⁻¹) =
        (x ^ (1 / 2 : ℝ) * x⁻¹) * y⁻¹ + (y ^ (1 / 2 : ℝ) * y⁻¹) * x⁻¹ := by ring
    rw [e1, h5, h6]
    norm_num
    rw [Real.rpow_neg_one] at h3 h4
    linarith
  have hd12 : 0 ≤ d ^ (1 / 2 : ℝ) := Real.rpow_nonneg hd0 _
  calc π⁻¹ * (d * (x⁻¹ * y⁻¹))
      = π⁻¹ * d ^ (1 / 2 : ℝ) * (d ^ (1 / 2 : ℝ) * (x⁻¹ * y⁻¹)) := by
        nth_rewrite 1 [h2]; ring
    _ ≤ π⁻¹ * d ^ (1 / 2 : ℝ) * (2 * (x ^ (-(3 / 2) : ℝ) + y ^ (-(3 / 2) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ h7) (by positivity)
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

/-! ## 2. The inequality of Pompeiu with a singularity at `0` -/

section Singular

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma dbar_const (J₀ : F →L[ℝ] F) (c : F) (z : ℂ) : dbar J₀ (fun _ => c) z = 0 := by simp [dbar]

/-- **The inequality of Pompeiu for a function with a singularity at `0` weaker than `1/|z|`.**
`Λ` is evaluation at a point, or the difference of two such, with the kernel `κ`. -/
theorem norm_le_of_singular {J₀ : F →L[ℝ] F} {f : ℂ → F} {A a R : ℝ} (ha : a < 1)
    (hf : ContDiffOn ℝ 1 f {0}ᶜ) (hsupp : ∀ z, R ≤ ‖z‖ → f z = 0)
    (hA0 : 0 ≤ A) (hA : ∀ z ≠ 0, ‖f z‖ ≤ A * ‖z‖ ^ (-a)) (ha0 : 0 ≤ a)
    {Λ : (ℂ → F) → F} {κ : ℂ → ℂ}
    (hΛ : ∀ g : ℂ → F, ContDiff ℝ 1 g → HasCompactSupport g →
      Λ g = ∫ w, cmulL J₀ (κ w) (dbar J₀ g w)) {δ : ℝ} (hδ : 0 < δ)
    (hΛf : ∀ g : ℂ → F, (∀ w, δ ≤ ‖w‖ → g w = f w) → Λ g = Λ f)
    {N : ℝ} (hN0 : 0 ≤ N) (hN : ∀ w, ‖w‖ ≤ δ → ‖κ w‖ ≤ N) {φ : ℂ → ℝ} (hφ : Integrable φ)
    (hφ0 : ∀ w, 0 ≤ φ w) (h : ∀ w ≠ 0, ‖κ w‖ * ‖dbar J₀ f w‖ ≤ φ w) :
    ‖Λ f‖ ≤ (1 + ‖J₀‖) * ∫ w, φ w := by
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_bound_fderiv_unitBump
  set j := 1 + ‖J₀‖ with hj
  have hj0 : 0 ≤ j := by positivity
  set c₀ : ℝ := j * (N * (j * (Cχ * A)) * (2 * π)) with hc₀
  have key : ∀ ε, 0 < ε → ε < δ → ‖Λ f‖ ≤ j * (∫ w, φ w) + c₀ * (ε / 2) ^ (1 - a) := by
    intro ε hε hεδ
    set ζ : ℂ → ℝ := fun w => 1 - unitBump (0 + ε⁻¹ • w) with hζ
    have hbd : ∀ w, DifferentiableAt ℝ (unitBump : ℂ → ℝ) w := fun w =>
      unitBump.contDiff.differentiable (n := 1) one_ne_zero w
    have hζs : ContDiff ℝ 1 ζ :=
      contDiff_const.sub (unitBump.contDiff.comp (contDiff_affine 0 ε⁻¹))
    have hζd : ∀ w, fderiv ℝ ζ w = -(ε⁻¹ • fderiv ℝ unitBump (0 + ε⁻¹ • w)) := fun w => by
      have := fderiv_comp_affine (f := unitBump) (c := 0) (r := ε⁻¹) (z := w) (hbd _)
      rw [← this]
      simp only [hζ]
      exact fderiv_const_sub 1
    have hn : ∀ w : ℂ, ‖0 + ε⁻¹ • w‖ = ε⁻¹ * ‖w‖ := fun w => by
      rw [zero_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
    have hζ0 : ∀ w : ℂ, ‖w‖ < ε / 2 → ζ w = 0 := fun w hw => by
      simp only [hζ]
      rw [unitBump.one_of_mem_closedBall, sub_self]
      rw [mem_closedBall_zero_iff, hn, inv_mul_le_iff₀ hε]
      simp only [unitBump]; linarith
    have hζ1 : ∀ w : ℂ, ε ≤ ‖w‖ → ζ w = 1 := fun w hw => by
      simp only [hζ]
      rw [unitBump_eq_zero, sub_zero]
      rw [hn, le_inv_mul_iff₀ hε]; linarith
    have hζabs : ∀ w, |ζ w| ≤ 1 := fun w => by
      simp only [hζ]
      have h1 : 0 ≤ unitBump (0 + ε⁻¹ • w) := unitBump.nonneg
      have h2 : unitBump (0 + ε⁻¹ • w) ≤ 1 := unitBump.le_one
      rw [abs_le]; constructor <;> linarith
    set g : ℂ → F := fun w => ζ w • f w with hg
    have hg0 : ∀ w : ℂ, ‖w‖ < ε / 2 → g =ᶠ[𝓝 w] fun _ => 0 := fun w hw => by
      filter_upwards [isOpen_ball.mem_nhds (show w ∈ ball (0 : ℂ) (ε / 2) by simpa using hw)]
        with x hx
      simp only [hg]; rw [hζ0 x (by simpa using hx), zero_smul]
    have hgs : ContDiff ℝ 1 g := by
      rw [contDiff_iff_contDiffAt]
      intro w
      by_cases hw : w = 0
      · subst hw
        exact contDiffAt_const.congr_of_eventuallyEq (hg0 0 (by simpa using hε))
      · exact hζs.contDiffAt.smul (hf.contDiffAt (isOpen_compl_singleton.mem_nhds hw))
    have hgc : HasCompactSupport g := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun w hw => ?_
      simp only [hg]
      rw [hsupp w (by simp only [mem_closedBall_zero_iff, not_le] at hw; exact hw.le), smul_zero]
    have hgf : Λ g = Λ f := hΛf g fun w hw => by
      simp only [hg]; rw [hζ1 w (hεδ.le.trans hw), one_smul]
    set q : ℝ := N * (j * (ε⁻¹ * Cχ * (A * (ε / 2) ^ (-a)))) with hq
    have hq0 : 0 ≤ q := by positivity
    set ψ : ℂ → ℝ := fun w => φ w + (closedBall (0 : ℂ) ε).indicator (fun _ => q) w with hψ
    have hi : Integrable ((closedBall (0 : ℂ) ε).indicator fun _ => q) :=
      (integrableOn_const (isCompact_closedBall (0 : ℂ) ε).measure_lt_top.ne).integrable_indicator
        isClosed_closedBall.measurableSet
    have hpt : ∀ w, ‖κ w‖ * ‖dbar J₀ g w‖ ≤ ψ w := by
      intro w
      have hind : 0 ≤ (closedBall (0 : ℂ) ε).indicator (fun _ => q) w :=
        indicator_nonneg (fun _ _ => hq0) _
      by_cases h1 : ‖w‖ < ε / 2
      · rw [dbar_congr (hg0 w h1), dbar_const, norm_zero, mul_zero]
        exact add_nonneg (hφ0 w) hind
      push Not at h1
      have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at h1; linarith
      have hd := norm_dbar_smul_le J₀ (hζs.differentiable one_ne_zero w)
        ((hf.contDiffAt (isOpen_compl_singleton.mem_nhds hw0)).differentiableAt one_ne_zero)
      have h2 : |ζ w| * ‖dbar J₀ f w‖ ≤ ‖dbar J₀ f w‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (hζabs w)
      by_cases h3 : ‖w‖ ≤ ε
      · have h4 : ‖fderiv ℝ ζ w‖ ≤ ε⁻¹ * Cχ := by
          rw [hζd, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
          exact mul_le_mul_of_nonneg_left (hCχ _) (inv_nonneg.2 hε.le)
        have h5 : ‖f w‖ ≤ A * (ε / 2) ^ (-a) := (hA w hw0).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)) hA0)
        rw [hψ]; simp only
        rw [indicator_of_mem (by simpa using h3)]
        calc _ ≤ ‖κ w‖ * (‖dbar J₀ f w‖ + j * (ε⁻¹ * Cχ * (A * (ε / 2) ^ (-a)))) := by
              refine mul_le_mul_of_nonneg_left (hd.trans (add_le_add h2 ?_)) (norm_nonneg _)
              refine mul_le_mul_of_nonneg_left ?_ hj0
              exact mul_le_mul h4 h5 (norm_nonneg _) (by positivity)
          _ = ‖κ w‖ * ‖dbar J₀ f w‖ + ‖κ w‖ * (j * (ε⁻¹ * Cχ * (A * (ε / 2) ^ (-a)))) :=
              mul_add _ _ _
          _ ≤ _ := add_le_add (h w hw0)
              (mul_le_mul_of_nonneg_right (hN w (h3.trans hεδ.le)) (by positivity))
      · push Not at h3
        have h4 : fderiv ℝ ζ w = 0 := by
          have h5 : ζ =ᶠ[𝓝 w] fun _ => 1 := by
            filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h3)] with x hx
            exact hζ1 x hx.le
          rw [h5.fderiv_eq]; simp
        rw [h4, norm_zero, zero_mul, mul_zero, add_zero] at hd
        exact (mul_le_mul_of_nonneg_left (hd.trans h2) (norm_nonneg _)).trans
          ((h w hw0).trans (le_add_of_nonneg_right hind))
    have h6 : ‖Λ g‖ ≤ j * ∫ w, ψ w := by
      rw [hΛ g hgs hgc, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((hφ.add hi).const_mul _)
        (Eventually.of_forall fun w => ?_)
      exact (norm_cmulL_le J₀ _ _).trans (mul_le_mul_of_nonneg_left (hpt w) hj0)
    have h7 : ∫ w, ψ w = (∫ w, φ w) + π * ε ^ 2 * q := by
      rw [hψ, integral_add hφ hi, integral_indicator isClosed_closedBall.measurableSet,
        setIntegral_const, smul_eq_mul, Measure.real, Complex.volume_closedBall,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hε.le]
      simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
      ring
    rw [hgf, h7] at h6
    refine h6.trans (le_of_eq ?_)
    have h8 : (ε / 2) ^ (1 - a) = (ε / 2) * (ε / 2) ^ (-a) := by
      rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one]
    rw [h8, hc₀, hq]
    field_simp
  have hlim : Tendsto (fun ε : ℝ => j * (∫ w, φ w) + c₀ * (ε / 2) ^ (1 - a)) (𝓝[>] 0)
      (𝓝 (j * (∫ w, φ w) + c₀ * 0)) := by
    refine tendsto_const_nhds.add (Tendsto.const_mul _ ?_)
    have h1 : ContinuousAt (fun ε : ℝ => (ε / 2) ^ (1 - a)) 0 :=
      (continuousAt_id.div_const 2).rpow_const (Or.inr (by linarith))
    have h2 : ((0 : ℝ) / 2) ^ (1 - a) = 0 := by
      rw [zero_div, Real.zero_rpow (by linarith)]
    have h3 := h1.tendsto
    simp only [h2] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε using key ε hε.1 hε.2

/-- The formula of Pompeiu with the kernel `1/(π(z - w))`. -/
lemma pompeiu' {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {g : ℂ → F} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (z : ℂ) :
    g z = ∫ w, cmulL J₀ (cauchyKer (z - w)) (dbar J₀ g w) := by
  rw [← integral_sub_left_eq_self _ volume z, ← pompeiu hJ hg hc z]
  simp only [sub_sub_cancel]

lemma integrable_pompeiu {J₀ : F →L[ℝ] F} {g : ℂ → F} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (z : ℂ) :
    Integrable fun w => cmulL J₀ (cauchyKer (z - w)) (dbar J₀ g w) := by
  have h1 : Continuous (dbar J₀ g) := by
    have h := hg.continuous_fderiv one_ne_zero
    exact continuous_const.smul ((h.clm_apply continuous_const).add
      (J₀.continuous.comp (h.clm_apply continuous_const)))
  have h2 : HasCompactSupport (dbar J₀ g) := by
    refine (hc.fderiv ℝ).mono fun z hz => ?_
    rw [Function.mem_support] at hz ⊢
    exact fun h => hz (by rw [dbar, h]; simp)
  have h3 := (integrable_cauchy (J₀ := J₀) h1 h2 z).comp_sub_left z
  simpa only [sub_sub_cancel] using h3

lemma dbar_eq_zero_of_supp {J₀ : F →L[ℝ] F} {f : ℂ → F} {R : ℝ} (hsupp : ∀ z, R ≤ ‖z‖ → f z = 0)
    {w : ℂ} (hw : R < ‖w‖) : dbar J₀ f w = 0 := by
  have h : f =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hw)] with x hx
    exact hsupp x hx.le
  rw [dbar_congr h, dbar_const]

/-- A function with compact support whose singularity at `0` is weaker than `1/|z|`, together with
its `∂̄`, is bounded. -/
theorem exists_bound_of_singular_supp {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {f : ℂ → F}
    {A a R : ℝ} (ha : a < 1) (ha0 : 0 ≤ a) (hA0 : 0 ≤ A)
    (hf : ContDiffOn ℝ 1 f {0}ᶜ) (hsupp : ∀ z, R ≤ ‖z‖ → f z = 0)
    (hA : ∀ z ≠ 0, ‖f z‖ ≤ A * ‖z‖ ^ (-a)) (hD : ∀ z ≠ 0, ‖dbar J₀ f z‖ ≤ A * ‖z‖ ^ (-a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ≠ 0, ‖f z‖ ≤ C := by
  have hb : 1 + a < 2 := by linarith
  set I := ∫ w, powInd (1 + a) (2 * R) w with hI
  have hI0 : 0 ≤ I := integral_nonneg (powInd_nonneg _ _)
  have hpi : 0 < π⁻¹ := inv_pos.2 Real.pi_pos
  refine ⟨(1 + ‖J₀‖) * (π⁻¹ * A * (I + I)), by positivity, fun z hz => ?_⟩
  by_cases hzR : R ≤ ‖z‖
  · rw [hsupp z hzR, norm_zero]; positivity
  push Not at hzR
  have hz' := norm_pos_iff.2 hz
  set φ : ℂ → ℝ := fun w =>
    π⁻¹ * A * (powInd (1 + a) (2 * R) w + powInd (1 + a) (2 * R) (z - w)) with hφ
  have hφi : Integrable φ :=
    ((integrable_powInd hb _).add (integrable_powInd_sub hb _ z)).const_mul _
  have hφ0 : ∀ w, 0 ≤ φ w := fun w =>
    mul_nonneg (by positivity) (add_nonneg (powInd_nonneg _ _ _) (powInd_nonneg _ _ _))
  have h := norm_le_of_singular (J₀ := J₀) (Λ := fun g => g z) (κ := fun w => cauchyKer (z - w))
    (δ := ‖z‖ / 2) (N := π⁻¹ * (‖z‖ / 2)⁻¹) ha hf hsupp hA0 hA ha0
    (fun g hg hc => pompeiu' hJ hg hc z) (by positivity) (fun g hg => hg z (by linarith))
    (by positivity) (fun w hw => by
      rw [norm_cauchyKer']
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hpi.le
      have := norm_sub_norm_le z w; linarith) hφi hφ0 fun w hw => by
      by_cases hwR : R < ‖w‖
      · rw [dbar_eq_zero_of_supp hsupp hwR, norm_zero, mul_zero]; exact hφ0 w
      push Not at hwR
      have h1 : ‖z - w‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
      rw [hφ]; simp only
      rw [powInd_of_le (by linarith), powInd_of_le h1, norm_cauchyKer]
      calc _ ≤ π⁻¹ * ‖z - w‖ ^ (-1 : ℝ) * (A * ‖w‖ ^ (-a)) :=
            mul_le_mul_of_nonneg_left (hD w hw) (by positivity)
        _ = π⁻¹ * A * (‖w‖ ^ (-a) * ‖z - w‖ ^ (-1 : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (rpow_mul_inv_le (norm_pos_iff.2 hw) (norm_nonneg _) ha0) (by positivity)
  refine h.trans (le_of_eq ?_)
  rw [hφ, integral_const_mul, integral_add (integrable_powInd hb _) (integrable_powInd_sub hb _ z),
    integral_powInd_sub]

/-- A bounded function with compact support and bounded `∂̄` off `0` is Hölder continuous. -/
theorem exists_holder_of_bounded_supp {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {f : ℂ → F}
    {A R : ℝ} (hA0 : 0 ≤ A)
    (hf : ContDiffOn ℝ 1 f {0}ᶜ) (hsupp : ∀ z, R ≤ ‖z‖ → f z = 0)
    (hA : ∀ z ≠ 0, ‖f z‖ ≤ A) (hD : ∀ z ≠ 0, ‖dbar J₀ f z‖ ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ≠ 0, ∀ z' ≠ 0, ‖z‖ ≤ R → ‖z'‖ ≤ R →
      ‖f z - f z'‖ ≤ C * ‖z - z'‖ ^ (1 / 2 : ℝ) := by
  have hb : (3 / 2 : ℝ) < 2 := by norm_num
  set I := ∫ w, powInd (3 / 2) (2 * R) w with hI
  have hI0 : 0 ≤ I := integral_nonneg (powInd_nonneg _ _)
  have hpi : 0 < π⁻¹ := inv_pos.2 Real.pi_pos
  refine ⟨(1 + ‖J₀‖) * (A * (2 * π⁻¹) * (I + I)), by positivity, fun z hz z' hz' hzR hzR' => ?_⟩
  have hn := norm_pos_iff.2 hz
  have hn' := norm_pos_iff.2 hz'
  set d := ‖z - z'‖ ^ (1 / 2 : ℝ) with hd
  have hd0 : 0 ≤ d := Real.rpow_nonneg (norm_nonneg _) _
  set φ : ℂ → ℝ := fun w =>
    A * (2 * π⁻¹ * d) * (powInd (3 / 2) (2 * R) (z - w) + powInd (3 / 2) (2 * R) (z' - w)) with hφ
  have hφi : Integrable φ :=
    ((integrable_powInd_sub hb _ z).add (integrable_powInd_sub hb _ z')).const_mul _
  have hφ0 : ∀ w, 0 ≤ φ w := fun w =>
    mul_nonneg (by positivity) (add_nonneg (powInd_nonneg _ _ _) (powInd_nonneg _ _ _))
  set m := min ‖z‖ ‖z'‖ with hm
  have hm0 : 0 < m := lt_min hn hn'
  have hk : ∀ x : ℂ, m ≤ ‖x‖ → ∀ w : ℂ, ‖w‖ ≤ m / 2 → ‖cauchyKer (x - w)‖ ≤ π⁻¹ * (m / 2)⁻¹ := by
    intro x hx w hw
    rw [norm_cauchyKer']
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hpi.le
    have := norm_sub_norm_le x w; linarith
  have h := norm_le_of_singular (J₀ := J₀) (Λ := fun g => g z - g z')
    (κ := fun w => cauchyKer (z - w) - cauchyKer (z' - w))
    (δ := m / 2) (N := π⁻¹ * (m / 2)⁻¹ + π⁻¹ * (m / 2)⁻¹) (a := 0) zero_lt_one hf hsupp hA0
    (fun w hw => by simpa using hA w hw) le_rfl
    (fun g hg hc => by
      rw [pompeiu' hJ hg hc z, pompeiu' hJ hg hc z',
        ← integral_sub (integrable_pompeiu hg hc z) (integrable_pompeiu hg hc z')]
      simp only [map_sub, sub_apply]) (by positivity)
    (fun g hg => by
      rw [hg z (by linarith [min_le_left ‖z‖ ‖z'‖]), hg z' (by linarith [min_le_right ‖z‖ ‖z'‖])])
    (by positivity) (fun w hw => (norm_sub_le _ _).trans
      (add_le_add (hk z (min_le_left _ _) w hw) (hk z' (min_le_right _ _) w hw))) hφi hφ0
    fun w hw => by
      by_cases hwR : R < ‖w‖
      · rw [dbar_eq_zero_of_supp hsupp hwR, norm_zero, mul_zero]; exact hφ0 w
      push Not at hwR
      have h1 : ‖z - w‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
      have h2 : ‖z' - w‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
      have h3 := norm_cauchyKer_sub_le (z - w) (z' - w)
      rw [sub_sub_sub_cancel_right, ← hd] at h3
      rw [hφ]; simp only
      rw [powInd_of_le h1, powInd_of_le h2]
      refine (mul_le_mul h3 (hD w hw) (norm_nonneg _) ((norm_nonneg _).trans h3)).trans
        (le_of_eq (by ring))
  refine h.trans (le_of_eq ?_)
  rw [hφ, integral_const_mul,
    integral_add (integrable_powInd_sub hb _ z) (integrable_powInd_sub hb _ z'),
    integral_powInd_sub, integral_powInd_sub]
  ring

/-! ## 3. The local statements -/

/-- A cut-off of the disc of radius `r'` inside the disc of radius `r`, applied to a function on
the punctured disc. -/
lemma exists_cutoff_punctured {J₀ : F →L[ℝ] F} {f : ℂ → F} {r' r A a : ℝ}
    (hr0 : 0 < r') (hr : r' < r) (hA0 : 0 ≤ A) (hf : ContDiffOn ℝ 1 f (ball 0 r \ {0}))
    (hA : ∀ z ∈ ball (0 : ℂ) r \ {0}, ‖f z‖ ≤ A * ‖z‖ ^ (-a))
    (hD : ∀ z ∈ ball (0 : ℂ) r \ {0}, ‖dbar J₀ f z‖ ≤ A * ‖z‖ ^ (-a)) :
    ∃ (g : ℂ → F) (B : ℝ), 0 ≤ B ∧ ContDiffOn ℝ 1 g {0}ᶜ ∧ (∀ z, r ≤ ‖z‖ → g z = 0) ∧
      (∀ z ≠ 0, ‖g z‖ ≤ B * ‖z‖ ^ (-a)) ∧ (∀ z ≠ 0, ‖dbar J₀ g z‖ ≤ B * ‖z‖ ^ (-a)) ∧
      ∀ z, ‖z‖ ≤ r' → g z = f z := by
  obtain ⟨ρ, h1, h2⟩ := exists_between hr
  let χ : ContDiffBump (0 : ℂ) := ⟨r', ρ, hr0, h1⟩
  have hχs : ContDiff ℝ 1 (χ : ℂ → ℝ) := χ.contDiff
  obtain ⟨Cχ, hCχ⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hχs.continuous_fderiv one_ne_zero)
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  have hχ1 : ∀ z, |χ z| ≤ 1 := fun z => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
  have hts : tsupport χ = closedBall 0 ρ := χ.tsupport_eq
  have hz0 : ∀ z : ℂ, ρ < ‖z‖ → (fun w => χ w • f w) =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    have h3 : z ∉ tsupport χ := by rw [hts]; simpa using hz
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h3] with w hw
    rw [hw]; simp
  have hj : 0 ≤ ‖J₀‖ := norm_nonneg _
  have hin : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ρ → z ∈ ball (0 : ℂ) r \ {0} := fun z hz hzρ =>
    ⟨by simpa using lt_of_le_of_lt hzρ h2, hz⟩
  have hopen : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  refine ⟨fun z => χ z • f z, A + (1 + ‖J₀‖) * (Cχ * A), by positivity, ?_, fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hzρ : ‖z‖ ≤ ρ
    · exact hχs.contDiffAt.smul (hf.contDiffAt (hopen.mem_nhds (hin z hz hzρ)))
    · exact contDiffAt_const.congr_of_eventuallyEq (hz0 z (not_le.1 hzρ))
  · exact (hz0 z (by linarith)).self_of_nhds
  · have hp : 0 ≤ ‖z‖ ^ (-a) := Real.rpow_nonneg (norm_nonneg _) _
    by_cases hzρ : ‖z‖ ≤ ρ
    · rw [norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hχ1 z)).trans ((hA z (hin z hz hzρ)).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp
    · have h3 : χ z • f z = 0 := (hz0 z (not_le.1 hzρ)).self_of_nhds
      simp only [h3, norm_zero]
      positivity
  · have hp : 0 ≤ ‖z‖ ^ (-a) := Real.rpow_nonneg (norm_nonneg _) _
    by_cases hzρ : ‖z‖ ≤ ρ
    · have hz' := hin z hz hzρ
      refine (norm_dbar_smul_le J₀ (hχs.differentiable one_ne_zero z)
        ((hf.contDiffAt (hopen.mem_nhds hz')).differentiableAt one_ne_zero)).trans ?_
      calc _ ≤ ‖dbar J₀ f z‖ + (1 + ‖J₀‖) * (Cχ * ‖f z‖) := by
            gcongr
            · exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 z)
            · exact hCχ z
        _ ≤ A * ‖z‖ ^ (-a) + (1 + ‖J₀‖) * (Cχ * (A * ‖z‖ ^ (-a))) := by
            gcongr
            exacts [hD z hz', hA z hz']
        _ = _ := by ring
    · rw [dbar_congr (hz0 z (not_le.1 hzρ)), dbar_const, norm_zero]; positivity
  · simp only
    rw [χ.one_of_mem_closedBall (by simpa using hz), one_smul]

/-- **If `f` and `∂̄f` are bounded by `A |z|^{-a}` off `0`, `a < 1`, then `f` is bounded near
`0`.** -/
theorem exists_bound_of_singular {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {f : ℂ → F}
    {r' r A a : ℝ} (hr : r' < r) (ha : a < 1) (ha0 : 0 ≤ a) (hA0 : 0 ≤ A)
    (hf : ContDiffOn ℝ 1 f (ball 0 r \ {0}))
    (hA : ∀ z ∈ ball (0 : ℂ) r \ {0}, ‖f z‖ ≤ A * ‖z‖ ^ (-a))
    (hD : ∀ z ∈ ball (0 : ℂ) r \ {0}, ‖dbar J₀ f z‖ ≤ A * ‖z‖ ^ (-a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ ball (0 : ℂ) r' \ {0}, ‖f z‖ ≤ C := by
  rcases le_or_gt r' 0 with h0 | h0
  · exact ⟨0, le_rfl, fun z hz => by rw [ball_eq_empty.2 h0] at hz; exact hz.1.elim⟩
  obtain ⟨g, B, hB0, hg, hs, hgA, hgD, hgf⟩ := exists_cutoff_punctured h0 hr hA0 hf hA hD
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_singular_supp hJ ha ha0 hB0 hg hs hgA hgD
  refine ⟨C, hC0, fun z hz => ?_⟩
  rw [← hgf z (by simpa using (mem_ball_zero_iff.1 hz.1).le)]
  exact hC z hz.2

/-- **If `f` and `∂̄f` are bounded off `0`, then `f` is Hölder continuous near `0`.** -/
theorem exists_holder_of_bounded {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {f : ℂ → F}
    {r' r A : ℝ} (hr : r' < r) (hA0 : 0 ≤ A) (hf : ContDiffOn ℝ 1 f (ball 0 r \ {0}))
    (hA : ∀ z ∈ ball (0 : ℂ) r \ {0}, ‖f z‖ ≤ A)
    (hD : ∀ z ∈ ball (0 : ℂ) r \ {0}, ‖dbar J₀ f z‖ ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ ball (0 : ℂ) r' \ {0}, ∀ z' ∈ ball (0 : ℂ) r' \ {0},
      ‖f z - f z'‖ ≤ C * ‖z - z'‖ ^ (1 / 2 : ℝ) := by
  rcases le_or_gt r' 0 with h0 | h0
  · exact ⟨0, le_rfl, fun z hz => by rw [ball_eq_empty.2 h0] at hz; exact hz.1.elim⟩
  obtain ⟨g, B, hB0, hg, hs, hgA, hgD, hgf⟩ := exists_cutoff_punctured (a := 0) h0 hr hA0 hf
    (by simpa using hA) (by simpa using hD)
  obtain ⟨C, hC0, hC⟩ := exists_holder_of_bounded_supp hJ hB0 hg hs
    (by simpa using hgA) (by simpa using hgD)
  refine ⟨C, hC0, fun z hz z' hz' => ?_⟩
  have h1 := (mem_ball_zero_iff.1 hz.1).le
  have h2 := (mem_ball_zero_iff.1 hz'.1).le
  rw [← hgf z h1, ← hgf z' h2]
  exact hC z hz.2 z' hz'.2 (h1.trans hr.le) (h2.trans hr.le)

end Singular

/-! ## 4. Bounded solutions of `∂̄U = H(U)` on a punctured disc -/

section Punctured

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma isOpen_puncturedBall (r : ℝ) : IsOpen (ball (0 : ℂ) r \ {0}) :=
  isOpen_ball.sdiff isClosed_singleton

/-- **The derivative of a bounded solution on a punctured disc is bounded** near the puncture. -/
theorem exists_gradient_bound_punctured {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {H : F → F}
    {Ω K : Set F} (hΩ : IsOpen Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hKc : IsCompact K) (hK : K ⊆ Ω)
    {r' r : ℝ} (hr : r' < r) {U : ℂ → F} (hU : IsDbarSolution J₀ H K (ball 0 r \ {0}) U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ ball (0 : ℂ) r' \ {0}, ‖fderiv ℝ U z‖ ≤ C := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  rcases le_or_gt r' 0 with h0 | h0
  · exact ⟨0, le_rfl, fun z hz => by rw [ball_eq_empty.2 h0] at hz; exact hz.1.elim⟩
  obtain ⟨r₂, hr2, hr2'⟩ := exists_between hr
  obtain ⟨r₁, hr1, hr1'⟩ := exists_between hr2'
  have hr20 : 0 < r₂ := h0.trans hr2
  have hr10 : 0 < r₁ := hr20.trans hr1
  have hO := isOpen_puncturedBall r
  obtain ⟨C₁, hC10, hC1⟩ := exists_gradient_bound hJ hΩ hH hKc hK
  obtain ⟨Cg, hCg0, hCg⟩ := exists_gradient_estimate hJ
  obtain ⟨A, hA0, hA⟩ := exists_bound_on_compact hKc (continuousOn_id (s := K))
  obtain ⟨B, hB0, hB⟩ := exists_bound_on_compact hKc (hH.continuousOn.mono hK)
  obtain ⟨L, hL0, hL⟩ := exists_bound_on_compact hKc
    ((hH.continuousOn_fderiv_of_isOpen hΩ (by simp)).mono hK)
  -- the scaled bound
  set σ : ℝ := min (min (1 / 2) ((r - r₁) / r₁)) (1 / r₁) with hσ
  have hσ0 : 0 < σ := lt_min (lt_min (by norm_num) (div_pos (by linarith) hr10)) (by positivity)
  have hσ1 : σ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hσ2 : σ * r₁ ≤ r - r₁ := by
    rw [← le_div_iff₀ hr10]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hσ3 : σ * r₁ ≤ 1 := by rw [← le_div_iff₀ hr10]; exact min_le_right _ _
  have hs1 : ∀ z ∈ ball (0 : ℂ) r₁ \ {0}, ball z (σ * ‖z‖) ⊆ ball 0 r \ {0} := by
    intro z hz w hw
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz.2
    have hz1 : ‖z‖ < r₁ := by simpa using hz.1
    have hw' : ‖w - z‖ < σ * ‖z‖ := by simpa [dist_eq_norm] using hw
    have h1 : σ * ‖z‖ ≤ σ * r₁ := mul_le_mul_of_nonneg_left hz1.le hσ0.le
    have h2 : σ * ‖z‖ ≤ 1 / 2 * ‖z‖ := mul_le_mul_of_nonneg_right hσ1 hzn.le
    refine ⟨?_, fun h => ?_⟩
    · have := norm_le_norm_sub_add w z
      rw [mem_ball_zero_iff]; linarith
    · rw [mem_singleton_iff.1 h, zero_sub, norm_neg] at hw'; linarith
  have hg1 : ∀ z ∈ ball (0 : ℂ) r₁ \ {0}, ‖fderiv ℝ U z‖ ≤ C₁ / (σ * ‖z‖) := by
    intro z hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz.2
    have hz1 : ‖z‖ < r₁ := by simpa using hz.1
    exact hC1 z (σ * ‖z‖) (by positivity)
      ((mul_le_mul_of_nonneg_left hz1.le hσ0.le).trans hσ3) U
      (hU.mono (hs1 z hz) fun w hw => hU.mem w (hs1 z hz hw))
  -- Hölder continuity
  obtain ⟨Ch, hCh0, hCh⟩ := exists_holder_of_bounded hJ hr1' (le_max_of_le_left hA0 : 0 ≤ max A B)
    (hU.smooth.of_le (by simp)) (fun z hz => (hA _ (hU.mem z hz)).trans (le_max_left _ _))
    fun z hz => by rw [hU.eq z hz]; exact (hB _ (hU.mem z hz)).trans (le_max_right _ _)
  -- the improved bound
  set τ : ℝ := min (1 / 4) ((r₁ - r₂) / (2 * r₂)) with hτ
  have hτ0 : 0 < τ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hτ1 : τ ≤ 1 / 4 := min_le_left _ _
  have hτ2 : τ * r₂ ≤ (r₁ - r₂) / 2 := by
    have h1 : τ ≤ (r₁ - r₂) / (2 * r₂) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1; linarith
  set D : ℝ := Cg * (τ⁻¹ * Ch * r₂ ^ (0 : ℝ) + (B + 2 * τ * (L * (C₁ / σ))) * r₂ ^ (1 / 2 : ℝ))
    with hD
  have hD0 : 0 ≤ D := by positivity
  have hg2 : ∀ z ∈ ball (0 : ℂ) r₂ \ {0}, ‖fderiv ℝ U z‖ ≤ D * ‖z‖ ^ (-(1 / 2) : ℝ) := by
    intro z hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz.2
    have hz1 : ‖z‖ < r₂ := by simpa using hz.1
    have hin : ∀ w ∈ closedBall z (τ * ‖z‖), w ∈ ball (0 : ℂ) r₁ \ {0} ∧ ‖z‖ / 2 ≤ ‖w‖ := by
      intro w hw
      have hw' : ‖w - z‖ ≤ τ * ‖z‖ := by simpa [dist_eq_norm] using hw
      have h1 : τ * ‖z‖ ≤ τ * r₂ := mul_le_mul_of_nonneg_left hz1.le hτ0.le
      have h2 : τ * ‖z‖ ≤ 1 / 4 * ‖z‖ := mul_le_mul_of_nonneg_right hτ1 hzn.le
      have h3 := norm_le_norm_sub_add w z
      have h4 := norm_sub_norm_le z w
      rw [norm_sub_rev] at h4
      have h5 : ‖z‖ / 2 ≤ ‖w‖ := by linarith
      refine ⟨⟨by rw [mem_ball_zero_iff]; linarith, fun h => ?_⟩, h5⟩
      rw [mem_singleton_iff.1 h, norm_zero] at h5; linarith
    have hin' : ∀ w ∈ closedBall z (τ * ‖z‖), w ∈ ball (0 : ℂ) r \ {0} := fun w hw =>
      ⟨ball_subset_ball hr1'.le (hin w hw).1.1, (hin w hw).1.2⟩
    have hKO : MapsTo U (ball 0 r \ {0}) Ω := fun z hz => hK (hU.mem z hz)
    have hUs : ContDiffOn ℝ 1 (fun w => U w - U z) (ball 0 r \ {0}) :=
      (hU.smooth.of_le (by simp)).sub contDiffOn_const
    have hUd : ∀ w ∈ ball (0 : ℂ) r \ {0}, DifferentiableAt ℝ U w := fun w hw =>
      (hU.smooth.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)
    have h := hCg (fun w => U w - U z) (fun w => H (U w)) (ball 0 r \ {0}) z (τ * ‖z‖)
      (by positivity) hO hin' hUs (hH.comp hU.smooth hKO)
      (fun w hw => by
        rw [← hU.eq w (hin' w hw), dbar, dbar, fderiv_sub_const])
      (Ch * ‖z‖ ^ (1 / 2 : ℝ)) B (L * (C₁ / (σ * (‖z‖ / 2))))
      (fun w hw => by
        refine (hCh w (hin w hw).1 z ⟨ball_subset_ball hr1.le hz.1, hz.2⟩).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)) hCh0
        have hw' : ‖w - z‖ ≤ τ * ‖z‖ := by simpa [dist_eq_norm] using hw
        exact hw'.trans (mul_le_of_le_one_left hzn.le (by linarith)))
      (fun w hw => hB _ (hU.mem w (hin' w hw))) fun w hw => by
        have hHd : DifferentiableAt ℝ H (U w) :=
          (hH.contDiffAt (hΩ.mem_nhds (hKO (hin' w hw)))).differentiableAt (by simp)
        have e : fderiv ℝ (fun z => H (U z)) w = (fderiv ℝ H (U w)).comp (fderiv ℝ U w) :=
          (hHd.hasFDerivAt.comp w (hUd w (hin' w hw)).hasFDerivAt).fderiv
        rw [e]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hL _ (hU.mem w (hin' w hw))) ((hg1 w (hin w hw).1).trans ?_)
            (norm_nonneg _) hL0)
        have := (hin w hw).2
        gcongr
    rw [fderiv_sub_const] at h
    refine h.trans ?_
    rw [hD, mul_assoc Cg]
    refine mul_le_mul_of_nonneg_left ?_ hCg0
    have e1 : (τ * ‖z‖)⁻¹ * (Ch * ‖z‖ ^ (1 / 2 : ℝ)) = τ⁻¹ * Ch * ‖z‖ ^ (-(1 / 2) : ℝ) := by
      have : ‖z‖ ^ (-(1 / 2) : ℝ) = ‖z‖⁻¹ * ‖z‖ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hzn]; norm_num
      rw [this, mul_inv]; ring
    have e2 : τ * ‖z‖ * (L * (C₁ / (σ * (‖z‖ / 2)))) = 2 * τ * (L * (C₁ / σ)) := by
      field_simp
    have e3 : 1 ≤ r₂ ^ (1 / 2 : ℝ) * ‖z‖ ^ (-(1 / 2) : ℝ) := by
      rw [Real.rpow_neg hzn.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hzn _)]
      exact Real.rpow_le_rpow hzn.le hz1.le (by norm_num)
    rw [e1, e2, Real.rpow_zero, mul_one, add_mul, mul_assoc (B + _), add_assoc]
    refine add_le_add le_rfl (le_mul_of_one_le_right (by positivity) e3)
  -- the equation for the derivative
  have hsub : ball (0 : ℂ) r₂ \ {0} ⊆ ball 0 r \ {0} := fun z hz =>
    ⟨ball_subset_ball hr2'.le hz.1, hz.2⟩
  have hJ' : ∀ v, ContinuousLinearMap.compL ℝ ℂ F F J₀ (ContinuousLinearMap.compL ℝ ℂ F F J₀ v) =
      -v := fun v => by ext; simp [hJ]
  refine exists_bound_of_singular hJ' hr2 (a := 1 / 2) (by norm_num) (by norm_num)
    (A := D + L * D) (by positivity)
    (((hU.smooth.fderiv_of_isOpen hO (m := ∞) (by simp)).of_le (by simp)).mono hsub)
    (fun z hz => (hg2 z hz).trans ?_) fun z hz => ?_
  · have := Real.rpow_nonneg (norm_nonneg z) (-(1 / 2) : ℝ)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) this
  · have hp := Real.rpow_nonneg (norm_nonneg z) (-(1 / 2) : ℝ)
    rw [dbar_fderiv_eq hO hU.smooth hU.eq (hsub hz)
      ((hH.contDiffAt (hΩ.mem_nhds (hK (hU.mem z (hsub hz))))).differentiableAt (by simp))]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hL _ (hU.mem z (hsub hz))) (hg2 z hz) (norm_nonneg _) hL0).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD0) hp

/-- A continuous function, differentiable off `0`, whose derivative has a limit at `0`, is
differentiable at `0`. -/
lemma hasFDerivAt_zero_of_tendsto {V : ℂ → F} {L : ℂ →L[ℝ] F} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousAt V 0) (hd : ∀ z ∈ ball (0 : ℂ) r \ {0}, DifferentiableAt ℝ V z)
    (hL : Tendsto (fderiv ℝ V) (𝓝[≠] 0) (𝓝 L)) : HasFDerivAt V L 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖fderiv ℝ V z - L‖ ≤ ε := by
    filter_upwards [hL.eventually (closedBall_mem_nhds L hε)] with z hz
    simpa [dist_eq_norm] using hz
  obtain ⟨s, hs, h2⟩ := mem_nhdsWithin_iff.1 h1
  filter_upwards [ball_mem_nhds (0 : ℂ) (lt_min hs hr)] with z hz
  rw [zero_add]
  have hzs : ‖z‖ < s := (mem_ball_zero_iff.1 hz).trans_le (min_le_left _ _)
  have hzr : ‖z‖ < r := (mem_ball_zero_iff.1 hz).trans_le (min_le_right _ _)
  by_cases hz0 : z = 0
  · simp [hz0]
  set g : ℝ → F := fun t => V (t • z) - L (t • z) with hg
  have key : ∀ δ : ℝ, 0 < δ → δ < 1 → ‖g 1 - g δ‖ ≤ ε * ‖z‖ := by
    intro δ hδ hδ1
    have hmem : ∀ t ∈ Icc δ (1 : ℝ), t • z ≠ 0 ∧ ‖t • z‖ ≤ ‖z‖ := fun t ht => by
      have ht0 : 0 < t := hδ.trans_le ht.1
      refine ⟨smul_ne_zero ht0.ne' hz0, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hder : ∀ t ∈ Icc δ (1 : ℝ), HasDerivWithinAt g ((fderiv ℝ V (t • z) - L) z)
        (Icc δ 1) t := fun t ht => by
      obtain ⟨h3, h4⟩ := hmem t ht
      have hl : HasDerivAt (fun t : ℝ => t • z) z t := by
        simpa using (hasDerivAt_id t).smul_const z
      have h5 := (hd (t • z) ⟨by simpa using h4.trans_lt hzr, h3⟩).hasFDerivAt.comp_hasDerivAt t hl
      exact (h5.sub (L.hasFDerivAt.comp_hasDerivAt t hl)).hasDerivWithinAt
    have h6 := norm_image_sub_le_of_norm_deriv_le_segment' hder (C := ε * ‖z‖) fun t ht => by
      obtain ⟨h3, h4⟩ := hmem t (Ico_subset_Icc_self ht)
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact h2 ⟨by simpa using h4.trans_lt hzs, h3⟩
    refine (h6 1 (right_mem_Icc.2 hδ1.le)).trans ?_
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have hgc : Tendsto (fun δ : ℝ => ‖g 1 - g δ‖) (𝓝[>] 0) (𝓝 ‖g 1 - g 0‖) := by
    have h3 : ContinuousAt g 0 := by
      have h4 : ContinuousAt (fun t : ℝ => t • z) 0 := by fun_prop
      exact (ContinuousAt.comp (g := V) (by simpa using hc) h4).sub
        (L.continuous.continuousAt.comp h4)
    exact ((continuousAt_const.sub h3).norm.tendsto).mono_left nhdsWithin_le_nhds
  have h7 := le_of_tendsto hgc (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ using key δ hδ.1 hδ.2)
  have e : g 1 - g 0 = V z - V 0 - L z := by simp [hg]; abel
  rwa [e] at h7

/-- **A bounded solution on a punctured disc extends over the puncture**, of every class `C^n`. -/
theorem exists_extension_contDiffAt (n : ℕ) : ∀ {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F}, (∀ v, J₀ (J₀ v) = -v) →
    ∀ {H : F → F} {Ω K : Set F}, IsOpen Ω → ContDiffOn ℝ ∞ H Ω → IsCompact K → K ⊆ Ω →
    ∀ {r : ℝ}, 0 < r → ∀ {U : ℂ → F}, IsDbarSolution J₀ H K (ball 0 r \ {0}) U →
      ∃ q ∈ K, Tendsto U (𝓝[≠] 0) (𝓝 q) ∧ ContDiffAt ℝ n (Function.update U 0 q) 0 := by
  induction n with
  | zero =>
    intro F _ _ _ J₀ hJ H Ω K hΩ hH hKc hK r hr U hU
    have : CompleteSpace F := FiniteDimensional.complete ℝ F
    obtain ⟨A, hA0, hA⟩ := exists_bound_on_compact hKc (continuousOn_id (s := K))
    obtain ⟨B, hB0, hB⟩ := exists_bound_on_compact hKc (hH.continuousOn.mono hK)
    obtain ⟨C, hC0, hC⟩ := exists_holder_of_bounded hJ (half_lt_self hr)
      (le_max_of_le_left hA0 : 0 ≤ max A B) (hU.smooth.of_le (by simp))
      (fun z hz => (hA _ (hU.mem z hz)).trans (le_max_left _ _))
      fun z hz => by rw [hU.eq z hz]; exact (hB _ (hU.mem z hz)).trans (le_max_right _ _)
    have hpb : ball (0 : ℂ) (r / 2) \ {0} ∈ 𝓝[≠] (0 : ℂ) :=
      sdiff_mem_nhdsWithin_compl (ball_mem_nhds _ (by positivity)) _
    have hcau : Cauchy (map U (𝓝[≠] (0 : ℂ))) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε => ?_⟩
      have h1 : Tendsto (fun x : ℝ => C * (2 * x) ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
        have h2 : ContinuousAt (fun x : ℝ => C * (2 * x) ^ (1 / 2 : ℝ)) 0 :=
          continuousAt_const.mul
            ((continuousAt_const.mul continuousAt_id).rpow_const (Or.inr (by norm_num)))
        have h3 := h2.tendsto
        rwa [mul_zero, Real.zero_rpow (by norm_num), mul_zero] at h3
      obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (gt_mem_nhds hε))
      set s := min (η / 2) (r / 2) with hs
      have hs0 : 0 < s := lt_min (by positivity) (by positivity)
      refine ⟨U '' (ball (0 : ℂ) s \ {0}), image_mem_map
        (sdiff_mem_nhdsWithin_compl (ball_mem_nhds _ hs0) _), ?_⟩
      rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
      have hsub : ball (0 : ℂ) s ⊆ ball 0 (r / 2) := ball_subset_ball (min_le_right _ _)
      rw [dist_eq_norm]
      refine (hC z ⟨hsub hz.1, hz.2⟩ w ⟨hsub hw.1, hw.2⟩).trans_lt ?_
      have h5 := h4 (y := η / 2) (by rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
                                     linarith)
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)) hC0) h5
      have h6 : ‖z‖ < s := by simpa using hz.1
      have h7 : ‖w‖ < s := by simpa using hw.1
      have h8 := norm_sub_le z w
      have h9 : s ≤ η / 2 := min_le_left _ _
      linarith
    obtain ⟨q, hq⟩ := CompleteSpace.complete hcau
    have hq' : Tendsto U (𝓝[≠] 0) (𝓝 q) := hq
    refine ⟨q, hKc.isClosed.mem_of_tendsto hq' ?_, hq', ?_⟩
    · filter_upwards [hpb] with z hz
      exact hU.mem z ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
    · rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 by rfl, contDiffAt_zero]
      refine ⟨ball 0 r, ball_mem_nhds _ hr, fun z hz => ContinuousAt.continuousWithinAt ?_⟩
      by_cases hz0 : z = 0
      · subst hz0; exact continuousAt_update_same.2 hq'
      · have h1 : ContinuousAt U z := (hU.smooth.contDiffAt
          ((isOpen_puncturedBall r).mem_nhds ⟨hz, hz0⟩)).continuousAt
        exact (continuousAt_update_of_ne hz0).2 h1
  | succ n ih =>
    intro F _ _ _ J₀ hJ H Ω K hΩ hH hKc hK r hr U hU
    obtain ⟨C, hC0, hC⟩ := exists_gradient_bound_punctured hJ hΩ hH hKc hK (half_lt_self hr) hU
    have hsub : ball (0 : ℂ) (r / 2) \ {0} ⊆ ball 0 r \ {0} := fun z hz =>
      ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
    have hU' : IsDbarSolution J₀ H K (ball 0 (r / 2) \ {0}) U :=
      hU.mono hsub fun w hw => hU.mem w (hsub hw)
    obtain ⟨⟨q, L⟩, hqK, hqt, hqs⟩ := ih (prolongJ_sq hJ) (hΩ.prod isOpen_univ)
      (contDiffOn_prolongH hΩ hH) (hKc.prod (isCompact_closedBall (0 : ℂ →L[ℝ] F) C))
      (prod_mono hK (subset_univ _)) (half_pos hr)
      (hU'.prolong hΩ hH hK (isOpen_puncturedBall _) hC)
    have hq1 : Tendsto U (𝓝[≠] 0) (𝓝 q) := (continuous_fst.tendsto _).comp hqt
    have hq2 : Tendsto (fderiv ℝ U) (𝓝[≠] 0) (𝓝 L) := (continuous_snd.tendsto _).comp hqt
    refine ⟨q, hqK.1, hq1, ?_⟩
    have hne : ∀ z : ℂ, z ≠ 0 → Function.update U 0 q =ᶠ[𝓝 z] U := fun z hz => by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
      exact Function.update_of_ne hw _ _
    have hUd : ∀ z ∈ ball (0 : ℂ) r \ {0}, DifferentiableAt ℝ U z := fun z hz =>
      (hU.smooth.contDiffAt ((isOpen_puncturedBall r).mem_nhds hz)).differentiableAt (by simp)
    have h0 : HasFDerivAt (Function.update U 0 q) L 0 := by
      refine hasFDerivAt_zero_of_tendsto hr (continuousAt_update_same.2 hq1)
        (fun z hz => (hUd z hz).congr_of_eventuallyEq (hne z hz.2)) (hq2.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact ((hne z hz).fderiv_eq).symm
    have hsnd : ContDiffAt ℝ n (Function.update (fderiv ℝ U) 0 L) 0 := by
      have h1 := contDiffAt_snd.comp (0 : ℂ) hqs
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      by_cases hz : z = 0
      · subst hz; simp
      · simp [Function.update_of_ne hz]
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 by push_cast; rfl,
      contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨Function.update (fderiv ℝ U) 0 L, ⟨ball 0 r, ball_mem_nhds _ hr, fun z hz => ?_⟩, hsnd⟩
    by_cases hz0 : z = 0
    · subst hz0; simpa using h0
    · rw [Function.update_of_ne hz0]
      exact (hUd z ⟨hz, hz0⟩).hasFDerivAt.congr_of_eventuallyEq (hne z hz0)

/-- **Removal of a point**: a solution of `∂̄U = H(U)` on a punctured disc, with values in a
compact set, extends to a smooth function on the disc. -/
theorem exists_smooth_extension {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {H : F → F}
    {Ω K : Set F} (hΩ : IsOpen Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hKc : IsCompact K) (hK : K ⊆ Ω)
    {r : ℝ} (hr : 0 < r) {U : ℂ → F} (hU : IsDbarSolution J₀ H K (ball 0 r \ {0}) U) :
    ∃ q ∈ K, Tendsto U (𝓝[≠] 0) (𝓝 q) ∧
      ContDiffOn ℝ ∞ (Function.update U 0 q) (ball 0 r) := by
  obtain ⟨q, hqK, hq, -⟩ := exists_extension_contDiffAt 0 hJ hΩ hH hKc hK hr hU
  refine ⟨q, hqK, hq, fun z hz => ContDiffAt.contDiffWithinAt ?_⟩
  by_cases hz0 : z = 0
  · subst hz0
    rw [contDiffAt_infty]
    intro n
    obtain ⟨q', -, hq', h⟩ := exists_extension_contDiffAt n hJ hΩ hH hKc hK hr hU
    rwa [tendsto_nhds_unique hq hq']
  · refine (hU.smooth.contDiffAt ((isOpen_puncturedBall r).mem_nhds
      ⟨hz, hz0⟩)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hz0] with w hw
    exact Function.update_of_ne hw _ _

end Punctured

end GWMemoir.General
