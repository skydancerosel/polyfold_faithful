import GWMemoir.P1UnA3
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex

/-!
# Injective holomorphic functions near the identity

Classical statements on injective holomorphic functions, used for the coordinates on long necks; compare Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Section 4.

* **`exists_injective_bound`**: there is a constant `C` with `|g(z) - z| ≤ C |z|²` for `|z| < 1/C` and all injective holomorphic `g` on the unit disc with `g(0) = 0`, `g'(0) = 1`. The proof compares lengths and areas: the image of `g` has finite area for the metric of the sphere, so there is a
  circle whose image is short; by the maximum principle for `z / g(z)` this image does not lie outside the disc of radius `2`, so `g` is bounded inside.
* **`exists_injective_exterior_bound`**: there is a constant `C` with `|F(z) - z| ≤ C ε` for `|z| > C ε` and all injective holomorphic `F` without zeros on `{|z| > ε}` with `F(z) - z` bounded near infinity.
* **`tendstoUniformlyOn_of_injOn`**: for `ε_i → 0` such functions converge to the identity.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory Asymptotics
open scoped Real ENNReal

noncomputable section

namespace SFT

/-! ## 1. The area for the metric of the sphere -/

/-- The density `(1 + |v|²)⁻²`. -/
def sphDens (v : ℂ) : ℝ := (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2)

theorem sphDens_eq (v : ℂ) : sphDens v = 1 / (1 + ‖v‖ ^ 2) ^ 2 := by
  have h : (0 : ℝ) ≤ 1 + ‖v‖ ^ 2 := by positivity
  rw [sphDens, show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h, Real.rpow_natCast, one_div]

/-- The area of the sphere is finite. -/
theorem lintegral_sphDens_lt_top : ∫⁻ v : ℂ, ENNReal.ofReal (sphDens v) < ⊤ := by
  have h : Integrable (fun v : ℂ => sphDens v) := integrable_rpow_neg_one_add_norm_sq (by rw [Complex.finrank_real_complex]; norm_num)
  exact h.lintegral_lt_top

/-- The determinant of a complex multiplication. -/
theorem det_smul_one (c : ℂ) : (c • (1 : ℂ →L[ℝ] ℂ)).det = ‖c‖ ^ 2 := by
  have h : ((c • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ c := by ext; simp
  rw [ContinuousLinearMap.det, h, ← Complex.normSq_eq_norm_sq, ← Algebra.norm_complex_apply]
  rfl

/-- The area of the image of an injective holomorphic map is at most the area of the sphere. -/
theorem lintegral_deriv_le {G G' : ℂ → ℂ} {S : Set ℂ} (hS : MeasurableSet S) (hd : ∀ ζ ∈ S, HasDerivAt G (G' ζ) ζ) (hi : InjOn G S) :
    ∫⁻ ζ in S, ENNReal.ofReal (‖G' ζ‖ ^ 2 * sphDens (G ζ)) ≤ ∫⁻ v : ℂ, ENNReal.ofReal (sphDens v) := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS (fun ζ hζ => (hd ζ hζ).complexToReal_fderiv.hasFDerivWithinAt) hi fun v => ENNReal.ofReal (sphDens v)
  refine le_trans (le_of_eq ?_) (h.symm.le.trans (setLIntegral_le_lintegral _ _))
  refine setLIntegral_congr_fun hS fun ζ _ => ?_
  rw [det_smul_one, abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _)]

/-! ## 2. A short circle -/

/-- **A circle with a short image.** For every `η > 0` there is `a < -1` such that for every injective holomorphic `g` on the unit disc there is a circle `|z| = e^s`, `a < s < -1`, whose image has length at most `η` for the metric `|dw| / (1 + |w|²)`. -/
theorem exists_short_circle {η : ℝ} (hη : 0 < η) : ∃ a : ℝ, a < -1 ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → InjOn g (ball 0 1) →
    ∃ s ∈ Ioo a (-1), ∫ t in (-π)..π, ‖deriv g (Complex.exp (s + t * Complex.I)) * Complex.exp (s + t * Complex.I)‖ / (1 + ‖g (Complex.exp (s + t * Complex.I))‖ ^ 2) ≤ η := by
  set A : ℝ := (∫⁻ v : ℂ, ENNReal.ofReal (sphDens v)).toReal + 1 with hA
  have hA0 : 0 < A := by positivity
  have hAlt : ∫⁻ v : ℂ, ENNReal.ofReal (sphDens v) < ENNReal.ofReal A := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt lintegral_sphDens_lt_top.ne]; exact lt_add_one _
  set T : ℝ := 2 * π * A / η ^ 2 with hT
  have hT0 : 0 < T := by positivity
  refine ⟨-1 - T, by linarith, fun g hg hi => ?_⟩
  let S : Set ℂ := Ioo (-1 - T) (-1) ×ℂ Ioo (-π) π
  have hSm : MeasurableSet S := (isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet
  have hnorm : ∀ ζ : ℂ, ζ.re < -1 → Complex.exp ζ ∈ ball (0 : ℂ) 1 := fun ζ h => by
    rw [mem_ball_zero_iff, Complex.norm_exp]; exact (Real.exp_lt_one_iff).2 (by linarith)
  let G' : ℂ → ℂ := fun ζ => deriv g (Complex.exp ζ) * Complex.exp ζ
  have hd : ∀ ζ : ℂ, ζ.re < -1 → HasDerivAt (fun ζ => g (Complex.exp ζ)) (G' ζ) ζ := fun ζ h =>
    ((hg.differentiableAt (isOpen_ball.mem_nhds (hnorm ζ h))).hasDerivAt).comp ζ (Complex.hasDerivAt_exp ζ)
  have hinj : InjOn (fun ζ => g (Complex.exp ζ)) S := fun ζ hζ ζ' hζ' h =>
    Complex.exp_inj_of_neg_pi_lt_of_le_pi hζ.2.1 hζ.2.2.le hζ'.2.1 hζ'.2.2.le (hi (hnorm ζ hζ.1.2) (hnorm ζ' hζ'.1.2) h)
  have harea := (lintegral_deriv_le hSm (fun ζ hζ => hd ζ hζ.1.2) hinj).trans_lt hAlt
  -- continuity
  have hcG : ContinuousOn (fun ζ => g (Complex.exp ζ)) {ζ | ζ.re < -1} := fun ζ hζ => (hd ζ hζ).continuousAt.continuousWithinAt
  have hcG' : ContinuousOn G' {ζ | ζ.re < -1} := by
    refine ((hg.deriv isOpen_ball).continuousOn.comp Complex.continuous_exp.continuousOn fun ζ hζ => hnorm ζ hζ).mul Complex.continuous_exp.continuousOn
  let q : ℂ → ℝ := fun ζ => ‖G' ζ‖ / (1 + ‖g (Complex.exp ζ)‖ ^ 2)
  have hq : ContinuousOn q {ζ | ζ.re < -1} := hcG'.norm.div (continuousOn_const.add (hcG.norm.pow 2)) fun ζ _ => by positivity
  have hq2 : ∀ ζ, ‖G' ζ‖ ^ 2 * sphDens (g (Complex.exp ζ)) = q ζ ^ 2 := fun ζ => by
    simp only [q, sphDens_eq, div_pow]; ring
  simp only [hq2] at harea
  -- the integral over the rectangle
  have hprod : ∫⁻ ζ in S, ENNReal.ofReal (q ζ ^ 2) = ∫⁻ s in Ioo (-1 - T) (-1), ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (q (s + t * Complex.I) ^ 2) := by
    have e1 : S = Complex.measurableEquivRealProd ⁻¹' (Ioo (-1 - T) (-1) ×ˢ Ioo (-π) π) := rfl
    have e2 := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding (fun p : ℝ × ℝ => ENNReal.ofReal (q (p.1 + p.2 * Complex.I) ^ 2)) (Ioo (-1 - T) (-1) ×ˢ Ioo (-π) π)
    have e3 : ∫⁻ ζ in S, ENNReal.ofReal (q ζ ^ 2) = ∫⁻ ζ in Complex.measurableEquivRealProd ⁻¹' (Ioo (-1 - T) (-1) ×ˢ Ioo (-π) π), (fun p : ℝ × ℝ => ENNReal.ofReal (q (p.1 + p.2 * Complex.I) ^ 2)) (Complex.measurableEquivRealProd ζ) := by
      rw [e1]
      refine lintegral_congr fun ζ => ?_
      simp only [Complex.measurableEquivRealProd_apply, Complex.re_add_im]
    rw [e3, e2, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine lintegral_prod _ ?_
    rw [Measure.prod_restrict]
    refine (ENNReal.continuous_ofReal.comp_continuousOn (ContinuousOn.pow (hq.comp (by fun_prop) fun p hp => ?_) 2)).aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    simpa using hp.1.2
  rw [hprod] at harea
  -- a good `s`
  obtain ⟨s, hs, hle⟩ : ∃ s ∈ Ioo (-1 - T) (-1), ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (q (s + t * Complex.I) ^ 2) ≤ ENNReal.ofReal (A / T) := by
    by_contra h
    push Not at h
    have h1 : ∫⁻ _ in Ioo (-1 - T) (-1), ENNReal.ofReal (A / T) ≤ ∫⁻ s in Ioo (-1 - T) (-1), ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (q (s + t * Complex.I) ^ 2) := setLIntegral_mono' measurableSet_Ioo fun s hs => (h s hs).le
    rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity), show A / T * (-1 - (-1 - T)) = A by field_simp; ring] at h1
    exact absurd harea (not_lt.2 h1)
  refine ⟨s, hs, ?_⟩
  have hc : ContinuousOn (fun t : ℝ => q (s + t * Complex.I)) (Icc (-π) π) := hq.comp (by fun_prop) fun t _ => by simpa using hs.2
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have h2 := GWMemoir.p1ua_sq_integral_le hpi hc
  have h3 : ∫ t in (-π)..π, q (s + t * Complex.I) ^ 2 ≤ A / T := by
    rw [intervalIntegral.integral_of_le hpi, integral_Ioc_eq_integral_Ioo, integral_eq_lintegral_of_nonneg_ae (.of_forall fun t => sq_nonneg _) (((hc.pow 2).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  have h4 : (∫ t in (-π)..π, q (s + t * Complex.I)) ^ 2 ≤ η ^ 2 := by
    refine h2.trans ((mul_le_mul_of_nonneg_left h3 (by linarith)).trans (le_of_eq ?_))
    rw [hT]; field_simp; ring
  exact (abs_le_of_sq_le_sq' h4 hη.le).2

/-! ## 3. The bound on a disc -/

/-- **The bound on the image of a circle.** If the image of a circle is short and meets the disc of radius `2`, it lies in the disc of radius `3`. -/
theorem norm_le_of_short {g g' : ℝ → ℂ} {a b : ℝ} (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (hc : ContinuousOn g' (Icc a b)) (h : ∫ t in a..b, ‖g' t‖ / (1 + ‖g t‖ ^ 2) ≤ 1 / 10)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (h0 : ‖g t₀‖ ≤ 2) {t : ℝ} (ht : t ∈ Icc a b) : ‖g t‖ ≤ 3 := by
  have hgc : ContinuousOn g (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  let ψ : ℝ → ℝ := fun t => (1 + ‖g t‖ ^ 2)⁻¹
  let ψ' : ℝ → ℝ := fun t => -(2 * inner ℝ (g t) (g' t)) / (1 + ‖g t‖ ^ 2) ^ 2
  have hpos : ∀ t, 0 < 1 + ‖g t‖ ^ 2 := fun t => by positivity
  have hψ : ∀ t ∈ Icc a b, HasDerivAt ψ (ψ' t) t := fun t ht => ((hd t ht).norm_sq.const_add 1).inv (hpos t).ne'
  have hψc : ContinuousOn ψ' (Icc a b) := ((continuousOn_const.mul (hgc.inner hc)).neg).div ((continuousOn_const.add (hgc.norm.pow 2)).pow 2) fun t _ => (pow_pos (hpos t) 2).ne'
  have hqc : ContinuousOn (fun t => ‖g' t‖ / (1 + ‖g t‖ ^ 2)) (Icc a b) := hc.norm.div (continuousOn_const.add (hgc.norm.pow 2)) fun t _ => (hpos t).ne'
  have hb : ∀ t, ‖ψ' t‖ ≤ ‖g' t‖ / (1 + ‖g t‖ ^ 2) := fun t => by
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_two, abs_of_pos (pow_pos (hpos t) 2), div_le_div_iff₀ (pow_pos (hpos t) 2) (hpos t)]
    have h1 := abs_real_inner_le_norm (g t) (g' t)
    have h2 : 2 * ‖g t‖ ≤ 1 + ‖g t‖ ^ 2 := by nlinarith [sq_nonneg (‖g t‖ - 1)]
    calc 2 * |inner ℝ (g t) (g' t)| * (1 + ‖g t‖ ^ 2) ≤ (2 * ‖g t‖) * ‖g' t‖ * (1 + ‖g t‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (hpos t).le; linarith
      _ ≤ (1 + ‖g t‖ ^ 2) * ‖g' t‖ * (1 + ‖g t‖ ^ 2) := by gcongr
      _ = _ := by ring
  have hab : a ≤ b := ht.1.trans ht.2
  have hsub : uIcc t₀ t ⊆ Icc a b := uIcc_subset_Icc ht₀ ht
  have e1 : ∫ x in t₀..t, ψ' x = ψ t - ψ t₀ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hψ x (hsub hx)) (hψc.mono hsub).intervalIntegrable
  have e2 : |ψ t - ψ t₀| ≤ 1 / 10 := by
    rw [← e1, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    have i1 : IntegrableOn (fun t => ‖g' t‖ / (1 + ‖g t‖ ^ 2)) (Ioc a b) := (hqc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hsub' : uIoc t₀ t ⊆ Ioc a b := fun x hx => by
      rcases le_total t₀ t with h1 | h1
      · rw [uIoc_of_le h1] at hx; exact ⟨ht₀.1.trans_lt hx.1, hx.2.trans ht.2⟩
      · rw [uIoc_of_ge h1] at hx; exact ⟨ht.1.trans_lt hx.1, hx.2.trans ht₀.2⟩
    refine (setIntegral_mono (((hψc.norm.mono hsub).integrableOn_compact isCompact_uIcc).mono_set uIoc_subset_uIcc) (i1.mono_set hsub') hb).trans ?_
    refine (setIntegral_mono_set i1 (.of_forall fun x => by positivity) hsub'.eventuallyLE).trans ?_
    rwa [← intervalIntegral.integral_of_le hab]
  have e3 : 1 / 5 ≤ ψ t₀ := by
    rw [one_div]; exact inv_anti₀ (hpos t₀) (by nlinarith [norm_nonneg (g t₀)])
  have e4 : 1 / 10 ≤ ψ t := by have := (abs_le.1 e2).1; linarith
  have e5 : 1 + ‖g t‖ ^ 2 ≤ 10 := by
    rw [one_div] at e4
    exact (inv_le_inv₀ (by norm_num) (hpos t)).1 e4
  nlinarith [norm_nonneg (g t)]

/-- **A bound for all injective holomorphic functions on the disc** with `g(0) = 0`, `g'(0) = 1`. -/
theorem exists_injective_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → InjOn g (ball 0 1) → g 0 = 0 → deriv g 0 = 1 → ∀ z : ℂ, ‖z‖ < 1 / C → ‖g z - z‖ ≤ C * ‖z‖ ^ 2 := by
  obtain ⟨a, ha, h⟩ := exists_short_circle (η := 1 / 10) (by norm_num)
  have hea : Real.exp a < 1 := (Real.exp_lt_one_iff).2 (by linarith)
  have hea0 := Real.exp_pos a
  refine ⟨4 / Real.exp a ^ 2, ?_, fun g hg hi h0 h1 z hz => ?_⟩
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  obtain ⟨s, hs, hsh⟩ := h g hg hi
  set ρ : ℝ := Real.exp s with hρ
  have hρ0 : 0 < ρ := Real.exp_pos s
  have hρ1 : ρ < 1 := (Real.exp_lt_one_iff).2 (by linarith [hs.2])
  have haρ : Real.exp a ≤ ρ := Real.exp_le_exp.2 hs.1.le
  have hcb : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
  have hcl : closure (ball (0 : ℂ) ρ) = closedBall 0 ρ := closure_ball _ hρ0.ne'
  have hfr : frontier (ball (0 : ℂ) ρ) = sphere 0 ρ := frontier_ball _ hρ0.ne'
  have hgcl : DiffContOnCl ℂ g (ball 0 ρ) := (hg.mono (hcl.trans_subset hcb)).diffContOnCl
  -- the circle
  have hexp : ∀ t : ℝ, Complex.exp (s + t * Complex.I) ∈ ball (0 : ℂ) 1 := fun t => by
    rw [mem_ball_zero_iff, Complex.norm_exp]; simpa [hρ] using hρ1
  have hsph : ∀ w ∈ sphere (0 : ℂ) ρ, ∃ t ∈ Icc (-π) π, Complex.exp (s + t * Complex.I) = w := fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw
    refine ⟨w.arg, ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩, ?_⟩
    rw [Complex.exp_add, ← Complex.ofReal_exp, ← hρ, ← hw, Complex.norm_mul_exp_arg_mul_I]
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => g (Complex.exp (s + t * Complex.I))) (deriv g (Complex.exp (s + t * Complex.I)) * (Complex.exp (s + t * Complex.I) * Complex.I)) t := fun t => by
    have k1 : HasDerivAt (fun t : ℝ => (s : ℂ) + t * Complex.I) Complex.I t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add (s : ℂ)
    exact ((hg.differentiableAt (isOpen_ball.mem_nhds (hexp t))).hasDerivAt).comp t ((Complex.hasDerivAt_exp _).comp t k1)
  have hdc : ContinuousOn (fun t : ℝ => deriv g (Complex.exp (s + t * Complex.I)) * (Complex.exp (s + t * Complex.I) * Complex.I)) (Icc (-π) π) := by
    refine ((hg.deriv isOpen_ball).continuousOn.comp (by fun_prop) fun t _ => hexp t).mul (by fun_prop)
  -- the image meets the disc of radius 2
  have hmeet : ∃ t ∈ Icc (-π) π, ‖g (Complex.exp (s + t * Complex.I))‖ ≤ 2 := by
    by_contra hcon
    push Not at hcon
    let d : ℂ → ℂ := dslope g 0
    have hdd : DifferentiableOn ℂ d (ball 0 1) := (Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 hg
    have hd0 : ∀ w ∈ ball (0 : ℂ) 1, d w ≠ 0 := fun w hw hw0 => by
      rcases eq_or_ne w 0 with rfl | hne
      · rw [show d 0 = deriv g 0 from dslope_same _ _, h1] at hw0; exact one_ne_zero hw0
      · have k := sub_smul_dslope g 0 w
        rw [show dslope g 0 w = 0 from hw0, smul_zero, h0, sub_zero] at k
        exact hne (hi hw (mem_ball_self one_pos) (k.symm.trans h0.symm))
    have hinv : DiffContOnCl ℂ (fun w => (d w)⁻¹) (ball 0 ρ) := ((hdd.inv hd0).mono (hcl.trans_subset hcb)).diffContOnCl
    have k := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv (C := ρ / 2) (fun w hw => ?_) (subset_closure (mem_ball_self hρ0))
    · rw [show d 0 = deriv g 0 from dslope_same _ _, h1, inv_one, norm_one] at k; linarith
    · rw [hfr] at hw
      obtain ⟨t, ht, rfl⟩ := hsph w hw
      set w := Complex.exp (s + t * Complex.I)
      have hw' : ‖w‖ = ρ := mem_sphere_zero_iff_norm.1 hw
      have k2 := sub_smul_dslope g 0 w
      rw [sub_zero, h0, sub_zero, smul_eq_mul] at k2
      have k3 : ρ * ‖d w‖ = ‖g w‖ := by rw [← hw', ← norm_mul]; exact congrArg _ k2
      have k4 : 0 < ‖d w‖ := norm_pos_iff.2 (hd0 w (hexp t))
      rw [norm_inv, inv_le_iff_one_le_mul₀ k4]
      have := hcon t ht
      linarith
  obtain ⟨t₀, ht₀, hle⟩ := hmeet
  have hcirc : ∀ w ∈ frontier (ball (0 : ℂ) ρ), ‖g w‖ ≤ 3 := fun w hw => by
    rw [hfr] at hw
    obtain ⟨t, ht, rfl⟩ := hsph w hw
    refine norm_le_of_short (g := fun t : ℝ => g (Complex.exp (s + t * Complex.I))) (fun t _ => hder t) hdc (le_trans (le_of_eq ?_) hsh) ht₀ hle ht
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [norm_mul, Complex.norm_I, mul_one]
  have hball : ∀ w ∈ closedBall (0 : ℂ) ρ, ‖g w‖ ≤ 3 := fun w hw => Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hgcl hcirc (hcl ▸ hw)
  -- the lemma of Schwarz of second order
  have hzρ : ‖z‖ < ρ := by
    refine hz.trans_le (le_trans ?_ haρ)
    rw [one_div_div, div_le_iff₀ (by norm_num)]; nlinarith
  let f : ℂ → ℂ := fun w => g w - w
  have hf0 : f 0 = 0 := by simp [f, h0]
  have hf : DifferentiableOn ℂ f (ball 0 ρ) := (hg.mono (ball_subset_closedBall.trans hcb)).sub differentiableOn_id
  have hmaps : MapsTo f (ball 0 ρ) (closedBall (f 0) 4) := fun w hw => by
    rw [hf0, mem_closedBall_zero_iff]
    refine (norm_sub_le _ _).trans ?_
    have := hball w (ball_subset_closedBall hw)
    have := mem_ball_zero_iff.1 hw
    linarith
  have hlit : (f · - f 0) =o[𝓝 0] fun w => ‖w - 0‖ ^ 1 := by
    have k : HasDerivAt f (1 - 1) 0 := ((h1 ▸ (hg.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt : HasDerivAt g 1 0)).sub (hasDerivAt_id 0)
    have k2 := k.isLittleO
    simp only [sub_self, smul_zero, sub_zero] at k2 ⊢
    simpa using k2.norm_right
  have k := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hf hmaps hlit (mem_ball_zero_iff.2 hzρ)
  rw [hf0, dist_zero_right, dist_zero_right] at k
  refine k.trans ?_
  rw [div_pow, show (1 + 1 : ℕ) = 2 from rfl, ← mul_div_assoc, div_mul_eq_mul_div]
  gcongr

/-! ## 4. The exterior of a disc -/

/-- The bound on a disc of radius `R`. -/
theorem exists_injective_bound_radius : ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : ℝ) (g : ℂ → ℂ), 0 < R → DifferentiableOn ℂ g (ball 0 R) → InjOn g (ball 0 R) → g 0 = 0 → deriv g 0 = 1 → ∀ z : ℂ, ‖z‖ < R / C → ‖g z - z‖ ≤ C * ‖z‖ ^ 2 / R := by
  obtain ⟨C, hC, h⟩ := exists_injective_bound
  refine ⟨C, hC, fun R g hR hg hi h0 h1 z hz => ?_⟩
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hm : MapsTo (fun w : ℂ => (R : ℂ) * w) (ball 0 1) (ball 0 R) := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    nlinarith
  let g₁ : ℂ → ℂ := fun w => (R : ℂ)⁻¹ * g (R * w)
  have hg₁ : DifferentiableOn ℂ g₁ (ball 0 1) := (hg.comp (by fun_prop) hm).const_mul _
  have hd : deriv g₁ 0 = 1 := by
    have k0 : HasDerivAt g 1 ((R : ℂ) * 0) := by rw [mul_zero]; exact h1 ▸ (hg.differentiableAt (ball_mem_nhds _ hR)).hasDerivAt
    have k := (k0.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul (R : ℂ))).const_mul (R : ℂ)⁻¹
    refine k.deriv.trans ?_
    field_simp
  have k := h g₁ hg₁ (fun w hw w' hw' e => mul_left_cancel₀ hRc (hi (hm hw) (hm hw') (mul_left_cancel₀ (inv_ne_zero hRc) e))) (by simp [g₁, h0]) hd ((R : ℂ)⁻¹ * z) (by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le, inv_mul_lt_iff₀ hR]; rwa [mul_one_div])
  simp only [g₁, mul_inv_cancel_left₀ hRc] at k
  rw [← mul_sub, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR] at k
  refine k.trans (le_of_eq ?_)
  field_simp

/-- **Injective holomorphic functions on the exterior of a small disc are near the identity**: there is a constant `C` such that `|F(z) - z| ≤ C ε` for `|z| > C ε`, if `F` is injective, holomorphic and without zeros on `{|z| > ε}` and `F(z) - z` is bounded near infinity. -/
theorem exists_injective_exterior_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (ε : ℝ) (F : ℂ → ℂ), 0 < ε → DifferentiableOn ℂ F {z | ε < ‖z‖} → InjOn F {z | ε < ‖z‖} → (∀ z, ε < ‖z‖ → F z ≠ 0) →
    (∃ M r : ℝ, ∀ z, r < ‖z‖ → ‖F z - z‖ ≤ M) → ∀ z : ℂ, C * ε < ‖z‖ → ‖F z - z‖ ≤ C * ε := by
  obtain ⟨C, hC, h⟩ := exists_injective_bound_radius
  refine ⟨2 * C, by linarith, fun ε F hε hF hi h0 ⟨M, r, hM⟩ z hz => ?_⟩
  let G : ℂ → ℂ := fun w => if w = 0 then 0 else (F w⁻¹)⁻¹
  have hG0 : G 0 = 0 := if_pos rfl
  have hGw : ∀ w, w ≠ 0 → G w = (F w⁻¹)⁻¹ := fun w hw => if_neg hw
  have hmem : ∀ w ∈ ball (0 : ℂ) ε⁻¹, w ≠ 0 → ε < ‖w⁻¹‖ := fun w hw hne => by
    rw [mem_ball_zero_iff] at hw
    rw [norm_inv]; exact (lt_inv_comm₀ hε (norm_pos_iff.2 hne)).2 hw
  -- the derivative at 0
  have hder : HasDerivAt G 1 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have k1 : Tendsto (fun w : ℂ => w * (F w⁻¹ - w⁻¹)) (𝓝[≠] 0) (𝓝 0) := by
      have k2 : Tendsto (fun w : ℂ => M * ‖w‖) (𝓝[≠] 0) (𝓝 0) := by
        have : Tendsto (fun w : ℂ => M * ‖w‖) (𝓝 0) (𝓝 (M * ‖(0 : ℂ)‖)) := (continuous_const.mul continuous_norm).tendsto 0
        rw [norm_zero, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ k2
      have k3 : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ < (|r| + 1)⁻¹ := (continuous_norm.tendsto (0 : ℂ)).eventually_lt_const (by rw [norm_zero]; positivity)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds k3] with w hw hw'
      have hw0 : (0 : ℝ) < ‖w‖ := norm_pos_iff.2 hw
      have k4 : r < ‖w⁻¹‖ := by
        rw [norm_inv]
        exact (le_abs_self r).trans_lt ((lt_add_one _).trans ((lt_inv_comm₀ (by positivity) hw0).2 hw'))
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _ k4) hw0.le
    have k5 : Tendsto (fun w : ℂ => (1 + w * (F w⁻¹ - w⁻¹))⁻¹) (𝓝[≠] 0) (𝓝 1) := by
      have := (k1.const_add 1).inv₀ (by simp)
      simpa using this
    refine k5.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw : w ≠ 0 := hw
    rw [slope_def_field, hG0, hGw w hw, sub_zero, sub_zero, mul_sub, mul_inv_cancel₀ hw, add_sub_cancel, mul_inv, div_eq_inv_mul]
  have hGd : DifferentiableOn ℂ G (ball 0 ε⁻¹) := fun w hw => by
    rcases eq_or_ne w 0 with rfl | hne
    · exact hder.differentiableAt.differentiableWithinAt
    · have ho : IsOpen {z : ℂ | ε < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have k1 : DifferentiableAt ℂ (fun w => (F w⁻¹)⁻¹) w := ((hF.differentiableAt (ho.mem_nhds (hmem w hw hne))).comp w (differentiableAt_inv hne)).inv (h0 _ (hmem w hw hne))
      refine (k1.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds hne] with v hv using hGw v hv
  have hGn : ∀ w ∈ ball (0 : ℂ) ε⁻¹, w ≠ 0 → G w ≠ 0 := fun w hw hne => by
    rw [hGw w hne]; exact inv_ne_zero (h0 _ (hmem w hw hne))
  have hGi : InjOn G (ball 0 ε⁻¹) := fun w hw w' hw' e => by
    rcases eq_or_ne w 0 with rfl | hne <;> rcases eq_or_ne w' 0 with rfl | hne'
    · rfl
    · exact absurd (e.symm.trans hG0) (hGn w' hw' hne')
    · exact absurd (e.trans hG0) (hGn w hw hne)
    · rw [hGw w hne, hGw w' hne'] at e
      exact inv_injective (hi (hmem w hw hne) (hmem w' hw' hne') (inv_injective e))
  have hz0 : 0 < ‖z‖ := lt_trans (by positivity) hz
  have hzn : z ≠ 0 := norm_pos_iff.1 hz0
  have hzε : ε < ‖z‖ := lt_of_le_of_lt (by nlinarith) hz
  have hCε : 0 < C * ε := by positivity
  have k := h ε⁻¹ G (inv_pos.2 hε) hGd hGi hG0 hder.deriv z⁻¹ (by
    rw [norm_inv, ← one_div, ← one_div, div_div, one_div_lt_one_div hz0 (by positivity)]; nlinarith)
  rw [hGw _ (inv_ne_zero hzn), inv_inv, div_inv_eq_mul, norm_inv] at k
  have hF0 := h0 z hzε
  have hFn : 0 < ‖F z‖ := norm_pos_iff.2 hF0
  have e1 : ‖(F z)⁻¹ - z⁻¹‖ = ‖F z - z‖ / (‖F z‖ * ‖z‖) := by
    rw [inv_sub_inv hF0 hzn, norm_div, norm_mul, norm_sub_rev]
  rw [e1, div_le_iff₀ (by positivity)] at k
  have k' : ‖F z - z‖ * ‖z‖ ≤ C * ε * ‖F z‖ := by
    refine (mul_le_mul_of_nonneg_right k hz0.le).trans (le_of_eq ?_)
    field_simp
  have k2 : ‖F z‖ ≤ ‖F z - z‖ + ‖z‖ := by simpa using norm_add_le (F z - z) z
  have hD := norm_nonneg (F z - z)
  by_contra hcon
  push Not at hcon
  nlinarith [mul_le_mul_of_nonneg_left k2 hCε.le, mul_pos hCε hz0]

/-- **Convergence to the identity**: `F_i → id` uniformly on `{|z| ≥ κ}` for every `κ > 0`, if `F_i` is injective, holomorphic and without zeros on `{|z| > ε_i}`, with `F_i(z) - z` bounded near infinity, and `ε_i → 0`. -/
theorem tendstoUniformlyOn_of_injOn {ι : Type*} {l : Filter ι} {ε : ι → ℝ} {F : ι → ℂ → ℂ} (hε : ∀ᶠ i in l, 0 < ε i) (hε0 : Tendsto ε l (𝓝 0))
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) {z | ε i < ‖z‖} ∧ InjOn (F i) {z | ε i < ‖z‖} ∧ (∀ z, ε i < ‖z‖ → F i z ≠ 0) ∧ ∃ M r : ℝ, ∀ z, r < ‖z‖ → ‖F i z - z‖ ≤ M) {κ : ℝ} (hκ : 0 < κ) :
    TendstoUniformlyOn F id l {z | κ ≤ ‖z‖} := by
  obtain ⟨C, hC, h⟩ := exists_injective_exterior_bound
  have h1 : Tendsto (fun i => C * ε i) l (𝓝 0) := by simpa using hε0.const_mul C
  refine Metric.tendstoUniformlyOn_iff.2 fun η hη => ?_
  filter_upwards [hε, hF, h1.eventually (gt_mem_nhds hκ), h1.eventually (gt_mem_nhds hη)] with i a1 ⟨a2, a3, a4, a5⟩ a6 a7 z hz
  rw [dist_comm, dist_eq_norm]
  exact (h (ε i) (F i) a1 a2 a3 a4 a5 z (a6.trans_le hz)).trans_lt a7

end SFT
