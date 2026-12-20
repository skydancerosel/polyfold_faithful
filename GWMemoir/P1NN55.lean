import GWMemoir.P1NN54

/-!
# Two ghost-bubble charts of one stratum: the coefficients of the neck maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 and
Appendix 5.1, (5.4), for the transition between the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The domain map `T(ζ) = (L + (1 − L)ζ)/((K + L) + (1 − L − K)ζ)` of `GWMemoir.P1NN50`, with
`L = cℓ`, reads

  `T(ζ) = Q₊ (ζ + κ₁ c)/(1 + κ₂ ζ)`,   `c'/T(c/om) = Q₋ (om + κ₂ c)/(1 + κ₁ om)`,

with `κ₁ = ℓ/(1 − L)`, `κ₂ = (1 − L − K)/(K + L)`, `Q₊ = (1 − L)/(K + L)`,
`Q₋ = Λ̃(K + L)/(1 − L)` (`p1ncLfK1`, `p1ncLfK2`, `p1ncLfQp`, `p1ncLfQm`, functions of
`x = (c, z)`), so `Q₊ Q₋ = Λ̃`.  The neck maps are `w ↦ w + d₊ + …` with `e^{−2π d₊} = Q₊`,
`e^{2π d₋} = Q₋` (`p1ncLfSp`, `p1ncLfSm`).  All are complex-analytic near `(0, z₀)`; at `c = 0`:
`κ₁ = 0`, `κ₂ = λ − 1`, `Q₊ = λ`, `Q₋ = 1`, `d₋ = 0`.

To get functions on all of `ℂ²` they are multiplied by a bump `p1ncLfBu` around `(0, z₀)`
(`p1ncLfGl`).

## Main results

* `p1nc_lf_K_zero`, **`p1nc_lf_K_analyticAt`**, **`p1nc_lf_K_ball`**.
* `p1nc_lf_QpQm`, **`p1nc_lf_mob_T`** (`Q₊(ζ + κ₁c)/(1 + κ₂ζ) = T(ζ)`), **`p1nc_lf_mob_ghost`**,
  `p1nc_lf_exp_Sp`, `p1nc_lf_exp_Sm`.
* `p1nc_lf_contDiff_Gl`, `p1nc_lf_Gl_eq`, `p1nc_lf_Gl_bound`, `p1nc_lf_Gl_compact`.
* `p1nc_lf_bdd_of_isCompact`: smooth functions have bounded derivatives on compact sets.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. The coefficients -/

section Coef

/-- `κ₁ = ℓ/(1 − L)`. -/
def p1ncLfK1 (x : ℂ × ℂ) : ℂ := p1ncLfEl x.1 x.2 / (1 - x.1 * p1ncLfEl x.1 x.2)

/-- `κ₂ = (1 − L − K)/(K + L)`. -/
def p1ncLfK2 (x : ℂ × ℂ) : ℂ :=
  (1 - x.1 * p1ncLfEl x.1 x.2 - p1ncLfKk x.1 x.2) / (p1ncLfKk x.1 x.2 + x.1 * p1ncLfEl x.1 x.2)

/-- `Q₊ = (1 − L)/(K + L)`. -/
def p1ncLfQp (x : ℂ × ℂ) : ℂ :=
  (1 - x.1 * p1ncLfEl x.1 x.2) / (p1ncLfKk x.1 x.2 + x.1 * p1ncLfEl x.1 x.2)

/-- `Q₋ = Λ̃(K + L)/(1 − L)`. -/
def p1ncLfQm (x : ℂ × ℂ) : ℂ :=
  p1ncLfCt x.1 x.2 * (p1ncLfKk x.1 x.2 + x.1 * p1ncLfEl x.1 x.2) / (1 - x.1 * p1ncLfEl x.1 x.2)

/-- `d₊ = −Log Q₊/2π`. -/
def p1ncLfSp (x : ℂ × ℂ) : ℂ := -Complex.log (p1ncLfQp x) / (2 * Real.pi)

/-- `d₋ = Log Q₋/2π`. -/
def p1ncLfSm (x : ℂ × ℂ) : ℂ := Complex.log (p1ncLfQm x) / (2 * Real.pi)

variable {z₀ : ℂ}

/-- **The coefficients at `c = 0`.** -/
theorem p1nc_lf_K_zero {z : ℂ} (hD : p1ncLfDen 0 z ≠ 0) (hl : p1ncLfLam 0 z ≠ 0) :
    p1ncLfK1 (0, z) = 0 ∧ p1ncLfK2 (0, z) = p1ncLfLam 0 z - 1 ∧
      p1ncLfQp (0, z) = p1ncLfLam 0 z ∧ p1ncLfQm (0, z) = 1 ∧ p1ncLfSm (0, z) = 0 := by
  obtain ⟨hCt, -, hK, hEl⟩ := p1nc_lf_coef_zero hD hl
  have hQm : p1ncLfQm (0, z) = 1 := by
    simp only [p1ncLfQm, hCt, hK, hEl, zero_mul, add_zero, sub_zero, div_one]
    exact mul_inv_cancel₀ hl
  refine ⟨by simp [p1ncLfK1, hEl], ?_, ?_, hQm, ?_⟩
  · simp only [p1ncLfK2, hK, hEl, zero_mul, add_zero, sub_zero]
    field_simp
  · simp only [p1ncLfQp, hK, hEl, zero_mul, add_zero, sub_zero, one_div, inv_inv]
  · rw [p1ncLfSm, hQm, Complex.log_one, zero_div]

/-- **The coefficients are analytic at `(0, z₀)`**, for `z₀ ≠ 0`, `λ(0, z₀) ≠ 0` in the slit
plane and `1 + (λ(0, z₀) − 1)i ≠ 0`. -/
theorem p1nc_lf_K_analyticAt (hz0 : z₀ ≠ 0) (hD : p1ncLfDen 0 z₀ ≠ 0)
    (hl : p1ncLfLam 0 z₀ ≠ 0) (hslit : p1ncLfLam 0 z₀ ∈ Complex.slitPlane) :
    AnalyticAt ℂ p1ncLfK1 (0, z₀) ∧ AnalyticAt ℂ p1ncLfK2 (0, z₀) ∧
      AnalyticAt ℂ p1ncLfSp (0, z₀) ∧ AnalyticAt ℂ p1ncLfSm (0, z₀) ∧
      AnalyticAt ℂ (fun x : ℂ × ℂ => p1ncLfCt x.1 x.2) (0, z₀) ∧
      AnalyticAt ℂ (fun x : ℂ × ℂ => 1 - x.1 * p1ncLfEl x.1 x.2) (0, z₀) ∧
      AnalyticAt ℂ (fun x : ℂ × ℂ => p1ncLfKk x.1 x.2 + x.1 * p1ncLfEl x.1 x.2) (0, z₀) := by
  obtain ⟨-, hCt, -, hK, hEl⟩ := p1nc_lf_coef_analyticAt (E := ℂ × ℂ) (x := ((0 : ℂ), z₀))
    analyticAt_fst analyticAt_snd rfl hz0 hD hl
  obtain ⟨hCt0, -, hK0, hEl0⟩ := p1nc_lf_coef_zero hD hl
  obtain ⟨-, -, hQp0, hQm0, -⟩ := p1nc_lf_K_zero hD hl
  have hc : AnalyticAt ℂ (fun x : ℂ × ℂ => x.1) (0, z₀) := analyticAt_fst
  have h1 : AnalyticAt ℂ (fun x : ℂ × ℂ => 1 - x.1 * p1ncLfEl x.1 x.2) (0, z₀) :=
    analyticAt_const.sub (hc.mul hEl)
  have h1' : (1 : ℂ) - (0, z₀).1 * p1ncLfEl (0, z₀).1 (0, z₀).2 ≠ 0 := by simp
  have h2 : AnalyticAt ℂ (fun x : ℂ × ℂ => p1ncLfKk x.1 x.2 + x.1 * p1ncLfEl x.1 x.2) (0, z₀) :=
    hK.add (hc.mul hEl)
  have h2' : p1ncLfKk (0, z₀).1 (0, z₀).2 + (0, z₀).1 * p1ncLfEl (0, z₀).1 (0, z₀).2 ≠ 0 := by
    simp only [zero_mul, add_zero]; rw [hK0]; exact inv_ne_zero hl
  have hQp : AnalyticAt ℂ p1ncLfQp (0, z₀) := h1.div h2 h2'
  have hQm : AnalyticAt ℂ p1ncLfQm (0, z₀) := (hCt.mul h2).div h1 h1'
  refine ⟨hEl.div h1 h1', ((h1.sub hK).div h2 h2'), ?_, ?_, hCt, h1, h2⟩
  · exact ((hQp.clog (by rw [hQp0]; exact hslit)).neg).div analyticAt_const p1nc_lf_two_pi_ne
  · exact (hQm.clog (by rw [hQm0]; exact Complex.one_mem_slitPlane)).div analyticAt_const
      p1nc_lf_two_pi_ne

/-- **A ball around `(0, z₀)` on which the coefficients are analytic**, the denominators do not
vanish and `|Λ̃ − λ(0, z₀)| < |λ(0, z₀)|/2`. -/
theorem p1nc_lf_K_ball (hz0 : z₀ ≠ 0) (hD : p1ncLfDen 0 z₀ ≠ 0)
    (hl : p1ncLfLam 0 z₀ ≠ 0) (hslit : p1ncLfLam 0 z₀ ∈ Complex.slitPlane) :
    ∃ r > 0, ∀ x : ℂ × ℂ, dist x (0, z₀) < r →
      AnalyticAt ℂ p1ncLfK1 x ∧ AnalyticAt ℂ p1ncLfK2 x ∧ AnalyticAt ℂ p1ncLfSp x ∧
      AnalyticAt ℂ p1ncLfSm x ∧ 1 - x.1 * p1ncLfEl x.1 x.2 ≠ 0 ∧
      p1ncLfKk x.1 x.2 + x.1 * p1ncLfEl x.1 x.2 ≠ 0 ∧ p1ncLfQp x ≠ 0 ∧ p1ncLfQm x ≠ 0 ∧
      ‖p1ncLfCt x.1 x.2 - p1ncLfLam 0 z₀‖ < ‖p1ncLfLam 0 z₀‖ / 2 := by
  obtain ⟨h1, h2, h3, h4, hCt, hN, hDn⟩ := p1nc_lf_K_analyticAt hz0 hD hl hslit
  obtain ⟨hCt0, -, hK0, hEl0⟩ := p1nc_lf_coef_zero hD hl
  obtain ⟨-, -, hQp0, hQm0, -⟩ := p1nc_lf_K_zero hD hl
  have hl0 : 0 < ‖p1ncLfLam 0 z₀‖ := norm_pos_iff.2 hl
  have hDn0 : p1ncLfKk ((0 : ℂ), z₀).1 ((0 : ℂ), z₀).2 +
      ((0 : ℂ), z₀).1 * p1ncLfEl ((0 : ℂ), z₀).1 ((0 : ℂ), z₀).2 ≠ 0 := by
    simp only [zero_mul, add_zero]; rw [hK0]; exact inv_ne_zero hl
  have eN : ∀ᶠ x in 𝓝 ((0 : ℂ), z₀), 1 - x.1 * p1ncLfEl x.1 x.2 ≠ 0 :=
    hN.continuousAt.eventually_ne (by simp)
  have eD : ∀ᶠ x in 𝓝 ((0 : ℂ), z₀), p1ncLfKk x.1 x.2 + x.1 * p1ncLfEl x.1 x.2 ≠ 0 :=
    hDn.continuousAt.eventually_ne hDn0
  have hQpc : ContinuousAt p1ncLfQp ((0 : ℂ), z₀) :=
    hN.continuousAt.div hDn.continuousAt hDn0
  have hQmc : ContinuousAt p1ncLfQm ((0 : ℂ), z₀) :=
    ((hCt.continuousAt.mul hDn.continuousAt).div hN.continuousAt (by simp))
  have eQp : ∀ᶠ x in 𝓝 ((0 : ℂ), z₀), p1ncLfQp x ≠ 0 :=
    hQpc.eventually_ne (by rw [hQp0]; exact hl)
  have eQm : ∀ᶠ x in 𝓝 ((0 : ℂ), z₀), p1ncLfQm x ≠ 0 :=
    hQmc.eventually_ne (by rw [hQm0]; exact one_ne_zero)
  have eCt : ∀ᶠ x in 𝓝 ((0 : ℂ), z₀), ‖p1ncLfCt x.1 x.2 - p1ncLfLam 0 z₀‖ <
      ‖p1ncLfLam 0 z₀‖ / 2 := by
    have := hCt.continuousAt.eventually (Metric.ball_mem_nhds (p1ncLfCt 0 z₀) (half_pos hl0))
    filter_upwards [this] with x hx
    rw [dist_eq_norm, hCt0] at hx
    exact hx
  have hall := h1.eventually_analyticAt.and (h2.eventually_analyticAt.and
    (h3.eventually_analyticAt.and (h4.eventually_analyticAt.and (eN.and (eD.and
      (eQp.and (eQm.and eCt)))))))
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 hall
  exact ⟨r, hr, fun x hx => hb hx⟩

/-- **`Q₊ Q₋ = Λ̃`.** -/
lemma p1nc_lf_QpQm {x : ℂ × ℂ} (hN : 1 - x.1 * p1ncLfEl x.1 x.2 ≠ 0)
    (hDn : p1ncLfKk x.1 x.2 + x.1 * p1ncLfEl x.1 x.2 ≠ 0) :
    p1ncLfQp x * p1ncLfQm x = p1ncLfCt x.1 x.2 := by
  unfold p1ncLfQp p1ncLfQm
  field_simp

/-- **The main side of `T` in the normalised form**: `Q₊(ζ + κ₁c)/(1 + κ₂ζ) = T(ζ)`. -/
theorem p1nc_lf_mob_T {x : ℂ × ℂ} (hN : 1 - x.1 * p1ncLfEl x.1 x.2 ≠ 0)
    (hDn : p1ncLfKk x.1 x.2 + x.1 * p1ncLfEl x.1 x.2 ≠ 0) (ζ : ℂ) :
    p1ncLfQp x * ((ζ + p1ncLfK1 x * x.1) / (1 + p1ncLfK2 x * ζ)) =
      p1ncLfT x.1 (p1ncLfCp x.1 x.2) (p1ncLfLam x.1 x.2) ζ := by
  unfold p1ncLfT p1ncLfTN p1ncLfTD
  rw [p1nc_lf_L_eq, ← p1ncLfKk]
  unfold p1ncLfQp p1ncLfK1 p1ncLfK2
  set K := p1ncLfKk x.1 x.2
  set l := p1ncLfEl x.1 x.2
  set c := x.1
  have hN' : 1 - l * c ≠ 0 := by rw [mul_comm]; exact hN
  have e1 : 1 + (1 - c * l - K) / (K + c * l) * ζ = ((c * l + K) + (1 - c * l - K) * ζ) /
      (K + c * l) := by field_simp; ring
  have e2 : ζ + l / (1 - c * l) * c = (c * l + (1 - c * l) * ζ) / (1 - c * l) := by
    rw [eq_div_iff hN, add_mul, show l / (1 - c * l) * c * (1 - c * l) = l * c by
      field_simp]
    ring
  rw [e1, e2]
  by_cases hT : (c * l + K) + (1 - c * l - K) * ζ = 0
  · rw [hT]; simp
  field_simp

/-- **The ghost side of `T` in the normalised form**:
`Q₋(om + κ₂c)/(1 + κ₁om) = Λ̃((K + L)om + (1 − L − K)c)/((1 − L) + ℓ om)`, which is
`c'/T(c/om)` for `c, om ≠ 0` (`p1nc_lf_T_ghost`). -/
theorem p1nc_lf_mob_ghost {x : ℂ × ℂ} (hN : 1 - x.1 * p1ncLfEl x.1 x.2 ≠ 0)
    (hDn : p1ncLfKk x.1 x.2 + x.1 * p1ncLfEl x.1 x.2 ≠ 0) (om : ℂ) :
    p1ncLfQm x * ((om + p1ncLfK2 x * x.1) / (1 + p1ncLfK1 x * om)) =
      p1ncLfCt x.1 x.2 * ((p1ncLfKk x.1 x.2 + x.1 * p1ncLfEl x.1 x.2) * om +
        (1 - x.1 * p1ncLfEl x.1 x.2 - p1ncLfKk x.1 x.2) * x.1) /
      ((1 - x.1 * p1ncLfEl x.1 x.2) + p1ncLfEl x.1 x.2 * om) := by
  unfold p1ncLfQm p1ncLfK1 p1ncLfK2
  set K := p1ncLfKk x.1 x.2
  set l := p1ncLfEl x.1 x.2
  set Λ := p1ncLfCt x.1 x.2
  set c := x.1
  have hN' : 1 - l * c ≠ 0 := by rw [mul_comm]; exact hN
  have e1 : 1 + l / (1 - c * l) * om = ((1 - c * l) + l * om) / (1 - c * l) := by
    field_simp
  have e2 : om + (1 - c * l - K) / (K + c * l) * c = ((K + c * l) * om + (1 - c * l - K) * c) /
      (K + c * l) := by field_simp
  rw [e1, e2]
  by_cases hT : (1 - c * l) + l * om = 0
  · rw [hT]; simp
  field_simp

/-- `e^{−2π d₊} = Q₊`. -/
lemma p1nc_lf_exp_Sp {x : ℂ × ℂ} (h : p1ncLfQp x ≠ 0) :
    Complex.exp (-2 * Real.pi * p1ncLfSp x) = p1ncLfQp x := by
  have hpi := p1nc_lf_two_pi_ne
  rw [p1ncLfSp, show -2 * (Real.pi : ℂ) * (-Complex.log (p1ncLfQp x) / (2 * Real.pi)) =
    Complex.log (p1ncLfQp x) by field_simp, Complex.exp_log h]

/-- `e^{2π d₋} = Q₋`. -/
lemma p1nc_lf_exp_Sm {x : ℂ × ℂ} (h : p1ncLfQm x ≠ 0) :
    Complex.exp (2 * Real.pi * p1ncLfSm x) = p1ncLfQm x := by
  have hpi := p1nc_lf_two_pi_ne
  rw [p1ncLfSm, show 2 * (Real.pi : ℂ) * (Complex.log (p1ncLfQm x) / (2 * Real.pi)) =
    Complex.log (p1ncLfQm x) by field_simp, Complex.exp_log h]

end Coef

/-! ## 2. The bump around `(0, z₀)` -/

section Bump

/-- The bump `β(x) = ψ(2 − 4(|x₁|² + |x₂ − z₀|²)/r²)`: `1` for `|x₁|, |x₂ − z₀| ≤ r/4`, `0` for
`|x₁|² + |x₂ − z₀|² ≥ r²/2`. -/
def p1ncLfBu (z₀ : ℂ) (r : ℝ) (x : ℂ × ℂ) : ℝ :=
  Real.smoothTransition (2 - 4 * (‖x.1‖ ^ 2 + ‖x.2 - z₀‖ ^ 2) / r ^ 2)

/-- The function `f` cut off by the bump. -/
def p1ncLfGl (z₀ : ℂ) (r : ℝ) (f : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ := (p1ncLfBu z₀ r x : ℂ) * f x

variable {z₀ : ℂ} {r : ℝ}

lemma p1nc_lf_contDiff_Bu (z₀ : ℂ) (r : ℝ) : ContDiff ℝ ∞ (p1ncLfBu z₀ r) := by
  have h1 : ContDiff ℝ ∞ (fun x : ℂ × ℂ => ‖x.1‖ ^ 2) := (contDiff_norm_sq ℝ).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun x : ℂ × ℂ => ‖x.2 - z₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul (h1.add h2)).div_const _))

lemma p1nc_lf_Bu_zero (hr : 0 < r) {x : ℂ × ℂ} (hx : r ≤ dist x (0, z₀)) : p1ncLfBu z₀ r x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [Prod.dist_eq, dist_zero_right, dist_eq_norm] at hx
  have hr2 : 0 < r ^ 2 := by positivity
  have hs : r ^ 2 ≤ ‖x.1‖ ^ 2 + ‖x.2 - z₀‖ ^ 2 := by
    rcases le_max_iff.1 hx with h | h
    · nlinarith [norm_nonneg x.1, sq_nonneg ‖x.2 - z₀‖]
    · nlinarith [norm_nonneg (x.2 - z₀), sq_nonneg ‖x.1‖]
  rw [sub_nonpos, le_div_iff₀ hr2]
  nlinarith

lemma p1nc_lf_Bu_one {x : ℂ × ℂ} (hr : 0 < r) (h1 : ‖x.1‖ ≤ r / 4) (h2 : ‖x.2 - z₀‖ ≤ r / 4) :
    p1ncLfBu z₀ r x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hr2 : 0 < r ^ 2 := by positivity
  have hs : ‖x.1‖ ^ 2 + ‖x.2 - z₀‖ ^ 2 ≤ r ^ 2 / 8 := by
    have a1 : ‖x.1‖ ^ 2 ≤ (r / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have a2 : ‖x.2 - z₀‖ ^ 2 ≤ (r / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith
  rw [le_sub_comm, div_le_iff₀ hr2]
  nlinarith

/-- **The cut-off function is smooth on `ℂ²`** when `f` is smooth on the ball of radius `r`. -/
theorem p1nc_lf_contDiff_Gl (hr : 0 < r) {f : ℂ × ℂ → ℂ}
    (hf : ∀ x, dist x (0, z₀) < r → ContDiffAt ℝ ∞ f x) : ContDiff ℝ ∞ (p1ncLfGl z₀ r f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hB : ContDiff ℝ ∞ (fun x => (p1ncLfBu z₀ r x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (p1nc_lf_contDiff_Bu z₀ r)
  by_cases hx : dist x (0, z₀) < r
  · exact hB.contDiffAt.mul (hf x hx)
  · push_neg at hx
    -- near `x` the bump vanishes
    have hev : ∀ᶠ y in 𝓝 x, p1ncLfGl z₀ r f y = 0 := by
      have hopen : IsOpen {y : ℂ × ℂ | r ^ 2 / 2 < ‖y.1‖ ^ 2 + ‖y.2 - z₀‖ ^ 2} :=
        isOpen_lt continuous_const (((continuous_norm.comp continuous_fst).pow 2).add
          ((continuous_norm.comp (continuous_snd.sub continuous_const)).pow 2))
      have hmem : x ∈ {y : ℂ × ℂ | r ^ 2 / 2 < ‖y.1‖ ^ 2 + ‖y.2 - z₀‖ ^ 2} := by
        rw [Prod.dist_eq, dist_zero_right, dist_eq_norm] at hx
        have hr2 : 0 < r ^ 2 := by positivity
        show r ^ 2 / 2 < ‖x.1‖ ^ 2 + ‖x.2 - z₀‖ ^ 2
        rcases le_max_iff.1 hx with h | h
        · nlinarith [norm_nonneg x.1, sq_nonneg ‖x.2 - z₀‖]
        · nlinarith [norm_nonneg (x.2 - z₀), sq_nonneg ‖x.1‖]
      filter_upwards [hopen.mem_nhds hmem] with y hy
      have hy' : r ^ 2 / 2 < ‖y.1‖ ^ 2 + ‖y.2 - z₀‖ ^ 2 := hy
      have h0 : p1ncLfBu z₀ r y = 0 := by
        apply Real.smoothTransition.zero_of_nonpos
        have hr2 : 0 < r ^ 2 := by positivity
        rw [sub_nonpos, le_div_iff₀ hr2]
        nlinarith
      simp [p1ncLfGl, h0]
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma p1nc_lf_Gl_eq {f : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (hr : 0 < r) (h1 : ‖x.1‖ ≤ r / 4)
    (h2 : ‖x.2 - z₀‖ ≤ r / 4) : p1ncLfGl z₀ r f x = f x := by
  rw [p1ncLfGl, p1nc_lf_Bu_one hr h1 h2]; simp

lemma p1nc_lf_Gl_compact (hr : 0 < r) (f : ℂ × ℂ → ℂ) : HasCompactSupport (p1ncLfGl z₀ r f) :=
  HasCompactSupport.intro (isCompact_closedBall ((0 : ℂ), z₀) r) fun x hx => by
    have : r ≤ dist x (0, z₀) := by
      rw [mem_closedBall, not_le] at hx; exact hx.le
    simp [p1ncLfGl, p1nc_lf_Bu_zero hr this]

/-- **The cut-off function is bounded.** -/
lemma p1nc_lf_Gl_bound (hr : 0 < r) {f : ℂ × ℂ → ℂ}
    (hf : ∀ x, dist x (0, z₀) < r → ContDiffAt ℝ ∞ f x) :
    ∃ M, 0 ≤ M ∧ ∀ x, ‖p1ncLfGl z₀ r f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (p1nc_lf_contDiff_Gl hr hf).continuous.norm.bddAbove_range_of_hasCompactSupport
    (p1nc_lf_Gl_compact hr f).norm
  exact ⟨max M 0, le_max_right _ _, fun x => (hM ⟨x, rfl⟩).trans (le_max_left _ _)⟩

end Bump

/-! ## 3. Bounded derivatives on compact sets -/

section Cpt

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Smooth functions have bounded derivatives on compact sets.** -/
lemma p1nc_lf_bdd_of_isCompact {f : X → F} (hf : ContDiff ℝ ∞ f) {S K : Set X}
    (hK : IsCompact K) (hS : S ⊆ K) : p1ncLfBdd S f := by
  refine ⟨hf, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (p1nc_lf_le_inf k)).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x (hS hx)).trans (le_max_left _ _)⟩

end Cpt

end GWMemoir
