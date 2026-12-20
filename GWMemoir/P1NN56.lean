import GWMemoir.P1NN55

/-!
# Two ghost-bubble charts of one stratum: the neck maps in normal-form shape

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57
(data (2)) and Appendix 5.1, (5.4), for the transition between the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])` (Lemmas 3.14–3.17).

For functions `κ₁, κ₂, d₊ : ℂ × W → ℂ` the main-side neck map is

  `N₊(p, w) = w + d₊(p) + Lg(κ₂(p) E₊(w)) − Lg(κ₁(p) ξ(a, w))`, `ξ(a, w) = c(a) e^{2π(w + 1)}`

(`p1ncLfNp`, `Lg = p1ncLfLg`), and the ghost-side map is
`N₋(p, w) = −N₊'(p, −w)` with `κ₁ ↔ κ₂` and `d₊ = −d₋` (`p1ncLfNm`).  Where the arguments of
`Lg` are at most `1/2`:

  `E₊(N₊(p, w)) = e^{−2π d₊} (E₊(w) + κ₁ c)/(1 + κ₂ E₊(w))` (`p1nc_lf_Np_exp`),

a Möbius transformation of `ζ = E₊(w)`, which is the domain map `T` of the transition for the
coefficients of `GWMemoir.P1NN55` (`p1nc_lf_mob_T`).

## Main results

* `p1nc_lf_contDiff_Np`, `p1nc_lf_Np_per`, **`p1nc_lf_Np_exp`**, **`p1nc_lf_Np_differentiableAt`**
  (holomorphic in `w`), `p1nc_lf_Np_re` (the real part moves by at most `|d₊| + 1/2`).
* `p1nc_lf_Ep_inj`: `E₊(x) = E₊(y)` gives `x ∈ y + iℤ`.
* `p1nc_lf_Ep_neg_sub`, `p1nc_lf_Xv_neg_sub`: the change of coordinates `w' = w − (R + iϑ)`
  between the two ends of the neck, `E₊(−(x − (R(y) + iϑ(y)))) = ξ(y, x)`.
* `p1nc_lf_len_rel`: `c(b) = e^{2πX} c(a)` gives `R(b) = R(a) − Re X`.
* **`p1nc_lf_Np_inj`**, **`p1nc_lf_Np_compat`**: injectivity modulo `iℤ` and the compatibility of
  the two sides, from the Möbius form.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

open Neck (glLength glTwist)

/-! ## 1. The maps -/

section Maps

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `ξ(a, w) = c(a) e^{2π(w + 1)}`. -/
def p1ncLfXv (a w : ℂ) : ℂ := sdnl_cZ a * Complex.exp (2 * Real.pi * (w + 1))

/-- **The main-side neck map** `N₊(p, w) = w + d₊(p) + Lg(κ₂ E₊(w)) − Lg(κ₁ ξ(a, w))`. -/
def p1ncLfNp (k1 k2 dp : ℂ × W → ℂ) (p : ℂ × W) (w : ℂ) : ℂ :=
  w + dp p + p1ncLfLg (k2 p * p1ncLfEp w) - p1ncLfLg (k1 p * p1ncLfXv p.1 w)

/-- **The ghost-side neck map** `N₋(p, w) = w + d₋(p) + Lg(κ₂ ξ(a, −w)) − Lg(κ₁ E₊(−w))`. -/
def p1ncLfNm (k1 k2 dm : ℂ × W → ℂ) (p : ℂ × W) (w : ℂ) : ℂ :=
  -p1ncLfNp k2 k1 (fun q => -dm q) p (-w)

lemma p1nc_lf_Nm_eq (k1 k2 dm : ℂ × W → ℂ) (p : ℂ × W) (w : ℂ) :
    p1ncLfNm k1 k2 dm p w = w + dm p + p1ncLfLg (k2 p * p1ncLfXv p.1 (-w)) -
      p1ncLfLg (k1 p * p1ncLfEp (-w)) := by
  simp only [p1ncLfNm, p1ncLfNp]; ring

lemma p1nc_lf_Xv_eq (a w : ℂ) : p1ncLfXv a w = sdnl_cZ a * (p1ncLfEp w)⁻¹ := by
  rw [p1ncLfXv, p1ncLfEp, ← Complex.exp_neg]; congr 2; ring

lemma p1nc_lf_contDiff_e2pi : ContDiff ℝ ∞ (fun w : ℂ => Complex.exp (2 * Real.pi * (w + 1))) := by
  have h : ContDiff ℂ ∞ (fun w : ℂ => Complex.exp (2 * Real.pi * (w + 1))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul (contDiff_id.add contDiff_const))
  exact h.restrict_scalars ℝ

/-- **`N₊` is smooth in `(p, w)`.** -/
theorem p1nc_lf_contDiff_Np {k1 k2 dp : ℂ × W → ℂ} (h1 : ContDiff ℝ ∞ k1)
    (h2 : ContDiff ℝ ∞ k2) (hd : ContDiff ℝ ∞ dp) :
    ContDiff ℝ ∞ (fun q : (ℂ × W) × ℂ => p1ncLfNp k1 k2 dp q.1 q.2) := by
  have hf1 : ContDiff ℝ ∞ (fun q : (ℂ × W) × ℂ => q.1.1) := contDiff_fst.comp contDiff_fst
  have he : ContDiff ℝ ∞ (fun q : (ℂ × W) × ℂ => Complex.exp (2 * Real.pi * (q.2 + 1))) :=
    p1nc_lf_contDiff_e2pi.comp contDiff_snd
  have hX : ContDiff ℝ ∞ (fun q : (ℂ × W) × ℂ => p1ncLfXv q.1.1 q.2) :=
    (sdnl_contDiff_cZ.comp hf1).mul he
  have hA : ContDiff ℝ ∞ (fun q : (ℂ × W) × ℂ => k2 q.1 * p1ncLfEp q.2) :=
    (h2.comp contDiff_fst).mul (p1nc_lf_contDiff_Ep.comp contDiff_snd)
  have hB : ContDiff ℝ ∞ (fun q : (ℂ × W) × ℂ => k1 q.1 * p1ncLfXv q.1.1 q.2) :=
    (h1.comp contDiff_fst).mul hX
  have hA' : ContDiff ℝ ∞ (fun q : (ℂ × W) × ℂ => p1ncLfLg (k2 q.1 * p1ncLfEp q.2)) :=
    p1nc_lf_contDiff_Lg.comp hA
  have hB' : ContDiff ℝ ∞ (fun q : (ℂ × W) × ℂ => p1ncLfLg (k1 q.1 * p1ncLfXv q.1.1 q.2)) :=
    p1nc_lf_contDiff_Lg.comp hB
  have hw : ContDiff ℝ ∞ (fun q : (ℂ × W) × ℂ => q.2 + dp q.1) :=
    contDiff_snd.add (hd.comp contDiff_fst)
  have e : (fun q : (ℂ × W) × ℂ => p1ncLfNp k1 k2 dp q.1 q.2) = fun q =>
      (q.2 + dp q.1 + p1ncLfLg (k2 q.1 * p1ncLfEp q.2)) -
        p1ncLfLg (k1 q.1 * p1ncLfXv q.1.1 q.2) := by
    funext q; simp only [p1ncLfNp]
  rw [e]
  exact (hw.add hA').sub hB'

theorem p1nc_lf_contDiff_Nm {k1 k2 dm : ℂ × W → ℂ} (h1 : ContDiff ℝ ∞ k1)
    (h2 : ContDiff ℝ ∞ k2) (hd : ContDiff ℝ ∞ dm) :
    ContDiff ℝ ∞ (fun q : (ℂ × W) × ℂ => p1ncLfNm k1 k2 dm q.1 q.2) :=
  ((p1nc_lf_contDiff_Np h2 h1 hd.neg).comp (contDiff_fst.prodMk contDiff_snd.neg)).neg

lemma p1nc_lf_Xv_add_I (a w : ℂ) : p1ncLfXv a (w + Complex.I) = p1ncLfXv a w := by
  rw [p1nc_lf_Xv_eq, p1nc_lf_Xv_eq, p1nc_lf_Ep_add_I]

/-- **Periodicity**: `N₊(p, w + i) = N₊(p, w) + i`. -/
theorem p1nc_lf_Np_per (k1 k2 dp : ℂ × W → ℂ) (p : ℂ × W) (w : ℂ) :
    p1ncLfNp k1 k2 dp p (w + Complex.I) = p1ncLfNp k1 k2 dp p w + Complex.I := by
  simp only [p1ncLfNp, p1nc_lf_Ep_add_I, p1nc_lf_Xv_add_I]; ring

lemma p1nc_lf_Np_sub_I (k1 k2 dp : ℂ × W → ℂ) (p : ℂ × W) (w : ℂ) :
    p1ncLfNp k1 k2 dp p (w - Complex.I) = p1ncLfNp k1 k2 dp p w - Complex.I := by
  have := p1nc_lf_Np_per k1 k2 dp p (w - Complex.I)
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem p1nc_lf_Nm_per (k1 k2 dm : ℂ × W → ℂ) (p : ℂ × W) (w : ℂ) :
    p1ncLfNm k1 k2 dm p (w + Complex.I) = p1ncLfNm k1 k2 dm p w + Complex.I := by
  simp only [p1ncLfNm, neg_add, ← sub_eq_add_neg, p1nc_lf_Np_sub_I]; ring

/-- `|Lg(u)| ≤ |u|` for `|u| ≤ 1/2`. -/
lemma p1nc_lf_Lg_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) : ‖p1ncLfLg u‖ ≤ ‖u‖ := by
  have hpi := Real.pi_gt_three
  rw [p1ncLfLg, p1nc_lf_rho_one hu, Complex.ofReal_one, mul_one, norm_div,
    show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)],
    div_le_iff₀ (by positivity)]
  have := Complex.norm_log_one_add_half_le_self hu
  nlinarith [norm_nonneg u]

/-- **`Lg` is complex-differentiable on `|u| < 1/2`.** -/
lemma p1nc_lf_Lg_differentiableAt {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    DifferentiableAt ℂ p1ncLfLg u := by
  have hev : p1ncLfLg =ᶠ[𝓝 u] fun u => Complex.log (1 + u) / (2 * Real.pi) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show u ∈ ball (0 : ℂ) (1 / 2) by simpa using hu)]
      with v hv
    have hv' : ‖v‖ ≤ 1 / 2 := by simpa using (mem_ball_zero_iff.1 hv).le
    rw [p1ncLfLg, p1nc_lf_rho_one hv', Complex.ofReal_one, mul_one]
  have hs : 1 + u ∈ Complex.slitPlane := Complex.mem_slitPlane_of_norm_lt_one (by linarith)
  exact (((differentiableAt_id.const_add 1).clog hs).div_const _).congr_of_eventuallyEq hev

lemma p1nc_lf_Ep_differentiable : Differentiable ℂ p1ncLfEp := fun w =>
  ((differentiableAt_id.add_const 1).const_mul _).cexp

lemma p1nc_lf_Xv_differentiable (a : ℂ) : Differentiable ℂ (p1ncLfXv a) := fun w =>
  (((differentiableAt_id.add_const 1).const_mul _).cexp).const_mul _

/-- **`N₊(p, ·)` is holomorphic** where both arguments of `Lg` are `< 1/2`. -/
theorem p1nc_lf_Np_differentiableAt {k1 k2 dp : ℂ × W → ℂ} {p : ℂ × W} {w : ℂ}
    (h2 : ‖k2 p * p1ncLfEp w‖ < 1 / 2) (h1 : ‖k1 p * p1ncLfXv p.1 w‖ < 1 / 2) :
    DifferentiableAt ℂ (p1ncLfNp k1 k2 dp p) w := by
  have hA : DifferentiableAt ℂ (p1ncLfLg ∘ fun w => k2 p * p1ncLfEp w) w :=
    (p1nc_lf_Lg_differentiableAt h2).comp w ((p1nc_lf_Ep_differentiable w).const_mul (k2 p))
  have hB : DifferentiableAt ℂ (p1ncLfLg ∘ fun w => k1 p * p1ncLfXv p.1 w) w :=
    (p1nc_lf_Lg_differentiableAt h1).comp w
      ((p1nc_lf_Xv_differentiable p.1 w).const_mul (k1 p))
  have hw : DifferentiableAt ℂ (fun w : ℂ => w + dp p) w := differentiableAt_id.add_const _
  exact (hw.add hA).sub hB

/-- **The exponential identity of the main side**: `E₊(N₊(p, w)) = e^{−2π d₊}(ζ + κ₁c)/(1 + κ₂ζ)`,
`ζ = E₊(w)`. -/
theorem p1nc_lf_Np_exp {k1 k2 dp : ℂ × W → ℂ} {p : ℂ × W} {w : ℂ}
    (h2 : ‖k2 p * p1ncLfEp w‖ ≤ 1 / 2) (h1 : ‖k1 p * p1ncLfXv p.1 w‖ ≤ 1 / 2) :
    p1ncLfEp (p1ncLfNp k1 k2 dp p w) = Complex.exp (-2 * Real.pi * dp p) *
      ((p1ncLfEp w + k1 p * sdnl_cZ p.1) / (1 + k2 p * p1ncLfEp w)) := by
  have hpi := p1nc_lf_two_pi_ne
  have hE := p1nc_lf_Ep_ne w
  have e2 := p1nc_lf_Lg_exp h2
  have e1 := p1nc_lf_Lg_exp h1
  have key : ∀ x y : ℂ, p1ncLfEp (x + y) = p1ncLfEp x * Complex.exp (-2 * Real.pi * y) := by
    intro x y; unfold p1ncLfEp; rw [← Complex.exp_add]; congr 1; ring
  set A := p1ncLfLg (k2 p * p1ncLfEp w)
  set B := p1ncLfLg (k1 p * p1ncLfXv p.1 w)
  have hsplit : p1ncLfEp (p1ncLfNp k1 k2 dp p w) = p1ncLfEp w *
      Complex.exp (-2 * Real.pi * dp p) * (Complex.exp (2 * Real.pi * A))⁻¹ *
      Complex.exp (2 * Real.pi * B) := by
    rw [p1ncLfNp, show w + dp p + A - B = w + (dp p + A - B) by ring, key,
      show (-2 * (Real.pi : ℂ)) * (dp p + A - B) = -2 * Real.pi * dp p + -(2 * Real.pi * A) +
        2 * Real.pi * B by ring, Complex.exp_add, Complex.exp_add, Complex.exp_neg]
    ring
  rw [hsplit, e1, e2, p1nc_lf_Xv_eq]
  have h1A : 1 + k2 p * p1ncLfEp w ≠ 0 := by
    intro h
    have : ‖k2 p * p1ncLfEp w‖ = 1 := by
      rw [show k2 p * p1ncLfEp w = -1 by linear_combination h]; simp
    linarith
  field_simp

/-- `N₋` through `N₊`. -/
theorem p1nc_lf_Nm_exp {k1 k2 dm : ℂ × W → ℂ} {p : ℂ × W} {w : ℂ}
    (h2 : ‖k2 p * p1ncLfXv p.1 (-w)‖ ≤ 1 / 2) (h1 : ‖k1 p * p1ncLfEp (-w)‖ ≤ 1 / 2) :
    p1ncLfEp (-p1ncLfNm k1 k2 dm p w) = Complex.exp (2 * Real.pi * dm p) *
      ((p1ncLfEp (-w) + k2 p * sdnl_cZ p.1) / (1 + k1 p * p1ncLfEp (-w))) := by
  rw [p1ncLfNm, neg_neg, p1nc_lf_Np_exp h1 h2]
  congr 2; ring

/-- **The real part**: `|Re N₊(p, w) − Re w − Re d₊(p)| ≤ |κ₂E₊| + |κ₁ξ|`. -/
theorem p1nc_lf_Np_re {k1 k2 dp : ℂ × W → ℂ} {p : ℂ × W} {w : ℂ}
    (h2 : ‖k2 p * p1ncLfEp w‖ ≤ 1 / 2) (h1 : ‖k1 p * p1ncLfXv p.1 w‖ ≤ 1 / 2) :
    |(p1ncLfNp k1 k2 dp p w).re - w.re - (dp p).re| ≤
      ‖k2 p * p1ncLfEp w‖ + ‖k1 p * p1ncLfXv p.1 w‖ := by
  have e : (p1ncLfNp k1 k2 dp p w).re - w.re - (dp p).re =
      (p1ncLfLg (k2 p * p1ncLfEp w) - p1ncLfLg (k1 p * p1ncLfXv p.1 w)).re := by
    simp [p1ncLfNp]; ring
  rw [e]
  refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  exact add_le_add (p1nc_lf_Lg_le h2) (p1nc_lf_Lg_le h1)

end Maps

/-! ## 2. Exponentials and the two ends of the neck -/

section Ends

/-- **`E₊` determines its argument modulo `iℤ`.** -/
lemma p1nc_lf_Ep_inj {x y : ℂ} (h : p1ncLfEp x = p1ncLfEp y) :
    ∃ k : ℤ, x = y + k * Complex.I := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨-n, ?_⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : (-2 * Real.pi : ℂ) * (x - (y - n * Complex.I)) = 0 := by
    linear_combination hn
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 (by simp [hpi])
  · push_cast; linear_combination h0

lemma p1nc_lf_Ep_sub_int (x : ℂ) (k : ℤ) : p1ncLfEp (x - k * Complex.I) = p1ncLfEp x := by
  unfold p1ncLfEp
  rw [show -2 * (Real.pi : ℂ) * (x - k * Complex.I + 1) = -2 * Real.pi * (x + 1) +
    (k : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `c(y) = e^{−2π(R(y) + 2 + iϑ(y))}` for `y ≠ 0`. -/
lemma p1nc_lf_cZ_exp_form {y : ℂ} (hy : y ≠ 0) :
    sdnl_cZ y = Complex.exp (-2 * Real.pi * (glLength y + 2 + glTwist y * Complex.I)) := by
  rw [sdnl_cZ_eq hy, nodeSa_c, nodeU_ep, ← AddCircle.coe_neg, AddCircle.toCircle_apply_mk,
    Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp <;> ring

/-- **The change of ends**: `E₊(−(x − (R(y) + iϑ(y)))) = ξ(y, x)` for `y ≠ 0`. -/
lemma p1nc_lf_Ep_neg_sub {y : ℂ} (hy : y ≠ 0) (x : ℂ) :
    p1ncLfEp (-(x - (glLength y + glTwist y * Complex.I))) = p1ncLfXv y x := by
  rw [p1ncLfXv, p1nc_lf_cZ_exp_form hy, p1ncLfEp, ← Complex.exp_add]
  congr 1; ring

lemma p1nc_lf_Xv_neg_sub {y : ℂ} (hy : y ≠ 0) (x : ℂ) :
    p1ncLfXv y (-(x - (glLength y + glTwist y * Complex.I))) = p1ncLfEp x := by
  rw [p1ncLfXv, p1nc_lf_cZ_exp_form hy, p1ncLfEp, ← Complex.exp_add]
  congr 1; ring

/-- **The lengths of the two necks**: `c(b) = e^{2πX} c(a)`, `a, b ≠ 0`, gives
`R(b) = R(a) − Re X`. -/
lemma p1nc_lf_len_rel {a b X : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : sdnl_cZ b = Complex.exp (2 * Real.pi * X) * sdnl_cZ a) :
    glLength b = glLength a - X.re := by
  have hn := congrArg norm h
  rw [norm_mul, Complex.norm_exp, sdnl_cZ_eq ha, sdnl_cZ_eq hb, nodeSa_norm_c, nodeSa_norm_c,
    ← Real.exp_add] at hn
  have hre : (2 * (Real.pi : ℂ) * X).re = 2 * Real.pi * X.re := by simp [Complex.mul_re]
  rw [hre] at hn
  have := Real.exp_injective hn
  have hpi := Real.pi_pos
  nlinarith

lemma p1nc_lf_norm_Xv {a : ℂ} (ha : a ≠ 0) (w : ℂ) :
    ‖p1ncLfXv a w‖ = Real.exp (-2 * Real.pi * (glLength a + 2) + 2 * Real.pi * (w.re + 1)) := by
  rw [p1ncLfXv, norm_mul, sdnl_cZ_eq ha, nodeSa_norm_c, Complex.norm_exp, ← Real.exp_add]
  congr 1; simp

lemma p1nc_lf_norm_cZ {a : ℂ} (ha : a ≠ 0) :
    ‖sdnl_cZ a‖ = Real.exp (-2 * Real.pi * (glLength a + 2)) := by
  rw [sdnl_cZ_eq ha, nodeSa_norm_c]

end Ends

/-! ## 3. Injectivity and compatibility -/

section InjCompat

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Injectivity of `N₊(p, ·)` modulo `iℤ`** where the arguments of `Lg` are at most `1/2`,
`1 + κ₂ζ ≠ 0` and `1 − κ₁κ₂c ≠ 0`. -/
theorem p1nc_lf_Np_inj {k1 k2 dp : ℂ × W → ℂ} {p : ℂ × W} {z w : ℂ}
    (hz2 : ‖k2 p * p1ncLfEp z‖ ≤ 1 / 2) (hz1 : ‖k1 p * p1ncLfXv p.1 z‖ ≤ 1 / 2)
    (hw2 : ‖k2 p * p1ncLfEp w‖ ≤ 1 / 2) (hw1 : ‖k1 p * p1ncLfXv p.1 w‖ ≤ 1 / 2)
    (hdet : 1 - k1 p * k2 p * sdnl_cZ p.1 ≠ 0)
    (h : ∃ k : ℤ, p1ncLfNp k1 k2 dp p z = p1ncLfNp k1 k2 dp p w + k * Complex.I) :
    ∃ k : ℤ, z = w + k * Complex.I := by
  obtain ⟨k, hk⟩ := h
  have hE : p1ncLfEp (p1ncLfNp k1 k2 dp p z) = p1ncLfEp (p1ncLfNp k1 k2 dp p w) := by
    rw [hk, show p1ncLfNp k1 k2 dp p w + k * Complex.I =
      p1ncLfNp k1 k2 dp p w - ((-k : ℤ) : ℂ) * Complex.I by push_cast; ring, p1nc_lf_Ep_sub_int]
  rw [p1nc_lf_Np_exp hz2 hz1, p1nc_lf_Np_exp hw2 hw1] at hE
  have hne : ∀ x : ℂ, ‖x‖ ≤ 1 / 2 → 1 + x ≠ 0 := fun x hx h => by
    have : ‖x‖ = 1 := by rw [show x = -1 by linear_combination h]; simp
    linarith
  have hz0 := hne _ hz2
  have hw0 := hne _ hw2
  rw [mul_right_inj' (Complex.exp_ne_zero _), div_eq_div_iff hz0 hw0] at hE
  have : (p1ncLfEp z - p1ncLfEp w) * (1 - k1 p * k2 p * sdnl_cZ p.1) = 0 := by
    linear_combination hE
  rcases mul_eq_zero.1 this with h0 | h0
  · exact p1nc_lf_Ep_inj (sub_eq_zero.1 h0)
  · exact absurd h0 hdet

/-- **Compatibility of the two sides**: for `a ≠ 0`, `b ≠ 0`, `c(b) = e^{2π(d₋ − d₊)} c(a)` and
small arguments, `N₋(p, z − (R(a) + iϑ(a))) = N₊(p, z) − (R(b) + iϑ(b)) + ki`. -/
theorem p1nc_lf_Np_compat {k1 k2 dp dm : ℂ × W → ℂ} {p : ℂ × W} {b z : ℂ}
    (ha : p.1 ≠ 0) (hb : b ≠ 0)
    (hcb : sdnl_cZ b = Complex.exp (2 * Real.pi * (dm p - dp p)) * sdnl_cZ p.1)
    (h2 : ‖k2 p * p1ncLfEp z‖ ≤ 1 / 2) (h1 : ‖k1 p * p1ncLfXv p.1 z‖ ≤ 1 / 2) :
    ∃ k : ℤ, p1ncLfNm k1 k2 dm p (z - (glLength p.1 + glTwist p.1 * Complex.I)) =
      p1ncLfNp k1 k2 dp p z - (glLength b + glTwist b * Complex.I) + k * Complex.I := by
  set za := z - (glLength p.1 + glTwist p.1 * Complex.I)
  have hA : p1ncLfEp (-za) = p1ncLfXv p.1 z := p1nc_lf_Ep_neg_sub ha z
  have hB : p1ncLfXv p.1 (-za) = p1ncLfEp z := p1nc_lf_Xv_neg_sub ha z
  have hL := p1nc_lf_Nm_exp (k1 := k1) (k2 := k2) (dm := dm) (p := p) (w := za)
    (by rw [hB]; exact h2) (by rw [hA]; exact h1)
  rw [hA] at hL
  have hR : p1ncLfEp (-(p1ncLfNp k1 k2 dp p z - (glLength b + glTwist b * Complex.I))) =
      p1ncLfXv b (p1ncLfNp k1 k2 dp p z) := p1nc_lf_Ep_neg_sub hb _
  rw [p1nc_lf_Xv_eq, p1nc_lf_Np_exp h2 h1, hcb] at hR
  have hc0 : sdnl_cZ p.1 ≠ 0 := by rw [sdnl_cZ_eq ha]; exact nodeSa_c_ne_zero _
  have hE0 := p1nc_lf_Ep_ne z
  have hne : ∀ x : ℂ, ‖x‖ ≤ 1 / 2 → 1 + x ≠ 0 := fun x hx h => by
    have : ‖x‖ = 1 := by rw [show x = -1 by linear_combination h]; simp
    linarith
  have h20 := hne _ h2
  have h10 := hne _ h1
  have hXv : p1ncLfXv p.1 z = sdnl_cZ p.1 * (p1ncLfEp z)⁻¹ := p1nc_lf_Xv_eq _ _
  have hnum : p1ncLfEp z + k1 p * sdnl_cZ p.1 ≠ 0 := by
    intro h0
    apply h10
    rw [hXv]
    field_simp
    linear_combination h0
  have hEq : p1ncLfEp (-p1ncLfNm k1 k2 dm p za) =
      p1ncLfEp (-(p1ncLfNp k1 k2 dp p z - (glLength b + glTwist b * Complex.I))) := by
    rw [hL, hR, hXv]
    have e1 : Complex.exp (2 * Real.pi * (dm p - dp p)) = Complex.exp (2 * Real.pi * dm p) *
        Complex.exp (-2 * Real.pi * dp p) := by rw [← Complex.exp_add]; congr 1; ring
    rw [e1]
    have hx0 : Complex.exp (-2 * Real.pi * dp p) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  obtain ⟨k, hk⟩ := p1nc_lf_Ep_inj hEq
  exact ⟨-k, by push_cast; linear_combination -hk⟩

end InjCompat

end GWMemoir
