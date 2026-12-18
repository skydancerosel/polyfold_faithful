import GWMemoir.P1NN8
import GWMemoir.Lift257Cut
import GWMemoir.Comp51

/-!
# Two ghost-bubble charts of one stratum: Theorem 5.1 for `μ_q` in the neck at the node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type) and Appendix 5.1, Theorem 5.1 (p. 137: composition
with `id + d + r` on `H^{3,δ₀}(ℝ⁺ × S¹)` is sc-smooth), for the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Over `a = 0` the transition between `N_s(c)` and `N_s(c')` pulls the sections back by
`D_q = μ_q ⊔ id` (`GWMemoir.p1nn_tau_zero_spec`).  In the neck at the node `e₂` of the main sphere,
in the polar coordinates `E(z) = e^{−2πz}` shifted by the starting length `s₀ = 1` of the neck
charts (`z ↦ E(z + 1)`), `μ_q` is `z ↦ z + d(λ) + r(λ, z + 1)` (`GWMemoir.p1nn_neck_mu`).  This
file puts this family, for `λ = Λ(p)` close to `1`, in the form of Theorem 5.1 of the memoir as
formalized in `GWMemoir.Comp51` (`c51_NormalForm`), and so obtains the sc-smoothness of
`(p, u) ↦ u ∘ ψ̄_p` on `B ⊕ H^{ℓ+m,δ_m}(ℝ × S¹)` (`GWMemoir.Comp51.memoir_theorem_5_1_cyl`).

**The lift.**  Theorem 5.1 asks a lift `ψ_p = id + d(p) + r(p, ·)` on all of `ℝ²` with
smooth `d`, `r`.  The correction `r(λ, z + 1) = log(1 + (λ − 1)E(z + 1))/2π` is smooth where
`|λ − 1| |E(z + 1)| < 1`, a condition lost as `s → −∞`; it is cut off twice:

  `r̃(p, z) = κ₂(Re z) r(Λ(p), z + 1)`,  `r̂ = κ(Re z) r̃` (`lift257_cut 1`),

with `κ₂ = 1` on `Re z ≥ −11/10`, `κ₂ = 0` on `Re z ≤ −49/40` (`p1nnK2`), and `κ` of
`GWMemoir.Neck.Trans257.lift257_κ` (`1` on `Re z ≥ −1/2`, `0` on `Re z ≤ −1`).  With `|Λ − 1| ≤ 1/8`
everywhere, `r̃` is smooth on all of `(ℂ × W) × ℂ` (`p1nn_contDiff_Rt`), and `r̂ = r` on
`Re z ≥ −1/2`.  The translation `d(Λ(p)) = −log Λ(p)/2π` is smooth (`p1nn_contDiff_Dc`).

**The hypotheses of Theorem 5.1** (`GWMemoir.Neck.Trans257.lift257_nfσ`): the decay of all
derivatives (`GWMemoir.p1nn_R_decay`, since `r(λ, z + 1) = r(1 + (λ − 1)e^{−2π}, z)`), and the
Lipschitz bound of `r̂` (`lift257_cut_lip`) from `|r̃|, |Dr̃| ≤ 2|λ − 1|` on `Re z ≥ −1`
(`p1nn_Rt_small`), which is at most the constant `η = lift257_η` when `|Λ(p) − 1| ≤ η/2`.

## Main results

* `p1nnR_add_one`, `p1nnR_add`: `r(λ, z + w) = r(1 + (λ − 1)E(w), z)`; so the polar coordinates
  shifted by any `S` give the same form with `Λ = 1 + (λ − 1)e^{−2π(S − 1)}`, close to `1` for `S`
  large.
* `p1nnK2`, `p1nnRt`, `p1nnRc`, `p1nnDc`: the cut-offs, the lifted correction and translation.
* **`p1nn_neck_nf`**: `c51_NormalForm B d r̂` (Theorem 5.1's hypotheses) for open `B` with
  `|Λ − 1| ≤ η/2` on `B` and any smooth translation `d` (for `μ_q`: `d = d(λ)`,
  `p1nn_contDiff_Dc`).
* **`p1nn_neck_pull_isScSmooth`**: `(p, u) ↦ u ∘ ψ̄_p` is sc-smooth on `B ⊕ H^{ℓ+m,δ_m}(ℝ × S¹)`,
  with the pointwise formula.
* **`p1nn_neck_Ψ_mu`**: for `d(p) = d(λ)`, `Λ(p) = 1 + (λ − 1)e^{−2π(S − 1)}`, `λ = λ(χ(q))`, and
  `s ≥ −1/2`, the lift is `μ_q` in the polar coordinates shifted by `S`:
  `χ(μ_q(χ⁻¹ E(x + S))) = E(ψ_p(x) + S)`.
* `p1nn_neck_nf_witness`: the hypotheses hold for `Λ = 1`, `d = 0`, `B` = everything.
* **`p1nn_dom_polar`**: `D_q = μ_q ⊔ id` in the polar coordinates of the neck chart at `inl e₂`
  shifted by `S` is the lift: `D_q(σ(s + S, t)) = σ(ψ_p(s, t) + (S, 0))` for `s ≥ −1/2`.
* **`p1nn_exists_Λ`**: a smooth parameter map `f` near `w₀` with `|f(w₀) − 1| < ε ≤ 1/8` agrees
  near `w₀` with a global smooth `Λ`, `|Λ − 1| ≤ 1/8` (a bump function cut-off).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold

noncomputable section

namespace GWMemoir

open Neck.Trans257 (em257_Decay em257_halfP lift257_κ lift257_cut lift257_η lift257_q
  lift257_toC lift257_vecD lift257_vecR lift257_Ψ pull257_vec)

/-! ## 1. Elementary facts -/

section Elem

lemma p1nnR_add_one (l z : ℂ) : p1nnR l (z + 1) = p1nnR (1 + (l - 1) * p1nnE 1) z := by
  unfold p1nnR
  rw [p1nnE_add]
  congr 2
  ring

lemma p1nn_norm_E_one : ‖p1nnE 1‖ ≤ 1 := p1nn_norm_E_le_one (by simp)

lemma p1nn_exp_two_lt : Real.exp 2 < 8 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith [Real.exp_pos 1]

/-- On `Re z ≥ −49/40`, `|E(z + 1)| < 8`. -/
lemma p1nn_norm_E_add_one_lt {z : ℂ} (hz : -49 / 40 ≤ z.re) : ‖p1nnE (z + 1)‖ < 8 := by
  rw [p1nn_norm_E]
  refine lt_of_le_of_lt (Real.exp_le_exp.2 ?_) p1nn_exp_two_lt
  have := Real.pi_lt_four
  have hp := Real.pi_pos
  simp only [Complex.add_re, Complex.one_re]
  nlinarith

/-- On `Re z ≥ −1`, `|E(z + 1)| ≤ 1`. -/
lemma p1nn_norm_E_add_one_le {z : ℂ} (hz : -1 ≤ z.re) : ‖p1nnE (z + 1)‖ ≤ 1 :=
  p1nn_norm_E_le_one (by simp only [Complex.add_re, Complex.one_re]; linarith)

/-- For `|λ − 1| ≤ 1/8` and `Re z ≥ −49/40`, `1 + (λ − 1)E(z + 1)` lies in the slit plane. -/
lemma p1nn_slit {l z : ℂ} (hl : ‖l - 1‖ ≤ 1 / 8) (hz : -49 / 40 ≤ z.re) :
    1 + (l - 1) * p1nnE (z + 1) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_of_norm_lt_one ?_
  rw [norm_mul]
  have := p1nn_norm_E_add_one_lt hz
  nlinarith [norm_nonneg (l - 1), norm_nonneg (p1nnE (z + 1))]

end Elem

/-! ## 2. The cut-offs and the lift -/

section Lift

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The cut-off `κ₂(σ) = κ(4σ + 39/10)`**: `1` on `σ ≥ −11/10`, `0` on `σ ≤ −49/40`. -/
def p1nnK2 (σ : ℝ) : ℝ := lift257_κ (4 * σ + 39 / 10)

lemma p1nnK2_contDiff : ContDiff ℝ ∞ p1nnK2 :=
  Neck.Trans257.lift257_contDiff_κ.comp (by fun_prop)

lemma p1nnK2_one {σ : ℝ} (h : -11 / 10 ≤ σ) : p1nnK2 σ = 1 :=
  Neck.Trans257.lift257_κ_one (by linarith)

lemma p1nnK2_zero {σ : ℝ} (h : σ ≤ -49 / 40) : p1nnK2 σ = 0 :=
  Neck.Trans257.lift257_κ_zero (by linarith)

/-- **The correction, cut off far out on the negative side**:
`r̃(p, z) = κ₂(Re z) r(Λ(p), z + 1)`. -/
def p1nnRt (Λ : ℂ × W → ℂ) (p : ℂ × W) (z : ℂ) : ℂ := p1nnK2 z.re • p1nnR (Λ p) (z + 1)

/-- **The correction of the lift**: `r̂ = κ(Re z) r̃`. -/
def p1nnRc (Λ : ℂ × W → ℂ) : ℂ × W → ℂ → ℂ := lift257_cut 1 (p1nnRt Λ)

/-- **The translation** `d(Λ(p)) = −log Λ(p)/2π`. -/
def p1nnDc (Λ : ℂ × W → ℂ) (p : ℂ × W) : ℂ := p1nnD (Λ p)

variable {Λ : ℂ × W → ℂ}

lemma p1nn_contDiffAt_R_shift {p : ℂ × W} {z : ℂ} (hΛ : ContDiff ℝ ∞ Λ)
    (hs : 1 + (Λ p - 1) * p1nnE (z + 1) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun q : (ℂ × W) × ℂ => p1nnR (Λ q.1) (q.2 + 1)) (p, z) := by
  have hE : ContDiff ℝ ∞ (fun q : (ℂ × W) × ℂ => p1nnE (q.2 + 1)) :=
    p1nnE_contDiff.comp (contDiff_snd.add contDiff_const)
  have hin : ContDiff ℝ ∞ (fun q : (ℂ × W) × ℂ => 1 + (Λ q.1 - 1) * p1nnE (q.2 + 1)) :=
    contDiff_const.add (((hΛ.comp contDiff_fst).sub contDiff_const).mul hE)
  have hlog : ContDiffAt ℝ ∞ Complex.log (1 + (Λ p - 1) * p1nnE (z + 1)) :=
    (Complex.contDiffAt_log hs).restrict_scalars ℝ
  exact (hlog.comp (p, z) hin.contDiffAt).div_const _

/-- `r̃` is smooth on all of `(ℂ × W) × ℂ`. -/
theorem p1nn_contDiff_Rt (hΛ : ContDiff ℝ ∞ Λ) (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8) :
    ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => p1nnRt Λ q.1 q.2 := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨p, z⟩
  by_cases hz : z.re < -49 / 40
  · have ho : IsOpen {q : (ℂ × W) × ℂ | q.2.re < -49 / 40} :=
      isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const
    have hev : (fun q : (ℂ × W) × ℂ => p1nnRt Λ q.1 q.2) =ᶠ[𝓝 (p, z)] fun _ => 0 := by
      filter_upwards [ho.mem_nhds hz] with q hq
      simp [p1nnRt, p1nnK2_zero hq.le]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hz
    have hK : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => p1nnK2 q.2.re :=
      p1nnK2_contDiff.comp (Complex.reCLM.contDiff.comp contDiff_snd)
    exact hK.contDiffAt.smul (p1nn_contDiffAt_R_shift hΛ (p1nn_slit (hΛb p) hz))

/-- `d ∘ Λ` is smooth. -/
theorem p1nn_contDiff_Dc (hΛ : ContDiff ℝ ∞ Λ) (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8) :
    ContDiff ℝ ∞ (p1nnDc Λ) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have hs : Λ p ∈ Complex.slitPlane := by
    have := Complex.mem_slitPlane_of_norm_lt_one (z := Λ p - 1)
      (lt_of_le_of_lt (hΛb p) (by norm_num))
    simpa using this
  have hlog : ContDiffAt ℝ ∞ Complex.log (Λ p) :=
    (Complex.contDiffAt_log hs).restrict_scalars ℝ
  exact ((hlog.comp p hΛ.contDiffAt).neg).div_const _

lemma p1nnRt_per (p : ℂ × W) (z : ℂ) : p1nnRt Λ p (z + Complex.I) = p1nnRt Λ p z := by
  simp only [p1nnRt, Complex.add_re, Complex.I_re, add_zero]
  rw [show z + Complex.I + 1 = z + 1 + Complex.I by ring, p1nnR_add_I]

/-- Near `Re z ≥ −11/10`, `r̃ = r(Λ(p), z + 1)`. -/
lemma p1nnRt_eventually {p : ℂ × W} {z : ℂ} (hz : -11 / 10 < z.re) :
    (fun q : (ℂ × W) × ℂ => p1nnRt Λ q.1 q.2) =ᶠ[𝓝 (p, z)]
      fun q : (ℂ × W) × ℂ => p1nnR (Λ q.1) (q.2 + 1) := by
  have ho : IsOpen {q : (ℂ × W) × ℂ | -11 / 10 < q.2.re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)
  filter_upwards [ho.mem_nhds hz] with q hq
  simp [p1nnRt, p1nnK2_one hq.le]

lemma p1nnRt_eventually_slice {p : ℂ × W} {z : ℂ} (hz : -11 / 10 < z.re) :
    p1nnRt Λ p =ᶠ[𝓝 z] fun w => p1nnR (Λ p) (w + 1) := by
  have ho : IsOpen {w : ℂ | -11 / 10 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [ho.mem_nhds hz] with w hw
  simp [p1nnRt, p1nnK2_one hw.le]

/-- **The decay of `r̃`** on the half-plane, from `GWMemoir.p1nn_R_decay`. -/
theorem p1nn_Rt_decay (hΛ : ContDiff ℝ ∞ Λ) (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8) (B : Set (ℂ × W)) :
    em257_Decay B {z | 0 ≤ (1 : ℝ) * z.re} 1 (p1nnRt Λ) := by
  set Λ' : ℂ × W → ℂ := fun p => 1 + (Λ p - 1) * p1nnE 1
  have hΛ' : ContDiff ℝ ∞ Λ' := contDiff_const.add ((hΛ.sub contDiff_const).mul contDiff_const)
  have hb : ∀ p ∈ B, ‖Λ' p - 1‖ < 1 / 2 := by
    intro p _
    simp only [Λ', add_sub_cancel_left, norm_mul]
    nlinarith [hΛb p, p1nn_norm_E_one, norm_nonneg (Λ p - 1), norm_nonneg (p1nnE 1)]
  have hD := p1nn_R_decay (Λ := Λ') isOpen_univ hΛ'.contDiffOn (subset_univ B) hb
  intro ε hε k p₀ hp₀
  obtain ⟨U, hU, C, hC⟩ := hD ε hε k p₀ hp₀
  refine ⟨U, hU, C, fun p hp z hz => ?_⟩
  have hz' : 0 ≤ z.re := by simpa using hz
  have hev := p1nnRt_eventually (Λ := Λ) (p := p) (z := z) (by linarith)
  have e : (fun q : (ℂ × W) × ℂ => p1nnR (Λ q.1) (q.2 + 1)) =
      fun q : (ℂ × W) × ℂ => p1nnR (Λ' q.1) q.2 := by
    funext q; exact p1nnR_add_one _ _
  rw [e] at hev
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  exact hC p hp z hz'

/-- The complex derivative of `w ↦ r(λ, w + 1)`. -/
lemma p1nn_hasDerivAt_R_shift {l z : ℂ} (hs : 1 + (l - 1) * p1nnE (z + 1) ∈ Complex.slitPlane) :
    HasDerivAt (fun w => p1nnR l (w + 1))
      ((l - 1) * (p1nnE (z + 1) * (-2 * Real.pi * 1)) / (1 + (l - 1) * p1nnE (z + 1)) /
        (2 * Real.pi)) z := by
  have hE : HasDerivAt (fun w : ℂ => p1nnE (w + 1)) (p1nnE (z + 1) * (-2 * Real.pi * 1)) z := by
    have h1 : HasDerivAt (fun w : ℂ => -2 * (Real.pi : ℂ) * (w + 1)) (-2 * Real.pi * 1) z :=
      ((hasDerivAt_id z).add_const 1).const_mul _
    exact h1.cexp
  have hF : HasDerivAt (fun w : ℂ => 1 + (l - 1) * p1nnE (w + 1))
      ((l - 1) * (p1nnE (z + 1) * (-2 * Real.pi * 1))) z :=
    (hE.const_mul (l - 1)).const_add 1
  exact (hF.clog hs).div_const _

/-- **`r̃` is `C¹`-small on `Re z ≥ −1`**: `|r̃| ≤ 2|λ − 1|` and `|Dr̃| ≤ 2|λ − 1|`. -/
theorem p1nn_Rt_small (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8) (p : ℂ × W) {z : ℂ} (hz : -1 ≤ z.re) :
    ‖p1nnRt Λ p z‖ ≤ 2 * ‖Λ p - 1‖ ∧
      ‖_root_.fderiv ℝ (p1nnRt Λ p) z‖ ≤ 2 * ‖Λ p - 1‖ := by
  have hpi := Real.pi_pos
  have hE1 := p1nn_norm_E_add_one_le hz
  have hl := hΛb p
  have hev := p1nnRt_eventually_slice (Λ := Λ) (p := p) (z := z) (by linarith)
  constructor
  · rw [hev.eq_of_nhds]
    have hR := p1nn_norm_R_le (l := Λ p) (z := z + 1) (by
      rw [← p1nn_norm_E]
      nlinarith [norm_nonneg (Λ p - 1), norm_nonneg (p1nnE (z + 1))])
    rw [← p1nn_norm_E] at hR
    have h34 : 3 / (4 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    calc ‖p1nnR (Λ p) (z + 1)‖ ≤ 3 / (4 * Real.pi) * ‖Λ p - 1‖ * ‖p1nnE (z + 1)‖ := hR
      _ ≤ 1 * ‖Λ p - 1‖ * 1 := by gcongr
      _ ≤ 2 * ‖Λ p - 1‖ := by nlinarith [norm_nonneg (Λ p - 1)]
  · rw [hev.fderiv_eq]
    have hz' : -49 / 40 ≤ z.re := by linarith
    have hs := p1nn_slit hl hz'
    have hd := p1nn_hasDerivAt_R_shift hs
    rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    set D := (Λ p - 1) * (p1nnE (z + 1) * (-2 * Real.pi * 1)) /
      (1 + (Λ p - 1) * p1nnE (z + 1)) / (2 * Real.pi)
    have hF : 7 / 8 ≤ ‖1 + (Λ p - 1) * p1nnE (z + 1)‖ := by
      have h1 : ‖(Λ p - 1) * p1nnE (z + 1)‖ ≤ 1 / 8 := by
        rw [norm_mul]; nlinarith [norm_nonneg (Λ p - 1), norm_nonneg (p1nnE (z + 1))]
      have h2 := norm_sub_norm_le (1 : ℂ) (-((Λ p - 1) * p1nnE (z + 1)))
      rw [sub_neg_eq_add, norm_neg, norm_one] at h2
      linarith
    have h2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hm2pi : ‖(-2 * Real.pi * 1 : ℂ)‖ = 2 * Real.pi := by
      rw [mul_one, show (-2 * Real.pi : ℂ) = -(2 * Real.pi : ℂ) by ring, norm_neg, h2pi]
    have hDn : ‖D‖ ≤ 2 * ‖Λ p - 1‖ := by
      simp only [D, norm_div, norm_mul, h2pi, hm2pi]
      rw [div_div, div_le_iff₀ (by positivity)]
      calc ‖Λ p - 1‖ * (‖p1nnE (z + 1)‖ * (2 * Real.pi))
          ≤ ‖Λ p - 1‖ * ((2 * ‖1 + (Λ p - 1) * p1nnE (z + 1)‖) * (2 * Real.pi)) := by
            gcongr; linarith
        _ = 2 * ‖Λ p - 1‖ * (‖1 + (Λ p - 1) * p1nnE (z + 1)‖ * (2 * Real.pi)) := by ring
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun v => ?_).trans hDn
    simp [mul_comm]

/-! ## 3. Theorem 5.1 -/

/-- **The lift of `μ_q` satisfies the hypotheses of Theorem 5.1** (`c51_NormalForm`): for a
smooth translation `d`, `Λ` smooth with `|Λ − 1| ≤ 1/8` everywhere and `|Λ − 1| ≤ η/2` on the
open set `B`. -/
theorem p1nn_neck_nf {B : Set (ℂ × W)} (hB : IsOpen B) {dd : ℂ × W → ℂ} (hd : ContDiff ℝ ∞ dd)
    (hΛ : ContDiff ℝ ∞ Λ) (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8)
    (hBs : ∀ p ∈ B, ‖Λ p - 1‖ ≤ lift257_η / 2) :
    Comp51.c51_NormalForm B (lift257_vecD dd) (lift257_vecR (p1nnRc Λ)) := by
  have hr := p1nn_contDiff_Rt hΛ hΛb
  refine Neck.Trans257.lift257_nfσ hB (Or.inl rfl) hd
    (Neck.Trans257.lift257_contDiff_cut hr) (Neck.Trans257.lift257_cut_per p1nnRt_per)
    (Neck.Trans257.lift257_cut_decay (fun z hz => hz) (p1nn_Rt_decay hΛ hΛb B)) (S := 1)
    (fun p z hz => Neck.Trans257.lift257_cut_zero hz.le) (fun p hp x y => ?_)
  refine Neck.Trans257.lift257_cut_lip (Or.inl rfl) hr (fun z hz => ?_) x y
  have hz' : -1 ≤ z.re := by simpa using hz
  obtain ⟨h1, h2⟩ := p1nn_Rt_small hΛb p hz'
  have := hBs p hp
  exact ⟨h1.trans (by linarith), h2.trans (by linarith)⟩

variable (ℓ : ℕ) (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0) (hmono : StrictMono δs)

/-- **Theorem 5.1 for `μ_q` in the neck**: `(p, u) ↦ u ∘ ψ̄_p` is sc-smooth on
`B ⊕ H^{ℓ+m,δ_m}(ℝ × S¹)`, `ψ_p = id + d(p) + r̂(p, ·)`, and is `u ∘ ψ̄_p` pointwise. -/
theorem p1nn_neck_pull_isScSmooth {B : Set (ℂ × W)} (hB : IsOpen B) {dd : ℂ × W → ℂ}
    (hd : ContDiff ℝ ∞ dd) (hΛ : ContDiff ℝ ∞ Λ) (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8)
    (hBs : ∀ p ∈ B, ‖Λ p - 1‖ ≤ lift257_η / 2) :
    IsScSmooth (Neck.famDom (Neck.Zs δs h0 hmono ℓ) B)
        (Comp51.c51_Φ ℓ δs h0 hmono (lift257_Ψ dd (p1nnRc Λ))) ∧
      ∀ p ∈ B, ∀ u : (Neck.Zs δs h0 hmono ℓ) 0,
        (Polyfold.CylinderSobolev.valCLM _ _
            (Comp51.c51_Φ ℓ δs h0 hmono (lift257_Ψ dd (p1nnRc Λ)) (p, u)) :
            ℝ × ℝ → ℝ) =ᵐ[Polyfold.CylinderSobolev.cyl]
          fun x => Polyfold.CylinderSobolev.valCLM _ _ u
            (Comp51.c51_bar (fun y => lift257_Ψ dd (p1nnRc Λ) (p, y)) x) :=
  Comp51.memoir_theorem_5_1_cyl ℓ δs h0 hmono (p1nn_neck_nf hB hd hΛ hΛb hBs).mapHyp

lemma p1nnR_add (l z w : ℂ) : p1nnR l (z + w) = p1nnR (1 + (l - 1) * p1nnE w) z := by
  unfold p1nnR
  rw [p1nnE_add]
  congr 2
  ring

/-- **The lift is `μ_q` in the polar coordinates shifted by `S`**: for `d(p) = d(λ)`,
`Λ(p) = 1 + (λ − 1)e^{−2π(S − 1)}`, `λ = λ(χ(q))`, `q ≠ −e₂`, and `x = (s, t)` with
`s ≥ −1/2`: `χ(μ_q(χ⁻¹ E(x + S))) = E(ψ_p(x) + S)` (`x` read as `s + it`). -/
theorem p1nn_neck_Ψ_mu (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8) {dd : ℂ × W → ℂ} {q : S2}
    {hq0 : q ≠ pt 0} {hq2 : q ≠ pt 2} (hqn : q ≠ -pt 2) (S : ℝ) {p : ℂ × W}
    (hp : Λ p = 1 + (p1nnLam (nodeU_chart q) - 1) * p1nnE (S - 1))
    (hdp : dd p = p1nnD (p1nnLam (nodeU_chart q))) {x : ℝ × ℝ} (hx : -1 / 2 ≤ x.1) :
    nodeU_chart (p1nnMu q hq0 hq2 (nodeU_chart.symm (p1nnE (lift257_toC x + S)))) =
      p1nnE (lift257_toC (lift257_Ψ dd (p1nnRc Λ) (p, x)) + S) := by
  set l := p1nnLam (nodeU_chart q) with hl
  have hre : (lift257_toC x).re = x.1 := by simp
  have hs := p1nn_slit (hΛb p) (z := lift257_toC x) (by rw [hre]; linarith)
  have hsplit : lift257_toC x + (S : ℂ) = lift257_toC x + 1 + ((S : ℂ) - 1) := by ring
  have hRS : p1nnR l (lift257_toC x + S) = p1nnR (Λ p) (lift257_toC x + 1) := by
    rw [hsplit, p1nnR_add, hp]
  have hd : 1 + (l - 1) * p1nnE (lift257_toC x + S) ≠ 0 := by
    have e : 1 + (l - 1) * p1nnE (lift257_toC x + S) =
        1 + (Λ p - 1) * p1nnE (lift257_toC x + 1) := by
      rw [hsplit, p1nnE_add, hp]; ring
    rw [e]; exact Complex.slitPlane_ne_zero hs
  rw [p1nn_neck_mu hqn hd, Neck.Trans257.lift257_Ψ_eq]
  have hc : p1nnRc Λ p (lift257_toC x) = p1nnR (Λ p) (lift257_toC x + 1) := by
    rw [p1nnRc, Neck.Trans257.lift257_cut_eq (by rw [hre]; linarith), p1nnRt,
      p1nnK2_one (by rw [hre]; linarith), one_smul]
  have hv : ∀ w : ℂ, lift257_toC (pull257_vec w) = w := fun w => by
    rw [Neck.Trans257.lift257_toC_apply]
    simp [pull257_vec, Complex.re_add_im]
  rw [hv, hc, hdp, ← hRS]
  congr 1
  ring

/-- **Witness**: the hypotheses of `p1nn_neck_nf` hold for `Λ = 1`, `d = 0` and `B` =
everything. -/
theorem p1nn_neck_nf_witness :
    IsOpen (univ : Set (ℂ × W)) ∧ ContDiff ℝ ∞ (fun _ : ℂ × W => (0 : ℂ)) ∧
      ContDiff ℝ ∞ (fun _ : ℂ × W => (1 : ℂ)) ∧
      (∀ p : ℂ × W, ‖(fun _ : ℂ × W => (1 : ℂ)) p - 1‖ ≤ 1 / 8) ∧
      ∀ p ∈ (univ : Set (ℂ × W)), ‖(fun _ : ℂ × W => (1 : ℂ)) p - 1‖ ≤ lift257_η / 2 := by
  refine ⟨isOpen_univ, contDiff_const, contDiff_const, fun p => by norm_num, fun p _ => ?_⟩
  simp only [sub_self, norm_zero]
  have := Neck.Trans257.lift257_η_nonneg
  linarith

/-! ## 4. A global parameter map -/

/-- **A global parameter map from a local one**: for `f` smooth on an open `U ∋ w₀` with
`|f(w₀) − 1| < ε ≤ 1/8`, there are `ρ > 0` and a smooth `Λ` on `ℂ × W` with `|Λ − 1| ≤ 1/8`
everywhere and `Λ(a, w) = f(w)`, `|Λ(a, w) − 1| < ε` for `w` in the ball of radius `ρ` at
`w₀`. -/
theorem p1nn_exists_Λ {f : W → ℂ} {U : Set W} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {w₀ : W} (hw₀ : w₀ ∈ U) {ε : ℝ} (hε : ε ≤ 1 / 8) (hf₀ : ‖f w₀ - 1‖ < ε) :
    ∃ (Λ : ℂ × W → ℂ) (ρ : ℝ), 0 < ρ ∧ ContDiff ℝ ∞ Λ ∧ (∀ p, ‖Λ p - 1‖ ≤ 1 / 8) ∧
      ∀ p : ℂ × W, p.2 ∈ ball w₀ ρ → Λ p = f p.2 ∧ ‖Λ p - 1‖ < ε := by
  set V := U ∩ f ⁻¹' ball 1 ε with hV
  have hVo : IsOpen V := hf.continuousOn.isOpen_inter_preimage hU isOpen_ball
  have hw₀V : w₀ ∈ V := ⟨hw₀, by simpa [dist_eq_norm] using hf₀⟩
  obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.1 hVo w₀ hw₀V
  let θ : ContDiffBump w₀ := ⟨ε' / 4, ε' / 2, by positivity, by linarith⟩
  set g : W → ℂ := fun w => 1 + ((θ w : ℝ) : ℂ) * (f w - 1) with hg
  have hθc : ContDiff ℝ ∞ fun w => ((θ w : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp θ.contDiff
  have hgc : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ ball w₀ ε'
    · have hfa : ContDiffAt ℝ ∞ f w := hf.contDiffAt (hU.mem_nhds (hball hw).1)
      exact contDiffAt_const.add (hθc.contDiffAt.mul (hfa.sub contDiffAt_const))
    · have hns : w ∉ tsupport θ := by
        rw [θ.tsupport_eq]
        intro h
        exact hw (lt_of_le_of_lt (mem_closedBall.1 h) (by simp [θ]; linarith))
      have hev : g =ᶠ[𝓝 w] fun _ => 1 := by
        filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hns] with y hy
        simp [hg, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hbd : ∀ w, ‖g w - 1‖ ≤ 1 / 8 := by
    intro w
    simp only [hg, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hw : w ∈ ball w₀ ε'
    · have h1 : ‖f w - 1‖ < ε := by
        have := (hball hw).2
        simpa [dist_eq_norm] using this
      rw [abs_of_nonneg θ.nonneg]
      nlinarith [θ.le_one (x := w), θ.nonneg (x := w), norm_nonneg (f w - 1)]
    · have hz : θ w = 0 := by
        refine image_eq_zero_of_notMem_tsupport ?_
        rw [θ.tsupport_eq]
        intro h
        exact hw (lt_of_le_of_lt (mem_closedBall.1 h) (by simp [θ]; linarith))
      rw [hz]; norm_num
  refine ⟨fun p => g p.2, ε' / 4, by positivity, hgc.comp contDiff_snd, fun p => hbd p.2,
    fun p hp => ?_⟩
  have h1 : θ p.2 = 1 := θ.one_of_mem_closedBall (mem_closedBall.2 (le_of_lt (by simpa using hp)))
  have hfp : g p.2 = f p.2 := by simp [hg, h1]
  refine ⟨hfp, ?_⟩
  change ‖g p.2 - 1‖ < ε
  rw [hfp]
  have hpw : p.2 ∈ ball w₀ ε' := mem_ball.2 (lt_of_lt_of_le (mem_ball.1 hp) (by linarith))
  have := (hball hpw).2
  simpa [dist_eq_norm] using this

/-! ## 5. The domain map in the polar coordinates of the atlas -/

lemma p1nn_E_toC_add (y : ℝ × ℝ) (S : ℝ) :
    p1nnE (lift257_toC y + S) = expPolar (y.1 + S, y.2) := by
  rw [← p1nn_E_expPolar, Neck.Trans257.lift257_toC_apply]
  congr 1
  push_cast
  ring

/-- **`D_q = μ_q ⊔ id` in the polar coordinates at the node of the main sphere**: with the
lift `ψ_p` of `p1nn_neck_Ψ_mu`, `D_q(σ(s + S, t)) = σ(ψ_p(s, t) + (S, 0))` for `s ≥ −1/2`,
`σ = polar(σ₋₁)` the polar coordinates of the neck chart at `inl e₂`. -/
theorem p1nn_dom_polar (s : Fin 3) (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8) {dd : ℂ × W → ℂ} {q : S2}
    {hq0 : q ≠ pt 0} {hq2 : q ≠ pt 2} (hqn : q ≠ -pt 2) (S : ℝ) {p : ℂ × W}
    (hp : Λ p = 1 + (p1nnLam (nodeU_chart q) - 1) * p1nnE (S - 1))
    (hdp : dd p = p1nnD (p1nnLam (nodeU_chart q))) {x : ℝ × ℝ} (hx : -1 / 2 ≤ x.1) :
    (p1nnDom s q hq0 hq2).φ (twoSpheres.polar holChartInl (x.1 + S, x.2)) =
      twoSpheres.polar holChartInl ((lift257_Ψ dd (p1nnRc Λ) (p, x)).1 + S,
        (lift257_Ψ dd (p1nnRc Λ) (p, x)).2) := by
  have hmu := p1nn_neck_Ψ_mu (hq0 := hq0) (hq2 := hq2) hΛb hqn S hp hdp hx
  rw [p1nn_E_toC_add, p1nn_E_toC_add] at hmu
  change (p1nnDom s q hq0 hq2).φ (holChartInl.symm (expPolar (x.1 + S, x.2))) =
    holChartInl.symm (expPolar ((lift257_Ψ dd (p1nnRc Λ) (p, x)).1 + S,
      (lift257_Ψ dd (p1nnRc Λ) (p, x)).2))
  rw [nodeSec_holChartInl_symm, nodeSec_holChartInl_symm, p1nnDom_inl]
  congr 1
  have hy := nodeSa_chi_symm_ne (expPolar (x.1 + S, x.2))
  have hd : 1 + (p1nnLam (nodeU_chart q) - 1) *
      nodeU_chart (nodeU_chart.symm (expPolar (x.1 + S, x.2))) ≠ 0 := by
    rw [nodeSa_chi_chi_symm, ← p1nn_E_toC_add]
    have hs := p1nn_slit (hΛb p) (z := lift257_toC x) (by simp; linarith)
    have e : 1 + (Λ p - 1) * p1nnE (lift257_toC x + 1) =
        1 + (p1nnLam (nodeU_chart q) - 1) * p1nnE (lift257_toC x + S) := by
      have hE : p1nnE (lift257_toC x + S) = p1nnE (lift257_toC x + 1) * p1nnE (S - 1) := by
        rw [← p1nnE_add]; congr 1; ring
      rw [hE, hp]; ring
    rw [← e]; exact Complex.slitPlane_ne_zero hs
  rw [p1nn_mu_of_den hqn hy hd] at hmu ⊢
  rw [nodeSa_chi_chi_symm] at hmu
  rw [hmu]

end Lift

end GWMemoir
