import GWMemoir.P1NN6

/-!
# Two ghost-bubble charts of one stratum: the domain map `μ_q` in the neck at the node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type) and Appendix 5.1, (5.4)–(5.5) (the normal form of
the embeddings of Theorem 2.57), for the ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The transitions between `N_s(c)` and `N_s(c')` reparametrize the main sphere by `μ_q`, which
fixes the node `e₂` (`GWMemoir.p1nn_tau_zero_spec`, `GWMemoir.p1nn_tau_ne_spec`).  In the
holomorphic polar coordinates `χ = E(z) = e^{−2πz}`, `z = s + it`, of the neck at the node
(`expPolar`), `μ_q` is a translation up to an exponentially small correction:

  `χ(μ_q(χ⁻¹ E(z))) = E(z + d(λ) + r(λ, z))`,
  `d(λ) = −log λ / 2π`,  `r(λ, z) = log(1 + (λ − 1) E(z)) / 2π`,

with `λ = λ(χ(q))` of `GWMemoir.P1NN6` (**`p1nn_neck_mu`**).  Here:

* `p1nnE_add_I`, `p1nnR_add_I`: `E` and `r` are `i`-periodic in `z`;
* **`p1nn_contDiffAt_R`**, **`p1nn_contDiffAt_D`**: `r` is complex-analytic in `(λ, z)` where
  `1 + (λ − 1)E(z)` lies in the slit plane, and `d ∘ λ` near `π = i`;
* **`p1nn_norm_R_le`**: `|r(λ, z)| ≤ (3/4π) |λ − 1| e^{−2π Re z}` when
  `|λ − 1| e^{−2π Re z} ≤ 1/2`;
* `p1nnD_one`, `p1nnR_one`, `p1nn_D_I`: at `q = e₁` (`λ = 1`) the translation and the
  correction vanish;
* `p1nn_E_expPolar`: `E(s + it) = expPolar(s, t)`, the neck coordinate of the atlas at the node.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. The neck coordinate -/

section Neck

/-- **`E(z) = e^{−2πz}`**, the polar coordinate of the neck at the node. -/
def p1nnE (z : ℂ) : ℂ := Complex.exp (-2 * Real.pi * z)

lemma p1nn_E_expPolar (p : ℝ × ℝ) : p1nnE ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) = expPolar p := rfl

lemma p1nnE_ne_zero (z : ℂ) : p1nnE z ≠ 0 := Complex.exp_ne_zero _

lemma p1nnE_add_I (z : ℂ) : p1nnE (z + Complex.I) = p1nnE z := by
  unfold p1nnE
  rw [show -2 * (Real.pi : ℂ) * (z + Complex.I) = -2 * Real.pi * z + (-1 : ℤ) * (2 * Real.pi *
    Complex.I) by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma p1nn_norm_E (z : ℂ) : ‖p1nnE z‖ = Real.exp (-2 * Real.pi * z.re) := by
  rw [p1nnE, Complex.norm_exp]
  congr 1
  simp

lemma p1nnE_add (z w : ℂ) : p1nnE (z + w) = p1nnE z * p1nnE w := by
  unfold p1nnE; rw [← Complex.exp_add]; ring_nf

/-- **The translation `d(λ) = −log λ / 2π`.** -/
def p1nnD (l : ℂ) : ℂ := -Complex.log l / (2 * Real.pi)

/-- **The correction `r(λ, z) = log(1 + (λ − 1)E(z)) / 2π`.** -/
def p1nnR (l z : ℂ) : ℂ := Complex.log (1 + (l - 1) * p1nnE z) / (2 * Real.pi)

lemma p1nn_two_pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
  have := Real.pi_pos
  exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)

lemma p1nnD_one : p1nnD 1 = 0 := by simp [p1nnD]

lemma p1nnR_one (z : ℂ) : p1nnR 1 z = 0 := by simp [p1nnR]

lemma p1nnR_add_I (l z : ℂ) : p1nnR l (z + Complex.I) = p1nnR l z := by
  rw [p1nnR, p1nnR, p1nnE_add_I]

/-- **`E(z + d(λ) + r(λ, z)) = m_λ(E(z))`** for `λ ≠ 0` and `1 + (λ − 1)E(z) ≠ 0`. -/
theorem p1nnE_shift {l z : ℂ} (hl : l ≠ 0) (hd : 1 + (l - 1) * p1nnE z ≠ 0) :
    p1nnE (z + p1nnD l + p1nnR l z) = p1nnM l (p1nnE z) := by
  have h1 : p1nnE (p1nnD l) = l := by
    rw [p1nnD, p1nnE, show -2 * (Real.pi : ℂ) * (-Complex.log l / (2 * Real.pi)) =
      Complex.log l by field_simp [p1nn_two_pi_ne]]
    exact Complex.exp_log hl
  have h2 : p1nnE (p1nnR l z) = (1 + (l - 1) * p1nnE z)⁻¹ := by
    rw [p1nnR, p1nnE, show -2 * (Real.pi : ℂ) * (Complex.log (1 + (l - 1) * p1nnE z) /
      (2 * Real.pi)) = -Complex.log (1 + (l - 1) * p1nnE z) by field_simp [p1nn_two_pi_ne],
      Complex.exp_neg, Complex.exp_log hd]
  rw [p1nnE_add, p1nnE_add, h1, h2, p1nnM]
  field_simp

end Neck

/-! ## 2. `μ_q` in the neck -/

section Mu

variable {q : S2} {hq0 : q ≠ pt 0} {hq2 : q ≠ pt 2}

/-- **`μ_q` in the neck at the node is a translation up to an exponentially small correction**:
for `q ≠ −e₂` and `z` with `1 + (λ − 1)E(z) ≠ 0`, `λ = λ(χ(q))`,
`χ(μ_q(χ⁻¹ E(z))) = E(z + d(λ) + r(λ, z))`. -/
theorem p1nn_neck_mu (hqn : q ≠ -pt 2) {z : ℂ}
    (hd : 1 + (p1nnLam (nodeU_chart q) - 1) * p1nnE z ≠ 0) :
    nodeU_chart (p1nnMu q hq0 hq2 (nodeU_chart.symm (p1nnE z))) =
      p1nnE (z + p1nnD (p1nnLam (nodeU_chart q)) + p1nnR (p1nnLam (nodeU_chart q)) z) := by
  have hl : p1nnLam (nodeU_chart q) ≠ 0 :=
    p1nnLam_ne_zero (p1nn_chi_ne_zero hqn hq2) (p1nn_chi_ne_one hqn hq0)
  have hd' : 1 + (p1nnLam (nodeU_chart q) - 1) * nodeU_chart (nodeU_chart.symm (p1nnE z)) ≠ 0 := by
    rwa [nodeSa_chi_chi_symm]
  rw [p1nn_mu_of_den hqn (nodeSa_chi_symm_ne _) hd', nodeSa_chi_chi_symm, nodeSa_chi_chi_symm,
    p1nnE_shift hl hd]

end Mu

/-! ## 3. Smoothness and decay -/

section Est

/-- **`r` is complex-analytic in `(λ, z)`** where `1 + (λ − 1)E(z)` lies in the slit plane. -/
theorem p1nn_contDiffAt_R {l₀ z₀ : ℂ}
    (h : 1 + (l₀ - 1) * p1nnE z₀ ∈ Complex.slitPlane) :
    ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => p1nnR p.1 p.2) (l₀, z₀) := by
  have hE : ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => p1nnE p.2) (l₀, z₀) :=
    (contDiffAt_const.mul contDiffAt_snd).cexp
  have hin : ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => 1 + (p.1 - 1) * p1nnE p.2) (l₀, z₀) :=
    contDiffAt_const.add ((contDiffAt_fst.sub contDiffAt_const).mul hE)
  exact ((Complex.contDiffAt_log h (n := ∞)).comp (l₀, z₀) hin).div_const _

/-- **`d ∘ λ` is complex-analytic near `π = i`**, with `d(λ(i)) = 0`. -/
theorem p1nn_contDiffAt_D :
    ContDiffAt ℂ ∞ (fun π : ℂ => p1nnD (p1nnLam π)) Complex.I := by
  have hL : ContDiffAt ℂ ∞ (fun π : ℂ => p1nnLam π) Complex.I :=
    (contDiffAt_id.mul contDiffAt_const).div (contDiffAt_const.mul (contDiffAt_const.sub
      contDiffAt_id)) (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.2
        (fun h => by simpa using congrArg Complex.re h)))
  have hs : p1nnLam Complex.I ∈ Complex.slitPlane := by
    rw [p1nnLam_I]; exact Complex.one_mem_slitPlane
  exact ((Complex.contDiffAt_log hs (n := ∞)).comp Complex.I hL).neg.div_const _

lemma p1nn_D_I : p1nnD (p1nnLam Complex.I) = 0 := by rw [p1nnLam_I, p1nnD_one]

/-- **Exponential decay of the correction**:
`|r(λ, z)| ≤ (3/4π) |λ − 1| e^{−2π Re z}` when `|λ − 1| e^{−2π Re z} ≤ 1/2`. -/
theorem p1nn_norm_R_le {l z : ℂ} (h : ‖l - 1‖ * Real.exp (-2 * Real.pi * z.re) ≤ 1 / 2) :
    ‖p1nnR l z‖ ≤ 3 / (4 * Real.pi) * ‖l - 1‖ * Real.exp (-2 * Real.pi * z.re) := by
  have hpi := Real.pi_pos
  have hu : ‖(l - 1) * p1nnE z‖ = ‖l - 1‖ * Real.exp (-2 * Real.pi * z.re) := by
    rw [norm_mul, p1nn_norm_E]
  have hlog := Complex.norm_log_one_add_half_le_self (z := (l - 1) * p1nnE z) (hu ▸ h)
  have h2 : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [p1nnR, norm_div, h2, div_le_iff₀ (by positivity)]
  rw [hu] at hlog
  calc ‖Complex.log (1 + (l - 1) * p1nnE z)‖ ≤ 3 / 2 * (‖l - 1‖ * Real.exp (-2 * Real.pi * z.re)) :=
        hlog
    _ = 3 / (4 * Real.pi) * ‖l - 1‖ * Real.exp (-2 * Real.pi * z.re) * (2 * Real.pi) := by
        field_simp
        ring

/-- **Witness**: at `q = e₁` (`λ = 1`) the translation and the correction vanish, and the
hypothesis of `p1nn_neck_mu` holds for every `z`. -/
theorem p1nn_neck_witness (z : ℂ) :
    1 + (p1nnLam (nodeU_chart (pt 1)) - 1) * p1nnE z ≠ 0 ∧
      p1nnD (p1nnLam (nodeU_chart (pt 1))) = 0 ∧ p1nnR (p1nnLam (nodeU_chart (pt 1))) z = 0 := by
  rw [nodeU_chart_pt1, p1nnLam_I]
  exact ⟨by simp, p1nnD_one, p1nnR_one z⟩

end Est

end GWMemoir
