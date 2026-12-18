import GWMemoir.P1NN5
import GWMemoir.P1ParMap
import GWMemoir.P1CptFam

/-!
# Two ghost-bubble charts of one stratum: the change of gluing parameter near `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.15 (the
change of gluing parameter `a ↦ a′` in the transitions between charts of the same type), for the
ghost-bubble charts `N_s(c)`, `N_s(c')` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

By `GWMemoir.p1nn_tau_ne_spec`, for `q = (a, η)`, `a ≠ 0`, in the overlap, `τ(q) = (a′, η′)` with
a point `p ≠ e₀, e₂` of the main sphere and `μ_p(χ⁻¹κ(c(a))) = χ⁻¹κ(c(a′))`, `χ = σ₋₁` the chart
centred at the node `e₂` (`χ(e₀) = 1`, `χ(e₁) = i`, `χ(−e₂) = ∞`).  Here `a′` is written as a
`C^∞` function of `(χ(p), a)`, including `a = 0`.

## The Möbius maps `μ_p` in the chart `χ`

`μ_p` fixes `e₀` and `e₂` and maps `e₁` to `p`; in the chart `χ` it is
`m_λ(ζ) = λζ/(1 + (λ − 1)ζ)` with `λ = λ(π) = π(1 − i)/(i(1 − π))`, `π = χ(p)`
(**`p1nn_mu_eq`**, **`p1nn_chi_mu`**, `p1nn_mu_of_den`), through the Möbius maps of
`GWMemoir.NodeSaMfdMob` (`p1nnMAut`) and the uniqueness of Möbius maps with three given values; `λ(i) = 1`.

## The parameter

* `p1nnLamA π w = (−2i/(1 − w²)) · λ/(1 + (λ − 1)κ(w)) · i/(1 + √(1 − m_λ(κ(w))²))`, so that
  `κ⁻¹(m_λ(κ(w))) = w · Λ(π, w)` (`p1nn_kInv_mk`) with the explicit inverse `κ⁻¹` of
  `GWMemoir.P1CptFam`; `Λ(π, 0) = λ(π)` (`p1nnLamA_zero`) and `Λ` is complex-analytic, so `C^∞`,
  near `(π₀, 0)` for `π₀ ≠ 1` (`p1nn_contDiffAt_lamA`).
* **`p1nnApar π a = a′(Λ(π, c(a)), a)`** with `a′(λ, a) = c⁻¹(λ c(a))` of `GWMemoir.P1ParMap`;
  **`p1nn_contDiffAt_apar`**: `C^∞` in `(π, a)` near `(π₀, 0)` for `π₀ ≠ 0, 1`;
  `p1nnApar π 0 = 0` and `p1nnApar π a ≠ 0` for `a ≠ 0` near `(π₀, 0)`.
* **`p1nn_a'_eq`**: if `μ_p(χ⁻¹κ(c(a))) = χ⁻¹κ(c(a′))`, `a, a′ ≠ 0`, `p ≠ −e₂` and
  `‖a′‖ < η` (`sdnl_η`), then `a′ = p1nnApar (χ p) a`.
* **`p1nn_tau_ne_apar`**: for the transition `N_s(c) → N_s(c')`, the gluing parameter of `τ(q)`
  is `p1nnApar (χ p) a(q)` for the point `p` of `p1nn_tau_ne_spec`, when `p ≠ −e₂` and
  `‖a(τ q)‖ < η`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. The Möbius maps `μ_p` in the chart `χ` -/

section Lam

/-- **`λ(π) = π(1 − i)/(i(1 − π))`**: the factor of `μ_p` at the node, `π = χ(p)`. -/
def p1nnLam (π : ℂ) : ℂ := π * (1 - Complex.I) / (Complex.I * (1 - π))

/-- **`m_λ(ζ) = λζ/(1 + (λ − 1)ζ)`**: the Möbius map fixing `0` and `1` with `m_λ'(0) = λ`. -/
def p1nnM (l ζ : ℂ) : ℂ := l * ζ / (1 + (l - 1) * ζ)

variable {π : ℂ}

lemma p1nn_one_sub_ne (h1 : π ≠ 1) : (1 : ℂ) - π ≠ 0 := sub_ne_zero.2 (Ne.symm h1)

lemma p1nnLam_ne_zero (h0 : π ≠ 0) (h1 : π ≠ 1) : p1nnLam π ≠ 0 :=
  div_ne_zero (mul_ne_zero h0 nodeSa_one_sub_I_ne)
    (mul_ne_zero Complex.I_ne_zero (p1nn_one_sub_ne h1))

lemma p1nnLam_I : p1nnLam Complex.I = 1 :=
  div_self (mul_ne_zero Complex.I_ne_zero nodeSa_one_sub_I_ne)

lemma p1nnLam_eq_one (h1 : π ≠ 1) (h : p1nnLam π = 1) : π = Complex.I := by
  rw [p1nnLam, div_eq_one_iff_eq (mul_ne_zero Complex.I_ne_zero (p1nn_one_sub_ne h1))] at h
  linear_combination h

lemma p1nnLam_mul_I (h1 : π ≠ 1) : p1nnLam π * Complex.I = π * (1 - Complex.I) / (1 - π) := by
  have hD := p1nn_one_sub_ne h1
  unfold p1nnLam
  field_simp

lemma p1nnLam_den_I (h1 : π ≠ 1) :
    1 + (p1nnLam π - 1) * Complex.I = (1 - Complex.I) / (1 - π) := by
  have hD := p1nn_one_sub_ne h1
  have e : 1 + (p1nnLam π - 1) * Complex.I = p1nnLam π * Complex.I + (1 - Complex.I) := by ring
  rw [e, p1nnLam_mul_I h1]
  field_simp
  ring

lemma p1nnM_one {l : ℂ} (hl : l ≠ 0) : p1nnM l 1 = 1 := by
  unfold p1nnM; rw [mul_one, show 1 + (l - 1) * 1 = l by ring, div_self hl]

lemma p1nnM_I (h1 : π ≠ 1) : p1nnM (p1nnLam π) Complex.I = π := by
  have hD := p1nn_one_sub_ne h1
  unfold p1nnM
  rw [p1nnLam_den_I h1, p1nnLam_mul_I h1]
  field_simp [nodeSa_one_sub_I_ne]

lemma p1nnM_zero (l : ℂ) : p1nnM l 0 = 0 := by simp [p1nnM]

lemma p1nnM_one_left (ζ : ℂ) : p1nnM 1 ζ = ζ := by simp [p1nnM]

end Lam

section Aut

variable {l : ℂ}

lemma p1nn_r_ne (hl1 : l ≠ 1) : l - 1 ≠ 0 := sub_ne_zero.2 hl1

lemma p1nn_det_ne (hl0 : l ≠ 0) : l * 1 - 0 * (l - 1) ≠ 0 := by simpa using hl0

/-- **`m_λ` as a holomorphic automorphism of `S²`** (`λ ≠ 0, 1`), the Möbius map of
`(λ, 0, λ − 1, 1)` of `GWMemoir.NodeSaMfdMob`. -/
def p1nnMAut (hl0 : l ≠ 0) (hl1 : l ≠ 1) : HolAutS2 where
  φ := nodeSaMfd_mobD (p1nn_r_ne hl1) (p1nn_det_ne hl0)
  ψ := (nodeSaMfd_mobD (p1nn_r_ne hl1) (p1nn_det_ne hl0)).symm
  smooth_φ := (nodeSaMfd_mobD (p1nn_r_ne hl1) (p1nn_det_ne hl0)).contMDiff
  smooth_ψ := (nodeSaMfd_mobD (p1nn_r_ne hl1) (p1nn_det_ne hl0)).symm.contMDiff
  left y := (nodeSaMfd_mobD (p1nn_r_ne hl1) (p1nn_det_ne hl0)).symm_apply_apply y
  right y := (nodeSaMfd_mobD (p1nn_r_ne hl1) (p1nn_det_ne hl0)).apply_symm_apply y
  holo y v := (congrArg (fun L => L v)
    (nodeSaMfd_mob_smooth (p1nn_r_ne hl1) (p1nn_det_ne hl0) y).2).symm

lemma p1nnMAut_φ (hl0 : l ≠ 0) (hl1 : l ≠ 1) (y : S2) :
    (p1nnMAut hl0 hl1).φ y = nodeSaMfd_mob l 0 (l - 1) 1 y := rfl

lemma p1nn_mob_val (hl1 : l ≠ 1) {ζ : ℂ} (hζ : 1 + (l - 1) * ζ ≠ 0) :
    nodeSaMfd_mob l 0 (l - 1) 1 (nodeU_chart.symm ζ) = nodeU_chart.symm (p1nnM l ζ) := by
  have hne : nodeU_chart (nodeU_chart.symm ζ) ≠ -1 / (l - 1) := by
    rw [nodeSa_chi_chi_symm]
    intro h
    apply hζ
    rw [h]
    field_simp [p1nn_r_ne hl1]
    ring
  rw [nodeSaMfd_mob_of (nodeSa_chi_symm_ne ζ) hne, nodeSa_chi_chi_symm]
  congr 1
  unfold nodeSaMfd_F p1nnM
  congr 1 <;> ring

end Aut

section Mu

variable {q : S2} {hq0 : q ≠ pt 0} {hq2 : q ≠ pt 2}

lemma p1nn_chi_ne_one (hqn : q ≠ -pt 2) (hq0 : q ≠ pt 0) : nodeU_chart q ≠ 1 := by
  intro h
  apply hq0
  rw [← nodeSa_chi_symm_chi hqn, h, nodeSa_chi_symm_one]

lemma p1nn_chi_ne_zero (hqn : q ≠ -pt 2) (hq2 : q ≠ pt 2) : nodeU_chart q ≠ 0 :=
  fun h => hq2 ((nodeSa_chi_eq_zero_iff hqn).1 h)

/-- **`μ_q` is the Möbius map `m_λ` in the chart `χ`**, `λ = λ(χ(q))`, for `q ≠ e₁, −e₂`. -/
theorem p1nn_mu_eq (hqn : q ≠ -pt 2) (hq1 : q ≠ pt 1) :
    p1nnMu q hq0 hq2 = nodeSaMfd_mob (p1nnLam (nodeU_chart q)) 0
      (p1nnLam (nodeU_chart q) - 1) 1 := by
  have h1 := p1nn_chi_ne_one hqn hq0
  have h0 := p1nn_chi_ne_zero hqn hq2
  have hl0 := p1nnLam_ne_zero h0 h1
  have hl1 : p1nnLam (nodeU_chart q) ≠ 1 := fun h =>
    hq1 ((nodeSa_chi_eq_I_iff hqn).1 (p1nnLam_eq_one h1 h))
  refine (p1Mob_unique (p1nnConf q hq0 hq2) (p1nnMAut hl0 hl1) fun i => ?_).symm
  rw [p1nnMAut_φ]
  fin_cases i
  · change nodeSaMfd_mob _ 0 _ 1 (pt 0) = pt 0
    have e := p1nn_mob_val hl1 (ζ := 1) (by rw [mul_one, add_sub_cancel]; exact hl0)
    rwa [nodeSa_chi_symm_one, p1nnM_one hl0, nodeSa_chi_symm_one] at e
  · change nodeSaMfd_mob _ 0 _ 1 (pt 1) = q
    have e := p1nn_mob_val hl1 (ζ := Complex.I) (by
      rw [p1nnLam_den_I h1]
      exact div_ne_zero nodeSa_one_sub_I_ne (p1nn_one_sub_ne h1))
    rwa [nodeSa_chi_symm_I, p1nnM_I h1, nodeSa_chi_symm_chi hqn] at e
  · change nodeSaMfd_mob _ 0 _ 1 (pt 2) = pt 2
    have e := p1nn_mob_val hl1 (ζ := 0) (by simp)
    rwa [nodeSa_chi_symm_zero, p1nnM_zero, nodeSa_chi_symm_zero] at e

/-- **`μ_q` in the chart `χ`**: for `y ≠ −e₂` with `μ_q(y) ≠ −e₂`,
`χ(μ_q(y)) = m_λ(χ(y))`, `λ = λ(χ(q))`, and `1 + (λ − 1)χ(y) ≠ 0`. -/
theorem p1nn_chi_mu (hqn : q ≠ -pt 2) {y : S2} (hy : y ≠ -pt 2)
    (hμ : p1nnMu q hq0 hq2 y ≠ -pt 2) :
    1 + (p1nnLam (nodeU_chart q) - 1) * nodeU_chart y ≠ 0 ∧
      nodeU_chart (p1nnMu q hq0 hq2 y) = p1nnM (p1nnLam (nodeU_chart q)) (nodeU_chart y) := by
  by_cases hq1 : q = pt 1
  · subst hq1
    rw [nodeU_chart_pt1, p1nnLam_I, sub_self, zero_mul, add_zero, p1nnM_one_left]
    refine ⟨one_ne_zero, ?_⟩
    rw [p1nnMu_one]
  have h1 := p1nn_chi_ne_one hqn hq0
  have h0 := p1nn_chi_ne_zero hqn hq2
  have hl1 : p1nnLam (nodeU_chart q) ≠ 1 := fun h =>
    hq1 ((nodeSa_chi_eq_I_iff hqn).1 (p1nnLam_eq_one h1 h))
  have hd : 1 + (p1nnLam (nodeU_chart q) - 1) * nodeU_chart y ≠ 0 := by
    intro hz
    apply hμ
    rw [p1nn_mu_eq hqn hq1]
    refine nodeSaMfd_mob_pole hy ?_
    field_simp [p1nn_r_ne hl1]
    linear_combination hz
  refine ⟨hd, ?_⟩
  rw [p1nn_mu_eq hqn hq1, ← nodeSa_chi_symm_chi hy, p1nn_mob_val hl1 hd, nodeSa_chi_chi_symm,
    nodeSa_chi_chi_symm]

/-- **`μ_q` in the chart `χ`, from the denominator**: for `y ≠ −e₂` with
`1 + (λ − 1)χ(y) ≠ 0`, `μ_q(y) = χ⁻¹(m_λ(χ(y)))`, so `μ_q(y) ≠ −e₂`. -/
theorem p1nn_mu_of_den (hqn : q ≠ -pt 2) {y : S2} (hy : y ≠ -pt 2)
    (hd : 1 + (p1nnLam (nodeU_chart q) - 1) * nodeU_chart y ≠ 0) :
    p1nnMu q hq0 hq2 y = nodeU_chart.symm (p1nnM (p1nnLam (nodeU_chart q)) (nodeU_chart y)) := by
  by_cases hq1 : q = pt 1
  · subst hq1
    rw [nodeU_chart_pt1, p1nnLam_I, p1nnM_one_left, p1nnMu_one, nodeSa_chi_symm_chi hy]
  have h1 := p1nn_chi_ne_one hqn hq0
  have hl1 : p1nnLam (nodeU_chart q) ≠ 1 := fun h =>
    hq1 ((nodeSa_chi_eq_I_iff hqn).1 (p1nnLam_eq_one h1 h))
  rw [p1nn_mu_eq hqn hq1, ← nodeSa_chi_symm_chi hy, p1nn_mob_val hl1 hd, nodeSa_chi_chi_symm]

end Mu

/-! ## 2. The change of gluing parameter -/

section Par

/-- `k₁(w) = −2i/(1 − w²)`, so that `κ(w) = w k₁(w)`. -/
def p1nnK1 (w : ℂ) : ℂ := -2 * Complex.I / (1 - w ^ 2)

lemma p1nn_kappa_eq (w : ℂ) : nodeSa_kappa w = w * p1nnK1 w := by
  unfold nodeSa_kappa p1nnK1; ring

/-- `m_λ(κ(w))`, `λ = λ(π)`. -/
def p1nnMk (π w : ℂ) : ℂ := p1nnM (p1nnLam π) (nodeSa_kappa w)

/-- **`Λ(π, w) = k₁(w) · λ/(1 + (λ − 1)κ(w)) · i/(1 + √(1 − m_λ(κ(w))²))`**, the factor with
`κ⁻¹(m_λ(κ(w))) = w Λ(π, w)`. -/
def p1nnLamA (π w : ℂ) : ℂ :=
  p1nnK1 w * (p1nnLam π / (1 + (p1nnLam π - 1) * nodeSa_kappa w)) *
    (Complex.I / (1 + p1cfSq (1 - p1nnMk π w ^ 2)))

/-- **`κ⁻¹(m_λ(κ(w))) = w Λ(π, w)`**, with the explicit `κ⁻¹` of `GWMemoir.P1CptFam`. -/
theorem p1nn_kInv_mk (π w : ℂ) : p1cfKInv (p1nnMk π w) = w * p1nnLamA π w := by
  unfold p1cfKInv p1nnLamA
  generalize p1cfSq (1 - p1nnMk π w ^ 2) = S
  unfold p1nnMk p1nnM
  rw [p1nn_kappa_eq]
  ring

lemma p1nn_kappa_zero : nodeSa_kappa 0 = 0 := by simp [nodeSa_kappa]

lemma p1nn_sq_one : p1cfSq 1 = 1 := by simp [p1cfSq]

/-- **`Λ(π, 0) = λ(π)`.** -/
theorem p1nnLamA_zero (π : ℂ) : p1nnLamA π 0 = p1nnLam π := by
  have hM : p1nnMk π 0 = 0 := by rw [p1nnMk, p1nn_kappa_zero, p1nnM_zero]
  rw [p1nnLamA, hM, p1nn_kappa_zero, p1nnK1]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, div_one, mul_zero,
    add_zero, p1nn_sq_one]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **`Λ` is complex-analytic near `(π₀, 0)`**, `π₀ ≠ 1`. -/
theorem p1nn_contDiffAt_lamA {π₀ : ℂ} (h1 : π₀ ≠ 1) :
    ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => p1nnLamA p.1 p.2) (π₀, 0) := by
  have hs : ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => p.2) (π₀, 0) := contDiffAt_snd
  have hf : ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => p.1) (π₀, 0) := contDiffAt_fst
  have hw2 : ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => 1 - p.2 ^ 2) (π₀, 0) :=
    contDiffAt_const.sub (hs.pow 2)
  have hw2' : (fun p : ℂ × ℂ => 1 - p.2 ^ 2) (π₀, 0) ≠ 0 := by simp
  have hK1 : ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => p1nnK1 p.2) (π₀, 0) :=
    contDiffAt_const.div hw2 hw2'
  have hκ : ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => nodeSa_kappa p.2) (π₀, 0) :=
    (contDiffAt_const.mul hs).div hw2 hw2'
  have hL : ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => p1nnLam p.1) (π₀, 0) :=
    (hf.mul contDiffAt_const).div (contDiffAt_const.mul (contDiffAt_const.sub hf))
      (mul_ne_zero Complex.I_ne_zero (p1nn_one_sub_ne h1))
  have hd1 : ContDiffAt ℂ ∞
      (fun p : ℂ × ℂ => 1 + (p1nnLam p.1 - 1) * nodeSa_kappa p.2) (π₀, 0) :=
    contDiffAt_const.add ((hL.sub contDiffAt_const).mul hκ)
  have hd1' : (fun p : ℂ × ℂ => 1 + (p1nnLam p.1 - 1) * nodeSa_kappa p.2) (π₀, 0) ≠ 0 := by
    simp [p1nn_kappa_zero]
  have hQ : ContDiffAt ℂ ∞
      (fun p : ℂ × ℂ => p1nnLam p.1 / (1 + (p1nnLam p.1 - 1) * nodeSa_kappa p.2)) (π₀, 0) :=
    hL.div hd1 hd1'
  have hMk : ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => p1nnMk p.1 p.2) (π₀, 0) :=
    (hL.mul hκ).div hd1 hd1'
  have hMk0 : p1nnMk π₀ 0 = 0 := by rw [p1nnMk, p1nn_kappa_zero, p1nnM_zero]
  have hin : ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => 1 - p1nnMk p.1 p.2 ^ 2) (π₀, 0) :=
    contDiffAt_const.sub (hMk.pow 2)
  have hslit : (fun p : ℂ × ℂ => 1 - p1nnMk p.1 p.2 ^ 2) (π₀, 0) ∈ Complex.slitPlane := by
    simp only [hMk0]
    norm_num
  have hlog := (Complex.contDiffAt_log hslit (n := ∞)).comp (π₀, 0) hin
  have hsq : ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => p1cfSq (1 - p1nnMk p.1 p.2 ^ 2)) (π₀, 0) :=
    (hlog.div_const 2).cexp
  have hd2' : (fun p : ℂ × ℂ => 1 + p1cfSq (1 - p1nnMk p.1 p.2 ^ 2)) (π₀, 0) ≠ 0 := by
    simp only [hMk0]
    norm_num [p1nn_sq_one]
  exact (hK1.mul hQ).mul (contDiffAt_const.div (contDiffAt_const.add hsq) hd2')

/-- **The change of gluing parameter `a′(π, a) = c⁻¹(Λ(π, c(a)) c(a))`**, `0` at `a = 0`
(`GWMemoir.P1ParMap`). -/
def p1nnApar (π a : ℂ) : ℂ := p1pm (p1nnLamA π (sdnl_cZ a)) a

lemma p1nnApar_zero (π : ℂ) : p1nnApar π 0 = 0 := p1pm_zero _

lemma p1nn_mem_dom {π₀ : ℂ} (h0 : π₀ ≠ 0) (h1 : π₀ ≠ 1) :
    (p1nnLamA π₀ (sdnl_cZ 0), (0 : ℂ)) ∈ p1pmDom := by
  rw [sdnl_cZ_zero, p1nnLamA_zero]
  exact ⟨p1nnLam_ne_zero h0 h1, by simp [sdnl_cZ_zero, p1pm_η_pos]⟩

lemma p1nn_contDiffAt_inner {π₀ : ℂ} (h1 : π₀ ≠ 1) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (p1nnLamA p.1 (sdnl_cZ p.2), p.2)) (π₀, 0) := by
  refine ContDiffAt.prodMk ?_ contDiffAt_snd
  have hL := (p1nn_contDiffAt_lamA h1).restrict_scalars ℝ
  rw [← sdnl_cZ_zero] at hL
  have hin : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (p.1, sdnl_cZ p.2)) (π₀, 0) :=
    contDiffAt_fst.prodMk (sdnl_contDiff_cZ.contDiffAt.comp _ contDiffAt_snd)
  exact hL.comp (π₀, 0) hin

/-- **`a′` is `C^∞` in `(π, a)` near `(π₀, 0)`**, `π₀ ≠ 0, 1`, including `a = 0`. -/
theorem p1nn_contDiffAt_apar {π₀ : ℂ} (h0 : π₀ ≠ 0) (h1 : π₀ ≠ 1) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p1nnApar p.1 p.2) (π₀, 0) := by
  have hg : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p1pm p.1 p.2) (p1nnLamA π₀ (sdnl_cZ 0), (0 : ℂ)) :=
    p1pm_contDiffOn.contDiffAt (p1pm_isOpen_dom.mem_nhds (p1nn_mem_dom h0 h1))
  exact hg.comp (π₀, 0) (p1nn_contDiffAt_inner h1)

/-- **Near `(π₀, 0)` the pair `(Λ(π, c(a)), a)` lies in the domain of `a′(λ, a)`**, so
`a′(π, a) ≠ 0` for `a ≠ 0` and `c(a′(π, a)) = Λ(π, c(a)) c(a)`. -/
theorem p1nn_apar_eventually {π₀ : ℂ} (h0 : π₀ ≠ 0) (h1 : π₀ ≠ 1) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (π₀, 0), (p1nnLamA p.1 (sdnl_cZ p.2), p.2) ∈ p1pmDom ∧
      (p.2 ≠ 0 → p1nnApar p.1 p.2 ≠ 0) ∧
      sdnl_cZ (p1nnApar p.1 p.2) = p1nnLamA p.1 (sdnl_cZ p.2) * sdnl_cZ p.2 := by
  have hc := (p1nn_contDiffAt_inner h1).continuousAt
  filter_upwards [hc.preimage_mem_nhds (p1pm_isOpen_dom.mem_nhds (p1nn_mem_dom h0 h1))]
    with p hp
  exact ⟨hp, fun ha => (p1pm_spec hp ha).1, p1pm_cZ hp⟩

/-- **The change of gluing parameter of a transition near `a = 0`**: if
`μ_p(χ⁻¹κ(c(a))) = χ⁻¹κ(c(a′))` with `a, a′ ≠ 0`, `p ≠ −e₂` and `‖a′‖ < η`, then
`a′ = a′(χ(p), a)`. -/
theorem p1nn_a'_eq {p : S2} {hp0 : p ≠ pt 0} {hp2 : p ≠ pt 2} (hpn : p ≠ -pt 2) {a a' : ℂ}
    (ha : a ≠ 0) (ha' : a' ≠ 0) (hη : ‖a'‖ < sdnl_η)
    (hk : p1nnMu p hp0 hp2 (nodeU_chart.symm (nodeSa_kappa (nodeSa_c a))) =
      nodeU_chart.symm (nodeSa_kappa (nodeSa_c a'))) :
    a' = p1nnApar (nodeU_chart p) a := by
  have hμ : p1nnMu p hp0 hp2 (nodeU_chart.symm (nodeSa_kappa (nodeSa_c a))) ≠ -pt 2 :=
    hk ▸ nodeSa_chi_symm_ne _
  obtain ⟨-, hχ⟩ := p1nn_chi_mu hpn (nodeSa_chi_symm_ne _) hμ
  rw [hk] at hχ
  simp only [nodeSa_chi_chi_symm] at hχ
  have ha'4 : ‖nodeSa_c a'‖ < 1 / 4 :=
    nodeSa_norm_c_lt ha' (by linarith [sdnl_η_lt])
  have hc' : nodeSa_c a' = nodeSa_c a * p1nnLamA (nodeU_chart p) (nodeSa_c a) := by
    rw [← p1cf_kInv_kappa ha'4, hχ]
    exact p1nn_kInv_mk _ _
  have hdom : (p1nnLamA (nodeU_chart p) (sdnl_cZ a), a) ∈ p1pmDom := by
    refine ⟨?_, ?_⟩
    · change p1nnLamA (nodeU_chart p) (sdnl_cZ a) ≠ 0
      rw [sdnl_cZ_eq ha]
      exact fun h => nodeSa_c_ne_zero a' (by rw [hc', h, mul_zero])
    · change ‖p1nnLamA (nodeU_chart p) (sdnl_cZ a) * sdnl_cZ a‖ < sdnl_η
      rw [sdnl_cZ_eq ha, mul_comm, ← hc']
      exact lt_of_le_of_lt (sdnl_norm_c_le ha') hη
  symm
  refine (p1pm_eq_iff hdom).2 ?_
  rw [sdnl_cZ_eq ha', sdnl_cZ_eq ha, hc', mul_comm]

/-- **The hypotheses of `p1nn_a'_eq` are satisfiable**: `p = e₁` (`μ_{e₁} = id`) and
`a = a′ = η/2`. -/
theorem p1nn_a'_eq_witness :
    ∃ (p : S2) (hp0 : p ≠ pt 0) (hp2 : p ≠ pt 2) (a a' : ℂ), p ≠ -pt 2 ∧ a ≠ 0 ∧ a' ≠ 0 ∧
      ‖a'‖ < sdnl_η ∧ p1nnMu p hp0 hp2 (nodeU_chart.symm (nodeSa_kappa (nodeSa_c a))) =
        nodeU_chart.symm (nodeSa_kappa (nodeSa_c a')) := by
  have hη := p1pm_η_pos
  have hn : ‖((sdnl_η / 2 : ℝ) : ℂ)‖ = sdnl_η / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hne : ((sdnl_η / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [ne_eq, Complex.ofReal_eq_zero]; positivity
  exact ⟨pt 1, p1nn_pt01.symm, p1nn_pt12, _, _, pt_ne_neg 1, hne, hne,
    by rw [hn]; linarith, p1nnMu_one _⟩

end Par

/-! ## 3. The gluing parameter of the transition -/

section Pair

variable {c c' : p1Conf3} {r r' : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h' : P1NFRad hA δ h0 hmono hD c' r') (hS' : P1NPSig hA δ h0 hmono hD r')
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  (hN' : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h' ⊆ ⋃ i, Ob i)

local notation "Φ₁" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φ₂" => p1nstN s h' hS' h1 hN' (haut := haut)

/-- **The gluing parameter of `τ(q)` over `a ≠ 0`**: for `q = (a, η)`, `a ≠ 0`, in the overlap,
the point `p` of `p1nn_tau_ne_spec` gives `a(τ q) = a′(χ(p), a)` whenever `p ≠ −e₂` and
`‖a(τ q)‖ < η`. -/
theorem p1nn_tau_ne_apar {q : (Φ₁).O} (hq : q ∈ p1nstV Φ₁ Φ₂) (ha : q.down.1.1 ≠ 0) :
    (p1nstTau Φ₁ Φ₂ q).down.1.1 ≠ 0 ∧
      ∃ (p : S2) (hp0 : p ≠ pt 0) (hp2 : p ≠ pt 2),
        p1nnMu p hp0 hp2 (nodeU_chart.symm (nodeSa_kappa (nodeSa_c q.down.1.1))) =
          nodeU_chart.symm (nodeSa_kappa (nodeSa_c (p1nstTau Φ₁ Φ₂ q).down.1.1)) ∧
        (∀ y, p1nnUSa c' β (p1nstTau Φ₁ Φ₂ q).down.1.1 (p1nstTau Φ₁ Φ₂ q).down.1.2
          (p1nnMu p hp0 hp2 y) = p1nnUSa c β q.down.1.1 q.down.1.2 y) ∧
        p1nnUSa c β q.down.1.1 q.down.1.2 (p1MobInv (p1nnConf p hp0 hp2) (-pt 2)) =
          p1Pt c' 1 ∧
        (p ≠ -pt 2 → ‖(p1nstTau Φ₁ Φ₂ q).down.1.1‖ < sdnl_η →
          (p1nstTau Φ₁ Φ₂ q).down.1.1 = p1nnApar (nodeU_chart p) q.down.1.1) := by
  obtain ⟨ha', p, hp0, hp2, hk, hrel, hsig⟩ :=
    p1nn_tau_ne_spec s h hS h' hS' h1 hN hN' hq ha
  exact ⟨ha', p, hp0, hp2, hk, hrel, hsig, fun hpn hη => p1nn_a'_eq hpn ha ha' hη hk⟩

end Pair

end GWMemoir
