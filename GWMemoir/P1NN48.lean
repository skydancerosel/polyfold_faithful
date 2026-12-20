import GWMemoir.P1NN47

/-!
# Two ghost-bubble charts of one stratum: the Möbius parameter of the transition across `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.15 (the
implicit functions `λ(a, η)` and `a′(a, η)` of the transitions between charts of the same type),
for the ghost-bubble charts `N_s(c)`, `N_s(c')` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

For `q = (a, η)`, `a ≠ 0`, in the overlap, `GWMemoir.p1nn_tau_ne_spec` gives a point
`p ≠ e₀, e₂` with `μ_p(χ⁻¹κ(c(a))) = χ⁻¹κ(c(a′))` and `u_q(μ_p⁻¹(−e₂)) = c'₁`.  When the
solution of `u_q(w) = c'₁` is `w = Ψ_a(Q)` (`Ψ_a = M_{c(a)}` on the main region, `nodeSa_mob`),
`μ_p(Ψ_a Q) = −e₂`.  Here `χ(p)` and `a′` are written as `C^∞` functions of `(a, χ(Q))`, including
`a = 0`.

* **`p1nc_lf_den_zero`**: `μ_p(y) = −e₂`, `y ≠ −e₂` gives `1 + (λ − 1)χ(y) = 0`,
  `λ = λ(χ p)` (`GWMemoir.p1nnLam`), so `λ = 1 − 1/χ(y)`.
* `p1ncLfLam c z = 1 − (1 − c)(z − i)/((1 − i)(z − c))`: `1 − 1/M_c(z)` with
  `M_c = nodeSa_M c`; **`p1nc_lf_lam_mob`**: `1 − 1/χ(nodeSa_mob c (χ⁻¹ z)) = p1ncLfLam c z`.
* `p1ncLfPi c z = m_λ(i)` with `λ = p1ncLfLam c z` (`p1nnM`); `p1nnLam (m_λ(i)) = λ`
  (`p1nc_lam_m_I`).
* **`p1nc_lf_chi_p`**: under `μ_p(nodeSa_mob c (χ⁻¹ z)) = −e₂` and `1 + (λ − 1)i ≠ 0`,
  `χ(p) = p1ncLfPi c z` and `p ≠ −e₂`.
* **`p1ncLfA a z = p1nnApar (p1ncLfPi (c(a)) z) a`** (`c(a) = sdnl_cZ a`, `c(0) = 0`);
  **`p1nc_contDiffAt_lfA`**: `C^∞` in `(a, z)` near `(0, z₀)`, and **`p1nc_contDiffAt_lfA_comp`**:
  `C^∞` in `(a, v)` for `z = Z(v)`, `Z` smooth.
* **`p1nc_lf_apar`**: the gluing parameter `a′` of the transition is `p1ncLfA a (χ Q)`.
* **`p1nc_lfLam_zero`**: at `a = 0`, `p1ncLfLam 0 z = 1/λ(z)`: the Möbius map `μ_{P(0, z)}` is
  `μ_{χ⁻¹ z}⁻¹` in the chart `χ`, matching the transition over `a = 0` (`p1nn_tau_zero_q0`,
  `u_{τ q} = u_q ∘ μ_Q`) through `Ψ_0 = M_0 = m_{1+i}` (`p1nc_M_zero`), which commutes with
  every `m_λ` (`p1nc_m_comm`).
* Witnesses: `p1nc_lf_pt_witness` (`z₀ = i`, `λ₀ = 1`, `π₀ = i`), the hypotheses of the
  smoothness statements at `z₀ = i`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. The pole of `μ_p` -/

section Pole

variable {p : S2} {hp0 : p ≠ pt 0} {hp2 : p ≠ pt 2}

/-- **`μ_p(y) = −e₂` forces `1 + (λ − 1)χ(y) = 0`**, `λ = λ(χ p)`, for `p, y ≠ −e₂`. -/
theorem p1nc_lf_den_zero (hpn : p ≠ -pt 2) {y : S2} (hy : y ≠ -pt 2)
    (hμ : p1nnMu p hp0 hp2 y = -pt 2) :
    1 + (p1nnLam (nodeU_chart p) - 1) * nodeU_chart y = 0 := by
  by_contra hd
  rw [p1nn_mu_of_den hpn hy hd] at hμ
  exact nodeSa_chi_symm_ne _ hμ

/-- **`p ≠ −e₂` when `μ_p(y) = −e₂` with `y ≠ e₁`** (`μ_{−e₂}(e₁) = −e₂`). -/
theorem p1nc_lf_p_ne {y : S2} (hy1 : y ≠ pt 1) (hμ : p1nnMu p hp0 hp2 y = -pt 2) :
    p ≠ -pt 2 := by
  intro hp
  apply hy1
  refine p1Mob_injective (p1nnConf p hp0 hp2) ?_
  change p1nnMu p hp0 hp2 y = p1nnMu p hp0 hp2 (pt 1)
  rw [hμ, p1nnMu_e1, hp]

end Pole

/-! ## 2. The factor `λ` as a function of `(c, z)` -/

section Lam

/-- **`λ(c, z) = 1 − (1 − c)(z − i)/((1 − i)(z − c))`** `= 1 − 1/M_c(z)`. -/
def p1ncLfLam (c z : ℂ) : ℂ := 1 - (1 - c) * (z - Complex.I) / ((1 - Complex.I) * (z - c))

/-- **`π(c, z) = m_λ(i)`**, `λ = λ(c, z)`: the chart value `χ(p)` of the Möbius parameter. -/
def p1ncLfPi (c z : ℂ) : ℂ := p1nnM (p1ncLfLam c z) Complex.I

/-- The denominator `1 + (λ − 1)i` of `m_λ(i)`. -/
def p1ncLfDen (c z : ℂ) : ℂ := 1 + (p1ncLfLam c z - 1) * Complex.I

lemma p1nc_inv_M {c z : ℂ} (hc1 : c ≠ 1) (hzI : z ≠ Complex.I) (hzc : z ≠ c) :
    (nodeSa_M c z)⁻¹ = (1 - c) * (z - Complex.I) / ((1 - Complex.I) * (z - c)) := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
  have h2 : z - Complex.I ≠ 0 := sub_ne_zero.2 hzI
  have h3 : z - c ≠ 0 := sub_ne_zero.2 hzc
  unfold nodeSa_M
  rw [inv_div]

/-- **`1 − 1/χ(M_c(χ⁻¹ z)) = λ(c, z)`** for `z ≠ i, c` and `c ≠ 1`. -/
theorem p1nc_lf_lam_mob {c z : ℂ} (hc1 : c ≠ 1) (hzI : z ≠ Complex.I) (hzc : z ≠ c) :
    1 - (nodeU_chart (nodeSa_mob c (nodeU_chart.symm z)))⁻¹ = p1ncLfLam c z := by
  have hz1 : nodeU_chart.symm z ≠ pt 1 := by
    intro h
    apply hzI
    rw [← nodeSa_chi_chi_symm z, h, nodeU_chart_pt1]
  rw [nodeSa_mob_of (nodeSa_chi_symm_ne z) hz1, nodeSa_chi_chi_symm, nodeSa_chi_chi_symm,
    p1nc_inv_M hc1 hzI hzc, p1ncLfLam]

/-- **`λ(m_λ(i)) = λ`** when `1 + (λ − 1)i ≠ 0`. -/
theorem p1nc_lam_m_I {l : ℂ} (hD : 1 + (l - 1) * Complex.I ≠ 0) :
    p1nnLam (p1nnM l Complex.I) = l := by
  have hI := nodeSa_one_sub_I_ne
  have h1 : (1 : ℂ) - l * Complex.I / (1 + (l - 1) * Complex.I) =
      (1 - Complex.I) / (1 + (l - 1) * Complex.I) := by
    rw [eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    ring
  unfold p1nnLam p1nnM
  rw [h1]
  generalize 1 + (l - 1) * Complex.I = D at hD ⊢
  field_simp

lemma p1nc_m_I_ne_one {l : ℂ} (hD : 1 + (l - 1) * Complex.I ≠ 0) : p1nnM l Complex.I ≠ 1 := by
  unfold p1nnM
  rw [Ne, div_eq_one_iff_eq hD]
  intro h
  apply nodeSa_one_sub_I_ne
  linear_combination -h

lemma p1nc_m_I_ne_zero {l : ℂ} (hl : l ≠ 0) (hD : 1 + (l - 1) * Complex.I ≠ 0) :
    p1nnM l Complex.I ≠ 0 := by
  unfold p1nnM
  exact div_ne_zero (mul_ne_zero hl Complex.I_ne_zero) hD

/-- **`λ(0, z) = 1/λ(z)`**: at `a = 0` the Möbius parameter is inverse to `μ_{χ⁻¹ z}`. -/
theorem p1nc_lfLam_zero {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    p1ncLfLam 0 z = (p1nnLam z)⁻¹ := by
  have hI := nodeSa_one_sub_I_ne
  have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
  unfold p1ncLfLam p1nnLam
  rw [inv_div]
  field_simp
  ring_nf

/-- **`Ψ_0 = M_0 = m_{1 + i}`** in the chart `χ`. -/
theorem p1nc_M_zero (z : ℂ) : nodeSa_M 0 z = p1nnM (1 + Complex.I) z := by
  have h1I : (1 : ℂ) + Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hI := nodeSa_one_sub_I_ne
  have key : 1 + (1 + Complex.I - 1) * z =
      (1 + Complex.I) * (z - Complex.I) / (1 - Complex.I) := by
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  unfold nodeSa_M p1nnM
  rw [key, div_div_eq_mul_div, show (1 + Complex.I) * z * (1 - Complex.I) =
    (1 + Complex.I) * ((1 - Complex.I) * z) by ring, mul_div_mul_left _ _ h1I, sub_zero, sub_zero,
    one_mul]

/-- **`m_λ ∘ m_{λ'} = m_{λλ'}`** (the maps fixing `0` and `1` form a commutative group). -/
theorem p1nc_m_mul (l l' ζ : ℂ) (hD : 1 + (l' - 1) * ζ ≠ 0) :
    p1nnM l (p1nnM l' ζ) = p1nnM (l * l') ζ := by
  unfold p1nnM
  have e : 1 + (l - 1) * (l' * ζ / (1 + (l' - 1) * ζ)) =
      (1 + (l * l' - 1) * ζ) / (1 + (l' - 1) * ζ) := by
    rw [eq_div_iff hD, add_mul, mul_assoc, div_mul_cancel₀ _ hD]
    ring
  rw [e]
  by_cases hE : 1 + (l * l' - 1) * ζ = 0
  · rw [hE, zero_div, div_zero, div_zero]
  · rw [mul_div_assoc', div_div_div_cancel_right₀ hD, mul_assoc]

/-- **The maps `m_λ` commute.** -/
theorem p1nc_m_comm (l l' ζ : ℂ) (h1 : 1 + (l' - 1) * ζ ≠ 0) (h2 : 1 + (l - 1) * ζ ≠ 0) :
    p1nnM l (p1nnM l' ζ) = p1nnM l' (p1nnM l ζ) := by
  rw [p1nc_m_mul _ _ _ h1, p1nc_m_mul _ _ _ h2, mul_comm]

lemma p1nc_lfLam_I (c : ℂ) : p1ncLfLam c Complex.I = 1 := by simp [p1ncLfLam]

lemma p1nc_lfDen_I (c : ℂ) : p1ncLfDen c Complex.I = 1 := by simp [p1ncLfDen, p1nc_lfLam_I]

lemma p1nc_lfPi_I (c : ℂ) : p1ncLfPi c Complex.I = Complex.I := by
  rw [p1ncLfPi, p1nc_lfLam_I, p1nnM_one_left]

end Lam

/-! ## 3. The Möbius parameter -/

section Par

variable {p : S2} {hp0 : p ≠ pt 0} {hp2 : p ≠ pt 2}

/-- `μ_p(−e₂) = −e₂` forces `p = e₁`. -/
theorem p1nc_mu_neg_fix (hμ : p1nnMu p hp0 hp2 (-pt 2) = -pt 2) : p = pt 1 := by
  by_contra hp1
  have hpn : p ≠ -pt 2 := p1nc_lf_p_ne (Ne.symm (pt_ne_neg 1)) hμ
  rw [p1nn_mu_eq hpn hp1, nodeSaMfd_mob_neg] at hμ
  exact nodeSa_chi_symm_ne _ hμ

/-- **The Möbius parameter**: if `μ_p(M_c(χ⁻¹ z)) = −e₂` (`M_c = nodeSa_mob c`, `Ψ_a` on the
main region for `c = c(a)`), with `c ≠ 1`, `z ≠ c` and `1 + (λ(c, z) − 1)i ≠ 0`, then
`p ≠ −e₂` and `χ(p) = π(c, z)`. -/
theorem p1nc_lf_chi_p {c z : ℂ} (hc1 : c ≠ 1) (hzc : z ≠ c) (hD : p1ncLfDen c z ≠ 0)
    (hμ : p1nnMu p hp0 hp2 (nodeSa_mob c (nodeU_chart.symm z)) = -pt 2) :
    p ≠ -pt 2 ∧ nodeU_chart p = p1ncLfPi c z := by
  by_cases hzI : z = Complex.I
  · subst hzI
    rw [nodeSa_chi_symm_I, nodeSa_mob_pt1] at hμ
    have hp := p1nc_mu_neg_fix hμ
    subst hp
    exact ⟨pt_ne_neg 1, by rw [nodeU_chart_pt1, p1nc_lfPi_I]⟩
  have hz1 : nodeU_chart.symm z ≠ pt 1 := by
    intro h
    apply hzI
    rw [← nodeSa_chi_chi_symm z, h, nodeU_chart_pt1]
  set y := nodeSa_mob c (nodeU_chart.symm z) with hy_def
  have hyn : y ≠ -pt 2 := by
    rw [hy_def, nodeSa_mob_of (nodeSa_chi_symm_ne z) hz1]; exact nodeSa_chi_symm_ne _
  have hlam := p1nc_lf_lam_mob hc1 hzI hzc
  rw [← hy_def] at hlam
  have hy1 : y ≠ pt 1 := by
    intro h
    apply hD
    rw [p1ncLfDen, ← hlam, h, nodeU_chart_pt1, Complex.inv_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hpn : p ≠ -pt 2 := p1nc_lf_p_ne hy1 hμ
  have h0 := p1nc_lf_den_zero hpn hyn hμ
  have hw : nodeU_chart y ≠ 0 := by
    intro h; rw [h, mul_zero, add_zero] at h0; exact one_ne_zero h0
  have hL : p1nnLam (nodeU_chart p) = p1ncLfLam c z := by
    rw [← hlam]
    field_simp
    linear_combination h0
  refine ⟨hpn, ?_⟩
  rw [← p1nnM_I (p1nn_chi_ne_one hpn hp0), hL, p1ncLfPi]

/-- **The change of gluing parameter as a function of `(a, z)`**:
`a′(a, z) = a′(π(c(a), z), a)` (`p1nnApar`), `c(a) = sdnl_cZ a`, `c(0) = 0`. -/
def p1ncLfA (a z : ℂ) : ℂ := p1nnApar (p1ncLfPi (sdnl_cZ a) z) a

lemma p1ncLfA_zero (z : ℂ) : p1ncLfA 0 z = 0 := p1nnApar_zero _

/-- **The gluing parameter of the transition is `a′(a, χ Q)`**: if
`μ_p(χ⁻¹κ(c(a))) = χ⁻¹κ(c(a′))` (`a, a′ ≠ 0`, `‖a′‖ < η`) and `μ_p(M_{c(a)}(χ⁻¹ z)) = −e₂`, with
`c(a) ≠ 1`, `z ≠ c(a)` and `1 + (λ(c(a), z) − 1)i ≠ 0`, then `a′ = p1ncLfA a z`. -/
theorem p1nc_lf_apar {a a' z : ℂ} (ha : a ≠ 0) (ha' : a' ≠ 0) (hη : ‖a'‖ < sdnl_η)
    (hc1 : nodeSa_c a ≠ 1) (hzc : z ≠ nodeSa_c a) (hD : p1ncLfDen (nodeSa_c a) z ≠ 0)
    (hk : p1nnMu p hp0 hp2 (nodeU_chart.symm (nodeSa_kappa (nodeSa_c a))) =
      nodeU_chart.symm (nodeSa_kappa (nodeSa_c a')))
    (hμ : p1nnMu p hp0 hp2 (nodeSa_mob (nodeSa_c a) (nodeU_chart.symm z)) = -pt 2) :
    a' = p1ncLfA a z := by
  obtain ⟨hpn, hχ⟩ := p1nc_lf_chi_p hc1 hzc hD hμ
  rw [p1nn_a'_eq hpn ha ha' hη hk, hχ, p1ncLfA, sdnl_cZ_eq ha]

/-- **The hypotheses of `p1nc_lf_apar` are satisfiable**: `p = e₁`, `z = i` (`Q = e₁`, the
transition of a chart with itself), `a = a′ = η/2`. -/
theorem p1nc_lf_apar_witness :
    ∃ (p : S2) (hp0 : p ≠ pt 0) (hp2 : p ≠ pt 2) (a a' z : ℂ), a ≠ 0 ∧ a' ≠ 0 ∧
      ‖a'‖ < sdnl_η ∧ nodeSa_c a ≠ 1 ∧ z ≠ nodeSa_c a ∧ p1ncLfDen (nodeSa_c a) z ≠ 0 ∧
      p1nnMu p hp0 hp2 (nodeU_chart.symm (nodeSa_kappa (nodeSa_c a))) =
        nodeU_chart.symm (nodeSa_kappa (nodeSa_c a')) ∧
      p1nnMu p hp0 hp2 (nodeSa_mob (nodeSa_c a) (nodeU_chart.symm z)) = -pt 2 := by
  have hη := p1pm_η_pos
  have hn : ‖((sdnl_η / 2 : ℝ) : ℂ)‖ = sdnl_η / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hne : ((sdnl_η / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [ne_eq, Complex.ofReal_eq_zero]; positivity
  have hc := nodeSa_norm_c_lt hne (by rw [hn]; linarith [sdnl_η_lt])
  refine ⟨pt 1, p1nn_pt01.symm, p1nn_pt12, _, _, Complex.I, hne, hne, by rw [hn]; linarith,
    ?_, ?_, by rw [p1nc_lfDen_I]; exact one_ne_zero, by rw [p1nnMu_one], ?_⟩
  · intro h; rw [h, norm_one] at hc; norm_num at hc
  · intro h; rw [← h, Complex.norm_I] at hc; norm_num at hc
  · rw [nodeSa_chi_symm_I, nodeSa_mob_pt1, p1nnMu_one]

end Par

/-! ## 4. Smoothness across `a = 0` -/

section Smooth

/-- **`λ(c, z)` is complex-analytic near `(0, z₀)`**, `z₀ ≠ 0`. -/
theorem p1nc_contDiffAt_lfLam {z₀ : ℂ} (hz0 : z₀ ≠ 0) :
    ContDiffAt ℂ ∞ (fun q : ℂ × ℂ => p1ncLfLam q.1 q.2) (0, z₀) := by
  have hf : ContDiffAt ℂ ∞ (fun q : ℂ × ℂ => q.1) (0, z₀) := contDiffAt_fst
  have hs : ContDiffAt ℂ ∞ (fun q : ℂ × ℂ => q.2) (0, z₀) := contDiffAt_snd
  have hden : (fun q : ℂ × ℂ => (1 - Complex.I) * (q.2 - q.1)) (0, z₀) ≠ 0 := by
    simp only [sub_zero]; exact mul_ne_zero nodeSa_one_sub_I_ne hz0
  exact contDiffAt_const.sub (((contDiffAt_const.sub hf).mul (hs.sub contDiffAt_const)).div
    (contDiffAt_const.mul (hs.sub hf)) hden)

/-- **`π(c, z)` is complex-analytic near `(0, z₀)`**, `z₀ ≠ 0`, `1 + (λ(0, z₀) − 1)i ≠ 0`. -/
theorem p1nc_contDiffAt_lfPi {z₀ : ℂ} (hz0 : z₀ ≠ 0) (hD : p1ncLfDen 0 z₀ ≠ 0) :
    ContDiffAt ℂ ∞ (fun q : ℂ × ℂ => p1ncLfPi q.1 q.2) (0, z₀) := by
  have hL := p1nc_contDiffAt_lfLam hz0
  exact (hL.mul contDiffAt_const).div (contDiffAt_const.add ((hL.sub contDiffAt_const).mul
    contDiffAt_const)) hD

/-- **`a′(a, z)` is `C^∞` near `(0, z₀)`**, including `a = 0`, for `z₀ ≠ 0`, `λ(0, z₀) ≠ 0` and
`1 + (λ(0, z₀) − 1)i ≠ 0`. -/
theorem p1nc_contDiffAt_lfA {z₀ : ℂ} (hz0 : z₀ ≠ 0) (hl : p1ncLfLam 0 z₀ ≠ 0)
    (hD : p1ncLfDen 0 z₀ ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => p1ncLfA q.1 q.2) (0, z₀) := by
  have hπ0 : p1ncLfPi 0 z₀ ≠ 0 := p1nc_m_I_ne_zero hl hD
  have hπ1 : p1ncLfPi 0 z₀ ≠ 1 := p1nc_m_I_ne_one hD
  have hg := p1nn_contDiffAt_apar hπ0 hπ1
  have hP := (p1nc_contDiffAt_lfPi hz0 hD).restrict_scalars ℝ
  have hin : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (p1ncLfPi (sdnl_cZ q.1) q.2, q.1)) (0, z₀) := by
    refine ContDiffAt.prodMk ?_ contDiffAt_fst
    have hcz : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (sdnl_cZ q.1, q.2)) (0, z₀) :=
      (sdnl_contDiff_cZ.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd
    have hP' : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => p1ncLfPi q.1 q.2) (sdnl_cZ 0, z₀) := by
      rw [sdnl_cZ_zero]; exact hP
    exact hP'.comp (0, z₀) hcz
  have hg' : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => p1nnApar q.1 q.2)
      (p1ncLfPi (sdnl_cZ 0) z₀, 0) := by
    rw [sdnl_cZ_zero]; exact hg
  exact hg'.comp (0, z₀) hin

/-- **`a′(a, Z(v))` is `C^∞` in `(a, v)` near `(0, v₀)`** for `Z` smooth at `v₀` with the
conditions of `p1nc_contDiffAt_lfA` at `z₀ = Z(v₀)`. -/
theorem p1nc_contDiffAt_lfA_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : E → ℂ} {v₀ : E} (hZ : ContDiffAt ℝ ∞ Z v₀) (hz0 : Z v₀ ≠ 0)
    (hl : p1ncLfLam 0 (Z v₀) ≠ 0) (hD : p1ncLfDen 0 (Z v₀) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℂ × E => p1ncLfA q.1 (Z q.2)) (0, v₀) :=
  (p1nc_contDiffAt_lfA hz0 hl hD).comp (0, v₀)
    (contDiffAt_fst.prodMk (hZ.comp (0, v₀) contDiffAt_snd))

/-- **`π(a, Z(v))` is `C^∞` in `(a, v)` near `(0, v₀)`**: the chart value of the Möbius
parameter. -/
theorem p1nc_contDiffAt_lfPi_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : E → ℂ} {v₀ : E} (hZ : ContDiffAt ℝ ∞ Z v₀) (hz0 : Z v₀ ≠ 0)
    (hD : p1ncLfDen 0 (Z v₀) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℂ × E => p1ncLfPi (sdnl_cZ q.1) (Z q.2)) (0, v₀) := by
  have hP : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => p1ncLfPi q.1 q.2) (sdnl_cZ 0, Z v₀) := by
    rw [sdnl_cZ_zero]; exact (p1nc_contDiffAt_lfPi hz0 hD).restrict_scalars ℝ
  exact hP.comp (0, v₀) ((sdnl_contDiff_cZ.contDiffAt.comp _ contDiffAt_fst).prodMk
    (hZ.comp (0, v₀) contDiffAt_snd))

/-- **The hypotheses of the smoothness statements hold at `z₀ = i`** (`λ = 1`, `π = i`). -/
theorem p1nc_lf_pt_witness :
    Complex.I ≠ 0 ∧ p1ncLfLam 0 Complex.I ≠ 0 ∧ p1ncLfDen 0 Complex.I ≠ 0 ∧
      p1ncLfPi 0 Complex.I = Complex.I :=
  ⟨Complex.I_ne_zero, by rw [p1nc_lfLam_I]; exact one_ne_zero,
    by rw [p1nc_lfDen_I]; exact one_ne_zero, p1nc_lfPi_I 0⟩

end Smooth

end GWMemoir
