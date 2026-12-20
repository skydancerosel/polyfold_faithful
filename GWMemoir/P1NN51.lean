import GWMemoir.P1NN50

/-!
# Two ghost-bubble charts of one stratum: the domain map of the transition in the neck cylinders

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 and
§2.6, Theorem 2.57 (data (2): the embeddings `φ_(a,v)` of the necks, in the cylinder coordinates),
for the ghost-bubble charts `N_s(c)`, `N_s(c')` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The domain map `T = M_{c'}⁻¹ ∘ m_λ ∘ M_c` of `GWMemoir.P1NN50` has coefficients `K`, `L` given
by `c = c(a)`, `c' = c(a′)` and `λ`.  With the parameters of `GWMemoir.P1NN48` they are functions
of `(c, z)`, `z = χ(Q)`:

  `λ = λ(c, z)`, `π = π(c, z)`, `Λ̃ = Λ(π, c)` (`p1nnLamA`), `c' = Λ̃ c`, `K`, `ℓ`, `L = c ℓ`

(`p1ncLfCt`, `p1ncLfCp`, `p1ncLfKk`, `p1ncLfEl`; **`p1nc_lf_cZ_apar`**: `c(a′(a, z)) = Λ̃ c(a)`
for `(a, z)` near `(0, z₀)`, so `c' = c(a′)`).  In the polar coordinates `ζ = e^{−2π(w + 1)}` of
the main side and `om = e^{2π(w − 1)}` of the ghost side of the neck,

  `T` reads `w ↦ w + G₊(c, z, e^{−2π(w + 1)}, c e^{2π(w + 1)})` (`p1ncLfFp`),
  `c'/T(c/om)` reads `w ↦ w + G₋(c, z, c e^{−2π(w − 1)}, e^{2π(w − 1)})` (`p1ncLfFm`),

with `G₊(c, z, ζ, ξ) = −Log((1 − L + ℓξ)/(K + L + (1 − L − K)ζ))/2π`,
`G₋(c, z, ζ, om) = Log(Λ̃((K + L) + (1 − L − K)ζ)/((1 − L) + ℓom))/2π`.  On the neck both small
arguments have modulus `≤ e^{−2π(1 + h)}` on `Z_a(−h)`.

## Main results

* **`p1nc_lf_Gp_analyticAt`**, **`p1nc_lf_Gm_analyticAt`**: `G₊`, `G₋` are complex-analytic in
  `(c, z, ζ, ξ)` at `(0, z₀, 0, 0)` (for `z₀ ≠ 0`, `λ(0, z₀) ≠ 0` in the slit plane,
  `1 + (λ(0, z₀) − 1)i ≠ 0`; witness `p1nc_lf_G_witness` at `z₀ = i`); **`p1nc_lf_G_ball`**: on a
  ball around it.
* **`p1nc_lf_Fp_contDiffAt`**, **`p1nc_lf_Fm_contDiffAt`**: `(a, v, w) ↦ F±(c(a), Z(v), w)` is
  `C^∞` wherever `G±` is analytic at the point of small arguments, including `a = 0`;
  **`p1nc_lf_Ep_small`**, **`p1nc_lf_Em_small`**: on `Z_a(−h)` (`h < Re w < R(a) − h`, resp.
  `−(R(a) − h) < Re w < −h`) the small arguments have modulus `≤ e^{−2π(1 + h)}`.
* **`p1nc_lf_Fp_exp`**: `e^{−2π(F₊(w) + 1)} = T(e^{−2π(w + 1)})`; **`p1nc_lf_Fm_exp`**:
  `e^{2π(F₋(w) − 1)} = c'/T(c e^{−2π(w − 1)})`.
* `p1nc_lf_Fp_per`, `p1nc_lf_Fm_per`: `F(w + i) = F(w) + i`.
* **`p1nc_lf_coef_zero`**: at `c = 0`: `Λ̃ = λ`, `c' = 0`, `K = 1/λ`, `ℓ = 0`; so
  `G₋(0, z, ζ, om) = 0` (`p1nc_lf_Gm_zero`: the ghost side is the identity over `a = 0`) and
  `G₊(0, z, ζ, ξ) = −Log(1/(1/λ + (1 − 1/λ)ζ))/2π` (`p1nc_lf_Gp_zero`: the map `m_λ` of the
  transition over `a = 0`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. Analyticity of `Λ(π, w)` -/

section LamA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **`Λ(f, g)` is analytic at `x`** for `f`, `g` analytic at `x`, `g(x) = 0`, `f(x) ≠ 1`. -/
theorem p1nc_lf_analyticAt_lamA {f g : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x)
    (hg : AnalyticAt ℂ g x) (hg0 : g x = 0) (hf1 : f x ≠ 1) :
    AnalyticAt ℂ (fun y => p1nnLamA (f y) (g y)) x := by
  have hw2 : AnalyticAt ℂ (fun y => 1 - g y ^ 2) x := analyticAt_const.sub (hg.pow 2)
  have hw2' : 1 - g x ^ 2 ≠ 0 := by simp [hg0]
  have hK1 : AnalyticAt ℂ (fun y => p1nnK1 (g y)) x := analyticAt_const.div hw2 hw2'
  have hκ : AnalyticAt ℂ (fun y => nodeSa_kappa (g y)) x :=
    (analyticAt_const.mul hg).div hw2 hw2'
  have hL : AnalyticAt ℂ (fun y => p1nnLam (f y)) x :=
    (hf.mul analyticAt_const).div (analyticAt_const.mul (analyticAt_const.sub hf))
      (mul_ne_zero Complex.I_ne_zero (p1nn_one_sub_ne hf1))
  have hd1 : AnalyticAt ℂ (fun y => 1 + (p1nnLam (f y) - 1) * nodeSa_kappa (g y)) x :=
    analyticAt_const.add ((hL.sub analyticAt_const).mul hκ)
  have hd1' : 1 + (p1nnLam (f x) - 1) * nodeSa_kappa (g x) ≠ 0 := by
    simp [hg0, p1nn_kappa_zero]
  have hQ : AnalyticAt ℂ (fun y => p1nnLam (f y) / (1 + (p1nnLam (f y) - 1) *
      nodeSa_kappa (g y))) x := hL.div hd1 hd1'
  have hMk : AnalyticAt ℂ (fun y => p1nnMk (f y) (g y)) x := (hL.mul hκ).div hd1 hd1'
  have hMk0 : p1nnMk (f x) (g x) = 0 := by rw [p1nnMk, hg0, p1nn_kappa_zero, p1nnM_zero]
  have hin : AnalyticAt ℂ (fun y => 1 - p1nnMk (f y) (g y) ^ 2) x :=
    analyticAt_const.sub (hMk.pow 2)
  have hslit : 1 - p1nnMk (f x) (g x) ^ 2 ∈ Complex.slitPlane := by
    rw [hMk0]; norm_num
  have hsq : AnalyticAt ℂ (fun y => p1cfSq (1 - p1nnMk (f y) (g y) ^ 2)) x :=
    ((hin.clog hslit).div_const).cexp
  have hd2' : 1 + p1cfSq (1 - p1nnMk (f x) (g x) ^ 2) ≠ 0 := by
    rw [hMk0]; norm_num [p1nn_sq_one]
  exact (hK1.mul hQ).mul (analyticAt_const.div (analyticAt_const.add hsq) hd2')

end LamA

/-! ## 2. The coefficients -/

section Coef

/-- `Λ̃(c, z) = Λ(π(c, z), c)`: `c(a′) = Λ̃ c(a)`. -/
def p1ncLfCt (c z : ℂ) : ℂ := p1nnLamA (p1ncLfPi c z) c

/-- `c' = Λ̃ c`. -/
def p1ncLfCp (c z : ℂ) : ℂ := p1ncLfCt c z * c

/-- `K(c, z) = K(c, c', λ)`. -/
def p1ncLfKk (c z : ℂ) : ℂ := p1ncLfK c (p1ncLfCp c z) (p1ncLfLam c z)

/-- `ℓ(c, z) = Λ̃K/(1 − c') − 1/(1 − c)`, so that `L = c ℓ`. -/
def p1ncLfEl (c z : ℂ) : ℂ := p1ncLfCt c z * p1ncLfKk c z / (1 - p1ncLfCp c z) - 1 / (1 - c)

lemma p1nc_lf_L_eq (c z : ℂ) :
    p1ncLfL c (p1ncLfCp c z) (p1ncLfLam c z) = c * p1ncLfEl c z := by
  unfold p1ncLfL p1ncLfEl
  rw [← p1ncLfKk, p1ncLfCp]
  ring

variable {z₀ : ℂ}

/-- **The coefficients at `c = 0`**: `Λ̃ = λ`, `c' = 0`, `K = 1/λ`, `ℓ = 0`, for
`1 + (λ − 1)i ≠ 0`, `λ ≠ 0`. -/
theorem p1nc_lf_coef_zero {z : ℂ} (hD : p1ncLfDen 0 z ≠ 0) (hl : p1ncLfLam 0 z ≠ 0) :
    p1ncLfCt 0 z = p1ncLfLam 0 z ∧ p1ncLfCp 0 z = 0 ∧ p1ncLfKk 0 z = (p1ncLfLam 0 z)⁻¹ ∧
      p1ncLfEl 0 z = 0 := by
  have hCt : p1ncLfCt 0 z = p1ncLfLam 0 z := by
    rw [p1ncLfCt, p1nnLamA_zero, p1ncLfPi, p1nc_lam_m_I hD]
  have hCp : p1ncLfCp 0 z = 0 := by rw [p1ncLfCp, mul_zero]
  have hK : p1ncLfKk 0 z = (p1ncLfLam 0 z)⁻¹ := by
    rw [p1ncLfKk, hCp]; exact (p1nc_lf_T_zero hl).1
  refine ⟨hCt, hCp, hK, ?_⟩
  rw [p1ncLfEl, hCt, hK, hCp, mul_inv_cancel₀ hl]
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The coefficients are analytic**: for `C`, `Z` analytic at `x` with `C(x) = 0`,
`Z(x) ≠ 0`, `1 + (λ(0, Z x) − 1)i ≠ 0` and `λ(0, Z x) ≠ 0`, the maps `λ`, `Λ̃`, `c'`, `K`, `ℓ` of
`(C, Z)` are analytic at `x`. -/
theorem p1nc_lf_coef_analyticAt {C Z : E → ℂ} {x : E} (hC : AnalyticAt ℂ C x)
    (hZ : AnalyticAt ℂ Z x) (hC0 : C x = 0) (hz0 : Z x ≠ 0) (hD : p1ncLfDen 0 (Z x) ≠ 0)
    (hl : p1ncLfLam 0 (Z x) ≠ 0) :
    AnalyticAt ℂ (fun y => p1ncLfLam (C y) (Z y)) x ∧
      AnalyticAt ℂ (fun y => p1ncLfCt (C y) (Z y)) x ∧
      AnalyticAt ℂ (fun y => p1ncLfCp (C y) (Z y)) x ∧
      AnalyticAt ℂ (fun y => p1ncLfKk (C y) (Z y)) x ∧
      AnalyticAt ℂ (fun y => p1ncLfEl (C y) (Z y)) x := by
  have hden : (1 - Complex.I) * (Z x - C x) ≠ 0 := by
    rw [hC0, sub_zero]; exact mul_ne_zero nodeSa_one_sub_I_ne hz0
  have hLam : AnalyticAt ℂ (fun y => p1ncLfLam (C y) (Z y)) x :=
    analyticAt_const.sub (((analyticAt_const.sub hC).mul (hZ.sub analyticAt_const)).div
      (analyticAt_const.mul (hZ.sub hC)) hden)
  have hD' : p1ncLfDen (C x) (Z x) ≠ 0 := by rwa [hC0]
  have hPi : AnalyticAt ℂ (fun y => p1ncLfPi (C y) (Z y)) x :=
    (hLam.mul analyticAt_const).div (analyticAt_const.add ((hLam.sub analyticAt_const).mul
      analyticAt_const)) hD'
  have hπ1 : p1ncLfPi (C x) (Z x) ≠ 1 := by rw [hC0]; exact p1nc_m_I_ne_one hD
  have hCt : AnalyticAt ℂ (fun y => p1ncLfCt (C y) (Z y)) x :=
    p1nc_lf_analyticAt_lamA hPi hC hC0 hπ1
  have hCp : AnalyticAt ℂ (fun y => p1ncLfCp (C y) (Z y)) x := hCt.mul hC
  have hCp0 : p1ncLfCp (C x) (Z x) = 0 := by rw [p1ncLfCp, hC0, mul_zero]
  have hK : AnalyticAt ℂ (fun y => p1ncLfKk (C y) (Z y)) x := by
    have hd : p1ncLfLam (C x) (Z x) * (p1ncLfCp (C x) (Z x) - Complex.I) * (1 - C x) ≠ 0 := by
      rw [hCp0, hC0]
      exact mul_ne_zero (mul_ne_zero hl (by simp)) (by simp)
    exact ((hC.sub analyticAt_const).mul (analyticAt_const.sub hCp)).div
      ((hLam.mul (hCp.sub analyticAt_const)).mul (analyticAt_const.sub hC)) hd
  have hEl : AnalyticAt ℂ (fun y => p1ncLfEl (C y) (Z y)) x := by
    have h1 : 1 - p1ncLfCp (C x) (Z x) ≠ 0 := by rw [hCp0, sub_zero]; exact one_ne_zero
    have h2 : 1 - C x ≠ 0 := by rw [hC0, sub_zero]; exact one_ne_zero
    exact ((hCt.mul hK).div (analyticAt_const.sub hCp) (by simpa using h1)).sub
      (analyticAt_const.div (analyticAt_const.sub hC) h2)
  exact ⟨hLam, hCt, hCp, hK, hEl⟩

/-- **`c(a′(a, z)) = Λ̃(c(a), z) c(a)`** for `(a, z)` near `(0, z₀)`, `z₀ ≠ 0`,
`λ(0, z₀) ≠ 0`, `1 + (λ(0, z₀) − 1)i ≠ 0`: the parameter `c'` of `T` is `c(a′)`. -/
theorem p1nc_lf_cZ_apar (hz0 : z₀ ≠ 0) (hl : p1ncLfLam 0 z₀ ≠ 0) (hD : p1ncLfDen 0 z₀ ≠ 0) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (0, z₀),
      sdnl_cZ (p1ncLfA q.1 q.2) = p1ncLfCp (sdnl_cZ q.1) q.2 ∧
        (q.1 ≠ 0 → p1ncLfA q.1 q.2 ≠ 0) := by
  have hπ0 : p1ncLfPi 0 z₀ ≠ 0 := p1nc_m_I_ne_zero hl hD
  have hπ1 : p1ncLfPi 0 z₀ ≠ 1 := p1nc_m_I_ne_one hD
  have hev := p1nn_apar_eventually hπ0 hπ1
  have hcont : ContinuousAt (fun q : ℂ × ℂ => (p1ncLfPi (sdnl_cZ q.1) q.2, q.1)) (0, z₀) := by
    have hP : ContinuousAt (fun q : ℂ × ℂ => p1ncLfPi (sdnl_cZ q.1) q.2) (0, z₀) :=
      (p1nc_contDiffAt_lfPi_comp (Z := id) contDiffAt_id hz0 hD).continuousAt
    exact hP.prodMk continuousAt_fst
  have hval : (fun q : ℂ × ℂ => (p1ncLfPi (sdnl_cZ q.1) q.2, q.1)) (0, z₀) =
      (p1ncLfPi 0 z₀, 0) := by simp [sdnl_cZ_zero]
  have hev' := hcont.eventually (hval ▸ hev)
  filter_upwards [hev'] with q hq
  obtain ⟨-, hne, hc⟩ := hq
  refine ⟨?_, hne⟩
  change sdnl_cZ (p1nnApar (p1ncLfPi (sdnl_cZ q.1) q.2) q.1) = _
  rw [hc, p1ncLfCp, p1ncLfCt]

end Coef

/-! ## 3. The maps in the neck cylinders -/

section Cyl

/-- `G₊(c, z, ζ, ξ) = −Log((1 − L + ℓξ)/(K + L + (1 − L − K)ζ))/2π`. -/
def p1ncLfGp (c z ζ ξ : ℂ) : ℂ :=
  -Complex.log ((1 - c * p1ncLfEl c z + p1ncLfEl c z * ξ) /
    (p1ncLfKk c z + c * p1ncLfEl c z + (1 - c * p1ncLfEl c z - p1ncLfKk c z) * ζ)) /
    (2 * Real.pi)

/-- `G₋(c, z, ζ, om) = Log(Λ̃((K + L) + (1 − L − K)ζ)/((1 − L) + ℓom))/2π`. -/
def p1ncLfGm (c z ζ om : ℂ) : ℂ :=
  Complex.log (p1ncLfCt c z * ((p1ncLfKk c z + c * p1ncLfEl c z) +
      (1 - c * p1ncLfEl c z - p1ncLfKk c z) * ζ) /
    ((1 - c * p1ncLfEl c z) + p1ncLfEl c z * om)) / (2 * Real.pi)

/-- `E₊(w) = e^{−2π(w + 1)}`. -/
def p1ncLfEp (w : ℂ) : ℂ := Complex.exp (-2 * Real.pi * (w + 1))

/-- `E₋(w) = e^{2π(w − 1)}`. -/
def p1ncLfEm (w : ℂ) : ℂ := Complex.exp (2 * Real.pi * (w - 1))

/-- **The main side**: `F₊(c, z, w) = w + G₊(c, z, E₊(w), c/E₊(w))`. -/
def p1ncLfFp (c z w : ℂ) : ℂ := w + p1ncLfGp c z (p1ncLfEp w) (c * (p1ncLfEp w)⁻¹)

/-- **The ghost side**: `F₋(c, z, w) = w + G₋(c, z, c/E₋(w), E₋(w))`. -/
def p1ncLfFm (c z w : ℂ) : ℂ := w + p1ncLfGm c z (c * (p1ncLfEm w)⁻¹) (p1ncLfEm w)

lemma p1nc_lf_Ep_ne (w : ℂ) : p1ncLfEp w ≠ 0 := Complex.exp_ne_zero _

lemma p1nc_lf_Em_ne (w : ℂ) : p1ncLfEm w ≠ 0 := Complex.exp_ne_zero _

lemma p1nc_lf_two_pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
  have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [this, Ne, Complex.ofReal_eq_zero]; positivity

lemma p1nc_lf_Ep_add_I (w : ℂ) : p1ncLfEp (w + Complex.I) = p1ncLfEp w := by
  unfold p1ncLfEp
  rw [show -2 * Real.pi * (w + Complex.I + 1) = -2 * Real.pi * (w + 1) + ((-1 : ℤ) : ℂ) *
    (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma p1nc_lf_Em_add_I (w : ℂ) : p1ncLfEm (w + Complex.I) = p1ncLfEm w := by
  unfold p1ncLfEm
  rw [show 2 * Real.pi * (w + Complex.I - 1) = 2 * Real.pi * (w - 1) + ((1 : ℤ) : ℂ) *
    (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Periodicity of the main side**: `F₊(w + i) = F₊(w) + i`. -/
theorem p1nc_lf_Fp_per (c z w : ℂ) : p1ncLfFp c z (w + Complex.I) = p1ncLfFp c z w + Complex.I := by
  unfold p1ncLfFp; rw [p1nc_lf_Ep_add_I]; ring

/-- **Periodicity of the ghost side**: `F₋(w + i) = F₋(w) + i`. -/
theorem p1nc_lf_Fm_per (c z w : ℂ) : p1ncLfFm c z (w + Complex.I) = p1ncLfFm c z w + Complex.I := by
  unfold p1ncLfFm; rw [p1nc_lf_Em_add_I]; ring

/-- **The main side is `T` in the polar coordinates**: `E₊(F₊(w)) = T(E₊(w))` when the argument
of the logarithm in `G₊` is non-zero. -/
theorem p1nc_lf_Fp_exp {c z w : ℂ}
    (hX : (1 - c * p1ncLfEl c z + p1ncLfEl c z * (c * (p1ncLfEp w)⁻¹)) /
      (p1ncLfKk c z + c * p1ncLfEl c z + (1 - c * p1ncLfEl c z - p1ncLfKk c z) * p1ncLfEp w) ≠ 0) :
    p1ncLfEp (p1ncLfFp c z w) =
      p1ncLfT c (p1ncLfCp c z) (p1ncLfLam c z) (p1ncLfEp w) := by
  have hpi := p1nc_lf_two_pi_ne
  rw [p1nc_lf_T_main (p1nc_lf_Ep_ne w), p1nc_lf_L_eq]
  unfold p1ncLfFp p1ncLfGp
  set X := (1 - c * p1ncLfEl c z + p1ncLfEl c z * (c * (p1ncLfEp w)⁻¹)) /
      (p1ncLfKk c z + c * p1ncLfEl c z + (1 - c * p1ncLfEl c z - p1ncLfKk c z) * p1ncLfEp w)
  have e : p1ncLfEp (w + -Complex.log X / (2 * Real.pi)) = p1ncLfEp w * X := by
    unfold p1ncLfEp
    rw [show -2 * Real.pi * (w + -Complex.log X / (2 * Real.pi) + 1) =
      -2 * Real.pi * (w + 1) + Complex.log X by field_simp; ring, Complex.exp_add,
      Complex.exp_log hX]
  rw [e]
  unfold p1ncLfTD
  rw [p1nc_lf_L_eq, ← p1ncLfKk]
  simp only [X]
  ring

/-- **The ghost side is `w ↦ c'/T(c/w)` in the polar coordinates**: `E₋(F₋(w)) = c'/T(c/E₋(w))`
for `c ≠ 0`, when the argument of the logarithm in `G₋` is non-zero. -/
theorem p1nc_lf_Fm_exp {c z w : ℂ} (hc0 : c ≠ 0)
    (hX : p1ncLfCt c z * ((p1ncLfKk c z + c * p1ncLfEl c z) +
      (1 - c * p1ncLfEl c z - p1ncLfKk c z) * (c * (p1ncLfEm w)⁻¹)) /
      ((1 - c * p1ncLfEl c z) + p1ncLfEl c z * p1ncLfEm w) ≠ 0) :
    p1ncLfEm (p1ncLfFm c z w) =
      p1ncLfCp c z / p1ncLfT c (p1ncLfCp c z) (p1ncLfLam c z) (c / p1ncLfEm w) := by
  have hpi := p1nc_lf_two_pi_ne
  have hE := p1nc_lf_Em_ne w
  rw [p1nc_lf_T_ghost hc0 hE, p1nc_lf_L_eq, ← p1ncLfKk]
  unfold p1ncLfFm p1ncLfGm
  set X := p1ncLfCt c z * ((p1ncLfKk c z + c * p1ncLfEl c z) +
      (1 - c * p1ncLfEl c z - p1ncLfKk c z) * (c * (p1ncLfEm w)⁻¹)) /
      ((1 - c * p1ncLfEl c z) + p1ncLfEl c z * p1ncLfEm w)
  have e : p1ncLfEm (w + Complex.log X / (2 * Real.pi)) = p1ncLfEm w * X := by
    unfold p1ncLfEm
    rw [show 2 * Real.pi * (w + Complex.log X / (2 * Real.pi) - 1) =
      2 * Real.pi * (w - 1) + Complex.log X by field_simp; ring, Complex.exp_add,
      Complex.exp_log hX]
  rw [e]
  simp only [X]
  rw [show p1ncLfCp c z / c = p1ncLfCt c z by rw [p1ncLfCp, mul_div_assoc, div_self hc0, mul_one],
    show c * p1ncLfEl c z / c = p1ncLfEl c z by field_simp]
  by_cases hd : (1 - c * p1ncLfEl c z) + p1ncLfEl c z * p1ncLfEm w = 0
  · rw [hd]; simp
  field_simp

/-- **Over `a = 0` the ghost side is the identity**: `G₋(0, z, 0, om) = 0`, so `F₋(0, z, w) = w`. -/
theorem p1nc_lf_Gm_zero {z : ℂ} (hD : p1ncLfDen 0 z ≠ 0) (hl : p1ncLfLam 0 z ≠ 0) (om : ℂ) :
    p1ncLfGm 0 z 0 om = 0 := by
  obtain ⟨hCt, -, hK, hEl⟩ := p1nc_lf_coef_zero hD hl
  unfold p1ncLfGm
  rw [hCt, hK, hEl]
  simp [mul_inv_cancel₀ hl]

theorem p1nc_lf_Fm_zero {z : ℂ} (hD : p1ncLfDen 0 z ≠ 0) (hl : p1ncLfLam 0 z ≠ 0) (w : ℂ) :
    p1ncLfFm 0 z w = w := by
  rw [p1ncLfFm, zero_mul, p1nc_lf_Gm_zero hD hl, add_zero]

/-- **Over `a = 0` the main side is `m_λ`**: `G₊(0, z, ζ, ξ) = −Log(1/(1/λ + (1 − 1/λ)ζ))/2π`. -/
theorem p1nc_lf_Gp_zero {z : ℂ} (hD : p1ncLfDen 0 z ≠ 0) (hl : p1ncLfLam 0 z ≠ 0) (ζ ξ : ℂ) :
    p1ncLfGp 0 z ζ ξ = -Complex.log (1 / ((p1ncLfLam 0 z)⁻¹ + (1 - (p1ncLfLam 0 z)⁻¹) * ζ)) /
      (2 * Real.pi) := by
  obtain ⟨-, -, hK, hEl⟩ := p1nc_lf_coef_zero hD hl
  unfold p1ncLfGp
  rw [hK, hEl]
  simp

end Cyl

/-! ## 4. Analyticity and smoothness of the neck maps -/

section Smooth

variable {z₀ : ℂ}

/-- The point `(0, z₀, 0, 0)`. -/
abbrev p1ncLfPt (z₀ : ℂ) : ℂ × ℂ × ℂ × ℂ := (0, z₀, 0, 0)

lemma p1nc_lf_an_c (x : ℂ × ℂ × ℂ × ℂ) : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => q.1) x :=
  analyticAt_fst
lemma p1nc_lf_an_z (x : ℂ × ℂ × ℂ × ℂ) : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => q.2.1) x :=
  analyticAt_fst.comp analyticAt_snd
lemma p1nc_lf_an_ζ (x : ℂ × ℂ × ℂ × ℂ) : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => q.2.2.1) x :=
  analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
lemma p1nc_lf_an_ξ (x : ℂ × ℂ × ℂ × ℂ) : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => q.2.2.2) x :=
  analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)

/-- **`G₊` is analytic at `(0, z₀, 0, 0)`**, for `z₀ ≠ 0`, `λ(0, z₀) ≠ 0` in the slit plane and
`1 + (λ(0, z₀) − 1)i ≠ 0`. -/
theorem p1nc_lf_Gp_analyticAt (hz0 : z₀ ≠ 0) (hD : p1ncLfDen 0 z₀ ≠ 0)
    (hl : p1ncLfLam 0 z₀ ≠ 0) (hslit : p1ncLfLam 0 z₀ ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => p1ncLfGp q.1 q.2.1 q.2.2.1 q.2.2.2)
      (p1ncLfPt z₀) := by
  obtain ⟨-, -, -, hK, hEl⟩ := p1nc_lf_coef_analyticAt (p1nc_lf_an_c (p1ncLfPt z₀))
    (p1nc_lf_an_z (p1ncLfPt z₀)) rfl hz0 hD hl
  obtain ⟨-, -, hK0, hEl0⟩ := p1nc_lf_coef_zero hD hl
  have hc := p1nc_lf_an_c (p1ncLfPt z₀)
  have hζ := p1nc_lf_an_ζ (p1ncLfPt z₀)
  have hξ := p1nc_lf_an_ξ (p1ncLfPt z₀)
  have hN : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ =>
      1 - q.1 * p1ncLfEl q.1 q.2.1 + p1ncLfEl q.1 q.2.1 * q.2.2.2) (p1ncLfPt z₀) :=
    (analyticAt_const.sub (hc.mul hEl)).add (hEl.mul hξ)
  have hDn : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => p1ncLfKk q.1 q.2.1 +
      q.1 * p1ncLfEl q.1 q.2.1 + (1 - q.1 * p1ncLfEl q.1 q.2.1 - p1ncLfKk q.1 q.2.1) * q.2.2.1)
      (p1ncLfPt z₀) :=
    (hK.add (hc.mul hEl)).add (((analyticAt_const.sub (hc.mul hEl)).sub hK).mul hζ)
  have hDn0 : p1ncLfKk 0 z₀ + 0 * p1ncLfEl 0 z₀ + (1 - 0 * p1ncLfEl 0 z₀ - p1ncLfKk 0 z₀) * 0 ≠
      0 := by rw [hK0]; simpa using hl
  have hval : (1 - 0 * p1ncLfEl 0 z₀ + p1ncLfEl 0 z₀ * 0) / (p1ncLfKk 0 z₀ + 0 * p1ncLfEl 0 z₀ +
      (1 - 0 * p1ncLfEl 0 z₀ - p1ncLfKk 0 z₀) * 0) = p1ncLfLam 0 z₀ := by
    rw [hK0]; simp
  have hQ : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ =>
      (1 - q.1 * p1ncLfEl q.1 q.2.1 + p1ncLfEl q.1 q.2.1 * q.2.2.2) / (p1ncLfKk q.1 q.2.1 +
      q.1 * p1ncLfEl q.1 q.2.1 + (1 - q.1 * p1ncLfEl q.1 q.2.1 - p1ncLfKk q.1 q.2.1) * q.2.2.1))
      (p1ncLfPt z₀) := hN.div hDn hDn0
  have hlog := hQ.clog (hval ▸ hslit)
  exact hlog.neg.div analyticAt_const p1nc_lf_two_pi_ne

/-- **`G₋` is analytic at `(0, z₀, 0, 0)`**, for `z₀ ≠ 0`, `λ(0, z₀) ≠ 0` and
`1 + (λ(0, z₀) − 1)i ≠ 0`. -/
theorem p1nc_lf_Gm_analyticAt (hz0 : z₀ ≠ 0) (hD : p1ncLfDen 0 z₀ ≠ 0)
    (hl : p1ncLfLam 0 z₀ ≠ 0) :
    AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => p1ncLfGm q.1 q.2.1 q.2.2.1 q.2.2.2)
      (p1ncLfPt z₀) := by
  obtain ⟨-, hCt, -, hK, hEl⟩ := p1nc_lf_coef_analyticAt (p1nc_lf_an_c (p1ncLfPt z₀))
    (p1nc_lf_an_z (p1ncLfPt z₀)) rfl hz0 hD hl
  obtain ⟨hCt0, -, hK0, hEl0⟩ := p1nc_lf_coef_zero hD hl
  have hc := p1nc_lf_an_c (p1ncLfPt z₀)
  have hζ := p1nc_lf_an_ζ (p1ncLfPt z₀)
  have hξ := p1nc_lf_an_ξ (p1ncLfPt z₀)
  have hN : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => p1ncLfCt q.1 q.2.1 *
      ((p1ncLfKk q.1 q.2.1 + q.1 * p1ncLfEl q.1 q.2.1) +
      (1 - q.1 * p1ncLfEl q.1 q.2.1 - p1ncLfKk q.1 q.2.1) * q.2.2.1)) (p1ncLfPt z₀) :=
    hCt.mul ((hK.add (hc.mul hEl)).add (((analyticAt_const.sub (hc.mul hEl)).sub hK).mul hζ))
  have hDn : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ =>
      (1 - q.1 * p1ncLfEl q.1 q.2.1) + p1ncLfEl q.1 q.2.1 * q.2.2.2) (p1ncLfPt z₀) :=
    (analyticAt_const.sub (hc.mul hEl)).add (hEl.mul hξ)
  have hDn0 : 1 - 0 * p1ncLfEl 0 z₀ + p1ncLfEl 0 z₀ * 0 ≠ 0 := by simp
  have hval : p1ncLfCt 0 z₀ * (p1ncLfKk 0 z₀ + 0 * p1ncLfEl 0 z₀ +
      (1 - 0 * p1ncLfEl 0 z₀ - p1ncLfKk 0 z₀) * 0) / (1 - 0 * p1ncLfEl 0 z₀ +
      p1ncLfEl 0 z₀ * 0) = 1 := by
    rw [hCt0, hK0]; simp [mul_inv_cancel₀ hl]
  have hQ : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => p1ncLfCt q.1 q.2.1 *
      ((p1ncLfKk q.1 q.2.1 + q.1 * p1ncLfEl q.1 q.2.1) +
      (1 - q.1 * p1ncLfEl q.1 q.2.1 - p1ncLfKk q.1 q.2.1) * q.2.2.1) /
      ((1 - q.1 * p1ncLfEl q.1 q.2.1) + p1ncLfEl q.1 q.2.1 * q.2.2.2)) (p1ncLfPt z₀) :=
    hN.div hDn hDn0
  have hmem : p1ncLfCt 0 z₀ * (p1ncLfKk 0 z₀ + 0 * p1ncLfEl 0 z₀ +
      (1 - 0 * p1ncLfEl 0 z₀ - p1ncLfKk 0 z₀) * 0) / (1 - 0 * p1ncLfEl 0 z₀ +
      p1ncLfEl 0 z₀ * 0) ∈ Complex.slitPlane := by
    rw [hval]; exact Complex.one_mem_slitPlane
  have hlog := hQ.clog hmem
  exact hlog.div analyticAt_const p1nc_lf_two_pi_ne

/-- **`G₊`, `G₋` are analytic on a ball around `(0, z₀, 0, 0)`.** -/
theorem p1nc_lf_G_ball (hz0 : z₀ ≠ 0) (hD : p1ncLfDen 0 z₀ ≠ 0) (hl : p1ncLfLam 0 z₀ ≠ 0)
    (hslit : p1ncLfLam 0 z₀ ∈ Complex.slitPlane) :
    ∃ ρ > 0, ∀ q : ℂ × ℂ × ℂ × ℂ, dist q (p1ncLfPt z₀) < ρ →
      AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => p1ncLfGp q.1 q.2.1 q.2.2.1 q.2.2.2) q ∧
      AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => p1ncLfGm q.1 q.2.1 q.2.2.1 q.2.2.2) q :=
  Metric.eventually_nhds_iff.1 ((p1nc_lf_Gp_analyticAt hz0 hD hl hslit).eventually_analyticAt.and
    (p1nc_lf_Gm_analyticAt hz0 hD hl).eventually_analyticAt)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma p1nc_lf_contDiff_Ep : ContDiff ℝ ∞ p1ncLfEp := by
  have h : ContDiff ℂ ∞ (fun w : ℂ => (-2 * Real.pi : ℂ) * (w + 1)) :=
    contDiff_const.mul (contDiff_id.add contDiff_const)
  exact Complex.contDiff_exp.comp (h.restrict_scalars ℝ)

lemma p1nc_lf_contDiff_Em : ContDiff ℝ ∞ p1ncLfEm := by
  have h : ContDiff ℂ ∞ (fun w : ℂ => (2 * Real.pi : ℂ) * (w - 1)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  exact Complex.contDiff_exp.comp (h.restrict_scalars ℝ)

/-- **The main side is `C^∞` in `(a, v, w)`** at every point where `G₊` is analytic at
`(c(a), Z(v), E₊(w), c(a)/E₊(w))`, for `Z` smooth at `v`. -/
theorem p1nc_lf_Fp_contDiffAt {Z : E → ℂ} {a : ℂ} {v : E} {w : ℂ} (hZ : ContDiffAt ℝ ∞ Z v)
    (hG : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => p1ncLfGp q.1 q.2.1 q.2.2.1 q.2.2.2)
      (sdnl_cZ a, Z v, p1ncLfEp w, sdnl_cZ a * (p1ncLfEp w)⁻¹)) :
    ContDiffAt ℝ ∞ (fun p : ℂ × E × ℂ => p1ncLfFp (sdnl_cZ p.1) (Z p.2.1) p.2.2) (a, v, w) := by
  have hc : ContDiffAt ℝ ∞ (fun p : ℂ × E × ℂ => sdnl_cZ p.1) (a, v, w) :=
    sdnl_contDiff_cZ.contDiffAt.comp _ contDiffAt_fst
  have hz : ContDiffAt ℝ ∞ (fun p : ℂ × E × ℂ => Z p.2.1) (a, v, w) :=
    hZ.comp (a, v, w) (contDiffAt_fst.comp _ contDiffAt_snd)
  have hw : ContDiffAt ℝ ∞ (fun p : ℂ × E × ℂ => p.2.2) (a, v, w) :=
    contDiffAt_snd.comp _ contDiffAt_snd
  have hE : ContDiffAt ℝ ∞ (fun p : ℂ × E × ℂ => p1ncLfEp p.2.2) (a, v, w) :=
    p1nc_lf_contDiff_Ep.contDiffAt.comp _ hw
  have hEi : ContDiffAt ℝ ∞ (fun p : ℂ × E × ℂ => (p1ncLfEp p.2.2)⁻¹) (a, v, w) :=
    hE.inv (p1nc_lf_Ep_ne w)
  have hin : ContDiffAt ℝ ∞ (fun p : ℂ × E × ℂ =>
      (sdnl_cZ p.1, Z p.2.1, p1ncLfEp p.2.2, sdnl_cZ p.1 * (p1ncLfEp p.2.2)⁻¹)) (a, v, w) :=
    hc.prodMk (hz.prodMk (hE.prodMk (hc.mul hEi)))
  have hG' : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ × ℂ × ℂ => p1ncLfGp q.1 q.2.1 q.2.2.1 q.2.2.2)
      (sdnl_cZ a, Z v, p1ncLfEp w, sdnl_cZ a * (p1ncLfEp w)⁻¹) :=
    hG.contDiffAt.restrict_scalars ℝ
  have hcomp := hG'.comp (a, v, w) hin
  exact hw.add hcomp

/-- **The ghost side is `C^∞` in `(a, v, w)`** at every point where `G₋` is analytic at
`(c(a), Z(v), c(a)/E₋(w), E₋(w))`, for `Z` smooth at `v`. -/
theorem p1nc_lf_Fm_contDiffAt {Z : E → ℂ} {a : ℂ} {v : E} {w : ℂ} (hZ : ContDiffAt ℝ ∞ Z v)
    (hG : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => p1ncLfGm q.1 q.2.1 q.2.2.1 q.2.2.2)
      (sdnl_cZ a, Z v, sdnl_cZ a * (p1ncLfEm w)⁻¹, p1ncLfEm w)) :
    ContDiffAt ℝ ∞ (fun p : ℂ × E × ℂ => p1ncLfFm (sdnl_cZ p.1) (Z p.2.1) p.2.2) (a, v, w) := by
  have hc : ContDiffAt ℝ ∞ (fun p : ℂ × E × ℂ => sdnl_cZ p.1) (a, v, w) :=
    sdnl_contDiff_cZ.contDiffAt.comp _ contDiffAt_fst
  have hz : ContDiffAt ℝ ∞ (fun p : ℂ × E × ℂ => Z p.2.1) (a, v, w) :=
    hZ.comp (a, v, w) (contDiffAt_fst.comp _ contDiffAt_snd)
  have hw : ContDiffAt ℝ ∞ (fun p : ℂ × E × ℂ => p.2.2) (a, v, w) :=
    contDiffAt_snd.comp _ contDiffAt_snd
  have hE : ContDiffAt ℝ ∞ (fun p : ℂ × E × ℂ => p1ncLfEm p.2.2) (a, v, w) :=
    p1nc_lf_contDiff_Em.contDiffAt.comp _ hw
  have hEi : ContDiffAt ℝ ∞ (fun p : ℂ × E × ℂ => (p1ncLfEm p.2.2)⁻¹) (a, v, w) :=
    hE.inv (p1nc_lf_Em_ne w)
  have hin : ContDiffAt ℝ ∞ (fun p : ℂ × E × ℂ =>
      (sdnl_cZ p.1, Z p.2.1, sdnl_cZ p.1 * (p1ncLfEm p.2.2)⁻¹, p1ncLfEm p.2.2)) (a, v, w) :=
    hc.prodMk (hz.prodMk ((hc.mul hEi).prodMk hE))
  have hG' : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ × ℂ × ℂ => p1ncLfGm q.1 q.2.1 q.2.2.1 q.2.2.2)
      (sdnl_cZ a, Z v, sdnl_cZ a * (p1ncLfEm w)⁻¹, p1ncLfEm w) :=
    hG.contDiffAt.restrict_scalars ℝ
  have hcomp := hG'.comp (a, v, w) hin
  exact hw.add hcomp

/-- **The small arguments on the neck `Z_a(−h)`**: for `a ≠ 0` and `h < Re w < R(a) − h`,
`|E₊(w)|`, `|c(a)/E₊(w)| ≤ e^{−2π(1 + h)}`. -/
theorem p1nc_lf_Ep_small {a w : ℂ} {h : ℝ} (ha : a ≠ 0) (h1 : h < w.re)
    (h2 : w.re < glLength a - h) :
    ‖p1ncLfEp w‖ ≤ Real.exp (-2 * Real.pi * (1 + h)) ∧
      ‖sdnl_cZ a * (p1ncLfEp w)⁻¹‖ ≤ Real.exp (-2 * Real.pi * (1 + h)) := by
  have hpi := Real.pi_pos
  have hn : ‖p1ncLfEp w‖ = Real.exp (-2 * Real.pi * (w.re + 1)) := by
    rw [p1ncLfEp, Complex.norm_exp]
    congr 1
    simp
  refine ⟨?_, ?_⟩
  · rw [hn]; exact Real.exp_le_exp.2 (by nlinarith)
  · rw [norm_mul, norm_inv, hn, sdnl_cZ_eq ha, nodeSa_norm_c, ← Real.exp_neg, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)

/-- **The small arguments on the ghost side of `Z_a(−h)`**: for `a ≠ 0` and
`−(R(a) − h) < Re w < −h`, `|c(a)/E₋(w)|`, `|E₋(w)| ≤ e^{−2π(1 + h)}`. -/
theorem p1nc_lf_Em_small {a w : ℂ} {h : ℝ} (ha : a ≠ 0) (h1 : w.re < -h)
    (h2 : -(glLength a - h) < w.re) :
    ‖sdnl_cZ a * (p1ncLfEm w)⁻¹‖ ≤ Real.exp (-2 * Real.pi * (1 + h)) ∧
      ‖p1ncLfEm w‖ ≤ Real.exp (-2 * Real.pi * (1 + h)) := by
  have hpi := Real.pi_pos
  have hn : ‖p1ncLfEm w‖ = Real.exp (2 * Real.pi * (w.re - 1)) := by
    rw [p1ncLfEm, Complex.norm_exp]
    congr 1
    simp
  refine ⟨?_, ?_⟩
  · rw [norm_mul, norm_inv, hn, sdnl_cZ_eq ha, nodeSa_norm_c, ← Real.exp_neg, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  · rw [hn]; exact Real.exp_le_exp.2 (by nlinarith)

/-- **The hypotheses of the analyticity statements hold at `z₀ = i`** (`λ = 1`). -/
theorem p1nc_lf_G_witness :
    Complex.I ≠ 0 ∧ p1ncLfDen 0 Complex.I ≠ 0 ∧ p1ncLfLam 0 Complex.I ≠ 0 ∧
      p1ncLfLam 0 Complex.I ∈ Complex.slitPlane := by
  refine ⟨Complex.I_ne_zero, by rw [p1nc_lfDen_I]; exact one_ne_zero,
    by rw [p1nc_lfLam_I]; exact one_ne_zero, by rw [p1nc_lfLam_I]; exact Complex.one_mem_slitPlane⟩

end Smooth

end GWMemoir
