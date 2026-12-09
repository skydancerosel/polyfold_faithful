import GWMemoir.Torus4GlobS2
import GWMemoir.GwIsoLenRho

/-!
# The cross-ratio on `Z_{0,4}(T^{2n})`: the coordinate `a ↦ λ(a)` at the nodal domains

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 (the map
`Z → M̄_{g,m}`, p. 8), Definition 2.12 and §2.4 (the exponential gluing profile
`φ(r) = e^{1/r} - e`, p. 43), for four marked points, where `M̄_{0,4} ≅ CP¹ ≅ S²` through the
cross-ratio.

In the coordinate `χ` of the smooth chart (`GWMemoir.Torus4Base`) the marked points of `S(κ)` are
`1, ∞, 0, κ`, so the cross-ratio of `S(κ)` is `κ`, the image of the fourth point under the Möbius
map sending the first three to `1, ∞, 0`; on `S² ≅ CP¹` it is the point `χ⁻¹(κ)`.  At the nodal
domains it takes the values `0` (`12 | 34`), `∞` (`13 | 24`) and `1` (`14 | 23`), the ends
`t4gEndF` of `GWMemoir.Torus4GlobT3`, as the relabellings `t4gMs` of `GWMemoir.Torus4GlobS2` give.

On the nodal chart of the splitting `s`, the cross-ratio of the object over `a ≠ 0` is
`m_s(λ(a))`, `λ(a) = κ(c(a))` (`t4gLam`), with `c(a) = e^{-2π(φ(|a|) + 2)} a/|a|`.  The map
`a ↦ c(a)` is not holomorphic in `a` (the profile `φ` enters through `|a|`), but extended by
`c(0) = 0` it is `C^∞` on `ℂ`, flat at `0`: with `t = |a|²`,
`c(a) = g(t) a`, `g(t) = e^{-2π(2 - e)} · t^{-1/2} e^{-t^{-1/2}} · F(e^{-t^{-1/2}})`,
`F(x) = x⁻¹ e^{-2π/x}`, a product of `C^∞` functions (`gwIsoLen_contDiff_polyN`,
`expNegInvGlue`).  Moreover `|c(a)| < 1` for every `a`, so `κ(c(a)) = -2ic/(1 - c²)` is `C^∞` on
`ℂ` as well.

## What is formalized

* `t4γF`, `t4γG`, **`t4γG_contDiff`**; **`t4γ_cc_eq`**: `c(a) = g(|a|²) a` (with `c(0) = 0`,
  `nodeDef212_cc`); **`t4γ_cc_contDiff`**; `t4γ_norm_cc_lt_one`.
* `t4γLam` (`λ` extended by `λ(0) = 0`), `t4γLam_eq` (`= t4gLam` off `0`),
  **`t4γLam_contDiff`**.
* `t4γEnd s`: `e₂, -e₂, e₀` (the points `χ = 0, ∞, 1`); **`t4γNode s a`**: the cross-ratio of the
  object of the nodal chart `s` over `a`, as a point of `S²`; **`t4γNode_contMDiff`**,
  `t4γNode_zero` (the end), **`t4γNode_of_ne`** (`χ⁻¹(m_s(λ(a)))`).
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter Real

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The flat radial factor -/

section Flat

/-- `F(x) = x⁻¹ e^{-2π/x}` for `x > 0`, `0` for `x ≤ 0`. -/
def t4γF (x : ℝ) : ℝ := x⁻¹ * expNegInvGlue (x / (2 * π))

lemma t4γF_eq (x : ℝ) : t4γF x =
    (2 * π)⁻¹ * ((Polynomial.X : Polynomial ℝ).eval (x / (2 * π))⁻¹ *
      expNegInvGlue (x / (2 * π))) := by
  have hpi : (2 * π) ≠ 0 := by positivity
  rw [t4γF, Polynomial.eval_X, inv_div, ← mul_assoc]
  congr 1
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · field_simp

theorem t4γF_contDiff : ContDiff ℝ ∞ t4γF := by
  have h := (expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤)
    (Polynomial.X : Polynomial ℝ)).comp (contDiff_id.div_const (2 * π))
  have e : t4γF = fun x => (2 * π)⁻¹ * ((fun y => (Polynomial.X : Polynomial ℝ).eval y⁻¹ *
      expNegInvGlue y) ∘ fun x => id x / (2 * π)) x := funext t4γF_eq
  rw [e]
  exact contDiff_const.mul h

lemma t4γF_pos_eq {x : ℝ} (hx : 0 < x) : t4γF x = x⁻¹ * exp (-(2 * π) / x) := by
  have hpi : 0 < 2 * π := by positivity
  rw [t4γF, expNegInvGlue, if_neg (not_le.2 (div_pos hx hpi)), inv_div]
  congr 2
  ring

/-- `g(t) = e^{-2π(2 - e)} t^{-1/2} e^{-t^{-1/2}} F(e^{-t^{-1/2}})`; for `t = r² > 0` it is
`r⁻¹ e^{-2π(e^{1/r} - e + 2)}`. -/
def t4γG (t : ℝ) : ℝ :=
  exp (-2 * π * (2 - exp 1)) * (((√t)⁻¹ * gwIsoLen_N t) * t4γF (gwIsoLen_N t))

/-- **`g` is `C^∞` on `ℝ`.** -/
theorem t4γG_contDiff : ContDiff ℝ ∞ t4γG := by
  have h1 : ContDiff ℝ ∞ fun t => (√t)⁻¹ * gwIsoLen_N t := by
    have := gwIsoLen_contDiff_polyN (n := ⊤) (Polynomial.X : Polynomial ℝ)
    simpa only [Polynomial.eval_X] using this
  exact contDiff_const.mul (h1.mul (t4γF_contDiff.comp gwIsoLen_N_contDiff))

lemma t4γG_sq {r : ℝ} (hr : 0 < r) :
    t4γG (r ^ 2) = r⁻¹ * exp (-2 * π * (exp r⁻¹ - exp 1 + 2)) := by
  have hs : √(r ^ 2) = r := Real.sqrt_sq hr.le
  have hN : gwIsoLen_N (r ^ 2) = exp (-r⁻¹) := by
    rw [gwIsoLen_N_pos (by positivity), hs]
  rw [t4γG, hN, hs, t4γF_pos_eq (exp_pos _)]
  have e1 : (exp (-r⁻¹))⁻¹ = exp r⁻¹ := by rw [exp_neg, inv_inv]
  have e2 : -(2 * π) / exp (-r⁻¹) = -(2 * π) * exp r⁻¹ := by
    rw [div_eq_mul_inv, e1]
  rw [e1, e2]
  have e3 : exp (-2 * π * (exp r⁻¹ - exp 1 + 2)) =
      exp (-2 * π * (2 - exp 1)) * exp (-(2 * π) * exp r⁻¹) := by
    rw [← exp_add]; congr 1; ring
  rw [e3]
  have e4 : exp (-r⁻¹) * exp r⁻¹ = 1 := by rw [← exp_add]; simp
  calc exp (-2 * π * (2 - exp 1)) * (r⁻¹ * exp (-r⁻¹) * (exp r⁻¹ * exp (-(2 * π) * exp r⁻¹)))
      = exp (-2 * π * (2 - exp 1)) * (r⁻¹ * (exp (-r⁻¹) * exp r⁻¹) *
          exp (-(2 * π) * exp r⁻¹)) := by ring
    _ = _ := by rw [e4]; ring

end Flat

/-! ## 2. The gluing constant `c(a)` and the coordinate `λ(a)` on all of `ℂ` -/

section Coord

/-- **`c(a) = g(|a|²) a`**, also at `a = 0` (`c(0) = 0`). -/
theorem t4γ_cc_eq (a : ℂ) : nodeDef212_cc a = ((t4γG (‖a‖ ^ 2) : ℝ) : ℂ) * a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [nodeDef212_cc_zero, mul_zero]
  have hr : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [nodeDef212_cc_of_ne ha, nodeSa_c_eq ha, t4γG_sq hr, glLength, expProfile]
  have e : -2 * π * (exp ‖a‖⁻¹ - exp 1 + 2) = -2 * π * (exp ‖a‖⁻¹ - exp 1 + 2) := rfl
  push_cast
  field_simp

/-- **`a ↦ c(a)`, extended by `c(0) = 0`, is `C^∞` on `ℂ`** (flat at `0`). -/
theorem t4γ_cc_contDiff : ContDiff ℝ ∞ nodeDef212_cc := by
  have h : ContDiff ℝ ∞ fun a : ℂ => ((t4γG (‖a‖ ^ 2) : ℝ) : ℂ) * a :=
    (Complex.ofRealCLM.contDiff.comp (t4γG_contDiff.comp (contDiff_norm_sq ℝ))).mul contDiff_id
  rwa [show nodeDef212_cc = fun a : ℂ => ((t4γG (‖a‖ ^ 2) : ℝ) : ℂ) * a from funext t4γ_cc_eq]

/-- `|c(a)| < 1` for every `a`. -/
lemma t4γ_norm_cc_lt_one (a : ℂ) : ‖nodeDef212_cc a‖ < 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [nodeDef212_cc_zero, norm_zero]; exact one_pos
  rw [nodeDef212_cc_of_ne ha, nodeSa_norm_c, glLength, expProfile]
  rw [Real.exp_lt_one_iff]
  have h1 : 1 < exp ‖a‖⁻¹ := one_lt_exp_iff.2 (inv_pos.2 (norm_pos_iff.2 ha))
  have h2 : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
  have : 0 < exp ‖a‖⁻¹ - exp 1 + 2 := by linarith
  nlinarith [pi_pos]

lemma t4γ_one_sub_sq_ne (a : ℂ) : 1 - nodeDef212_cc a ^ 2 ≠ 0 :=
  nodeSa_one_sub_sq_ne (t4γ_norm_cc_lt_one a)

/-- **The coordinate `λ(a) = κ(c(a))` extended by `λ(0) = 0`.** -/
def t4γLam (a : ℂ) : ℂ := nodeSa_kappa (nodeDef212_cc a)

lemma t4γLam_zero : t4γLam 0 = 0 := by
  rw [t4γLam, nodeDef212_cc_zero, nodeSa_kappa]; simp

lemma t4γLam_eq {a : ℂ} (ha : a ≠ 0) : t4γLam a = t4gLam a := by
  rw [t4γLam, t4gLam, nodeDef212_cc_of_ne ha]

/-- **`λ` is `C^∞` on `ℂ`.** -/
theorem t4γLam_contDiff : ContDiff ℝ ∞ t4γLam := by
  have hc := t4γ_cc_contDiff
  have hnum : ContDiff ℝ ∞ fun a => -2 * Complex.I * nodeDef212_cc a :=
    contDiff_const.mul hc
  have hden : ContDiff ℝ ∞ fun a => (1 - nodeDef212_cc a ^ 2)⁻¹ :=
    (contDiff_const.sub (hc.pow 2)).inv t4γ_one_sub_sq_ne
  have e : t4γLam = fun a => -2 * Complex.I * nodeDef212_cc a * (1 - nodeDef212_cc a ^ 2)⁻¹ :=
    funext fun a => by rw [t4γLam, nodeSa_kappa, div_eq_mul_inv]
  rw [e]
  exact hnum.mul hden

end Coord

/-! ## 3. The cross-ratio on the nodal charts, as a point of `S²` -/

section Node

/-- **The cross-ratio of the nodal domains**: `e₂ = χ⁻¹(0)` for `12 | 34`, `-e₂` (the point
`χ = ∞`) for `13 | 24`, `e₀ = χ⁻¹(1)` for `14 | 23`. -/
def t4γEnd (s : Fin 3) : S2 := ![pt 2, -pt 2, pt 0] s

/-- **The cross-ratio of the object of the nodal chart `s` over the parameter `a`**:
`χ⁻¹(λ)`, `σ₁⁻¹(λ) = χ⁻¹(1/λ)`, `χ⁻¹(1 - λ)` with `λ = λ(a)`. -/
def t4γNode (s : Fin 3) (a : ℂ) : S2 :=
  ![nodeU_chart.symm (t4γLam a), sig.symm (t4γLam a), nodeU_chart.symm (1 - t4γLam a)] s

/-- **`a ↦ t4γNode s a` is `C^∞` from `ℂ` to `S²`.** -/
theorem t4γNode_contMDiff (s : Fin 3) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (t4γNode s) := by
  have hL : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ t4γLam := t4γLam_contDiff.contMDiff
  have hL' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun a => 1 - t4γLam a :=
    (contDiff_const.sub t4γLam_contDiff).contMDiff
  fin_cases s
  · exact (contMDiff_holChart_symm (-1) (by norm_num)).comp hL
  · exact (contMDiff_holChart_symm 1 (by norm_num)).comp hL
  · exact (contMDiff_holChart_symm (-1) (by norm_num)).comp hL'

/-- **Over `a = 0` the cross-ratio is the end of the splitting.** -/
theorem t4γNode_zero (s : Fin 3) : t4γNode s 0 = t4γEnd s := by
  fin_cases s
  · change nodeU_chart.symm (t4γLam 0) = pt 2
    rw [t4γLam_zero, nodeSa_chi_symm_zero]
  · change sig.symm (t4γLam 0) = -pt 2
    rw [t4γLam_zero, nodeSa_sig_symm_zero]
  · change nodeU_chart.symm (1 - t4γLam 0) = pt 0
    rw [t4γLam_zero, sub_zero, nodeSa_chi_symm_one]

/-- **Over `0 < |a| < 1/2` the cross-ratio is `χ⁻¹(m_s(λ(a)))`**, `m_s(κ) = κ, 1/κ, 1 - κ`
(`t4gMs`). -/
theorem t4γNode_of_ne (s : Fin 3) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    t4γNode s a = nodeU_chart.symm (t4gMs s (t4gLam a)) := by
  fin_cases s
  · change nodeU_chart.symm (t4γLam a) = nodeU_chart.symm (t4gLam a)
    rw [t4γLam_eq ha0]
  · change sig.symm (t4γLam a) = nodeU_chart.symm (t4gLam a)⁻¹
    rw [t4γLam_eq ha0, nodeSa_chi_symm_inv (t4gLam_ne_zero ha0 ha)]
  · change nodeU_chart.symm (1 - t4γLam a) = nodeU_chart.symm (1 - t4gLam a)
    rw [t4γLam_eq ha0]

/-- The three ends are distinct. -/
theorem t4γEnd_injective : Injective t4γEnd := by
  intro s s' h
  have h2 := congrArg (fun y : S2 => (y : E3) 2) h
  fin_cases s <;> fin_cases s' <;> first
    | rfl
    | (exfalso; simp [t4γEnd, pt] at h2; try norm_num at h2)

/-- **The cross-ratio of `S(κ)`, `κ ≠ 0, 1`, is none of the ends.** -/
theorem t4γEnd_ne (s : Fin 3) {κ : ℂ} (h0 : κ ≠ 0) (h1 : κ ≠ 1) :
    nodeU_chart.symm κ ≠ t4γEnd s := by
  fin_cases s
  · change nodeU_chart.symm κ ≠ pt 2
    rw [← nodeSa_chi_symm_zero]
    exact fun h => h0 (nodeU_chart_symm_injective h)
  · exact nodeSa_chi_symm_ne κ
  · change nodeU_chart.symm κ ≠ pt 0
    rw [← nodeSa_chi_symm_one]
    exact fun h => h1 (nodeU_chart_symm_injective h)

end Node

end GWMemoir
