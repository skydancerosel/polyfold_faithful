import GWMemoir.SaDiskNlPhi

/-!
# Lemma 3.14 for the Möbius coordinates: the parameter map at `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemma 3.14
(pp. 70–71), for the standard small disk structure `D` and the structure `D'` with the Möbius
coordinates `h_{β_x}`, `h_{β_y}` at the nodal points (`GWMemoir.SaDiskNlPhi`).

The parameter map `a'(a) = c⁻¹(U(κ(c(a))))` of `GWMemoir.SaDiskNlPhiPar`, extended by
`a'(0) = 0` (`sdnl_aZ`), is smooth on a full disc `|a| < ε`, through the exponential gluing
profile.  The method is that of `α_h` (`GWMemoir.H257Param`):

* `c(a) = e^{-2π(R(a) + 2)} a/|a|` is smooth on `ℂ` with `c(0) = 0` (`sdnl_cZ`): it is
  `e^{-2π(2 - e)} Ψ(E(a)) · (E(a)/|a|) a` with `E(a) = e^{-1/|a|}`, `Ψ(t) = e^{-2π/t}/t`
  (`sdnl_Ψ`, smooth by `expNegInvGlue.contDiff_polynomial_eval_inv_mul`) and `E/|a| = g_X(|a|²)`
  (`em257_contDiff_g`).
* `U(κ(c)) = c G(c)` with `G = dslope (U ∘ κ) 0` holomorphic near `0` and `G(0) = 1`
  (`sdnl_G_zero`, from `U'(0) = i/2`, `κ'(0) = -2i`).
* With `ℓ(a) = log|G(c(a))| / 2π`, a radial shift of the neck by `ℓ(a)` and a rotation by the
  argument of `G(c(a))`, both flat at `0`:

    `a'(a) = (G/|G|)(c(a)) · a / (1 + |a| E(a) ℓ(a) ℓ_{-1}(E(a) ℓ(a)))`   (`sdnl_a'_eq_aF`),

  with `ℓ_{-1}(x) = log(1 - x)/x` (`h257_ℓ`).  The right side `sdnl_aF` is smooth near `0`.

* **`sdnl_aZ_contDiffOn`**: `a ↦ a'(a)` is smooth on `|a| < ε`, `a'(0) = 0`.
* **`memoir_lemma_3_14_node_mob_phi`**: Lemma 3.14 between `D` and `D'`.
* **`memoir_lemma_3_14_node_mob_phi_witness`**: at `β_x = β_y = -1`, `h(z) = z/(1 - z)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex Polynomial

noncomputable section

namespace GWMemoir

open Neck Trans257

/-! ## 1. `c(a)` as a smooth function on `ℂ` -/

section CZ

/-- `Ψ(t) = e^{-2π/t}/t` for `t > 0`, `0` for `t ≤ 0`. -/
def sdnl_Ψ (t : ℝ) : ℝ :=
  (C (2 * Real.pi)⁻¹ * X).eval (t / (2 * Real.pi))⁻¹ * expNegInvGlue (t / (2 * Real.pi))

lemma sdnl_contDiff_Ψ : ContDiff ℝ ∞ sdnl_Ψ :=
  (expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) _).comp (contDiff_id.div_const _)

lemma sdnl_Ψ_pos {t : ℝ} (ht : 0 < t) :
    sdnl_Ψ t = t⁻¹ * Real.exp (-(2 * Real.pi) * t⁻¹) := by
  have hx : ¬ t / (2 * Real.pi) ≤ 0 := not_le.2 (by positivity)
  have hpi := Real.pi_pos
  simp only [sdnl_Ψ, eval_mul, eval_C, eval_X, expNegInvGlue, if_neg hx]
  congr 1
  · field_simp
  · congr 1; field_simp

/-- **`c(a)` extended by `c(0) = 0`**, `e^{-2π(2 - e)} Ψ(E(a)) g_X(|a|²) a`. -/
def sdnl_cZ (a : ℂ) : ℂ :=
  ((Real.exp (-2 * Real.pi * (2 - Real.exp 1)) * sdnl_Ψ (em257_E a) * em257_g X (‖a‖ ^ 2) :
    ℝ) : ℂ) * a

lemma sdnl_contDiff_cZ : ContDiff ℝ ∞ sdnl_cZ :=
  (ofRealCLM.contDiff.comp ((contDiff_const.mul (sdnl_contDiff_Ψ.comp em257_contDiff_E)).mul
    ((em257_contDiff_g X).comp (contDiff_norm_sq ℝ)))).mul contDiff_id

lemma sdnl_cZ_zero : sdnl_cZ 0 = 0 := by simp [sdnl_cZ]

lemma sdnl_cZ_eq {a : ℂ} (ha : a ≠ 0) : sdnl_cZ a = nodeSa_c a := by
  rw [sdnl_c_eq ha, sdnl_cZ]
  congr 2
  have hE := em257_E_of_ne ha
  have hEp := em257_E_pos ha
  rw [sdnl_Ψ_pos hEp, em257_g, eval_X, Real.sqrt_sq (norm_nonneg a)]
  change _ * (_ * Real.exp _) * (‖a‖⁻¹ * em257_E a) = _
  rw [hE, Real.exp_neg, inv_inv]
  have e1 : Real.exp ‖a‖⁻¹ * (Real.exp ‖a‖⁻¹)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.exp_pos _).ne'
  have e2 : Real.exp (-2 * Real.pi * (2 - Real.exp 1)) *
      Real.exp (-(2 * Real.pi) * Real.exp ‖a‖⁻¹) =
      Real.exp (-2 * Real.pi * (Real.exp ‖a‖⁻¹ - Real.exp 1 + 2)) := by
    rw [← Real.exp_add]; ring_nf
  linear_combination (Real.exp ‖a‖⁻¹ * (Real.exp ‖a‖⁻¹)⁻¹ * ‖a‖⁻¹) * e2 +
    (Real.exp (-2 * Real.pi * (Real.exp ‖a‖⁻¹ - Real.exp 1 + 2)) * ‖a‖⁻¹) * e1

end CZ

/-! ## 2. `U(κ(c)) = c G(c)` -/

section G

variable (βx βy : ℂ)

/-- `f(c) = U(κ(c))`. -/
def sdnl_f (c : ℂ) : ℂ := sdnl_U βx βy (nodeSa_kappa c)

/-- **`G = dslope f 0`**, `f(c) = c G(c)`. -/
def sdnl_G : ℂ → ℂ := dslope (sdnl_f βx βy) 0

/-- The open set on which `f` is holomorphic. -/
def sdnl_W : Set ℂ := {c : ℂ | ‖c‖ < 1 ∧ 0 < (sdnl_T βx βy (nodeSa_kappa c)).re ∧
  sdnl_s βx βy (nodeSa_kappa c) + sdnl_D βx βy (nodeSa_kappa c) ≠ 0}

variable {βx βy}

lemma sdnl_isOpen_W : IsOpen (sdnl_W βx βy) := by
  refine Metric.isOpen_iff.2 fun c ⟨k0, k1, k2⟩ => ?_
  have hk : ContinuousAt nodeSa_kappa c := (sdnl_differentiableAt_kappa k0).continuousAt
  have hc1 : ContinuousAt (fun c => (sdnl_T βx βy (nodeSa_kappa c)).re) c :=
    (continuous_re.comp sdnl_continuous_T).continuousAt.comp hk
  have hc2 : ContinuousAt (fun c => sdnl_s βx βy (nodeSa_kappa c) +
      sdnl_D βx βy (nodeSa_kappa c)) c :=
    ((sdnl_differentiable_s _).continuousAt.add ((sdnl_differentiable_T _).cpow_const
      (sdnl_mem_slit k1)).continuousAt).comp hk
  have hc0 : ContinuousAt (fun c : ℂ => ‖c‖) c := continuous_norm.continuousAt
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1
    ((hc0.eventually (gt_mem_nhds k0)).and
      ((hc1.eventually (lt_mem_nhds k1)).and (hc2.eventually_ne k2)))
  exact ⟨r, hr, fun y hy => hb hy⟩

lemma sdnl_mem_W0 : (0 : ℂ) ∈ sdnl_W βx βy := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [sdnl_kappa_zero, sdnl_T_zero]; norm_num
  · rw [sdnl_kappa_zero, sdnl_sD_zero]; norm_num

lemma sdnl_differentiableOn_f : DifferentiableOn ℂ (sdnl_f βx βy) (sdnl_W βx βy) :=
  fun c ⟨h0, h1, h2⟩ =>
    ((sdnl_differentiableAt_U h1 h2).comp c (sdnl_differentiableAt_kappa h0)).differentiableWithinAt

lemma sdnl_differentiableOn_G : DifferentiableOn ℂ (sdnl_G βx βy) (sdnl_W βx βy) :=
  (Complex.differentiableOn_dslope (sdnl_isOpen_W.mem_nhds sdnl_mem_W0)).2
    sdnl_differentiableOn_f

lemma sdnl_f_zero : sdnl_f βx βy 0 = 0 := by simp [sdnl_f, sdnl_kappa_zero, sdnl_U_zero]

lemma sdnl_f_eq (c : ℂ) : sdnl_f βx βy c = c * sdnl_G βx βy c := by
  have h := sub_smul_dslope (sdnl_f βx βy) 0 c
  rw [sub_zero, sdnl_f_zero, sub_zero, smul_eq_mul] at h
  exact h.symm

lemma sdnl_hasDerivAt_kappa : HasDerivAt nodeSa_kappa (-2 * I) 0 := by
  have h := ((hasDerivAt_id' (0 : ℂ)).const_mul (-2 * I)).div
    ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hasDerivAt_pow 2 (0 : ℂ))) (by norm_num)
  have e : ((fun y : ℂ => -2 * I * y) / ((fun _ : ℂ => (1 : ℂ)) - fun x : ℂ => x ^ 2)) =
      nodeSa_kappa := by
    funext z; rfl
  rw [e] at h
  exact h.congr_deriv (by simp)

lemma sdnl_hasDerivAt_U : HasDerivAt (sdnl_U βx βy) (I / 2) 0 := by
  have hsD : DifferentiableAt ℂ (fun κ => sdnl_s βx βy κ + sdnl_D βx βy κ) 0 :=
    (sdnl_differentiable_s 0).add ((sdnl_differentiable_T 0).cpow_const
      (sdnl_mem_slit (by rw [sdnl_T_zero]; norm_num)))
  have h := ((hasDerivAt_id' (0 : ℂ)).const_mul (2 * I)).div hsD.hasDerivAt
    (by rw [sdnl_sD_zero]; norm_num)
  have e : ((fun y : ℂ => 2 * I * y) / fun κ => sdnl_s βx βy κ + sdnl_D βx βy κ) =
      sdnl_U βx βy := by
    funext z; rfl
  rw [e] at h
  refine h.congr_deriv ?_
  rw [sdnl_sD_zero]
  ring

lemma sdnl_G_zero : sdnl_G βx βy 0 = 1 := by
  have h := sdnl_hasDerivAt_U.comp_of_eq (x := 0) sdnl_hasDerivAt_kappa
    sdnl_kappa_zero.symm (h₂ := sdnl_U βx βy)
  rw [sdnl_G, dslope_same]
  have h' : HasDerivAt (sdnl_f βx βy) (I / 2 * (-2 * I)) 0 := h
  rw [h'.deriv]
  linear_combination -I_sq

end G

/-! ## 3. The formula for `a'(a)` near `0` -/

section Formula

variable (βx βy : ℂ)

/-- `G(c(a))`. -/
def sdnl_g (a : ℂ) : ℂ := sdnl_G βx βy (sdnl_cZ a)

/-- The shift `ℓ(a) = log|G(c(a))| / 2π`. -/
def sdnl_ℓ (a : ℂ) : ℝ := Real.log ‖sdnl_g βx βy a‖ / (2 * Real.pi)

/-- **The formula**
`a'(a) = |G|⁻¹ G · a / (1 + |a| E(a) ℓ(a) ℓ_{-1}(E(a) ℓ(a)))`, `G = G(c(a))`. -/
def sdnl_aF (a : ℂ) : ℂ :=
  (((1 + (‖a‖ * em257_E a) * sdnl_ℓ βx βy a *
      h257_ℓ (-1) (em257_E a * sdnl_ℓ βx βy a))⁻¹ * ‖sdnl_g βx βy a‖⁻¹ : ℝ) : ℂ) *
    (sdnl_g βx βy a * a)

/-- **`a'(a)` extended by `a'(0) = 0`.** -/
def sdnl_aZ (a : ℂ) : ℂ := if a = 0 then 0 else sdnl_a' βx βy a

variable {βx βy}

lemma sdnl_aZ_zero : sdnl_aZ βx βy 0 = 0 := if_pos rfl

lemma sdnl_aZ_of_ne {a : ℂ} (ha : a ≠ 0) : sdnl_aZ βx βy a = sdnl_a' βx βy a := if_neg ha

lemma sdnl_aF_zero : sdnl_aF βx βy 0 = 0 := by simp [sdnl_aF]

lemma sdnl_g_zero : sdnl_g βx βy 0 = 1 := by rw [sdnl_g, sdnl_cZ_zero, sdnl_G_zero]

lemma sdnl_E_zero : em257_E 0 = 0 := by simp [em257_E]

lemma sdnl_contDiffAt_g : ContDiffAt ℝ ∞ (sdnl_g βx βy) 0 := by
  have hG : ContDiffAt ℝ ∞ (sdnl_G βx βy) (sdnl_cZ 0) := by
    rw [sdnl_cZ_zero]
    exact ((sdnl_differentiableOn_G.contDiffOn sdnl_isOpen_W).restrict_scalars ℝ).contDiffAt
      (sdnl_isOpen_W.mem_nhds sdnl_mem_W0)
  exact hG.comp 0 sdnl_contDiff_cZ.contDiffAt

/-- **The formula is smooth at `0`.** -/
theorem sdnl_contDiffAt_aF : ContDiffAt ℝ ∞ (sdnl_aF βx βy) 0 := by
  have hg := sdnl_contDiffAt_g (βx := βx) (βy := βy)
  have hg0 : sdnl_g βx βy 0 ≠ 0 := by rw [sdnl_g_zero]; exact one_ne_zero
  have hn : ContDiffAt ℝ ∞ (fun a => ‖sdnl_g βx βy a‖) 0 :=
    (contDiffAt_norm ℝ hg0).comp 0 hg
  have hn0 : ‖sdnl_g βx βy 0‖ ≠ 0 := norm_ne_zero_iff.2 hg0
  have hl : ContDiffAt ℝ ∞ (sdnl_ℓ βx βy) 0 :=
    ((Real.contDiffAt_log.2 hn0).comp 0 hn).div_const _
  have hx : ContDiffAt ℝ ∞ (fun a => em257_E a * sdnl_ℓ βx βy a) 0 :=
    em257_contDiff_E.contDiffAt.mul hl
  have hO : IsOpen {x : ℝ | 0 < 1 + (-1) * x} := isOpen_lt continuous_const (by fun_prop)
  have hh : ContDiffAt ℝ ∞ (h257_ℓ (-1)) (em257_E 0 * sdnl_ℓ βx βy 0) :=
    (h257_contDiffOn_ℓ (-1)).contDiffAt (hO.mem_nhds (by simp [sdnl_E_zero]))
  have hhx : ContDiffAt ℝ ∞ (fun a => h257_ℓ (-1) (em257_E a * sdnl_ℓ βx βy a)) 0 :=
    ContDiffAt.comp (g := h257_ℓ (-1)) (f := fun a => em257_E a * sdnl_ℓ βx βy a) 0 hh hx
  have hden : ContDiffAt ℝ ∞ (fun a => 1 + (‖a‖ * em257_E a) * sdnl_ℓ βx βy a *
      h257_ℓ (-1) (em257_E a * sdnl_ℓ βx βy a)) 0 :=
    contDiffAt_const.add ((em257_contDiff_normE.contDiffAt.mul hl).mul hhx)
  have hden0 : 1 + (‖(0 : ℂ)‖ * em257_E 0) * sdnl_ℓ βx βy 0 *
      h257_ℓ (-1) (em257_E 0 * sdnl_ℓ βx βy 0) ≠ 0 := by simp
  have hr : ContDiffAt ℝ ∞ (fun a => (1 + (‖a‖ * em257_E a) * sdnl_ℓ βx βy a *
      h257_ℓ (-1) (em257_E a * sdnl_ℓ βx βy a))⁻¹ * ‖sdnl_g βx βy a‖⁻¹) 0 :=
    (hden.inv hden0).mul (hn.inv hn0)
  exact (ofRealCLM.contDiff.contDiffAt.comp 0 hr).mul (hg.mul contDiffAt_id)

/-- **`a'(a)` is given by the formula** for admissible `a` with `|G(c(a)) - 1| < 1/2`. -/
theorem sdnl_a'_eq_aF {a : ℂ} (hg : sdnl_Good βx βy a)
    (hg1 : ‖sdnl_g βx βy a - 1‖ < 1 / 2) : sdnl_a' βx βy a = sdnl_aF βx βy a := by
  have ha := hg.1
  obtain ⟨hu0, -, -, -, -⟩ := sdnl_Good_spec hg
  have hU := hg.2.2.2.2
  set c := nodeSa_c a with hcdef
  set γ := sdnl_g βx βy a with hγdef
  have hγc : γ = sdnl_G βx βy c := by rw [hγdef, sdnl_g, sdnl_cZ_eq ha]
  have hfu : sdnl_U βx βy (nodeSa_kappa c) = c * γ := by rw [hγc]; exact sdnl_f_eq c
  have hγ0 : γ ≠ 0 := fun h => by rw [h, zero_sub, norm_neg, norm_one] at hg1; linarith
  have hγn : 0 < ‖γ‖ := norm_pos_iff.2 hγ0
  have hγ1 : ‖γ‖ < 3 / 2 := by
    have := norm_sub_norm_le γ 1; rw [norm_one] at this; linarith
  have hc0 : c ≠ 0 := nodeSa_c_ne_zero a
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hr : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hpi := Real.pi_pos
  set ℓ := sdnl_ℓ βx βy a with hℓdef
  set E := em257_E a with hEdef
  have hℓ1 : ℓ < 1 := by
    have h1 := Real.log_le_sub_one_of_pos hγn
    rw [hℓdef, sdnl_ℓ, ← hγdef, div_lt_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hE0 : 0 ≤ E := em257_E_nonneg a
  have hE1 : E ≤ 1 := em257_E_le_one a
  have hEℓ : 0 < 1 - E * ℓ := by
    rcases le_or_gt ℓ 0 with h | h
    · nlinarith
    · nlinarith
  have hEe : E * Real.exp ‖a‖⁻¹ = 1 := h257_E_mul_exp ha
  -- `X(cγ) = e^{1/|a|}(1 - E ℓ)`
  have hlc : Real.log ‖c‖ / (2 * Real.pi) = -(glLength a + 2) := by
    rw [hcdef, nodeSa_norm_c, Real.log_exp]; field_simp
  have hX : sdnl_X (c * γ) = Real.exp ‖a‖⁻¹ * (1 - E * ℓ) := by
    rw [sdnl_X, norm_mul, Real.log_mul hcn.ne' hγn.ne', add_div, hlc, glLength, expProfile]
    have : Real.log ‖γ‖ / (2 * Real.pi) = ℓ := by rw [hℓdef, sdnl_ℓ]
    rw [this]
    linear_combination ℓ * hEe
  have hL : Real.log (1 - E * ℓ) = E * ℓ * h257_ℓ (-1) (E * ℓ) := by
    have := h257_mul_ℓ (-1) (x := E * ℓ) (by linarith)
    rw [this]; congr 1; ring
  have hlogX : Real.log (sdnl_X (c * γ)) = ‖a‖⁻¹ + E * ℓ * h257_ℓ (-1) (E * ℓ) := by
    rw [hX, Real.log_mul (Real.exp_pos _).ne' hEℓ.ne', Real.log_exp, hL]
  -- `log X > 2`
  have hXgt := sdnl_X_gt hu0 hU
  rw [hfu] at hXgt
  have hA : 2 < ‖a‖⁻¹ + E * ℓ * h257_ℓ (-1) (E * ℓ) := by
    rw [← hlogX, Real.lt_log_iff_exp_lt ((Real.exp_pos 2).trans hXgt)]; exact hXgt
  have hc2 : c = ((‖c‖ * ‖a‖⁻¹ : ℝ) : ℂ) * a := by
    rw [hcdef, nodeSa_norm_c, glLength, expProfile]; exact sdnl_c_eq ha
  have hden : 1 + (‖a‖ * E) * ℓ * h257_ℓ (-1) (E * ℓ) =
      ‖a‖ * (‖a‖⁻¹ + E * ℓ * h257_ℓ (-1) (E * ℓ)) := by
    field_simp
  have hs : (‖a‖⁻¹ + E * ℓ * h257_ℓ (-1) (E * ℓ))⁻¹ * (‖c‖ * ‖γ‖)⁻¹ * (‖c‖ * ‖a‖⁻¹) =
      (1 + (‖a‖ * E) * ℓ * h257_ℓ (-1) (E * ℓ))⁻¹ * ‖γ‖⁻¹ := by
    rw [hden]
    have : ‖a‖⁻¹ + E * ℓ * h257_ℓ (-1) (E * ℓ) ≠ 0 := by linarith
    field_simp
  unfold sdnl_a'
  rw [hfu, sdnl_cinv, hlogX, norm_mul, sdnl_aF, ← hγdef, ← hℓdef, ← hEdef]
  have hcγ : c * γ = ((‖c‖ * ‖a‖⁻¹ : ℝ) : ℂ) * (γ * a) := by
    conv_lhs => rw [hc2]
    ring
  calc (((‖a‖⁻¹ + E * ℓ * h257_ℓ (-1) (E * ℓ))⁻¹ * (‖c‖ * ‖γ‖)⁻¹ : ℝ) : ℂ) * (c * γ)
      = (((‖a‖⁻¹ + E * ℓ * h257_ℓ (-1) (E * ℓ))⁻¹ * (‖c‖ * ‖γ‖)⁻¹ * (‖c‖ * ‖a‖⁻¹) : ℝ) :
          ℂ) * (γ * a) := by
        rw [hcγ]
        push_cast; ring
    _ = _ := by rw [hs]

end Formula

/-! ## 4. Smoothness of `a ↦ a'(a)` on a full disc -/

/-- **`a ↦ a'(a)`, with `a'(0) = 0`, is smooth on a disc `|a| < ε`**, and every
`0 < |a| < ε` is admissible. -/
theorem sdnl_aZ_contDiffOn (βx βy : ℂ) : ∃ ε > 0, ε ≤ 1 / 2 ∧
    (∀ a : ℂ, a ≠ 0 → ‖a‖ < ε → sdnl_Good βx βy a) ∧
    sdnl_aZ βx βy 0 = 0 ∧ ContDiffOn ℝ ∞ (sdnl_aZ βx βy) (Metric.ball 0 ε) := by
  obtain ⟨ε, hε, hε2, hgood, hsm⟩ := sdnl_exists_eps (βx := βx) (βy := βy)
  refine ⟨ε, hε, hε2, hgood, sdnl_aZ_zero, fun a ha => ?_⟩
  have haε : ‖a‖ < ε := by rwa [Metric.mem_ball, dist_zero_right] at ha
  by_cases ha0 : a = 0
  · subst ha0
    refine ((sdnl_contDiffAt_aF (βx := βx) (βy := βy)).congr_of_eventuallyEq ?_).contDiffWithinAt
    have hgc : ContinuousAt (sdnl_g βx βy) 0 := sdnl_contDiffAt_g.continuousAt
    have h1 : ∀ᶠ a in 𝓝 (0 : ℂ), ‖sdnl_g βx βy a - 1‖ < 1 / 2 := by
      have := (continuous_norm.continuousAt.comp (hgc.sub continuousAt_const) :
        ContinuousAt (fun a => ‖sdnl_g βx βy a - 1‖) 0)
      refine this.eventually (gt_mem_nhds ?_)
      simp [sdnl_g_zero]
    filter_upwards [h1, Metric.ball_mem_nhds (0 : ℂ) hε] with b hb1 hb2
    by_cases hb0 : b = 0
    · subst hb0; rw [sdnl_aZ_zero, sdnl_aF_zero]
    · rw [sdnl_aZ_of_ne hb0]
      exact sdnl_a'_eq_aF (hgood b hb0 (by rwa [Metric.mem_ball, dist_zero_right] at hb2)) hb1
  · have hS : IsOpen {a : ℂ | a ≠ 0 ∧ ‖a‖ < ε} :=
      isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
    have hd : ContDiffAt ℝ ∞ (sdnl_a' βx βy) a := hsm.contDiffAt (hS.mem_nhds ⟨ha0, haε⟩)
    refine (hd.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [isOpen_ne.mem_nhds ha0] with b hb
    exact sdnl_aZ_of_ne hb

/-! ## 5. Lemma 3.14 between `D` and `D'`, and the witness -/

/-- **Lemma 3.14 between the standard small disk structure `D` and the structure `D'` with the
Möbius coordinates `h_{β_x}`, `h_{β_y}` at the nodal points.**  There is `ε ∈ (0, 1/2]` such
that the parameter map `a ↦ a'(a)`, `a'(0) = 0`, is smooth on `|a| < ε` (through the
exponential gluing profile), and for every `0 < |a| < ε`: `0 < |a'(a)| < 1/2`, and
`φ_a = Φ'_{a'}⁻¹ ∘ μ ∘ Φ_a : (S_a, j(a)) → (S'_{a'}, j'(a'))` is a bijection, smooth,
holomorphic, and maps each marked point of `S_a` to the corresponding marked point of
`S'_{a'}`. -/
theorem memoir_lemma_3_14_node_mob_phi {βx βy : ℂ} (hβx0 : βx ≠ 0) (hβy0 : βy ≠ 0)
    (hβx : ‖βx‖ ≤ 1) (hβy : ‖βy‖ ≤ 1) :
    ∃ ε > 0, ε ≤ 1 / 2 ∧ sdnl_aZ βx βy 0 = 0 ∧
      ContDiffOn ℝ ∞ (sdnl_aZ βx βy) (Metric.ball 0 ε) ∧
      ∀ a : ℂ, a ≠ 0 → ‖a‖ < ε → sdnl_aZ βx βy a = sdnl_a' βx βy a ∧
        ∃ hg : sdnl_Good βx βy a,
        sdnl_a' βx βy a ≠ 0 ∧ ‖sdnl_a' βx βy a‖ < 1 / 2 ∧
        Bijective (sdnl_φ hβx0 hβy0 hβx hβy hg) ∧
        ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (sdnl_φ hβx0 hβy0 hβx hβy hg) ∧
        (∀ x : sdnl_S hg,
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_φ hβx0 hβy0 hβx hβy hg) x).comp
              ((nodeSaMfd_j : AlmostComplexStructure E2 (sdnl_S hg)).J x) =
            ((sdnl_j hβx0 hβy0 hβx hβy (sdnl_Good_ne' hg) (sdnl_Good_lt' hg)).J
                (sdnl_φ hβx0 hβy0 hβx hβy hg x)).comp
              (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_φ hβx0 hβy0 hβx hβy hg) x)) ∧
        ∀ i : Fin 4, sdnl_φ hβx0 hβy0 hβx hβy hg
            (nodeU_markedSa nodeU_stdDisks (glLength a) i) =
          nodeU_markedSa (sdnl_Disks hβx0 hβy0 hβx hβy) (glLength (sdnl_a' βx βy a)) i := by
  obtain ⟨ε, hε, hε2, hgood, h0, hsm⟩ := sdnl_aZ_contDiffOn βx βy
  refine ⟨ε, hε, hε2, h0, hsm, fun a ha0 ha => ⟨sdnl_aZ_of_ne ha0, ?_⟩⟩
  have hg := hgood a ha0 ha
  obtain ⟨-, -, h1, h2, -⟩ := sdnl_Good_spec hg
  exact ⟨hg, h1, h2, sdnl_φ_bijective hβx0 hβy0 hβx hβy hg,
    sdnl_φ_smooth hβx0 hβy0 hβx hβy hg, sdnl_φ_holo hβx0 hβy0 hβx hβy hg,
    sdnl_φ_marked hβx0 hβy0 hβx hβy hg⟩

/-- **The witness**: at `β_x = β_y = -1` the coordinate change at both nodal points is
`h(z) = z/(1 - z) = z + z² + …`, not a scaling near `0`; the parameter map `a ↦ a'(a)`,
`a'(0) = 0`, is smooth on a disc `|a| < ε`; and at `a = ε/2` the map `φ_a` is a holomorphic
bijection `S_a → S'_{a'}` keeping the marked points, with `a' ≠ 0`. -/
theorem memoir_lemma_3_14_node_mob_phi_witness :
    (∀ z : ℂ, sdnl_h (-1) z = z / (1 - z)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ l : ℂ, ¬ ∀ z : ℂ, ‖z‖ < ε → sdnl_h (-1) z = l * z) ∧
    ∃ ε > 0, sdnl_aZ (-1) (-1) 0 = 0 ∧ ContDiffOn ℝ ∞ (sdnl_aZ (-1) (-1)) (Metric.ball 0 ε) ∧
    ∃ a : ℂ, a ≠ 0 ∧ ‖a‖ < ε ∧ ∃ hg : sdnl_Good (-1) (-1) a,
      sdnl_a' (-1) (-1) a ≠ 0 ∧
      Bijective (sdnl_φ sdnl_neg_one_ne sdnl_neg_one_ne sdnl_norm_neg_one sdnl_norm_neg_one hg) ∧
      (∀ x : sdnl_S hg,
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_φ sdnl_neg_one_ne sdnl_neg_one_ne sdnl_norm_neg_one
            sdnl_norm_neg_one hg) x).comp
            ((nodeSaMfd_j : AlmostComplexStructure E2 (sdnl_S hg)).J x) =
          ((sdnl_j sdnl_neg_one_ne sdnl_neg_one_ne sdnl_norm_neg_one sdnl_norm_neg_one
              (sdnl_Good_ne' hg) (sdnl_Good_lt' hg)).J
              (sdnl_φ sdnl_neg_one_ne sdnl_neg_one_ne sdnl_norm_neg_one sdnl_norm_neg_one hg
                x)).comp
            (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdnl_φ sdnl_neg_one_ne sdnl_neg_one_ne
              sdnl_norm_neg_one sdnl_norm_neg_one hg) x)) ∧
      ∀ i : Fin 4, sdnl_φ sdnl_neg_one_ne sdnl_neg_one_ne sdnl_norm_neg_one sdnl_norm_neg_one hg
          (nodeU_markedSa nodeU_stdDisks (glLength a) i) =
        nodeU_markedSa (sdnl_Disks sdnl_neg_one_ne sdnl_neg_one_ne sdnl_norm_neg_one
          sdnl_norm_neg_one) (glLength (sdnl_a' (-1) (-1) a)) i := by
  obtain ⟨h1, -, -, h4, -⟩ := memoir_lemma_3_14_node_mob_witness_partial
  obtain ⟨ε, hε, -, h0, hsm, hall⟩ := memoir_lemma_3_14_node_mob_phi sdnl_neg_one_ne
    sdnl_neg_one_ne sdnl_norm_neg_one sdnl_norm_neg_one
  have ha0 : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have ha : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  obtain ⟨-, hg, k1, -, k3, -, k5, k6⟩ := hall _ ha0 ha
  exact ⟨h1, h4, ε, hε, h0, hsm, _, ha0, ha, hg, k1, k3, k5, k6⟩

end GWMemoir
