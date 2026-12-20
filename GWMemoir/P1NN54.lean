import GWMemoir.P1NN53

/-!
# Two ghost-bubble charts of one stratum: the pieces of the neck corrections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.1, (5.4)–(5.5),
for the neck maps of the transition between the ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`
(Lemmas 3.14–3.17).

The corrections of the neck maps are `Lg(κ₂ ζ̃) − Lg(κ₁ ξ̃)` with

* `Lg(u) = log(1 + u ρ(u))/2π`, `ρ = 1` on `|u| ≤ 1/2`, `ρ = 0` on `|u|² ≥ 1/2` (`p1ncLfLg`):
  smooth on `ℂ` with compact support, `Lg(0) = 0` and `e^{2π Lg(u)} = 1 + u` for `|u| ≤ 1/2`;
* `ζ̃(z) = ψ(Re z − s₀) e^{−2π(z + 1)}` (`p1ncLfZt`), equal to `e^{−2π(z + 1)}` for `Re z ≥ s₀`;
* `ξ̃(p, z) = β(p) α(a) e^{2πi Im z} Θ_m(E(a), Re z)` (`p1ncLfXi`), equal to
  `c(a) e^{2π(z + 1)}` where `β = 1`, `a ≠ 0` and `Re z ≤ R(a)/2 + Δ` (`m = e^{2πΔ}`,
  `p1nc_lf_Xi_val`), and to `0` for `a = 0`.

## Main results

* `p1nc_lf_bdd_phase`, `p1nc_lf_bdd_Lg`, `p1nc_lf_Lg_exp`, `p1nc_lf_dec_Zt`, **`p1nc_lf_dec_Xi`**,
  **`p1nc_lf_dec_Rem`**: the correction `p1ncLfRem` decays with every rate `0 ≤ ε < 2π`.
* `p1nc_lf_cZ_exp`: `c(a) e^{2π(z + 1)} = α(a) e^{2πi Im z} Ψ(E(a)) e^{2π Re z}`.
* **`p1nc_lf_em257_decayP`**, **`p1nc_lf_em257_decayM`**, `p1nc_lf_unifDecayP`,
  `p1nc_lf_unifDecayM`: from `p1ncLfDec` to the decay conditions `em257_Decay` (with the shift
  by `h`) and `wide257_UnifDecay` of the normal form.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Nat
open Set Function Filter Metric Polynomial

noncomputable section

namespace GWMemoir

open Neck (glLength)
open Neck.Trans257 (glw257_mul_le glw257_comp_le glw257_comp_clm_le glw257_iter_of_ev
  glw257_ψ glw257_ψ_bound glw257_contDiff_ψ glw257_ψ_one glw257_ψ_zero glw257_ψ_nonneg
  glw257_ψ_le_one em257_E em257_contDiff_E em257_E_nonneg em257_E_le_one em257_E_pos
  em257_g em257_contDiff_g glw257_len_E em257_Decay em257_halfP em257_halfM wide257_UnifDecay
  wide257_norm_fderiv_slice_le)

/-! ## 1. The phase `e^{2πi Im z}` -/

section Phase

/-- `e^{2πi Im z}`. -/
def p1ncLfPhase (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (z.im : ℂ))

lemma p1nc_lf_iter_cexp (i : ℕ) (w : ℂ) :
    ‖iteratedFDeriv ℝ i Complex.exp w‖ = ‖Complex.exp w‖ := by
  have hc : ContDiffAt ℂ i Complex.exp w := Complex.contDiff_exp.contDiffAt
  rw [← hc.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]

lemma p1nc_lf_norm_phase (z : ℂ) : ‖p1ncLfPhase z‖ = 1 := by
  rw [p1ncLfPhase, Complex.norm_exp]
  simp

/-- **The phase has bounded derivatives.** -/
lemma p1nc_lf_bdd_phase : p1ncLfBdd univ p1ncLfPhase := by
  set J : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ (2 * Real.pi * Complex.I)).comp
    (Complex.ofRealCLM.comp Complex.imCLM) with hJ
  have e : p1ncLfPhase = Complex.exp ∘ J := by
    funext z; simp [p1ncLfPhase, J]
  have hexp : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp (𝕜 := ℝ)
  refine ⟨e ▸ hexp.comp J.contDiff, fun k => ⟨‖J‖ ^ k, by positivity, fun z _ => ?_⟩⟩
  rw [e, J.iteratedFDeriv_comp_right hexp z (p1nc_lf_le_inf k)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  rw [p1nc_lf_iter_cexp, Complex.norm_exp]
  simp [J]

end Phase

/-! ## 2. The logarithm `Lg` -/

section Lg

/-- The bump `ρ(u)`: `1` for `|u| ≤ 1/2`, `0` for `|u|² ≥ 1/2`. -/
def p1ncLfRho (u : ℂ) : ℝ := Real.smoothTransition (2 - 4 * ‖u‖ ^ 2)

/-- `Lg(u) = log(1 + u ρ(u))/2π`. -/
def p1ncLfLg (u : ℂ) : ℂ := Complex.log (1 + u * (p1ncLfRho u : ℂ)) / (2 * Real.pi)

lemma p1nc_lf_contDiff_rho : ContDiff ℝ ∞ p1ncLfRho :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

lemma p1nc_lf_rho_one {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) : p1ncLfRho u = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg u])

lemma p1nc_lf_rho_zero {u : ℂ} (hu : 1 / 2 ≤ ‖u‖ ^ 2) : p1ncLfRho u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma p1nc_lf_norm_urho (u : ℂ) : ‖u * (p1ncLfRho u : ℂ)‖ < 1 := by
  by_cases hu : ‖u‖ ^ 2 < 1 / 2
  · have h1 : ‖u‖ < 1 := by nlinarith [norm_nonneg u]
    have hρ0 : 0 ≤ p1ncLfRho u := Real.smoothTransition.nonneg _
    have hρ1 : p1ncLfRho u ≤ 1 := Real.smoothTransition.le_one _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
    calc ‖u‖ * p1ncLfRho u ≤ ‖u‖ * 1 :=
          mul_le_mul_of_nonneg_left hρ1 (norm_nonneg u)
      _ < 1 := by linarith
  · rw [p1nc_lf_rho_zero (not_lt.1 hu)]; simp

lemma p1nc_lf_contDiff_Lg : ContDiff ℝ ∞ p1ncLfLg := by
  rw [contDiff_iff_contDiffAt]
  intro u
  have hin : ContDiff ℝ ∞ (fun u : ℂ => 1 + u * (p1ncLfRho u : ℂ)) :=
    contDiff_const.add (contDiff_id.mul (Complex.ofRealCLM.contDiff.comp p1nc_lf_contDiff_rho))
  have hs : 1 + u * (p1ncLfRho u : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one (p1nc_lf_norm_urho u)
  have hlog : ContDiffAt ℝ ∞ Complex.log (1 + u * (p1ncLfRho u : ℂ)) :=
    (Complex.contDiffAt_log hs).restrict_scalars ℝ
  exact (hlog.comp u hin.contDiffAt).div_const _

lemma p1nc_lf_Lg_zero : p1ncLfLg 0 = 0 := by simp [p1ncLfLg]

lemma p1nc_lf_Lg_out {u : ℂ} (hu : 1 / 2 ≤ ‖u‖ ^ 2) : p1ncLfLg u = 0 := by
  simp [p1ncLfLg, p1nc_lf_rho_zero hu]

/-- **`Lg` has bounded derivatives** (it has compact support). -/
lemma p1nc_lf_bdd_Lg : p1ncLfBdd univ p1ncLfLg := by
  refine p1nc_lf_bdd_of_compact p1nc_lf_contDiff_Lg ?_ univ
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun u hu => ?_
  have h1 : 1 < ‖u‖ := by simpa using hu
  exact p1nc_lf_Lg_out (by nlinarith)

/-- **`e^{2π Lg(u)} = 1 + u`** for `|u| ≤ 1/2`. -/
lemma p1nc_lf_Lg_exp {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    Complex.exp (2 * Real.pi * p1ncLfLg u) = 1 + u := by
  have hpi := p1nc_lf_two_pi_ne
  have hne : 1 + u ≠ 0 := by
    intro h
    have : ‖u‖ = 1 := by rw [show u = -1 by linear_combination h]; simp
    linarith
  rw [p1ncLfLg, p1nc_lf_rho_one hu, Complex.ofReal_one, mul_one, mul_div_cancel₀ _ hpi,
    Complex.exp_log hne]

lemma p1nc_lf_Lg_norm_le : ∃ C, 0 ≤ C ∧ ∀ u, ‖p1ncLfLg u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ := p1nc_lf_bdd_Lg.2 1
  refine ⟨C, hC0, fun u => ?_⟩
  have hd : ∀ v ∈ (univ : Set ℂ), ‖fderiv ℝ p1ncLfLg v‖ ≤ C := fun v _ => by
    rw [← norm_iteratedFDeriv_one]; exact hC v (mem_univ _)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun v _ => (p1nc_lf_contDiff_Lg.differentiable (by simp)) v) hd convex_univ (mem_univ 0)
    (mem_univ u)
  simpa [p1nc_lf_Lg_zero] using this

end Lg

/-! ## 3. The cut decaying exponential `ζ̃` -/

section Zt

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- `χ(z) = ψ(Re z − s₀)`: `1` for `Re z ≥ s₀ − 11/20`, `0` for `Re z ≤ s₀ − 3/5`. -/
def p1ncLfChi (s₀ : ℝ) (z : ℂ) : ℂ := (glw257_ψ (z.re - s₀) : ℂ)

/-- `ζ̃(z) = χ(z) e^{−2π(z + 1)}`. -/
def p1ncLfZt (s₀ : ℝ) (z : ℂ) : ℂ := p1ncLfChi s₀ z * p1ncLfEp z

lemma p1nc_lf_bdd_chi (s₀ : ℝ) : p1ncLfBdd univ (p1ncLfChi s₀) := by
  have hψ : ContDiff ℝ ∞ (fun x : ℝ => glw257_ψ (x + -s₀)) :=
    glw257_contDiff_ψ.comp (contDiff_id.add contDiff_const)
  have e : p1ncLfChi s₀ = fun z => ((fun x : ℝ => glw257_ψ (x + -s₀)) (Complex.reCLM z) : ℂ) := by
    funext z; simp [p1ncLfChi, sub_eq_add_neg]
  refine e ▸ p1nc_lf_bdd_ofReal ⟨hψ.comp Complex.reCLM.contDiff, fun k => ?_⟩
  obtain ⟨M, hM1, hM⟩ := glw257_ψ_bound k
  refine ⟨M, by linarith, fun z _ => ?_⟩
  have e2 : (fun z : ℂ => (fun x : ℝ => glw257_ψ (x + -s₀)) (Complex.reCLM z)) =
      (fun x : ℝ => glw257_ψ (x + -s₀)) ∘ Complex.reCLM := rfl
  rw [e2]
  refine (glw257_comp_clm_le hψ _ (by rw [Complex.reCLM_norm]) z k).trans ?_
  rw [iteratedFDeriv_comp_add_right]
  exact hM k le_rfl _

lemma p1nc_lf_dec_Zt (S : Set P) (s₀ : ℝ) :
    p1ncLfDec S (2 * Real.pi) (fun q : P × ℂ => p1ncLfZt s₀ q.2) :=
  p1nc_lf_dec_Ep S (p1nc_lf_bdd_chi s₀)

lemma p1nc_lf_Zt_eq {s₀ : ℝ} {z : ℂ} (hz : s₀ ≤ z.re) : p1ncLfZt s₀ z = p1ncLfEp z := by
  rw [p1ncLfZt, p1ncLfChi, glw257_ψ_one (by linarith)]; simp

lemma p1nc_lf_norm_Ep (z : ℂ) : ‖p1ncLfEp z‖ = Real.exp (-2 * Real.pi * (z.re + 1)) := by
  rw [p1ncLfEp, Complex.norm_exp]; congr 1; simp

/-- `|ζ̃| ≤ e^{−2π s₀}` everywhere. -/
lemma p1nc_lf_norm_Zt (s₀ : ℝ) (z : ℂ) : ‖p1ncLfZt s₀ z‖ ≤ Real.exp (-2 * Real.pi * s₀) := by
  have hpi := Real.pi_pos
  rw [p1ncLfZt, p1ncLfChi, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (glw257_ψ_nonneg _)]
  by_cases hz : z.re - s₀ ≤ -(3 / 5)
  · rw [glw257_ψ_zero hz, zero_mul]; positivity
  · rw [p1nc_lf_norm_Ep]
    calc glw257_ψ (z.re - s₀) * Real.exp (-2 * Real.pi * (z.re + 1))
        ≤ 1 * Real.exp (-2 * Real.pi * (z.re + 1)) :=
          mul_le_mul_of_nonneg_right (glw257_ψ_le_one _) (Real.exp_pos _).le
      _ ≤ Real.exp (-2 * Real.pi * s₀) := by
          rw [one_mul]; exact Real.exp_le_exp.2 (by nlinarith)

end Zt

/-! ## 4. The cut growing term `ξ̃` -/

section Xi

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `α(a) = e^{−2π(2 − e)} g_X(|a|²) e^{2π} a`: `c(a) = α(a) e^{−2π} Ψ(E(a))`. -/
def p1ncLfAl (a : ℂ) : ℂ :=
  ((Real.exp (-2 * Real.pi * (2 - Real.exp 1)) * em257_g X (‖a‖ ^ 2) * Real.exp (2 * Real.pi) :
    ℝ) : ℂ) * a

lemma p1nc_lf_contDiff_Al : ContDiff ℝ ∞ p1ncLfAl :=
  (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul ((em257_contDiff_g X).comp
    (contDiff_norm_sq ℝ))).mul contDiff_const)).mul contDiff_id

/-- **`c(a) e^{2π(z + 1)} = α(a) e^{2πi Im z} Ψ(E(a)) e^{2π Re z}`.** -/
lemma p1nc_lf_cZ_exp (a z : ℂ) :
    sdnl_cZ a * Complex.exp (2 * Real.pi * (z + 1)) = p1ncLfAl a * p1ncLfPhase z *
      ((sdnl_Ψ (em257_E a) * Real.exp (2 * Real.pi * z.re) : ℝ) : ℂ) := by
  have e1 : Complex.exp (2 * Real.pi * (z + 1)) = ((Real.exp (2 * Real.pi) : ℝ) : ℂ) *
      ((Real.exp (2 * Real.pi * z.re) : ℝ) : ℂ) * p1ncLfPhase z := by
    rw [p1ncLfPhase, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp <;> ring
  rw [e1, sdnl_cZ, p1ncLfAl]
  push_cast
  ring

/-- **`ξ̃(p, z) = β(p) α(a) e^{2πi Im z} Θ_m(E(a), Re z)`.** -/
def p1ncLfXi (m : ℝ) (β : ℂ × W → ℂ) (q : (ℂ × W) × ℂ) : ℂ :=
  β q.1 * p1ncLfAl q.1.1 * p1ncLfPhase q.2 * p1ncLfTh m (fun p : ℂ × W => em257_E p.1) q

/-- The parameters with `|a| ≤ 1`. -/
def p1ncLfS1 : Set (ℂ × W) := {p | ‖p.1‖ ≤ 1}

lemma p1nc_lf_bdd_E : p1ncLfBdd (p1ncLfS1 (W := W)) (fun p : ℂ × W => em257_E p.1) := by
  refine ⟨em257_contDiff_E.comp contDiff_fst, fun k => ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (em257_contDiff_E.continuous_iteratedFDeriv (p1nc_lf_le_inf k)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun p hp => ?_⟩
  have e : (fun p : ℂ × W => em257_E p.1) = em257_E ∘ ContinuousLinearMap.fst ℝ ℂ W := rfl
  rw [e]
  refine (glw257_comp_clm_le em257_contDiff_E _ (ContinuousLinearMap.norm_fst_le ℝ ℂ W) p
    k).trans ((hC p.1 (by simpa [p1ncLfS1] using hp)).trans (le_max_left _ _))

/-- **`ξ̃` decays with every rate `0 ≤ ε < 2π`** on `|a| ≤ 1`, for a compactly supported smooth
bump `β`. -/
theorem p1nc_lf_dec_Xi [FiniteDimensional ℝ W] {m : ℝ} (hm : 1 ≤ m) {β : ℂ × W → ℂ}
    (hβ : ContDiff ℝ ∞ β) (hβs : HasCompactSupport β) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < 2 * Real.pi) : p1ncLfDec p1ncLfS1 ε (p1ncLfXi (W := W) m β) := by
  have hb : p1ncLfBdd (p1ncLfS1 (W := W)) (fun p : ℂ × W => β p * p1ncLfAl p.1) := by
    refine p1nc_lf_bdd_of_compact (hβ.mul (p1nc_lf_contDiff_Al.comp contDiff_fst)) ?_ _
    exact hβs.mul_right
  have hb2 : p1ncLfBdd (p1ncLfHalf (p1ncLfS1 (W := W)))
      (fun q : (ℂ × W) × ℂ => β q.1 * p1ncLfAl q.1.1 * p1ncLfPhase q.2) :=
    p1nc_lf_bdd_mul (p1nc_lf_bdd_fst hb) (p1nc_lf_bdd_snd p1nc_lf_bdd_phase _)
  exact p1nc_lf_dec_mul hb2 (p1nc_lf_Th_dec p1nc_lf_bdd_E (fun p _ => em257_E_nonneg _)
    (fun p _ => em257_E_le_one _) hm hε0 hε)

/-- **Below the cut `ξ̃` is `c(a) e^{2π(z + 1)}`**: for `β(p) = 1`, `a ≠ 0` and
`Re z ≤ R(a)/2 + Δ`, with `m = e^{2πΔ}`. -/
theorem p1nc_lf_Xi_val {Δ : ℝ} {β : ℂ × W → ℂ} {q : (ℂ × W) × ℂ} (hβ : β q.1 = 1)
    (ha : q.1.1 ≠ 0) (hz : q.2.re ≤ glLength q.1.1 / 2 + Δ) :
    p1ncLfXi (Real.exp (2 * Real.pi * Δ)) β q =
      sdnl_cZ q.1.1 * Complex.exp (2 * Real.pi * (q.2 + 1)) := by
  have hpi := Real.pi_pos
  have hE := em257_E_pos ha
  have hR := glw257_len_E ha
  have hX : Real.exp (-(Real.pi / em257_E q.1.1)) * Real.exp (2 * Real.pi * q.2.re) ≤
      Real.exp (2 * Real.pi * Δ) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : 2 * Real.pi * q.2.re ≤ Real.pi * (em257_E q.1.1)⁻¹ - Real.pi * Real.exp 1 +
        2 * Real.pi * Δ := by
      have := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      rw [hR] at this; linarith
    have h2 : 0 ≤ Real.pi * Real.exp 1 := by positivity
    rw [div_eq_mul_inv]; linarith
  rw [p1ncLfXi, p1nc_lf_Th_val (Real.exp_pos _) _ hE hX, hβ, one_mul, p1nc_lf_cZ_exp]

lemma p1nc_lf_Xi_zero {m : ℝ} {β : ℂ × W → ℂ} {q : (ℂ × W) × ℂ} (ha : q.1.1 = 0) :
    p1ncLfXi m β q = 0 := by
  simp [p1ncLfXi, p1ncLfAl, ha]

end Xi

/-! ## 5. The correction -/

section Rem

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **The correction** `Lg(κ_ζ ζ̃) − Lg(κ_ξ ξ̃)`. -/
def p1ncLfRem (κz κx : P → ℂ) (ζt ξt : P × ℂ → ℂ) (q : P × ℂ) : ℂ :=
  p1ncLfLg (κz q.1 * ζt q) - p1ncLfLg (κx q.1 * ξt q)

/-- **The correction decays** with the rate `ε ≥ 0` of `ζ̃` and `ξ̃`, for coefficients with
bounded derivatives. -/
theorem p1nc_lf_dec_Rem {S : Set P} {ε : ℝ} (hε : 0 ≤ ε) {κz κx : P → ℂ} (hz : p1ncLfBdd S κz)
    (hx : p1ncLfBdd S κx) {ζt ξt : P × ℂ → ℂ} (hζ : p1ncLfDec S ε ζt) (hξ : p1ncLfDec S ε ξt) :
    p1ncLfDec S ε (p1ncLfRem κz κx ζt ξt) :=
  p1nc_lf_dec_sub (p1nc_lf_dec_comp hε p1nc_lf_bdd_Lg p1nc_lf_Lg_zero
      (p1nc_lf_dec_mul (p1nc_lf_bdd_fst hz) hζ))
    (p1nc_lf_dec_comp hε p1nc_lf_bdd_Lg p1nc_lf_Lg_zero (p1nc_lf_dec_mul (p1nc_lf_bdd_fst hx) hξ))

end Rem

/-! ## 6. The decay conditions of the normal form -/

section Conv

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The `+` side**: decay for all rates `0 ≤ ε < 2π` gives `em257_Decay` of `r(p, z + t)`,
`t ≥ 0`. -/
theorem p1nc_lf_em257_decayP {B : Set (ℂ × W)} {F : (ℂ × W) × ℂ → ℂ}
    (h : ∀ ε, 0 ≤ ε → ε < 2 * Real.pi → p1ncLfDec B ε F) {t : ℝ} (ht : 0 ≤ t) :
    em257_Decay B em257_halfP 1 (fun p z => F (p, z + t)) := by
  intro ε hε k p₀ _
  obtain ⟨C, hC0, hC⟩ := (h (max ε 0) (le_max_right _ _) (max_lt hε (by positivity))).2 k
  refine ⟨univ, univ_mem, C, fun p hp z hz => ?_⟩
  have hz' : 0 ≤ z.re := hz
  have e : (fun q : (ℂ × W) × ℂ => (fun p z => F (p, z + t)) q.1 q.2) =
      fun q => F (q + ((0 : ℂ × W), (t : ℂ))) := by
    funext q; congr 1; exact Prod.ext (by simp) (by simp)
  rw [e, iteratedFDeriv_comp_add_right]
  have hre : ((p, z) + ((0 : ℂ × W), (t : ℂ))) = (p, z + t) := by simp
  rw [hre]
  refine (hC p hp.2 (z + t) (by simp; linarith)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0)
  simp only [Complex.add_re, Complex.ofReal_re]
  have := le_max_left ε 0
  have := le_max_right ε 0
  nlinarith

/-- `(p, w) ↦ (p, −w)`. -/
def p1ncLfNeg : (ℂ × W) × ℂ →L[ℝ] (ℂ × W) × ℂ :=
  (ContinuousLinearMap.fst ℝ (ℂ × W) ℂ).prod (-ContinuousLinearMap.snd ℝ (ℂ × W) ℂ)

lemma p1nc_lf_norm_neg : ‖(p1ncLfNeg : (ℂ × W) × ℂ →L[ℝ] (ℂ × W) × ℂ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    simp [p1ncLfNeg, Prod.norm_def]

/-- **The `−` side**: decay of `F` for all rates `0 ≤ ε < 2π` gives `em257_Decay` on `Re w ≤ 0`
of `(p, w) ↦ F(p, −w + t)`, `t ≥ 0`. -/
theorem p1nc_lf_em257_decayM {B : Set (ℂ × W)} {F : (ℂ × W) × ℂ → ℂ}
    (h : ∀ ε, 0 ≤ ε → ε < 2 * Real.pi → p1ncLfDec B ε F) {t : ℝ} (ht : 0 ≤ t) :
    em257_Decay B em257_halfM (-1) (fun p w => F (p, -w + t)) := by
  intro ε hε k p₀ _
  obtain ⟨C, hC0, hC⟩ := (h (max ε 0) (le_max_right _ _) (max_lt hε (by positivity))).2 k
  refine ⟨univ, univ_mem, C, fun p hp w hw => ?_⟩
  have hw' : w.re ≤ 0 := hw
  set G : (ℂ × W) × ℂ → ℂ := fun q => F (q + ((0 : ℂ × W), (t : ℂ))) with hG
  have hGc : ContDiff ℝ ∞ G := (h 0 le_rfl (by positivity)).1.comp (contDiff_id.add contDiff_const)
  have e : (fun q : (ℂ × W) × ℂ => (fun p w => F (p, -w + t)) q.1 q.2) = G ∘ p1ncLfNeg := by
    funext q; simp [hG, p1ncLfNeg]
  rw [e]
  refine (glw257_comp_clm_le hGc _ p1nc_lf_norm_neg (p, w) k).trans ?_
  rw [hG, iteratedFDeriv_comp_add_right]
  have hre : (p1ncLfNeg (p, w) + ((0 : ℂ × W), (t : ℂ))) = (p, -w + t) := by
    simp [p1ncLfNeg]
  rw [hre]
  refine (hC p hp.2 (-w + t) (by simp; linarith)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0)
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
  have := le_max_left ε 0
  have := le_max_right ε 0
  nlinarith

/-- **Uniform decay with the rate `1` on the `+` side.** -/
theorem p1nc_lf_unifDecayP {B : Set (ℂ × W)} {F : (ℂ × W) × ℂ → ℂ} (h : p1ncLfDec B 1 F) :
    ∃ C, 0 ≤ C ∧ wide257_UnifDecay B 1 (fun p z => F (p, z)) C := by
  obtain ⟨C, hC0, hC⟩ := p1nc_lf_dec_unif h 1
  refine ⟨C, hC0, ⟨fun p hp z hz => ?_, fun p hp z hz => ?_⟩⟩
  · have hz' : 0 ≤ z.re := by simpa using hz
    have := hC p hp z hz' 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at this
    simpa using this
  · have hz' : 0 ≤ z.re := by simpa using hz
    have hF : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => (fun p z => F (p, z)) q.1 q.2 := h.1
    refine (wide257_norm_fderiv_slice_le (r := fun p z => F (p, z)) hF p z).trans ?_
    have := hC p hp z hz' 1 le_rfl
    rw [norm_iteratedFDeriv_one] at this
    simpa using this

/-- **Uniform decay with the rate `1` on the `−` side**, for `(p, w) ↦ F(p, −w)`. -/
theorem p1nc_lf_unifDecayM {B : Set (ℂ × W)} {F : (ℂ × W) × ℂ → ℂ} (h : p1ncLfDec B 1 F) :
    ∃ C, 0 ≤ C ∧ wide257_UnifDecay B (-1) (fun p w => F (p, -w)) C := by
  obtain ⟨C, hC0, hC⟩ := p1nc_lf_dec_unif h 1
  have hGc : ContDiff ℝ ∞ (F ∘ p1ncLfNeg) := h.1.comp (p1ncLfNeg (W := W)).contDiff
  have e : (fun q : (ℂ × W) × ℂ => (fun p w => F (p, -w)) q.1 q.2) = F ∘ p1ncLfNeg := by
    funext q; simp [p1ncLfNeg]
  refine ⟨C, hC0, ⟨fun p hp w hw => ?_, fun p hp w hw => ?_⟩⟩
  · have hw' : 0 ≤ (-w).re := by simp at hw ⊢; linarith
    have := hC p hp (-w) hw' 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at this
    simpa using this
  · have hw' : 0 ≤ (-w).re := by simp at hw ⊢; linarith
    have hF : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => (fun p w => F (p, -w)) q.1 q.2 := e ▸ hGc
    refine (wide257_norm_fderiv_slice_le (r := fun p w => F (p, -w)) hF p w).trans ?_
    rw [e, ← norm_iteratedFDeriv_one]
    refine (glw257_comp_clm_le h.1 _ p1nc_lf_norm_neg (p, w) 1).trans ?_
    have hn : p1ncLfNeg (p, w) = (p, -w) := by simp [p1ncLfNeg]
    rw [hn]
    have := hC p hp (-w) hw' 1 le_rfl
    simpa using this

end Conv

end GWMemoir
