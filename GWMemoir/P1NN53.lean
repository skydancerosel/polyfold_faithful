import GWMemoir.P1NN52

/-!
# Two ghost-bubble charts of one stratum: the cut-off of the growing term in the neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.1, (5.4)–(5.5),
for the neck maps of the transition between the ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`
(Lemmas 3.14–3.17).

On the main side of the neck the domain map involves `c(a) e^{2π(z + 1)}`, which grows towards
the middle circle `s = R(a)/2` of the neck.  With `E = E(a) = e^{−1/|a|}`, `R(a) = 1/E − e`,
`|c(a)| e^{2π(s + 1)}` is a constant times `Ψ(E) e^{2π s}`, `Ψ(E) = e^{−2π/E}/E`.  We cut it off
beyond `s = R(a)/2 + O(1)`, in a way which is smooth in `(E, s)` including `E = 0`:

  `Θ_m(E, s) = Ψ̂(E) φ_m(e^{−π/E} e^{2π s})`, `Ψ̂(E) = e^{−π/E}/E`, `φ_m(X) = X` on `[−1, m]`,
  `φ_m = 0` outside `[−2, 2m]`,

so that `Θ_m = Ψ(E) e^{2π s}` where `e^{−π/E} e^{2π s} ≤ m`, i.e. `s ≤ 1/(2E) + log m/2π`
(`p1nc_lf_Th_val`).  On the support `e^{2π s} ≤ 2m e^{π/E}`, so `Θ_m` and all its derivatives
are `O(poly(1/E) e^{−π/E}) = O(e^{−ε s})` for every `ε < 2π` (**`p1nc_lf_Th_dec`**).  The cut is
at distance `O(1)` from the middle circle: a cut at `s = θ R(a)` with `θ > 1/2` would not give
the rates `ε` close to `2π`.

## Main results

* `p1ncLfFq Q E = f_Q(E/π)`: `p1nc_lf_iter_Fq`, `p1nc_lf_Fq_bound` (derivatives
  `≤ K e^{δ/E} e^{−π/E}` on `0 < E ≤ 1`, any `δ > 0`).
* `p1ncLfPhi`, `p1nc_lf_Phi_eq`, `p1nc_lf_bdd_Phi`.
* `p1ncLfTh m h`: `(p, z) ↦ Θ_m(h(p), Re z)`; **`p1nc_lf_Th_dec`**: for `h` with bounded
  derivatives and `0 ≤ h ≤ 1` on `S`, `Θ_m(h, Re z)` decays with every rate `0 ≤ ε < 2π`.
* `p1nc_lf_Th_val`: the value `Ψ(E) e^{2π s}` below the cut.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Nat
open Set Function Filter Metric Polynomial

noncomputable section

namespace GWMemoir

open Neck.Trans257 (glw257_mul_le glw257_comp_le glw257_comp_clm_le glw257_iter_of_ev glw257_fP
  glw257_T glw257_contDiff_fP glw257_fP_zero glw257_iteratedDeriv_fP glw257_expNegInvGlue_of_pos
  glw257_flat_bound)

/-! ## 1. Flat functions of `E` -/

section Flat

/-- `E ↦ f_Q(E/π) = Q(π/E) e^{−π/E}` (`0` for `E ≤ 0`). -/
def p1ncLfFq (Q : ℝ[X]) (E : ℝ) : ℝ := glw257_fP Q (Real.pi⁻¹ * E)

lemma p1nc_lf_contDiff_Fq (Q : ℝ[X]) : ContDiff ℝ ∞ (p1ncLfFq Q) :=
  (glw257_contDiff_fP Q).comp (contDiff_const.mul contDiff_id)

lemma p1nc_lf_iter_Fq (Q : ℝ[X]) (i : ℕ) (E : ℝ) :
    ‖iteratedFDeriv ℝ i (p1ncLfFq Q) E‖ =
      |Real.pi⁻¹ ^ i * glw257_fP (glw257_T^[i] Q) (Real.pi⁻¹ * E)| := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  congr 1
  have h1 : p1ncLfFq Q = fun x => glw257_fP Q (Real.pi⁻¹ * x) := rfl
  rw [h1, iteratedDeriv_comp_const_mul ((glw257_contDiff_fP Q).of_le (p1nc_lf_le_inf i)),
    glw257_iteratedDeriv_fP]

lemma p1nc_lf_iter_Fq_zero (Q : ℝ[X]) (i : ℕ) : ‖iteratedFDeriv ℝ i (p1ncLfFq Q) 0‖ = 0 := by
  rw [p1nc_lf_iter_Fq, mul_zero, glw257_fP_zero]
  simp

lemma p1nc_lf_Fq_pos (Q : ℝ[X]) {E : ℝ} (hE : 0 < E) :
    p1ncLfFq Q E = Q.eval (Real.pi / E) * Real.exp (-(Real.pi / E)) := by
  have h : 0 < Real.pi⁻¹ * E := by positivity
  rw [p1ncLfFq, glw257_fP, glw257_expNegInvGlue_of_pos h]
  have e : (Real.pi⁻¹ * E)⁻¹ = Real.pi / E := by
    have := Real.pi_pos.ne'
    field_simp
  rw [e]

/-- **Polynomial growth is absorbed by any exponential**: `|A(1/x)| ≤ K e^{δ/x}` on `(0, 1]`. -/
lemma p1nc_lf_poly_le (A : ℝ[X]) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K, 0 ≤ K ∧ ∀ x, 0 < x → x ≤ 1 → |A.eval x⁻¹| ≤ K * Real.exp (δ / x) := by
  obtain ⟨K, hK⟩ := glw257_flat_bound A hδ
  refine ⟨max K 0, le_max_right _ _, fun x hx hx1 => ?_⟩
  have h := hK x hx hx1
  have e : |A.eval x⁻¹| = |A.eval x⁻¹| * Real.exp (-(δ / x)) * Real.exp (δ / x) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _)) (Real.exp_pos _).le

/-- **Bounds for the derivatives of `f_Q(E/π)`**: `≤ K e^{δ/E} e^{−π/E}` on `0 < E ≤ 1`, for all
orders up to `n`. -/
lemma p1nc_lf_Fq_bound (Q : ℝ[X]) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K, 0 ≤ K ∧ ∀ E, 0 < E → E ≤ 1 → ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i (p1ncLfFq Q) E‖ ≤ K * (Real.exp (δ / E) * Real.exp (-(Real.pi / E))) := by
  have hpi := Real.pi_pos
  obtain ⟨K, hK0, hK⟩ := p1nc_lf_unif (S := Ioc (0 : ℝ) 1) (f := p1ncLfFq Q)
    (g := fun E => Real.exp (δ / E) * Real.exp (-(Real.pi / E))) (fun k => by
      obtain ⟨K, hK0, hK⟩ := p1nc_lf_poly_le ((glw257_T^[k] Q).comp (C Real.pi * X)) hδ
      refine ⟨Real.pi⁻¹ ^ k * K, by positivity, fun E hE => ?_⟩
      rw [p1nc_lf_iter_Fq]
      have e : glw257_fP (glw257_T^[k] Q) (Real.pi⁻¹ * E) = p1ncLfFq (glw257_T^[k] Q) E := rfl
      rw [e, p1nc_lf_Fq_pos _ hE.1, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by positivity : (0 : ℝ) < Real.pi⁻¹ ^ k)]
      have hev : (glw257_T^[k] Q).eval (Real.pi / E) =
          ((glw257_T^[k] Q).comp (C Real.pi * X)).eval E⁻¹ := by
        simp [eval_comp, div_eq_mul_inv]
      rw [hev]
      have := hK E hE.1 hE.2
      calc Real.pi⁻¹ ^ k * (|((glw257_T^[k] Q).comp (C Real.pi * X)).eval E⁻¹| *
            Real.exp (-(Real.pi / E)))
          ≤ Real.pi⁻¹ ^ k * (K * Real.exp (δ / E) * Real.exp (-(Real.pi / E))) := by gcongr
        _ = _ := by ring)
    (fun _ _ => by positivity) n
  exact ⟨K, hK0, fun E h0 h1 i hi => hK E ⟨h0, h1⟩ i hi⟩

end Flat

/-! ## 2. The cut-off `φ_m` -/

section Phi

/-- `φ_m(X) = X` on `[−1, m]`, `0` outside `[−2, 2m]`. -/
def p1ncLfPhi (m x : ℝ) : ℝ :=
  x * (Real.smoothTransition (x + 2) * Real.smoothTransition (2 - x / m))

lemma p1nc_lf_contDiff_Phi (m : ℝ) : ContDiff ℝ ∞ (p1ncLfPhi m) :=
  contDiff_id.mul (((Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_id.add contDiff_const)).mul ((Real.smoothTransition.contDiff (n := ⊤)).comp
      (contDiff_const.sub (contDiff_id.div_const m))))

lemma p1nc_lf_Phi_eq {m x : ℝ} (hm : 0 < m) (h1 : -1 ≤ x) (h2 : x ≤ m) : p1ncLfPhi m x = x := by
  have hx : x / m ≤ 1 := (div_le_one hm).2 h2
  rw [p1ncLfPhi, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

lemma p1nc_lf_Phi_hi {m x : ℝ} (hm : 0 < m) (h : 2 * m ≤ x) : p1ncLfPhi m x = 0 := by
  have hx : 2 ≤ x / m := (le_div_iff₀ hm).2 (by linarith)
  rw [p1ncLfPhi, Real.smoothTransition.zero_of_nonpos (x := 2 - x / m) (by linarith)]
  ring

lemma p1nc_lf_Phi_lo {m x : ℝ} (h : x ≤ -2) : p1ncLfPhi m x = 0 := by
  rw [p1ncLfPhi, Real.smoothTransition.zero_of_nonpos (x := x + 2) (by linarith)]
  ring

lemma p1nc_lf_bdd_Phi {m : ℝ} (hm : 0 < m) (S : Set ℝ) : p1ncLfBdd S (p1ncLfPhi m) := by
  refine p1nc_lf_bdd_of_compact (p1nc_lf_contDiff_Phi m) ?_ S
  refine HasCompactSupport.intro (isCompact_Icc (a := -2) (b := 2 * m)) fun x hx => ?_
  rcases not_and_or.1 hx with h | h
  · exact p1nc_lf_Phi_lo (by linarith [not_le.1 h])
  · exact p1nc_lf_Phi_hi hm (by linarith [not_le.1 h])

end Phi

/-! ## 3. The cut-off growing term `Θ_m` -/

section Theta

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- `Ψ̂(E) = e^{−π/E}/E`. -/
abbrev p1ncLfQ1 : ℝ[X] := C Real.pi⁻¹ * X

/-- **`Θ_m(h(p), Re z)`**, `Θ_m(E, s) = Ψ̂(E) φ_m(e^{−π/E} e^{2π s})`. -/
def p1ncLfTh (m : ℝ) (h : P → ℝ) (q : P × ℂ) : ℂ :=
  ((p1ncLfFq p1ncLfQ1 (h q.1) *
    p1ncLfPhi m (p1ncLfFq 1 (h q.1) * Real.exp (2 * Real.pi * q.2.re)) : ℝ) : ℂ)

lemma p1nc_lf_Fq1_pos {E : ℝ} (hE : 0 < E) : p1ncLfFq p1ncLfQ1 E = E⁻¹ * Real.exp (-(Real.pi / E)) := by
  rw [p1nc_lf_Fq_pos _ hE]
  have := Real.pi_pos.ne'
  simp only [eval_mul, eval_C, eval_X]
  field_simp

lemma p1nc_lf_Fq0_pos {E : ℝ} (hE : 0 < E) : p1ncLfFq 1 E = Real.exp (-(Real.pi / E)) := by
  rw [p1nc_lf_Fq_pos _ hE, eval_one, one_mul]

/-- **Below the cut `Θ_m` is the growing term**: for `E > 0` and `e^{−π/E} e^{2π s} ≤ m`,
`Θ_m(E, s) = Ψ(E) e^{2π s}` with `Ψ(E) = e^{−2π/E}/E` (`GWMemoir.sdnl_Ψ`). -/
theorem p1nc_lf_Th_val {m : ℝ} (hm : 0 < m) (h : P → ℝ) {q : P × ℂ} (hE : 0 < h q.1)
    (hX : Real.exp (-(Real.pi / h q.1)) * Real.exp (2 * Real.pi * q.2.re) ≤ m) :
    p1ncLfTh m h q = ((sdnl_Ψ (h q.1) * Real.exp (2 * Real.pi * q.2.re) : ℝ) : ℂ) := by
  rw [p1ncLfTh, p1nc_lf_Fq0_pos hE, p1nc_lf_Phi_eq hm (by
    have := mul_pos (Real.exp_pos (-(Real.pi / h q.1))) (Real.exp_pos (2 * Real.pi * q.2.re))
    linarith) hX, p1nc_lf_Fq1_pos hE, sdnl_Ψ_pos hE]
  congr 1
  have e : Real.exp (-(Real.pi / h q.1)) * Real.exp (-(Real.pi / h q.1)) =
      Real.exp (-(2 * Real.pi) * (h q.1)⁻¹) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← e]; ring

lemma p1nc_lf_iter_exp2pi (i : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ i (fun s : ℝ => Real.exp (2 * Real.pi * s)) x‖ =
      (2 * Real.pi) ^ i * Real.exp (2 * Real.pi * x) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

lemma p1nc_lf_contDiff_Th (m : ℝ) {h : P → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (p1ncLfTh m h) :=
  Complex.ofRealCLM.contDiff.comp (((p1nc_lf_contDiff_Fq _).comp (hh.comp contDiff_fst)).mul
    ((p1nc_lf_contDiff_Phi m).comp (((p1nc_lf_contDiff_Fq _).comp (hh.comp contDiff_fst)).mul
      (Real.contDiff_exp.comp (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_snd))))))

/-- **The decay of the cut-off growing term, with a flat weight**: for `h` with bounded
derivatives and `0 ≤ h ≤ 1` on `S`, `m ≥ 1`, `0 ≤ ε`, `0 < θ` with `ε/2 + θ < π`, the derivatives
of `(p, z) ↦ Θ_m(h(p), Re z)` of order `k` are bounded by `C e^{−ε Re z} e^{−θ/h(p)}` on
`S × {Re z ≥ 0}` (the weight is `0` at `h(p) = 0`). -/
theorem p1nc_lf_Th_decW {S : Set P} {h : P → ℝ} (hh : p1ncLfBdd S h) (h0 : ∀ p ∈ S, 0 ≤ h p)
    (h1 : ∀ p ∈ S, h p ≤ 1) {m : ℝ} (hm : 1 ≤ m) {ε θ : ℝ} (hε0 : 0 ≤ ε) (hθ : 0 < θ)
    (hεθ : ε / 2 + θ < Real.pi) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ S, ∀ z : ℂ, 0 ≤ z.re → ‖iteratedFDeriv ℝ k (p1ncLfTh m h) (p, z)‖ ≤
      C * Real.exp (-(ε * z.re)) * expNegInvGlue (h p / θ) := by
  have hpi := Real.pi_pos
  have hm0 : 0 < m := by linarith
  set L : P × ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ P ℂ) with hLdef
  have hL : ‖L‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by rw [Complex.reCLM_norm, one_mul]; exact ContinuousLinearMap.norm_snd_le ℝ P ℂ)
  set hf : P × ℂ → ℝ := h ∘ ContinuousLinearMap.fst ℝ P ℂ with hfdef
  have hfc : ContDiff ℝ ∞ hf := hh.1.comp (ContinuousLinearMap.fst ℝ P ℂ).contDiff
  set f₁ : P × ℂ → ℝ := p1ncLfFq p1ncLfQ1 ∘ hf with hf₁
  set f₂ : P × ℂ → ℝ := p1ncLfFq 1 ∘ hf with hf₂
  set f₃ : P × ℂ → ℝ := (fun s : ℝ => Real.exp (2 * Real.pi * s)) ∘ L with hf₃
  set Xf : P × ℂ → ℝ := fun q => f₂ q * f₃ q with hXf
  set f₄ : P × ℂ → ℝ := p1ncLfPhi m ∘ Xf with hf₄
  have hc₁ : ContDiff ℝ ∞ f₁ := (p1nc_lf_contDiff_Fq _).comp hfc
  have hc₂ : ContDiff ℝ ∞ f₂ := (p1nc_lf_contDiff_Fq _).comp hfc
  have hexpc : ContDiff ℝ ∞ (fun s : ℝ => Real.exp (2 * Real.pi * s)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hc₃ : ContDiff ℝ ∞ f₃ := hexpc.comp L.contDiff
  have hcX : ContDiff ℝ ∞ Xf := hc₂.mul hc₃
  have hc₄ : ContDiff ℝ ∞ f₄ := (p1nc_lf_contDiff_Phi m).comp hcX
  have hTh : p1ncLfTh m h = Complex.ofRealLI ∘ fun q => f₁ q * f₄ q := rfl
  have hnorm : ∀ q, ‖iteratedFDeriv ℝ k (p1ncLfTh m h) q‖ =
      ‖iteratedFDeriv ℝ k (fun q => f₁ q * f₄ q) q‖ := fun q => by
    rw [hTh, LinearIsometry.norm_iteratedFDeriv_comp_left _ (hc₁.mul hc₄).contDiffAt
      (p1nc_lf_le_inf k)]
  -- constants
  set δ : ℝ := (Real.pi - ε / 2 - θ) / (k + 2) with hδdef
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have hδk : (k + 1) * δ ≤ Real.pi - ε / 2 - θ := by
    rw [hδdef, mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨Ch, hCh0, hCh⟩ := p1nc_lf_bdd_unif hh k
  set Dh := max Ch 1 with hDh
  have hDh1 : 1 ≤ Dh := le_max_right _ _
  obtain ⟨K₁, hK₁0, hK₁⟩ := p1nc_lf_Fq_bound p1ncLfQ1 k hδ
  obtain ⟨K₂, hK₂0, hK₂⟩ := p1nc_lf_Fq_bound 1 k hδ
  obtain ⟨Cφ, hCφ0, hCφ⟩ := p1nc_lf_bdd_unif (p1nc_lf_bdd_Phi hm0 univ) k
  set K₃ := 2 ^ k * (k ! * K₂ * Dh ^ k) * (1 + 2 * Real.pi) ^ k * (2 * m) with hK₃
  set K₄ := 2 ^ k * (k ! * K₁ * Dh ^ k) * (k ! * Cφ * (K₃ + 1) ^ k) with hK₄
  refine ⟨K₄ * (2 * m), by positivity, fun p hp z hz => ?_⟩
  set q : P × ℂ := (p, z) with hq
  set E := h p with hE
  have hfq : hf q = E := rfl
  have hfD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i hf q‖ ≤ Dh := fun i _ hi =>
    (glw257_comp_clm_le hh.1 _ (ContinuousLinearMap.norm_fst_le ℝ P ℂ) q i).trans
      ((hCh p hp i hi).trans (le_max_left _ _))
  rw [hnorm]
  have hRHS : 0 ≤ K₄ * (2 * m) * Real.exp (-(ε * z.re)) * expNegInvGlue (h p / θ) :=
    mul_nonneg (by positivity) (expNegInvGlue.nonneg _)
  rcases (h0 p hp).eq_or_lt with hE0 | hEpos
  · -- `E = 0`: the factor `Ψ̂ ∘ h` is flat
    have ha : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f₁ q‖ ≤ k ! * 0 * Dh ^ k :=
      glw257_comp_le (p1nc_lf_contDiff_Fq _) hfc q k hDh1 (fun i _ => by
        have hE0' : E = 0 := hE0.symm
        rw [hfq, hE0', p1nc_lf_iter_Fq_zero]) hfD
    set b := ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i f₄ q‖
    have hb : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f₄ q‖ ≤ b := fun i hi =>
      Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f₄ q‖) (fun j _ => norm_nonneg _)
        (Finset.mem_range.2 (by omega))
    refine (glw257_mul_le hc₁ hc₄ q k ha hb k le_rfl).trans ?_
    simp only [mul_zero, zero_mul]
    exact hRHS
  have hE1 : E ≤ 1 := h1 p hp
  have hXq : Xf q = Real.exp (-(Real.pi / E)) * Real.exp (2 * Real.pi * z.re) := by
    simp only [hXf, hf₂, hf₃, Function.comp_apply, hfq]
    rw [p1nc_lf_Fq0_pos hEpos]; rfl
  by_cases hbig : 2 * m < Xf q
  · -- beyond the cut: `Θ = 0` near `q`
    have hev : (fun q => f₁ q * f₄ q) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [hcX.continuous.continuousAt.eventually (lt_mem_nhds hbig)] with y hy
      simp only [hf₄, Function.comp_apply, p1nc_lf_Phi_hi hm0 hy.le, mul_zero]
    rw [glw257_iter_of_ev hev, norm_zero]
    exact hRHS
  push_neg at hbig
  -- the main estimate
  set eE := Real.exp (δ / E) with heE
  have heE1 : 1 ≤ eE := Real.one_le_exp (div_nonneg hδ.le hEpos.le)
  have ha : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f₁ q‖ ≤
      k ! * (K₁ * (eE * Real.exp (-(Real.pi / E)))) * Dh ^ k :=
    glw257_comp_le (p1nc_lf_contDiff_Fq _) hfc q k hDh1
      (fun i hi => by rw [hfq]; exact hK₁ E hEpos hE1 i hi) hfD
  have ha₂ : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f₂ q‖ ≤
      k ! * (K₂ * (eE * Real.exp (-(Real.pi / E)))) * Dh ^ k :=
    glw257_comp_le (p1nc_lf_contDiff_Fq _) hfc q k hDh1
      (fun i hi => by rw [hfq]; exact hK₂ E hEpos hE1 i hi) hfD
  have ha₃ : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f₃ q‖ ≤
      (1 + 2 * Real.pi) ^ k * Real.exp (2 * Real.pi * z.re) := fun i hi => by
    refine (glw257_comp_clm_le hexpc L hL q i).trans ?_
    rw [p1nc_lf_iter_exp2pi]
    have hLq : L q = z.re := rfl
    rw [hLq]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) (by linarith) i).trans
        (pow_le_pow_right₀ (by linarith) hi)) (Real.exp_pos _).le
  have hXb := glw257_mul_le hc₂ hc₃ q k ha₂ ha₃
  have hXD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i Xf q‖ ≤ (K₃ + 1) * eE := by
    intro i _ hi
    refine (hXb i hi).trans ?_
    have hXm : Real.exp (-(Real.pi / E)) * Real.exp (2 * Real.pi * z.re) ≤ 2 * m := hXq ▸ hbig
    calc 2 ^ k * (k ! * (K₂ * (eE * Real.exp (-(Real.pi / E)))) * Dh ^ k) *
          ((1 + 2 * Real.pi) ^ k * Real.exp (2 * Real.pi * z.re))
        = 2 ^ k * (k ! * K₂ * Dh ^ k) * (1 + 2 * Real.pi) ^ k * eE *
          (Real.exp (-(Real.pi / E)) * Real.exp (2 * Real.pi * z.re)) := by ring
      _ ≤ 2 ^ k * (k ! * K₂ * Dh ^ k) * (1 + 2 * Real.pi) ^ k * eE * (2 * m) := by gcongr
      _ = K₃ * eE := by rw [hK₃]; ring
      _ ≤ (K₃ + 1) * eE := by nlinarith
  have hD4 : 1 ≤ (K₃ + 1) * eE := by
    have : 0 ≤ K₃ := by positivity
    nlinarith
  have hb := glw257_comp_le (p1nc_lf_contDiff_Phi m) hcX q k hD4
    (fun i hi => hCφ _ (mem_univ _) i hi) hXD
  refine (glw257_mul_le hc₁ hc₄ q k ha hb k le_rfl).trans ?_
  -- the exponents
  have hXm : Real.exp (-(Real.pi / E)) * Real.exp (2 * Real.pi * z.re) ≤ 2 * m := hXq ▸ hbig
  have hlog : -(Real.pi / E) + 2 * Real.pi * z.re ≤ Real.log (2 * m) := by
    rw [Real.le_log_iff_exp_le (by positivity), Real.exp_add]; exact hXm
  have hlog0 : 0 ≤ Real.log (2 * m) := Real.log_nonneg (by linarith)
  have hkey : δ / E + -(Real.pi / E) + k * (δ / E) ≤
      Real.log (2 * m) + -(ε * z.re) + -(θ / E) := by
    have e1 : δ / E + k * (δ / E) = (k + 1) * δ / E := by ring
    have h2 : (k + 1) * δ / E ≤ (Real.pi - ε / 2 - θ) / E :=
      div_le_div_of_nonneg_right hδk hEpos.le
    have e3 : (Real.pi - ε / 2 - θ) / E - Real.pi / E + ε * z.re + θ / E =
        ε / (2 * Real.pi) * (-(Real.pi / E) + 2 * Real.pi * z.re) := by
      field_simp; ring
    have h4 : ε / (2 * Real.pi) * (-(Real.pi / E) + 2 * Real.pi * z.re) ≤
        ε / (2 * Real.pi) * Real.log (2 * m) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have hε2 : ε ≤ 2 * Real.pi := by linarith
    have h5 : ε / (2 * Real.pi) * Real.log (2 * m) ≤ Real.log (2 * m) :=
      mul_le_of_le_one_left hlog0 ((div_le_one (by positivity)).2 hε2)
    linarith
  have hw : expNegInvGlue (E / θ) = Real.exp (-(θ / E)) := by
    rw [glw257_expNegInvGlue_of_pos (div_pos hEpos hθ), inv_div]
  have hexp : eE * Real.exp (-(Real.pi / E)) * eE ^ k ≤
      2 * m * Real.exp (-(ε * z.re)) * expNegInvGlue (E / θ) := by
    rw [hw, heE, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    calc Real.exp (δ / E + -(Real.pi / E) + k * (δ / E))
        ≤ Real.exp (Real.log (2 * m) + -(ε * z.re) + -(θ / E)) := Real.exp_le_exp.2 hkey
      _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
  calc 2 ^ k * (k ! * (K₁ * (eE * Real.exp (-(Real.pi / E)))) * Dh ^ k) *
        (k ! * Cφ * ((K₃ + 1) * eE) ^ k)
      = K₄ * (eE * Real.exp (-(Real.pi / E)) * eE ^ k) := by rw [hK₄, mul_pow]; ring
    _ ≤ K₄ * (2 * m * Real.exp (-(ε * z.re)) * expNegInvGlue (E / θ)) := by gcongr
    _ = K₄ * (2 * m) * Real.exp (-(ε * z.re)) * expNegInvGlue (h p / θ) := by ring

/-- **The decay of the cut-off growing term**: for `h` with bounded derivatives and
`0 ≤ h ≤ 1` on `S`, `m ≥ 1` and `0 ≤ ε < 2π`, all derivatives of `(p, z) ↦ Θ_m(h(p), Re z)` are
`O(e^{−ε Re z})` on `S × {Re z ≥ 0}`. -/
theorem p1nc_lf_Th_dec {S : Set P} {h : P → ℝ} (hh : p1ncLfBdd S h) (h0 : ∀ p ∈ S, 0 ≤ h p)
    (h1 : ∀ p ∈ S, h p ≤ 1) {m : ℝ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < 2 * Real.pi) : p1ncLfDec S ε (p1ncLfTh m h) := by
  refine ⟨p1nc_lf_contDiff_Th m hh.1, fun k => ?_⟩
  have hθ : 0 < (Real.pi - ε / 2) / 2 := by linarith
  obtain ⟨C, hC0, hC⟩ := p1nc_lf_Th_decW hh h0 h1 hm hε0 hθ (by linarith) k
  refine ⟨C, hC0, fun p hp z hz => (hC p hp z hz).trans ?_⟩
  have hw : expNegInvGlue (h p / ((Real.pi - ε / 2) / 2)) ≤ 1 := by
    unfold expNegInvGlue
    split_ifs
    · exact zero_le_one
    · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (by
        have := h0 p hp; positivity)))
  exact mul_le_of_le_one_right (by positivity) hw

end Theta

end GWMemoir
