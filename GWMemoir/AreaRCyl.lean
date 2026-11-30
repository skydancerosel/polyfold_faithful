import GWMemoir.AreaRComp
import GWMemoir.Skeleton

/-!
# The change of variables of the half-cylinder induced by a holomorphic change of chart

Let `ψ` be holomorphic near `0` with `ψ(0) = 0` and `ψ'(0) = λ ≠ 0`.  Near `0`,
`ψ(z) = λ z e^{g(z)}` with `g` holomorphic, `g(0) = 0`, `|g(z)| ≤ A|z|` (`areaR_factor`).  In the
cylinder coordinates `z = e^{-2π(s+it)}` this reads `(s, t) ↦ (s, t) + c + G(s, t)` with the
constant `c = -log λ / 2π` and `G(s, t) = -g(e^{-2π(s+it)}) / 2π = O(e^{-2πs})`, a holomorphic
function of `s + it`.  The Cauchy estimates bound all its derivatives by `C_m e^{-2πs}`
(`areaR_iteratedFDeriv_G_le`).

* **`areaR_exists_chg`**: there is a change of variables `Φ` of a half-cylinder `{s ≥ s₁}` in the
  sense of `AreaR.Chg` with `e^{-2π Φ(s,t)} = ψ(e^{-2π(s+it)})` for `s ≥ s₁` (complex notation).
  It is `Φ(p) = p + c + θ(s) G(p)` with a cut-off `θ`; on `{s ≥ s₁}` the derivative `DG` is
  small, which gives injectivity and `|det DΦ| ≥ 1/2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace GWMemoir

namespace AreaR

/-! ## 1. The factorization `ψ(z) = λ z e^{g(z)}` -/

/-- **`ψ(z) = λ z e^{g(z)}` near `0`**, with `g` holomorphic and `|g(z)| ≤ A|z|`. -/
theorem areaR_factor {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = 0)
    (hd : deriv ψ 0 ≠ 0) :
    ∃ g : ℂ → ℂ, ∃ r > 0, ∃ A : ℝ, 0 ≤ A ∧ DifferentiableOn ℂ g (ball 0 r) ∧
      ∀ z ∈ ball (0 : ℂ) r, ψ z = deriv ψ 0 * z * Complex.exp (g z) ∧ ‖g z‖ ≤ A * ‖z‖ := by
  set lam := deriv ψ 0 with hlam
  obtain ⟨r₀, hr₀, hψd⟩ : ∃ r₀ > 0, DifferentiableOn ℂ ψ (ball 0 r₀) := by
    obtain ⟨r₀, hr₀, h⟩ := Metric.eventually_nhds_iff_ball.1 hψ.eventually_analyticAt
    exact ⟨r₀, hr₀, fun z hz => (h z hz).differentiableAt.differentiableWithinAt⟩
  set q := dslope ψ 0 with hqdef
  have hqd : DifferentiableOn ℂ q (ball 0 r₀) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 hr₀)).2 hψd
  have hq0 : q 0 = lam := dslope_same ψ 0
  have hqc : ContinuousAt (fun z => q z / lam) 0 :=
    ((hqd.differentiableAt (ball_mem_nhds 0 hr₀)).continuousAt).div_const lam
  obtain ⟨r₁, hr₁, hr₁q⟩ := Metric.continuousAt_iff.1 hqc (1 / 2) (by norm_num)
  set r₂ := min r₀ r₁ with hr₂
  have hre : ∀ z ∈ ball (0 : ℂ) r₂, 1 / 2 < (q z / lam).re := by
    intro z hz
    have h := hr₁q (lt_of_lt_of_le (mem_ball.1 hz) (min_le_right _ _))
    rw [hq0, div_self hd, Complex.dist_eq] at h
    have h2 := Complex.abs_re_le_norm (q z / lam - 1)
    rw [Complex.sub_re, Complex.one_re] at h2
    have := (abs_le.1 h2).1
    linarith
  set g : ℂ → ℂ := fun z => Complex.log (q z / lam) with hgdef
  have hgd : DifferentiableOn ℂ g (ball 0 r₂) := by
    intro z hz
    have hz0 : z ∈ ball (0 : ℂ) r₀ := ball_subset_ball (min_le_left _ _) hz
    exact (((hqd.differentiableAt (isOpen_ball.mem_nhds hz0)).div_const lam).clog
      (Complex.mem_slitPlane_iff.2 (Or.inl (by linarith [hre z hz])))).differentiableWithinAt
  have hg0 : g 0 = 0 := by simp [hgdef, hq0, div_self hd]
  have hgc : ContinuousAt (dslope g 0) 0 :=
    continuousAt_dslope_same.2 (hgd.differentiableAt (ball_mem_nhds 0 (lt_min hr₀ hr₁)))
  obtain ⟨r₃, hr₃, hr₃g⟩ := Metric.continuousAt_iff.1 hgc 1 one_pos
  refine ⟨g, min r₂ r₃, lt_min (lt_min hr₀ hr₁) hr₃, ‖dslope g 0 0‖ + 1, by positivity,
    hgd.mono (ball_subset_ball (min_le_left _ _)), fun z hz => ⟨?_, ?_⟩⟩
  · have hz2 : z ∈ ball (0 : ℂ) r₂ := ball_subset_ball (min_le_left _ _) hz
    have h1 := sub_smul_dslope ψ 0 z
    rw [hψ0, sub_zero, sub_zero, smul_eq_mul] at h1
    have hne : q z / lam ≠ 0 := fun h => by
      have := hre z hz2
      rw [h, Complex.zero_re] at this
      linarith
    simp only [hgdef]
    rw [Complex.exp_log hne, ← h1]
    field_simp
    rfl
  · have h1 := sub_smul_dslope g 0 z
    rw [hg0, sub_zero, sub_zero, smul_eq_mul] at h1
    rw [← h1, norm_mul, mul_comm]
    have h3 := hr₃g (lt_of_lt_of_le (mem_ball.1 hz) (min_le_right _ _))
    rw [dist_eq_norm] at h3
    have h4 := norm_sub_norm_le (dslope g 0 z) (dslope g 0 0)
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-! ## 2. The holomorphic function `G(ζ) = -g(e^{-2πζ}) / 2π` and its derivatives -/

lemma areaR_norm_exp (ζ : ℂ) :
    ‖Complex.exp (-2 * Real.pi * ζ)‖ = Real.exp (-2 * Real.pi * ζ.re) := by
  rw [Complex.norm_exp]
  congr 1
  simp

section Holo

variable {g : ℂ → ℂ} {r A : ℝ}

/-- `s₀ = -log r / 2π`, where `|e^{-2πζ}| = r`. -/
def areaRS (r : ℝ) : ℝ := -Real.log r / (2 * Real.pi)

/-- `G(ζ) = -g(e^{-2πζ}) / 2π`. -/
def areaRh (g : ℂ → ℂ) (ζ : ℂ) : ℂ := -g (Complex.exp (-2 * Real.pi * ζ)) / (2 * Real.pi)

lemma areaR_exp_mem_ball (hr : 0 < r) {ζ : ℂ} (hζ : areaRS r < ζ.re) :
    Complex.exp (-2 * Real.pi * ζ) ∈ ball (0 : ℂ) r := by
  rw [mem_ball, dist_zero_right, areaR_norm_exp]
  have hπ := Real.pi_pos
  have h1 : -2 * Real.pi * ζ.re < Real.log r := by
    unfold areaRS at hζ
    rw [div_lt_iff₀ (by positivity)] at hζ
    linarith
  calc Real.exp (-2 * Real.pi * ζ.re) < Real.exp (Real.log r) := Real.exp_lt_exp.2 h1
    _ = r := Real.exp_log hr

lemma isOpen_half (S : ℝ) : IsOpen {ζ : ℂ | S < ζ.re} :=
  isOpen_lt continuous_const Complex.continuous_re

lemma areaRh_differentiableOn (hr : 0 < r) (hg : DifferentiableOn ℂ g (ball 0 r)) :
    DifferentiableOn ℂ (areaRh g) {ζ : ℂ | areaRS r < ζ.re} := by
  intro ζ hζ
  have hE : DifferentiableAt ℂ (fun ζ : ℂ => Complex.exp (-2 * Real.pi * ζ)) ζ :=
    ((differentiableAt_id.const_mul _).cexp)
  have hgE := (hg.differentiableAt (isOpen_ball.mem_nhds (areaR_exp_mem_ball hr hζ))).comp ζ hE
  exact (hgE.neg.div_const _).differentiableWithinAt

lemma areaRh_norm_le (hr : 0 < r)
    (hgb : ∀ z ∈ ball (0 : ℂ) r, ‖g z‖ ≤ A * ‖z‖) {ζ : ℂ} (hζ : areaRS r < ζ.re) :
    ‖areaRh g ζ‖ ≤ A / (2 * Real.pi) * Real.exp (-2 * Real.pi * ζ.re) := by
  have hπ := Real.pi_pos
  have h := hgb _ (areaR_exp_mem_ball hr hζ)
  rw [areaR_norm_exp] at h
  rw [areaRh, norm_div, norm_neg]
  have e : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
  rw [e, div_le_iff₀ (by positivity)]
  calc _ ≤ A * Real.exp (-2 * Real.pi * ζ.re) := h
    _ = _ := by field_simp

/-- **The Cauchy estimates**: `|G^{(n)}(ζ)| ≤ n! 2ⁿ B e^{-2π Re ζ}` for `Re ζ ≥ s₀ + 1`. -/
lemma areaRh_iteratedDeriv_le (hr : 0 < r) (hA : 0 ≤ A) (hg : DifferentiableOn ℂ g (ball 0 r))
    (hgb : ∀ z ∈ ball (0 : ℂ) r, ‖g z‖ ≤ A * ‖z‖) (n : ℕ) {ζ : ℂ}
    (hζ : areaRS r + 1 ≤ ζ.re) :
    ‖iteratedDeriv n (areaRh g) ζ‖ ≤
      n.factorial * (A / (2 * Real.pi) * Real.exp Real.pi * Real.exp (-2 * Real.pi * ζ.re)) /
        (1 / 2) ^ n := by
  have hπ := Real.pi_pos
  have hsub : closure (ball ζ (1 / 2)) ⊆ {w : ℂ | areaRS r < w.re} := by
    rw [closure_ball ζ (by norm_num)]
    intro w hw
    have h1 := Complex.abs_re_le_norm (w - ζ)
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [Complex.sub_re] at h1
    have := (abs_le.1 (h1.trans hw)).1
    change areaRS r < w.re
    linarith
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num)
    ((areaRh_differentiableOn hr hg).mono hsub).diffContOnCl fun w hw => ?_
  have hw' : areaRS r < w.re := hsub (sphere_subset_closedBall.trans
    (closure_ball ζ (by norm_num)).symm.subset hw)
  refine (areaRh_norm_le hr hgb hw').trans ?_
  have hA' : 0 ≤ A / (2 * Real.pi) := by positivity
  have h1 := Complex.abs_re_le_norm (w - ζ)
  rw [mem_sphere, dist_eq_norm] at hw
  rw [Complex.sub_re, hw] at h1
  have h2 := (abs_le.1 h1).1
  have h3 : Real.exp (-2 * Real.pi * w.re) ≤
      Real.exp Real.pi * Real.exp (-2 * Real.pi * ζ.re) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  calc A / (2 * Real.pi) * Real.exp (-2 * Real.pi * w.re)
      ≤ A / (2 * Real.pi) * (Real.exp Real.pi * Real.exp (-2 * Real.pi * ζ.re)) :=
        mul_le_mul_of_nonneg_left h3 hA'
    _ = _ := by ring

end Holo

/-! ## 3. The real function `G` on the plane -/

/-- `(s, t) ↦ s + it`. -/
abbrev areaRL : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

lemma areaRL_re (p : ℝ × ℝ) : (areaRL p).re = p.1 := by simp [areaRL]

lemma expPolar_eq_L (p : ℝ × ℝ) : expPolar p = Complex.exp (-2 * Real.pi * areaRL p) := by
  rw [expPolar, areaRL, Complex.equivRealProdCLM_symm_apply]

/-- `G(s, t) = -g(e^{-2π(s+it)}) / 2π` in real coordinates. -/
def areaRG (g : ℂ → ℂ) (p : ℝ × ℝ) : ℝ × ℝ :=
  Complex.equivRealProdCLM (areaRh g (areaRL p))

section Real

variable {g : ℂ → ℂ} {r A : ℝ}

lemma areaRG_eq (g : ℂ → ℂ) :
    areaRG g = Complex.equivRealProdCLM ∘ (areaRh g ∘ areaRL) := rfl

lemma areaRG_contDiffAt (hr : 0 < r) (hg : DifferentiableOn ℂ g (ball 0 r)) {p : ℝ × ℝ}
    (hp : areaRS r < p.1) : ContDiffAt ℝ ∞ (areaRG g) p := by
  have hh : ContDiffAt ℂ ∞ (areaRh g) (areaRL p) :=
    ((areaRh_differentiableOn hr hg).contDiffOn (isOpen_half _)).contDiffAt
      ((isOpen_half _).mem_nhds (by change areaRS r < (areaRL p).re; rw [areaRL_re]; exact hp))
  rw [areaRG_eq]
  exact Complex.equivRealProdCLM.contDiff.contDiffAt.comp p
    ((hh.restrict_scalars ℝ).comp p areaRL.contDiff.contDiffAt)

lemma areaRG_add_one (g : ℂ → ℂ) (s t : ℝ) : areaRG g (s, t + 1) = areaRG g (s, t) := by
  simp only [areaRG, areaRh]
  rw [← expPolar_eq_L, ← expPolar_eq_L, expPolar_add_one]

/-- The constant of the bound of the `m`-th derivative of `G`. -/
def areaRK (A : ℝ) (m : ℕ) : ℝ :=
  ‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ *
    (m.factorial * (A / (2 * Real.pi) * Real.exp Real.pi) / (1 / 2) ^ m) *
      ‖(areaRL : (ℝ × ℝ) →L[ℝ] ℂ)‖ ^ m

lemma areaRK_nonneg {A : ℝ} (hA : 0 ≤ A) (m : ℕ) : 0 ≤ areaRK A m := by
  have := Real.pi_pos
  unfold areaRK; positivity

/-- **`‖D^m G(s, t)‖ ≤ K_m e^{-2πs}`** for `s ≥ s₀ + 1`. -/
theorem areaR_iteratedFDeriv_G_le (hr : 0 < r) (hA : 0 ≤ A) (hg : DifferentiableOn ℂ g (ball 0 r))
    (hgb : ∀ z ∈ ball (0 : ℂ) r, ‖g z‖ ≤ A * ‖z‖) (m : ℕ) {p : ℝ × ℝ}
    (hp : areaRS r + 1 ≤ p.1) :
    ‖iteratedFDeriv ℝ m (areaRG g) p‖ ≤ areaRK A m * Real.exp (-2 * Real.pi * p.1) := by
  have hπ := Real.pi_pos
  have hp' : areaRS r < (areaRL p).re := by rw [areaRL_re]; linarith
  have hh : ContDiffAt ℂ ∞ (areaRh g) (areaRL p) :=
    ((areaRh_differentiableOn hr hg).contDiffOn (isOpen_half _)).contDiffAt
      ((isOpen_half _).mem_nhds hp')
  rw [areaRG_eq, ContinuousLinearEquiv.iteratedFDeriv_comp_left]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  have hR := areaRL.iteratedFDerivWithin_comp_right (areaRh g) uniqueDiffOn_univ
    (mem_univ (areaRL p)) m
  simp only [preimage_univ, iteratedFDerivWithin_univ] at hR
  rw [hR]
  have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ m (areaRh g) (areaRL p)) fun _ => (areaRL : (ℝ × ℝ) →L[ℝ] ℂ)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : iteratedFDeriv ℝ m (areaRh g) (areaRL p) =
      (iteratedFDeriv ℂ m (areaRh g) (areaRL p)).restrictScalars ℝ :=
    ((hh.of_le (by exact_mod_cast le_top)).restrictScalars_iteratedFDeriv (𝕜 := ℝ)).symm
  have h3 : ‖iteratedFDeriv ℝ m (areaRh g) (areaRL p)‖ ≤
      m.factorial * (A / (2 * Real.pi) * Real.exp Real.pi * Real.exp (-2 * Real.pi * p.1)) /
        (1 / 2) ^ m := by
    rw [h2, ContinuousMultilinearMap.norm_restrictScalars,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← areaRL_re p]
    exact areaRh_iteratedDeriv_le hr hA hg hgb m (by rw [areaRL_re]; exact hp)
  calc _ ≤ ‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ *
        (‖iteratedFDeriv ℝ m (areaRh g) (areaRL p)‖ * ‖(areaRL : (ℝ × ℝ) →L[ℝ] ℂ)‖ ^ m) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ ‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ *
        (m.factorial * (A / (2 * Real.pi) * Real.exp Real.pi * Real.exp (-2 * Real.pi * p.1)) /
          (1 / 2) ^ m * ‖(areaRL : (ℝ × ℝ) →L[ℝ] ℂ)‖ ^ m) := by gcongr
    _ = areaRK A m * Real.exp (-2 * Real.pi * p.1) := by unfold areaRK; ring

end Real

/-! ## 4. The change of variables -/

lemma areaR_norm_iteratedFDeriv_affine (c : ℝ × ℝ) (n : ℕ) (x : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ (n + 1) (fun p : ℝ × ℝ => p + c) x‖ ≤ 1 := by
  rw [← norm_iteratedFDeriv_fderiv]
  have e : fderiv ℝ (fun p : ℝ × ℝ => p + c) = fun _ => ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    funext p; rw [fderiv_add_const, fderiv_fun_id]
  rw [e]
  cases n with
  | zero => rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
  | succ n => rw [iteratedFDeriv_succ_const]; simp

lemma areaR_norm_fderiv_eq (f : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    ‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]

lemma areaR_det_id : (ContinuousLinearMap.id ℝ (ℝ × ℝ)).det = 1 := by
  change LinearMap.det ((ContinuousLinearMap.id ℝ (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1
  rw [ContinuousLinearMap.coe_id, LinearMap.det_id]

/-- **The change of variables of a half-cylinder induced by a holomorphic change of chart**:
for `ψ` holomorphic at `0`, `ψ(0) = 0`, `ψ'(0) ≠ 0`, there is a change of variables `Φ` of a
half-cylinder `{s ≥ s₁}` with `e^{-2π Φ(s,t)} = ψ(e^{-2π(s+it)})` there. -/
theorem areaR_exists_chg {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = 0)
    (hd : deriv ψ 0 ≠ 0) :
    ∃ D : Chg, ∀ p : ℝ × ℝ, D.s₁ ≤ p.1 → expPolar (D.Φ p) = ψ (expPolar p) := by
  obtain ⟨g, r, hr, A, hA, hgd, hg⟩ := areaR_factor hψ hψ0 hd
  have hg' : ∀ z ∈ ball (0 : ℂ) r, ‖g z‖ ≤ A * ‖z‖ := fun z hz => (hg z hz).2
  have hπ := Real.pi_pos
  set S₁ : ℝ := areaRS r + 1 with hS₁
  set c₀ : ℝ × ℝ := Complex.equivRealProdCLM (-Complex.log (deriv ψ 0) / (2 * Real.pi))
    with hc₀
  have hθc : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (s - S₁) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  set Gθ : ℝ × ℝ → ℝ × ℝ := fun p => Real.smoothTransition (p.1 - S₁) • areaRG g p with hGθdef
  have hGθ : ContDiff ℝ ∞ Gθ := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p.1 < S₁
    · have h : Gθ =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q hq
        have hq' : q.1 < S₁ := hq
        change Real.smoothTransition (q.1 - S₁) • areaRG g q = 0
        rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h
    · push Not at hp
      exact (hθc.comp contDiff_fst).contDiffAt.smul (areaRG_contDiffAt hr hgd (by linarith))
  have hGθeq : ∀ p : ℝ × ℝ, S₁ + 1 < p.1 → Gθ =ᶠ[𝓝 p] areaRG g := by
    intro p hp
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with q hq
    have hq' : S₁ + 1 < q.1 := hq
    change Real.smoothTransition (q.1 - S₁) • areaRG g q = areaRG g q
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  have hGθd : Differentiable ℝ Gθ := hGθ.differentiable (by simp)
  set Φ : ℝ × ℝ → ℝ × ℝ := fun p => p + c₀ + Gθ p with hΦdef
  have hΦs : ContDiff ℝ ∞ Φ := (contDiff_id.add contDiff_const).add hGθ
  have hΦd : ∀ x, HasFDerivAt Φ (ContinuousLinearMap.id ℝ (ℝ × ℝ) + fderiv ℝ Gθ x) x :=
    fun x => ((hasFDerivAt_id x).add_const c₀).add (hGθd x).hasFDerivAt
  -- the smallness of `G` and `DG` on `{s ≥ s₁}`
  have hdet := (ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := ℝ × ℝ)).continuousAt
    (x := ContinuousLinearMap.id ℝ (ℝ × ℝ))
  obtain ⟨ε, hε, hdetε⟩ := Metric.continuousAt_iff.1 hdet (1 / 2) (by norm_num)
  set η : ℝ := min 1 (min (1 / 2) (ε / 2)) with hηdef
  have hη : 0 < η := lt_min one_pos (lt_min (by norm_num) (by linarith))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η < ε := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
    (by linarith)
  have ht : Tendsto (fun s : ℝ => (areaRK A 0 + areaRK A 1) * Real.exp (-2 * Real.pi * s))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -2 * Real.pi * s) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (areaRK A 0 + areaRK A 1)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 (ht.eventually (ge_mem_nhds hη))
  set s₁ : ℝ := max a (S₁ + 2) with hs₁
  have hK0 := areaRK_nonneg hA 0
  have hK1 := areaRK_nonneg hA 1
  have hxs : ∀ x : ℝ × ℝ, s₁ ≤ x.1 → S₁ + 1 < x.1 := fun x hx => by
    linarith [le_max_right a (S₁ + 2)]
  have hxS : ∀ x : ℝ × ℝ, s₁ ≤ x.1 → areaRS r + 1 ≤ x.1 := fun x hx => by
    linarith [hxs x hx]
  have hsmall : ∀ x : ℝ × ℝ, s₁ ≤ x.1 →
      (areaRK A 0 + areaRK A 1) * Real.exp (-2 * Real.pi * x.1) ≤ η :=
    fun x hx => ha x.1 ((le_max_left _ _).trans hx)
  have hG0 : ∀ x : ℝ × ℝ, s₁ ≤ x.1 → ‖Gθ x‖ ≤ 1 := by
    intro x hx
    rw [(hGθeq x (hxs x hx)).eq_of_nhds]
    have h := areaR_iteratedFDeriv_G_le hr hA hgd hg' 0 (hxS x hx)
    rw [norm_iteratedFDeriv_zero] at h
    have := hsmall x hx
    have he := Real.exp_pos (-2 * Real.pi * x.1)
    nlinarith
  have hG1 : ∀ x : ℝ × ℝ, s₁ ≤ x.1 → ‖fderiv ℝ Gθ x‖ ≤ η := by
    intro x hx
    rw [(hGθeq x (hxs x hx)).fderiv_eq, areaR_norm_fderiv_eq]
    have h := areaR_iteratedFDeriv_G_le hr hA hgd hg' 1 (hxS x hx)
    have := hsmall x hx
    have he := Real.exp_pos (-2 * Real.pi * x.1)
    nlinarith
  have hG0' : ∀ x : ℝ × ℝ, s₁ ≤ x.1 → |(Gθ x).1| ≤ 1 ∧ |(Gθ x).2| ≤ 1 := fun x hx =>
    ⟨by rw [← Real.norm_eq_abs]; exact (norm_fst_le _).trans (hG0 x hx),
      by rw [← Real.norm_eq_abs]; exact (norm_snd_le _).trans (hG0 x hx)⟩
  have hconv : Convex ℝ {x : ℝ × ℝ | s₁ ≤ x.1} := by
    intro x hx y hy u v hu hv huv
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hx hy ⊢
    have h1 := mul_le_mul_of_nonneg_left hx hu
    have h2 := mul_le_mul_of_nonneg_left hy hv
    have h3 : u * s₁ + v * s₁ = s₁ := by rw [← add_mul, huv, one_mul]
    linarith
  refine ⟨Chg.mk Φ hΦs ?_ s₁ ?_ (1 / 2) (by norm_num) ?_ (⌈|c₀.2|⌉₊ + 2) ?_ (|c₀.1| + 1) ?_ ?_,
    ?_⟩
  · intro s t
    have hp := areaRG_add_one g s t
    simp only [hΦdef, hGθdef, hp]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  · intro x hx y hy hxy
    have hlip : ‖Gθ y - Gθ x‖ ≤ 1 / 2 * ‖y - x‖ :=
      hconv.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hGθd z)
        (fun z hz => (hG1 z hz).trans hη2) hx hy
    have h2 : x + Gθ x = y + Gθ y := by
      have h := hxy
      simp only [hΦdef] at h
      rw [add_right_comm x, add_right_comm y] at h
      exact add_right_cancel h
    have e : y - x = -(Gθ y - Gθ x) := by
      rw [neg_sub, sub_eq_sub_iff_add_eq_add, ← h2, add_comm]
    rw [e, norm_neg] at hlip
    have h3 : ‖y - x‖ ≤ 0 := by
      have := norm_nonneg (Gθ y - Gθ x)
      rw [e, norm_neg] at *
      linarith
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h3)).symm
  · intro x hx
    rw [(hΦd x).fderiv]
    have h1 : dist (ContinuousLinearMap.id ℝ (ℝ × ℝ) + fderiv ℝ Gθ x)
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) < ε := by
      rw [dist_eq_norm, add_sub_cancel_left]; exact lt_of_le_of_lt (hG1 x hx) hη3
    have h2 := hdetε h1
    rw [areaR_det_id, Real.dist_eq] at h2
    have := (abs_lt.1 h2).1
    rw [abs_of_pos (by linarith)]
    linarith
  · intro x hx ht
    have h1 := (hG0' x hx).2
    have h2 := Nat.le_ceil |c₀.2|
    have h3 := le_abs_self c₀.2
    have h4 := neg_abs_le c₀.2
    obtain ⟨h5, h6⟩ := abs_le.1 h1
    obtain ⟨ht1, ht2⟩ := ht
    simp only [hΦdef, Prod.snd_add, mem_Ioc]
    push_cast
    constructor <;> linarith
  · intro x hx
    have e : (Φ x).1 - x.1 = c₀.1 + (Gθ x).1 := by simp only [hΦdef, Prod.fst_add]; ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith [(hG0' x hx).1])
  · intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    refine ⟨1 + areaRK A (n + 1) * Real.exp (-2 * Real.pi * s₁), fun x hx => ?_⟩
    have e : Φ = (fun p : ℝ × ℝ => p + c₀) + Gθ := rfl
    have haf : ContDiff ℝ ∞ fun p : ℝ × ℝ => p + c₀ := contDiff_id.add contDiff_const
    rw [e, iteratedFDeriv_add_apply (haf.contDiffAt.of_le (by exact_mod_cast le_top))
      (hGθ.contDiffAt.of_le (by exact_mod_cast le_top))]
    refine (norm_add_le _ _).trans (add_le_add (areaR_norm_iteratedFDeriv_affine c₀ n x) ?_)
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) (hGθeq x (hxs x hx)) (n + 1)).eq_of_nhds]
    refine (areaR_iteratedFDeriv_G_le hr hA hgd hg' (n + 1) (hxS x hx)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith))
      (areaRK_nonneg hA _)
  · intro p hp
    have hGp : Gθ p = areaRG g p := (hGθeq p (hxs p hp)).eq_of_nhds
    have hz : expPolar p ∈ ball (0 : ℂ) r := by
      rw [expPolar_eq_L]
      exact areaR_exp_mem_ball hr (by rw [areaRL_re]; linarith [hxS p hp])
    rw [(hg _ hz).1]
    change expPolar (p + c₀ + Gθ p) = _
    rw [hGp, expPolar_eq_L, expPolar_eq_L, map_add, map_add, hc₀, areaRG,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply, areaRh]
    have hπ' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hπ.ne'
    have e : -2 * (Real.pi : ℂ) * (areaRL p + -Complex.log (deriv ψ 0) / (2 * Real.pi) +
        -g (Complex.exp (-2 * Real.pi * areaRL p)) / (2 * Real.pi)) =
        -2 * Real.pi * areaRL p + Complex.log (deriv ψ 0) +
          g (Complex.exp (-2 * Real.pi * areaRL p)) := by
      field_simp; ring
    rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_log hd]
    ring

end AreaR

end GWMemoir
