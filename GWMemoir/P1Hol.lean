import GWMemoir.SphereStability
import GWMemoir.CokernelSphere
import GWMemoir.S2SecForm

/-!
# Holomorphic maps `S² → S²` near the identity fixing `e₀, e₁, e₂`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) for
genus `0`, three marked points and the class `[ℙ¹]` of `Q = S²` with `J = jStd`: the solution
set `S(∂̄_J)` (p. 9) is read in the chart `ξ ↦ ex_id(ξ)` at the centre `u = id` of `sphere3`
(Memoir (4.2), p. 102).  The classification of its points near `u = id` is the following rigid
statement.

**Lemma A.** Let `h : S² → S²` be differentiable at every point, `j`-holomorphic
(`∂̄_{jStd} h = 0`, the operator `NodalSurface.dbar` of Memoir §1.3, p. 8), `C⁰`-close to the
identity (`‖h(y) - y‖ < 1/50` in `ℝ³` for every `y`) and fixing `e₀, e₁, e₂`.  Then `h = id`.

The proof is elementary (no degree theory):

* `∂̄ h = 0` is `dh ∘ j = j ∘ dh`, so `h` read in the holomorphic charts `σ_s` is complex
  differentiable wherever it is defined (`p1h_differentiableAt_chart`);
* in the chart `τ = σ₋₁` at `e₂ = h(e₂)`, `g(w) = τ(h(τ⁻¹ w))` is holomorphic on the unit disc
  with `g(0) = 0` and `|g(w) - w| ≤ 24/50` (`τ` is `24`-Lipschitz on the upper hemisphere,
  `p1h_tau_lip`); the Schwarz lemma gives `|g(w) - w| ≤ (24/50) |w|`, hence `|g(w)| ≥ |w|/2`
  (`p1h_norm_g_ge`);
* so `h(y) ≠ e₂` for `y ≠ e₂` (`p1h_ne_pt2`): near `e₂` because `g` has no zero but `0`, away
  from `e₂` by `C⁰`-closeness.  In the chart `σ = σ₁`, `f = σ ∘ h ∘ σ⁻¹` is entire, and
  `σ = 1/τ` gives `|f(z)| ≤ 2 |z|` for `|z| > 1` (`p1h_chartMap_bound`);
* Liouville for `(f(z) - f(0))/z` makes `f` affine (`p1h_affine_of_bound`); it fixes
  `σ(e₀) ≠ σ(e₁)`, so `f = id` and `h = id` (`p1_hol_eq_id`).

## Main results

* **`p1_hol_eq_id`**: Lemma A;
* `p1_hol_eq_id_hyps`: the identity satisfies its hypotheses;
* `p1h_holo_of_dbar`: `∂̄_{jStd} h = 0` gives `dh ∘ j = j ∘ dh`;
* `p1h_differentiableAt_chart`: a `j`-holomorphic map read in the charts `σ_s, σ_{s'}` is complex
  differentiable;
* `p1h_affine_of_bound`: an entire function of linear growth is affine.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Metric Filter

noncomputable section

namespace GWMemoir

/-! ## 1. `∂̄ h = 0` and the charts -/

/-- **`∂̄_{jStd} h = 0` is `dh ∘ j = j ∘ dh`** (Memoir §1.3, p. 8). -/
theorem p1h_holo_of_dbar {h : S2 → S2} (hcr : sphere3.dbar jStd h = 0) (y : S2) (v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y (jStdMap y v) =
      jStdMap (h y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y v) := by
  set T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y with hT
  have h1 : sphere3.dbar jStd h y v = 0 := by rw [hcr]; rfl
  change (1 / 2 : ℝ) • (T v + jStdMap (h y) (T (jStdMap y v))) = 0 at h1
  have h2 : T v + jStdMap (h y) (T (jStdMap y v)) = 0 :=
    (smul_eq_zero.1 h1).resolve_left (by norm_num)
  have hJJ : ∀ (q : S2) (w : E2), jStdMap q (jStdMap q w) = -w := fun q w => by
    have := congrArg (fun L => L w) (jStdMap_sq q)
    simpa using this
  have h3 := congrArg (jStdMap (h y)) h2
  rw [map_add, hJJ, map_zero] at h3
  rw [add_neg_eq_zero] at h3
  exact h3.symm

/-- **A `j`-holomorphic map read in the holomorphic charts is complex differentiable**:
`z ↦ σ_{s'}(h(σ_s⁻¹ z))` at a point where `h` is differentiable, `dh ∘ j = j ∘ dh`, and the image
lies in the source of `σ_{s'}`. -/
theorem p1h_differentiableAt_chart {s s' : ℝ} (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1) {h : S2 → S2}
    {z : ℂ} (hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h ((holChart s hs).symm z))
    (hmem : h ((holChart s hs).symm z) ∈ (holChart s' hs').source)
    (hholo : ∀ v, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h ((holChart s hs).symm z)
        (jStdMap ((holChart s hs).symm z) v) =
      jStdMap (h ((holChart s hs).symm z))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h ((holChart s hs).symm z) v)) :
    DifferentiableAt ℂ (fun z => holChart s' hs' (h ((holChart s hs).symm z))) z := by
  set x := (holChart s hs).symm z
  have hσ := (holChart_holo s' hs' _ hmem).1
  have hτ := mdifferentiable_holChart_symm s hs z
  have hcomp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (holChart s' hs' ∘ (h ∘ (holChart s hs).symm)) z := hσ.comp z (hd.comp z hτ)
  have hdiff : DifferentiableAt ℝ (fun z => holChart s' hs' (h ((holChart s hs).symm z))) z :=
    mdifferentiableAt_iff_differentiableAt.1 hcomp
  set L := fderiv ℝ (fun z => holChart s' hs' (h ((holChart s hs).symm z))) z
  have hmf : ∀ v, L v = DsigS s' hs' (h x) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h x (DtauS s hs z v)) := by
    intro v
    have e : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (holChart s' hs' ∘ (h ∘ (holChart s hs).symm)) z :
        ℂ →L[ℝ] ℂ) = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (holChart s' hs') (h x)).comp
          ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h x).comp
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (holChart s hs).symm z)) := by
      rw [mfderiv_comp z hσ (hd.comp z hτ), mfderiv_comp z hd hτ]
      rfl
    rw [mfderiv_eq_fderiv] at e
    exact congrArg (fun T => T v) e
  have hCR : ∀ v, L (Complex.I * v) = Complex.I * L v := by
    intro v
    rw [hmf, hmf, DtauS_I, hholo]
    exact DsigS_j s' hs' _ hmem _
  refine (hasFDerivAt_of_restrictScalars ℝ hdiff.hasFDerivAt
    (f' := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (L 1)) ?_).differentiableAt
  refine ContinuousLinearMap.ext fun v => ?_
  change v • L 1 = L v
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  have hI := hCR 1
  rw [mul_one] at hI
  conv_rhs => rw [hv]
  rw [map_add, map_smul, map_smul, hI]
  simp only [smul_eq_mul, Complex.real_smul]
  conv_lhs => rw [← Complex.re_add_im v]
  ring

/-- The chart `τ = σ₋₁` of `S²`, centred at `e₂` and missing `-e₂`. -/
abbrev p1hTau : OpenPartialHomeomorph S2 ℂ := holChart (-1) (by norm_num)

lemma p1hTau_pt2 : p1hTau (pt 2) = 0 := by
  change stereoC (-1) (pt 2 : E3) = 0
  simp [stereoC, pt]

lemma mem_p1hTau_source {y : S2} : y ∈ p1hTau.source ↔ (y : E3) 2 ≠ -1 := by
  change -1 * (y : E3) 2 ≠ 1 ↔ _
  constructor
  · intro h h'; exact h (by rw [h']; norm_num)
  · intro h h'; exact h (by linarith)

lemma p1hTau_symm_two (w : ℂ) :
    ((p1hTau.symm w : S2) : E3) 2 = (1 - Complex.normSq w) / (Complex.normSq w + 1) := by
  change stereoCInv (-1) w 2 = _
  rw [(stereoCInv_apply (-1) w).2.2]
  ring

lemma p1hTau_symm_zero : p1hTau.symm 0 = pt 2 := holChart_neg_symm_zero

lemma p1hTau_tau_symm (w : ℂ) : p1hTau (p1hTau.symm w) = w :=
  holChart_holChart_symm (-1) (by norm_num) w

/-- **`σ = 1/τ`** off `e₂` and `-e₂`. -/
lemma p1h_sig_eq_inv {p : S2} (hp : p ≠ pt 2) (hpm : p ∈ p1hTau.source) :
    sig p = (p1hTau p)⁻¹ := by
  set w := p1hTau p
  have hpw : p1hTau.symm w = p := p1hTau.left_inv hpm
  have hw0 : w ≠ 0 := by
    intro h0
    apply hp
    rw [← hpw, h0, p1hTau_symm_zero]
  have e := holChart_neg_symm_inv w⁻¹ (inv_ne_zero hw0)
  rw [inv_inv] at e
  change p1hTau.symm w = sig.symm w⁻¹ at e
  rw [hpw] at e
  rw [e, sig_sig_symm]

/-- `‖w‖ < 1` exactly when `τ⁻¹(w)` lies in the open upper hemisphere. -/
lemma p1hTau_symm_two_pos_iff (w : ℂ) : 0 < ((p1hTau.symm w : S2) : E3) 2 ↔ ‖w‖ < 1 := by
  rw [p1hTau_symm_two]
  have hn : 0 < Complex.normSq w + 1 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg w) one_pos
  rw [div_pos_iff_of_pos_right hn, sub_pos, Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    nlinarith [norm_nonneg w]
  · intro h
    nlinarith [norm_nonneg w]

/-! ## 2. `τ` is Lipschitz on the upper part of `S²` -/

lemma p1h_quot_bound {a0 a2 b0 b2 D : ℝ} (ha : -(1 / 2) ≤ a2) (hb : -(1 / 2) ≤ b2)
    (hb2 : b2 ≤ 1) (hb0 : |b0| ≤ 1) (h0 : |a0 - b0| ≤ D) (h2 : |a2 - b2| ≤ D) :
    |a0 / (1 + a2) - b0 / (1 + b2)| ≤ 12 * D := by
  have hA : 0 < 1 + a2 := by linarith
  have hB : 0 < 1 + b2 := by linarith
  have hD : 0 ≤ D := (abs_nonneg _).trans h0
  rw [div_sub_div _ _ hA.ne' hB.ne', abs_div, abs_of_pos (mul_pos hA hB),
    div_le_iff₀ (mul_pos hA hB)]
  have key : a0 * (1 + b2) - (1 + a2) * b0 = (a0 - b0) * (1 + b2) + b0 * (b2 - a2) := by ring
  have e1 : |(a0 - b0) * (1 + b2) + b0 * (b2 - a2)| ≤ 3 * D := by
    calc _ ≤ |(a0 - b0) * (1 + b2)| + |b0 * (b2 - a2)| := abs_add_le _ _
      _ = |a0 - b0| * (1 + b2) + |b0| * |b2 - a2| := by
          rw [abs_mul, abs_mul, abs_of_pos hB]
      _ ≤ D * 2 + 1 * D := by
          refine add_le_add (mul_le_mul h0 (by linarith) hB.le hD) ?_
          exact mul_le_mul hb0 (by rwa [abs_sub_comm]) (abs_nonneg _) zero_le_one
      _ = 3 * D := by ring
  have e2 : 1 / 4 ≤ (1 + a2) * (1 + b2) := by nlinarith
  rw [key]
  nlinarith

lemma p1h_abs_coord_le (a b : S2) (i : Fin 3) :
    |(a : E3) i - (b : E3) i| ≤ ‖(a : E3) - (b : E3)‖ := by
  have := PiLp.norm_apply_le ((a : E3) - (b : E3)) i
  rwa [PiLp.sub_apply, Real.norm_eq_abs] at this

lemma p1h_abs_coord_le_one (b : S2) (i : Fin 3) : |(b : E3) i| ≤ 1 := by
  have := PiLp.norm_apply_le (b : E3) i
  rwa [Real.norm_eq_abs, norm_eq_of_mem_sphere] at this

/-- **`τ` is `24`-Lipschitz on `{y₂ ≥ -1/2}`.** -/
theorem p1h_tau_lip {a b : S2} (ha : -(1 / 2) ≤ (a : E3) 2) (hb : -(1 / 2) ≤ (b : E3) 2) :
    ‖p1hTau a - p1hTau b‖ ≤ 24 * ‖(a : E3) - (b : E3)‖ := by
  have hb2 : (b : E3) 2 ≤ 1 := (abs_le.1 (p1h_abs_coord_le_one b 2)).2
  have hre : (p1hTau a - p1hTau b).re =
      (a : E3) 0 / (1 + (a : E3) 2) - (b : E3) 0 / (1 + (b : E3) 2) := by
    change (stereoC (-1) a - stereoC (-1) b).re = _
    rw [Complex.sub_re, stereoC_re, stereoC_re]
    ring_nf
  have him : (p1hTau a - p1hTau b).im =
      (a : E3) 1 / (1 + (a : E3) 2) - (b : E3) 1 / (1 + (b : E3) 2) := by
    change (stereoC (-1) a - stereoC (-1) b).im = _
    rw [Complex.sub_im, stereoC_im, stereoC_im]
    ring_nf
  have h1 := p1h_quot_bound ha hb hb2 (p1h_abs_coord_le_one b 0) (p1h_abs_coord_le a b 0)
    (p1h_abs_coord_le a b 2)
  have h2 := p1h_quot_bound ha hb hb2 (p1h_abs_coord_le_one b 1) (p1h_abs_coord_le a b 1)
    (p1h_abs_coord_le a b 2)
  calc ‖p1hTau a - p1hTau b‖ ≤ |(p1hTau a - p1hTau b).re| + |(p1hTau a - p1hTau b).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 12 * ‖(a : E3) - (b : E3)‖ + 12 * ‖(a : E3) - (b : E3)‖ := by
        rw [hre, him]; exact add_le_add h1 h2
    _ = 24 * ‖(a : E3) - (b : E3)‖ := by ring

/-! ## 3. Liouville -/

/-- **An entire function with `|f(z)| ≤ K |z|` for `|z| > 1` is affine** (Liouville for
`(f(z) - f(0))/z`). -/
theorem p1h_affine_of_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {K : ℝ}
    (hK : ∀ z : ℂ, 1 < ‖z‖ → ‖f z‖ ≤ K * ‖z‖) : ∃ a b : ℂ, ∀ z, f z = b + z * a := by
  set g := dslope f 0
  have hg : Differentiable ℂ g :=
    differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hf.differentiableOn)
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuous.continuousOn
  have hb : Bornology.IsBounded (range g) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max M (K + ‖f 0‖), ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : ‖z‖ ≤ 1
    · exact (hM z (by simpa using hz)).trans (le_max_left _ _)
    · push Not at hz
      have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
      rw [show g z = dslope f 0 z from rfl, dslope_of_ne _ hz0, slope_def_field, sub_zero,
        norm_div]
      have hzpos : 0 < ‖z‖ := by linarith
      have h1 := hK z hz
      have : ‖f z - f 0‖ / ‖z‖ ≤ K + ‖f 0‖ := by
        rw [div_le_iff₀ hzpos]
        have := norm_sub_le (f z) (f 0)
        nlinarith [norm_nonneg (f 0)]
      exact this.trans (le_max_right _ _)
  refine ⟨g 0, f 0, fun z => ?_⟩
  by_cases hz0 : z = 0
  · simp [hz0]
  · have := hg.apply_eq_apply_of_bounded hb z 0
    rw [show g z = dslope f 0 z from rfl, dslope_of_ne _ hz0, slope_def_field, sub_zero] at this
    rw [← this]
    field_simp
    ring

/-! ## 4. Lemma A -/

/-- **The size of the `C⁰`-neighbourhood of the identity in Lemma A**: `‖h(y) - y‖ < 1/50` in
`ℝ³`. -/
def p1HolEps : ℝ := 1 / 50

theorem p1HolEps_pos : 0 < p1HolEps := by norm_num [p1HolEps]

section LemmaA

variable {h : S2 → S2} (hd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y)
  (hcr : sphere3.dbar jStd h = 0) (hc : ∀ y : S2, ‖(h y : E3) - (y : E3)‖ < p1HolEps)
  (h2 : h (pt 2) = pt 2)

/-- `h` read in the chart `τ` at `e₂`: `g(w) = τ(h(τ⁻¹ w))`. -/
def p1hG (h : S2 → S2) (w : ℂ) : ℂ := p1hTau (h (p1hTau.symm w))

include hc in
lemma p1h_coord_close (y : S2) (i : Fin 3) : |(h y : E3) i - (y : E3) i| < p1HolEps :=
  (p1h_abs_coord_le (h y) y i).trans_lt (hc y)

include hc in
lemma p1h_two_ge {w : ℂ} (hw : ‖w‖ < 1) :
    0 < ((p1hTau.symm w : S2) : E3) 2 ∧ -(1 / 2) ≤ ((h (p1hTau.symm w) : S2) : E3) 2 := by
  have hy := (p1hTau_symm_two_pos_iff w).2 hw
  have hcl := abs_lt.1 (p1h_coord_close hc (p1hTau.symm w) 2)
  refine ⟨hy, ?_⟩
  have : p1HolEps = 1 / 50 := rfl
  linarith [hcl.1]

include hc in
lemma p1h_mem_tau_source {w : ℂ} (hw : ‖w‖ < 1) : h (p1hTau.symm w) ∈ p1hTau.source := by
  rw [mem_p1hTau_source]
  have := (p1h_two_ge hc hw).2
  intro h'; linarith

include hd hcr hc in
lemma p1h_differentiableAt_g {w : ℂ} (hw : ‖w‖ < 1) : DifferentiableAt ℂ (p1hG h) w :=
  p1h_differentiableAt_chart (s := -1) (s' := -1) (by norm_num) (by norm_num) (hd _)
    (p1h_mem_tau_source hc hw) (p1h_holo_of_dbar hcr _)

include hc in
lemma p1h_g_sub_le {w : ℂ} (hw : ‖w‖ < 1) : ‖p1hG h w - w‖ ≤ 24 * p1HolEps := by
  obtain ⟨hy, hhy⟩ := p1h_two_ge hc hw
  have e : p1hG h w - w = p1hTau (h (p1hTau.symm w)) - p1hTau (p1hTau.symm w) := by
    rw [p1hTau_tau_symm]; rfl
  rw [e]
  refine (p1h_tau_lip hhy (by linarith)).trans ?_
  exact mul_le_mul_of_nonneg_left (hc _).le (by norm_num)

include hd hcr hc h2 in
/-- **Schwarz lemma in the chart at `e₂`**: `|g(w) - w| ≤ (24/50) |w|`, so `|g(w)| ≥ |w|/2`
on the unit disc. -/
lemma p1h_norm_g_ge {w : ℂ} (hw : ‖w‖ < 1) : ‖w‖ / 2 ≤ ‖p1hG h w‖ := by
  set φ : ℂ → ℂ := fun w => p1hG h w - w
  have hφ0 : φ 0 = 0 := by
    simp only [φ, p1hG, p1hTau_symm_zero, h2, p1hTau_pt2, sub_zero]
  have hdiff : DifferentiableOn ℂ φ (ball 0 1) := fun w hw' =>
    ((p1h_differentiableAt_g hd hcr hc (mem_ball_zero_iff.1 hw')).sub
      differentiableAt_id).differentiableWithinAt
  have hmaps : MapsTo φ (ball 0 1) (closedBall (φ 0) (24 * p1HolEps)) := by
    intro w' hw'
    rw [hφ0, mem_closedBall, dist_zero_right]
    exact p1h_g_sub_le hc (mem_ball_zero_iff.1 hw')
  have hS := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps (mem_ball_zero_iff.2 hw)
  rw [hφ0, dist_zero_right, dist_zero_right, div_one] at hS
  have hε : 24 * p1HolEps = 24 / 50 := by norm_num [p1HolEps]
  rw [hε] at hS
  have htri : ‖w‖ ≤ ‖p1hG h w‖ + ‖φ w‖ := by
    have := norm_sub_le (p1hG h w) (φ w)
    simp only [φ, sub_sub_cancel] at this
    exact this
  nlinarith [norm_nonneg w]

include hd hcr hc h2 in
/-- **`h` takes no point but `e₂` to `e₂`.** -/
lemma p1h_ne_pt2 {y : S2} (hy : y ≠ pt 2) : h y ≠ pt 2 := by
  intro hhy
  by_cases hy2 : 0 < (y : E3) 2
  · have hys : y ∈ p1hTau.source := by rw [mem_p1hTau_source]; intro h'; linarith
    set w := p1hTau y
    have hyw : p1hTau.symm w = y := p1hTau.left_inv hys
    have hw : ‖w‖ < 1 := by rw [← p1hTau_symm_two_pos_iff, hyw]; exact hy2
    have hw0 : w ≠ 0 := by
      intro h0; apply hy; rw [← hyw, h0, p1hTau_symm_zero]
    have hg := p1h_norm_g_ge hd hcr hc h2 hw
    have hg0 : p1hG h w = 0 := by
      simp only [p1hG, hyw, hhy, p1hTau_pt2]
    rw [hg0, norm_zero] at hg
    have := norm_pos_iff.2 hw0
    linarith
  · push Not at hy2
    have hcl := p1h_coord_close hc y 2
    rw [hhy] at hcl
    have hp : ((pt 2 : S2) : E3) 2 = 1 := by simp [pt]
    rw [hp, abs_of_nonneg (by linarith)] at hcl
    have : p1HolEps = 1 / 50 := rfl
    linarith

include hd hcr hc h2 in
lemma p1h_differentiable_chartMap : Differentiable ℂ (chartMap h) := fun z =>
  p1h_differentiableAt_chart (s := 1) (s' := 1) (by norm_num) (by norm_num) (hd _)
    ((mem_sig_source_iff _).2
      (p1h_ne_pt2 hd hcr hc h2 ((mem_sig_source_iff _).1 (sig_symm_mem z))))
    (p1h_holo_of_dbar hcr _)

include hd hcr hc h2 in
/-- **Linear growth in the chart `σ`**: `|σ(h(σ⁻¹ z))| ≤ 2 |z|` for `|z| > 1`. -/
lemma p1h_chartMap_bound (z : ℂ) (hz : 1 < ‖z‖) : ‖chartMap h z‖ ≤ 2 * ‖z‖ := by
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  set w := z⁻¹
  have hw : ‖w‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hw0 : w ≠ 0 := inv_ne_zero hz0
  have hsw : sig.symm z = p1hTau.symm w := (holChart_neg_symm_inv z hz0).symm
  have hp2 : h (sig.symm z) ≠ pt 2 :=
    p1h_ne_pt2 hd hcr hc h2 ((mem_sig_source_iff _).1 (sig_symm_mem z))
  have hpm : h (sig.symm z) ∈ p1hTau.source := by rw [hsw]; exact p1h_mem_tau_source hc hw
  have e : chartMap h z = (p1hG h w)⁻¹ := by
    rw [chartMap, p1h_sig_eq_inv hp2 hpm, p1hG, hsw]
  have hg := p1h_norm_g_ge hd hcr hc h2 hw
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  rw [e, norm_inv]
  have hgpos : 0 < ‖p1hG h w‖ := by linarith
  rw [inv_le_iff_one_le_mul₀ hgpos]
  have hzw : ‖z‖ * ‖w‖ = 1 := by
    rw [norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz0)]
  nlinarith

end LemmaA

/-- **Lemma A (rigid form)**: a map `h : S² → S²`, differentiable at every point, with
`∂̄_{jStd} h = 0`, `‖h(y) - y‖ < 1/50` in `ℝ³` for every `y`, and `h(eᵢ) = eᵢ` for `i = 0, 1, 2`,
is the identity.  Near `u = id`, the zeros of the Cauchy–Riemann section (Memoir (4.2), p. 102)
of Theorem 1.12 (p. 9) for `sphere3` and `Q = S²` with all three marked points fixed reduce to
`u = id`. -/
theorem p1_hol_eq_id {h : S2 → S2} (hd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y)
    (hcr : sphere3.dbar jStd h = 0) (hc : ∀ y : S2, ‖(h y : E3) - (y : E3)‖ < p1HolEps)
    (hfix : ∀ i, h (pt i) = pt i) : h = id := by
  obtain ⟨a, b, hab⟩ := p1h_affine_of_bound (p1h_differentiable_chartMap hd hcr hc (hfix 2))
    (p1h_chartMap_bound hd hcr hc (hfix 2))
  have src : ∀ i : Fin 3, i ≠ 2 → pt i ∈ sig.source := fun i hi =>
    (mem_sig_source_iff _).2 fun h' => hi (pt_injective h')
  have hpt : ∀ i : Fin 3, i ≠ 2 → chartMap h (sig (pt i)) = sig (pt i) := by
    intro i hi
    unfold chartMap
    rw [sig.left_inv (src i hi), hfix i]
  have hne : sig (pt 0) ≠ sig (pt 1) := fun h' =>
    absurd (pt_injective (sig.injOn (src 0 (by decide)) (src 1 (by decide)) h')) (by decide)
  have e0 := (hab _).symm.trans (hpt 0 (by decide))
  have e1 := (hab _).symm.trans (hpt 1 (by decide))
  have ha : a = 1 := by
    have : (sig (pt 0) - sig (pt 1)) * a = (sig (pt 0) - sig (pt 1)) * 1 := by
      linear_combination e0 - e1
    exact mul_left_cancel₀ (sub_ne_zero.2 hne) this
  have hb : b = 0 := by subst ha; linear_combination e0
  funext x
  by_cases hx : x = pt 2
  · rw [hx, hfix]; rfl
  · have hxs := (mem_sig_source_iff x).2 hx
    have h' := hab (sig x)
    rw [ha, hb, zero_add, mul_one] at h'
    unfold chartMap at h'
    rw [sig.left_inv hxs] at h'
    exact sig.injOn ((mem_sig_source_iff _).2 (p1h_ne_pt2 hd hcr hc (hfix 2) hx)) hxs h'

/-- **The hypotheses of Lemma A are satisfiable**: the identity is differentiable, holomorphic,
`C⁰`-close to itself and fixes `e₀, e₁, e₂`. -/
theorem p1_hol_eq_id_hyps :
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y) ∧
      sphere3.dbar jStd (id : S2 → S2) = 0 ∧
      (∀ y : S2, ‖((id y : S2) : E3) - (y : E3)‖ < p1HolEps) ∧ ∀ i, (id : S2 → S2) (pt i) = pt i :=
  ⟨fun _ => mdifferentiableAt_id, dbar_ncMU, fun y => by simpa using p1HolEps_pos,
    fun _ => rfl⟩

end GWMemoir
