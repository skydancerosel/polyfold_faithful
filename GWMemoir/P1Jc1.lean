import GWMemoir.NcAnyCompC1
import GWMemoir.AreaPStokes
import GWMemoir.SphereStability
import GWMemoir.NodeQSphere

/-!
# Forms on `S²` of mass zero have primitives

The space `(S², ω)` with `ω = omS2` the area form of the round sphere.

* `p1jc_plane`, `p1jc_plane_form`: the Poincaré lemma with compact supports in `ℝ²` and `ℂ`: a
  smooth function of compact support and integral `0` is the coefficient of `dβ` for a smooth
  `1`-form `β` of compact support.
* `p1jc_stereoD_det`: `dx ∧ dy = ω / (1 - s q₂)²` in the stereographic coordinate `σ_s`.
* `p1jcDens s f`: the coefficient of `f ω` in this coordinate; `P1jcOff s f`: `f` vanishes near the
  pole missed by `σ_s`.
* **`p1jc_prim`**: if `f` vanishes near a pole and `f ω` has mass `0`, then `f ω` is the restriction
  to `S²` of an exact form on `ℝ³` (`AreaPrim`), so Stokes' theorem applies to maps into `S²`.
-/

set_option maxSynthPendingDepth 3

open Set Function MeasureTheory Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace GWMemoir

/-! ## 1. The Poincaré lemma with compact supports in the plane -/

section Plane

/-- The primitive `∫_{-R}^x f(s, y) ds`. -/
def p1jcPrim (R : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ s in (-R)..p.1, f (s, p.2)

lemma p1jc_prim_smooth (R : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (p1jcPrim R f) := by
  have e : p1jcPrim R f = fun p => ∫ s in (0 : ℝ)..1, (p.1 + R) * f (-R + (p.1 + R) * s, p.2) := by
    funext p
    have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun s => f (s, p.2)) (p.1 + R) (-R)
    rw [intervalIntegral.integral_const_mul, p1jcPrim]
    simp only [mul_zero, add_zero, mul_one, smul_eq_mul] at h
    rw [h]
    congr 1
    ring
  rw [e]
  refine NcAny.contDiff_integral01_infty (f := fun (p : ℝ × ℝ) s => (p.1 + R) * f (-R + (p.1 + R) * s, p.2)) ?_
  change ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (q.1.1 + R) * f (-R + (q.1.1 + R) * q.2, q.1.2)
  exact (by fun_prop : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => q.1.1 + R).mul
    (hf.comp (by fun_prop : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ =>
      (-R + (q.1.1 + R) * q.2, q.1.2)))

lemma p1jc_prim_deriv (R : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    fderiv ℝ (p1jcPrim R f) p (1, 0) = f p := by
  have hc : Continuous fun s => f (s, p.2) := hf.continuous.comp (by fun_prop)
  have h1 : HasDerivAt (fun x => p1jcPrim R f (x, p.2)) (f p) p.1 :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h2 : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
  have h3 := ((p1jc_prim_smooth R hf).differentiable (by simp) (p.1, p.2)).hasFDerivAt.comp_hasDerivAt
    p.1 h2
  exact h3.unique h1

/-- `p` lies in the open box `(-R, R)²`. -/
def p1jcBox (R : ℝ) : Set (ℝ × ℝ) := Ioo (-R) R ×ˢ Ioo (-R) R

lemma p1jc_prim_eq_zero {R : ℝ} {f : ℝ × ℝ → ℝ} (hf : Continuous f) (h0 : ∀ p ∉ p1jcBox R, f p = 0)
    (hi : ∀ y, ∫ s in (-R)..R, f (s, y) = 0) {p : ℝ × ℝ} (hp : p ∉ p1jcBox R) :
    p1jcPrim R f p = 0 := by
  have hz : ∀ a b y : ℝ, (∀ s ∈ uIcc a b, (s, y) ∉ p1jcBox R) → ∫ s in a..b, f (s, y) = 0 :=
    fun a b y h => by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => h0 _ (h s hs)]
      simp
  unfold p1jcPrim
  by_cases h2 : p.2 ∈ Ioo (-R) R
  · have h1 : p.1 ∉ Ioo (-R) R := fun h => hp ⟨h, h2⟩
    rcases le_or_gt p.1 (-R) with h | h
    · refine hz _ _ _ fun s hs hb => ?_
      rw [uIcc_of_ge h] at hs
      exact absurd hb.1.1 (not_lt.2 hs.2)
    · have h' : R ≤ p.1 := by
        by_contra hc; exact h1 ⟨h, not_le.1 hc⟩
      have hc : Continuous fun s => f (s, p.2) := hf.comp (by fun_prop)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-R) R)
        (hc.intervalIntegrable R p.1), hi, zero_add]
      refine hz _ _ _ fun s hs hb => ?_
      rw [uIcc_of_le h'] at hs
      exact absurd hb.1.2 (not_lt.2 hs.1)
  · exact hz _ _ _ fun s _ hb => h2 hb.2

/-- **The Poincaré lemma with compact supports in `ℝ²`**: a smooth function `F` with support in
the box `(-R, R)²` and `∬ F = 0` is `∂₁b - ∂₂a` with `a`, `b` smooth and supported in the box. -/
theorem p1jc_plane {R : ℝ} (hR : 0 < R) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (h0 : ∀ p ∉ p1jcBox R, F p = 0) (hi : ∫ y in (-R)..R, ∫ x in (-R)..R, F (x, y) = 0) :
    ∃ a b : ℝ × ℝ → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ (∀ p ∉ p1jcBox R, a p = 0) ∧
      (∀ p ∉ p1jcBox R, b p = 0) ∧
      ∀ p, fderiv ℝ b p (1, 0) - fderiv ℝ a p (0, 1) = F p := by
  have hsw : ContDiff ℝ ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) := contDiff_snd.prodMk contDiff_fst
  -- the profile `ρ`
  let ψ : ContDiffBump (0 : ℝ) := ⟨R / 4, R / 2, by linarith, by linarith⟩
  set ρ : ℝ → ℝ := ψ.normed volume with hρ
  have hρs : ContDiff ℝ ∞ ρ := ψ.contDiff_normed
  have hρ0 : ∀ x ∉ Ioo (-R) R, ρ x = 0 := fun x hx => by
    by_contra h
    have h1 : x ∈ support ρ := h
    rw [hρ, ψ.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at h1
    have h2 : ψ.rOut = R / 2 := rfl
    rw [h2] at h1
    exact hx ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hρ1 : ∫ x in (-R)..R, ρ x = 1 := by
    rw [intervalIntegral.integral_of_le (by linarith), ← ψ.integral_normed (μ := volume)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hρ0 x fun h => hx ⟨h.1, h.2.le⟩
  -- `I(y) = ∫ F(x, y) dx`
  set I : ℝ → ℝ := fun y => p1jcPrim R F (R, y) with hI
  have hIs : ContDiff ℝ ∞ I := (p1jc_prim_smooth R hF).comp (contDiff_const.prodMk contDiff_id)
  have hI0 : ∀ y ∉ Ioo (-R) R, I y = 0 := fun y hy => by
    simp only [hI, p1jcPrim]
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun s _ => h0 _ fun hb => hy hb.2]
    simp
  set G : ℝ × ℝ → ℝ := fun p => F p - ρ p.1 * I p.2 with hG
  have hGs : ContDiff ℝ ∞ G := hF.sub ((hρs.comp contDiff_fst).mul (hIs.comp contDiff_snd))
  have hG0 : ∀ p ∉ p1jcBox R, G p = 0 := fun p hp => by
    simp only [hG, h0 p hp]
    by_cases h : p.1 ∈ Ioo (-R) R
    · rw [hI0 p.2 fun h' => hp ⟨h, h'⟩]; simp
    · rw [hρ0 _ h]; simp
  have hGi : ∀ y, ∫ s in (-R)..R, G (s, y) = 0 := fun y => by
    simp only [hG]
    have i1 : Continuous fun s : ℝ => F (s, y) := hF.continuous.comp (by fun_prop)
    have i2 : Continuous fun s : ℝ => ρ s * I y := hρs.continuous.mul continuous_const
    rw [intervalIntegral.integral_sub (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, hρ1, one_mul]
    simp [hI, p1jcPrim]
  -- `J(y) = ∫_{-R}^y I`
  set K : ℝ × ℝ → ℝ := fun p => ρ p.2 * I p.1 with hK
  have hKs : ContDiff ℝ ∞ K := (hρs.comp contDiff_snd).mul (hIs.comp contDiff_fst)
  have hK0 : ∀ p ∉ p1jcBox R, K p = 0 := fun p hp => by
    simp only [hK]
    by_cases h : p.1 ∈ Ioo (-R) R
    · rw [hρ0 p.2 fun h' => hp ⟨h, h'⟩]; simp
    · rw [hI0 _ h]; simp
  have hKi : ∀ y, ∫ s in (-R)..R, K (s, y) = 0 := fun y => by
    simp only [hK, intervalIntegral.integral_const_mul, hI, p1jcPrim]
    rw [hi, mul_zero]
  have hsb : ∀ p, p.swap ∈ p1jcBox R → p ∈ p1jcBox R := fun p h => ⟨h.2, h.1⟩
  refine ⟨fun p => -p1jcPrim R K p.swap, p1jcPrim R G, ((p1jc_prim_smooth R hKs).comp hsw).neg,
    p1jc_prim_smooth R hGs, fun p hp => ?_, fun p hp =>
    p1jc_prim_eq_zero hGs.continuous hG0 hGi hp, fun p => ?_⟩
  · change -p1jcPrim R K p.swap = 0
    rw [p1jc_prim_eq_zero hKs.continuous hK0 hKi fun h => hp (hsb p h), neg_zero]
  · rw [p1jc_prim_deriv R hGs]
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => -p1jcPrim R K p.swap)
        (-((fderiv ℝ (p1jcPrim R K) p.swap).comp
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)))) p :=
      (((p1jc_prim_smooth R hKs).differentiable (by simp) p.swap).hasFDerivAt.comp p
        (hasFDerivAt_snd.prodMk hasFDerivAt_fst)).neg
    rw [h1.fderiv]
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      p1jc_prim_deriv R hKs, sub_neg_eq_add]
    simp [hG, hK]

/-- **The same on `ℂ`**: a smooth function `d` with compact support and `∫ d = 0` is the
coefficient of `dβ` for a smooth `1`-form `β` with compact support. -/
theorem p1jc_plane_form {d : ℂ → ℝ} (hd : ContDiff ℝ ∞ d) (hc : HasCompactSupport d)
    (hi : ∫ z, d z = 0) : ∃ β : ℂ → ℂ →L[ℝ] ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
      ∀ z v w, fderiv ℝ β z v w - fderiv ℝ β z w v = d z * (v.re * w.im - v.im * w.re) := by
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall 0
  set R : ℝ := max r 0 + 1 with hRd
  have hR : 0 < R := by positivity
  have hbox : ∀ z : ℂ, (z.re, z.im) ∉ p1jcBox R → d z = 0 := fun z hz => by
    by_contra h
    have h1 : ‖z‖ ≤ r := mem_closedBall_zero_iff.1 (hr (subset_tsupport _ h))
    have h2 : r < R := (le_max_left r 0).trans_lt (lt_add_one _)
    have h3 := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt (h1.trans_lt h2))
    have h4 := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt (h1.trans_lt h2))
    exact hz ⟨h3, h4⟩
  set F : ℝ × ℝ → ℝ := fun p => d (Complex.equivRealProdCLM.symm p) with hF
  have hFs : ContDiff ℝ ∞ F := hd.comp Complex.equivRealProdCLM.symm.contDiff
  have hF0 : ∀ p ∉ p1jcBox R, F p = 0 := fun p hp => hbox _ (by simpa using hp)
  have hFc : HasCompactSupport F := hc.comp_homeomorph Complex.equivRealProdCLM.symm.toHomeomorph
  have hFi : ∫ y in (-R)..R, ∫ x in (-R)..R, F (x, y) = 0 := by
    have h1 : ∫ p, F p = 0 := by
      rw [← hi, ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
        Complex.measurableEquivRealProd.symm.measurableEmbedding]
      rfl
    have h2 : Integrable F := hFs.continuous.integrable_of_hasCompactSupport hFc
    rw [← h1]
    change _ = ∫ p, F p ∂(volume.prod volume)
    rw [integral_prod_symm F h2, intervalIntegral.integral_of_le (by linarith)]
    have h3 : ∀ y, ∫ x in (-R)..R, F (x, y) = ∫ x, F (x, y) := fun y => by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        hF0 _ fun h => hx ⟨h.1.1, h.1.2.le⟩
    simp only [h3]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    simp [fun x => hF0 (x, y) fun h => hy ⟨h.2.1, h.2.2.le⟩]
  obtain ⟨a, b, ha, hb, ha0, hb0, hab⟩ := p1jc_plane hR hFs hF0 hFi
  set e := Complex.equivRealProdCLM with he
  set β : ℂ → ℂ →L[ℝ] ℝ := fun z => a (e z) • Complex.reCLM + b (e z) • Complex.imCLM with hβ
  have hae : ContDiff ℝ ∞ fun z => a (e z) := ha.comp e.contDiff
  have hbe : ContDiff ℝ ∞ fun z => b (e z) := hb.comp e.contDiff
  refine ⟨β, (hae.smul contDiff_const).add (hbe.smul contDiff_const), ?_, fun z v w => ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (2 * R))
      fun z hz => ?_
    have h1 : e z ∈ p1jcBox R := by
      by_contra h
      exact hz (by simp [hβ, ha0 _ h, hb0 _ h])
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    have h2 : |z.re| < R := abs_lt.2 h1.1
    have h3 : |z.im| < R := abs_lt.2 h1.2
    linarith
  · have h1 : HasFDerivAt β (((fderiv ℝ a (e z)).comp (e : ℂ →L[ℝ] ℝ × ℝ)).smulRight Complex.reCLM +
        ((fderiv ℝ b (e z)).comp (e : ℂ →L[ℝ] ℝ × ℝ)).smulRight Complex.imCLM) z :=
      (((ha.differentiable (by simp) _).hasFDerivAt.comp z e.hasFDerivAt).smul_const _).add
        (((hb.differentiable (by simp) _).hasFDerivAt.comp z e.hasFDerivAt).smul_const _)
    have hv : ∀ v : ℂ, e v = v.re • ((1 : ℝ), (0 : ℝ)) + v.im • ((0 : ℝ), (1 : ℝ)) := fun v => by
      ext <;> simp [he]
    have h2 : d z = fderiv ℝ b (e z) (1, 0) - fderiv ℝ a (e z) (0, 1) := by
      rw [hab]; exact congrArg d (e.symm_apply_apply z).symm
    rw [h1.fderiv, h2]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hv, map_add, map_smul,
      smul_eq_mul, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    ring

end Plane
/-! ## 2. Forms on `S²` supported off a pole -/

section Sphere

/-- `a × b = ω_q(a, b) q` for `a, b ⊥ q`, `|q| = 1`, in coordinates. -/
lemma p1jc_cross_coord {q a b : E3} (hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1)
    (ha : q 0 * a 0 + q 1 * a 1 + q 2 * a 2 = 0) (hb : q 0 * b 0 + q 1 * b 1 + q 2 * b 2 = 0) :
    a 1 * b 2 - a 2 * b 1 = inner ℝ (crossL q a) b * q 0 ∧
    a 2 * b 0 - a 0 * b 2 = inner ℝ (crossL q a) b * q 1 ∧
    a 0 * b 1 - a 1 * b 0 = inner ℝ (crossL q a) b * q 2 := by
  have hw : inner ℝ (crossL q a) b = q 0 * (a 1 * b 2 - a 2 * b 1) + q 1 * (a 2 * b 0 - a 0 * b 2) +
      q 2 * (a 0 * b 1 - a 1 * b 0) := by
    rw [inner_E3]
    simp only [crossL_apply, cross_apply]
    simp
    ring
  rw [hw]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -(a 1 * b 2 - a 2 * b 1) * hq + (q 2 * a 1 - q 1 * a 2) * hb +
      (q 1 * b 2 - q 2 * b 1) * ha
  · linear_combination -(a 2 * b 0 - a 0 * b 2) * hq + (q 0 * a 2 - q 2 * a 0) * hb +
      (q 2 * b 0 - q 0 * b 2) * ha
  · linear_combination -(a 0 * b 1 - a 1 * b 0) * hq + (q 1 * a 0 - q 0 * a 1) * hb +
      (q 0 * b 1 - q 1 * b 0) * ha

lemma p1jc_incD_coord (q : S2) (v : E2) :
    (q : E3) 0 * incD q v 0 + (q : E3) 1 * incD q v 1 + (q : E3) 2 * incD q v 2 = 0 := by
  rw [← inner_E3]; exact inner_incD q v

/-- **The area form in the stereographic coordinate**:
`dx ∧ dy (Dσ_s a, Dσ_s b) = ω(a, b) / (1 - s q₂)²`. -/
lemma p1jc_stereoD_det (s : ℝ) (hs : s ^ 2 = 1) {q a b : E3}
    (hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1)
    (ha : q 0 * a 0 + q 1 * a 1 + q 2 * a 2 = 0) (hb : q 0 * b 0 + q 1 * b 1 + q 2 * b 2 = 0)
    (hd : 1 - s * q 2 ≠ 0) :
    (stereoD s q a).re * (stereoD s q b).im - (stereoD s q a).im * (stereoD s q b).re =
      inner ℝ (crossL q a) b * ((1 - s * q 2)⁻¹) ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := p1jc_cross_coord hq ha hb
  have he : (1 - s * q 2) * (1 - s * q 2)⁻¹ = 1 := mul_inv_cancel₀ hd
  set w := inner ℝ (crossL q a) b
  have hre : ∀ a : E3, (stereoD s q a).re = a 0 * (1 - s * q 2)⁻¹ +
      q 0 * (s * a 2) * ((1 - s * q 2)⁻¹) ^ 2 := fun a => by
    simp only [stereoD, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im,
      div_eq_mul_inv, ← inv_pow]
    ring
  have him : ∀ a : E3, (stereoD s q a).im = -s * (a 1 * (1 - s * q 2)⁻¹ +
      q 1 * (s * a 2) * ((1 - s * q 2)⁻¹) ^ 2) := fun a => by
    simp only [stereoD, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im,
      Complex.add_im, div_eq_mul_inv, ← inv_pow]
    ring
  rw [hre, hre, him, him]
  generalize (1 - s * q 2)⁻¹ = e at he ⊢
  linear_combination (-s * e ^ 2) * h2 + (s ^ 2 * e ^ 3 * q 0) * h0 + (s ^ 2 * e ^ 3 * q 1) * h1 +
    (s ^ 2 * e ^ 3 * w) * hq + (e ^ 2 * w * s * q 2 + e ^ 2 * w) * he + e ^ 3 * w * hs

/-- `|σ_s(q)|² (1 - s q₂) = 1 + s q₂`. -/
lemma p1jc_normSq_stereoC (s : ℝ) (hs : s ^ 2 = 1) {q : E3} (hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1)
    (hd : 1 - s * q 2 ≠ 0) : ‖stereoC s q‖ ^ 2 * (1 - s * q 2) = 1 + s * q 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, stereoC_re, stereoC_im]
  field_simp
  linear_combination hq + (q 1 ^ 2 + q 2 ^ 2) * hs

lemma p1jc_sphere_coord (q : S2) : (q : E3) 0 ^ 2 + (q : E3) 1 ^ 2 + (q : E3) 2 ^ 2 = 1 := by
  have h := norm_eq_of_mem_sphere q
  have h2 := inner_E3 (q : E3) (q : E3)
  rw [real_inner_self_eq_norm_sq, h] at h2
  linarith

/-- The mass density of `f ω` in the stereographic coordinate `z = σ_s`. -/
def p1jcDens (s : ℝ) (hs : s ^ 2 = 1) (f : S2 → ℝ) (z : ℂ) : ℝ :=
  f ((holChart s hs).symm z) * (1 - s * (((holChart s hs).symm z : S2) : E3) 2) ^ 2

/-- `f` vanishes near the pole `s e₂` missed by `σ_s`. -/
def P1jcOff (s : ℝ) (f : S2 → ℝ) : Prop := ∃ c < 1, ∀ q : S2, c ≤ s * (q : E3) 2 → f q = 0

lemma p1jc_dens_smooth (s : ℝ) (hs : s ^ 2 = 1) {f : S2 → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f) : ContDiff ℝ ∞ (p1jcDens s hs f) := by
  have h1 : ContDiff ℝ ∞ fun z => f ((holChart s hs).symm z) :=
    (hf.comp (contMDiff_holChart_symm s hs)).contDiff
  have h2 : ContDiff ℝ ∞ fun z => (((holChart s hs).symm z : S2) : E3) 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.comp (contDiff_stereoCInv s)
  exact h1.mul ((contDiff_const.sub (contDiff_const.mul h2)).pow 2)

lemma p1jc_dens_compact (s : ℝ) (hs : s ^ 2 = 1) {f : S2 → ℝ} (h0 : P1jcOff s f) :
    HasCompactSupport (p1jcDens s hs f) := by
  obtain ⟨c, hc, h0⟩ := h0
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) (2 / (1 - c) + 1)) fun z hz => ?_
  set q := (holChart s hs).symm z with hq
  have ht : s * (q : E3) 2 < c := by
    by_contra h
    exact hz (by simp [p1jcDens, ← hq, h0 q (not_lt.1 h)])
  have hd : 0 < 1 - s * (q : E3) 2 := by linarith
  have h1 := p1jc_normSq_stereoC s hs (p1jc_sphere_coord q) hd.ne'
  have h2 : stereoC s (q : E3) = z := stereoC_stereoCInv s hs z
  rw [h2] at h1
  have h3 : ‖z‖ ^ 2 * (1 - c) ≤ 2 := by
    have : ‖z‖ ^ 2 * (1 - c) ≤ ‖z‖ ^ 2 * (1 - s * (q : E3) 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    linarith
  have h4 : ‖z‖ ^ 2 ≤ 2 / (1 - c) := (le_div_iff₀ (by linarith)).2 h3
  rw [mem_closedBall_zero_iff]
  nlinarith [sq_nonneg (‖z‖ - 1)]

/-- `σ_s` is smooth on `ℝ³` off the plane `s x₂ = 1`. -/
lemma p1jc_contDiffAt_stereoC (s : ℝ) {x : E3} (hd : 1 - s * x 2 ≠ 0) :
    ContDiffAt ℝ ∞ (stereoC s) x := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : E3 => x i := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff
  unfold stereoC
  have hinv : ContDiffAt ℝ ∞ (fun x : E3 => (1 - s * x 2)⁻¹) x :=
    (contDiffAt_const.sub (contDiffAt_const.mul (hp 2).contDiffAt)).inv hd
  have hN : ContDiff ℝ ∞ fun x : E3 => ((x 0 : ℂ) - s * Complex.I * (x 1 : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp (hp 0)).sub
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hp 1)))
  exact hN.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hinv)

/-- **A primitive on `ℝ³`**: if `f` vanishes near the pole `s e₂` and `f ω` has mass `0`, then
`f ω` is the restriction to `S²` of an exact form `dλ` on `ℝ³`. -/
theorem p1jc_prim (s : ℝ) (hs : s ^ 2 = 1) {f : S2 → ℝ} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f)
    (h0 : P1jcOff s f) (hi : ∫ z, p1jcDens s hs f z = 0) :
    ∃ A : AreaPrim E3, ∀ (q : S2) (v w : E2),
      A.om q (incD q v) (incD q w) = f q * inner ℝ (crossL (q : E3) (incD q v)) (incD q w) := by
  obtain ⟨β, hβ, hβc, hdβ⟩ := p1jc_plane_form (p1jc_dens_smooth s hs hf)
    (p1jc_dens_compact s hs h0) hi
  obtain ⟨r, hr⟩ := hβc.isCompact.isBounded.subset_closedBall 0
  set c : ℝ := r ^ 2 / (r ^ 2 + 1) with hc
  have hr1 : 0 < r ^ 2 + 1 := by positivity
  have hc1 : c < 1 := (div_lt_one hr1).2 (by linarith)
  set χ : E3 → ℝ := fun x => Real.smoothTransition (((c + 1) / 2 - s * x 2) / ((1 - c) / 2)) with hχ
  have hx2 : ContDiff ℝ ∞ fun x : E3 => s * x 2 :=
    contDiff_const.mul (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub hx2).div_const _)
  have hχ1 : ∀ x : E3, s * x 2 < c → χ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have hχ0 : ∀ x : E3, (c + 1) / 2 < s * x 2 → χ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))
  set μ : E3 → E3 →L[ℝ] ℝ := fun x => (β (stereoC s x)).comp (fderiv ℝ (stereoC s) x) with hμ
  set lam : E3 → E3 →L[ℝ] ℝ := fun x => χ x • μ x with hlam
  have hμs : ∀ x : E3, 1 - s * x 2 ≠ 0 → ContDiffAt ℝ ∞ μ x := fun x hx =>
    (hβ.contDiffAt.comp x (p1jc_contDiffAt_stereoC s hx)).clm_comp
      ((p1jc_contDiffAt_stereoC s hx).fderiv_right (m := ∞) (by simp))
  have hzero : ∀ x : E3, (c + 1) / 2 < s * x 2 → lam =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const hx2.continuous).mem_nhds hx] with y hy
    simp [hlam, hχ0 y hy]
  have hls : ContDiff ℝ ∞ lam := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : s * x 2 < 1
    · exact hχs.contDiffAt.smul (hμs x (by linarith))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero x (by linarith [not_lt.1 hx]))
  have hlc : Continuous (fderiv ℝ lam) := hls.continuous_fderiv (by simp)
  refine ⟨⟨fun p => fderiv ℝ lam p - (fderiv ℝ lam p).flip, lam, fderiv ℝ lam,
    fun p => (hls.differentiable (by simp) p).hasFDerivAt, hlc,
    hlc.sub ((ContinuousLinearMap.flipₗᵢ ℝ E3 E3 ℝ).continuous.comp hlc), fun p a b => rfl⟩,
    fun q v w => ?_⟩
  change fderiv ℝ lam (q : E3) (incD q v) (incD q w) - fderiv ℝ lam (q : E3) (incD q w) (incD q v) = _
  set a := incD q v
  set b := incD q w
  by_cases hq : s * (q : E3) 2 < c
  · have hd : 1 - s * (q : E3) 2 ≠ 0 := by linarith
    have hev : lam =ᶠ[𝓝 (q : E3)] μ := by
      filter_upwards [(isOpen_lt hx2.continuous continuous_const).mem_nhds hq] with y hy
      simp [hlam, hχ1 y hy]
    have hσ := p1jc_contDiffAt_stereoC s hd
    have h1 : HasFDerivAt (stereoC s) (fderiv ℝ (stereoC s) (q : E3)) (q : E3) :=
      (hσ.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fderiv ℝ (stereoC s)) (fderiv ℝ (fderiv ℝ (stereoC s)) (q : E3))
        (q : E3) :=
      ((hσ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun x => β (stereoC s x))
        ((fderiv ℝ β (stereoC s (q : E3))).comp (fderiv ℝ (stereoC s) (q : E3))) (q : E3) :=
      (hβ.differentiable (by simp) _).hasFDerivAt.comp _ h1
    have hsym : ∀ v w, fderiv ℝ (fderiv ℝ (stereoC s)) (q : E3) v w =
        fderiv ℝ (fderiv ℝ (stereoC s)) (q : E3) w v := fun v w =>
      (hσ.isSymmSndFDerivAt (by
        simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)).eq v w
    rw [hev.fderiv_eq, (h3.clm_comp h2).fderiv]
    have hz : (holChart s hs).symm (stereoC s (q : E3)) = q :=
      (holChart s hs).left_inv (show q ∈ (holChart s hs).source from fun h => hd (by
        rw [sub_eq_zero]; exact h.symm))
    have hform := hdβ (stereoC s (q : E3)) (fderiv ℝ (stereoC s) (q : E3) a)
      (fderiv ℝ (stereoC s) (q : E3) b)
    have hda : ∀ u, fderiv ℝ (stereoC s) (q : E3) u = stereoD s q u := fun u =>
      (fderiv_stereoC s q u hd).2
    have hdet := p1jc_stereoD_det s hs (p1jc_sphere_coord q) (p1jc_incD_coord q v)
      (p1jc_incD_coord q w) hd
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply] at hform ⊢
    rw [hsym b a]
    have e1 : ∀ x y z : ℝ, x + y - (x + z) = y - z := fun x y z => by ring
    rw [e1, hform, hda, hda, hdet, p1jcDens, hz]
    have he : (1 - s * (q : E3) 2) * (1 - s * (q : E3) 2)⁻¹ = 1 := mul_inv_cancel₀ hd
    generalize inner ℝ (crossL (q : E3) a) b = W
    generalize (1 - s * (q : E3) 2)⁻¹ = e at he ⊢
    linear_combination f q * W * ((1 - s * (q : E3) 2) * e + 1) * he
  · have hq' := not_lt.1 hq
    -- here the form and its primitive vanish near `q`
    have hzz : (lam =ᶠ[𝓝 (q : E3)] fun _ => 0) ∧ f q = 0 := by
      by_cases hp : s * (q : E3) 2 < 1
      · have hd : 0 < 1 - s * (q : E3) 2 := by linarith
        have hn := p1jc_normSq_stereoC s hs (p1jc_sphere_coord q) hd.ne'
        have hbig : r ^ 2 < ‖stereoC s (q : E3)‖ ^ 2 := by
          have h1 : r ^ 2 ≤ s * (q : E3) 2 * (r ^ 2 + 1) := (div_le_iff₀ hr1).1 hq'
          by_contra hh
          nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hh) hd.le]
        have hnot : stereoC s (q : E3) ∉ tsupport β := fun h => by
          have h1 := mem_closedBall_zero_iff.1 (hr h)
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          linarith
        have hβ0 : β =ᶠ[𝓝 (stereoC s (q : E3))] fun _ => 0 :=
          notMem_tsupport_iff_eventuallyEq.1 hnot
        constructor
        · filter_upwards [(p1jc_contDiffAt_stereoC s hd.ne').continuousAt.eventually hβ0] with y hy
          simp only [hlam, hμ]
          rw [hy]; simp
        · have h1 := hdβ (stereoC s (q : E3)) 1 Complex.I
          rw [hβ0.fderiv_eq] at h1
          have hz : (holChart s hs).symm (stereoC s (q : E3)) = q :=
            (holChart s hs).left_inv (show q ∈ (holChart s hs).source from fun h => hd.ne' (by
              rw [sub_eq_zero]; exact h.symm))
          simp [p1jcDens, hz] at h1
          exact h1.resolve_right hd.ne'
      · obtain ⟨c', hc', h0'⟩ := h0
        exact ⟨hzero _ (by linarith [not_lt.1 hp]), h0' q (hc'.le.trans (not_lt.1 hp))⟩
    rw [hzz.1.fderiv_eq, hzz.2]
    simp

end Sphere
end GWMemoir
