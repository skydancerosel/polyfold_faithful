import SFT.Examples.PantsIntegral
import SFT.Invariance.EndLimit

/-!
# The area of affine solutions on the pair of pants

Let `X` be a solution of the Cauchy–Riemann equation on `ℂ ∖ {0, 1}` with values in the eigendirections of a hyperbolic matrix, with the affine monodromy of `PantsPlane.lean`, written as
the base map plus a decaying section `ξ`. The integral of `ω(dX, dX)` is computed with Stokes' theorem, as the areas of curves with periodic ends in Fish–Hofer, *Lectures on Polyfolds and
Symplectic Field Theory* (arXiv 1808.07147), §3.1.

* `IsSol μ r s ξ`: the section `ξ` solves the inhomogeneous equation with the base map for `v = (r, s)`.
* **`IsSol.energy`**: the area is `-(e^μ - 1)/(e^μ + 1) · r s`.
* **`IsSol.dichotomy`**: either `r s < 0`, or `r = s = 0` and `ξ = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Pants

open EndSystem EndSystem.EndBundle

instance : Nonempty dom.S := ⟨inft⟩

/-- The sphere as a connected surface. -/
abbrev Xs : NodalSurface 0 := dom.conn

/-! ## 1. More bounds at the punctures -/

theorem polBd_prod {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℂ → F} {g : ℂ → G} (hf : PolBd f) (hg : PolBd g) :
    PolBd fun w => (f w, g w) := by
  obtain ⟨γ, C, a1, a2, a3⟩ := hf
  obtain ⟨γ', C', b1, b2, b3⟩ := hg
  refine ⟨min γ γ', C + C', lt_min a1 b1, add_nonneg a2 b2, ?_⟩
  have h3 : ∀ᶠ w : ℂ in 𝓝[≠] 0, ‖w‖ < 1 := nhdsWithin_le_nhds (Filter.mem_of_superset (ball_mem_nhds (0 : ℂ) one_pos) fun w hw => by simpa using hw)
  filter_upwards [a3, b3, h3, self_mem_nhdsWithin] with w p q hw hw0
  have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h4 : HasFDerivAt (fun w => (f w, g w)) _ w := (p.1.differentiableAt one_ne_zero).hasFDerivAt.prodMk (q.1.differentiableAt one_ne_zero).hasFDerivAt
  have m1 : ‖w‖ ^ γ ≤ ‖w‖ ^ min γ γ' := Real.rpow_le_rpow_of_exponent_ge hwp hw.le (min_le_left _ _)
  have m2 : ‖w‖ ^ γ' ≤ ‖w‖ ^ min γ γ' := Real.rpow_le_rpow_of_exponent_ge hwp hw.le (min_le_right _ _)
  have m0 : 0 ≤ ‖w‖ ^ min γ γ' := Real.rpow_nonneg hwp.le _
  rw [h4.fderiv]
  refine ⟨p.1.prodMk q.1, max_le (p.2.1.trans ?_) (q.2.1.trans ?_), max_le (p.2.2.trans (by linarith)) (q.2.2.trans (by linarith))⟩
  · nlinarith [mul_le_mul_of_nonneg_left m1 a2, mul_nonneg b2 m0]
  · nlinarith [mul_le_mul_of_nonneg_left m2 b2, mul_nonneg a2 m0]

lemma polBd_conj {f : ℂ → ℂ} (hf : PolBd f) : PolBd fun w => (starRingEnd ℂ) (f w) := by
  obtain ⟨γ, C, a1, a2, a3⟩ := hf
  refine ⟨γ, C, a1, a2, a3.mono fun w p => ?_⟩
  have h4 : HasFDerivAt (fun w => (starRingEnd ℂ) (f w)) _ w := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp w (p.1.differentiableAt one_ne_zero).hasFDerivAt
  have e : ∀ v, ‖fderiv ℝ (fun w => (starRingEnd ℂ) (f w)) w v‖ = ‖fderiv ℝ f w v‖ := fun v => by
    rw [h4.fderiv]; exact Complex.norm_conj _
  exact ⟨Complex.conjCLE.contDiff.contDiffAt.comp w p.1, by rw [e]; exact p.2.1, by rw [e]; exact p.2.2⟩

lemma unitC_mul (z w : ℂ) : unitC (z * w) = unitC z * unitC w := by
  simp only [unitC, norm_mul, mul_inv]; push_cast; ring

lemma unitC_inv {w : ℂ} (h : w ≠ 0) : unitC w⁻¹ = (starRingEnd ℂ) (unitC w) := by
  have h1 := unitC_mul w w⁻¹
  rw [mul_inv_cancel₀ h, show unitC 1 = 1 by simp [unitC]] at h1
  have h2 : unitC w * (starRingEnd ℂ) (unitC w) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitC h]; simp
  have h3 : unitC w ≠ 0 := fun h3 => by rw [h3, zero_mul] at h1; exact one_ne_zero h1
  exact mul_left_cancel₀ h3 (h1.symm.trans h2.symm)

/-- Decaying functions tend to `0`. -/
lemma tendsto_punct {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : ℂ → V} {δ : ℝ} (hδ : 0 < δ) (h : P1WiEnd 3 δ fun p => f (expPolar p)) : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
  have h1 := tendsto_of_end (by norm_num) hδ h
  have h2 : Tendsto SFT.cyl (𝓝[≠] 0) (comap Prod.fst atTop) := by
    refine tendsto_comap_iff.2 ?_
    have h3 : Tendsto (fun w : ℂ => Real.log ‖w‖) (𝓝[≠] 0) atBot := Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
    have h4 := (tendsto_neg_atBot_atTop.comp h3).atTop_div_const (show 0 < 2 * Real.pi by positivity)
    refine h4.congr fun w => ?_
    simp [SFT.cyl, Complex.log_re]
  refine (h1.comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp only [comp_apply]
  rw [expPolar_cyl hw]

/-- The chain rule in a holomorphic coordinate. -/
lemma areaMD_comp_chart {m : ℕ} {X : NodalSurface m} {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : X.S → V} {G : ℂ → V} {y : X.S}
    (hy : y ∈ κ.source) (hG : DifferentiableAt ℝ G (κ y)) (e : g =ᶠ[𝓝 y] G ∘ κ) (v : E2) : X.areaMD g y v = fderiv ℝ G (κ y) (X.areaMD κ y v) := by
  have e3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) g y = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) G (κ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) κ y) := by
    rw [e.mfderiv_eq]
    exact mfderiv_comp y hG.mdifferentiableAt ((hκ.smooth y hy).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at e3
  exact congrArg (fun L : E2 →L[ℝ] V => L v) e3

/-! ## 2. The first primitive -/

/-- The target of the map `(ξ, z/|z|, (z - 1)/|z - 1|)`. -/
abbrev V3 : Type := ℂ × ℂ × ℂ

/-- The `1`-form `½(p dq - q dp) - μ p q dt`, `2π dt` the sum of the two angular forms. -/
def lam3 (μ : ℝ) (x : V3) : V3 →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (jj x.1 ∘L ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)) - (μ / (2 * Real.pi) * (x.1.re * x.1.im)) •
    (jj x.2.1 ∘L ContinuousLinearMap.fst ℝ ℂ ℂ ∘L ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ) + jj x.2.2 ∘L ContinuousLinearMap.snd ℝ ℂ ℂ ∘L ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))

lemma lam3_apply (μ : ℝ) (x w : V3) : lam3 μ x w = 1 / 2 * (x.1.re * w.1.im - x.1.im * w.1.re) - μ / (2 * Real.pi) * (x.1.re * x.1.im) *
    (x.2.1.re * w.2.1.im - x.2.1.im * w.2.1.re + (x.2.2.re * w.2.2.im - x.2.2.im * w.2.2.re)) := by
  simp only [← jj_apply]; rfl

lemma contDiff_lam3 (μ : ℝ) : ContDiff ℝ ∞ (lam3 μ) := by
  have h1 : ContDiff ℝ ∞ fun x : V3 => jj x.1 := jj.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun x : V3 => jj x.2.1 := jj.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ fun x : V3 => jj x.2.2 := jj.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have h4 : ContDiff ℝ ∞ fun x : V3 => x.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have h5 : ContDiff ℝ ∞ fun x : V3 => x.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have c1 : ContDiff ℝ ∞ fun _ : V3 => ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ) := contDiff_const
  have c2 : ContDiff ℝ ∞ fun _ : V3 => ContinuousLinearMap.fst ℝ ℂ ℂ ∘L ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ) := contDiff_const
  have c3 : ContDiff ℝ ∞ fun _ : V3 => ContinuousLinearMap.snd ℝ ℂ ℂ ∘L ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ) := contDiff_const
  have k1 : ContDiff ℝ ∞ fun x : V3 => (1 / 2 : ℝ) • (jj x.1 ∘L ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)) := (h1.clm_comp c1).const_smul _
  have k2 : ContDiff ℝ ∞ fun x : V3 => μ / (2 * Real.pi) * (x.1.re * x.1.im) := contDiff_const.mul (h4.mul h5)
  exact k1.sub (k2.smul ((h2.clm_comp c2).add (h3.clm_comp c3)))

/-- The primitive. -/
def prim3 (μ : ℝ) : AreaPrim V3 := ofContDiff (lam3 μ) (contDiff_lam3 μ)

lemma fderiv_lam3 (μ : ℝ) (x a w : V3) : fderiv ℝ (lam3 μ) x a w = 1 / 2 * (a.1.re * w.1.im - a.1.im * w.1.re) - μ / (2 * Real.pi) * ((a.1.re * x.1.im + x.1.re * a.1.im) *
    (x.2.1.re * w.2.1.im - x.2.1.im * w.2.1.re + (x.2.2.re * w.2.2.im - x.2.2.im * w.2.2.re)) + (x.1.re * x.1.im) *
    (a.2.1.re * w.2.1.im - a.2.1.im * w.2.1.re + (a.2.2.re * w.2.2.im - a.2.2.im * w.2.2.re))) := by
  have h0 : fderiv ℝ (lam3 μ) x a w = fderiv ℝ (fun x => lam3 μ x w) x a := by
    rw [(((contDiff_lam3 μ).differentiable (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv]; simp
  rw [h0, show (fun x => lam3 μ x w) = _ from funext fun x => lam3_apply μ x w]
  have r1 : HasFDerivAt (fun x : V3 => x.1.re) (Complex.reCLM ∘L ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)) x := (Complex.reCLM ∘L ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)).hasFDerivAt
  have i1 : HasFDerivAt (fun x : V3 => x.1.im) (Complex.imCLM ∘L ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)) x := (Complex.imCLM ∘L ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)).hasFDerivAt
  have r2 : HasFDerivAt (fun x : V3 => x.2.1.re) (Complex.reCLM ∘L ContinuousLinearMap.fst ℝ ℂ ℂ ∘L ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)) x := (Complex.reCLM ∘L ContinuousLinearMap.fst ℝ ℂ ℂ ∘L ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)).hasFDerivAt
  have i2 : HasFDerivAt (fun x : V3 => x.2.1.im) (Complex.imCLM ∘L ContinuousLinearMap.fst ℝ ℂ ℂ ∘L ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)) x := (Complex.imCLM ∘L ContinuousLinearMap.fst ℝ ℂ ℂ ∘L ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)).hasFDerivAt
  have r3 : HasFDerivAt (fun x : V3 => x.2.2.re) (Complex.reCLM ∘L ContinuousLinearMap.snd ℝ ℂ ℂ ∘L ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)) x := (Complex.reCLM ∘L ContinuousLinearMap.snd ℝ ℂ ℂ ∘L ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)).hasFDerivAt
  have i3 : HasFDerivAt (fun x : V3 => x.2.2.im) (Complex.imCLM ∘L ContinuousLinearMap.snd ℝ ℂ ℂ ∘L ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)) x := (Complex.imCLM ∘L ContinuousLinearMap.snd ℝ ℂ ℂ ∘L ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)).hasFDerivAt
  have h := (((r1.mul_const w.1.im).sub (i1.mul_const w.1.re)).const_mul (1 / 2 : ℝ)).sub (((r1.mul i1).const_mul (μ / (2 * Real.pi))).mul
    (((r2.mul_const w.2.1.im).sub (i2.mul_const w.2.1.re)).add ((r3.mul_const w.2.2.im).sub (i3.mul_const w.2.2.re))))
  have h' : HasFDerivAt (fun x : V3 => 1 / 2 * (x.1.re * w.1.im - x.1.im * w.1.re) - μ / (2 * Real.pi) * (x.1.re * x.1.im) *
    (x.2.1.re * w.2.1.im - x.2.1.im * w.2.1.re + (x.2.2.re * w.2.2.im - x.2.2.im * w.2.2.re))) _ x := h
  rw [h'.fderiv]
  simp
  ring

/-- `(dp + μ p dt + r · ff μ)(z)`. -/
def al (μ r : ℝ) (p : ℂ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ := fderiv ℝ p z + (μ * p z) • dt z + r • ff μ z

/-- **The derivative of the first primitive** is `(dp + μ p dt) ∧ (dq - μ q dt)`. -/
lemma om3 (μ : ℝ) {h : ℂ → ℂ} {z : ℂ} (hh : DifferentiableAt ℝ h z) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    (prim3 μ).om (h z, unitC z, unitC (z - 1)) (fderiv ℝ (fun z => ((h z, unitC z, unitC (z - 1)) : V3)) z 1) (fderiv ℝ (fun z => ((h z, unitC z, unitC (z - 1)) : V3)) z Complex.I) =
      wd (al μ 0 (fun z => (h z).re) z) (al (-μ) 0 (fun z => (h z).im) z) := by
  have k1 : z - 1 ≠ 0 := sub_ne_zero.2 h1
  have d1 : HasFDerivAt unitC (fderiv ℝ unitC z) z := ((contDiffAt_unitC h0).differentiableAt (by simp)).hasFDerivAt
  have d2 : HasFDerivAt (fun z => unitC (z - 1)) (fderiv ℝ unitC (z - 1)) z := by
    have := HasFDerivAt.comp z (f := fun z : ℂ => z - 1) ((contDiffAt_unitC k1).differentiableAt (by simp)).hasFDerivAt ((hasFDerivAt_id z).sub_const 1)
    simpa using! this
  have d3 : HasFDerivAt (fun z => ((h z, unitC z, unitC (z - 1)) : V3)) _ z := hh.hasFDerivAt.prodMk (d1.prodMk d2)
  have e1 : ∀ v, fderiv ℝ (fun z => ((h z, unitC z, unitC (z - 1)) : V3)) z v = (fderiv ℝ h z v, Complex.I * unitC z * ((z⁻¹ * v).im : ℝ), Complex.I * unitC (z - 1) * (((z - 1)⁻¹ * v).im : ℝ)) := fun v => by
    rw [d3.fderiv, ← fderiv_unitC h0, ← fderiv_unitC k1]; rfl
  have r1 : ∀ v, fderiv ℝ (fun z => (h z).re) z v = (fderiv ℝ h z v).re := fun v => by
    have : HasFDerivAt (fun z => (h z).re) _ z := Complex.reCLM.hasFDerivAt.comp z hh.hasFDerivAt
    rw [this.fderiv]; rfl
  have r2 : ∀ v, fderiv ℝ (fun z => (h z).im) z v = (fderiv ℝ h z v).im := fun v => by
    have : HasFDerivAt (fun z => (h z).im) _ z := Complex.imCLM.hasFDerivAt.comp z hh.hasFDerivAt
    rw [this.fderiv]; rfl
  have t : ∀ v, dt z v = ((z⁻¹ * v).im + ((z - 1)⁻¹ * v).im) / (2 * Real.pi) := fun v => by
    rw [dt_apply, gz, ← Complex.add_im, ← add_mul, div_mul_eq_mul_div]
    rw [show ((2 : ℂ) * Real.pi) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
  have n1 : (unitC z).re ^ 2 + (unitC z).im ^ 2 = 1 := by
    have := norm_unitC h0
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
    linarith
  have n2 : (unitC (z - 1)).re ^ 2 + (unitC (z - 1)).im ^ 2 = 1 := by
    have := norm_unitC k1
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
    linarith
  change fderiv ℝ (lam3 μ) _ _ _ - fderiv ℝ (lam3 μ) _ _ _ = _
  rw [fderiv_lam3, fderiv_lam3, e1, e1]
  simp only [wd, al, zero_smul, add_zero, _root_.add_apply, _root_.smul_apply, smul_eq_mul, r1, r2, t]
  generalize fderiv ℝ h z 1 = A
  generalize fderiv ℝ h z Complex.I = B
  generalize (z⁻¹ * 1).im = a1
  generalize (z⁻¹ * Complex.I).im = a2
  generalize ((z - 1)⁻¹ * 1).im = b1
  generalize ((z - 1)⁻¹ * Complex.I).im = b2
  generalize unitC z = e at n1 ⊢
  generalize unitC (z - 1) = f at n2 ⊢
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  linear_combination (-(μ / (2 * Real.pi)) * ((A.re * (h z).im + (h z).re * A.im) * a2 - (B.re * (h z).im + (h z).re * B.im) * a1)) * n1 +
    (-(μ / (2 * Real.pi)) * ((A.re * (h z).im + (h z).re * A.im) * b2 - (B.re * (h z).im + (h z).re * B.im) * b1)) * n2

/-! ## 3. The second primitive -/

/-- The integral of `dH` is `0` for a `1`-form `H` with compact support. -/
lemma integral_curl {H : ℂ → ℂ →L[ℝ] ℝ} (hH : ContDiff ℝ ∞ H) (hs : HasCompactSupport H) : ∫ z, (fderiv ℝ H z 1 Complex.I - fderiv ℝ H z Complex.I 1) = 0 := by
  have h1 : ∀ v w : ℂ, Integrable (fun z => fderiv ℝ H z v w) ∧ ∫ z, fderiv ℝ H z v w = 0 := fun v w => by
    have h2 : ContDiff ℝ ∞ fun z => H z w := hH.clm_apply contDiff_const
    have h3 : HasCompactSupport fun z => H z w := hs.comp_left (g := fun T : ℂ →L[ℝ] ℝ => T w) rfl
    have h4 : ∀ z, fderiv ℝ H z v w = fderiv ℝ (fun z => H z w) z v := fun z => by
      rw [((hH.differentiable (by simp) z).hasFDerivAt.clm_apply (hasFDerivAt_const w z)).fderiv]; simp
    have h5 : Integrable fun z => fderiv ℝ (fun z => H z w) z v :=
      ((h2.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport ((h3.fderiv (𝕜 := ℝ)).comp_left (g := fun T : ℂ →L[ℝ] ℝ => T v) rfl)
    simp only [h4]
    refine ⟨h5, ?_⟩
    have h6 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (𝕜 := ℝ) (f := fun _ : ℂ => (1 : ℝ)) (g := fun z => H z w) (v := v) (by simp) (by simpa using h5)
      (by simpa using h2.continuous.integrable_of_hasCompactSupport h3) (fun z _ => differentiableAt_const _) fun z _ => h2.differentiable (by simp) z
    simpa using h6
  rw [integral_sub (h1 _ _).1 (h1 _ _).1, (h1 _ _).2, (h1 _ _).2, sub_zero]

/-- **Solutions.** The section `ξ` of the trivial bundle solves the equation with the base map for `(r, s)`: near every point `z ≠ 0, 1` the forms `e^{-μt} dU` and `e^{μt} dS` of the sum of the
base map and `ξ` satisfy `e^{μt} dS = -e^{-μt} dU ∘ i`; and `ξ` decays at the three punctures. -/
structure IsSol (μ r s : ℝ) (ξ : dom.S → ℂ) : Prop where
  smooth : ∀ y ∉ punct, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ ξ y
  end_ : ∀ x ∈ punct, ∃ δ : ℝ, 0 < δ ∧ P1WiEnd 3 δ fun p => ξ (dom.polar (chP x) p)
  eq : ∀ z, z ≠ 0 → z ≠ 1 → al μ r (fun z => (ξ (pt z)).re) z 1 = al (-μ) s (fun z => (ξ (pt z)).im) z Complex.I ∧
    al μ r (fun z => (ξ (pt z)).re) z Complex.I = -al (-μ) s (fun z => (ξ (pt z)).im) z 1

variable {μ r s : ℝ} {ξ : dom.S → ℂ}

/-- The function of the cross terms and of the base map. -/
def crossF (μ r s : ℝ) (ξ : dom.S → ℂ) (z : ℂ) : ℝ :=
  r * wd (ff μ z) (al (-μ) 0 (fun z => (ξ (pt z)).im) z) + s * wd (al μ 0 (fun z => (ξ (pt z)).re) z) (ff (-μ) z) + r * s * wd (ff μ z) (ff (-μ) z)

lemma wd_split (μ r s : ℝ) (ξ : dom.S → ℂ) (z : ℂ) : wd (al μ r (fun z => (ξ (pt z)).re) z) (al (-μ) s (fun z => (ξ (pt z)).im) z) =
    wd (al μ 0 (fun z => (ξ (pt z)).re) z) (al (-μ) 0 (fun z => (ξ (pt z)).im) z) + crossF μ r s ξ z := by
  simp only [crossF, wd, al, zero_smul, add_zero, _root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring

namespace IsSol

variable (h : IsSol μ r s ξ)
include h

lemma contDiffAt {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : ContDiffAt ℝ ∞ (fun z => ξ (pt z)) z := by
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ Zc.symm z := hol_Zc.smooth_symm z (by rw [Zc_target]; trivial)
  rw [show pt = Zc.symm from funext fun z => (Zc_symm z).symm]
  exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := ξ) z (by rw [Zc_symm]; exact h.smooth _ (not_punct.2 ⟨z, h0, h1, rfl⟩)) h2)

/-- The primitive of the cross terms. -/
lemma contDiff_cross : ContDiff ℝ ∞ (fun z => (-(r * (ξ (pt z)).im)) • ff μ z + (s * (ξ (pt z)).re) • ff (-μ) z) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z = 0 ∨ z = 1
  · refine (contDiffAt_const (c := (0 : ℂ →L[ℝ] ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ff_near hz μ, ff_near hz (-μ)] with w h1 h2
    rw [h1, h2, smul_zero, smul_zero, add_zero]
  · push Not at hz
    have h1 := h.contDiffAt hz.1 hz.2
    exact ((contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp z h1)).neg.smul (contDiff_ff μ).contDiffAt).add
      ((contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp z h1)).smul (contDiff_ff (-μ)).contDiffAt)

omit h in
lemma compact_of_ff {F : Type} [Zero F] {f : ℂ → F} (hf : ∀ z, ff μ z = 0 → ff (-μ) z = 0 → f z = 0) : HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 6) fun z hz => ?_
  have h1 : 3 < |z.re| ∨ 3 < |z.im| := by
    by_contra hc
    push Not at hc
    rw [mem_closedBall_zero_iff, not_le] at hz
    linarith [Complex.norm_le_abs_re_add_abs_im z, hc.1, hc.2]
  exact hf z (ff_eq_zero _ h1) (ff_eq_zero _ h1)

lemma cross_eq (z : ℂ) : r * wd (ff μ z) (al (-μ) 0 (fun z => (ξ (pt z)).im) z) + s * wd (al μ 0 (fun z => (ξ (pt z)).re) z) (ff (-μ) z) =
    fderiv ℝ (fun z => (-(r * (ξ (pt z)).im)) • ff μ z + (s * (ξ (pt z)).re) • ff (-μ) z) z 1 Complex.I -
      fderiv ℝ (fun z => (-(r * (ξ (pt z)).im)) • ff μ z + (s * (ξ (pt z)).re) • ff (-μ) z) z Complex.I 1 := by
  by_cases hz : z = 0 ∨ z = 1
  · rw [fderiv_zero (c := (0 : ℂ →L[ℝ] ℝ)), (ff_near hz μ).self_of_nhds, (ff_near hz (-μ)).self_of_nhds]
    · simp [wd]
    · filter_upwards [ff_near hz μ, ff_near hz (-μ)] with w h1 h2
      rw [h1, h2, smul_zero, smul_zero, add_zero]
  · push Not at hz
    have h1 := (h.contDiffAt hz.1 hz.2).differentiableAt (by simp)
    have a1 : DifferentiableAt ℝ (fun z => (ξ (pt z)).re) z := Complex.reCLM.differentiableAt.comp z h1
    have a2 : DifferentiableAt ℝ (fun z => (ξ (pt z)).im) z := Complex.imCLM.differentiableAt.comp z h1
    have b1 := ((contDiff_ff μ).differentiable (by simp) z).hasFDerivAt
    have b2 := ((contDiff_ff (-μ)).differentiable (by simp) z).hasFDerivAt
    have h2 : HasFDerivAt (fun z => (-(r * (ξ (pt z)).im)) • ff μ z + (s * (ξ (pt z)).re) • ff (-μ) z) _ z := ((a2.hasFDerivAt.const_mul r).neg.smul b1).add ((a1.hasFDerivAt.const_mul s).smul b2)
    have c1 := ff_closed μ z 1 Complex.I
    have c2 := ff_closed (-μ) z 1 Complex.I
    rw [h2.fderiv]
    simp only [wd, al, zero_smul, add_zero, _root_.add_apply, _root_.smul_apply, _root_.neg_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply, Pi.neg_apply]
    linear_combination (r * (ξ (pt z)).im) * c1 - (s * (ξ (pt z)).re) * c2

lemma continuous_crossF : Continuous (crossF μ r s ξ) := by
  have h1 := h.contDiff_cross.continuous_fderiv (by simp)
  have h2 : Continuous fun z => wd (ff μ z) (ff (-μ) z) := by
    have k1 := (contDiff_ff μ).continuous
    have k2 := (contDiff_ff (-μ)).continuous
    exact ((k1.clm_apply continuous_const).mul (k2.clm_apply continuous_const)).sub ((k1.clm_apply continuous_const).mul (k2.clm_apply continuous_const))
  rw [show crossF μ r s ξ = _ from funext fun z => congrArg (· + r * s * wd (ff μ z) (ff (-μ) z)) (h.cross_eq z)]
  exact (((h1.clm_apply continuous_const).clm_apply continuous_const).sub ((h1.clm_apply continuous_const).clm_apply continuous_const)).add (continuous_const.mul h2)

omit h in
lemma compact_crossF : HasCompactSupport (crossF μ r s ξ) := compact_of_ff (μ := μ) fun z h1 h2 => by simp [crossF, wd, h1, h2]

theorem integral_crossF : ∫ z, crossF μ r s ξ z = -(kap μ * (r * s)) := by
  have h2 : Continuous fun z => wd (ff μ z) (ff (-μ) z) := by
    have k1 := (contDiff_ff μ).continuous
    have k2 := (contDiff_ff (-μ)).continuous
    exact ((k1.clm_apply continuous_const).mul (k2.clm_apply continuous_const)).sub ((k1.clm_apply continuous_const).mul (k2.clm_apply continuous_const))
  have h3 : Integrable fun z => r * s * wd (ff μ z) (ff (-μ) z) :=
    (continuous_const.mul h2).integrable_of_hasCompactSupport (compact_of_ff (μ := μ) fun z h1 h2 => by simp [wd, h1])
  have h4 : Integrable (crossF μ r s ξ) := h.continuous_crossF.integrable_of_hasCompactSupport compact_crossF
  have h5 : ∫ z, (crossF μ r s ξ z - r * s * wd (ff μ z) (ff (-μ) z)) = 0 := by
    rw [← integral_curl h.contDiff_cross (compact_of_ff (μ := μ) fun z h1 h2 => by rw [h1, h2, smul_zero, smul_zero, add_zero])]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [← h.cross_eq z, crossF]; ring
  rw [integral_sub h4 h3, integral_const_mul, integral_wedge_ff] at h5
  linarith

/-! ## 4. The area -/

end IsSol

/-- The map to which Stokes' theorem is applied. -/
def g3 (ξ : dom.S → ℂ) (y : Xs.S) : V3 := (ξ y, unitC (Zc y), unitC (Zc y - 1))

/-- The points on which `g3` accumulates. -/
def K3 : Set V3 := {0} ×ˢ sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1

lemma isCompact_K3 : IsCompact K3 := isCompact_singleton.prod ((isCompact_sphere 0 1).prod (isCompact_sphere 0 1))

lemma lam3_K3 (μ : ℝ) : ∀ v ∈ K3, (prim3 μ).lam v = 0 := by
  rintro ⟨a, b⟩ ⟨ha, -⟩
  have ha' : a = 0 := ha
  refine ContinuousLinearMap.ext fun w => ?_
  change lam3 μ _ w = 0
  rw [lam3_apply, ha']; simp

/-- **The area form** `ω(dX, dX)` of the sum of the base map and `ξ`. -/
def areaF (μ r s : ℝ) (ξ : dom.S → ℂ) (y : Xs.S) : E2 →L[ℝ] E2 →L[ℝ] ℝ := Xs.areaHPull (prim3 μ) (g3 ξ) y + planeForm (X := Xs) Zc (crossF μ r s ξ) y

namespace IsSol

variable (h : IsSol μ r s ξ)
include h

lemma smooth_g3 {y : Xs.S} (hy : y ∉ punct) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V3) ∞ (g3 ξ) y := by
  obtain ⟨z, h0, h1, rfl⟩ := not_punct.1 hy
  have k0 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun y : Xs.S => Zc y) (pt z) := hol_Zc.smooth _ (pt_mem z)
  have k1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun y : Xs.S => unitC (Zc y)) (pt z) :=
    ContMDiffAt.comp (g := unitC) (pt z) (contDiffAt_unitC (z := Zc (pt z)) (by rwa [Zc_pt])).contMDiffAt k0
  have k2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun y : Xs.S => unitC (Zc y - 1)) (pt z) :=
    ContMDiffAt.comp (g := fun w => unitC (w - 1)) (pt z)
      ((contDiffAt_unitC (z := Zc (pt z) - 1) (by rw [Zc_pt]; exact sub_ne_zero.2 h1)).comp (Zc (pt z)) (contDiffAt_id.sub contDiffAt_const)).contMDiffAt k0
  exact (h.smooth _ hy).prodMk_space (k1.prodMk_space k2)

omit h in
/-- The angular forms in the coordinates at the punctures. -/
lemma polBd_angles {x : dom.S} (hx : x ∈ punct) : PolBd (fun w => (unitC (Zc ((chP x).symm w)), unitC (Zc ((chP x).symm w) - 1))) := by
  have k0 : ∀ c : ℂ, c ≠ 0 → PolBd fun w => unitC (w + c) := fun c hc =>
    polBd_of_contDiffAt (((contDiffAt_unitC (z := 0 + c) (by simpa using hc)).comp (0 : ℂ) (contDiffAt_id.add contDiffAt_const)).of_le (by simp))
  rcases hx with rfl | rfl | rfl
  · rw [chP, if_neg (pt_ne_inft 0), Zc_pt]
    refine polBd_prod (polBd_unit.congr (Eventually.of_forall fun w => ?_)) ((k0 (-1) (by norm_num)).congr (Eventually.of_forall fun w => ?_))
    · beta_reduce; rw [Zs_symm, Zc_pt, add_zero]
    · beta_reduce; rw [Zs_symm, Zc_pt, add_zero, sub_eq_add_neg]
  · rw [chP, if_neg (pt_ne_inft 1), Zc_pt]
    refine polBd_prod ((k0 1 one_ne_zero).congr (Eventually.of_forall fun w => ?_)) (polBd_unit.congr (Eventually.of_forall fun w => ?_))
    · beta_reduce; rw [Zs_symm, Zc_pt]
    · beta_reduce; rw [Zs_symm, Zc_pt, add_sub_cancel_right]
  · rw [chP, if_pos rfl]
    have k1 := polBd_conj polBd_unit
    have k2 : PolBd fun w => unitC (1 - w) :=
      polBd_of_contDiffAt (((contDiffAt_unitC (z := 1 - 0) (by simp)).comp (0 : ℂ) (contDiffAt_const.sub contDiffAt_id)).of_le (by simp))
    refine polBd_prod (k1.congr ?_) ((polBd_mul k1 k2 (Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => norm_unitC_le _)).congr ?_)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      rw [pt_inv hw, Zc_pt, unitC_inv hw]
    · rw [Complex.norm_conj]; exact norm_unitC_le _
    · filter_upwards [self_mem_nhdsWithin] with w hw
      rw [pt_inv hw, Zc_pt, ← unitC_inv hw, ← unitC_mul, mul_sub, mul_one, inv_mul_cancel₀ hw]

lemma polarEnd {x : dom.S} (hx : x ∈ punct) : PolarEnd Xs (g3 ξ) K3 x := by
  obtain ⟨hφ, -⟩ := exists_end hx
  obtain ⟨δ, hδ, hend⟩ := h.end_ x hx
  have hφ' : P1soHolChart Xs (chP x) := hφ.holChart
  have off : ∀ᶠ y in 𝓝[≠] x, y ∉ punct := by
    have h1 : (punct \ {x})ᶜ ∈ 𝓝 x := (finite_punct.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h2 => h2.2 rfl
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y hy hyx h2
    exact hy ⟨h2, hyx⟩
  have hsymm := tendsto_symm_punct (X := Xs) hφ.1 hφ.2.1
  have hsm : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V3) 1 (g3 ξ) y := off.mono fun y hy => (h.smooth_g3 hy).of_le (by simp)
  have hlim : Tendsto ξ (𝓝[≠] x) (𝓝 0) := by
    have h1 := tendsto_punct (f := fun w => ξ ((chP x).symm w)) hδ hend
    have h2 : Tendsto (chP x) (𝓝[≠] x) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := ((chP x).continuousAt hφ.1).tendsto
        rw [hφ.2.1] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((chP x).open_source.mem_nhds hφ.1)] with y hy hys h3
        have h3' : chP x y = 0 := h3
        exact hy ((chP x).injOn hys hφ.1 (h3'.trans hφ.2.1.symm))
    refine (h1.comp h2).congr' ?_
    filter_upwards [nhdsWithin_le_nhds ((chP x).open_source.mem_nhds hφ.1)] with y hy
    exact congrArg ξ ((chP x).left_inv hy)
  refine ⟨chP x, hφ', hφ.1, hφ.2.1, hsm, fun U hU hKU => ?_, ?_⟩
  · obtain ⟨ε, hε, hthick⟩ := isCompact_K3.exists_thickening_subset_open hU hKU
    filter_upwards [off, hlim (ball_mem_nhds 0 hε)] with y hy hy2
    refine hthick (mem_thickening_iff.2 ⟨(0, (g3 ξ y).2), ⟨rfl, ?_⟩, ?_⟩)
    · obtain ⟨z, h0, h1, rfl⟩ := not_punct.1 hy
      refine ⟨mem_sphere_zero_iff_norm.2 ?_, mem_sphere_zero_iff_norm.2 ?_⟩
      · change ‖unitC (Zc (pt z))‖ = 1
        rw [Zc_pt, norm_unitC h0]
      · change ‖unitC (Zc (pt z) - 1)‖ = 1
        rw [Zc_pt, norm_unitC (sub_ne_zero.2 h1)]
    · rw [Prod.dist_eq, dist_self]
      exact max_lt hy2 hε
  · refine polBd_prod (f := fun w => ξ ((chP x).symm w)) (polBd_of_clm fun ℓ => ?_) (polBd_angles hx)
    refine polBd_of_end (k := 3) (g := fun _ => 0) (M := 0) le_rfl hδ ?_ contDiff_const (by simp) ?_
    · filter_upwards [hsymm.eventually off, nhdsWithin_le_nhds ((chP x).open_target.mem_nhds (hφ.2.1 ▸ (chP x).map_source hφ.1))] with w hw hwt
      have k1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) 1 ξ ((chP x).symm w) := (h.smooth _ hw).of_le (by simp)
      have k2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) 1 (chP x).symm w := (hφ.smooth_symm w hwt).of_le (by simp)
      exact ℓ.contDiff.contDiffAt.comp w (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := ξ) w k1 k2))
    · simp only [sub_zero]
      exact hend.clm ℓ

theorem stokes : SurfIntegrable Xs (Xs.areaHPull (prim3 μ) (g3 ξ)) ∧ Xs.surfaceIntegral (Xs.areaHPull (prim3 μ) (g3 ξ)) = 0 :=
  stokes_ends (X := Xs) finite_punct.toFinset (prim3 μ) isCompact_K3 (lam3_K3 μ) (fun p hp => h.polarEnd (finite_punct.mem_toFinset.1 hp))
    fun x hx => (h.smooth_g3 fun h1 => hx (finite_punct.mem_toFinset.2 h1)).of_le (by simp)

/-- **The area.** -/
theorem energy : SurfIntegrable Xs (areaF μ r s ξ) ∧ Xs.surfaceIntegral (areaF μ r s ξ) = -(kap μ * (r * s)) := by
  have h1 := h.stokes
  have h2 := surfIntegrable_planeForm (X := Xs) Zc_target hol_Zc.holChart h.continuous_crossF compact_crossF
  have h3 := surfaceIntegral_planeForm (X := Xs) Zc_target hol_Zc.holChart h.continuous_crossF compact_crossF
  refine ⟨h1.1.add h2, ?_⟩
  rw [show Xs.surfaceIntegral (areaF μ r s ξ) = _ from surfaceIntegral_add h1.1 h2, h1.2, h3, h.integral_crossF, zero_add]

/-- The area form in the coordinate `z`. -/
lemma areaF_pt {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) (a b : E2) : areaF μ r s ξ (pt z) a b = wd (al μ r (fun z => (ξ (pt z)).re) z) (al (-μ) s (fun z => (ξ (pt z)).im) z) *
    ((Xs.areaMD Zc (pt z) a).re * (Xs.areaMD Zc (pt z) b).im - (Xs.areaMD Zc (pt z) b).re * (Xs.areaMD Zc (pt z) a).im) := by
  have k1 : Xs.areaHPull (prim3 μ) (g3 ξ) (pt z) a b = wd (al μ 0 (fun z => (ξ (pt z)).re) z) (al (-μ) 0 (fun z => (ξ (pt z)).im) z) *
      ((Xs.areaMD Zc (pt z) a).re * (Xs.areaMD Zc (pt z) b).im - (Xs.areaMD Zc (pt z) b).re * (Xs.areaMD Zc (pt z) a).im) := by
    set G : ℂ → V3 := fun z => (ξ (pt z), unitC z, unitC (z - 1)) with hG
    have d0 : ContDiffAt ℝ ∞ (fun z : ℂ => unitC (z - 1)) z := (contDiffAt_unitC (sub_ne_zero.2 h1)).comp z (contDiffAt_id.sub contDiffAt_const)
    have d1 : DifferentiableAt ℝ G z := ((h.contDiffAt h0 h1).prodMk ((contDiffAt_unitC h0).prodMk d0)).differentiableAt (by simp)
    have e2 : ∀ v, Xs.areaMD (g3 ξ) (pt z) v = fderiv ℝ G z (Xs.areaMD Zc (pt z) v) := fun v => by
      refine (areaMD_comp_chart (X := Xs) (κ := Zc) (G := G) hol_Zc.holChart (pt_mem z) ((Zc_pt z).symm ▸ d1) ?_ v).trans (congrArg (fun w => fderiv ℝ G w (Xs.areaMD Zc (pt z) v)) (Zc_pt z))
      refine Filter.mem_of_superset (Zc.open_source.mem_nhds (pt_mem z)) fun y hy => ?_
      have := pt_Zc (mem_Zc.1 hy)
      change ((ξ y, unitC (Zc y), unitC (Zc y - 1)) : V3) = (ξ (pt (Zc y)), unitC (Zc y), unitC (Zc y - 1))
      rw [this]
    have e4 : g3 ξ (pt z) = (ξ (pt z), unitC z, unitC (z - 1)) := by
      change ((ξ (pt z), unitC (Zc (pt z)), unitC (Zc (pt z) - 1)) : V3) = _
      rw [Zc_pt]
    change (prim3 μ).om (g3 ξ (pt z)) (Xs.areaMD (g3 ξ) (pt z) a) (Xs.areaMD (g3 ξ) (pt z) b) = _
    rw [e2, e2, alt_plane (fun a => (prim3 μ).om_self _ a), ← om3 μ ((h.contDiffAt h0 h1).differentiableAt (by simp)) h0 h1]
    rw [e4]
    ring
  have k2 : planeForm (X := Xs) Zc (crossF μ r s ξ) (pt z) a b = crossF μ r s ξ z *
      ((Xs.areaMD Zc (pt z) a).re * (Xs.areaMD Zc (pt z) b).im - (Xs.areaMD Zc (pt z) b).re * (Xs.areaMD Zc (pt z) a).im) := by
    have e : ext0 (X := Xs) Zc (crossF μ r s ξ) (pt z) = crossF μ r s ξ z := (if_pos (pt_mem z)).trans (congrArg _ (Zc_pt z))
    change ext0 (X := Xs) Zc (crossF μ r s ξ) (pt z) * Xs.areaHPull stdP Zc (pt z) a b = _
    rw [e]; exact congrArg _ (hpull_stdP a b)
  change Xs.areaHPull (prim3 μ) (g3 ξ) (pt z) a b + planeForm (X := Xs) Zc (crossF μ r s ξ) (pt z) a b = _
  rw [k1, k2, wd_split μ r s]; ring

lemma wd_eq {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : wd (al μ r (fun z => (ξ (pt z)).re) z) (al (-μ) s (fun z => (ξ (pt z)).im) z) =
    al μ r (fun z => (ξ (pt z)).re) z 1 ^ 2 + al μ r (fun z => (ξ (pt z)).re) z Complex.I ^ 2 := by
  obtain ⟨e1, e2⟩ := h.eq z h0 h1
  rw [wd, ← e1, show al (-μ) s (fun z => (ξ (pt z)).im) z 1 = -al μ r (fun z => (ξ (pt z)).re) z Complex.I by rw [e2, neg_neg]]
  ring

/-- **The area form on a complex line.** -/
lemma areaF_J {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) (v : E2) : areaF μ r s ξ (pt z) v (Xs.j.J (pt z) v) =
    (al μ r (fun z => (ξ (pt z)).re) z 1 ^ 2 + al μ r (fun z => (ξ (pt z)).re) z Complex.I ^ 2) * ((Xs.areaMD Zc (pt z) v).re ^ 2 + (Xs.areaMD Zc (pt z) v).im ^ 2) := by
  have e : Xs.areaMD Zc (pt z) (Xs.j.J (pt z) v) = Complex.I * Xs.areaMD Zc (pt z) v := (hol_Zc.2.2 _ (pt_mem z)).2 v
  rw [h.areaF_pt h0 h1, h.wd_eq h0 h1, e]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

omit h in
lemma tendsto_pt (hh : ∀ x ∈ punct, ∃ δ : ℝ, 0 < δ ∧ P1WiEnd 3 δ fun p => ξ (dom.polar (chP x) p)) {c : ℂ} (hc : c = 0 ∨ c = 1) : Tendsto (fun z => ξ (pt z)) (𝓝[≠] c) (𝓝 0) := by
  have hx : pt c ∈ punct := by rcases hc with rfl | rfl <;> simp [punct]
  obtain ⟨δ, hδ, hend⟩ := hh _ hx
  have h1 := tendsto_punct (f := fun w => ξ ((chP (pt c)).symm w)) hδ hend
  have h2 : Tendsto (fun z : ℂ => z - c) (𝓝[≠] c) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 (c - c)) := (continuous_id.sub continuous_const).tendsto c
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact sub_ne_zero.2 hz
  refine (h1.comp h2).congr fun z => ?_
  simp only [comp_apply]
  rw [chP, if_neg (pt_ne_inft c), Zc_pt, Zs_symm, sub_add_cancel]

/-- **The dichotomy**: the area is positive, or the solution is trivial. -/
theorem dichotomy (hμ : 0 < μ) : r * s < 0 ∨ r = 0 ∧ s = 0 ∧ ∀ y ∉ punct, ξ y = 0 := by
  obtain ⟨hint, hval⟩ := h.energy
  have hself : ∀ x a, areaF μ r s ξ x a a = 0 := fun x a => by
    change Xs.areaHPull (prim3 μ) (g3 ξ) x a a + planeForm (X := Xs) Zc (crossF μ r s ξ) x a a = 0
    exact (congrArg₂ (· + ·) ((prim3 μ).om_self _ _) (planeForm_self (X := Xs) (κ := Zc) _ x a)).trans (add_zero _)
  have hnn : ∀ x ∉ punct, ∀ v, 0 ≤ areaF μ r s ξ x v (Xs.j.J x v) := fun x hx v => by
    obtain ⟨z, h0, h1, rfl⟩ := not_punct.1 hx
    rw [h.areaF_J h0 h1]; positivity
  by_cases hz : Xs.surfaceIntegral (areaF μ r s ξ) = 0
  · right
    have hc : ∀ i, ∀ y ∈ (extChartAt 𝓘(ℝ, E2) i).target, Xs.areaPt i y ∉ punct → ContinuousAt (Xs.areaDens i (areaF μ r s ξ)) y := fun i y hy hyP => by
      have k1 := continuousAt_areaDens_hpull (A := prim3 μ) hy ((h.smooth_g3 hyP).of_le (by simp))
      obtain ⟨z, h0, h1, hz⟩ := not_punct.1 hyP
      have hsrc : Xs.areaPt i y ∈ Zc.source := by rw [hz]; exact pt_mem z
      have k2 : ContinuousAt (Xs.areaDens i (Xs.areaHPull stdP Zc)) y := continuousAt_areaDens_hpull hy ((hol_Zc.smooth _ hsrc).of_le (by simp))
      have k3 : ContinuousAt (fun y => ext0 (X := Xs) Zc (crossF μ r s ξ) (Xs.areaPt i y)) y :=
        (continuous_ext0 (X := Xs) Zc_target h.continuous_crossF compact_crossF).continuousAt.comp ((continuousOn_extChartAt_symm i).continuousAt ((isOpen_extChartAt_target i).mem_nhds hy))
      refine (k1.add (k3.mul k2)).congr (Eventually.of_forall fun w => ?_)
      exact (fun a x e y => by ring : ∀ a x e y : ℝ, a * x + e * (a * y) = a * (x + e * y)) _ _ _ _
    have h2 := fun x hx v => eq_zero_of_surfaceIntegral_eq_zero_off (z := x) hself hint finite_punct hc hnn hz hx v
    have h3 : ∀ z, z ≠ 0 → z ≠ 1 → al μ r (fun z => (ξ (pt z)).re) z = 0 ∧ al (-μ) s (fun z => (ξ (pt z)).im) z = 0 := fun z h0 h1 => by
      obtain ⟨v, hv⟩ := areaMD_surjective (X := Xs) hol_Zc.holChart (pt_mem z) 1
      have h4 := h2 _ (not_punct.2 ⟨z, h0, h1, rfl⟩) v
      rw [h.areaF_J h0 h1, show Xs.areaMD Zc (pt z) v = 1 from hv] at h4
      simp only [Complex.one_re, Complex.one_im, one_pow, zero_pow two_ne_zero, add_zero, mul_one] at h4
      have a1 : al μ r (fun z => (ξ (pt z)).re) z 1 = 0 := by nlinarith [sq_nonneg (al μ r (fun z => (ξ (pt z)).re) z 1), sq_nonneg (al μ r (fun z => (ξ (pt z)).re) z Complex.I)]
      have a2 : al μ r (fun z => (ξ (pt z)).re) z Complex.I = 0 := by nlinarith [sq_nonneg (al μ r (fun z => (ξ (pt z)).re) z 1), sq_nonneg (al μ r (fun z => (ξ (pt z)).re) z Complex.I)]
      obtain ⟨e1, e2⟩ := h.eq z h0 h1
      have key : ∀ T : ℂ →L[ℝ] ℝ, T 1 = 0 → T Complex.I = 0 → T = 0 := fun T t1 t2 => by
        ext w
        rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by apply Complex.ext <;> simp, map_add, map_smul, map_smul, t1, t2]; simp
      exact ⟨key _ a1 a2, key _ (by linarith) (by linarith)⟩
    have l0 := tendsto_pt h.end_ (Or.inl rfl)
    have l1 := tendsto_pt h.end_ (Or.inr rfl)
    have hre : ∀ {c : ℂ}, Tendsto (fun z => ξ (pt z)) (𝓝[≠] c) (𝓝 0) → Tendsto (fun z => (ξ (pt z)).re) (𝓝[≠] c) (𝓝 0) := fun hl => (Complex.continuous_re.tendsto 0).comp hl
    have him : ∀ {c : ℂ}, Tendsto (fun z => ξ (pt z)) (𝓝[≠] c) (𝓝 0) → Tendsto (fun z => (ξ (pt z)).im) (𝓝[≠] c) (𝓝 0) := fun hl => (Complex.continuous_im.tendsto 0).comp hl
    obtain ⟨r0, p0⟩ := eq_zero_of_flat (μ := μ) (r := r) (p := fun z => (ξ (pt z)).re) (fun z h0 h1 => by
      have d := (Complex.reCLM.differentiableAt.comp z ((h.contDiffAt h0 h1).differentiableAt (by simp))).hasFDerivAt
      refine d.congr_fderiv ?_
      have := (h3 z h0 h1).1
      rw [al, add_assoc] at this
      rw [neg_smul, ← neg_add']; exact eq_neg_of_add_eq_zero_left this) (hre l0) (hre l1)
    obtain ⟨s0, q0⟩ := eq_zero_of_flat (μ := -μ) (r := s) (p := fun z => (ξ (pt z)).im) (fun z h0 h1 => by
      have d := (Complex.imCLM.differentiableAt.comp z ((h.contDiffAt h0 h1).differentiableAt (by simp))).hasFDerivAt
      refine d.congr_fderiv ?_
      have := (h3 z h0 h1).2
      rw [al, add_assoc] at this
      rw [neg_smul, ← neg_add']; exact eq_neg_of_add_eq_zero_left this) (him l0) (him l1)
    refine ⟨r0, s0, fun y hy => ?_⟩
    obtain ⟨z, h0, h1, rfl⟩ := not_punct.1 hy
    exact Complex.ext (p0 z h0 h1) (q0 z h0 h1)
  · left
    have h1 : 0 ≤ Xs.surfaceIntegral (areaF μ r s ξ) := surfaceIntegral_nonneg (X := Xs) hself finite_punct hnn
    have h2 := lt_of_le_of_ne h1 (Ne.symm hz)
    rw [hval] at h2
    by_contra h3
    push Not at h3
    linarith [mul_nonneg (kap_pos hμ).le h3]

end IsSol

end SFT.Pants
