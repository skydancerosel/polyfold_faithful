import GWMemoir.NodeBelCT

/-!
# ∂ of the Cauchy transform is the Beurling transform; ψ solves the Beltrami equation

* `nodeBel_pair`: the Fourier pairing ∫ χ·𝓕f = ∫ 𝓕χ·f for f ∈ L² and Schwartz χ.
* `nodeBel_dbar_fourier`, `nodeBel_del_fourier`: ∂̄(𝓕g) = −πi·𝓕(z g) and
  ∂(𝓕g) = −πi·𝓕(z̄ g) for Schwartz g.
* `nodeBel_ibp_del`, `nodeBel_ibp_dbar`: integration by parts of ∂ and ∂̄ against Schwartz
  functions, for bounded differentiable functions with bounded derivatives.
* `nodeBel_B_cauchyT_partial`: for compactly supported C¹ h, ∂(Ch) = Bh in L², where C is the
  convolution with 1/(πz) and B = 𝓕⁻¹(ξ̄/ξ)𝓕. The proof tests ξ·𝓕(∂(Ch)) and ξ̄·𝓕h against
  smooth compactly supported functions and integrates by parts twice, using ∂̄(Ch) = h.
* `nodeBel_psi_beltrami_partial`: for the normalized ψ = z + Ch̃ of `NodeBelPsi`,
  ∂ψ = 1 + ∂(Ch̃), ∂(Ch̃) = Bh̃ a.e., and ∂̄ψ = μ ∂ψ at every point.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Complex Function Metric
open scoped FourierTransform SchwartzMap Real NNReal ContDiff

noncomputable section

namespace GWMemoir

/-- The Fourier pairing ∫ χ·𝓕f = ∫ 𝓕χ·f for f ∈ L² and Schwartz χ. -/
lemma nodeBel_pair (f : nodeBel_L2) (χ : 𝓢(ℂ, ℂ)) :
    ∫ x, χ x • ((𝓕 f : nodeBel_L2) : ℂ → ℂ) x = ∫ x, (𝓕 χ) x • (f : ℂ → ℂ) x := by
  have := congrArg (fun T : 𝓢'(ℂ, ℂ) => T χ) (Lp.fourier_toTemperedDistribution_eq f)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at this
  exact this.symm

lemma nodeBel_schwartz_dbar_apply (Ψ : 𝓢(ℂ, ℂ)) (x : ℂ) :
    nodeBel_dbar Ψ x = (1 / 2 : ℂ) * (fderiv ℝ Ψ x 1 + I * fderiv ℝ Ψ x I) := by
  simp [nodeBel_dbar, SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul]; ring

lemma nodeBel_schwartz_del_apply (Ψ : 𝓢(ℂ, ℂ)) (x : ℂ) :
    nodeBel_del Ψ x = (1 / 2 : ℂ) * (fderiv ℝ Ψ x 1 - I * fderiv ℝ Ψ x I) := by
  simp [nodeBel_del, SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul, sub_eq_add_neg]; ring

/-- ∂̄ of a Fourier transform: ∂̄(𝓕g) = −πi·𝓕(z g). -/
lemma nodeBel_dbar_fourier (g χ : 𝓢(ℂ, ℂ)) (hχ : ∀ x, χ x = x * g x) :
    nodeBel_dbar (𝓕 g) = (-(π * I)) • 𝓕 χ := by
  have h1 : (fun x : ℂ => inner ℝ x (1 : ℂ)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (1 : ℂ)).hasTemperateGrowth
  have h2 : (fun x : ℂ => inner ℝ x I).HasTemperateGrowth :=
    ((innerSL ℝ).flip I).hasTemperateGrowth
  have e : (1 / 2 : ℂ) • ((-(2 * π * I)) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · (1 : ℂ)) g +
      I • ((-(2 * π * I)) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · I) g)) = (-(π * I)) • χ := by
    ext x
    simp only [smul_apply, add_apply]
    rw [SchwartzMap.smulLeftCLM_apply_apply h1, SchwartzMap.smulLeftCLM_apply_apply h2]
    simp only [nodeBel_inner_one, nodeBel_inner_I, hχ, smul_eq_mul, Complex.real_smul]
    have hx : x = (x.re : ℂ) + (x.im : ℂ) * I := (Complex.re_add_im x).symm
    linear_combination ((π : ℂ) * I * g x) * hx
  rw [nodeBel_dbar, SchwartzMap.lineDerivOp_fourier_eq, SchwartzMap.lineDerivOp_fourier_eq,
    ← FourierTransform.fourier_smul, ← FourierTransform.fourier_add,
    ← FourierTransform.fourier_smul, e, FourierTransform.fourier_smul]

/-- ∂ of a Fourier transform: ∂(𝓕g) = −πi·𝓕(z̄ g). -/
lemma nodeBel_del_fourier (g χ : 𝓢(ℂ, ℂ)) (hχ : ∀ x, χ x = starRingEnd ℂ x * g x) :
    nodeBel_del (𝓕 g) = (-(π * I)) • 𝓕 χ := by
  have h1 : (fun x : ℂ => inner ℝ x (1 : ℂ)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (1 : ℂ)).hasTemperateGrowth
  have h2 : (fun x : ℂ => inner ℝ x I).HasTemperateGrowth :=
    ((innerSL ℝ).flip I).hasTemperateGrowth
  have e : (1 / 2 : ℂ) • ((-(2 * π * I)) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · (1 : ℂ)) g +
      (-I) • ((-(2 * π * I)) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · I) g)) =
      (-(π * I)) • χ := by
    ext x
    simp only [smul_apply, add_apply]
    rw [SchwartzMap.smulLeftCLM_apply_apply h1, SchwartzMap.smulLeftCLM_apply_apply h2]
    simp only [nodeBel_inner_one, nodeBel_inner_I, hχ, smul_eq_mul, Complex.real_smul]
    have hx : starRingEnd ℂ x = (x.re : ℂ) - (x.im : ℂ) * I := by
      apply Complex.ext <;> simp
    linear_combination ((π : ℂ) * I * g x) * hx
  rw [nodeBel_del, SchwartzMap.lineDerivOp_fourier_eq, SchwartzMap.lineDerivOp_fourier_eq,
    ← FourierTransform.fourier_smul, ← FourierTransform.fourier_add,
    ← FourierTransform.fourier_smul, e, FourierTransform.fourier_smul]

/-- ∂ and ∂̄ commute on Schwartz functions. -/
lemma nodeBel_del_dbar_comm (Φ : 𝓢(ℂ, ℂ)) :
    nodeBel_del (nodeBel_dbar Φ) = nodeBel_dbar (nodeBel_del Φ) := by
  have e : 𝓕 (nodeBel_del (nodeBel_dbar Φ)) = 𝓕 (nodeBel_dbar (nodeBel_del Φ)) := by
    ext ξ
    rw [nodeBel_fourier_del, nodeBel_fourier_dbar, nodeBel_fourier_dbar, nodeBel_fourier_del]
    ring
  have := congrArg (fun F : 𝓢(ℂ, ℂ) => 𝓕⁻ F) e
  simpa only [FourierTransform.fourierInv_fourier_eq] using this

/-! ## Integration by parts against Schwartz functions -/

/-- Bounded C¹-type functions: u is differentiable, and u and its directional derivatives are
bounded. -/
structure nodeBel_BddC1 (u : ℂ → ℂ) : Prop where
  diff : Differentiable ℝ u
  bdd : ∃ A, ∀ x, ‖u x‖ ≤ A
  bdd_fderiv : ∀ v, ∃ A, ∀ x, ‖fderiv ℝ u x v‖ ≤ A

lemma nodeBel_ibp (Ψ : 𝓢(ℂ, ℂ)) {u : ℂ → ℂ} (hu : nodeBel_BddC1 u) (v : ℂ) :
    ∫ x, Ψ x * fderiv ℝ u x v = -∫ x, fderiv ℝ Ψ x v * u x := by
  obtain ⟨A, hA⟩ := hu.bdd
  obtain ⟨A', hA'⟩ := hu.bdd_fderiv v
  have hum : AEStronglyMeasurable u volume := hu.diff.continuous.aestronglyMeasurable
  have hdm : AEStronglyMeasurable (fun x => fderiv ℝ u x v) volume :=
    (measurable_fderiv_apply_const ℝ u v).aestronglyMeasurable
  have hΨv : Integrable fun x => fderiv ℝ Ψ x v := by
    exact ((LineDeriv.lineDerivOp v Ψ).integrable (μ := volume)).congr
      (Filter.Eventually.of_forall fun x => SchwartzMap.lineDerivOp_apply_eq_fderiv v Ψ x)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hΨv.mul_bdd hum (Filter.Eventually.of_forall hA))
    (Ψ.integrable.mul_bdd hdm (Filter.Eventually.of_forall hA'))
    (Ψ.integrable.mul_bdd hum (Filter.Eventually.of_forall hA))
    (fun x _ => Ψ.differentiableAt) (fun x _ => hu.diff x)

lemma nodeBel_integrable_mul_fderiv (Ψ : 𝓢(ℂ, ℂ)) {u : ℂ → ℂ} (hu : nodeBel_BddC1 u)
    (v : ℂ) : Integrable fun x => Ψ x * fderiv ℝ u x v := by
  obtain ⟨A', hA'⟩ := hu.bdd_fderiv v
  exact Ψ.integrable.mul_bdd (measurable_fderiv_apply_const ℝ u v).aestronglyMeasurable
    (Filter.Eventually.of_forall hA')

lemma nodeBel_integrable_mul (Ψ : 𝓢(ℂ, ℂ)) {u : ℂ → ℂ} (hu : nodeBel_BddC1 u) :
    Integrable fun x => Ψ x * u x := by
  obtain ⟨A, hA⟩ := hu.bdd
  exact Ψ.integrable.mul_bdd hu.diff.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall hA)

/-- ∫ Ψ·∂u = −∫ ∂Ψ·u. -/
lemma nodeBel_ibp_del (Ψ : 𝓢(ℂ, ℂ)) {u : ℂ → ℂ} (hu : nodeBel_BddC1 u) :
    ∫ x, Ψ x * nodeBel_delF u x = -∫ x, nodeBel_del Ψ x * u x := by
  have i1 := nodeBel_integrable_mul_fderiv Ψ hu 1
  have i2 := nodeBel_integrable_mul_fderiv Ψ hu I
  have j1 := nodeBel_integrable_mul (LineDeriv.lineDerivOp (1 : ℂ) Ψ) hu
  have j2 := nodeBel_integrable_mul (LineDeriv.lineDerivOp I Ψ) hu
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv] at j1 j2
  have e1 : (fun x => Ψ x * nodeBel_delF u x) = fun x =>
      (1 / 2 : ℂ) * (Ψ x * fderiv ℝ u x 1 - I * (Ψ x * fderiv ℝ u x I)) := by
    ext x; simp only [nodeBel_delF]; ring
  have e2 : (fun x => nodeBel_del Ψ x * u x) = fun x =>
      (1 / 2 : ℂ) * (fderiv ℝ Ψ x 1 * u x - I * (fderiv ℝ Ψ x I * u x)) := by
    ext x; rw [nodeBel_schwartz_del_apply]; ring
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_sub i1 (i2.const_mul _),
    integral_sub j1 (j2.const_mul _), integral_const_mul, integral_const_mul,
    nodeBel_ibp Ψ hu, nodeBel_ibp Ψ hu]
  ring

/-- ∫ Ψ·∂̄u = −∫ ∂̄Ψ·u. -/
lemma nodeBel_ibp_dbar (Ψ : 𝓢(ℂ, ℂ)) {u : ℂ → ℂ} (hu : nodeBel_BddC1 u) :
    ∫ x, Ψ x * nodeBel_dbarF u x = -∫ x, nodeBel_dbar Ψ x * u x := by
  have i1 := nodeBel_integrable_mul_fderiv Ψ hu 1
  have i2 := nodeBel_integrable_mul_fderiv Ψ hu I
  have j1 := nodeBel_integrable_mul (LineDeriv.lineDerivOp (1 : ℂ) Ψ) hu
  have j2 := nodeBel_integrable_mul (LineDeriv.lineDerivOp I Ψ) hu
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv] at j1 j2
  have e1 : (fun x => Ψ x * nodeBel_dbarF u x) = fun x =>
      (1 / 2 : ℂ) * (Ψ x * fderiv ℝ u x 1 + I * (Ψ x * fderiv ℝ u x I)) := by
    ext x; simp only [nodeBel_dbarF]; ring
  have e2 : (fun x => nodeBel_dbar Ψ x * u x) = fun x =>
      (1 / 2 : ℂ) * (fderiv ℝ Ψ x 1 * u x + I * (fderiv ℝ Ψ x I * u x)) := by
    ext x; rw [nodeBel_schwartz_dbar_apply]; ring
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_add i1 (i2.const_mul _),
    integral_add j1 (j2.const_mul _), integral_const_mul, integral_const_mul,
    nodeBel_ibp Ψ hu, nodeBel_ibp Ψ hu]
  ring

/-! ## The Beurling transform as ∂ of the Cauchy transform -/

variable {h : ℂ → ℂ}

lemma nodeBel_exists_radius (hc : HasCompactSupport h) : ∃ R, tsupport h ⊆ closedBall 0 R :=
  hc.isCompact.isBounded.subset_closedBall 0

lemma nodeBel_support_fderiv_apply_subset (v : ℂ) :
    support (fun x => fderiv ℝ h x v) ⊆ tsupport h := by
  intro x hx
  refine support_fderiv_subset (𝕜 := ℝ) (f := h) ?_
  intro h0
  apply hx
  simp [h0]

lemma nodeBel_bddC1_cauchyT (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) :
    nodeBel_BddC1 (cauchyT nodeBel_Jc h) := by
  obtain ⟨R, hR⟩ := nodeBel_exists_radius hc
  refine ⟨fun z => (hasFDerivAt_cauchyT hh hc z).differentiableAt, ?_, fun v => ?_⟩
  · obtain ⟨M, hM⟩ := hh.continuous.bounded_above_of_compact_support hc
    exact ⟨M * nodeBel_KR R, nodeBel_norm_cauchyT_le ((subset_tsupport h).trans hR) hM⟩
  · obtain ⟨M, hM⟩ := (nodeBel_continuous_fderiv_apply hh v).bounded_above_of_compact_support
      (nodeBel_hasCompactSupport_fderiv_apply hc v)
    refine ⟨M * nodeBel_KR R, fun z => ?_⟩
    rw [nodeBel_fderiv_cauchyT hh hc]
    exact nodeBel_norm_cauchyT_le ((nodeBel_support_fderiv_apply_subset v).trans hR) hM z

lemma nodeBel_piI_neg_ne : (-((π : ℂ) * I)) ≠ 0 :=
  neg_ne_zero.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero)

/-- **∂ of the Cauchy transform is the Beurling transform**: for compactly supported C¹ h,
∂(Ch) ∈ L² and ∂(Ch) = Bh in L². -/
theorem nodeBel_B_cauchyT_partial (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) :
    nodeBel_B ((hh.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).toLp h) =
      (nodeBel_memLp_delF_cauchyT hh hc).toLp _ := by
  set hm := hh.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc
  set wm := nodeBel_memLp_delF_cauchyT hh hc
  set hL : nodeBel_L2 := hm.toLp h
  set wL : nodeBel_L2 := wm.toLp _
  set u := cauchyT nodeBel_Jc h
  have hu := nodeBel_bddC1_cauchyT hh hc
  set W : ℂ → ℂ := ((𝓕 wL : nodeBel_L2) : ℂ → ℂ)
  set H : ℂ → ℂ := ((𝓕 hL : nodeBel_L2) : ℂ → ℂ)
  have hLI : ∀ F : nodeBel_L2, ∀ c : ℂ → ℂ, Continuous c →
      LocallyIntegrable (fun x => c x * (F : ℂ → ℂ) x) volume := by
    intro F c hc'
    have hF : LocallyIntegrable (F : ℂ → ℂ) volume :=
      (Lp.memLp F).locallyIntegrable (by norm_num)
    exact (locallyIntegrable_iff).2 fun K hK =>
      IntegrableOn.continuousOn_mul hc'.continuousOn (hF.integrableOn_isCompact hK) hK
  have key : ∀ᵐ ξ ∂(volume : Measure ℂ), ξ * W ξ = starRingEnd ℂ ξ * H ξ := by
    refine ae_eq_of_integral_contDiff_smul_eq (hLI _ _ continuous_id)
      (hLI _ _ Complex.continuous_conj) fun g hg hgc => ?_
    have hg0 : ContDiff ℝ ∞ fun x => (g x : ℂ) := Complex.ofRealCLM.contDiff.comp hg
    have hgc0 : HasCompactSupport fun x => (g x : ℂ) := hgc.comp_left Complex.ofReal_zero
    set g₀ : 𝓢(ℂ, ℂ) := hgc0.toSchwartzMap hg0
    set χ₁ : 𝓢(ℂ, ℂ) := (hgc0.mul_left (f := fun x : ℂ => x)).toSchwartzMap
      (contDiff_id.mul hg0)
    set χ₂ : 𝓢(ℂ, ℂ) := (hgc0.mul_left (f := fun x : ℂ => starRingEnd ℂ x)).toSchwartzMap
      (Complex.conjCLE.contDiff.mul hg0)
    set Φ := 𝓕 g₀
    set c := (-((π : ℂ) * I))
    have e1 := nodeBel_dbar_fourier g₀ χ₁ (fun x => rfl)
    have e2 := nodeBel_del_fourier g₀ χ₂ (fun x => rfl)
    have f1 : ∀ x, (𝓕 χ₁) x = c⁻¹ * nodeBel_dbar Φ x := by
      intro x; rw [e1, smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ nodeBel_piI_neg_ne,
        one_mul]
    have f2 : ∀ x, (𝓕 χ₂) x = c⁻¹ * nodeBel_del Φ x := by
      intro x; rw [e2, smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ nodeBel_piI_neg_ne,
        one_mul]
    have lhs : ∫ x, g x • (x * W x) = c⁻¹ * ∫ x, nodeBel_del Φ x * h x := by
      calc ∫ x, g x • (x * W x) = ∫ x, χ₁ x • W x := by
            congr 1; ext x
            rw [smul_eq_mul, Complex.real_smul]
            change (g x : ℂ) * (x * W x) = (x * (g x : ℂ)) * W x
            ring
        _ = ∫ x, (𝓕 χ₁) x • (wL : ℂ → ℂ) x := nodeBel_pair wL χ₁
        _ = ∫ x, c⁻¹ * (nodeBel_dbar Φ x * nodeBel_delF u x) := by
            refine integral_congr_ae ?_
            filter_upwards [wm.coeFn_toLp] with x hx
            rw [hx, f1, smul_eq_mul, mul_assoc]
        _ = c⁻¹ * -∫ x, nodeBel_del (nodeBel_dbar Φ) x * u x := by
            rw [integral_const_mul, nodeBel_ibp_del _ hu]
        _ = c⁻¹ * ∫ x, nodeBel_del Φ x * nodeBel_dbarF u x := by
            rw [nodeBel_del_dbar_comm, nodeBel_ibp_dbar _ hu]
        _ = c⁻¹ * ∫ x, nodeBel_del Φ x * h x := by
            simp only [u, nodeBel_dbarF_cauchyT hh hc]
    have rhs : ∫ x, g x • (starRingEnd ℂ x * H x) = c⁻¹ * ∫ x, nodeBel_del Φ x * h x := by
      calc ∫ x, g x • (starRingEnd ℂ x * H x) = ∫ x, χ₂ x • H x := by
            congr 1; ext x
            rw [smul_eq_mul, Complex.real_smul]
            change (g x : ℂ) * (starRingEnd ℂ x * H x) = (starRingEnd ℂ x * (g x : ℂ)) * H x
            ring
        _ = ∫ x, (𝓕 χ₂) x • (hL : ℂ → ℂ) x := nodeBel_pair hL χ₂
        _ = ∫ x, c⁻¹ * (nodeBel_del Φ x * h x) := by
            refine integral_congr_ae ?_
            filter_upwards [hm.coeFn_toLp] with x hx
            rw [hx, f2, smul_eq_mul, mul_assoc]
        _ = c⁻¹ * ∫ x, nodeBel_del Φ x * h x := integral_const_mul _ _
    rw [lhs, rhs]
  have hF : 𝓕 wL = nodeBel_Msym (𝓕 hL) := by
    rw [nodeBel_Msym_apply]
    apply Lp.ext
    filter_upwards [nodeBel_M_ae nodeBel_symL (𝓕 hL), nodeBel_symL_ae, key,
      nodeBel_ae_ne_zero] with ξ h1 h2 h3 h4
    rw [h1, h2]
    change W ξ = nodeBel_sym ξ * H ξ
    rw [nodeBel_sym]
    field_simp
    rw [mul_comm, h3]
  rw [nodeBel_B_apply, ← hF, FourierTransform.fourierInv_fourier_eq]

/-! ## The normalized ψ solves the Beltrami equation -/

lemma nodeBel_delF_id_add {T : ℂ → ℂ} (hT : Differentiable ℝ T) (z : ℂ) :
    nodeBel_delF (fun z => z + T z) z = 1 + nodeBel_delF T z := by
  have hd : fderiv ℝ (fun z => z + T z) z = ContinuousLinearMap.id ℝ ℂ + fderiv ℝ T z :=
    ((hasFDerivAt_id z).add (hT z).hasFDerivAt).fderiv
  rw [nodeBel_delF, nodeBel_delF, hd]
  simp only [add_apply, ContinuousLinearMap.id_apply]
  linear_combination (-(1 / 2 : ℂ)) * Complex.I_mul_I

variable {s : ℝ≥0} {μ : 𝓢(ℂ, ℂ)}

/-- **ψ = z + Ch̃ solves the Beltrami equation** ∂̄ψ = μ ∂ψ at every point, with
∂ψ = 1 + ∂(Ch̃) and ∂(Ch̃) = Bh̃ in L² (s > 2, μ compactly supported and small). -/
theorem nodeBel_psi_beltrami_partial (hs : 2 < (s : ℝ)) (hμ : HasCompactSupport μ)
    (hK : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1) :
    (∀ z, nodeBel_delF (fun z => z + cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hsol s μ)) z) z
        = 1 + nodeBel_delF (cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hsol s μ))) z) ∧
      (nodeBel_B (nodeBel_real s (nodeBel_hsol s μ)) : ℂ → ℂ) =ᵐ[volume]
        nodeBel_delF (cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hsol s μ))) ∧
      ∀ z, nodeBel_dbarF (fun z => z + cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hsol s μ)) z) z
        = μ z * nodeBel_delF
          (fun z => z + cauchyT nodeBel_Jc (nodeBel_rep s (nodeBel_hsol s μ)) z) z := by
  set r := nodeBel_rep s (nodeBel_hsol s μ)
  obtain ⟨hC, hae, -, hc, -, hdb⟩ := nodeBel_psi_partial hs hμ hK
  have hT : Differentiable ℝ (cauchyT nodeBel_Jc r) :=
    fun z => (hasFDerivAt_cauchyT hC hc z).differentiableAt
  have h1 : ∀ z, nodeBel_delF (fun z => z + cauchyT nodeBel_Jc r z) z =
      1 + nodeBel_delF (cauchyT nodeBel_Jc r) z := nodeBel_delF_id_add hT
  set hm := hC.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc
  have hreal : nodeBel_real s (nodeBel_hsol s μ) = hm.toLp r := by
    apply Lp.ext
    exact hae.trans hm.coeFn_toLp.symm
  have h2 : (nodeBel_B (nodeBel_real s (nodeBel_hsol s μ)) : ℂ → ℂ) =ᵐ[volume]
      nodeBel_delF (cauchyT nodeBel_Jc r) := by
    rw [hreal, nodeBel_B_cauchyT_partial hC hc]
    exact MemLp.coeFn_toLp _
  refine ⟨h1, h2, fun z => ?_⟩
  have hw : Continuous (nodeBel_delF (cauchyT nodeBel_Jc r)) := by
    rw [show nodeBel_delF (cauchyT nodeBel_Jc r) = cauchyT nodeBel_Jc (nodeBel_delF r) from
      funext (nodeBel_delF_cauchyT hC hc)]
    exact nodeBel_continuous_cauchyT (nodeBel_continuous_delF hC)
      (nodeBel_hasCompactSupport_delF hc)
  have hae2 : r =ᵐ[volume] fun x => μ x + μ x * nodeBel_delF (cauchyT nodeBel_Jc r) x := by
    filter_upwards [hae, h2, nodeBel_beltrami_ae_partial hK] with x e1 e2 e3
    change nodeBel_rep s (nodeBel_hsol s μ) x = _
    rw [← e1, e3, e2]
  have hall := (Continuous.ae_eq_iff_eq volume hC.continuous
    (μ.continuous.add (μ.continuous.mul hw))).1 hae2
  have hz := congrFun hall z
  rw [← nodeBel_dbar_eq, hdb z, h1 z]
  have hz' : r z = μ z + μ z * nodeBel_delF (cauchyT nodeBel_Jc r) z := hz
  change r z = _
  rw [hz']
  ring

end GWMemoir
