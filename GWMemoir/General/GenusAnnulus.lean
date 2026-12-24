import GWMemoir.General.GenusDuality

/-!
# Closed 1-forms on an annulus in a closed surface

Let `φ` be a holomorphic coordinate of a closed surface `S` with the annulus `{r < |z| < 1}` as
image.  On the domain `N` of `φ` a closed `1`-form is `dG + p dθ`, where `θ = arg φ` and `p` is a
constant (the period along the core circle over `2π`).  Let `B` be a closed form on `S` which is
`d b(log |φ|)` on `N` and `0` off `N`, with `b` non-decreasing, not constant, and constant near the
two ends.  Then `∫_S B ∧ F = C p` with `C > 0`; thus **`∫_S B ∧ F = 0` if and only if `F` is exact on
`N`**.  This is the pairing with the core circle of a neck, which enters the comparison of the
cohomology of a noded surface `S` with that of the glued surface `S_a` (Memoir, Section 2.1).

## Main results

* `exists_angle_decomposition`: `F = dG + p dθ` on `N`.
* `pairForms_neck`: `∫ B ∧ F = C p`, `C > 0` independent of `F`.
* **`pairForms_neck_eq_zero_iff`**: `∫ B ∧ F = 0` if and only if `F` is exact on `N`.
* `exists_neck_profile`: a function `b` with these properties.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. The angle -/

/-- The local angle `arg (z / a)` near `a`. -/
def angleAt (a z : ℂ) : ℝ := (Complex.log (z / a)).im

lemma angleAt_self (a : ℂ) : angleAt a a = 0 := by
  by_cases h : a = 0 <;> simp [angleAt, h]

lemma hasFDerivAt_log_div {a : ℂ} (ha : a ≠ 0) :
    HasFDerivAt (fun z : ℂ => Complex.log (z / a))
      (((ContinuousLinearMap.toSpanSingleton ℂ (1 / a / (a / a))).restrictScalars ℝ : ℂ →L[ℝ] ℂ)) a := by
  have h1 : a / a ∈ Complex.slitPlane := by rw [div_self ha]; exact Complex.one_mem_slitPlane
  exact (((hasDerivAt_id a).div_const a).clog h1).hasFDerivAt.restrictScalars ℝ

/-- Near `a` the logarithms with base points `a` and `b ≈ a` differ by a constant. -/
lemma eventually_log_div {a : ℂ} (ha : a ≠ 0) : ∀ᶠ b in 𝓝 a, ∀ᶠ z in 𝓝 b,
    Complex.log (z / a) = Complex.log (z / b) + Complex.log (b / a) := by
  have hcont : ∀ {u v : ℂ}, v ≠ 0 → ContinuousAt (fun z : ℂ => z / v) u := fun _ =>
    continuousAt_id.div_const _
  have harg : ∀ᶠ w in 𝓝 (1 : ℂ), |Complex.arg w| < Real.pi / 2 ∧ w ≠ 0 := by
    have h1 : ContinuousAt (fun w : ℂ => |Complex.arg w|) 1 :=
      (Complex.continuousAt_arg Complex.one_mem_slitPlane).abs
    refine (h1.eventually (gt_mem_nhds (by simp [Real.pi_pos]))).and (isOpen_ne.mem_nhds one_ne_zero)
  have h1 : ∀ {u : ℂ}, u ≠ 0 → ∀ᶠ z in 𝓝 u, |Complex.arg (z / u)| < Real.pi / 2 ∧ z / u ≠ 0 :=
    fun {u} hu => by
      have h2 := hcont (u := u) hu
      rw [ContinuousAt, div_self hu] at h2
      exact h2.eventually harg
  filter_upwards [h1 ha, isOpen_ne.mem_nhds ha] with b hb hb0
  filter_upwards [h1 hb0] with z hz
  have e : z / a = z / b * (b / a) := by field_simp
  have h3 := abs_lt.1 hz.1
  have h4 := abs_lt.1 hb.1
  rw [e, Complex.log_mul hz.2 hb.2 ⟨by linarith, by linarith⟩]

variable {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ)

include hφ

lemma annulus_areaMD_comp_chart {g : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ} {ζ : X.S} (hζ : ζ ∈ φ.source)
    (hg : HasFDerivAt g L (φ ζ)) (v : E2) :
    differential (fun η => g (φ η)) ζ v = L (X.areaMD φ ζ v) := by
  have h1 := (hg.hasMFDerivAt).comp ζ
    ((hφ.smooth ζ hζ).mdifferentiableAt (by simp)).hasMFDerivAt
  exact congrArg (fun T : E2 →L[ℝ] ℝ => T v) h1.mfderiv

lemma areaMD_chart_injective {ζ : X.S} (hζ : ζ ∈ φ.source) {v : E2} (h : X.areaMD φ ζ v = 0) :
    v = 0 := by
  have h1 := mfderiv_comp ζ ((hφ.smooth_symm _ (φ.map_source hζ)).mdifferentiableAt (by simp))
    ((hφ.smooth ζ hζ).mdifferentiableAt (by simp))
  have h2 : φ.symm ∘ φ =ᶠ[𝓝 ζ] id := by
    filter_upwards [φ.open_source.mem_nhds hζ] with η hη using φ.left_inv hη
  rw [h2.mfderiv_eq, mfderiv_id] at h1
  have h3 := congrArg (fun T : E2 →L[ℝ] E2 => T v) h1
  refine Eq.trans h3 ?_
  let D : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ ζ)
  exact (congrArg D h).trans (map_zero D)

/-- The form `dθ`, `θ = arg φ`. -/
def angleForm (φ : OpenPartialHomeomorph X.S ℂ) (ζ : X.S) : E2 →L[ℝ] ℝ :=
  differential (fun η => angleAt (φ ζ) (φ η)) ζ

lemma angleForm_apply {ζ : X.S} (hζ : ζ ∈ φ.source) (h0 : φ ζ ≠ 0) (v : E2) :
    angleForm φ ζ v = (X.areaMD φ ζ v / φ ζ).im := by
  have h1 := Complex.imCLM.hasFDerivAt.comp (φ ζ) (hasFDerivAt_log_div h0)
  refine (annulus_areaMD_comp_chart hφ hζ h1 v).trans ?_
  simp [div_self h0, div_eq_mul_inv]

lemma differential_log_norm {ζ : X.S} (hζ : ζ ∈ φ.source) (h0 : φ ζ ≠ 0) {b : ℝ → ℝ}
    (hb : DifferentiableAt ℝ b (Real.log ‖φ ζ‖)) (v : E2) :
    differential (fun η => b (Real.log ‖φ η‖)) ζ v =
      deriv b (Real.log ‖φ ζ‖) * (X.areaMD φ ζ v / φ ζ).re := by
  have h1 : HasFDerivAt (fun z : ℂ => Real.log ‖z‖)
      (Complex.reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ
        (1 / φ ζ / (φ ζ / φ ζ))).restrictScalars ℝ : ℂ →L[ℝ] ℂ)) (φ ζ) := by
    refine ((Complex.reCLM.hasFDerivAt.comp (φ ζ) (hasFDerivAt_log_div h0)).add_const
      (Real.log ‖φ ζ‖)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds h0] with z hz
    have hz' : z ≠ 0 := hz
    simp only [comp_apply, Complex.reCLM_apply, Complex.log_re, norm_div]
    rw [Real.log_div (norm_ne_zero_iff.2 hz') (norm_ne_zero_iff.2 h0)]
    ring
  refine (annulus_areaMD_comp_chart hφ hζ (hb.hasDerivAt.comp_hasFDerivAt (φ ζ) h1) v).trans ?_
  simp [div_self h0, div_eq_mul_inv]

lemma eventually_angleAt (h0 : ∀ ζ ∈ φ.source, φ ζ ≠ 0) {ζ : X.S} (hζ : ζ ∈ φ.source) :
    ∀ᶠ ξ in 𝓝 ζ, ∀ᶠ η in 𝓝 ξ, angleAt (φ ζ) (φ η) = angleAt (φ ξ) (φ η) + angleAt (φ ζ) (φ ξ) := by
  filter_upwards [(φ.continuousAt hζ).eventually (eventually_log_div (h0 ζ hζ)),
    φ.open_source.mem_nhds hζ] with ξ h1 h2
  filter_upwards [(φ.continuousAt h2).eventually h1] with η h3
  simp only [angleAt, h3, Complex.add_im]

lemma contMDiffAt_angle (h0 : ∀ ζ ∈ φ.source, φ ζ ≠ 0) {ζ : X.S} (hζ : ζ ∈ φ.source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun η => angleAt (φ ζ) (φ η)) ζ := by
  have h1 : ContDiffAt ℝ ∞ (angleAt (φ ζ)) (φ ζ) := by
    have h2 : ContDiffAt ℂ ∞ (fun z : ℂ => Complex.log (z / φ ζ)) (φ ζ) :=
      (Complex.contDiffAt_log (x := φ ζ / φ ζ) (by
        rw [div_self (h0 ζ hζ)]; exact Complex.one_mem_slitPlane)).comp (f := fun z : ℂ => z / φ ζ) (φ ζ)
          (contDiffAt_id.div_const _)
    exact Complex.imCLM.contDiff.contDiffAt.comp _ (h2.restrict_scalars ℝ)
  exact h1.contMDiffAt.comp ζ (hφ.smooth ζ hζ)

lemma oneSmoothAt_angleForm (h0 : ∀ ζ ∈ φ.source, φ ζ ≠ 0) {ζ : X.S} (hζ : ζ ∈ φ.source) :
    OneSmoothAt (angleForm φ) ζ := by
  refine (primAt_differential (contMDiffAt_angle hφ h0 hζ)).smooth.congr ?_
  filter_upwards [eventually_angleAt hφ h0 hζ] with ξ h1
  refine differential_eq_of_sub ?_
  filter_upwards [h1] with η h2
  rw [h2, h1.self_of_nhds, angleAt_self]; ring

/-! ## 2. The decomposition of a closed form on the annulus -/

/-- **On an annulus a closed form is `dG + p dθ`.** -/
theorem exists_angle_decomposition {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (ht : φ.target = {z | r < ‖z‖ ∧ ‖z‖ < 1}) {F : X.S → X.S → ℝ} (hF : P1utCo F) :
    ∃ (p : ℝ) (G : X.S → ℝ), ∀ ζ ∈ φ.source, ∀ᶠ η in 𝓝 ζ,
      F ζ η - G η - p * angleAt (φ ζ) (φ η) = F ζ ζ - G ζ := by
  classical
  set T : Set ℂ := {w | Real.log r < w.re ∧ w.re < 0} with hT
  have hTo : IsOpen T := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hTc : Convex ℝ T := (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  have hTm : ∀ w, w ∈ T ↔ Complex.exp w ∈ φ.target := fun w => by
    rw [ht]
    change _ ↔ r < ‖Complex.exp w‖ ∧ ‖Complex.exp w‖ < 1
    rw [Complex.norm_exp, Real.exp_lt_one_iff, ← Real.log_lt_iff_lt_exp hr]; rfl
  have hTn : T.Nonempty := by
    refine ⟨((Real.log r / 2 : ℝ) : ℂ), ?_⟩
    have := Real.log_neg hr hr1
    constructor <;> simp <;> linarith
  have : ContractibleSpace T := hTc.contractibleSpace hTn
  have : LocallyPathConnectedSpace T := hTo.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.1 hTc.isPreconnected
  let E : ℂ → X.S := fun w => φ.symm (Complex.exp w)
  have hE : ∀ w ∈ T, ContinuousAt E w := fun w hw =>
    ContinuousAt.comp (g := φ.symm) (φ.continuousAt_symm ((hTm w).1 hw))
      Complex.continuous_exp.continuousAt
  have hEs : ∀ w ∈ T, E w ∈ φ.source := fun w hw => φ.map_target ((hTm w).1 hw)
  have hφE : ∀ w ∈ T, φ (E w) = Complex.exp w := fun w hw => φ.right_inv ((hTm w).1 hw)
  have hEcont : ∀ b : T, ContinuousAt (fun b : T => E b.1) b := fun b =>
    (hE b b.2).comp continuous_subtype_val.continuousAt
  have hco : P1utCo fun a b : T => F (E a) (E b) := fun a => by
    filter_upwards [(hEcont a).eventually (hF (E a))] with b hb
    exact (hEcont b).eventually hb
  obtain ⟨g, hg⟩ := exists_primitive_of_simplyConnected hco
  -- the translation by `2πi`
  let c : ℂ := 2 * Real.pi * Complex.I
  have hcre : c.re = 0 := by simp [c]
  have hcim : c.im = 2 * Real.pi := by simp [c]
  have hTc' : ∀ w, w + c ∈ T ↔ w ∈ T := fun w => by simp [hT, hcre]
  let τ : T → T := fun a => ⟨a.1 + c, (hTc' _).2 a.2⟩
  have hτ : Continuous τ := by
    exact Continuous.subtype_mk (continuous_subtype_val.add continuous_const) _
  have hEτ : ∀ a : T, E (τ a) = E a := fun a => congrArg φ.symm (Complex.exp_periodic a.1)
  have hloc : IsLocallyConstant fun a : T => g (τ a) - g a := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    filter_upwards [hg a, hτ.continuousAt.eventually (hg (τ a))] with b h1 h2
    simp only [id, hEτ] at h1 h2
    linarith
  obtain ⟨a₀⟩ : Nonempty T := hTn.to_subtype
  let P : ℝ := g (τ a₀) - g a₀
  have hP : ∀ a, g (τ a) = g a + P := fun a => by
    have := hloc.apply_eq_of_preconnectedSpace a a₀
    simp only [P]; linarith
  let p : ℝ := P / (2 * Real.pi)
  have hpP : p * (2 * Real.pi) = P := div_mul_cancel₀ _ (by positivity)
  let h : ℂ → ℝ := fun w => if hw : w ∈ T then g ⟨w, hw⟩ - p * w.im else 0
  have hper : Periodic h c := fun w => by
    by_cases hw : w ∈ T
    · have hw' := (hTc' w).2 hw
      simp only [h, dif_pos hw, dif_pos hw']
      have := hP ⟨w, hw⟩
      change g ⟨w + c, hw'⟩ = _ at this
      rw [this, Complex.add_im, hcim, ← hpP]; ring
    · simp only [h, dif_neg hw, dif_neg (mt (hTc' w).1 hw)]
  have h0 : ∀ ζ ∈ φ.source, φ ζ ≠ 0 := fun ζ hζ h1 => by
    have h2 := φ.map_source hζ
    rw [ht, h1] at h2
    have h3 : r < ‖(0 : ℂ)‖ := h2.1
    rw [norm_zero] at h3; linarith
  refine ⟨p, fun ζ => h (Complex.log (φ ζ)), fun ζ hζ => ?_⟩
  set w := Complex.log (φ ζ) with hw
  have hew : Complex.exp w = φ ζ := Complex.exp_log (h0 ζ hζ)
  have hwT : w ∈ T := (hTm w).2 (by rw [hew]; exact φ.map_source hζ)
  let W : X.S → ℂ := fun η => w + Complex.log (φ η / φ ζ)
  have hW : ContinuousAt W ζ := by
    refine continuousAt_const.add (ContinuousAt.clog ((φ.continuousAt hζ).div_const _) ?_)
    rw [div_self (h0 ζ hζ)]; exact Complex.one_mem_slitPlane
  have hWζ : W ζ = w := by simp [W, div_self (h0 ζ hζ)]
  have h1 := hg ⟨w, hwT⟩
  rw [nhds_subtype_eq_comap, eventually_comap] at h1
  rw [ContinuousAt, hWζ] at hW
  have hEw : E w = ζ := by change φ.symm (Complex.exp w) = ζ; rw [hew, φ.left_inv hζ]
  filter_upwards [hW.eventually h1, φ.open_source.mem_nhds hζ] with η h2 hη
  have h3 : Complex.exp (W η) = φ η := by
    rw [Complex.exp_add, hew, Complex.exp_log (div_ne_zero (h0 η hη) (h0 ζ hζ)),
      mul_div_cancel₀ _ (h0 ζ hζ)]
  have hWT : W η ∈ T := (hTm _).2 (by rw [h3]; exact φ.map_source hη)
  have h4 : h (Complex.log (φ η)) = h (W η) := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h3.trans (Complex.exp_log (h0 η hη)).symm)
    rw [hn]; exact (hper.int_mul n _).symm
  have h5 := h2 ⟨W η, hWT⟩ rfl
  have hEW : E (W η) = η := by change φ.symm (Complex.exp (W η)) = η; rw [h3, φ.left_inv hη]
  simp only [id, hEw, hEW] at h5
  have h6 : (W η).im = w.im + angleAt (φ ζ) (φ η) := by simp only [W, angleAt, Complex.add_im]
  change F ζ η - h (Complex.log (φ η)) - p * angleAt (φ ζ) (φ η) = F ζ ζ - h w
  rw [h4]
  simp only [h, dif_pos hWT, dif_pos hwT, h6]
  linarith

/-! ## 3. The pairing with the core circle -/

/-- **`∫ B ∧ F = C p`** for `F = dG + p dθ` on the annulus. -/
theorem pairForms_neck {r s₁ s₂ s₀ : ℝ} (hr : 0 < r) (hrs : Real.log r < s₁)
    (hs2 : s₂ < 0) (h01 : s₁ ≤ s₀) (h02 : s₀ ≤ s₂)
    (ht : φ.target = {z | r < ‖z‖ ∧ ‖z‖ < 1}) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hb0 : ∀ s, 0 ≤ deriv b s) (hbs : ∀ s, s < s₁ ∨ s₂ < s → deriv b s = 0) (hbp : 0 < deriv b s₀)
    {B : X.S → X.S → ℝ} (hB : SmoothCocycle B) (hB0 : ∀ ζ ∉ φ.source, formOf B ζ = 0)
    (hBN : ∀ ζ ∈ φ.source, formOf B ζ = differential (fun η => b (Real.log ‖φ η‖)) ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : X.S → X.S → ℝ), SmoothCocycle F → ∀ (p : ℝ) (G : X.S → ℝ),
      (∀ ζ ∈ φ.source, ∀ᶠ η in 𝓝 ζ, F ζ η - G η - p * angleAt (φ ζ) (φ η) = F ζ ζ - G ζ) →
        pairForms (formOf B) (formOf F) = p * C := by
  have h0 : ∀ ζ ∈ φ.source, φ ζ ≠ 0 := fun ζ hζ h1 => by
    have h2 := φ.map_source hζ
    rw [ht, h1] at h2
    have h3 : r < ‖(0 : ℂ)‖ := h2.1
    rw [norm_zero] at h3; linarith
  -- the closed annulus which carries `B`
  let A : Set ℂ := closedBall 0 (Real.exp s₂) ∩ {z | Real.exp s₁ ≤ ‖z‖}
  have hAc : IsCompact A := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hAt : A ⊆ φ.target := fun z hz => by
    rw [ht]
    have h1 : ‖z‖ ≤ Real.exp s₂ := by simpa using hz.1
    exact ⟨((Real.log_lt_iff_lt_exp hr).1 hrs).trans_le hz.2, h1.trans_lt (Real.exp_lt_one_iff.2 hs2)⟩
  let K : Set X.S := φ.symm '' A
  have hK : IsClosed K := (hAc.image_of_continuousOn (φ.continuousOn_symm.mono hAt)).isClosed
  have hKN : K ⊆ φ.source := by rintro _ ⟨z, hz, rfl⟩; exact φ.map_target (hAt hz)
  have hKm : ∀ ζ ∈ φ.source, s₁ ≤ Real.log ‖φ ζ‖ → Real.log ‖φ ζ‖ ≤ s₂ → ζ ∈ K := fun ζ hζ h1 h2 => by
    have h3 := norm_pos_iff.2 (h0 ζ hζ)
    refine ⟨φ ζ, ⟨?_, (Real.le_log_iff_exp_le h3).1 h1⟩, φ.left_inv hζ⟩
    simpa using (Real.log_le_iff_le_exp h3).1 h2
  have hd : ∀ ζ ∈ φ.source, ∀ v, formOf B ζ v =
      deriv b (Real.log ‖φ ζ‖) * (X.areaMD φ ζ v / φ ζ).re := fun ζ hζ v => by
    rw [hBN ζ hζ]
    exact differential_log_norm hφ hζ (h0 ζ hζ) (hb.differentiable (by simp) _) v
  have hBK : ∀ ζ ∉ K, formOf B ζ = 0 := fun ζ hζ => by
    by_cases h1 : ζ ∈ φ.source
    · have h2 : deriv b (Real.log ‖φ ζ‖) = 0 := by
        by_contra h3
        have h4 := mt (hbs _) h3
        push Not at h4
        exact hζ (hKm ζ h1 h4.1 h4.2)
      ext v
      rw [hd ζ h1 v, h2, zero_mul]; rfl
    · exact hB0 ζ h1
  obtain ⟨χ, hχ, hχ1, hχN, hχI⟩ := p1na_exists_cutoff X hK φ.open_source hKN
  have hlam : ∀ x, OneSmoothAt (fun ζ => χ ζ • angleForm φ ζ) x := fun x => by
    by_cases hx : x ∈ tsupport χ
    · exact (oneSmoothAt_angleForm hφ h0 (hχN hx)).smul_fun (hχ x)
    · refine (primAt_zero x).smooth.congr ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with w hw
      rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]
  refine ⟨pairForms (formOf B) fun ζ => χ ζ • angleForm φ ζ, ?_, fun F hF p G hG => ?_⟩
  · rw [pairForms_eq hB.oneSmoothAt hlam]
    have key : ∀ ζ ∈ φ.source, ∀ v, wedge (formOf B ζ) (χ ζ • angleForm φ ζ) v (X.j.J ζ v) =
        χ ζ * deriv b (Real.log ‖φ ζ‖) * Complex.normSq (X.areaMD φ ζ v / φ ζ) := fun ζ hζ v => by
      have h1 : X.areaMD φ ζ (X.j.J ζ v) / φ ζ = Complex.I * (X.areaMD φ ζ v / φ ζ) := by
        rw [hφ.holo ζ hζ v, mul_div_assoc]
      rw [wedge_apply, _root_.smul_apply, _root_.smul_apply, hd ζ hζ, hd ζ hζ,
        angleForm_apply hφ hζ (h0 ζ hζ), angleForm_apply hφ hζ (h0 ζ hζ), h1, Complex.normSq_apply]
      simp only [smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    have hs₀t : (Real.exp s₀ : ℂ) ∈ φ.target := hAt ⟨by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 h02, by
      change Real.exp s₁ ≤ ‖((Real.exp s₀ : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 h01⟩
    set ζ₀ := φ.symm (Real.exp s₀ : ℂ) with hζ₀
    have h1 : ζ₀ ∈ φ.source := φ.map_target hs₀t
    have h2 : Real.log ‖φ ζ₀‖ = s₀ := by
      rw [hζ₀, φ.right_inv hs₀t, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.log_exp]
    refine integral₂_pos _ (fun ζ v => ?_) (z₀ := ζ₀) fun v hv => ?_
    · change 0 ≤ wedge (formOf B ζ) (χ ζ • angleForm φ ζ) v (X.j.J ζ v)
      by_cases hζ : ζ ∈ φ.source
      · rw [key ζ hζ]
        exact mul_nonneg (mul_nonneg (hχI ζ).1 (hb0 _)) (Complex.normSq_nonneg _)
      · rw [hB0 ζ hζ]; simp
    · change 0 < wedge (formOf B ζ₀) (χ ζ₀ • angleForm φ ζ₀) v (X.j.J ζ₀ v)
      rw [key ζ₀ h1, h2, (hχ1 ζ₀ (hKm ζ₀ h1 (by rwa [h2]) (by rwa [h2]))).self_of_nhds, one_mul]
      refine mul_pos hbp (Complex.normSq_pos.2 (div_ne_zero (fun h3 => hv ?_) (h0 _ h1)))
      exact areaMD_chart_injective hφ h1 h3
  · -- `F = d(χ G) + p χ dθ` on `K`
    let k : X.S → ℝ := fun ζ => χ ζ * G ζ
    have hGs : ∀ ζ ∈ φ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ G ζ ∧
        formOf F ζ = differential G ζ + p • angleForm φ ζ := fun ζ hζ => by
      have h1 : G =ᶠ[𝓝 ζ] fun η => F ζ η - p * angleAt (φ ζ) (φ η) + (G ζ - F ζ ζ) := by
        filter_upwards [hG ζ hζ] with η hη
        linarith
      have h2 := contMDiffAt_angle hφ h0 hζ
      have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ G ζ :=
        (((hF.2 ζ).sub (contMDiffAt_const.mul h2)).add contMDiffAt_const).congr_of_eventuallyEq h1
      refine ⟨h3, ?_⟩
      have h4 : formOf F ζ = differential (fun η => G η + p * angleAt (φ ζ) (φ η)) ζ := by
        refine differential_eq_of_sub ?_
        filter_upwards [hG ζ hζ] with η hη
        rw [angleAt_self]; linarith
      rw [h4]
      exact ((h3.mdifferentiableAt (by simp)).hasMFDerivAt.add
        ((h2.mdifferentiableAt (by simp)).hasMFDerivAt.const_smul p)).mfderiv
    have hk : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ k := fun x => by
      by_cases hx : x ∈ tsupport χ
      · exact (hχ x).mul (hGs x (hχN hx)).1
      · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with w hw
        simp only [k, image_eq_zero_of_notMem_tsupport hw, zero_mul]
    have hds : ∀ x, OneSmoothAt (differential k) x := fun x => (primAt_differential (hk x)).smooth
    have e1 : pairForms (formOf B) (formOf F) =
        pairForms (formOf B) (fun ζ => differential k ζ + p • χ ζ • angleForm φ ζ) := by
      refine congrArg X.surfaceIntegral (funext fun ζ => ?_)
      by_cases hζ : ζ ∈ K
      · have h1 : differential k ζ = differential G ζ := differential_congr (by
          filter_upwards [hχ1 ζ hζ] with w hw
          simp only [k, hw, one_mul])
        change _ = wedge (formOf B ζ) (differential k ζ + p • χ ζ • angleForm φ ζ)
        rw [h1, (hχ1 ζ hζ).self_of_nhds, one_smul, (hGs ζ (hKN hζ)).2]
      · rw [hBK ζ hζ]; ext v w; simp
    rw [e1, pairForms_add_right hB.oneSmoothAt hds
      (fun x => (hlam x).smul_fun (f := fun _ => p) contMDiffAt_const),
      pairForms_smul_right hB.oneSmoothAt hlam, pairForms_swap hds hB.oneSmoothAt,
      pairForms_differential hk (θ := 0) (isPrimitive_iff.2 fun z => hB.primAt z)]
    have h3 : mulForm k hk (0 : closedTwoForms E2 X.S) = 0 :=
      Subtype.ext (funext fun z => smul_zero _)
    rw [h3, map_zero, neg_zero, neg_zero, zero_add]

/-- **`∫ B ∧ F = 0` if and only if `F` is exact on the annulus.** -/
theorem pairForms_neck_eq_zero_iff {r s₁ s₂ s₀ : ℝ} (hr : 0 < r) (hrs : Real.log r < s₁)
    (hs2 : s₂ < 0) (h01 : s₁ ≤ s₀) (h02 : s₀ ≤ s₂)
    (ht : φ.target = {z | r < ‖z‖ ∧ ‖z‖ < 1}) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hb0 : ∀ s, 0 ≤ deriv b s) (hbs : ∀ s, s < s₁ ∨ s₂ < s → deriv b s = 0) (hbp : 0 < deriv b s₀)
    {B : X.S → X.S → ℝ} (hB : SmoothCocycle B) (hB0 : ∀ ζ ∉ φ.source, formOf B ζ = 0)
    (hBN : ∀ ζ ∈ φ.source, formOf B ζ = differential (fun η => b (Real.log ‖φ η‖)) ζ)
    {F : X.S → X.S → ℝ} (hF : SmoothCocycle F) :
    pairForms (formOf B) (formOf F) = 0 ↔
      ∃ G : X.S → ℝ, ∀ ζ ∈ φ.source, ∀ᶠ η in 𝓝 ζ, F ζ η - G η = F ζ ζ - G ζ := by
  have hr1 : r < 1 := by
    rw [← Real.log_neg_iff hr]; linarith
  obtain ⟨C, hC, h⟩ := pairForms_neck hφ hr hrs hs2 h01 h02 ht hb hb0 hbs hbp hB hB0 hBN
  constructor
  · intro h1
    obtain ⟨p, G, hG⟩ := exists_angle_decomposition hφ hr hr1 ht hF.1
    have h2 := h F hF p G hG
    rw [h1] at h2
    have h3 : p = 0 := (mul_eq_zero.1 h2.symm).resolve_right hC.ne'
    refine ⟨G, fun ζ hζ => ?_⟩
    filter_upwards [hG ζ hζ] with η hη
    rw [h3, zero_mul, sub_zero] at hη
    exact hη
  · rintro ⟨G, hG⟩
    rw [h F hF 0 G fun ζ hζ => by
      filter_upwards [hG ζ hζ] with η hη
      rw [zero_mul, sub_zero]; exact hη, zero_mul]

omit hφ in
/-- A non-decreasing smooth function which is `0` for `s ≤ s₁`, `1` for `s ≥ s₂` and not constant. -/
lemma exists_neck_profile {s₁ s₂ : ℝ} (h : s₁ < s₂) : ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧
    (∀ s, s ≤ s₁ → b s = 0) ∧ (∀ s, s₂ ≤ s → b s = 1) ∧ (∀ s, 0 ≤ deriv b s) ∧
    (∀ s, s < s₁ ∨ s₂ < s → deriv b s = 0) ∧ 0 < deriv b ((s₁ + s₂) / 2) := by
  have hd : 0 < s₂ - s₁ := by linarith
  let b : ℝ → ℝ := fun s => Real.smoothTransition ((s - s₁) / (s₂ - s₁))
  have h1 : ∀ s, s ≤ s₁ → b s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  have h2 : ∀ s, s₂ ≤ s → b s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith))
  refine ⟨b, (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop), h1, h2, fun s => ?_,
    fun s hs => ?_, ?_⟩
  · refine Monotone.deriv_nonneg fun x y hxy => Real.smoothTransition.monotone ?_
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  · rcases hs with hs | hs
    · have : b =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hs] with t ht using h1 t (le_of_lt ht)
      rw [this.deriv_eq, deriv_const]
    · have : b =ᶠ[𝓝 s] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hs] with t ht using h2 t (le_of_lt ht)
      rw [this.deriv_eq, deriv_const]
  · have e : ((s₁ + s₂) / 2 - s₁) / (s₂ - s₁) = 1 / 2 := by field_simp; ring
    obtain ⟨d, hd0, hd1⟩ := Neck.smoothTransition_hasDerivAt_pos (x := 1 / 2) (by norm_num) (by norm_num)
    rw [← e] at hd1
    have h3 : HasDerivAt (fun s => (s - s₁) / (s₂ - s₁)) (1 / (s₂ - s₁)) ((s₁ + s₂) / 2) :=
      ((hasDerivAt_id _).sub_const s₁).div_const _
    have h4 := hd1.comp ((s₁ + s₂) / 2) h3
    have h5 : deriv b ((s₁ + s₂) / 2) = d * (1 / (s₂ - s₁)) := h4.deriv
    rw [h5]; positivity

end GWMemoir.General
