import GWMemoir.AreaHStokes

/-!
# Maps with power decay at a point

The analytic input for Stokes with punctures.  A map `f : F → E` **decays of order `γ` at `y₀`**
(`AreaPDecay f y₀ γ`) if on a punctured ball around `y₀` it is differentiable with
`‖f y - f y₀‖ ≤ C ‖y - y₀‖^γ` and `‖Df(y)‖ ≤ C ‖y - y₀‖^(γ - 1)`.  A map of class `(3, δ₀)` at a
nodal point decays in this sense with `γ = δ₀ / 2π` (`GWMemoir.AreaPSobolev`); it need not be
differentiable at `y₀` itself.

* `AreaPDecay.congr`, `areaPDecay_const`: local and trivial cases.
* **`AreaPDecay.comp`**: the decay is invariant under a change of coordinates `τ` of class `C¹`
  with a `C¹` left inverse (for `0 < γ ≤ 1`).
* `areaP_integrableOn_rpow`: `‖y - y₀‖^(2γ - 2)` is integrable on balls of `ℝ²` for `γ > 0`.
* `areaPPsi`, `areaPPsiS`: a bump `ψ` (`1` on `‖z‖ ≤ 1/2`, `0` for `‖z‖ ≥ 1`) and its
  rescaling `ψ((y - y₀)/ε)`, with `‖Dψ_ε‖ ≤ M/ε` supported in `‖y - y₀‖ ≤ ε`.
* **`areaP_cut_fderiv_le`**: for `V` decaying of order `γ` at `y₀`, the cut-off map
  `V_ε = V + ψ_ε (V(y₀) - V)` satisfies `‖DV_ε(y)‖ ≤ (2 + M) C ‖y - y₀‖^(γ - 1)` uniformly
  in `ε`.
-/

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory

noncomputable section

namespace GWMemoir

section Decay

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Power decay of order `γ` at `y₀`**: on a punctured ball around `y₀`, `f` is differentiable,
`‖f y - f y₀‖ ≤ C ‖y - y₀‖^γ` and `‖Df(y)‖ ≤ C ‖y - y₀‖^(γ - 1)`. -/
def AreaPDecay (f : F → E) (y₀ : F) (γ : ℝ) : Prop :=
  ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ y, y ≠ y₀ → ‖y - y₀‖ < r →
    DifferentiableAt ℝ f y ∧ ‖f y - f y₀‖ ≤ C * ‖y - y₀‖ ^ γ ∧
      ‖fderiv ℝ f y‖ ≤ C * ‖y - y₀‖ ^ (γ - 1)

/-- Power decay of some order `γ ∈ (0, 1]`. -/
def AreaPDecayAt (f : F → E) (y₀ : F) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ AreaPDecay f y₀ γ

lemma areaPDecay_const (c : E) (y₀ : F) (γ : ℝ) : AreaPDecay (fun _ : F => c) y₀ γ :=
  ⟨0, 1, le_rfl, one_pos, fun y _ _ => ⟨differentiableAt_const c, by simp, by simp⟩⟩

lemma areaPDecayAt_const (c : E) (y₀ : F) : AreaPDecayAt (fun _ : F => c) y₀ :=
  ⟨1, one_pos, le_rfl, areaPDecay_const c y₀ 1⟩

lemma AreaPDecay.congr {f g : F → E} {y₀ : F} {γ : ℝ} (hf : AreaPDecay f y₀ γ)
    (h : f =ᶠ[𝓝 y₀] g) : AreaPDecay g y₀ γ := by
  obtain ⟨C, r, hC, hr, hf⟩ := hf
  obtain ⟨r', hr', hb⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine ⟨C, min r r', hC, lt_min hr hr', fun y hy hyr => ?_⟩
  have hyr' : ‖y - y₀‖ < r' := hyr.trans_le (min_le_right _ _)
  have hloc : f =ᶠ[𝓝 y] g := by
    have hmem : Metric.ball y₀ r' ∈ 𝓝 y :=
      Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_eq_norm]; exact hyr')
    filter_upwards [hmem] with z hz using hb z hz
  obtain ⟨h1, h2, h3⟩ := hf y hy (hyr.trans_le (min_le_left _ _))
  refine ⟨h1.congr_of_eventuallyEq hloc.symm, ?_, ?_⟩
  · rw [← hloc.eq_of_nhds, ← h.eq_of_nhds]; exact h2
  · rw [← hloc.fderiv_eq]; exact h3

lemma AreaPDecayAt.congr {f g : F → E} {y₀ : F} (hf : AreaPDecayAt f y₀)
    (h : f =ᶠ[𝓝 y₀] g) : AreaPDecayAt g y₀ :=
  let ⟨γ, h0, h1, hd⟩ := hf; ⟨γ, h0, h1, hd.congr h⟩

/-- **Change of coordinates**: power decay of order `γ ∈ (0, 1]` is preserved under composition
with a map `τ` of class `C¹` that has a `C¹` left inverse `σ` near the point. -/
theorem AreaPDecay.comp {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f : F → E} {y₀ : F} {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hf : AreaPDecay f y₀ γ)
    {τ : F' → F} {σ : F → F'} {w₀ : F'} (hτ : ContDiffAt ℝ 1 τ w₀) (hσ : ContDiffAt ℝ 1 σ y₀)
    (h0 : τ w₀ = y₀) (hστ : ∀ᶠ w in 𝓝 w₀, σ (τ w) = w) :
    AreaPDecay (f ∘ τ) w₀ γ := by
  obtain ⟨C, r, hC, hr, hf⟩ := hf
  obtain ⟨K, t, ht, hK⟩ := hτ.exists_lipschitzOnWith
  obtain ⟨K', t', ht', hK'⟩ := hσ.exists_lipschitzOnWith
  set M : ℝ := ‖fderiv ℝ τ w₀‖ + 1 with hM
  have hd1 : ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℝ τ w :=
    (hτ.eventually (by simp)).mono fun w hw => hw.differentiableAt one_ne_zero
  have hd2 : ∀ᶠ w in 𝓝 w₀, ‖fderiv ℝ τ w‖ < M :=
    (hτ.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  have ht'' : ∀ᶠ w in 𝓝 w₀, τ w ∈ t' := by
    have : t' ∈ 𝓝 (τ w₀) := by rw [h0]; exact ht'
    exact hτ.continuousAt.preimage_mem_nhds this
  have hr' : ∀ᶠ w in 𝓝 w₀, ‖τ w - y₀‖ < r := by
    have hc : Tendsto (fun w => ‖τ w - y₀‖) (𝓝 w₀) (𝓝 ‖τ w₀ - y₀‖) :=
      (hτ.continuousAt.sub continuousAt_const).norm
    rw [h0, sub_self, norm_zero] at hc
    exact hc.eventually (gt_mem_nhds hr)
  have hall := (((((hd1.and hd2).and ht'').and hr').and hστ).and ht)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hall
  have hw₀σ : σ y₀ = w₀ := by rw [← h0]; exact hστ.self_of_nhds
  have hy₀t' : y₀ ∈ t' := mem_of_mem_nhds ht'
  have hw₀t : w₀ ∈ t := mem_of_mem_nhds ht
  refine ⟨max (C * (K : ℝ) ^ γ) (C * M * ((K' : ℝ) ^ (γ - 1))⁻¹), ε,
    le_max_of_le_left (mul_nonneg hC (Real.rpow_nonneg (NNReal.coe_nonneg K) _)), hε,
    fun w hw hwε => ?_⟩
  have hwb : w ∈ Metric.ball w₀ ε := by rw [Metric.mem_ball, dist_eq_norm]; exact hwε
  obtain ⟨⟨⟨⟨⟨hdw, hMw⟩, hwt'⟩, hwr⟩, hσw⟩, hwt⟩ := hball w hwb
  set a := ‖w - w₀‖ with ha
  set b := ‖τ w - y₀‖ with hb
  have ha0 : 0 < a := norm_pos_iff.2 (sub_ne_zero.2 hw)
  have hab : b ≤ K * a := by
    have := hK.norm_sub_le hwt hw₀t
    rwa [h0] at this
  have hba : a ≤ K' * b := by
    have := hK'.norm_sub_le hwt' hy₀t'
    rwa [hσw, hw₀σ] at this
  have hb0 : 0 < b := by
    by_contra hneg
    have hb0' : b = 0 := le_antisymm (not_lt.1 hneg) (norm_nonneg _)
    rw [hb0', mul_zero] at hba
    linarith
  have hK'0 : 0 < (K' : ℝ) := by
    by_contra hneg
    have : (K' : ℝ) = 0 := le_antisymm (not_lt.1 hneg) K'.2
    rw [this, zero_mul] at hba
    linarith
  have hτw : τ w ≠ y₀ := fun h => by rw [hb, h, sub_self, norm_zero] at hb0; exact lt_irrefl _ hb0
  obtain ⟨hf1, hf2, hf3⟩ := hf (τ w) hτw hwr
  have hdiff : DifferentiableAt ℝ (f ∘ τ) w := hf1.comp w hdw
  refine ⟨hdiff, ?_, ?_⟩
  · simp only [Function.comp_apply, h0]
    refine hf2.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hab hγ.le)
      hC).trans ?_)
    rw [Real.mul_rpow (NNReal.coe_nonneg K) ha0.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha0.le _)
  · rw [fderiv_comp w hf1 hdw]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hb' : a / K' ≤ b := by rw [div_le_iff₀ hK'0]; linarith
    have hpow : b ^ (γ - 1) ≤ (a / K') ^ (γ - 1) :=
      Real.rpow_le_rpow_of_nonpos (div_pos ha0 hK'0) hb' (by linarith)
    rw [Real.div_rpow ha0.le hK'0.le] at hpow
    have hM0 : 0 ≤ M := by positivity
    calc ‖fderiv ℝ f (τ w)‖ * ‖fderiv ℝ τ w‖ ≤ (C * b ^ (γ - 1)) * M :=
          mul_le_mul hf3 hMw.le (norm_nonneg _) (mul_nonneg hC (Real.rpow_nonneg hb0.le _))
      _ ≤ (C * (a ^ (γ - 1) / (K' : ℝ) ^ (γ - 1))) * M := by gcongr
      _ = C * M * ((K' : ℝ) ^ (γ - 1))⁻¹ * a ^ (γ - 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ha0.le _)

lemma AreaPDecayAt.comp {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f : F → E} {y₀ : F} (hf : AreaPDecayAt f y₀)
    {τ : F' → F} {σ : F → F'} {w₀ : F'} (hτ : ContDiffAt ℝ 1 τ w₀) (hσ : ContDiffAt ℝ 1 σ y₀)
    (h0 : τ w₀ = y₀) (hστ : ∀ᶠ w in 𝓝 w₀, σ (τ w) = w) : AreaPDecayAt (f ∘ τ) w₀ :=
  let ⟨γ, hγ, hγ1, hd⟩ := hf; ⟨γ, hγ, hγ1, hd.comp hγ hγ1 hτ hσ h0 hστ⟩

end Decay

/-! ## The integrable bound -/

/-- `‖y - y₀‖^(2γ - 2)` is integrable on every ball of `ℝ²` for `γ > 0`. -/
lemma areaP_integrableOn_rpow {γ : ℝ} (hγ : 0 < γ) (A : ℝ) (y₀ : E2) (r : ℝ) :
    IntegrableOn (fun y : E2 => A * ‖y - y₀‖ ^ (2 * γ - 2)) (Metric.ball y₀ r) := by
  have hdim : Module.finrank ℝ E2 = 2 := by simp
  have h0 : IntegrableOn (fun z : E2 => A * ‖z‖ ^ (2 * γ - 2)) (Metric.ball 0 r) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := |A|) (α := 2 - 2 * γ)
      (by rw [hdim]; norm_num) (by rw [hdim]; push_cast; linarith) (ae_of_all _ fun z => ?_)
      ((continuous_norm.measurable.pow_const _).const_mul A).aestronglyMeasurable
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact le_of_eq (by congr 2; ring)
  rw [← integrable_indicator_iff Metric.isOpen_ball.measurableSet] at h0 ⊢
  have h1 := h0.comp_sub_right y₀
  refine h1.congr (ae_of_all _ fun y => ?_)
  simp only [indicator, Metric.mem_ball, dist_eq_norm, sub_zero]

/-! ## A bump and its rescaling -/

/-- The fixed bump on `ℝ²`: `1` on `‖z‖ ≤ 1/2`, support `‖z‖ < 1`. -/
def areaPBump : ContDiffBump (0 : E2) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The bump `ψ`. -/
def areaPPsi : E2 → ℝ := areaPBump

lemma areaPPsi_contDiff : ContDiff ℝ ∞ areaPPsi := areaPBump.contDiff

lemma areaPPsi_nonneg (z : E2) : 0 ≤ areaPPsi z := areaPBump.nonneg

lemma areaPPsi_le_one (z : E2) : areaPPsi z ≤ 1 := areaPBump.le_one

lemma areaPPsi_eq_one {z : E2} (hz : ‖z‖ ≤ 1 / 2) : areaPPsi z = 1 :=
  areaPBump.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hz)

lemma areaPPsi_eq_zero {z : E2} (hz : 1 ≤ ‖z‖) : areaPPsi z = 0 := by
  apply Function.notMem_support.1
  rw [areaPPsi, areaPBump.support_eq, mem_ball_zero_iff, not_lt]
  exact hz

lemma areaPPsi_tsupport : tsupport areaPPsi = Metric.closedBall 0 1 := areaPBump.tsupport_eq

lemma areaPPsi_fderiv_eq_zero {z : E2} (hz : 1 < ‖z‖) : fderiv ℝ areaPPsi z = 0 := by
  by_contra h
  have := support_fderiv_subset ℝ h
  rw [areaPPsi_tsupport, mem_closedBall_zero_iff] at this
  linarith

/-- A bound `M` for `‖Dψ‖`. -/
lemma exists_areaPPsi_fderiv_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖fderiv ℝ areaPPsi z‖ ≤ M := by
  have hc : Continuous (fderiv ℝ areaPPsi) := areaPPsi_contDiff.continuous_fderiv (by simp)
  have hs : HasCompactSupport (fderiv ℝ areaPPsi) :=
    (HasCompactSupport.intro (isCompact_closedBall (0 : E2) 1) fun z hz => by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      exact areaPPsi_eq_zero hz.le).fderiv (𝕜 := ℝ)
  obtain ⟨M, hM⟩ := hc.norm.bounded_above_of_compact_support hs.norm
  exact ⟨max M 0, le_max_right _ _, fun z => (by simpa using hM z : ‖fderiv ℝ areaPPsi z‖ ≤ M).trans
    (le_max_left _ _)⟩

/-- The rescaled bump `ψ_ε(y) = ψ((y - y₀)/ε)`. -/
def areaPPsiS (ε : ℝ) (y₀ y : E2) : ℝ := areaPPsi (ε⁻¹ • (y - y₀))

lemma areaPPsiS_contDiff (ε : ℝ) (y₀ : E2) : ContDiff ℝ ∞ (areaPPsiS ε y₀) :=
  areaPPsi_contDiff.comp ((contDiff_id.sub contDiff_const).const_smul ε⁻¹)

lemma areaPPsiS_eq_one {ε : ℝ} (hε : 0 < ε) {y₀ y : E2} (hy : ‖y - y₀‖ ≤ ε / 2) :
    areaPPsiS ε y₀ y = 1 := by
  apply areaPPsi_eq_one
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε, inv_mul_le_iff₀ hε]
  linarith

lemma areaPPsiS_eq_zero {ε : ℝ} (hε : 0 < ε) {y₀ y : E2} (hy : ε ≤ ‖y - y₀‖) :
    areaPPsiS ε y₀ y = 0 := by
  apply areaPPsi_eq_zero
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε, le_inv_mul_iff₀ hε]
  linarith

lemma areaPPsiS_hasFDerivAt (ε : ℝ) (y₀ y : E2) :
    HasFDerivAt (areaPPsiS ε y₀) ((fderiv ℝ areaPPsi (ε⁻¹ • (y - y₀))).comp
      (ε⁻¹ • ContinuousLinearMap.id ℝ E2)) y := by
  have hψ : HasFDerivAt areaPPsi (fderiv ℝ areaPPsi (ε⁻¹ • (y - y₀))) (ε⁻¹ • (y - y₀)) :=
    (areaPPsi_contDiff.differentiable (by simp) _).hasFDerivAt
  have hl : HasFDerivAt (fun y : E2 => ε⁻¹ • (y - y₀)) (ε⁻¹ • ContinuousLinearMap.id ℝ E2) y := by
    exact ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const y₀).const_smul ε⁻¹
  exact hψ.comp y hl

lemma areaPPsiS_fderiv_le {ε : ℝ} (hε : 0 < ε) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ areaPPsi z‖ ≤ M) (y₀ y : E2) :
    ‖fderiv ℝ (areaPPsiS ε y₀) y‖ ≤ M * ε⁻¹ := by
  rw [(areaPPsiS_hasFDerivAt ε y₀ y).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖ε⁻¹ • ContinuousLinearMap.id ℝ E2‖ ≤ ε⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  exact mul_le_mul (hM _) h1 (norm_nonneg _) ((norm_nonneg _).trans (hM 0))

lemma areaPPsiS_fderiv_eq_zero {ε : ℝ} (hε : 0 < ε) {y₀ y : E2} (hy : ε < ‖y - y₀‖) :
    fderiv ℝ (areaPPsiS ε y₀) y = 0 := by
  rw [(areaPPsiS_hasFDerivAt ε y₀ y).fderiv, areaPPsi_fderiv_eq_zero, ContinuousLinearMap.zero_comp]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε, lt_inv_mul_iff₀ hε]
  linarith

lemma areaPPsiS_nonneg (ε : ℝ) (y₀ y : E2) : 0 ≤ areaPPsiS ε y₀ y := areaPPsi_nonneg _

lemma areaPPsiS_le_one (ε : ℝ) (y₀ y : E2) : areaPPsiS ε y₀ y ≤ 1 := areaPPsi_le_one _

/-! ## The cut-off map -/

section Cut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cut-off map `V_ε = V + ψ_ε (V(y₀) - V)`, equal to `V(y₀)` near `y₀`. -/
def areaPCut (ε : ℝ) (y₀ : E2) (V : E2 → E) (y : E2) : E :=
  V y + areaPPsiS ε y₀ y • (V y₀ - V y)

lemma areaPCut_hasFDerivAt (ε : ℝ) (y₀ : E2) {V : E2 → E} {y : E2}
    (hV : DifferentiableAt ℝ V y) :
    HasFDerivAt (areaPCut ε y₀ V) (fderiv ℝ V y + (areaPPsiS ε y₀ y • (-fderiv ℝ V y) +
      (fderiv ℝ (areaPPsiS ε y₀) y).smulRight (V y₀ - V y))) y := by
  have h1 := hV.hasFDerivAt
  have h2 : HasFDerivAt (fun y => V y₀ - V y) (-fderiv ℝ V y) y := by
    simpa using h1.const_sub (V y₀)
  have h3 := ((areaPPsiS_contDiff ε y₀).differentiable (by simp) y).hasFDerivAt.smul h2
  exact h1.add h3

lemma norm_areaPCut_le (ε : ℝ) (y₀ : E2) (V : E2 → E) (y : E2) :
    ‖areaPCut ε y₀ V y‖ ≤ ‖V y‖ + ‖V y₀ - V y‖ := by
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (areaPPsiS_nonneg _ _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (areaPPsiS_le_one _ _ _)

/-- **The derivative of the cut-off map**, uniformly in `ε`: for `V` decaying of order `γ`
at `y₀` (constant `C`, radius `r`) and `‖Dψ‖ ≤ M`,
`‖DV_ε(y)‖ ≤ (2 + M) C ‖y - y₀‖^(γ - 1)` on the punctured ball. -/
theorem areaP_cut_fderiv_le {V : E2 → E} {y₀ : E2} {γ C r : ℝ} (hC : 0 ≤ C)
    (hV : ∀ y, y ≠ y₀ → ‖y - y₀‖ < r →
      DifferentiableAt ℝ V y ∧ ‖V y - V y₀‖ ≤ C * ‖y - y₀‖ ^ γ ∧
        ‖fderiv ℝ V y‖ ≤ C * ‖y - y₀‖ ^ (γ - 1))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z, ‖fderiv ℝ areaPPsi z‖ ≤ M) {ε : ℝ} (hε : 0 < ε)
    {y : E2} (hy : y ≠ y₀) (hyr : ‖y - y₀‖ < r) :
    DifferentiableAt ℝ (areaPCut ε y₀ V) y ∧
      ‖fderiv ℝ (areaPCut ε y₀ V) y‖ ≤ (2 + M) * C * ‖y - y₀‖ ^ (γ - 1) := by
  obtain ⟨hd, hv, hD⟩ := hV y hy hyr
  have hF := areaPCut_hasFDerivAt ε y₀ hd
  refine ⟨hF.differentiableAt, ?_⟩
  rw [hF.fderiv]
  set d := ‖y - y₀‖ with hdd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have hpow : 0 ≤ d ^ (γ - 1) := Real.rpow_nonneg hd0.le _
  have hψ := areaPPsiS_le_one ε y₀ y
  have hψ0 := areaPPsiS_nonneg ε y₀ y
  have t1 : ‖areaPPsiS ε y₀ y • (-fderiv ℝ V y)‖ ≤ C * d ^ (γ - 1) := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hψ0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hψ).trans hD
  have t2 : ‖(fderiv ℝ (areaPPsiS ε y₀) y).smulRight (V y₀ - V y)‖ ≤ M * C * d ^ (γ - 1) := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_sub_rev]
    by_cases hyε : ε < d
    · rw [areaPPsiS_fderiv_eq_zero hε hyε, norm_zero, zero_mul]
      positivity
    · push Not at hyε
      have hγ : d ^ γ = d * d ^ (γ - 1) := by
        have e := Real.rpow_add hd0 1 (γ - 1)
        rw [Real.rpow_one] at e
        rw [← e]; congr 1; ring
      calc ‖fderiv ℝ (areaPPsiS ε y₀) y‖ * ‖V y - V y₀‖ ≤ (M * ε⁻¹) * (C * d ^ γ) :=
            mul_le_mul (areaPPsiS_fderiv_le hε hM y₀ y) hv (norm_nonneg _)
              (mul_nonneg hM0 (inv_nonneg.2 hε.le))
        _ = M * C * d ^ (γ - 1) * (d / ε) := by rw [hγ]; field_simp
        _ ≤ M * C * d ^ (γ - 1) * 1 := by
            gcongr
            rw [div_le_one hε]; exact hyε
        _ = M * C * d ^ (γ - 1) := mul_one _
  calc ‖fderiv ℝ V y + (areaPPsiS ε y₀ y • (-fderiv ℝ V y) +
        (fderiv ℝ (areaPPsiS ε y₀) y).smulRight (V y₀ - V y))‖
      ≤ ‖fderiv ℝ V y‖ + (‖areaPPsiS ε y₀ y • (-fderiv ℝ V y)‖ +
        ‖(fderiv ℝ (areaPPsiS ε y₀) y).smulRight (V y₀ - V y)‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ C * d ^ (γ - 1) + (C * d ^ (γ - 1) + M * C * d ^ (γ - 1)) := by gcongr
    _ = (2 + M) * C * d ^ (γ - 1) := by ring

end Cut

end GWMemoir
