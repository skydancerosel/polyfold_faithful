import GWMemoir.NodeBelS2
import GWMemoir.NodeBelKS
import GWMemoir.NodeDef212

/-!
# Step 6 on S²: the Möbius normalization and the transport to S(κ)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 (p. 21)
and Proposition 2.4. An almost complex structure K on S² near j is read in the chart χ as a
field k = k_χ of complex structures on ℂ (`nodeBel_kChart`). If k is i outside a disc and its
Beltrami coefficient μ_k is small, the solution ψ = ψ_{μ_k} of the Beltrami equation lifts to
S², and after the Möbius normalization N with N(∞) = ∞, N ψ(0) = 0, N ψ(1) = 1 it carries
(S², K, P(κ₀)) to the normal form S(κ), κ = N ψ(κ₀).

* `nodeBel_kChart K`: k_χ(z) = Dχ ∘ K(χ⁻¹ z) ∘ Dχ⁻¹, a field of complex structures
  (`nodeBel_kChart_sq`) with Dχ ∘ K = k_χ ∘ Dχ (`nodeBel_kChart_chart`); the chart form of j is
  i (`nodeBel_kChart_jStd`).
* `nodeBel_mfderiv_lift`: dΦ_y = Dχ⁻¹(ψ(χ y)) ∘ Dψ(χ y) ∘ Dχ(y) for y ≠ ∞, and
  `nodeBel_mfderiv_lift_neg`: at ∞ the lift of a map holomorphic at ∞ commutes with j.
* **`nodeBel_pullJ_lift`**: Φ^* j = K when ψ^* i = k_χ, ψ is holomorphic at ∞ and K = j at ∞.
* `nodeBel_N ψ = (ψ − ψ(0))/(ψ(1) − ψ(0))`; `nodeBel_infHol_affine`: an affine map keeps
  holomorphy at ∞; `nodeBel_N_chartDiffeo`: N ψ and its inverse are chart data of a
  diffeomorphism of S².
* **`nodeBel_step6_partial`**: for s > 2, m > s + 2 and K as above with ‖μ_k‖_{C^m} small, for
  every κ₀ ≠ 0, 1 the point κ = N ψ(κ₀) is ≠ 0, 1, the lift Φ of N ψ has Φ^* j = K and
  Φ(P(κ₀)) = P(κ), and Φ : (S², K, P(κ₀)) ≅ S(κ) through `nodeKT_pullIso`.
* `nodeBel_step6_witness`: for every δ > 0 a structure K ≠ j meets the hypotheses with
  ‖μ_k‖_{C^6} < δ (K = Ψ_μ^* j, chart form k_μ); `nodeBel_step6_witness_iso`: the conclusion
  holds for such a K.
-/

set_option linter.unusedSectionVars false

open scoped Topology ContDiff Manifold NNReal SchwartzMap
open Set Function Filter Metric Complex

noncomputable section

namespace GWMemoir

/-! ## 1. Almost complex structures on `S²` read in the chart `χ` -/

lemma nodeBel_acs_ext {A B : AlmostComplexStructure E2 S2} (h : ∀ y, A.J y = B.J y) :
    A = B := by
  obtain ⟨JA, _, _⟩ := A
  obtain ⟨JB, _, _⟩ := B
  have e : JA = JB := funext h
  subst e
  rfl

/-- **The chart form** `k_χ(z) = Dχ ∘ K(χ⁻¹ z) ∘ Dχ⁻¹` of an almost complex structure `K` on
`S²`: a field of complex structures on `ℂ`. -/
def nodeBel_kChart (K : AlmostComplexStructure E2 S2) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (DsigS (-1) (by norm_num) (nodeU_chart.symm z)).comp
    ((K.J (nodeU_chart.symm z)).comp (DtauS (-1) (by norm_num) z))

/-- `Dχ(y) ∘ K(y) = k_χ(χ y) ∘ Dχ(y)` for `y ≠ ∞`. -/
lemma nodeBel_kChart_chart (K : AlmostComplexStructure E2 S2) {y : S2} (hy : y ≠ -pt 2)
    (v : E2) :
    DsigS (-1) (by norm_num) y (K.J y v) =
      nodeBel_kChart K (nodeU_chart y) (DsigS (-1) (by norm_num) y v) := by
  have h := DtauS_DsigS (-1) (by norm_num) (nodeU_chart y) v
  rw [nodeSa_chi_symm_chi hy] at h
  simp only [nodeBel_kChart, ContinuousLinearMap.comp_apply, nodeSa_chi_symm_chi hy, h]

lemma nodeBel_kChart_sq (K : AlmostComplexStructure E2 S2) (z v : ℂ) :
    nodeBel_kChart K z (nodeBel_kChart K z v) = -v := by
  have h := DtauS_DsigS (-1) (by norm_num) z
  have h2 := DsigS_DtauS (-1) (by norm_num) z v
  have hK := congrArg (fun L => L (DtauS (-1) (by norm_num) z v)) (K.sq (nodeU_chart.symm z))
  simp only [ContinuousLinearMap.comp_apply] at hK
  simp only [nodeBel_kChart, ContinuousLinearMap.comp_apply, h, hK]
  simp [h2]

/-- The chart form of `j` is `i`. -/
lemma nodeBel_kChart_jStd (z : ℂ) : nodeBel_kChart jStd z = nodeBel_Jc := by
  ext1 v
  simp only [nodeBel_kChart, ContinuousLinearMap.comp_apply, nodeBel_Jc_apply]
  change DsigS (-1) _ _ (jStdMap _ _) = _
  rw [DsigS_j (-1) (by norm_num) _ (holChart_symm_mem (-1) (by norm_num) z), DsigS_DtauS]

/-! ## 2. The derivative of a lift -/

/-- `dΦ_y = Dχ⁻¹(ψ(χ y)) ∘ Dψ(χ y) ∘ Dχ(y)` for `y ≠ ∞`. -/
lemma nodeBel_mfderiv_lift {ψ φ : ℂ → ℂ} (h : nodeBel_ChartDiffeo ψ φ) {y : S2}
    (hy : y ≠ -pt 2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeBel_liftD h) y =
      (DtauS (-1) (by norm_num) (ψ (nodeU_chart y))).comp
        ((fderiv ℝ ψ (nodeU_chart y)).comp (DsigS (-1) (by norm_num) y)) := by
  have hys : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
  have hev : (nodeBel_liftD h : S2 → S2) =ᶠ[𝓝 y]
      fun y' => nodeU_chart.symm (ψ (nodeU_chart y')) := by
    filter_upwards [nodeSaMfd_chi_ev hy isOpen_univ (mem_univ _)] with y' ⟨hy', _⟩
    change nodeKT_lift ψ y' = _
    exact if_neg hy'
  rw [hev.mfderiv_eq]
  have hd1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) nodeU_chart.symm (ψ (nodeU_chart y)) :=
    mdifferentiable_holChart_symm (-1) _ _
  have hd2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (nodeU_chart y) :=
    (h.1.differentiable (by simp) _).mdifferentiableAt
  have hd3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart y :=
    (holChart_holo (-1) (by norm_num) y hys).1
  have e : (fun y' => nodeU_chart.symm (ψ (nodeU_chart y'))) =
      nodeU_chart.symm ∘ ψ ∘ nodeU_chart := rfl
  rw [e, mfderiv_comp y hd1 (hd2.comp y hd3), mfderiv_comp y hd2 hd3, mfderiv_eq_fderiv]
  rfl

/-- **At `∞` the lift is holomorphic for `j`** when `ψ` is holomorphic at `∞`. -/
lemma nodeBel_mfderiv_lift_neg {ψ φ : ℂ → ℂ} (h : nodeBel_ChartDiffeo ψ φ)
    (hi : nodeBel_InfHol ψ) (v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeBel_liftD h) (-pt 2) (jStdMap (-pt 2) v) =
      jStdMap (-pt 2) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeBel_liftD h) (-pt 2) v) := by
  obtain ⟨r, hr, Ψ, -, hΨ0, ⟨d, -, hd⟩, hΨ⟩ := hi
  have h0 : sig (-pt 2) ∈ ball (0 : ℂ) r := by
    rw [nodeSa_sig_neg_pt2]; exact mem_ball_self hr
  have hs : -pt 2 ∈ sig.source := (mem_sig_source_iff _).2 nodeSa_pt2_ne_neg.symm
  have hev : (nodeBel_liftD h : S2 → S2) =ᶠ[𝓝 (-pt 2)] fun y' => sig.symm (Ψ (sig y')) := by
    filter_upwards [nodeSaMfd_sig_ev nodeSa_pt2_ne_neg.symm isOpen_ball h0] with y' ⟨h2, hb⟩
    exact nodeBel_lift_eq_sig hΨ0 hΨ h2 hb
  have hd1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) sig.symm (Ψ (sig (-pt 2))) :=
    mdifferentiable_holChart_symm 1 _ _
  have hd2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (sig (-pt 2)) := by
    rw [nodeSa_sig_neg_pt2]
    exact (hd.differentiableAt.restrictScalars ℝ).mdifferentiableAt
  have hd3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) sig (-pt 2) :=
    (holChart_holo 1 (by norm_num) _ hs).1
  have hF : fderiv ℝ Ψ 0 = (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ :=
    (hd.hasFDerivAt.restrictScalars ℝ).fderiv
  have e : (fun y' => sig.symm (Ψ (sig y'))) = sig.symm ∘ Ψ ∘ sig := rfl
  rw [hev.mfderiv_eq, e, mfderiv_comp (-pt 2) hd1 (hd2.comp (-pt 2) hd3),
    mfderiv_comp (-pt 2) hd2 hd3, mfderiv_eq_fderiv]
  change DtauS 1 (by norm_num) _ (fderiv ℝ Ψ _ (DsigS 1 (by norm_num) _ (jStdMap _ v))) =
    jStdMap _ (DtauS 1 (by norm_num) _ (fderiv ℝ Ψ _ (DsigS 1 (by norm_num) _ v)))
  rw [DsigS_j 1 (by norm_num) _ hs, Function.comp_apply, nodeSa_sig_neg_pt2, hΨ0, hF]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul]
  rw [show I * DsigS 1 (by norm_num) (-pt 2) v * d = I * (DsigS 1 (by norm_num) (-pt 2) v * d)
    by ring, DtauS_I, nodeSa_sig_symm_zero]

/-- **The pull-back of `j` along a lift** is `K` when the chart form of `K` is `ψ^* i`, `ψ` is
holomorphic at `∞` and `K = j` at `∞`. -/
theorem nodeBel_pullJ_lift {ψ φ : ℂ → ℂ} (h : nodeBel_ChartDiffeo ψ φ) (hi : nodeBel_InfHol ψ)
    (K : AlmostComplexStructure E2 S2) (hinf : K.J (-pt 2) = jStdMap (-pt 2))
    (hhol : ∀ z v, fderiv ℝ ψ z (nodeBel_kChart K z v) = I * fderiv ℝ ψ z v) :
    nodeKT_pullJ (nodeBel_liftD h) jStd = K := by
  refine nodeBel_acs_ext fun y => ?_
  have key : ∀ v, nodeKT_d (nodeBel_liftD h) y (K.J y v) =
      jStdMap (nodeBel_liftD h y) (nodeKT_d (nodeBel_liftD h) y v) := by
    intro v
    by_cases hy : y = -pt 2
    · subst hy
      rw [hinf, nodeBel_liftD_neg]
      exact nodeBel_mfderiv_lift_neg h hi v
    · simp only [nodeKT_d, nodeBel_mfderiv_lift h hy, ContinuousLinearMap.comp_apply]
      rw [nodeBel_kChart_chart K hy, hhol, DtauS_I, nodeBel_liftD_apply, nodeKT_lift, if_neg hy]
  ext1 v
  rw [nodeKT_pullJ_apply]
  change nodeKT_dinv _ y (jStdMap _ (nodeKT_d _ y v)) = K.J y v
  rw [← key, nodeKT_dinv_d]

/-! ## 3. The Möbius normalization -/

/-- Post-composition with an affine map `w ↦ a (w - c)`, `a ≠ 0`, keeps holomorphy at `∞`: the
chart at `∞` becomes `Ψ / (a (1 - c Ψ))`. -/
lemma nodeBel_infHol_affine {ψ : ℂ → ℂ} (hi : nodeBel_InfHol ψ) {a : ℂ} (ha : a ≠ 0) (c : ℂ) :
    nodeBel_InfHol (fun z => a * (ψ z - c)) := by
  obtain ⟨r, hr, Ψ, hΨd, hΨ0, ⟨d, hd0, hd⟩, hΨ⟩ := hi
  have hq : (0 : ℝ) < 1 / (‖c‖ + 1) := by positivity
  obtain ⟨ε, hε, hεb⟩ :=
    Metric.eventually_nhds_iff_ball.1 (hd.continuousAt.eventually (ball_mem_nhds (Ψ 0) hq))
  have hden : ∀ w ∈ ball (0 : ℂ) ε, 1 - c * Ψ w ≠ 0 := fun w hw h => by
    have h1 := hεb w hw
    rw [hΨ0, dist_zero_right] at h1
    have e : c * Ψ w = 1 := by linear_combination -h
    have h2 : ‖c‖ * ‖Ψ w‖ = 1 := by rw [← norm_mul, e, norm_one]
    have h3 : ‖c‖ * ‖Ψ w‖ < 1 := by
      calc ‖c‖ * ‖Ψ w‖ ≤ ‖c‖ * (1 / (‖c‖ + 1)) := by gcongr
        _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith
  have hsub : ∀ w ∈ ball (0 : ℂ) (min r ε), w ∈ ball (0 : ℂ) r ∧ w ∈ ball (0 : ℂ) ε :=
    fun w hw => ⟨ball_subset_ball (min_le_left _ _) hw, ball_subset_ball (min_le_right _ _) hw⟩
  refine ⟨min r ε, lt_min hr hε, fun w => Ψ w / (a * (1 - c * Ψ w)), ?_, by simp [hΨ0],
    ⟨d / a, div_ne_zero hd0 ha, ?_⟩, ?_⟩
  · intro w hw
    obtain ⟨hw1, hw2⟩ := hsub w hw
    have hdw : DifferentiableAt ℂ Ψ w := hΨd.differentiableAt (isOpen_ball.mem_nhds hw1)
    exact (hdw.div ((differentiableAt_const a).mul ((differentiableAt_const 1).sub
      ((differentiableAt_const c).mul hdw))) (mul_ne_zero ha (hden w hw2))).differentiableWithinAt
  · have h0' : a * (1 - c * Ψ 0) ≠ 0 := by simp [hΨ0, ha]
    have hD : HasDerivAt (fun w => a * (1 - c * Ψ w)) (a * -(c * d)) 0 :=
      ((hd.const_mul c).const_sub 1).const_mul a
    refine (hd.fun_div hD h0').congr_deriv ?_
    simp only [hΨ0, mul_zero, sub_zero, mul_one, zero_mul]
    field_simp
  · intro w hw hw0
    obtain ⟨hw1, hw2⟩ := hsub w hw
    obtain ⟨hn, he⟩ := hΨ w hw1 hw0
    have hΨn : Ψ w ≠ 0 := by rw [he]; exact inv_ne_zero hn
    have hψe : ψ w⁻¹ = (Ψ w)⁻¹ := by rw [he, inv_inv]
    have hD := hden w hw2
    have hne : ψ w⁻¹ - c ≠ 0 := by
      rw [hψe]
      intro h
      apply hD
      have e : (Ψ w)⁻¹ * Ψ w = 1 := inv_mul_cancel₀ hΨn
      linear_combination (Ψ w) * h - e
    refine ⟨mul_ne_zero ha hne, ?_⟩
    beta_reduce
    rw [hψe]
    field_simp

/-- **The normalization** `N ψ = (ψ - ψ(0)) / (ψ(1) - ψ(0))`, the Möbius map with `∞ ↦ ∞` that
sends `ψ(0), ψ(1)` to `0, 1`, composed with `ψ`. -/
def nodeBel_N (ψ : ℂ → ℂ) (z : ℂ) : ℂ := (ψ 1 - ψ 0)⁻¹ * (ψ z - ψ 0)

lemma nodeBel_N_zero (ψ : ℂ → ℂ) : nodeBel_N ψ 0 = 0 := by simp [nodeBel_N]

lemma nodeBel_N_one {ψ : ℂ → ℂ} (h : ψ 1 ≠ ψ 0) : nodeBel_N ψ 1 = 1 :=
  inv_mul_cancel₀ (sub_ne_zero.2 h)

/-- **Chart data of the normalized map.** If `ψ` is a C^∞ homeomorphism of `ℂ` with C^∞
inverse, bounded displacement, and holomorphic at `∞`, then so is `N ψ`, and `(N ψ, (N ψ)⁻¹)`
are chart data of a diffeomorphism of `S²`. -/
lemma nodeBel_N_chartDiffeo {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) {e : ℂ ≃ₜ ℂ} (he : ⇑e = ψ)
    (he' : ContDiff ℝ ∞ e.symm) {M : ℝ} (hM : ∀ z, ‖ψ z - z‖ ≤ M) (hi : nodeBel_InfHol ψ) :
    ψ 1 ≠ ψ 0 ∧ nodeBel_InfHol (nodeBel_N ψ) ∧
      ∃ φ : ℂ → ℂ, nodeBel_ChartDiffeo (nodeBel_N ψ) φ := by
  have hl : ∀ z, e.symm (ψ z) = z := fun z => by rw [← he]; exact e.symm_apply_apply z
  have hr : ∀ w, ψ (e.symm w) = w := fun w => by rw [← he]; exact e.apply_symm_apply w
  have h10 : ψ 1 ≠ ψ 0 := fun h => one_ne_zero (by rw [← hl 1, h, hl])
  set a := (ψ 1 - ψ 0)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (sub_ne_zero.2 h10)
  have hiN : nodeBel_InfHol (nodeBel_N ψ) := nodeBel_infHol_affine hi ha (ψ 0)
  refine ⟨h10, hiN, fun w => e.symm (a⁻¹ * w + ψ 0), ?_⟩
  have hN : ContDiff ℝ ∞ (nodeBel_N ψ) := contDiff_const.mul (hψ.sub contDiff_const)
  have hφ : ContDiff ℝ ∞ (fun w => e.symm (a⁻¹ * w + ψ 0)) :=
    he'.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hNl : ∀ z, e.symm (a⁻¹ * nodeBel_N ψ z + ψ 0) = z := fun z => by
    rw [nodeBel_N, ← mul_assoc, inv_mul_cancel₀ ha, one_mul, sub_add_cancel, hl]
  have hNr : ∀ w, nodeBel_N ψ (e.symm (a⁻¹ * w + ψ 0)) = w := fun w => by
    rw [nodeBel_N, hr, add_sub_cancel_right, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have hg : ∀ w, ‖a⁻¹‖ * ‖w‖ - (M + ‖ψ 0‖) ≤ ‖e.symm (a⁻¹ * w + ψ 0)‖ := fun w => by
    have h1 := nodeBel_inv_growth hr hM (a⁻¹ * w + ψ 0)
    have h2 : ‖a⁻¹ * w‖ - ‖ψ 0‖ ≤ ‖a⁻¹ * w + ψ 0‖ := by
      have := norm_sub_le (a⁻¹ * w + ψ 0) (ψ 0)
      rw [add_sub_cancel_right] at this
      linarith
    rw [norm_mul] at h2
    linarith
  have hc : 0 < ‖a⁻¹‖ := norm_pos_iff.2 (inv_ne_zero ha)
  have hiN' := nodeBel_infChart_of_infHol hiN
  exact ⟨hN, hφ, hNl, hNr, hiN', nodeBel_infChart_inv hφ hNr hc hg hiN'⟩

/-! ## 4. Step 6 on `S²` -/

/-- **Step 6 on `S²`: `(S², k, P) ≅ S(κ)` for `k` near `j`.** Let `s > 2`, `m > s + 2` and `R`
be given. There is `δ > 0` such that for every almost complex structure `K` on `S²` whose chart
form `k = k_χ` is smooth, induces the orientation and is `i` outside the disc of radius `R`, and
with `K = j` at `∞`, the Beltrami coefficient `μ_k` is a Schwartz map supported in that disc,
and if `‖μ_k‖_{C^m} < δ` then for every `κ₀ ≠ 0, 1`: with `ψ = ψ_{μ_k}` and the Möbius
normalization `N ψ`, the point `κ = N ψ(κ₀)` is again `≠ 0, 1`, the lift `Φ` of `N ψ` is a
diffeomorphism of `S²` with `Φ^* j = K` and `Φ(P(κ₀)) = P(κ)`, and so
`Φ : (S², K, P(κ₀)) ≅ S(κ)`. -/
theorem nodeBel_step6_partial {s : ℝ≥0} (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ K : AlmostComplexStructure E2 S2, ContDiff ℝ ∞ (nodeBel_kChart K) →
      (∀ z, 0 < (nodeBel_kChart K z 1).im) →
      (∀ z, R < ‖z‖ → nodeBel_kChart K z = nodeBel_Jc) → K.J (-pt 2) = jStdMap (-pt 2) →
      ∃ μ : 𝓢(ℂ, ℂ), ⇑μ = nodeBel_muF (nodeBel_kChart K) ∧ tsupport μ ⊆ closedBall 0 R ∧
        (nodeBel_Cm m μ < δ → ∀ κ₀ : ℂ, ∀ h0 : κ₀ ≠ 0, ∀ h1 : κ₀ ≠ 1,
          ∃ φ : ℂ → ℂ, ∃ h : nodeBel_ChartDiffeo (nodeBel_N (nodeBel_psi s μ)) φ,
            nodeKT_pullJ (nodeBel_liftD h) jStd = K ∧
            ∃ (hκ0 : nodeBel_N (nodeBel_psi s μ) κ₀ ≠ 0)
              (hκ1 : nodeBel_N (nodeBel_psi s μ) κ₀ ≠ 1),
              (∀ i, nodeBel_liftD h (nodeDef212_pts κ₀ i) =
                nodeDef212_pts (nodeBel_N (nodeBel_psi s μ) κ₀) i) ∧
              Nonempty ((nodeKT_sphereJ K (nodeDef212_pts κ₀)
                (nodeDef212_pts_injective h0 h1)).Iso (nodeDef212_sph _ hκ0 hκ1))) := by
  obtain ⟨δ₀, -, H₀⟩ := nodeBel_acs_unif_partial hs hm R
  obtain ⟨δ, hδ, H⟩ := nodeBel_psi_data_partial hs hm R
  refine ⟨δ, hδ, fun K hk hp hfar hinf => ?_⟩
  have hkk := nodeBel_kChart_sq K
  obtain ⟨μ, hμ, hμR, -⟩ := H₀ (nodeBel_kChart K) hk hkk hp hfar
  refine ⟨μ, hμ, hμR, fun hCm κ₀ h0 h1 => ?_⟩
  obtain ⟨hψ, ⟨e, he, he'⟩, ⟨M, hM⟩, hi, -, hB⟩ := H μ hμR hCm
  set ψ := nodeBel_psi s μ
  have hhol : ∀ z v, fderiv ℝ ψ z (nodeBel_kChart K z v) = I * fderiv ℝ ψ z v := fun z =>
    (nodeBel_beltrami_iff hkk hp ψ z).2 (by rw [← hμ]; exact hB z)
  obtain ⟨h10, hiN, φ, h⟩ := nodeBel_N_chartDiffeo hψ he he' hM hi
  obtain ⟨hN0, -, hholN⟩ := nodeBel_normalize (hψ.differentiable (by simp)) hhol
  have hN1 : nodeBel_N ψ 1 = 1 := nodeBel_N_one h10
  have hpull := nodeBel_pullJ_lift h hiN K hinf hholN
  have hinj : ∀ z w, nodeBel_N ψ z = nodeBel_N ψ w → z = w := fun z w hzw => by
    rw [← h.2.2.1 z, hzw, h.2.2.1]
  have hκ0 : nodeBel_N ψ κ₀ ≠ 0 := fun e0 =>
    h0 (hinj _ _ (e0.trans (nodeBel_N_zero ψ).symm))
  have hκ1 : nodeBel_N ψ κ₀ ≠ 1 := fun e1 => h1 (hinj _ _ (e1.trans hN1.symm))
  have hpts : ∀ i, nodeBel_liftD h (nodeDef212_pts κ₀ i) =
      nodeDef212_pts (nodeBel_N ψ κ₀) i := by
    intro i
    fin_cases i
    · change nodeBel_liftD h (pt 0) = pt 0
      rw [← nodeSa_chi_symm_one, nodeBel_liftD_chi_symm, hN1]
    · exact nodeBel_liftD_neg h
    · change nodeBel_liftD h (pt 2) = pt 2
      rw [← nodeSa_chi_symm_zero, nodeBel_liftD_chi_symm, nodeBel_N_zero]
    · exact nodeBel_liftD_chi_symm h κ₀
  refine ⟨φ, h, hpull, hκ0, hκ1, hpts, ?_⟩
  have I₀ := nodeKT_pullIso (nodeBel_liftD h) jStd (nodeDef212_pts_injective h0 h1)
    (nodeDef212_pts_injective hκ0 hκ1) hpts
  rw [hpull] at I₀
  exact ⟨I₀⟩

/-! ## 5. Witness: pull-backs of `j` along `Ψ_μ` -/

/-- `Φ^* j = j` at `∞` for the lift `Φ` of a map holomorphic at `∞`. -/
lemma nodeBel_pullJ_neg {ψ φ : ℂ → ℂ} (h : nodeBel_ChartDiffeo ψ φ) (hi : nodeBel_InfHol ψ) :
    (nodeKT_pullJ (nodeBel_liftD h) jStd).J (-pt 2) = jStdMap (-pt 2) := by
  ext1 v
  rw [nodeKT_pullJ_apply]
  change nodeKT_dinv _ (-pt 2) (jStdMap (nodeBel_liftD h (-pt 2)) (nodeKT_d _ (-pt 2) v)) = _
  rw [nodeBel_liftD_neg]
  have := nodeBel_mfderiv_lift_neg h hi v
  change nodeKT_d _ _ (jStdMap _ v) = jStdMap _ (nodeKT_d _ _ v) at this
  rw [← this, nodeKT_dinv_d]

/-- The chart form `k` of `Φ^* j` satisfies `Dψ ∘ k = i Dψ`. -/
lemma nodeBel_kChart_pull {ψ φ : ℂ → ℂ} (h : nodeBel_ChartDiffeo ψ φ) (z u : ℂ) :
    fderiv ℝ ψ z (nodeBel_kChart (nodeKT_pullJ (nodeBel_liftD h) jStd) z u) =
      I * fderiv ℝ ψ z u := by
  have hy := nodeSa_chi_symm_ne z
  have hholo := congrArg (fun L => L (DtauS (-1) (by norm_num) z u))
    (nodeKT_pullJ_holo (nodeBel_liftD h) jStd (nodeU_chart.symm z))
  simp only [ContinuousLinearMap.comp_apply, nodeKT_d, nodeBel_mfderiv_lift h hy,
    nodeSa_chi_chi_symm] at hholo
  rw [DsigS_DtauS, nodeBel_liftD_chi_symm] at hholo
  change DtauS (-1) _ (ψ z)
      (fderiv ℝ ψ z (nodeBel_kChart (nodeKT_pullJ (nodeBel_liftD h) jStd) z u)) =
    jStdMap (nodeU_chart.symm (ψ z)) _ at hholo
  rw [← DtauS_I] at hholo
  have := congrArg (DsigS (-1) (by norm_num) (nodeU_chart.symm (ψ z))) hholo
  rwa [DsigS_DtauS, DsigS_DtauS] at this

/-- If an injective `L` intertwines `k` with `i` and `∂̄L = μ ∂L` with `|μ| < 1`, then
`k = k_μ` and `k` induces the orientation. -/
lemma nodeBel_eq_kOf_of_hol {L k : ℂ →L[ℝ] ℂ} (hL : ∀ v, L v = 0 → v = 0)
    (hh : ∀ v, L (k v) = I * L v) {μ : ℂ} (hμ : ‖μ‖ < 1)
    (hB : nodeBel_dbarL L = μ * nodeBel_delL L) : k = nodeBel_kOf μ ∧ 0 < (k 1).im := by
  have hd : nodeBel_delL L ≠ 0 := fun h0 => by
    have h1 := nodeBel_lin_delL L 1
    rw [hB, h0] at h1
    exact one_ne_zero (hL 1 (by simpa using h1))
  obtain ⟨hk, hp, hmu⟩ := nodeBel_muK_of_hol hL hh hd
  rw [hB, mul_div_cancel_right₀ _ hd] at hmu
  have him : 0 < (k 1).im := (nodeBel_norm_muK_lt_iff hp).1 (by rw [hmu]; exact hμ)
  refine ⟨?_, him⟩
  have := nodeBel_kOf_muK hk him
  rw [hmu] at this
  exact this.symm

/-- `z ↦ k_{μ(z)}` is smooth for smooth `μ` with `|μ| < 1`. -/
lemma nodeBel_contDiff_kOf {μ : ℂ → ℂ} (hμ : ContDiff ℝ ∞ μ) (hsup : ∀ z, ‖μ z‖ < 1) :
    ContDiff ℝ ∞ (fun z => nodeBel_kOf (μ z)) := by
  have hn : ContDiff ℝ ∞ (fun z => (Complex.normSq (μ z) : ℂ)) := by
    have e : (fun z => (Complex.normSq (μ z) : ℂ)) =
        fun z => μ z * Complex.conjCLE (μ z) := funext fun z => by
      simp [nodeBel_mul_conj]
    rw [e]
    exact hμ.mul (Complex.conjCLE.contDiff.comp hμ)
  have hd : ∀ z, (fun z => 1 - (Complex.normSq (μ z) : ℂ)) z ≠ 0 := fun z =>
    nodeBel_normSq_ne (hsup z)
  have hdi := (contDiff_const.sub hn).inv hd
  have ha : ContDiff ℝ ∞ (fun z => I * (1 + (Complex.normSq (μ z) : ℂ)) /
      (1 - (Complex.normSq (μ z) : ℂ))) := by
    simp only [div_eq_mul_inv]
    exact (contDiff_const.mul (contDiff_const.add hn)).mul hdi
  have hb : ContDiff ℝ ∞ (fun z => 2 * I * μ z / (1 - (Complex.normSq (μ z) : ℂ))) := by
    simp only [div_eq_mul_inv]
    exact (contDiff_const.mul hμ).mul hdi
  exact (ha.smul contDiff_const).add (hb.smul contDiff_const)

/-- **Witness**: for every `δ > 0` there is an almost complex structure `K ≠ j` on `S²` meeting
the hypotheses of `nodeBel_step6_partial` with `R = 2`, whose Beltrami coefficient has `C^6`
norm below `δ`. Here `K = Ψ_μ^* j` for the lift `Ψ_μ` of `ψ_μ`, `s = 3`, and a small nonzero
`μ ∈ C_c^∞`; its chart form is `k_μ`. -/
lemma nodeBel_step6_witness {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : AlmostComplexStructure E2 S2, K ≠ jStd ∧ ContDiff ℝ ∞ (nodeBel_kChart K) ∧
      (∀ z, 0 < (nodeBel_kChart K z 1).im) ∧
      (∀ z, 2 < ‖z‖ → nodeBel_kChart K z = nodeBel_Jc) ∧ K.J (-pt 2) = jStdMap (-pt 2) ∧
      ∀ μ : 𝓢(ℂ, ℂ), ⇑μ = nodeBel_muF (nodeBel_kChart K) → nodeBel_Cm 6 μ < δ := by
  obtain ⟨δ₁, hδ₁, H⟩ := nodeBel_psi_data_partial (s := 3) (m := 6) (by norm_num)
    (by norm_num) 2
  obtain ⟨μ, hμ0, hμR, hμ⟩ :=
    nodeBel_small_nbhd_witness_partial 6 le_rfl (lt_min hδ (lt_min hδ₁ one_pos))
  have hμδ : nodeBel_Cm 6 μ < δ := lt_of_lt_of_le hμ (min_le_left _ _)
  have hμ1 : nodeBel_Cm 6 μ < δ₁ :=
    lt_of_lt_of_le hμ ((min_le_right _ _).trans (min_le_left _ _))
  have hμ2 : nodeBel_Cm 6 μ < 1 :=
    lt_of_lt_of_le hμ ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hψ, ⟨e, he, he'⟩, ⟨M, hM⟩, hi, hL, hB⟩ := H μ hμR hμ1
  have hr' : ∀ w, nodeBel_psi 3 μ (e.symm w) = w := fun w => by
    rw [← he]; exact e.apply_symm_apply w
  have h := nodeBel_chartDiffeo_of_homeo hψ he he' one_pos (nodeBel_inv_growth hr' hM) hi
  set K := nodeKT_pullJ (nodeBel_liftD h) jStd with hKdef
  have hsup : ∀ z, ‖μ z‖ < 1 := fun z => by
    have h1 := SchwartzMap.norm_le_seminorm ℝ μ z
    have h2 : SchwartzMap.seminorm ℝ 0 0 μ ≤ nodeBel_Cm 6 μ :=
      Finset.single_le_sum (f := fun i => SchwartzMap.seminorm ℝ 0 i μ)
        (fun i _ => apply_nonneg _ _) (Finset.mem_range.2 (by norm_num))
    linarith
  have hkz : ∀ z, nodeBel_kChart K z = nodeBel_kOf (μ z) ∧ 0 < (nodeBel_kChart K z 1).im :=
    fun z => by
      obtain ⟨L, hLz⟩ := hL z
      refine nodeBel_eq_kOf_of_hol (L := fderiv ℝ (nodeBel_psi 3 μ) z) (fun v hv => ?_)
        (nodeBel_kChart_pull h z) (hsup z) (hB z)
      rw [← hLz] at hv
      exact L.injective (by rw [ContinuousLinearEquiv.coe_coe] at hv; rw [hv, map_zero])
  have hk : nodeBel_kChart K = fun z => nodeBel_kOf (μ z) := funext fun z => (hkz z).1
  have hmuF : nodeBel_muF (nodeBel_kChart K) = ⇑μ := funext fun z => by
    rw [nodeBel_muF, (hkz z).1, nodeBel_muK_kOf (hsup z)]
  refine ⟨K, fun hK => ?_, ?_, fun z => (hkz z).2, fun z hz => ?_, nodeBel_pullJ_neg h hi,
    fun μ' hμ' => ?_⟩
  · obtain ⟨z, hz⟩ : ∃ z, μ z ≠ 0 := by
      by_contra h'
      exact hμ0 (SchwartzMap.ext fun z => by_contra fun hz => h' ⟨z, by simpa using hz⟩)
    have := congrFun hmuF z
    rw [hK, nodeBel_muF, nodeBel_kChart_jStd, nodeBel_muK_Jc] at this
    exact hz this.symm
  · rw [hk]; exact nodeBel_contDiff_kOf (μ.smooth ⊤) hsup
  · have hz0 : μ z = 0 := image_eq_zero_of_notMem_tsupport fun h' => by
      have := hμR h'; rw [mem_closedBall, dist_zero_right] at this; linarith
    rw [(hkz z).1, hz0, nodeBel_kOf_zero]
  · have : μ' = μ := SchwartzMap.ext fun z => by rw [hμ', hmuF]
    rw [this]; exact hμδ

/-- **Witness for the conclusion**: there is an almost complex structure `K ≠ j` on `S²` with
`(S², K, P(2)) ≅ S(κ)` for some `κ ≠ 0, 1`, by `nodeBel_step6_partial`. -/
lemma nodeBel_step6_witness_iso :
    ∃ K : AlmostComplexStructure E2 S2, K ≠ jStd ∧
      ∃ κ : ℂ, ∃ (h0 : κ ≠ 0) (h1 : κ ≠ 1),
        Nonempty ((nodeKT_sphereJ K (nodeDef212_pts 2)
          (nodeDef212_pts_injective two_ne_zero (by norm_num))).Iso (nodeDef212_sph κ h0 h1)) := by
  obtain ⟨δ, hδ, H⟩ := nodeBel_step6_partial (s := 3) (m := 6) (by norm_num) (by norm_num) 2
  obtain ⟨K, hKj, hk, hp, hfar, hinf, hsmall⟩ := nodeBel_step6_witness hδ
  obtain ⟨μ, hμ, -, H'⟩ := H K hk hp hfar hinf
  obtain ⟨-, -, -, hκ0, hκ1, -, hI⟩ :=
    H' (hsmall μ hμ) 2 two_ne_zero (by norm_num)
  exact ⟨K, hKj, _, hκ0, hκ1, hI⟩

end GWMemoir
