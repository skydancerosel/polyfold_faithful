import GWMemoir.NodeBelSmooth
import GWMemoir.NodeBelInf
import GWMemoir.NodeKTFreeze

/-!
# ψ_μ as a diffeomorphism of S²

A map ψ of ℂ read through the chart χ is a map of S² with ∞ ↦ ∞ (`nodeKT_lift`). The chart
data of `GWMemoir.NodeKTFreeze` are the identity outside a ball; here they are only asked to be
smooth in both charts of S², which covers the solutions ψ_μ of the Beltrami equation: these are
holomorphic near ∞ with Ψ(0) = 0 and Ψ'(0) = 1 in the chart 1/z.

* `nodeBel_InfChart ψ`: ψ is smooth at ∞, that is Ψ(w) = 1/ψ(1/w) extends smoothly over 0 with
  Ψ(0) = 0 and invertible derivative there; `nodeBel_InfHol ψ`: Ψ is holomorphic near 0 with
  Ψ'(0) ≠ 0 (`nodeBel_infChart_of_infHol`). A map that is the identity outside a ball is
  holomorphic at ∞ (`nodeBel_infHol_of_far`).
* **`nodeBel_lift_smooth`**: a smooth ψ that is smooth at ∞ lifts to a smooth map of S²; near
  ∞ the lift is σ⁻¹ ∘ Ψ ∘ σ (`nodeBel_lift_eq_sig`).
* `nodeBel_ChartDiffeo ψ φ`, **`nodeBel_liftD`**: mutually inverse smooth maps of ℂ, both smooth
  at ∞, give a diffeomorphism of S² keeping ∞ in place; on the chart data of
  `GWMemoir.NodeKTFreeze` it is `nodeKT_liftD` (`nodeBel_liftD_eq_nodeKT`).
* **`nodeBel_infChart_inv`**: the inverse function theorem at ∞. If ψ is smooth at ∞ and its
  smooth inverse φ grows linearly, then φ is smooth at ∞; its chart at ∞ is the local inverse
  of Ψ.
* `nodeBel_psi_data_partial`: for s > 2, m > s + 2 and μ supported in a given disc and small in
  C^m, ψ_μ is C^∞ with C^∞ inverse, has bounded displacement, is holomorphic at ∞ and solves
  ∂̄ψ_μ = μ ∂ψ_μ.
* **`nodeBel_psi_S2_partial`**: under the same hypotheses ψ_μ lifts to a diffeomorphism of S²
  keeping ∞ in place; witness `nodeBel_psi_S2_witness`.
-/

set_option linter.unusedSectionVars false

open scoped Topology ContDiff Manifold NNReal SchwartzMap
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. Maps of `ℂ` that are smooth in the chart `w ↦ 1/w` at `∞` -/

/-- **`ψ` is smooth at `∞`**: read in the chart `w ↦ 1/w`, it is a C^∞ map `Ψ` near `0` with
`Ψ(0) = 0` and invertible derivative at `0`. -/
def nodeBel_InfChart (ψ : ℂ → ℂ) : Prop :=
  ∃ r > 0, ∃ Ψ : ℂ → ℂ, ContDiffOn ℝ ∞ Ψ (ball 0 r) ∧ Ψ 0 = 0 ∧
    (∃ L : ℂ ≃L[ℝ] ℂ, HasFDerivAt Ψ (L : ℂ →L[ℝ] ℂ) 0) ∧
    ∀ w ∈ ball (0 : ℂ) r, w ≠ 0 → ψ w⁻¹ ≠ 0 ∧ Ψ w = (ψ w⁻¹)⁻¹

/-- **`ψ` is holomorphic at `∞`**: read in the chart `w ↦ 1/w`, it is a holomorphic map `Ψ`
near `0` with `Ψ(0) = 0` and `Ψ'(0) ≠ 0`. -/
def nodeBel_InfHol (ψ : ℂ → ℂ) : Prop :=
  ∃ r > 0, ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ (ball 0 r) ∧ Ψ 0 = 0 ∧
    (∃ d : ℂ, d ≠ 0 ∧ HasDerivAt Ψ d 0) ∧
    ∀ w ∈ ball (0 : ℂ) r, w ≠ 0 → ψ w⁻¹ ≠ 0 ∧ Ψ w = (ψ w⁻¹)⁻¹

/-- Multiplication by `d ≠ 0` as a real-linear isomorphism of `ℂ`. -/
def nodeBel_mulEquiv {d : ℂ} (hd : d ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 d hd)).restrictScalars ℝ

lemma nodeBel_mulEquiv_apply {d : ℂ} (hd : d ≠ 0) (v : ℂ) : nodeBel_mulEquiv hd v = v * d := by
  simp [nodeBel_mulEquiv]

/-- A map holomorphic at `∞` is smooth at `∞`. -/
lemma nodeBel_infChart_of_infHol {ψ : ℂ → ℂ} (h : nodeBel_InfHol ψ) : nodeBel_InfChart ψ := by
  obtain ⟨r, hr, Ψ, hd, h0, ⟨d, hd0, h1⟩, h⟩ := h
  refine ⟨r, hr, Ψ, (hd.contDiffOn isOpen_ball).restrict_scalars ℝ, h0,
    ⟨nodeBel_mulEquiv hd0, ?_⟩, h⟩
  refine (h1.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
  ext v
  simp [nodeBel_mulEquiv, mul_comm]

/-- A map that is the identity outside a ball is holomorphic at `∞`. -/
lemma nodeBel_infHol_of_far {ψ : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hfar : ∀ z : ℂ, R ≤ ‖z‖ → ψ z = z) : nodeBel_InfHol ψ := by
  refine ⟨R⁻¹, inv_pos.2 hR, id, differentiableOn_id, rfl,
    ⟨1, one_ne_zero, hasDerivAt_id 0⟩, fun w hw hw0 => ?_⟩
  have hn : R ≤ ‖w⁻¹‖ := by
    rw [mem_ball_zero_iff] at hw
    rw [norm_inv]
    exact (le_inv_comm₀ (norm_pos_iff.2 hw0) hR).1 hw.le
  rw [hfar _ hn, inv_inv]
  exact ⟨inv_ne_zero hw0, rfl⟩

/-- Near `∞` the lift of `ψ` is `σ⁻¹ ∘ Ψ ∘ σ`. -/
lemma nodeBel_lift_eq_sig {ψ Ψ : ℂ → ℂ} {r : ℝ} (hΨ0 : Ψ 0 = 0)
    (hΨ : ∀ w ∈ ball (0 : ℂ) r, w ≠ 0 → ψ w⁻¹ ≠ 0 ∧ Ψ w = (ψ w⁻¹)⁻¹) {y : S2}
    (hy : y ≠ pt 2) (hb : sig y ∈ ball (0 : ℂ) r) :
    nodeKT_lift ψ y = sig.symm (Ψ (sig y)) := by
  by_cases hy' : y = -pt 2
  · subst hy'
    rw [nodeKT_lift_neg, nodeSa_sig_neg_pt2, hΨ0, nodeSa_sig_symm_zero]
  · have hz0 : nodeU_chart y ≠ 0 := fun h => hy ((nodeSa_chi_eq_zero_iff hy').1 h)
    have hsg := nodeSa_sig_eq_inv hy' hy
    have hw : sig y ≠ 0 := by rw [hsg]; exact inv_ne_zero hz0
    obtain ⟨h1, h2⟩ := hΨ _ hb hw
    simp only [hsg, inv_inv] at h1 h2
    rw [nodeKT_lift, if_neg hy', hsg, h2, ← nodeSa_chi_symm_inv (inv_ne_zero h1), inv_inv]

/-- **`ψ` read through `χ` is smooth on `S²`** when it is smooth and smooth at `∞`. -/
theorem nodeBel_lift_smooth {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hi : nodeBel_InfChart ψ) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (nodeKT_lift ψ) := by
  intro y
  by_cases hy : y = -pt 2
  · subst hy
    obtain ⟨r, hr, Ψ, hΨc, hΨ0, -, hΨ⟩ := hi
    have h0 : sig (-pt 2) ∈ ball (0 : ℂ) r := by
      rw [nodeSa_sig_neg_pt2]; exact mem_ball_self hr
    have hs : -pt 2 ∈ sig.source := (mem_sig_source_iff _).2 nodeSa_pt2_ne_neg.symm
    have hΨa : ContDiffAt ℝ ∞ Ψ (sig (-pt 2)) := hΨc.contDiffAt (isOpen_ball.mem_nhds h0)
    have hF : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y' => sig.symm (Ψ (sig y'))) (-pt 2) :=
      (contMDiff_holChart_symm 1 (by norm_num)).contMDiffAt.comp (-pt 2)
        (hΨa.contMDiffAt.comp (-pt 2) (contMDiffAt_holChart 1 (by norm_num) hs))
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [nodeSaMfd_sig_ev nodeSa_pt2_ne_neg.symm isOpen_ball h0] with y' ⟨h2, hb⟩
    exact nodeBel_lift_eq_sig hΨ0 hΨ h2 hb
  · have hys : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
    have hF : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
        (fun y' => nodeU_chart.symm (ψ (nodeU_chart y'))) y :=
      (contMDiff_holChart_symm (-1) (by norm_num)).contMDiffAt.comp y
        (hψ.contDiffAt.contMDiffAt.comp y (contMDiffAt_holChart (-1) (by norm_num) hys))
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [nodeSaMfd_chi_ev hy isOpen_univ (mem_univ _)] with y' ⟨hy', _⟩
    exact if_neg hy'

/-- **Chart data of a diffeomorphism of `S²` keeping `∞` in place**: mutually inverse smooth
maps `ψ, φ` of `ℂ`, both smooth at `∞`. -/
def nodeBel_ChartDiffeo (ψ φ : ℂ → ℂ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ φ ∧ (∀ z, φ (ψ z) = z) ∧ (∀ z, ψ (φ z) = z) ∧
    nodeBel_InfChart ψ ∧ nodeBel_InfChart φ

/-- The chart data of `GWMemoir.NodeKTFreeze` (the identity outside a ball) are such data. -/
lemma nodeBel_chartDiffeo_of_nodeKT {ψ φ : ℂ → ℂ} (h : nodeKT_ChartDiffeo ψ φ) :
    nodeBel_ChartDiffeo ψ φ := by
  obtain ⟨h1, h2, h3, h4, R, hR, h5⟩ := h
  exact ⟨h1, h2, h3, h4,
    nodeBel_infChart_of_infHol (nodeBel_infHol_of_far hR fun z hz => (h5 z hz).1),
    nodeBel_infChart_of_infHol (nodeBel_infHol_of_far hR fun z hz => (h5 z hz).2)⟩

/-- **The diffeomorphism of `S²` with chart data `(ψ, φ)`**, smooth in both charts. -/
def nodeBel_liftD {ψ φ : ℂ → ℂ} (h : nodeBel_ChartDiffeo ψ φ) :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ where
  toFun := nodeKT_lift ψ
  invFun := nodeKT_lift φ
  left_inv := nodeKT_lift_lift h.2.2.1
  right_inv := nodeKT_lift_lift h.2.2.2.1
  contMDiff_toFun := nodeBel_lift_smooth h.1 h.2.2.2.2.1
  contMDiff_invFun := nodeBel_lift_smooth h.2.1 h.2.2.2.2.2

lemma nodeBel_liftD_apply {ψ φ : ℂ → ℂ} (h : nodeBel_ChartDiffeo ψ φ) (y : S2) :
    nodeBel_liftD h y = nodeKT_lift ψ y := rfl

lemma nodeBel_liftD_symm_apply {ψ φ : ℂ → ℂ} (h : nodeBel_ChartDiffeo ψ φ) (y : S2) :
    (nodeBel_liftD h).symm y = nodeKT_lift φ y := rfl

lemma nodeBel_liftD_neg {ψ φ : ℂ → ℂ} (h : nodeBel_ChartDiffeo ψ φ) :
    nodeBel_liftD h (-pt 2) = -pt 2 := nodeKT_lift_neg ψ

lemma nodeBel_liftD_chi_symm {ψ φ : ℂ → ℂ} (h : nodeBel_ChartDiffeo ψ φ) (z : ℂ) :
    nodeBel_liftD h (nodeU_chart.symm z) = nodeU_chart.symm (ψ z) := nodeKT_lift_chi_symm ψ z

/-- On chart data that are the identity outside a ball, `nodeBel_liftD` is `nodeKT_liftD`. -/
lemma nodeBel_liftD_eq_nodeKT {ψ φ : ℂ → ℂ} (h : nodeKT_ChartDiffeo ψ φ) (y : S2) :
    nodeBel_liftD (nodeBel_chartDiffeo_of_nodeKT h) y = nodeKT_liftD h y := rfl

/-! ## 2. The inverse is smooth at `∞` -/

/-- **The inverse function theorem at `∞`**: if `ψ` is smooth at `∞` and its smooth inverse `φ`
grows linearly, `c‖z‖ - M ≤ ‖φ z‖`, then `φ` is smooth at `∞`. -/
theorem nodeBel_infChart_inv {ψ φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hr : ∀ w, ψ (φ w) = w)
    {c M : ℝ} (hc : 0 < c) (hg : ∀ z, c * ‖z‖ - M ≤ ‖φ z‖) (hi : nodeBel_InfChart ψ) :
    nodeBel_InfChart φ := by
  obtain ⟨r, hr0, Ψ, hΨc, hΨ0, ⟨L, hL⟩, hΨ⟩ := hi
  set M' := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ρ : ℝ := c / (2 * M')
  have hρ : 0 < ρ := by positivity
  -- the candidate chart `Φ`
  set Φ : ℂ → ℂ := fun w => if w = 0 then 0 else (φ w⁻¹)⁻¹
  have hgr : ∀ w : ℂ, w ≠ 0 → ‖w‖ < ρ → c * ‖w‖⁻¹ / 2 ≤ ‖φ w⁻¹‖ := fun w hw0 hw => by
    have h := hg w⁻¹
    rw [norm_inv] at h
    have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have h1 : ‖w‖ * (2 * M') < c := (lt_div_iff₀ (by positivity)).1 hw
    have h2 : 2 * M' ≤ c * ‖w‖⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]; linarith
    linarith [le_max_left M 1]
  have hne : ∀ w : ℂ, w ≠ 0 → ‖w‖ < ρ → φ w⁻¹ ≠ 0 := fun w hw0 hw h => by
    have := hgr w hw0 hw
    rw [h, norm_zero] at this
    have : 0 < c * ‖w‖⁻¹ / 2 := by have := norm_pos_iff.2 hw0; positivity
    linarith
  have hbd : ∀ w : ℂ, ‖w‖ < ρ → ‖Φ w‖ ≤ 2 / c * ‖w‖ := fun w hw => by
    by_cases hw0 : w = 0
    · simp [Φ, hw0]
    · have h := hgr w hw0 hw
      have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      simp only [Φ, if_neg hw0, norm_inv]
      rw [inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by positivity) h)]
      calc (1 : ℝ) = 2 / c * ‖w‖ * (c * ‖w‖⁻¹ / 2) := by field_simp
        _ ≤ 2 / c * ‖w‖ * ‖φ w⁻¹‖ := by gcongr
  have hT : Tendsto Φ (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (continuous_norm.tendsto (0 : ℂ)).const_mul (2 / c))
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with w hw
    exact hbd w (mem_ball_zero_iff.1 hw)
  -- the local inverse of `Ψ`
  have hc : ContDiffAt ℝ ∞ Ψ 0 := hΨc.contDiffAt (ball_mem_nhds 0 hr0)
  have hs := hc.hasStrictFDerivAt' hL (by simp)
  have hloc := hc.to_localInverse hL (by simp)
  rw [hΨ0] at hloc
  have hleft := hs.eventually_left_inverse
  have hev : Φ =ᶠ[𝓝 0] hs.localInverse Ψ L 0 := by
    have h1 := hT.eventually hleft
    have h2 := hT.eventually (ball_mem_nhds (0 : ℂ) hr0)
    filter_upwards [h1, h2, ball_mem_nhds (0 : ℂ) hρ] with w hw1 hw2 hw3
    have hΨΦ : Ψ (Φ w) = w := by
      by_cases hw0 : w = 0
      · simp [Φ, hw0, hΨ0]
      · have hn := hne w hw0 (mem_ball_zero_iff.1 hw3)
        have hΦ : Φ w = (φ w⁻¹)⁻¹ := if_neg hw0
        rw [(hΨ _ hw2 (by rw [hΦ]; exact inv_ne_zero hn)).2, hΦ, inv_inv, hr, inv_inv]
    rw [← hw1, hΨΦ]
  have hΦ0 : ContDiffAt ℝ ∞ Φ 0 := hloc.congr_of_eventuallyEq hev
  have hD := hs.to_localInverse.hasFDerivAt
  rw [hΨ0] at hD
  refine ⟨ρ, hρ, Φ, fun w hw => ?_, if_pos rfl, ⟨L.symm, hD.congr_of_eventuallyEq hev⟩,
    fun w hw hw0 => ⟨hne w hw0 (mem_ball_zero_iff.1 hw), if_neg hw0⟩⟩
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hw0 : w = 0
  · rw [hw0]; exact hΦ0
  · have hn := hne w hw0 (mem_ball_zero_iff.1 hw)
    have hg : ContDiffAt ℝ ∞ (fun w : ℂ => (φ w⁻¹)⁻¹) w :=
      (contDiffAt_inv ℝ hn).comp w (hφ.contDiffAt.comp w (contDiffAt_inv ℝ hw0))
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw0] with w' hw'
    exact if_neg hw'

/-- The inverse of a map with bounded displacement `‖ψ z - z‖ ≤ M` satisfies
`‖z‖ - M ≤ ‖φ z‖`. -/
lemma nodeBel_inv_growth {ψ φ : ℂ → ℂ} (hr : ∀ w, ψ (φ w) = w) {M : ℝ}
    (hM : ∀ z, ‖ψ z - z‖ ≤ M) (z : ℂ) : 1 * ‖z‖ - M ≤ ‖φ z‖ := by
  have h := hM (φ z)
  rw [hr] at h
  have h2 : ‖z‖ - ‖φ z‖ ≤ ‖z - φ z‖ := norm_sub_norm_le _ _
  linarith

/-! ## 3. `ψ_μ` as a diffeomorphism of `S²` -/

/-- **The data of `ψ_μ` on `S²`**: for `s > 2`, `m > s + 2` and `μ` supported in a given disc
and small in `C^m`, `ψ_μ` is C^∞ with C^∞ inverse and invertible derivative, has bounded
displacement, is holomorphic at `∞` (with `Ψ'(0) = 1`), and solves `∂̄ψ_μ = μ ∂ψ_μ`. -/
theorem nodeBel_psi_data_partial {s : ℝ≥0} (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ μ : 𝓢(ℂ, ℂ), tsupport μ ⊆ closedBall 0 R → nodeBel_Cm m μ < δ →
      ContDiff ℝ ∞ (nodeBel_psi s μ) ∧
      (∃ e : ℂ ≃ₜ ℂ, ⇑e = nodeBel_psi s μ ∧ ContDiff ℝ ∞ e.symm) ∧
      (∃ M, ∀ z, ‖nodeBel_psi s μ z - z‖ ≤ M) ∧ nodeBel_InfHol (nodeBel_psi s μ) ∧
      (∀ z, ∃ L : ℂ ≃L[ℝ] ℂ, (L : ℂ →L[ℝ] ℂ) = fderiv ℝ (nodeBel_psi s μ) z) ∧
      ∀ z, nodeBel_dbarF (nodeBel_psi s μ) z = μ z * nodeBel_delF (nodeBel_psi s μ) z := by
  obtain ⟨δ₁, hδ₁, H₁⟩ := nodeBel_psi_smooth_partial hs hm R
  obtain ⟨δ₂, hδ₂, H₂⟩ := nodeBel_psi_homeo_partial hs hm R
  obtain ⟨δ₃, hδ₃, H₃⟩ := nodeBel_psi_infty_partial hs hm R
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun μ hμR hμ => ?_⟩
  have h1 := lt_of_lt_of_le hμ (min_le_left _ _)
  have h2 := lt_of_lt_of_le (lt_of_lt_of_le hμ (min_le_right _ _)) (min_le_left _ _)
  have h3 := lt_of_lt_of_le (lt_of_lt_of_le hμ (min_le_right _ _)) (min_le_right _ _)
  obtain ⟨hψ, e, he, he', hL⟩ := H₁ μ hμR h1
  obtain ⟨hq, -, -, hM, -⟩ := H₂ μ hμR h2
  obtain ⟨-, r, hr, Ψ, hΨd, -, hΨ0, hΨ1, hΨ⟩ := H₃ μ hμR h3
  have hK : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1 := by linarith
  obtain ⟨-, -, hB⟩ :=
    nodeBel_psi_beltrami_partial hs (nodeBel_hasCompactSupport_of_tsupport hμR) hK
  exact ⟨hψ, ⟨e, he, he'⟩, hM, ⟨r, hr, Ψ, hΨd, hΨ0, ⟨1, one_ne_zero, hΨ1⟩, hΨ⟩, hL, hB⟩

/-- Chart data from a homeomorphism `e` of `ℂ` that is C^∞ with C^∞ inverse, holomorphic at
`∞` and of linear growth of the inverse. -/
lemma nodeBel_chartDiffeo_of_homeo {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) {e : ℂ ≃ₜ ℂ}
    (he : ⇑e = ψ) (he' : ContDiff ℝ ∞ e.symm) {c M : ℝ} (hc : 0 < c)
    (hg : ∀ z, c * ‖z‖ - M ≤ ‖e.symm z‖) (hi : nodeBel_InfHol ψ) :
    nodeBel_ChartDiffeo ψ e.symm := by
  have hl : ∀ z, e.symm (ψ z) = z := fun z => by rw [← he]; exact e.symm_apply_apply z
  have hr' : ∀ w, ψ (e.symm w) = w := fun w => by rw [← he]; exact e.apply_symm_apply w
  have hi' := nodeBel_infChart_of_infHol hi
  exact ⟨hψ, he', hl, hr', hi', nodeBel_infChart_inv he' hr' hc hg hi'⟩

/-- **`ψ_μ` is a diffeomorphism of `S²` with `∞ ↦ ∞`**: for `s > 2`, `m > s + 2` and `μ`
supported in a given disc and small in `C^m`, the chart data `(ψ_μ, ψ_μ⁻¹)` are smooth in both
charts of `S²`; the lift sends `∞` to `∞` and is `ψ_μ` in the chart `χ`. -/
theorem nodeBel_psi_S2_partial {s : ℝ≥0} (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ μ : 𝓢(ℂ, ℂ), tsupport μ ⊆ closedBall 0 R → nodeBel_Cm m μ < δ →
      ∃ φ : ℂ → ℂ, ∃ h : nodeBel_ChartDiffeo (nodeBel_psi s μ) φ,
        nodeBel_liftD h (-pt 2) = -pt 2 ∧
        ∀ z, nodeBel_liftD h (nodeU_chart.symm z) = nodeU_chart.symm (nodeBel_psi s μ z) := by
  obtain ⟨δ, hδ, H⟩ := nodeBel_psi_data_partial hs hm R
  refine ⟨δ, hδ, fun μ hμR hμ => ?_⟩
  obtain ⟨hψ, ⟨e, he, he'⟩, ⟨M, hM⟩, hi, -, -⟩ := H μ hμR hμ
  have hr' : ∀ w, nodeBel_psi s μ (e.symm w) = w := fun w => by
    rw [← he]; exact e.apply_symm_apply w
  have h := nodeBel_chartDiffeo_of_homeo hψ he he' one_pos (nodeBel_inv_growth hr' hM) hi
  exact ⟨e.symm, h, nodeBel_liftD_neg h, nodeBel_liftD_chi_symm h⟩

/-- **Witness**: the hypotheses of `nodeBel_psi_S2_partial` hold with `s = 3`, `m = 6` and a
nonzero `μ` supported in the disc of radius `2`. -/
lemma nodeBel_psi_S2_witness :
    ∃ μ : 𝓢(ℂ, ℂ), μ ≠ 0 ∧ tsupport μ ⊆ closedBall 0 2 ∧
      ∃ φ : ℂ → ℂ, ∃ h : nodeBel_ChartDiffeo (nodeBel_psi 3 μ) φ,
        nodeBel_liftD h (-pt 2) = -pt 2 ∧
        ∀ z, nodeBel_liftD h (nodeU_chart.symm z) = nodeU_chart.symm (nodeBel_psi 3 μ z) := by
  obtain ⟨δ, hδ, H⟩ := nodeBel_psi_S2_partial (s := 3) (m := 6) (by norm_num) (by norm_num) 2
  obtain ⟨μ, hμ0, hμR, hμ⟩ := nodeBel_small_nbhd_witness_partial 6 le_rfl hδ
  exact ⟨μ, hμ0, hμR, H μ hμR hμ⟩

end GWMemoir
