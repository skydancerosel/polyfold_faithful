import GWMemoir.P1NN9

/-!
# Two ghost-bubble charts of one stratum: the neck family of `μ_q` over a chart of the moved point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type) and Appendix 5.1, Theorem 5.1, for the ghost-bubble
charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Over `a = 0` the moved stabilization point is `q₀ = ψ_z⁻¹(w)`, `w = κ₀ + G(η)` in a chart `ψ_z`
of `S²` (`GWMemoir.p1nn_q0_fun`).  This file produces, for `w` near `κ₀`, the data of
`GWMemoir.p1nn_neck_nf` for `μ_{ψ_z⁻¹(w)}`: smooth global maps `Λ`, `d` on `ℂ × ℝ²` which near
`κ₀` are `Λ(a, w) = 1 + (λ(w) − 1)e^{−2π(S − 1)}` and `d(a, w) = d(λ(w))`,
`λ(w) = λ(χ(ψ_z⁻¹ w))` (`p1nn_neck_family`).  The shift `S` of the polar coordinates is any
number with `|λ(κ₀) − 1| e^{−2π(S − 1)} < η/2`, which holds for every large `S`
(`p1nn_exists_shift`).  Together with `GWMemoir.p1nn_neck_pull_isScSmooth` and
`GWMemoir.p1nn_dom_polar` this gives: on `{‖w − κ₀‖ < ρ}`, `D_{ψ_z⁻¹ w}` in the polar coordinates
of the node shifted by `S` is the lift `ψ_{(a,w)}`, and `(a, w, u) ↦ u ∘ ψ̄_{(a,w)}` is sc-smooth.

## Main results

* `p1nn_eta_pos`: the constant `η = lift257_η` of the Lipschitz bound is positive.
* `p1nn_exists_ext`: a map smooth near `w₀` agrees near `w₀` with a global smooth map that stays
  within `ε` of its value at `w₀` (bump function cut-off).
* `p1nnChLam`, `p1nn_chLam_contDiffOn`: `λ(w) = λ(χ(ψ_z⁻¹ w))` is smooth on the open set
  `p1nnChU z` of chart points whose point is not `e₀`, `e₂`, `−e₂`.
* **`p1nn_neck_family`**: the global data `Λ`, `d`, a radius `ρ`, with the hypotheses of
  `p1nn_neck_nf` on `{‖w − κ₀‖ < ρ}` and the identities of `p1nn_dom_polar` there.
* **`p1nn_neck_pull_comp`**: with the chart point `g(y)` sc-smooth in a parameter `y`,
  `(y, u) ↦ u ∘ ψ̄_{(0, g(y))}` is sc-smooth (for `g = κ₀ + G`, `G` of `p1nn_q0_fun`).
* `p1nn_exists_shift`: a shift `S` exists for every `κ₀`; `p1nn_neck_family_witness`: the
  hypotheses of `p1nn_neck_family` hold at the chart point of `e₁` (`λ = 1`), any `S`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold

noncomputable section

namespace GWMemoir

open Neck.Trans257 (lift257_η lift257_q)

/-! ## 1. Preliminaries -/

section Prelim

lemma p1nn_eta_pos : 0 < lift257_η := by
  have hq : 0 < lift257_q := lt_min (by norm_num) Neck.Trans257.pull257_ε₀_pos
  have hK := Neck.Trans257.lift257_Kκ_nonneg
  unfold Neck.Trans257.lift257_η
  positivity

lemma p1nn_eta_le : lift257_η ≤ 1 / 8 :=
  Neck.Trans257.lift257_η_le.trans Neck.Trans257.lift257_q_le

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **A global smooth map from a local one**: for `f` smooth on an open `U ∋ w₀` and `ε > 0`,
there are `ρ > 0` with `ball w₀ ρ ⊆ U` and a smooth `g` with `|g − f(w₀)| ≤ ε` everywhere and
`g = f` on `ball w₀ ρ`. -/
theorem p1nn_exists_ext {f : W → ℂ} {U : Set W} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {w₀ : W} (hw₀ : w₀ ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : W → ℂ) (ρ : ℝ), 0 < ρ ∧ ball w₀ ρ ⊆ U ∧ ContDiff ℝ ∞ g ∧
      (∀ w, ‖g w - f w₀‖ ≤ ε) ∧ ∀ w ∈ ball w₀ ρ, g w = f w := by
  set c := f w₀
  set V := U ∩ f ⁻¹' ball c ε with hV
  have hVo : IsOpen V := hf.continuousOn.isOpen_inter_preimage hU isOpen_ball
  have hw₀V : w₀ ∈ V := ⟨hw₀, mem_ball_self hε⟩
  obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.1 hVo w₀ hw₀V
  let θ : ContDiffBump w₀ := ⟨ε' / 4, ε' / 2, by positivity, by linarith⟩
  set g : W → ℂ := fun w => c + ((θ w : ℝ) : ℂ) * (f w - c) with hg
  have hθc : ContDiff ℝ ∞ fun w => ((θ w : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp θ.contDiff
  have hout : ∀ w, w ∉ ball w₀ ε' → w ∉ tsupport θ := by
    intro w hw h
    rw [θ.tsupport_eq] at h
    exact hw (lt_of_le_of_lt (mem_closedBall.1 h) (by simp [θ]; linarith))
  have hgc : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ ball w₀ ε'
    · have hfa : ContDiffAt ℝ ∞ f w := hf.contDiffAt (hU.mem_nhds (hball hw).1)
      exact contDiffAt_const.add (hθc.contDiffAt.mul (hfa.sub contDiffAt_const))
    · have hev : g =ᶠ[𝓝 w] fun _ => c := by
        filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds (hout w hw)] with y hy
        simp [hg, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hbd : ∀ w, ‖g w - c‖ ≤ ε := by
    intro w
    simp only [hg, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hw : w ∈ ball w₀ ε'
    · have h1 : ‖f w - c‖ < ε := by
        have := (hball hw).2
        simpa [dist_eq_norm] using this
      rw [abs_of_nonneg θ.nonneg]
      nlinarith [θ.le_one (x := w), θ.nonneg (x := w), norm_nonneg (f w - c)]
    · rw [image_eq_zero_of_notMem_tsupport (hout w hw)]
      simp [hε.le]
  refine ⟨g, ε' / 4, by positivity, fun w hw => (hball (mem_ball.2 (lt_of_lt_of_le
    (mem_ball.1 hw) (by linarith)))).1, hgc, hbd, fun w hw => ?_⟩
  have h1 : θ w = 1 := θ.one_of_mem_closedBall (mem_closedBall.2 (le_of_lt (by simpa using hw)))
  simp [hg, h1]

end Prelim

/-! ## 2. `λ` over a chart of the moved point -/

section Chart

/-- The chart points at `z` whose point is not `−e₂`, `e₀`, `e₂`. -/
def p1nnChU (z : S2) : Set E2 :=
  (extChartAt 𝓘(ℝ, E2) z).target ∩
    (extChartAt 𝓘(ℝ, E2) z).symm ⁻¹' {y : S2 | y ≠ -pt 2 ∧ y ≠ pt 0 ∧ y ≠ pt 2}

/-- **`λ(w) = λ(χ(ψ_z⁻¹ w))`.** -/
def p1nnChLam (z : S2) (w : E2) : ℂ :=
  p1nnLam (nodeU_chart ((extChartAt 𝓘(ℝ, E2) z).symm w))

lemma p1nn_isOpen_chU (z : S2) : IsOpen (p1nnChU z) := by
  refine (continuousOn_extChartAt_symm z).isOpen_inter_preimage (isOpen_extChartAt_target z) ?_
  have h1 : IsOpen {y : S2 | y ≠ -pt 2} := isOpen_ne
  have h2 : IsOpen {y : S2 | y ≠ pt 0} := isOpen_ne
  have h3 : IsOpen {y : S2 | y ≠ pt 2} := isOpen_ne
  exact h1.inter (h2.inter h3)

lemma p1nn_contDiffAt_lam {π : ℂ} (h : π ≠ 1) : ContDiffAt ℝ ∞ p1nnLam π := by
  have h' : Complex.I * (1 - π) ≠ 0 := mul_ne_zero Complex.I_ne_zero (sub_ne_zero.2 (Ne.symm h))
  have hc : ContDiffAt ℂ ∞ p1nnLam π :=
    (contDiffAt_id.mul contDiffAt_const).div (contDiffAt_const.mul (contDiffAt_const.sub
      contDiffAt_id)) h'
  exact hc.restrict_scalars ℝ

/-- **`λ` is smooth on `p1nnChU z`.** -/
theorem p1nn_chLam_contDiffOn (z : S2) : ContDiffOn ℝ ∞ (p1nnChLam z) (p1nnChU z) := by
  intro w hw
  obtain ⟨ht, hn, h0, -⟩ := hw
  have hsrc : (extChartAt 𝓘(ℝ, E2) z).symm w ∈ nodeU_chart.source :=
    (nodeSa_mem_chi_source_iff _).2 hn
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z).symm w :=
    (contMDiffOn_extChartAt_symm z).contMDiffAt ((isOpen_extChartAt_target z).mem_nhds ht)
  have h2 := (contMDiffAt_holChart (-1) (by norm_num) hsrc).comp w h1
  have h3 : ContDiffAt ℝ ∞ (fun w => nodeU_chart ((extChartAt 𝓘(ℝ, E2) z).symm w)) w :=
    contMDiffAt_iff_contDiffAt.1 h2
  exact ((p1nn_contDiffAt_lam (p1nn_chi_ne_one hn h0)).comp w h3).contDiffWithinAt

lemma p1nn_chLam_continuousOn (z : S2) : ContinuousOn (p1nnChLam z) (p1nnChU z) :=
  (p1nn_chLam_contDiffOn z).continuousOn

end Chart

/-! ## 3. The neck family -/

section Family

/-- **The neck family of `μ_q` over a chart of the moved point**: for `κ₀ ∈ p1nnChU z` with
`λ(κ₀)` in the slit plane and a shift `S` with `|λ(κ₀) − 1| e^{−2π(S − 1)} < η/2`, there are
`ρ > 0` and smooth `Λ`, `d` on `ℂ × ℝ²` with `|Λ − 1| ≤ 1/8` everywhere and, for
`‖w − κ₀‖ < ρ`: `w ∈ p1nnChU z`, `|Λ(a, w) − 1| ≤ η/2`,
`Λ(a, w) = 1 + (λ(w) − 1)e^{−2π(S − 1)}` and `d(a, w) = d(λ(w))`. -/
theorem p1nn_neck_family (z : S2) {κ₀ : E2} (hκ : κ₀ ∈ p1nnChU z)
    (hsl : p1nnChLam z κ₀ ∈ Complex.slitPlane) (S : ℝ)
    (hS : ‖p1nnChLam z κ₀ - 1‖ * ‖p1nnE (S - 1)‖ < lift257_η / 2) :
    ∃ (ρ : ℝ) (Λ dd : ℂ × E2 → ℂ), 0 < ρ ∧ ContDiff ℝ ∞ Λ ∧ ContDiff ℝ ∞ dd ∧
      (∀ p, ‖Λ p - 1‖ ≤ 1 / 8) ∧
      ∀ p : ℂ × E2, p.2 ∈ ball κ₀ ρ → p.2 ∈ p1nnChU z ∧ ‖Λ p - 1‖ ≤ lift257_η / 2 ∧
        Λ p = 1 + (p1nnChLam z p.2 - 1) * p1nnE (S - 1) ∧
        dd p = p1nnD (p1nnChLam z p.2) := by
  -- the slit-plane part of the chart domain
  set U₂ := p1nnChU z ∩ p1nnChLam z ⁻¹' Complex.slitPlane with hU₂
  have hU₂o : IsOpen U₂ := (p1nn_chLam_continuousOn z).isOpen_inter_preimage
    (p1nn_isOpen_chU z) Complex.isOpen_slitPlane
  -- `Λ`
  set f₁ : E2 → ℂ := fun w => 1 + (p1nnChLam z w - 1) * p1nnE (S - 1) with hf₁
  have hf₁c : ContDiffOn ℝ ∞ f₁ (p1nnChU z) :=
    contDiffOn_const.add (((p1nn_chLam_contDiffOn z).sub contDiffOn_const).mul contDiffOn_const)
  have hf₁0 : ‖f₁ κ₀ - 1‖ < lift257_η / 2 := by
    simp only [hf₁, add_sub_cancel_left, norm_mul]; exact hS
  set ε₁ := lift257_η / 2 - ‖f₁ κ₀ - 1‖ with hε₁
  obtain ⟨g₁, ρ₁, hρ₁, hb₁, hg₁c, hg₁b, hg₁e⟩ :=
    p1nn_exists_ext (p1nn_isOpen_chU z) hf₁c hκ (ε := ε₁) (by rw [hε₁]; linarith)
  -- `d`
  set f₂ : E2 → ℂ := fun w => p1nnD (p1nnChLam z w) with hf₂
  have hf₂c : ContDiffOn ℝ ∞ f₂ U₂ := by
    intro w hw
    have hl : ContDiffAt ℝ ∞ Complex.log (p1nnChLam z w) :=
      (Complex.contDiffAt_log hw.2).restrict_scalars ℝ
    have hL : ContDiffAt ℝ ∞ (p1nnChLam z) w :=
      (p1nn_chLam_contDiffOn z).contDiffAt ((p1nn_isOpen_chU z).mem_nhds hw.1)
    exact (((hl.comp w hL).neg).div_const _).contDiffWithinAt
  obtain ⟨g₂, ρ₂, hρ₂, -, hg₂c, -, hg₂e⟩ :=
    p1nn_exists_ext hU₂o hf₂c ⟨hκ, hsl⟩ (ε := 1) one_pos
  have hη := p1nn_eta_le
  refine ⟨min ρ₁ ρ₂, fun p => g₁ p.2, fun p => g₂ p.2, lt_min hρ₁ hρ₂,
    hg₁c.comp contDiff_snd, hg₂c.comp contDiff_snd, fun p => ?_, fun p hp => ?_⟩
  · have h1 := hg₁b p.2
    have h2 : ‖g₁ p.2 - 1‖ ≤ ‖g₁ p.2 - f₁ κ₀‖ + ‖f₁ κ₀ - 1‖ := by
      have := norm_add_le (g₁ p.2 - f₁ κ₀) (f₁ κ₀ - 1)
      rwa [sub_add_sub_cancel] at this
    change ‖g₁ p.2 - 1‖ ≤ 1 / 8
    linarith
  · have hp₁ : p.2 ∈ ball κ₀ ρ₁ := ball_subset_ball (min_le_left _ _) hp
    have hp₂ : p.2 ∈ ball κ₀ ρ₂ := ball_subset_ball (min_le_right _ _) hp
    refine ⟨hb₁ hp₁, ?_, hg₁e _ hp₁, hg₂e _ hp₂⟩
    have h1 := hg₁b p.2
    have h2 : ‖g₁ p.2 - 1‖ ≤ ‖g₁ p.2 - f₁ κ₀‖ + ‖f₁ κ₀ - 1‖ := by
      have := norm_add_le (g₁ p.2 - f₁ κ₀) (f₁ κ₀ - 1)
      rwa [sub_add_sub_cancel] at this
    change ‖g₁ p.2 - 1‖ ≤ lift257_η / 2
    linarith

/-- **A shift exists**: for every `l` there is `S` with `|l − 1| e^{−2π(S − 1)} < η/2`. -/
theorem p1nn_exists_shift (l : ℂ) : ∃ S : ℝ, ‖l - 1‖ * ‖p1nnE (S - 1)‖ < lift257_η / 2 := by
  have hη := p1nn_eta_pos
  have hpi := Real.pi_pos
  -- `e^{−2π(S−1)} ≤ 1/(2π(S−1))` for `S > 1`
  set K := ‖l - 1‖ * 4 / lift257_η / (2 * Real.pi) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K + 2, ?_⟩
  have hx : (0 : ℝ) < 2 * Real.pi * (K + 1) := by positivity
  have hE : ‖p1nnE (((K + 2 : ℝ) : ℂ) - 1)‖ = Real.exp (-(2 * Real.pi * (K + 1))) := by
    rw [p1nn_norm_E]; congr 1; simp; ring
  rw [hE]
  have hle : Real.exp (-(2 * Real.pi * (K + 1))) ≤ 1 / (1 + 2 * Real.pi * (K + 1)) := by
    have hae := Real.add_one_le_exp (2 * Real.pi * (K + 1))
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hn := norm_nonneg (l - 1)
  calc ‖l - 1‖ * Real.exp (-(2 * Real.pi * (K + 1)))
      ≤ ‖l - 1‖ * (1 / (1 + 2 * Real.pi * (K + 1))) := mul_le_mul_of_nonneg_left hle hn
    _ < lift257_η / 2 := by
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        have e : 2 * Real.pi * K = ‖l - 1‖ * 4 / lift257_η := by
          rw [hK]; field_simp
        have h4 : ‖l - 1‖ ≤ lift257_η / 4 * (2 * Real.pi * K) := by
          rw [e]; field_simp; linarith
        nlinarith

/-- **Witness**: the hypotheses of `p1nn_neck_family` hold at the chart point of `e₁` in the
chart at `e₁` (`λ = 1`), for every shift `S`. -/
theorem p1nn_neck_family_witness (S : ℝ) :
    extChartAt 𝓘(ℝ, E2) (pt 1 : S2) (pt 1) ∈ p1nnChU (pt 1) ∧
      p1nnChLam (pt 1) (extChartAt 𝓘(ℝ, E2) (pt 1 : S2) (pt 1)) ∈ Complex.slitPlane ∧
      ‖p1nnChLam (pt 1) (extChartAt 𝓘(ℝ, E2) (pt 1 : S2) (pt 1)) - 1‖ * ‖p1nnE (S - 1)‖ <
        lift257_η / 2 := by
  have hl : p1nnChLam (pt 1) (extChartAt 𝓘(ℝ, E2) (pt 1 : S2) (pt 1)) = 1 := by
    rw [p1nnChLam, extChartAt_to_inv, nodeU_chart_pt1, p1nnLam_I]
  refine ⟨⟨mem_extChartAt_target _, ?_⟩, ?_, ?_⟩
  · change (extChartAt 𝓘(ℝ, E2) (pt 1 : S2)).symm (extChartAt 𝓘(ℝ, E2) (pt 1 : S2) (pt 1)) ≠
        -pt 2 ∧ _ ∧ _
    rw [extChartAt_to_inv]
    refine ⟨fun h => ?_, p1nn_pt01.symm, p1nn_pt12⟩
    have := pt_ne_neg 2
    have h1 := congrArg (fun y : S2 => (y : E3) 2) h
    simp [pt] at h1
  · rw [hl]; exact Complex.one_mem_slitPlane
  · rw [hl, sub_self, norm_zero, zero_mul]
    linarith [p1nn_eta_pos]

end Family

/-! ## 4. Composition with an sc-smooth chart point -/

section Comp

variable (ℓ : ℕ) (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0) (hmono : StrictMono δs)

/-- **The pull-back with the moved point depending sc-smoothly on a parameter**: for `g`
continuous and sc-smooth on an open `U` of an sc-Banach space `Y` with values in the chart
points, and the data of `p1nn_neck_pull_isScSmooth` on an open `B ⊆ ℂ × ℝ²`,
`(y, u) ↦ u ∘ ψ̄_{(0, g(y))}` is sc-smooth on `{(y, u) | y ∈ U, (0, g y) ∈ B}`.  (In the
application `Y = E_{u₀}`, `g = κ₀ + G` with `G` of `GWMemoir.p1nn_q0_fun`.) -/
theorem p1nn_neck_pull_comp {Y : ScBanach} {U : Set (Y 0)} (hU : IsOpen U)
    {g : Y 0 → (ScBanach.const E2) 0} (hgc : ContinuousOn g U) (hgs : IsScSmooth U g)
    {B : Set (ℂ × E2)} (hB : IsOpen B) {Λ dd : ℂ × E2 → ℂ} (hd : ContDiff ℝ ∞ dd)
    (hΛ : ContDiff ℝ ∞ Λ) (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8)
    (hBs : ∀ p ∈ B, ‖Λ p - 1‖ ≤ lift257_η / 2) :
    IsScSmooth {yu : (Y.prod (Neck.Zs δs h0 hmono ℓ)) 0 | yu.1 ∈ U ∧ ((0 : ℂ), g yu.1) ∈ B}
      (fun yu => Comp51.c51_Φ ℓ δs h0 hmono (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ))
        ((((0 : ℂ), g yu.1) : ℂ × E2), yu.2)) := by
  set D := {yu : (Y.prod (Neck.Zs δs h0 hmono ℓ)) 0 | yu.1 ∈ U ∧ ((0 : ℂ), g yu.1) ∈ B}
    with hDdef
  have hcont : ContinuousOn (fun y => ((0 : ℂ), g y)) U := continuousOn_const.prodMk hgc
  have hUB : IsOpen (U ∩ (fun y => ((0 : ℂ), g y)) ⁻¹' B) := hcont.isOpen_inter_preimage hU hB
  have hDo : IsOpen D := hUB.preimage continuous_fst
  have hDd : IsScDomain (Y.prod (Neck.Zs δs h0 hmono ℓ)) D := p1nsi_isScDomain hDo
  have hfam := (p1nn_neck_pull_isScSmooth ℓ δs h0 hmono hB hd hΛ hΛb hBs).1
  -- the first component
  set e : (ScBanach.const E2) 0 → (ScBanach.const (ℂ × E2)) 0 := fun w => ((0 : ℂ), w) with he
  have he_s : IsScSmooth (E := ScBanach.const E2) (F := ScBanach.const (ℂ × E2)) univ e :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _)
      (contDiff_const.prodMk contDiff_id).contDiffOn
  have hfst : IsScSmooth D ((Y.prodFstOp (Neck.Zs δs h0 hmono ℓ)) 0) :=
    (Y.prodFstOp (Neck.Zs δs h0 hmono ℓ)).isScSmooth hDd
  have hg1 : IsScSmooth D (g ∘ (Y.prodFstOp (Neck.Zs δs h0 hmono ℓ)) 0) :=
    IsScSmooth.comp hDd (p1nsi_isScDomain hU) hgs hfst (fun yu hyu => hyu.1)
  have h1 : IsScSmooth D (e ∘ g ∘ (Y.prodFstOp (Neck.Zs δs h0 hmono ℓ)) 0) :=
    IsScSmooth.comp hDd (isScDomain_univ _) he_s hg1 (mapsTo_univ _ _)
  have h2 : IsScSmooth D ((Y.prodSndOp (Neck.Zs δs h0 hmono ℓ)) 0) :=
    (Y.prodSndOp (Neck.Zs δs h0 hmono ℓ)).isScSmooth hDd
  have hι := IsScSmooth.scPair hDd h1 h2
  have hmaps : MapsTo (scPair (e ∘ g ∘ (Y.prodFstOp (Neck.Zs δs h0 hmono ℓ)) 0)
      ((Y.prodSndOp (Neck.Zs δs h0 hmono ℓ)) 0)) D (Neck.famDom (Neck.Zs δs h0 hmono ℓ) B) :=
    fun yu hyu => hyu.2
  exact IsScSmooth.comp hDd (p1nsi_isScDomain (hB.preimage continuous_fst)) hfam hι hmaps

end Comp

end GWMemoir
