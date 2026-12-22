import GWMemoir.P1TTa4

/-!
# The coefficients for two charts at `D₁₂₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 and
Lemmas 3.14–3.17 (transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal maps).

Two charts at `D₁₂₃` have the marked points `χ⁻¹(λ), −e₂, χ⁻¹(λκ)` and `χ⁻¹(λ′), −e₂, χ⁻¹(λ′κ′)` on the
ghost sphere.  With `w = (σ, τ) ∈ ℂ²`, `c′ = c(a′)`, the domain maps are

* `D(1/u) = 1/(e^{2πσ}(u + τ))` on the main sphere, in the coordinate `u = 1/χ`;
* `C(z) = λ(z + τc′)/(λ′ + τc′)` on the ghost sphere, so that `C(λ′) = λ` and `C(λ′κ′) = λκ` for
  `κ′ = κ + (κ − 1)τc′/λ′`;

and the gluing parameters are related by `c(a) = λ e^{−2πσ} c′/(λ′ + τc′)`.

* `p1ttU`: the coordinate `u`; **`p1tt_cf_U`**: the main-sphere map in this coordinate;
* `p1ttDm`, `p1ttB`, `p1ttA`: the coefficient `d₋` and the two parameter maps;
* **`p1tt_coef`**: these are coefficients in the sense of `GWMemoir.P1ttCoef` near every `w₀`;
* **`p1tt_cg_marks`**: the images of the marked points of the ghost sphere.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open GWMemoir.Neck GWMemoir.Neck.Trans257

noncomputable section

namespace GWMemoir

/-! ## 1. The coordinate `1/χ` -/

/-- **The point with `1/χ = u`.** -/
def p1ttU (u : ℂ) : S2 := p1ng1Inv 1 (nodeU_chart.symm u)

lemma p1tt_inv_smooth {b : ℂ} (hb : b ≠ 0) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1ng1Inv b) :=
  (nodeSaMfd_mobD (p := 0) (q := b) (r := 1) (t := 0) one_ne_zero (by simpa using hb)).contMDiff

lemma contMDiff_p1ttU : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ p1ttU :=
  (p1tt_inv_smooth one_ne_zero).comp contMDiff_p1nf4_chiSymm

lemma p1ttU_of {u : ℂ} (hu : u ≠ 0) : p1ttU u = nodeU_chart.symm (1 / u) := by
  rw [p1ttU, p1ng1_inv_of _ (nodeSa_chi_symm_ne _) (by rwa [nodeSa_chi_chi_symm]),
    nodeSa_chi_chi_symm]

lemma p1ttU_zero : p1ttU 0 = -pt 2 := by
  rw [p1ttU, p1ng1Inv, nodeSaMfd_mob_pole (nodeSa_chi_symm_ne _) (by
    rw [nodeSa_chi_chi_symm]; simp)]

lemma p1ttU_one : p1ttU 1 = pt 0 := by
  rw [p1ttU_of one_ne_zero, div_one, nodeSa_chi_symm_one]

lemma p1ttU_negI : p1ttU (-Complex.I) = pt 1 := by
  rw [p1ttU_of (neg_ne_zero.2 Complex.I_ne_zero), ← nodeSa_chi_symm_I]
  congr 1
  rw [one_div, inv_neg, Complex.inv_I, neg_neg]

lemma p1ttU_ne (u : ℂ) : p1ttU u ≠ pt 2 := by
  by_cases hu : u = 0
  · rw [hu, p1ttU_zero]; exact (pt_ne_neg 2).symm
  · rw [p1ttU_of hu, ← nodeSa_chi_symm_zero]
    intro h
    have := congrArg nodeU_chart h
    rw [nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at this
    exact one_div_ne_zero hu this

/-- The coordinate `1/χ`. -/
def p1ttUi (y : S2) : ℂ := nodeU_chart (p1ng1Inv 1 y)

lemma p1tt_inv_ne {y : S2} (hy : y ≠ pt 2) : p1ng1Inv 1 y ≠ -pt 2 := by
  intro h
  by_cases hn : y = -pt 2
  · rw [hn, p1ng1Inv, nodeSaMfd_mob_neg] at h
    exact nodeSa_chi_symm_ne _ h
  · by_cases h0 : nodeU_chart y = 0
    · exact hy (by rw [← nodeSa_chi_symm_chi hn, h0, nodeSa_chi_symm_zero])
    · rw [p1ng1_inv_of _ hn h0] at h
      exact nodeSa_chi_symm_ne _ h

lemma p1ttU_Ui {y : S2} (hy : y ≠ pt 2) : p1ttU (p1ttUi y) = y := by
  rw [p1ttU, p1ttUi, nodeSa_chi_symm_chi (p1tt_inv_ne hy)]
  by_cases hn : y = -pt 2
  · have e : p1ng1Inv 1 (-pt 2) = nodeU_chart.symm 0 := by
      rw [p1ng1Inv, nodeSaMfd_mob_neg, zero_div]
    rw [hn, e]
    exact p1ttU_zero
  · have h0 : nodeU_chart y ≠ 0 := fun h0 => hy (by
      rw [← nodeSa_chi_symm_chi hn, h0, nodeSa_chi_symm_zero])
    rw [p1ng1_inv_of _ hn h0]
    change p1ttU _ = y
    rw [p1ttU_of (one_div_ne_zero h0), one_div_one_div, nodeSa_chi_symm_chi hn]

lemma p1ttUi_U (u : ℂ) : p1ttUi (p1ttU u) = u := by
  by_cases hu : u = 0
  · rw [hu, p1ttU_zero, p1ttUi, p1ng1Inv, nodeSaMfd_mob_neg, zero_div, nodeSa_chi_chi_symm]
  · rw [p1ttU_of hu, p1ttUi, p1ng1_inv_of _ (nodeSa_chi_symm_ne _) (by
      rw [nodeSa_chi_chi_symm]; exact one_div_ne_zero hu), nodeSa_chi_chi_symm,
      nodeSa_chi_chi_symm, one_div_one_div]

lemma p1ttU_injective : Injective p1ttU := LeftInverse.injective p1ttUi_U

/-- The coordinate `1/χ` is `C^∞` off `e₂`. -/
lemma contMDiffAt_p1ttUi {y : S2} (hy : y ≠ pt 2) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ p1ttUi y :=
  ContMDiffAt.comp (g := nodeU_chart) y (contMDiffAt_holChart (s := -1) (hs := by norm_num)
    ((nodeSa_mem_chi_source_iff _).2 (p1tt_inv_ne hy))) (p1tt_inv_smooth one_ne_zero).contMDiffAt

/-! ## 2. The coefficients -/

/-- `κ₂ = τ`. -/
def p1ttK2 (p : ℂ × ℂ × ℂ) : ℂ := p.2.2

/-- `d₊ = σ`. -/
def p1ttDp (p : ℂ × ℂ × ℂ) : ℂ := p.2.1

/-- **`e^{2π d₋} = λ/(λ′ + τc′)`**, extended to all parameters. -/
def p1ttDm (l l' : ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  Complex.log (l / l') / (2 * Real.pi) - p1ncLfLg (p.2.2 * sdnl_cZ p.1 / l')

/-- **The gluing parameter of the first chart**, `c(b) = e^{2π(d₋ − d₊)} c(a′)`. -/
def p1ttB (l l' : ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  p1pm (Complex.exp (2 * Real.pi * (p1ttDm l l' p - p1ttDp p))) p.1

/-- **The gluing parameter of the second chart**, `c(a′) = e^{2πσ} λ′ c(a)/(λ − e^{2πσ} τ c(a))`. -/
def p1ttA (l l' : ℂ) (q : ℂ × ℂ × ℂ) : ℂ :=
  p1pm (Complex.exp (2 * Real.pi * q.2.1) * l' /
    (l - Complex.exp (2 * Real.pi * q.2.1) * q.2.2 * sdnl_cZ q.1)) q.1

variable {l l' : ℂ}

/-- **The main-sphere map in the coordinate `1/χ`**: `u ↦ e^{2πσ}(u + τ)`. -/
theorem p1tt_cf_U (p : ℂ × ℂ × ℂ) (u : ℂ) :
    p1Mob (p1ttCf (fun _ => 0) p1ttK2 p1ttDp p) (p1ttU u) =
      p1ttU (Complex.exp (2 * Real.pi * p.2.1) * (u + p.2.2)) := by
  have hLa : p ∈ p1ttLa (W := ℂ × ℂ) (fun _ => 0) p1ttK2 := by
    change (1 : ℂ) - 0 * _ * _ ≠ 0
    rw [zero_mul, zero_mul, sub_zero]; exact one_ne_zero
  set E := Complex.exp (2 * Real.pi * p.2.1) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hEn : Complex.exp (-2 * Real.pi * p1ttDp p) = E⁻¹ := by
    rw [hE, ← Complex.exp_neg]; congr 1; simp only [p1ttDp]; ring
  have hg : ∀ z, p1Mob (p1ng1GhT E p.2.2 0) (nodeU_chart.symm z) =
      nodeU_chart.symm (E * (z + p.2.2)) := fun z => by
    rw [p1ng1_mob_ghT hE0 (by simp) (by simp)]; congr 1; simp
  have hI : Continuous (p1ng1Inv 1) := (p1tt_inv_smooth one_ne_zero).continuous
  have key := p1ng1_eq_of_chi (f := fun y => p1Mob (p1ttCf (fun _ => 0) p1ttK2 p1ttDp p)
      (p1ng1Inv 1 y)) (g := fun y => p1ng1Inv 1 (p1Mob (p1ng1GhT E p.2.2 0) y))
    ((contMDiff_p1Mob_left _).continuous.comp hI)
    (hI.comp (contMDiff_p1Mob_left _).continuous)
    (F := {0} ∪ {-p.2.2}) ((finite_singleton _).union (finite_singleton _)) (fun om hom => ?_)
      (nodeU_chart.symm u)
  · change p1Mob _ (p1ng1Inv 1 (nodeU_chart.symm u)) =
      p1ng1Inv 1 (p1Mob _ (nodeU_chart.symm u)) at key
    rw [hg] at key
    exact key
  simp only [mem_union, mem_singleton_iff, not_or] at hom
  obtain ⟨h0, h1⟩ := hom
  have h1' : om + p.2.2 ≠ 0 := fun e => h1 (by linear_combination e)
  have h2 : 1 + p1ttK2 p * (1 / om) ≠ 0 := fun e => h1' (by
    have : om + p.2.2 = om * (1 + p1ttK2 p * (1 / om)) := by simp only [p1ttK2]; field_simp
    rw [this, e, mul_zero])
  change p1Mob _ (p1ng1Inv 1 (nodeU_chart.symm om)) = p1ng1Inv 1 (p1Mob _ (nodeU_chart.symm om))
  rw [hg]
  change p1Mob _ (p1ttU om) = p1ttU _
  rw [p1ttU_of h0, p1ttU_of (mul_ne_zero hE0 h1'), p1tt_cf_chi hLa h2, hEn]
  congr 1
  have h3 : 1 + p1ttK2 p * (1 / om) = (om + p.2.2) / om := by simp only [p1ttK2]; field_simp
  rw [h3, zero_mul, add_zero]
  field_simp

/-- `e^{2π d₋} = λ/(λ′ + τc′)` where `|τc′/λ′| ≤ 1/2`. -/
lemma p1tt_exp_dm (hl : l ≠ 0) (hl' : l' ≠ 0) {p : ℂ × ℂ × ℂ}
    (hu : ‖p.2.2 * sdnl_cZ p.1 / l'‖ ≤ 1 / 2) :
    l' + p.2.2 * sdnl_cZ p.1 ≠ 0 ∧
      Complex.exp (2 * Real.pi * p1ttDm l l' p) = l / (l' + p.2.2 * sdnl_cZ p.1) := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have h1 := p1nc_lf_one_add_ne hu
  have h2 : l' + p.2.2 * sdnl_cZ p.1 = l' * (1 + p.2.2 * sdnl_cZ p.1 / l') := by field_simp
  refine ⟨by rw [h2]; exact mul_ne_zero hl' h1, ?_⟩
  rw [p1ttDm, mul_sub, Complex.exp_sub, p1nc_lf_Lg_exp hu, mul_div_cancel₀ _ hpi,
    Complex.exp_log (div_ne_zero hl hl'), h2, div_div]

/-- **The images of the marked points of the ghost sphere**: `C(−e₂) = −e₂`, `C(χ⁻¹λ′) = χ⁻¹λ`,
`C(χ⁻¹(λ′κ′)) = χ⁻¹(λκ)` for `κ′ = κ + (κ − 1)τc′/λ′`. -/
theorem p1tt_cg_marks (hl : l ≠ 0) (hl' : l' ≠ 0) {p : ℂ × ℂ × ℂ}
    (hu : ‖p.2.2 * sdnl_cZ p.1 / l'‖ ≤ 1 / 2) (κ : ℂ) :
    p1Mob (p1ttCg (fun _ => 0) p1ttK2 (p1ttDm l l') p) (-pt 2) = -pt 2 ∧
    p1Mob (p1ttCg (fun _ => 0) p1ttK2 (p1ttDm l l') p) (nodeU_chart.symm l') =
      nodeU_chart.symm l ∧
    p1Mob (p1ttCg (fun _ => 0) p1ttK2 (p1ttDm l l') p)
      (nodeU_chart.symm (l' * (κ + (κ - 1) * (p.2.2 * sdnl_cZ p.1 / l')))) =
      nodeU_chart.symm (l * κ) := by
  have hLa : p ∈ p1ttLa (W := ℂ × ℂ) (fun _ => 0) p1ttK2 := by
    change (1 : ℂ) - 0 * _ * _ ≠ 0
    rw [zero_mul, zero_mul, sub_zero]; exact one_ne_zero
  obtain ⟨hne, hexp⟩ := p1tt_exp_dm hl hl' hu
  have hC : ∀ z, p1Mob (p1ttCg (fun _ => 0) p1ttK2 (p1ttDm l l') p) (nodeU_chart.symm z) =
      nodeU_chart.symm (l / (l' + p.2.2 * sdnl_cZ p.1) * (z + p.2.2 * sdnl_cZ p.1)) := fun z => by
    rw [p1tt_cg_chi hLa (by rw [zero_mul, add_zero]; exact one_ne_zero), hexp, zero_mul, add_zero,
      div_one]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · -- the point `−e₂` is the only one not in the range of `χ⁻¹`
    by_contra h
    set y := p1Mob (p1ttCg (fun _ => 0) p1ttK2 (p1ttDm l l') p) (-pt 2) with hy
    set α := l / (l' + p.2.2 * sdnl_cZ p.1) with hα
    have hα0 : α ≠ 0 := div_ne_zero hl hne
    have e1 := hC (nodeU_chart y / α - p.2.2 * sdnl_cZ p.1)
    rw [sub_add_cancel, mul_div_cancel₀ _ hα0, nodeSa_chi_symm_chi h] at e1
    exact nodeSa_chi_symm_ne _ (p1Mob_injective _ e1)
  · rw [hC, div_mul_cancel₀ _ hne]
  · rw [hC]
    congr 1
    field_simp
    ring

/-! ## 3. The hypotheses of the neck data -/

/-- **`p1ttHyp` for the coefficients of two charts at `D₁₂₃`**, for all heights. -/
theorem p1tt_hyp (hl : l ≠ 0) (hl' : Real.exp (-2 * Real.pi) < ‖l'‖) (w₀ : ℂ × ℂ) :
    ∃ M, 0 ≤ M ∧ ∀ h₁, 3 * M + 1 ≤ h₁ → ∃ ε > 0,
      p1ttHyp ε (Metric.ball w₀ 1) h₁ (p1ttB l l') (fun _ => 0) p1ttK2 p1ttDp (p1ttDm l l') M := by
  have hl'0 : l' ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hl')
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set m₀ := Complex.log (l / l') / (2 * Real.pi) with hm₀
  set M := ‖m₀‖ + ‖w₀‖ + 2 with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M, hM0, fun h₁ hh => ⟨h257_ρ h₁, h257_ρ_pos (by linarith), ?_⟩⟩
  have hh0 : 0 < h₁ := by linarith
  have hsmall : M * Real.exp (-2 * Real.pi * (1 + h₁)) ≤ 1 / 8 := by
    have h1 := Real.add_one_le_exp (2 * Real.pi * (1 + h₁))
    have hE : Real.exp (-2 * Real.pi * (1 + h₁)) * Real.exp (2 * Real.pi * (1 + h₁)) = 1 := by
      rw [← Real.exp_add]; simp
    have hEp := Real.exp_pos (-2 * Real.pi * (1 + h₁))
    have key : 8 * M ≤ Real.exp (2 * Real.pi * (1 + h₁)) := by nlinarith
    nlinarith
  have hw : ∀ w ∈ Metric.ball w₀ 1, ‖w.1‖ ≤ ‖w₀‖ + 1 ∧ ‖w.2‖ ≤ ‖w₀‖ + 1 := fun w hw => by
    have h1 : ‖w - w₀‖ < 1 := by rwa [← dist_eq_norm]
    have h2 : ‖w‖ ≤ ‖w₀‖ + 1 := by
      have := norm_add_le w₀ (w - w₀); rw [add_sub_cancel] at this; linarith
    exact ⟨(norm_fst_le w).trans h2, (norm_snd_le w).trans h2⟩
  have hn0 := norm_nonneg m₀
  have hw0 := norm_nonneg w₀
  -- the size of `τc′/λ′`
  have hu : ∀ p ∈ tr257_dom (h257_ρ h₁) (Metric.ball w₀ 1),
      ‖p.2.2 * sdnl_cZ p.1 / l'‖ ≤ 1 / 8 := fun p hp => by
    by_cases ha : p.1 = 0
    · rw [ha, sdnl_cZ_zero, mul_zero, zero_div, norm_zero]; norm_num
    have hlen := p1tt_len_gt hh0.le ha hp.1.le
    have hw2 : ‖p.2.2‖ ≤ M := ((hw _ hp.2).2).trans (by linarith)
    rw [norm_div, norm_mul, p1nc_lf_norm_cZ ha]
    have hl'p : 0 < ‖l'‖ := norm_pos_iff.2 hl'0
    rw [div_le_iff₀ hl'p]
    have h1 : Real.exp (-2 * Real.pi * (glLength p.1 + 2)) ≤
        Real.exp (-2 * Real.pi * (1 + h₁)) * Real.exp (-2 * Real.pi) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    calc ‖p.2.2‖ * Real.exp (-2 * Real.pi * (glLength p.1 + 2))
        ≤ M * (Real.exp (-2 * Real.pi * (1 + h₁)) * Real.exp (-2 * Real.pi)) := by gcongr
      _ = M * Real.exp (-2 * Real.pi * (1 + h₁)) * Real.exp (-2 * Real.pi) := by ring
      _ ≤ 1 / 8 * ‖l'‖ := by gcongr
  have hdm : ∀ p ∈ tr257_dom (h257_ρ h₁) (Metric.ball w₀ 1), ‖p1ttDm l l' p‖ ≤ M := fun p hp => by
    have h1 := hu p hp
    have h2 := p1nc_lf_Lg_le (h1.trans (by norm_num))
    calc ‖p1ttDm l l' p‖ ≤ ‖m₀‖ + ‖p1ncLfLg (p.2.2 * sdnl_cZ p.1 / l')‖ := norm_sub_le _ _
      _ ≤ M := by linarith
  have hdp : ∀ p ∈ tr257_dom (h257_ρ h₁) (Metric.ball w₀ 1), ‖p1ttDp p‖ ≤ M := fun p hp =>
    ((hw _ hp.2).1).trans (by linarith)
  have hcs : ContDiff ℝ ∞ (p1ttDm l l') := by
    have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ × ℂ => p.2.2 * sdnl_cZ p.1 / l' :=
      ((contDiff_snd.comp contDiff_snd).mul (sdnl_contDiff_cZ.comp contDiff_fst)).div_const _
    exact contDiff_const.sub (p1nc_lf_contDiff_Lg.comp h1)
  have hps : ContDiff ℝ ∞ p1ttDp := contDiff_fst.comp contDiff_snd
  have hdom : ∀ p ∈ tr257_dom (h257_ρ h₁) (Metric.ball w₀ 1),
      (Complex.exp (2 * Real.pi * (p1ttDm l l' p - p1ttDp p)), p.1) ∈ p1pmDom := fun p hp => by
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    change ‖Complex.exp (2 * Real.pi * (p1ttDm l l' p - p1ttDp p)) * sdnl_cZ p.1‖ < sdnl_η
    by_cases ha : p.1 = 0
    · rw [ha, sdnl_cZ_zero, mul_zero, norm_zero]; exact p1pm_η_pos
    have hlen := p1tt_len_gt hh0.le ha hp.1.le
    have hd : (p1ttDm l l' p - p1ttDp p).re ≤ 2 * M :=
      (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans (by linarith [hdm p hp, hdp p hp]))
    have hre : (2 * (Real.pi : ℂ) * (p1ttDm l l' p - p1ttDp p)).re =
        2 * Real.pi * (p1ttDm l l' p - p1ttDp p).re := by
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        Complex.re_ofReal_mul]
    rw [norm_mul, p1nc_lf_norm_cZ ha, Complex.norm_exp, ← Real.exp_add, sdnl_η, hre]
    refine Real.exp_lt_exp.2 ?_
    nlinarith
  exact
    { h_pos := hh0
      ε_pos := h257_ρ_pos hh0.le
      ε_le := le_rfl
      isOpen_V := Metric.isOpen_ball
      b_smooth := p1pm_contDiffOn.comp (((contDiff_const.mul (hcs.sub hps)).cexp).prodMk
        contDiff_fst).contDiffOn hdom
      b_zero := fun v _ => p1pm_zero _
      b_lt := fun q hq => by
        by_cases ha : q.1 = 0
        · rw [p1ttB, ha, p1pm_zero, norm_zero]; norm_num
        · exact (p1pm_spec (hdom q hq) ha).2.1
      b_ne := fun q hq ha => (p1pm_spec (hdom q hq) ha).1
      k1_smooth := contDiff_const
      k2_smooth := contDiff_snd.comp contDiff_snd
      dp_smooth := hps
      dm_smooth := hcs
      cb := fun q hq => p1pm_cZ (hdom q hq)
      k1_zero := fun _ _ => rfl
      M_nonneg := hM0
      k1_le := fun _ _ => by rw [norm_zero]; exact hM0
      k2_le := fun p hp => ((hw _ hp.2).2).trans (by linarith)
      dp_le := hdp
      dm_le := hdm
      small := hsmall
      big := hh }

/-- **The coefficients of two charts at `D₁₂₃` near `w₀`.** -/
theorem p1tt_coef (hl : l ≠ 0) (hl' : Real.exp (-2 * Real.pi) < ‖l'‖) (w₀ : ℂ × ℂ) :
    ∃ (M : ℝ) (Vw : Set (ℂ × ℂ)) (N : Set (ℂ × ℂ × ℂ)),
      P1ttCoef w₀ (p1ttB l l') (fun _ => 0) p1ttK2 p1ttDp (p1ttDm l l') (p1ttA l l') M Vw N ∧
      ∀ q ∈ N, ‖q.2.2 * sdnl_cZ (p1ttA l l' q) / l'‖ ≤ 1 / 2 := by
  have hl'0 : l' ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hl')
  obtain ⟨M, hM0, hyp⟩ := p1tt_hyp hl hl' w₀
  have hcZ : Continuous sdnl_cZ := sdnl_contDiff_cZ.continuous
  -- the factor of `c(a)`
  set γ : ℂ × ℂ × ℂ → ℂ := fun q => l - Complex.exp (2 * Real.pi * q.2.1) * q.2.2 * sdnl_cZ q.1
    with hγ
  set Λ : ℂ × ℂ × ℂ → ℂ := fun q => Complex.exp (2 * Real.pi * q.2.1) * l' / γ q with hΛ
  have hEs : ContDiff ℝ ∞ fun q : ℂ × ℂ × ℂ => Complex.exp (2 * Real.pi * q.2.1) :=
    (contDiff_const.mul (contDiff_fst.comp contDiff_snd)).cexp
  have hγs : ContDiff ℝ ∞ γ := contDiff_const.sub ((hEs.mul (contDiff_snd.comp contDiff_snd)).mul
    (sdnl_contDiff_cZ.comp contDiff_fst))
  have hγ0 : γ ((0 : ℂ), w₀) = l := by simp only [hγ]; rw [sdnl_cZ_zero, mul_zero, sub_zero]
  have hΛs : ∀ q, γ q ≠ 0 → ContDiffAt ℝ ∞ Λ q := fun q hq => by
    simp only [hΛ, div_eq_mul_inv]
    exact (hEs.contDiffAt.mul contDiffAt_const).mul (hγs.contDiffAt.inv hq)
  have hΛ0 : Λ ((0 : ℂ), w₀) ≠ 0 := by
    simp only [hΛ]; rw [hγ0]
    exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hl'0) hl
  have e1 : ∀ᶠ q in 𝓝 ((0 : ℂ), w₀), γ q ≠ 0 :=
    hγs.continuous.continuousAt.eventually_ne (by rw [hγ0]; exact hl)
  have hc2 : ContinuousAt (fun q : ℂ × ℂ × ℂ => (Λ q, q.1)) ((0 : ℂ), w₀) :=
    (hΛs _ (by rw [hγ0]; exact hl)).continuousAt.prodMk continuousAt_fst
  have e2 : ∀ᶠ q in 𝓝 ((0 : ℂ), w₀), (Λ q, q.1) ∈ p1pmDom :=
    hc2.preimage_mem_nhds (p1pm_isOpen_dom.mem_nhds (p1pm_W_sub_dom (p1pm_mem_W_zero hΛ0)))
  have hAs : ∀ q, γ q ≠ 0 → (Λ q, q.1) ∈ p1pmDom → ContDiffAt ℝ ∞ (p1ttA l l') q :=
    fun q hq hq2 => ContDiffAt.comp (g := fun p : ℂ × ℂ => p1pm p.1 p.2) q
      (p1pm_contDiffOn.contDiffAt (p1pm_isOpen_dom.mem_nhds hq2)) ((hΛs q hq).prodMk contDiffAt_fst)
  have hA0 : p1ttA l l' ((0 : ℂ), w₀) = 0 := p1pm_zero _
  have hAc : ContinuousAt (p1ttA l l') ((0 : ℂ), w₀) :=
    (hAs _ e1.self_of_nhds e2.self_of_nhds).continuousAt
  have e3 : ∀ᶠ q in 𝓝 ((0 : ℂ), w₀), ‖q.2.2 * sdnl_cZ (p1ttA l l' q) / l'‖ < 1 / 2 := by
    have h1 : ContinuousAt (fun q : ℂ × ℂ × ℂ => ‖q.2.2 * sdnl_cZ (p1ttA l l' q) / l'‖)
        ((0 : ℂ), w₀) :=
      (((continuous_snd.comp continuous_snd).continuousAt.mul
        (ContinuousAt.comp (g := sdnl_cZ) hcZ.continuousAt hAc)).div_const _).norm
    refine h1.eventually_lt_const ?_
    simp only
    rw [hA0, sdnl_cZ_zero, mul_zero, zero_div, norm_zero]; norm_num
  -- the second factor
  have hdms : Continuous (p1ttDm l l') := by
    obtain ⟨ε, -, H⟩ := hyp _ le_rfl; exact H.dm_smooth.continuous
  have hdps : Continuous p1ttDp := continuous_fst.comp continuous_snd
  have e4 : ∀ᶠ q in 𝓝 ((0 : ℂ), w₀),
      (Complex.exp (2 * Real.pi * (p1ttDm l l' (p1ttA l l' q, q.2) -
        p1ttDp (p1ttA l l' q, q.2))), p1ttA l l' q) ∈ p1pmDom := by
    have h1 : ContinuousAt (fun q : ℂ × ℂ × ℂ => (p1ttA l l' q, q.2)) ((0 : ℂ), w₀) :=
      hAc.prodMk continuousAt_snd
    have h2 : Continuous fun p : ℂ × ℂ × ℂ =>
        (Complex.exp (2 * Real.pi * (p1ttDm l l' p - p1ttDp p)), p.1) :=
      (Complex.continuous_exp.comp (continuous_const.mul (hdms.sub hdps))).prodMk continuous_fst
    have h3 := ContinuousAt.comp (g := fun p : ℂ × ℂ × ℂ =>
        (Complex.exp (2 * Real.pi * (p1ttDm l l' p - p1ttDp p)), p.1)) h2.continuousAt h1
    refine h3.preimage_mem_nhds (p1pm_isOpen_dom.mem_nhds ?_)
    simp only [comp_apply]
    rw [hA0]
    exact p1pm_W_sub_dom (p1pm_mem_W_zero (Complex.exp_ne_zero _))
  obtain ⟨N, hN, hNo, hN0⟩ := eventually_nhds_iff.1 ((e1.and e2).and (e3.and e4))
  refine ⟨M, Metric.ball w₀ 1, N, ?_, fun q hq => (hN q hq).2.1.le⟩
  obtain ⟨ε₀, -, H₀⟩ := hyp _ le_rfl
  exact
    { k1_smooth := H₀.k1_smooth
      k2_smooth := H₀.k2_smooth
      dp_smooth := H₀.dp_smooth
      dm_smooth := H₀.dm_smooth
      M_nonneg := hM0
      cpt := ⟨_, isCompact_closedBall w₀ 1, Metric.ball_subset_closedBall⟩
      mem := Metric.mem_ball_self one_pos
      hyp := hyp
      N_open := hNo
      N_mem := hN0
      par_smooth := fun q hq => (hAs q (hN q hq).1.1 (hN q hq).1.2).contDiffWithinAt
      par_b := fun q hq => by
        obtain ⟨⟨f1, f2⟩, f3, f4⟩ := hN q hq
        refine (p1pm_eq_iff f4).2 ?_
        obtain ⟨g1, g2⟩ := p1tt_exp_dm hl hl'0 (p := (p1ttA l l' q, q.2)) f3.le
        have hcA : sdnl_cZ (p1ttA l l' q) = Λ q * sdnl_cZ q.1 := p1pm_cZ f2
        rw [mul_sub, Complex.exp_sub, g2]
        simp only [p1ttDp] at g1 ⊢
        set E := Complex.exp (2 * Real.pi * q.2.1) with hE
        have hE0 : E ≠ 0 := Complex.exp_ne_zero _
        have h5 : l' + q.2.2 * sdnl_cZ (p1ttA l l' q) = l' * l / γ q := by
          rw [hcA]; simp only [hΛ]; rw [← hE, eq_div_iff f1]
          have h6 : E * l' / γ q * γ q = E * l' := div_mul_cancel₀ _ f1
          have h7 : γ q = l - E * q.2.2 * sdnl_cZ q.1 := rfl
          linear_combination (q.2.2 * sdnl_cZ q.1) * h6 + l' * h7
        rw [h5, hcA]
        simp only [hΛ]
        rw [← hE]
        field_simp
      par_ne := fun q hq ha => (p1pm_spec (hN q hq).1.2 ha).1
      par_zero := fun q _ ha => by rw [p1ttA, ha, p1pm_zero] }

end GWMemoir
