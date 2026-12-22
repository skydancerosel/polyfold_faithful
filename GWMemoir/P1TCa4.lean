import GWMemoir.P1TCa3

/-!
# Neck coefficients with all four parameters free

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 2.6 (Theorem 2.57)
and Section 3.3, for the transitions of `Z̄_{0,3}(ℙ¹, [ℙ¹])` at one neck.

The coefficients of `GWMemoir.p1tc1_neck` are taken as the coordinates
`v = (κ₁, κ₂, d₊, d₋) ∈ ℂ⁴`, and the gluing parameter of the source is
`c(b) = e^{2π(d₋ − d₊)} c(a′)`.  Near every `v₀` they satisfy the hypotheses
(`GWMemoir.p1tc1_coef`), also for `κ₁ ≠ 0`.  A transition then only needs a smooth map
`s ↦ (a′, v)`.

* `p1tcK1`, `p1tcK2`, `p1tcDp`, `p1tcDm`, `p1tcB`: the coefficients;
* **`p1tc1_coef`**: `P1tc1Coef v₀` for every `v₀`;
* `p1tcD`, `p1tcC`: the domain maps of the main sphere and of the ghost sphere;
* **`p1tcD_u`**, **`p1tcC_u`**: their values in the coordinates `u = 1/χ` of the ghost spheres.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Manifold
open Set Function Filter Metric Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

/-! ## 1. The coefficients -/

/-- The space of the coefficients `(κ₁, κ₂, d₊, d₋)`. -/
abbrev P1tcW : Type := ℂ × ℂ × ℂ × ℂ

/-- `κ₁`. -/
def p1tcK1 (p : ℂ × P1tcW) : ℂ := p.2.1

/-- `κ₂`. -/
def p1tcK2 (p : ℂ × P1tcW) : ℂ := p.2.2.1

/-- `d₊`. -/
def p1tcDp (p : ℂ × P1tcW) : ℂ := p.2.2.2.1

/-- `d₋`. -/
def p1tcDm (p : ℂ × P1tcW) : ℂ := p.2.2.2.2

/-- **The gluing parameter of the source**, `c(b) = e^{2π(d₋ − d₊)} c(a′)`. -/
def p1tcB (p : ℂ × P1tcW) : ℂ := p1pm (Complex.exp (2 * Real.pi * (p1tcDm p - p1tcDp p))) p.1

lemma p1tcB_zero (v : P1tcW) : p1tcB (0, v) = 0 := p1pm_zero _

lemma p1tc_smooth : ContDiff ℝ ∞ p1tcK1 ∧ ContDiff ℝ ∞ p1tcK2 ∧ ContDiff ℝ ∞ p1tcDp ∧
    ContDiff ℝ ∞ p1tcDm :=
  ⟨contDiff_fst.comp contDiff_snd, contDiff_fst.comp (contDiff_snd.comp contDiff_snd),
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)),
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))⟩

/-- The coordinates are bounded by the norm. -/
lemma p1tc_norm_le (p : ℂ × P1tcW) : ‖p1tcK1 p‖ ≤ ‖p.2‖ ∧ ‖p1tcK2 p‖ ≤ ‖p.2‖ ∧
    ‖p1tcDp p‖ ≤ ‖p.2‖ ∧ ‖p1tcDm p‖ ≤ ‖p.2‖ :=
  ⟨norm_fst_le _, (norm_fst_le _).trans (norm_snd_le _),
    ((norm_fst_le _).trans (norm_snd_le _)).trans (norm_snd_le _),
    ((norm_snd_le _).trans (norm_snd_le _)).trans (norm_snd_le _)⟩

/-- **The hypotheses of Theorem 2.57 for the four free parameters**, near every `v₀` and for every
large height. -/
theorem p1tc1_hyp_univ (v₀ : P1tcW) : ∀ h₁, 3 * (‖v₀‖ + 1) + 1 ≤ h₁ → ∃ ε > 0,
    p1tc1Hyp ε (Metric.ball v₀ 1) h₁ p1tcB p1tcK1 p1tcK2 p1tcDp p1tcDm (‖v₀‖ + 1) := by
  intro h₁ hh
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hv0 := norm_nonneg v₀
  set M := ‖v₀‖ + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  have hh0 : 0 < h₁ := by linarith
  have hsmall : M * Real.exp (-2 * Real.pi * (1 + h₁)) ≤ 1 / 8 := by
    have h1 := Real.add_one_le_exp (2 * Real.pi * (1 + h₁))
    have hE : Real.exp (-2 * Real.pi * (1 + h₁)) * Real.exp (2 * Real.pi * (1 + h₁)) = 1 := by
      rw [← Real.exp_add]; simp
    have hEp := Real.exp_pos (-2 * Real.pi * (1 + h₁))
    have key : 8 * M ≤ Real.exp (2 * Real.pi * (1 + h₁)) := by nlinarith
    nlinarith
  have hw : ∀ w ∈ Metric.ball v₀ 1, ‖w‖ ≤ M := fun w hw => by
    have h1 : ‖w - v₀‖ < 1 := by rwa [← dist_eq_norm]
    have := norm_add_le v₀ (w - v₀); rw [add_sub_cancel] at this; linarith
  obtain ⟨s1, s2, s3, s4⟩ := p1tc_smooth
  have hdom : ∀ p ∈ tr257_dom (h257_ρ h₁) (Metric.ball v₀ 1),
      (Complex.exp (2 * Real.pi * (p1tcDm p - p1tcDp p)), p.1) ∈ p1pmDom := fun p hp => by
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    change ‖Complex.exp (2 * Real.pi * (p1tcDm p - p1tcDp p)) * sdnl_cZ p.1‖ < sdnl_η
    by_cases ha : p.1 = 0
    · rw [ha, sdnl_cZ_zero, mul_zero, norm_zero]; exact p1pm_η_pos
    have hlen := p1tt_len_gt hh0.le ha hp.1.le
    obtain ⟨-, -, n3, n4⟩ := p1tc_norm_le p
    have hd : (p1tcDm p - p1tcDp p).re ≤ 2 * M :=
      (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans (by linarith [hw _ hp.2]))
    have hre : (2 * (Real.pi : ℂ) * (p1tcDm p - p1tcDp p)).re =
        2 * Real.pi * (p1tcDm p - p1tcDp p).re := by
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        Complex.re_ofReal_mul]
    rw [norm_mul, p1nc_lf_norm_cZ ha, Complex.norm_exp, ← Real.exp_add, sdnl_η, hre]
    refine Real.exp_lt_exp.2 ?_
    nlinarith
  exact ⟨h257_ρ h₁, h257_ρ_pos hh0.le,
    { h_pos := hh0
      ε_pos := h257_ρ_pos hh0.le
      ε_le := le_rfl
      isOpen_V := Metric.isOpen_ball
      b_smooth := p1pm_contDiffOn.comp (((contDiff_const.mul (s4.sub s3)).cexp).prodMk
        contDiff_fst).contDiffOn hdom
      b_zero := fun v _ => p1pm_zero _
      b_lt := fun q hq => by
        by_cases ha : q.1 = 0
        · rw [p1tcB, ha, p1pm_zero, norm_zero]; norm_num
        · exact (p1pm_spec (hdom q hq) ha).2.1
      b_ne := fun q hq ha => (p1pm_spec (hdom q hq) ha).1
      k1_smooth := s1
      k2_smooth := s2
      dp_smooth := s3
      dm_smooth := s4
      cb := fun q hq => p1pm_cZ (hdom q hq)
      M_nonneg := hM0
      k1_le := fun p hp => (p1tc_norm_le p).1.trans (hw _ hp.2)
      k2_le := fun p hp => (p1tc_norm_le p).2.1.trans (hw _ hp.2)
      dp_le := fun p hp => (p1tc_norm_le p).2.2.1.trans (hw _ hp.2)
      dm_le := fun p hp => (p1tc_norm_le p).2.2.2.trans (hw _ hp.2)
      small := hsmall
      big := hh }⟩

/-- **The four free parameters are neck coefficients near every `v₀`**, also with `κ₁ ≠ 0`. -/
theorem p1tc1_coef (v₀ : P1tcW) :
    P1tc1Coef v₀ p1tcB p1tcK1 p1tcK2 p1tcDp p1tcDm (‖v₀‖ + 1) (Metric.ball v₀ 1) :=
  ⟨p1tc_smooth.1, p1tc_smooth.2.1, p1tc_smooth.2.2.1, p1tc_smooth.2.2.2, by positivity,
    ⟨_, isCompact_closedBall v₀ 1, Metric.ball_subset_closedBall⟩,
    Metric.mem_ball_self one_pos, p1tc1_hyp_univ v₀⟩

/-! ## 2. The domain maps -/

/-- **The domain map of the main sphere**, `D(χ⁻¹z) = χ⁻¹(e^{−2πd₊}(z + κ₁c′)/(1 + κ₂z))`. -/
abbrev p1tcD (p : ℂ × P1tcW) : S2 → S2 := p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp p)

/-- **The domain map of the ghost sphere**, `C(χ⁻¹z) = χ⁻¹(e^{2πd₋}(z + κ₂c′)/(1 + κ₁z))`. -/
abbrev p1tcC (p : ℂ × P1tcW) : S2 → S2 := p1Mob (p1ttCg p1tcK1 p1tcK2 p1tcDm p)

/-- **The main map at the points of the neck**: `D(χ⁻¹(c′u)) = χ⁻¹(c w)`,
`w = e^{−2πd₋}(u + κ₁)/(1 + κ₂c′u)`, `c = e^{2π(d₋ − d₊)}c′`. -/
theorem p1tcD_u {p : ℂ × P1tcW} (hp : p ∈ p1ttLa p1tcK1 p1tcK2) {u : ℂ}
    (hu : 1 + p1tcK2 p * sdnl_cZ p.1 * u ≠ 0) :
    p1tcD p (nodeU_chart.symm (sdnl_cZ p.1 * u)) =
      nodeU_chart.symm (Complex.exp (2 * Real.pi * (p1tcDm p - p1tcDp p)) * sdnl_cZ p.1 *
        (Complex.exp (-2 * Real.pi * p1tcDm p) * ((u + p1tcK1 p) /
          (1 + p1tcK2 p * sdnl_cZ p.1 * u)))) := by
  have hu' : 1 + p1tcK2 p * (sdnl_cZ p.1 * u) ≠ 0 := by rwa [← mul_assoc]
  rw [p1tcD, p1tt_cf_chi hp hu']
  congr 1
  have e : Complex.exp (2 * Real.pi * (p1tcDm p - p1tcDp p)) =
      Complex.exp (-2 * Real.pi * p1tcDp p) * (Complex.exp (-2 * Real.pi * p1tcDm p))⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  have h0 := Complex.exp_ne_zero (-2 * Real.pi * p1tcDm p)
  rw [e]
  field_simp

/-- **The ghost map in the coordinate `u = 1/χ`**: `u ↦ e^{−2πd₋}(u + κ₁)/(1 + κ₂c′u)`. -/
theorem p1tcC_u {p : ℂ × P1tcW} (hp : p ∈ p1ttLa p1tcK1 p1tcK2) {u : ℂ}
    (hu : 1 + p1tcK2 p * sdnl_cZ p.1 * u ≠ 0) :
    p1tcC p (p1ttU u) = p1ttU (Complex.exp (-2 * Real.pi * p1tcDm p) * ((u + p1tcK1 p) /
      (1 + p1tcK2 p * sdnl_cZ p.1 * u))) := by
  set Q := Complex.exp (-2 * Real.pi * p1tcDm p) with hQ
  have hQ0 : Q ≠ 0 := Complex.exp_ne_zero _
  have hQi : Complex.exp (2 * Real.pi * p1tcDm p) = Q⁻¹ := by
    rw [hQ, ← Complex.exp_neg]; congr 1; ring
  have hdet : 1 - p1tcK1 p * (p1tcK2 p * sdnl_cZ p.1) ≠ 0 := by
    have h : 1 - p1tcK1 p * p1tcK2 p * sdnl_cZ p.1 ≠ 0 := hp
    rwa [mul_assoc] at h
  set m := p1tcK2 p * sdnl_cZ p.1 with hm
  have hg : ∀ z, 1 + m * z ≠ 0 → p1Mob (p1ng1GhT Q (p1tcK1 p) m) (nodeU_chart.symm z) =
      nodeU_chart.symm (Q * ((z + p1tcK1 p) / (1 + m * z))) := fun z hz =>
    p1ng1_mob_ghT hQ0 hdet hz
  have hI : Continuous (p1ng1Inv 1) := (p1tt_inv_smooth one_ne_zero).continuous
  have key := p1ng1_eq_of_chi (f := fun y => p1tcC p (p1ng1Inv 1 y))
    (g := fun y => p1ng1Inv 1 (p1Mob (p1ng1GhT Q (p1tcK1 p) m) y))
    ((contMDiff_p1Mob_left _).continuous.comp hI)
    (hI.comp (contMDiff_p1Mob_left _).continuous)
    (F := {0} ∪ ({-p1tcK1 p} ∪ {-m⁻¹})) ((finite_singleton _).union
      ((finite_singleton _).union (finite_singleton _))) (fun om hom => ?_) (nodeU_chart.symm u)
  · change p1tcC p (p1ng1Inv 1 (nodeU_chart.symm u)) =
      p1ng1Inv 1 (p1Mob _ (nodeU_chart.symm u)) at key
    rw [hg u hu] at key
    exact key
  simp only [mem_union, mem_singleton_iff, not_or] at hom
  obtain ⟨h0, h1, h2⟩ := hom
  have h1' : om + p1tcK1 p ≠ 0 := fun e => h1 (by linear_combination e)
  have h2' : 1 + m * om ≠ 0 := fun e => by
    have hm0 : m ≠ 0 := fun h => by rw [h, zero_mul, add_zero] at e; exact one_ne_zero e
    apply h2
    field_simp
    linear_combination e
  have h3 : 1 + p1tcK1 p * (1 / om) ≠ 0 := fun e => h1' (by
    have : om + p1tcK1 p = om * (1 + p1tcK1 p * (1 / om)) := by field_simp
    rw [this, e, mul_zero])
  change p1tcC p (p1ng1Inv 1 (nodeU_chart.symm om)) = p1ng1Inv 1 (p1Mob _ (nodeU_chart.symm om))
  rw [hg om h2']
  change p1tcC p (p1ttU om) = p1ttU _
  rw [p1ttU_of h0, p1ttU_of (mul_ne_zero hQ0 (div_ne_zero h1' h2')), p1tcC, p1tt_cg_chi hp h3, hQi,
    ← hm]
  congr 1
  have h4 : 1 + p1tcK1 p * (1 / om) = (om + p1tcK1 p) / om := by field_simp
  rw [h4]
  field_simp

/-- `p ∈ Λ` over `a′ = 0`. -/
lemma p1tc_mem_La_zero {p : ℂ × P1tcW} (h : p.1 = 0) : p ∈ p1ttLa p1tcK1 p1tcK2 := p1ttLa_zero h

end GWMemoir
