import GWMemoir.AreaPStokes
import GWMemoir.AreaHReg
import GWMemoir.SobolevAlgebraH

/-!
# Decay at a nodal point from the class `(3, δ₀)`

A map `f : ℂ → E`, continuous, `C¹` off `0`, whose polar reading
`(s, t) ↦ β(s - s₀) ℓ(f(e^{-2π(s+it)}) - f(0))` is in `H^{3,δ₀}(ℝ × S¹)` for every linear form
`ℓ`, decays at `0` of order `γ = δ₀ / 2π` (`AreaPDecay`): `‖f(w) - f(0)‖ ≤ C |w|^γ` and
`‖Df(w)‖ ≤ C |w|^(γ - 1)` near `0`.  No differentiability at `0` is used.

* `areaP_ae_eq_of_weak`: a bounded measurable function whose weak derivative of order `(0, 0)` is
  in `L²` agrees with it almost everywhere; in particular it is in `L²`.
* `areaP_sobolev_rep`: a bounded continuous function of class `H^{3,δ}` is differentiable on the
  open strip `ℝ × (0, 1)`, and it and its first partial derivatives are bounded by
  `K e^{-δ|s|}` there (`sobolev_embedding`).
* **`areaP_decay_of_polar`**: the decay of order `δ₀ / 2π` of `f` at `0`, for `0 < δ₀ ≤ 2π`.
-/

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The weak derivative of order `(0, 0)` -/

section Weak

/-- **The weak derivative of order `(0, 0)`**: a bounded measurable function `F` with
`∫ F φ = ∫ g φ` for all test functions, `g ∈ L²`, agrees with `g` almost everywhere. -/
theorem areaP_ae_eq_of_weak {F g : ℝ × ℝ → ℝ} {M : ℝ} (hFm : AEStronglyMeasurable F cyl)
    (hFb : ∀ x, |F x| ≤ M) (hw : HasWeakDeriv 0 0 F g) (hg : MemLp g 2 cyl) :
    F =ᵐ[cyl] g := by
  have key : ∀ n : ℕ, ∀ᵐ x ∂cyl, x.1 ∈ Icc (-(n : ℝ)) n → F x = g x := by
    intro n
    obtain ⟨χ, hχ, hχ0, hχ1, hχb⟩ :=
      exists_cutoff (a := -(n : ℝ) - 1) (b := n + 1) (c := -(n : ℝ)) (d := n) (by linarith)
        (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) (by linarith)
    have hχab : ∀ s, |χ s| ≤ 1 := fun s => abs_le.2 ⟨by linarith [(hχb s).1], (hχb s).2⟩
    have hsm : SmPer (fun x : ℝ × ℝ => χ x.1) := ⟨hχ.comp contDiff_fst, fun _ _ => rfl⟩
    have hM : 0 ≤ M := (abs_nonneg _).trans (hFb 0)
    set B : Set (ℝ × ℝ) := Icc (-(n : ℝ) - 1) (n + 1) ×ˢ univ with hB
    have hBm : MeasurableSet B := measurableSet_Icc.prod MeasurableSet.univ
    have hI : MemLp (B.indicator fun _ => M) 2 cyl :=
      memLp_indicator_const 2 hBm M (Or.inr (by rw [hB, cyl_slab]; exact ENNReal.ofReal_ne_top))
    have hχF : MemLp (fun x => χ x.1 * F x) 2 cyl := by
      refine hI.of_le ((hχ.continuous.comp continuous_fst).aestronglyMeasurable.mul hFm)
        (ae_of_all _ fun x => ?_)
      simp only [Real.norm_eq_abs, abs_mul]
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx, abs_of_nonneg hM]
        calc |χ x.1| * |F x| ≤ 1 * M := mul_le_mul (hχab _) (hFb x) (abs_nonneg _) zero_le_one
          _ = M := one_mul M
      · rw [indicator_of_notMem hx, abs_zero]
        have h0 : χ x.1 = 0 := by
          apply hχ0
          simp only [hB, mem_prod, mem_Icc, mem_univ, and_true, not_and_or, not_le] at hx
          rcases hx with h | h
          · exact Or.inl h.le
          · exact Or.inr h.le
        simp [h0]
    have hχg := memLp_cutoff_mul hχ.continuous hχab hg
    have hh : MemLp (fun x => χ x.1 * F x - χ x.1 * g x) 2 cyl := hχF.sub hχg
    have h0 := ae_eq_zero_of_forall_test hh fun φ hφ => by
      have hψ := hφ.mul_smPer hsm
      have e1 := hw _ hψ
      simp only [pD_zero, add_zero, pow_zero, one_mul] at e1
      have e2 : (fun x => (χ x.1 * F x - χ x.1 * g x) * φ x) =
          fun x => (χ x.1 * F x) * φ x - (χ x.1 * g x) * φ x := by
        funext x; ring
      rw [e2, integral_sub (hφ.integrable_mul hχF) (hφ.integrable_mul hχg), sub_eq_zero]
      have a1 : (fun x => (χ x.1 * F x) * φ x) = fun x => F x * (χ x.1 * φ x) := by
        funext x; ring
      have a2 : (fun x => (χ x.1 * g x) * φ x) = fun x => g x * (χ x.1 * φ x) := by
        funext x; ring
      rw [a1, a2]
      exact e1
    filter_upwards [h0] with x hx hxI
    have h1 : χ x.1 = 1 := (hχ1 x.1 hxI).1
    simp only [h1, one_mul, Pi.zero_apply] at hx
    exact sub_eq_zero.1 hx
  rw [← ae_all_iff] at key
  filter_upwards [key] with x hx
  refine hx ⌈|x.1|⌉₊ ⟨?_, ?_⟩
  · linarith [neg_abs_le x.1, Nat.le_ceil |x.1|]
  · linarith [le_abs_self x.1, Nat.le_ceil |x.1|]

end Weak

/-! ## 2. The continuous representative and its bounds -/

section Rep

/-- **A bounded continuous function of class `H^{3,δ}`** is differentiable on the open strip
`ℝ × (0, 1)` with partial derivatives `g₁₀`, `g₀₁`, and it and these are bounded by
`K e^{-δ|s|}` there. -/
theorem areaP_sobolev_rep {F : ℝ × ℝ → ℝ} {δ M : ℝ} (hδ : 0 ≤ δ) (hFc : Continuous F)
    (hFb : ∀ x, |F x| ≤ M) (hH : MemH 3 δ F) :
    ∃ K : ℝ, ∃ g₁₀ g₀₁ : ℝ × ℝ → ℝ, ∀ x ∈ openStrip,
      HasFDerivAt F (g₁₀ x • ContinuousLinearMap.fst ℝ ℝ ℝ +
        g₀₁ x • ContinuousLinearMap.snd ℝ ℝ ℝ) x ∧
      |F x| ≤ K * Real.exp (-(δ * |x.1|)) ∧ |g₁₀ x| ≤ K * Real.exp (-(δ * |x.1|)) ∧
      |g₀₁ x| ≤ K * Real.exp (-(δ * |x.1|)) := by
  obtain ⟨g0, hg0, hg0w⟩ := hH 0 0 (by norm_num)
  have hg0L := memLp_of_weighted hδ hg0w
  have hae := areaP_ae_eq_of_weak hFc.aestronglyMeasurable hFb hg0 hg0L
  have hL : MemLp F 2 cyl := hg0L.ae_eq hae.symm
  set w : H 3 hδ := (⟨hL.toLp F, memH_congr hH hL.coeFn_toLp.symm⟩ : Hsub 3 hδ) with hw
  obtain ⟨g, hg, hd⟩ := SobAlg.sobolev_embedding hδ w
  obtain ⟨hc00, hae00, hb00⟩ := hg 0 0 (by norm_num)
  have h1 : g 0 0 =ᵐ[cyl] F := by
    refine hae00.symm.trans ?_
    exact (dv_idx0 (H.toSub w)).trans hL.coeFn_toLp
  have heq : EqOn (g 0 0) F openStrip := by
    have h2 : g 0 0 =ᵐ[(volume : Measure (ℝ × ℝ)).restrict openStrip] F := by
      rw [cyl_eq_restrict] at h1
      exact ae_restrict_of_ae_restrict_of_subset (prod_mono le_rfl Ioo_subset_Ioc_self) h1
    exact Measure.eqOn_open_of_ae_eq h2 isOpen_openStrip hc00.continuousOn hFc.continuousOn
  set B : ℝ := SobAlg.Csup δ * (CylinderSobolev.idx 2).card * ‖w‖ ^ 2 with hB
  have hbd : ∀ a b, a + b + 2 ≤ 3 → ∀ x, |g a b x| ≤ √B * Real.exp (-(δ * |x.1|)) := by
    intro a b hab x
    have h3 := Real.abs_le_sqrt ((hg a b hab).2.2 x)
    rw [abs_mul, abs_of_pos (wt_pos δ x)] at h3
    have hwt : wt δ x = Real.exp (δ * |x.1|) := rfl
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm, ← hwt]
    exact h3
  refine ⟨√B, g 1 0, g 0 1, fun x hx => ⟨?_, ?_, hbd 1 0 (by norm_num) x,
    hbd 0 1 (by norm_num) x⟩⟩
  · have hev : g 0 0 =ᶠ[𝓝 x] F := by
      filter_upwards [isOpen_openStrip.mem_nhds hx] with y hy using heq hy
    exact (hd 0 0 (by norm_num) x).congr_of_eventuallyEq hev.symm
  · rw [← heq hx]; exact hbd 0 0 (by norm_num) x

end Rep

/-! ## 3. Polar coordinates `w = e^{-2π(s+it)}` -/

section Polar

open Real in
/-- The derivative of `(s, t) ↦ -2π(s + it)`. -/
def areaPLin : ℝ × ℝ →L[ℝ] ℂ :=
  (-2 * π : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (1 : ℂ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Complex.I)

lemma areaPLin_apply (v : ℝ × ℝ) :
    areaPLin v = -2 * Real.pi * ((v.1 : ℂ) + (v.2 : ℂ) * Complex.I) := by
  simp only [areaPLin, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.real_smul]
  push_cast; ring

lemma expPolar_eq_exp_lin : expPolar = fun q => Complex.exp (areaPLin q) :=
  funext fun q => by rw [areaPLin_apply]; rfl

lemma areaP_hasFDerivAt_expPolar (p : ℝ × ℝ) :
    HasFDerivAt expPolar (expPolar p • areaPLin) p := by
  have h := (areaPLin.hasFDerivAt (x := p)).cexp
  rw [← expPolar_eq_exp_lin] at h
  rwa [show Complex.exp (areaPLin p) = expPolar p by rw [expPolar_eq_exp_lin]] at h

/-- The point `(s, t)`, `t ∈ (0, 1)`, with `e^{-2π(s+it)} = w`, for `w ∉ ℝ`. -/
def areaPPre (w : ℂ) : ℝ × ℝ :=
  (-Real.log ‖w‖ / (2 * Real.pi), (Real.pi - Complex.arg (-w)) / (2 * Real.pi))

lemma expPolar_areaPPre {w : ℂ} (hw : w ≠ 0) : expPolar (areaPPre w) = w := by
  have hw' : -w ≠ 0 := neg_ne_zero.2 hw
  have hπ := Real.pi_pos
  have ha : -2 * Real.pi * (areaPPre w).1 = Real.log ‖w‖ := by
    simp only [areaPPre]; field_simp
  have hb : -2 * Real.pi * (areaPPre w).2 = Complex.arg (-w) - Real.pi := by
    simp only [areaPPre]; field_simp; ring
  have e : -2 * (Real.pi : ℂ) * (((areaPPre w).1 : ℂ) + ((areaPPre w).2 : ℂ) * Complex.I) =
      Complex.log (-w) - Real.pi * Complex.I := by
    have e1 : -2 * (Real.pi : ℂ) * (((areaPPre w).1 : ℂ) + ((areaPPre w).2 : ℂ) * Complex.I) =
        ((-2 * Real.pi * (areaPPre w).1 : ℝ) : ℂ) +
          ((-2 * Real.pi * (areaPPre w).2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e1, ha, hb, Complex.log, norm_neg]
    push_cast; ring
  unfold expPolar
  rw [e, Complex.exp_sub, Complex.exp_log hw', Complex.exp_pi_mul_I]
  ring

lemma areaPPre_mem {w : ℂ} (hw : w.im ≠ 0) : areaPPre w ∈ openStrip := by
  have h1 := Complex.neg_pi_lt_arg (-w)
  have h2 : Complex.arg (-w) < Real.pi :=
    Complex.arg_lt_pi_iff.2 (Or.inr (by simpa using hw))
  have hπ := Real.pi_pos
  refine ⟨mem_univ _, ?_, ?_⟩
  · simp only [areaPPre]; apply div_pos <;> linarith
  · simp only [areaPPre]; rw [div_lt_one (by linarith)]; linarith

lemma areaPPre_fst_gt {w : ℂ} (hw : w ≠ 0) {S : ℝ} (hr : ‖w‖ < Real.exp (-2 * Real.pi * S)) :
    S < (areaPPre w).1 := by
  have hπ := Real.pi_pos
  have hl : Real.log ‖w‖ < -2 * Real.pi * S := by
    rw [← Real.log_exp (-2 * Real.pi * S)]
    exact Real.log_lt_log (norm_pos_iff.2 hw) hr
  simp only [areaPPre]
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- `|w|^{δ/2π} = e^{-δ s}` for `w = e^{-2π(s+it)}`. -/
lemma areaP_rpow_eq {δ : ℝ} (p : ℝ × ℝ) :
    ‖expPolar p‖ ^ (δ / (2 * Real.pi)) = Real.exp (-(δ * p.1)) := by
  rw [norm_expPolar, ← Real.exp_mul]
  congr 1
  field_simp

end Polar

/-! ## 4. The decay -/

section DecayPolar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The polar reading `(s, t) ↦ β(s - s₀) ℓ(f(e^{-2π(s+it)}) - f(0))` of `f` at `0`. -/
def areaPPolar (f : ℂ → E) (s₀ : ℝ) (ℓ : E →L[ℝ] ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (p.1 - s₀) * ℓ (f (expPolar p) - f 0)

lemma areaPPolar_continuous {f : ℂ → E} (hf : Continuous f) (s₀ : ℝ) (ℓ : E →L[ℝ] ℝ) :
    Continuous (areaPPolar f s₀ ℓ) := by
  unfold areaPPolar
  exact (Real.smoothTransition.continuous.comp (continuous_fst.sub continuous_const)).mul
    (ℓ.continuous.comp ((hf.comp continuous_expPolar).sub continuous_const))

lemma areaPPolar_bdd {f : ℂ → E} (hf : Continuous f) (s₀ : ℝ) (ℓ : E →L[ℝ] ℝ) :
    ∃ M, ∀ p, |areaPPolar f s₀ ℓ p| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ)
    (Real.exp (-2 * Real.pi * s₀))).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨‖ℓ‖ * (C + ‖f 0‖), fun p => ?_⟩
  have hC0 : ‖f 0‖ ≤ C := hC 0 (Metric.mem_closedBall_self (Real.exp_pos _).le)
  unfold areaPPolar
  by_cases hp : p.1 ≤ s₀
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, abs_zero]
    exact mul_nonneg (norm_nonneg _) (by linarith [norm_nonneg (f 0)])
  · push Not at hp
    have hmem : expPolar p ∈ Metric.closedBall (0 : ℂ) (Real.exp (-2 * Real.pi * s₀)) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_expPolar]
      exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc Real.smoothTransition (p.1 - s₀) * |ℓ (f (expPolar p) - f 0)|
        ≤ 1 * (‖ℓ‖ * ‖f (expPolar p) - f 0‖) :=
          mul_le_mul (Real.smoothTransition.le_one _) (ℓ.le_opNorm _) (abs_nonneg _) zero_le_one
      _ ≤ ‖ℓ‖ * (C + ‖f 0‖) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hC _ hmem]))
            (norm_nonneg _)

/-- The radius `e^{-2π(max(s₀, 0) + 1)}` below which the cut-off of the polar reading is `1`. -/
def areaPRad (s₀ : ℝ) : ℝ := Real.exp (-2 * Real.pi * (max s₀ 0 + 1))

lemma areaPRad_pos (s₀ : ℝ) : 0 < areaPRad s₀ := Real.exp_pos _

/-- **One coordinate**: for `w ∉ ℝ` with `|w| < r`, `|ℓ(f(w) - f(0))| ≤ K |w|^γ` and
`|ℓ(Df(w) z)| ≤ K |w|^(γ - 1) |z|`, `γ = δ / 2π`. -/
theorem areaP_polar_clm {f : ℂ → E} (hf : Continuous f)
    (hC1 : ∀ w : ℂ, w ≠ 0 → ContDiffAt ℝ 1 f w) {δ s₀ : ℝ} (hδ : 0 ≤ δ) (ℓ : E →L[ℝ] ℝ)
    (hH : MemH 3 δ (areaPPolar f s₀ ℓ)) :
    ∃ K : ℝ, ∀ w : ℂ, w.im ≠ 0 → ‖w‖ < areaPRad s₀ →
      |ℓ (f w - f 0)| ≤ K * ‖w‖ ^ (δ / (2 * Real.pi)) ∧
      ∀ z, |ℓ (fderiv ℝ f w z)| ≤ K * ‖w‖ ^ (δ / (2 * Real.pi) - 1) * ‖z‖ := by
  obtain ⟨M, hM⟩ := areaPPolar_bdd hf s₀ ℓ
  obtain ⟨K, g₁₀, g₀₁, hK⟩ :=
    areaP_sobolev_rep hδ (areaPPolar_continuous hf s₀ ℓ) hM hH
  have hπ := Real.pi_pos
  refine ⟨K, fun w hw hwr => ?_⟩
  have hw0 : w ≠ 0 := fun h => hw (by simp [h])
  set p := areaPPre w with hp
  have hpw : expPolar p = w := expPolar_areaPPre hw0
  have hS : max s₀ 0 + 1 < p.1 := areaPPre_fst_gt hw0 hwr
  have hp1 : 0 < p.1 := by linarith [le_max_right s₀ 0]
  obtain ⟨hD, hF, h10, h01⟩ := hK p (areaPPre_mem hw)
  rw [abs_of_pos hp1] at hF h10 h01
  have hK0 : 0 ≤ K := by
    have := (abs_nonneg _).trans hF
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hnw : ‖w‖ ^ (δ / (2 * Real.pi)) = Real.exp (-(δ * p.1)) := by
    rw [← hpw]; exact areaP_rpow_eq p
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  -- near `p` the cut-off is `1`
  have hev : ∀ᶠ q in 𝓝 p, areaPPolar f s₀ ℓ q = ℓ (f (expPolar q)) - ℓ (f 0) := by
    have : ∀ᶠ q : ℝ × ℝ in 𝓝 p, s₀ + 1 < q.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds (by linarith [le_max_left s₀ 0]))
    filter_upwards [this] with q hq
    rw [areaPPolar, Real.smoothTransition.one_of_one_le (by linarith), one_mul, map_sub]
  have hval : areaPPolar f s₀ ℓ p = ℓ (f w - f 0) := by
    rw [hev.self_of_nhds, map_sub, hpw]
  refine ⟨?_, fun z => ?_⟩
  · rw [← hval, hnw]; exact hF
  -- the chain rule at `p`
  have hfd : HasFDerivAt f (fderiv ℝ f w) w :=
    ((hC1 w hw0).differentiableAt one_ne_zero).hasFDerivAt
  rw [← hpw] at hfd
  have hch : HasFDerivAt (fun q => ℓ (f (expPolar q)))
      ((ℓ.comp (fderiv ℝ f (expPolar p))).comp (expPolar p • areaPLin)) p :=
    ℓ.hasFDerivAt.comp p (hfd.comp p (areaP_hasFDerivAt_expPolar p))
  have hch' : HasFDerivAt (fun q => ℓ (f (expPolar q)))
      (g₁₀ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₀₁ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine (hD.add_const (ℓ (f 0))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with q hq
    rw [hq]; ring
  have huniq := hch.unique hch'
  rw [hpw] at huniq
  -- evaluate at the preimage of `z`
  set c : ℂ := -(z / w) / (2 * Real.pi : ℝ) with hc
  set v : ℝ × ℝ := (c.re, c.im) with hv
  have hLv : w * areaPLin v = z := by
    rw [areaPLin_apply]
    have : ((v.1 : ℂ) + (v.2 : ℂ) * Complex.I) = c := Complex.re_add_im c
    rw [this, hc]
    have h2 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
    field_simp
    push_cast
    ring
  have hval' := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) huniq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at hval'
  rw [hLv] at hval'
  have hcn : ‖c‖ = ‖z‖ / (2 * Real.pi * ‖w‖) := by
    rw [hc, norm_div, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    field_simp
  have hre : |v.1| ≤ ‖c‖ := Complex.abs_re_le_norm c
  have him : |v.2| ≤ ‖c‖ := Complex.abs_im_le_norm c
  rw [hval']
  have hpow : ‖w‖ ^ (δ / (2 * Real.pi) - 1) = Real.exp (-(δ * p.1)) / ‖w‖ := by
    rw [Real.rpow_sub_one hwpos.ne', hnw]
  rw [hpow]
  calc |g₁₀ p * v.1 + g₀₁ p * v.2| ≤ |g₁₀ p| * |v.1| + |g₀₁ p| * |v.2| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ K * Real.exp (-(δ * p.1)) * ‖c‖ + K * Real.exp (-(δ * p.1)) * ‖c‖ := by
        gcongr
    _ = K / Real.pi * (Real.exp (-(δ * p.1)) / ‖w‖) * ‖z‖ := by
        rw [hcn]; field_simp; ring
    _ ≤ K * (Real.exp (-(δ * p.1)) / ‖w‖) * ‖z‖ := by
        gcongr
        exact div_le_self hK0 (by linarith [Real.pi_gt_three])

/-- A bound between functions continuous at `w` holding at the points off the real axis near
`w` holds at `w`. -/
lemma areaP_le_of_im {φ ψ : ℂ → ℝ} {w : ℂ} (hφ : ContinuousAt φ w) (hψ : ContinuousAt ψ w)
    (h : ∀ᶠ y in 𝓝 w, y.im ≠ 0 → φ y ≤ ψ y) : φ w ≤ ψ w := by
  by_cases hw : w.im ≠ 0
  · exact h.self_of_nhds hw
  push Not at hw
  set c : ℝ → ℂ := fun ε => w + ε * Complex.I with hcdef
  have hc : Tendsto c (𝓝[>] 0) (𝓝 w) := by
    have hcc : Continuous c := by fun_prop
    have h0 : c 0 = w := by simp [c]
    have := hcc.tendsto 0
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), φ (c ε) ≤ ψ (c ε) := by
    filter_upwards [hc.eventually h, self_mem_nhdsWithin] with ε h1 h2
    refine h1 ?_
    have h2' : (0 : ℝ) < ε := h2
    simp [c, hw, h2'.ne']
  exact le_of_tendsto_of_tendsto (hφ.tendsto.comp hc) (hψ.tendsto.comp hc) hev

/-- **Decay at a nodal point from the class `(3, δ)` in polar coordinates**: a continuous map
`f : ℂ → E`, `C¹` off `0`, whose polar readings `areaPPolar f s₀ ℓ` are in `H^{3,δ}` for every
linear form `ℓ`, decays at `0` of order `δ / 2π`. -/
theorem areaP_decay_of_polar [FiniteDimensional ℝ E] {f : ℂ → E} (hf : Continuous f)
    (hC1 : ∀ w : ℂ, w ≠ 0 → ContDiffAt ℝ 1 f w) {δ s₀ : ℝ} (hδ : 0 < δ)
    (hH : ∀ ℓ : E →L[ℝ] ℝ, MemH 3 δ (areaPPolar f s₀ ℓ)) :
    AreaPDecay f 0 (δ / (2 * Real.pi)) := by
  set γ := δ / (2 * Real.pi) with hγ
  have hγ0 : 0 < γ := by positivity
  set e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFunL
  set ℓ : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj i).comp (e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))
  choose K hK using fun i => areaP_polar_clm hf hC1 hδ.le (ℓ i) (hH (ℓ i))
  set Km := ∑ i, |K i| with hKmdef
  have hKm0 : 0 ≤ Km := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKm : ∀ i, K i ≤ Km := fun i => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |K i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  set A := ‖(e.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)‖
  have hA : 0 ≤ A := norm_nonneg _
  set C := A * Km
  have hC0 : 0 ≤ C := mul_nonneg hA hKm0
  have hnorm : ∀ x : E, ∀ B, 0 ≤ B → (∀ i, |ℓ i x| ≤ B) → ‖x‖ ≤ A * B := by
    intro x B hB h
    have h1 : ‖e x‖ ≤ B := (pi_norm_le_iff_of_nonneg hB).2 fun i => by
      simpa [ℓ, Real.norm_eq_abs] using h i
    calc ‖x‖ = ‖(e.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E) (e x)‖ := by simp
      _ ≤ A * ‖e x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ A * B := mul_le_mul_of_nonneg_left h1 hA
  have main : ∀ w : ℂ, w.im ≠ 0 → ‖w‖ < areaPRad s₀ →
      ‖f w - f 0‖ ≤ C * ‖w‖ ^ γ ∧ ‖fderiv ℝ f w‖ ≤ C * ‖w‖ ^ (γ - 1) := by
    intro w hw hwr
    have hpos : 0 ≤ ‖w‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
    have hpos' : 0 ≤ ‖w‖ ^ (γ - 1) := Real.rpow_nonneg (norm_nonneg _) _
    constructor
    · have := hnorm (f w - f 0) (Km * ‖w‖ ^ γ) (mul_nonneg hKm0 hpos) fun i =>
        ((hK i w hw hwr).1).trans (mul_le_mul_of_nonneg_right (hKm i) hpos)
      rw [mul_assoc]; exact this
    · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 hpos') fun z => ?_
      have := hnorm (fderiv ℝ f w z) (Km * ‖w‖ ^ (γ - 1) * ‖z‖)
        (mul_nonneg (mul_nonneg hKm0 hpos') (norm_nonneg _)) fun i =>
          ((hK i w hw hwr).2 z).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hKm i) hpos') (norm_nonneg _))
      calc ‖fderiv ℝ f w z‖ ≤ A * (Km * ‖w‖ ^ (γ - 1) * ‖z‖) := this
        _ = C * ‖w‖ ^ (γ - 1) * ‖z‖ := by ring
  refine ⟨C, areaPRad s₀, hC0, areaPRad_pos s₀, fun w hw0 hwr => ?_⟩
  rw [sub_zero] at hwr ⊢
  have hopen : ∀ᶠ y in 𝓝 w, ‖y‖ < areaPRad s₀ :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hwr
  have hC1w := hC1 w hw0
  refine ⟨hC1w.differentiableAt one_ne_zero, ?_, ?_⟩
  · apply areaP_le_of_im (φ := fun y => ‖f y - f 0‖) (ψ := fun y => C * ‖y‖ ^ γ)
    · exact ((hf.sub continuous_const).norm).continuousAt
    · exact (continuous_const.mul
        (continuous_norm.rpow_const fun _ => Or.inr hγ0.le)).continuousAt
    · filter_upwards [hopen] with y hy him using (main y him hy).1
  · apply areaP_le_of_im (φ := fun y => ‖fderiv ℝ f y‖) (ψ := fun y => C * ‖y‖ ^ (γ - 1))
    · exact (hC1w.fderiv_right (m := 0) (by simp)).continuousAt.norm
    · exact continuousAt_const.mul
        (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.2 hw0)))
    · filter_upwards [hopen] with y hy him using (main y him hy).2

/-- `areaP_decay_of_polar` as `AreaPDecayAt`, for `0 < δ ≤ 2π`. -/
theorem areaP_decayAt_of_polar [FiniteDimensional ℝ E] {f : ℂ → E} (hf : Continuous f)
    (hC1 : ∀ w : ℂ, w ≠ 0 → ContDiffAt ℝ 1 f w) {δ s₀ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) (hH : ∀ ℓ : E →L[ℝ] ℝ, MemH 3 δ (areaPPolar f s₀ ℓ)) :
    AreaPDecayAt f 0 :=
  ⟨δ / (2 * Real.pi), by positivity, (div_le_one (by positivity)).2 hδ',
    areaP_decay_of_polar hf hC1 hδ hH⟩

end DecayPolar

end GWMemoir
