import GWMemoir.General.HolomorphicLimits
import GWMemoir.General.LoopInequality

/-!
# `J`-holomorphic maps on cylinders: action and energy

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104) and the weights `δ ∈ (0, 2π)` of Section 1.2.  The cylinder is the
strip `{s₁ ≤ Re z ≤ s₂}` with period `i`; `J` is compatible with `ω`.

* `ActionCover om J`: finitely many charts with primitives of `ω`.
* `ActionCover.exists_loop_inequality`: the isoperimetric inequality for short loops in `Q`.
* `exp_decay_of_le_deriv`: `Φ ≤ κ Φ'` gives `Φ(T) ≤ e^{-(d - T)/κ} Φ(d)`.
* `InChart`: a part of a cylinder which is mapped into one chart ball; **`InChart.integral_mass`**:
  its energy is the difference of the actions of its boundary circles;
  `InChart.abs_action_le`: the isoperimetric inequality for the circles.

The decay estimate itself is in `GWMemoir.General.CylinderDecay`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}

/-! ## 1. Charts with primitives of the symplectic form -/

/-- Finitely many chart balls with uniform constants, and a primitive of `ω` in each of them. -/
structure ActionCover (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) extends
    HolCover om J where
  /-- The primitives. -/
  P : Q → AreaPrim E
  om_eq : ∀ q ∈ I, ∀ y ∈ closedBall (chartAt E q q) (R q / 2), (P q).om y = inChart om.form q y

theorem exists_actionCover [CompactSpace Q] (ht : IsTame om J) : Nonempty (ActionCover om J) := by
  choose R hR using fun q : Q => exists_chartDomain J q
  have h1 : ∀ q : Q, ∃ A : AreaPrim E, ∀ y, ‖y - chartAt E q q‖ < R q / 2 →
      A.om y = inChart om.form q y := fun q => by
    have hsub : ball (chartAt E q q) (R q) ⊆ (extChartAt 𝓘(ℝ, E) q).target := by
      simpa using (hR q).sub
    exact exists_local_primitive om.toClosed hsub (by linarith [(hR q).pos])
      (by linarith [(hR q).pos])
  choose A hA using h1
  obtain ⟨Λ, hΛ⟩ := exists_holCover_of ht (R := fun q => R q / 2) fun q =>
    (hR q).mono (by linarith [(hR q).pos]) (by linarith [(hR q).pos])
  refine ⟨{ Λ with P := A, om_eq := fun q hq y hy => hA q y ?_ }⟩
  change y ∈ closedBall (chartAt E q q) (Λ.R q / 2) at hy
  rw [hΛ, mem_closedBall, dist_eq_norm] at hy
  exact hy.trans_lt (by linarith [(hR q).pos])

/-- The compatibility of `ω` and `J`, read in a chart. -/
lemma linearCompatible_chart (hJ : IsCompatible om J) (q : Q) {y : E}
    (hy : y ∈ (chartAt E q).target) : LinearCompatible (inChart om.form q y) (chartJ J q y) := by
  set e := chartAt E q
  have hs : ∀ a, dchartSymm e y (chartJ J q y a) = J.J (e.symm y) (dchartSymm e y a) := fun a => by
    change dchartSymm e y (dchart e (e.symm y) (J.J (e.symm y) (dchartSymm e y a))) = _
    exact dchartSymm_dchart_symm q hy _
  refine ⟨fun a b => ?_, fun a => chartJ_sq J q hy a, fun a b => ?_, fun a => ?_⟩
  · rw [inChart_eq_dchartSymm om q hy, inChart_eq_dchartSymm om q hy, om.antisymm]
  · rw [inChart_eq_dchartSymm om q hy, inChart_eq_dchartSymm om q hy, hs, hs, hJ.1]
  · rw [inChart_eq_dchartSymm om q hy, hs]
    exact hJ.isTame.sqNorm_nonneg _ _

namespace ActionCover

/-- The isoperimetric inequality for short loops in the chart balls. -/
theorem exists_loop_inequality (Λ : ActionCover om J) (hJ : IsCompatible om J) {κ : ℝ}
    (hκ : 1 / (4 * Real.pi) < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ Λ.I, ∀ γ : ℝ → E, ContDiff ℝ 2 γ → γ 0 = γ 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall (chartAt E q q) (Λ.R q / 2)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - γ 0‖ ≤ δ) →
      |∫ t in (0 : ℝ)..1, (Λ.P q).lam (γ t) (deriv γ t)| ≤
        κ * ∫ t in (0 : ℝ)..1, chartSq om J q (γ t) (deriv γ t) := by
  obtain ⟨C, hC0, hC⟩ := exists_uniform_const Λ.I (P := fun q C =>
      ∀ γ : ℝ → E, ContDiff ℝ 2 γ → γ 0 = γ 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall (chartAt E q q) (Λ.R q / 2)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - γ 0‖ ≤ (max C 0 + 1)⁻¹) →
      |∫ t in (0 : ℝ)..1, (Λ.P q).lam (γ t) (deriv γ t)| ≤
        κ * ∫ t in (0 : ℝ)..1, chartSq om J q (γ t) (deriv γ t))
    (fun q C C' hCC h γ h1 h2 h3 h4 => h γ h1 h2 h3 fun t ht => (h4 t ht).trans
      (inv_anti₀ (by positivity) (by gcongr))) fun q hq => by
    have hsub : closedBall (chartAt E q q) (Λ.R q / 2) ⊆ (chartAt E q).target :=
      (Λ.dom q hq).half_sub.trans (Λ.dom q hq).sub
    obtain ⟨δ, hδ, h⟩ := (Λ.P q).exists_isoperimetric (isCompact_closedBall _ _)
      ((contDiffOn_chartJ J q).continuousOn.mono hsub)
      (fun y hy => by rw [Λ.om_eq q hq y hy]; exact linearCompatible_chart hJ q (hsub hy))
      (M := Λ.M ^ 2) (pow_pos Λ.M_pos 2) (fun y hy a => by
        rw [Λ.om_eq q hq y hy]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) ((Λ.cmp q hq).le_sq y hy a) 2
        rw [mul_pow, Real.sq_sqrt] at h1
        · exact h1
        · exact (linearCompatible_chart hJ q (hsub hy)).nonneg a) hκ
    refine ⟨δ⁻¹, fun γ h1 h2 h3 h4 => ?_⟩
    refine (h γ h1 h2 h3 fun t ht => (h4 t ht).trans ?_).trans (le_of_eq ?_)
    · refine inv_le_of_inv_le₀ hδ ?_
      linarith [le_max_left δ⁻¹ 0]
    · congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      simp only [Λ.om_eq q hq _ (h3 t ht)]
      rfl
  exact ⟨(max C 0 + 1)⁻¹, by positivity, hC⟩

end ActionCover

/-! ## 2. Integrals over periodic strips -/

/-- The point `s + i t`. -/
def pt (s t : ℝ) : ℂ := ⟨s, t⟩

@[simp] lemma pt_re (s t : ℝ) : (pt s t).re = s := rfl
@[simp] lemma pt_im (s t : ℝ) : (pt s t).im = t := rfl

lemma pt_re_im (z : ℂ) : pt z.re z.im = z := rfl

/-- `(s, t) ↦ s + i t` as a linear map. -/
def ptL : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (1 : ℂ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Complex.I

lemma ptL_apply (p : ℝ × ℝ) : ptL p = pt p.1 p.2 := by
  apply Complex.ext <;> simp [ptL]

lemma continuous_pt : Continuous fun p : ℝ × ℝ => pt p.1 p.2 := by
  have h : (fun p : ℝ × ℝ => pt p.1 p.2) = ptL := funext fun p => (ptL_apply p).symm
  rw [h]; exact ptL.continuous

lemma pt_add_one (s t : ℝ) : pt s (t + 1) = pt s t + Complex.I := by
  apply Complex.ext <;> simp

lemma pt_add_real (s t : ℝ) (z : ℂ) : pt (s + z.re) (t + z.im) = pt s t + z := by
  apply Complex.ext <;> simp

/-- The energy over a rectangle as an iterated integral. -/
lemma energy_rect (ht : IsTame om J) {u : ℂ → Q} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (he : ContinuousOn (energyDensity om J u) {z | z.re ∈ Icc a b ∧ z.im ∈ Icc c d}) :
    energy om J u {z | z.re ∈ Icc a b ∧ z.im ∈ Icc c d} =
      ENNReal.ofReal (∫ s in a..b, ∫ t in c..d, energyDensity om J u (pt s t)) := by
  set g : ℝ × ℝ → ℝ := fun p => energyDensity om J u (pt p.1 p.2) with hg
  have hgc : ContinuousOn g (Icc a b ×ˢ Icc c d) :=
    he.comp continuous_pt.continuousOn fun p hp => hp
  have hgi : IntegrableOn g (Icc a b ×ˢ Icc c d) :=
    hgc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h1 : energy om J u {z | z.re ∈ Icc a b ∧ z.im ∈ Icc c d} =
      ∫⁻ p in Icc a b ×ˢ Icc c d, ENNReal.ofReal (g p) := by
    have h2 := Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage_emb
      (MeasurableEquiv.measurableEmbedding _) (fun z => ENNReal.ofReal (energyDensity om J u z))
      {z | z.re ∈ Icc a b ∧ z.im ∈ Icc c d}
    exact h2.symm
  have h3 : ∫ s in a..b, ∫ t in c..d, energyDensity om J u (pt s t) =
      ∫ p in Icc a b ×ˢ Icc c d, g p := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod]),
      intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
    simp only [intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]
    rfl
  rw [h1, h3, ofReal_integral_eq_lintegral_ofReal hgi]
  exact Eventually.of_forall fun p => ht.energyDensity_nonneg u _

/-- Maps of the cylinder `ℝ × ℝ/ℤ`. -/
def IsPeriodicMap (u : ℂ → Q) : Prop := ∀ z, u (z + Complex.I) = u z

lemma IsPeriodicMap.density_add {u : ℂ → Q} (h : IsPeriodicMap u) (z : ℂ) :
    energyDensity om J u (z + Complex.I) = energyDensity om J u z := by
  have h1 : du E u (z + Complex.I) = du E u z := by
    have h2 : (fun w => u (w + Complex.I)) = u := funext h
    conv_rhs => rw [← h2]
    rw [du, du]
    by_cases hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (z + Complex.I)
    · have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => w + Complex.I) z
          (ContinuousLinearMap.id ℝ ℂ) :=
        ((hasFDerivAt_id z).add_const Complex.I).hasMFDerivAt
      have h4 := (HasMFDerivAt.comp z hd.hasMFDerivAt h3).mfderiv
      exact h4.symm
    · have hd' : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w => u (w + Complex.I)) z := by
        intro hd'
        apply hd
        have h5 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => w - Complex.I)
            (z + Complex.I) :=
          (differentiableAt_id.sub_const Complex.I).mdifferentiableAt
        have h6 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w => u (w + Complex.I))
            ((fun w : ℂ => w - Complex.I) (z + Complex.I)) := by simpa using hd'
        have h7 := h6.comp (z + Complex.I) h5
        simpa [Function.comp_def] using h7
      rw [mfderiv_zero_of_not_mdifferentiableAt hd, mfderiv_zero_of_not_mdifferentiableAt hd']
      rfl
  simp only [energyDensity, h1, h z]

/-! ## 3. A differential inequality -/

/-- If `0 ≤ Φ ≤ κ Φ'` on `[0, d]`, then `Φ(T) ≤ e^{-(d - T)/κ} Φ(d)`. -/
lemma exp_decay_of_le_deriv {Φ Φ' : ℝ → ℝ} {κ d : ℝ} (hκ : 0 < κ)
    (hΦ : ∀ T ∈ Icc 0 d, HasDerivWithinAt Φ (Φ' T) (Icc 0 d) T)
    (h : ∀ T ∈ Icc 0 d, Φ T ≤ κ * Φ' T) {T : ℝ} (hT : T ∈ Icc 0 d) :
    Φ T ≤ Real.exp (-(d - T) / κ) * Φ d := by
  set g : ℝ → ℝ := fun T => Real.exp (-T / κ) * Φ T with hg
  have hgd : ∀ T ∈ Icc 0 d, HasDerivWithinAt g
      (Real.exp (-T / κ) * (-1 / κ) * Φ T + Real.exp (-T / κ) * Φ' T) (Icc 0 d) T := fun T hT => by
    have h1 : HasDerivAt (fun T : ℝ => Real.exp (-T / κ)) (Real.exp (-T / κ) * (-1 / κ)) T :=
      (((hasDerivAt_id T).neg).div_const κ).exp
    exact h1.hasDerivWithinAt.mul (hΦ T hT)
  have hmono : MonotoneOn g (Icc 0 d) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 d)
      (fun T hT => (hgd T hT).continuousWithinAt)
      (fun T hT => (hgd T (interior_subset hT)).mono interior_subset) fun T hT => ?_
    have h2 := h T (interior_subset hT)
    have h3 : Real.exp (-T / κ) * (-1 / κ) * Φ T + Real.exp (-T / κ) * Φ' T =
        Real.exp (-T / κ) / κ * (κ * Φ' T - Φ T) := by field_simp; ring
    rw [h3]
    exact mul_nonneg (by positivity) (by linarith)
  have h4 := hmono hT ⟨hT.1.trans hT.2, le_rfl⟩ hT.2
  have h5 : Real.exp (-(d - T) / κ) = Real.exp (-d / κ) * (Real.exp (-T / κ))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [h5, mul_right_comm]
  rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  simp only [hg] at h4
  linarith

/-! ## 4. The estimate in one chart -/

/-- The points whose image in the chart at `q` lies in the closed ball of radius `R q / 2`. -/
def HolCover.mid (Λ : HolCover om J) (q : Q) : Set Q :=
  (chartAt E q).source ∩ chartAt E q ⁻¹' closedBall (chartAt E q q) (Λ.R q / 2)

lemma hasDerivAt_pt_im (s t : ℝ) : HasDerivAt (fun t => pt s t) Complex.I t := by
  have h1 : HasDerivAt (fun t : ℝ => ptL (s, t)) (ptL (0, 1)) t :=
    ptL.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  have h2 : ptL (0, 1) = Complex.I := by rw [ptL_apply]; apply Complex.ext <;> simp
  rw [h2] at h1
  simpa only [ptL_apply] using h1

lemma hasDerivAt_pt_re (s t : ℝ) : HasDerivAt (fun s => pt s t) 1 s := by
  have h1 : HasDerivAt (fun s : ℝ => ptL (s, t)) (ptL (1, 0)) s :=
    ptL.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  have h2 : ptL (1, 0) = 1 := by rw [ptL_apply]; apply Complex.ext <;> simp
  rw [h2] at h1
  simpa only [ptL_apply] using h1

/-- `|Df(w)| ≤ M |w| |du|` for the map `f` read in a chart. -/
lemma HolCover.norm_fderiv_chartRead_le (Λ : HolCover om J) {q : Q} (hq : q ∈ Λ.I) {u : ℂ → Q}
    {O : Set ℂ} (hO : IsOpen O) (hu : IsJHol J u O) {z : ℂ} (hz : z ∈ O) (hm : u z ∈ Λ.mid q)
    (w : ℂ) : ‖fderiv ℝ (chartRead (E := E) q u) z w‖ ≤
      Λ.M * (‖w‖ * Real.sqrt (energyDensity om J u z)) := by
  have h1 := (Λ.cmp q hq).le_sq _ hm.2 (dchart (chartAt E q) (u z) (du E u z w))
  rw [fderiv_chartRead hm.1 (hu.mdiff hO hz)]
  rwa [← sqNorm_eq_chartSq om J q hm.1,
    hu.sqNorm_du hz, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1

/-- The data of a part of a cylinder which is mapped into one chart ball. -/
structure InChart (Λ : ActionCover om J) (u : ℂ → Q) (a b s₁ s₂ : ℝ) (q : Q) : Prop where
  hol : IsJHol J u {z | a < z.re ∧ z.re < b}
  per : IsPeriodicMap u
  ha : a < s₁
  hb : s₂ < b
  mem : q ∈ Λ.I
  maps : ∀ z : ℂ, z.re ∈ Icc s₁ s₂ → u z ∈ Λ.mid q

lemma isOpen_strip (a b : ℝ) : IsOpen {z : ℂ | a < z.re ∧ z.re < b} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

namespace InChart

variable {Λ : ActionCover om J} {u : ℂ → Q} {a b s₁ s₂ : ℝ} {q : Q}

/-- The mean of the energy density over a circle. -/
def mass (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (u : ℂ → Q) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, energyDensity om J u (pt s t)

/-- The action of a circle in the chart. -/
def action (Λ : ActionCover om J) (q : Q) (u : ℂ → Q) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (Λ.P q).lam (chartRead (E := E) q u (pt s t))
    (fderiv ℝ (chartRead (E := E) q u) (pt s t) Complex.I)

lemma strip (h : InChart Λ u a b s₁ s₂ q) {z : ℂ} (hz : z.re ∈ Icc s₁ s₂) :
    z ∈ {z : ℂ | a < z.re ∧ z.re < b} := ⟨h.ha.trans_le hz.1, hz.2.trans_lt h.hb⟩

lemma density_cont (h : InChart Λ u a b s₁ s₂ q) :
    ContinuousOn (energyDensity om J u) {z : ℂ | z.re ∈ Icc s₁ s₂} :=
  (h.hol.continuousOn_energyDensity (isOpen_strip a b)).mono fun _ hz => h.strip hz

/-- The neighbourhood on which the map is read in the chart. -/
lemma exists_nhd (h : InChart Λ u a b s₁ s₂ q) : ∃ O, IsOpen O ∧
    (∀ z : ℂ, z.re ∈ Icc s₁ s₂ → z ∈ O) ∧
    O ⊆ {z : ℂ | a < z.re ∧ z.re < b} ∧ MapsTo u O (chartAt E q).source ∧
    ContDiffOn ℝ ∞ (chartRead (E := E) q u) O := by
  have hO : IsOpen ({z : ℂ | a < z.re ∧ z.re < b} ∩ u ⁻¹' (chartAt E q).source) :=
    h.hol.smooth.continuousOn.isOpen_inter_preimage (isOpen_strip a b) (chartAt E q).open_source
  exact ⟨_, hO, fun z hz => ⟨h.strip hz, (h.maps z hz).1⟩, inter_subset_left, fun z hz => hz.2,
    contDiffOn_chartRead (h.hol.smooth.mono inter_subset_left) fun z hz => hz.2⟩

/-- **Stokes' theorem** on a part of the cylinder. -/
lemma integral_mass (h : InChart Λ u a b s₁ s₂ q) {s s' : ℝ} (hs : s ∈ Icc s₁ s₂)
    (hs' : s' ∈ Icc s₁ s₂) : ∫ σ in s..s', mass om J u σ = action Λ q u s' - action Λ q u s := by
  obtain ⟨O, hO, hmem, hOs, hsrc, hf⟩ := h.exists_nhd
  set f := chartRead (E := E) q u with hfdef
  set F : ℝ × ℝ → E := fun p => f (ptL p) with hF
  have hO' : IsOpen (ptL ⁻¹' O) := hO.preimage ptL.continuous
  have hFs : ContDiffOn ℝ 2 F (ptL ⁻¹' O) :=
    (hf.comp ptL.contDiff.contDiffOn fun _ hp => hp).of_le two_le_infty
  have hFd : ∀ p ∈ ptL ⁻¹' O, ∀ w, fderiv ℝ F p w = fderiv ℝ f (ptL p) (ptL w) := fun p hp w => by
    have h1 : HasFDerivAt f (fderiv ℝ f (ptL p)) (ptL p) :=
      ((hf.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have h2 : fderiv ℝ F p = (fderiv ℝ f (ptL p)).comp ptL :=
      (h1.comp p ptL.hasFDerivAt).fderiv
    rw [h2]; rfl
  have e1 : ptL (1, 0) = 1 := by rw [ptL_apply]; apply Complex.ext <;> simp
  have e2 : ptL (0, 1) = Complex.I := by rw [ptL_apply]; apply Complex.ext <;> simp
  have hss : uIcc s s' ⊆ Icc s₁ s₂ := uIcc_subset_Icc hs hs'
  have hOm : ∀ σ ∈ uIcc s s', ∀ t : ℝ, (σ, t) ∈ ptL ⁻¹' O := fun σ hσ t =>
    hmem _ (by rw [ptL_apply]; exact hss hσ)
  have hg := AreaPrimGreen.green (Λ.P q) hO' hFs (a := s) (b := s') (c := 0) (d := 1)
    fun p hp => hOm p.1 hp.1 p.2
  have hv : ∀ σ t, F (σ, t) = f (pt σ t) := fun σ t => by rw [hF]; simp only [ptL_apply]
  have hFd' : ∀ σ ∈ uIcc s s', ∀ (t : ℝ) (w : ℝ × ℝ),
      fderiv ℝ F (σ, t) w = fderiv ℝ f (pt σ t) (ptL w) := fun σ hσ t w => by
    rw [hFd _ (hOm σ hσ t), ptL_apply (σ, t)]
  -- the boundary terms on the lines `t = 0` and `t = 1`
  have hfp : ∀ z, f (z + Complex.I) = f z := fun z => by simp only [hfdef, chartRead, h.per z]
  have hfpd : ∀ z, fderiv ℝ f (z + Complex.I) = fderiv ℝ f z := fun z => by
    have h2 : (fun w => f (w + Complex.I)) = f := funext hfp
    rw [← fderiv_comp_add_right (f := f) Complex.I, h2]
  have hb1 : ∫ σ in s..s', (Λ.P q).lam (F (σ, 1)) (fderiv ℝ F (σ, 1) (1, 0)) =
      ∫ σ in s..s', (Λ.P q).lam (F (σ, 0)) (fderiv ℝ F (σ, 0) (1, 0)) := by
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    have h3 : pt σ 1 = pt σ 0 + Complex.I := by simpa using pt_add_one σ 0
    simp only [hFd' σ hσ, hv]
    rw [h3, hfp, hfpd]
  have hac : ∀ σ ∈ uIcc s s',
      ∫ t in (0 : ℝ)..1, (Λ.P q).lam (F (σ, t)) (fderiv ℝ F (σ, t) (0, 1)) = action Λ q u σ := fun σ hσ => by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hFd' σ hσ, hv, e2]
    rfl
  rw [hb1, sub_self, sub_zero, hac s' right_mem_uIcc, hac s left_mem_uIcc] at hg
  rw [← hg]
  refine intervalIntegral.integral_congr fun σ hσ => intervalIntegral.integral_congr fun t _ => ?_
  have hz : (pt σ t).re ∈ Icc s₁ s₂ := hss hσ
  have hzm := h.maps _ hz
  have hmd := h.hol.mdiff (isOpen_strip a b) (h.strip hz)
  simp only [hFd' σ hσ, hv, e1, e2]
  rw [h.hol.energyDensity_eq_pull (h.strip hz), pullArea, form_eq_inChart om q hzm.1,
    ← fderiv_chartRead hzm.1 hmd, ← fderiv_chartRead hzm.1 hmd]
  exact (congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A (fderiv ℝ f (pt σ t) 1)
    (fderiv ℝ f (pt σ t) Complex.I)) (Λ.om_eq q h.mem _ hzm.2)).symm

/-- The circles are short if `|du|` is small. -/
lemma norm_chartRead_sub_le (h : InChart Λ u a b s₁ s₂ q) {s η : ℝ} (hs : s ∈ Icc s₁ s₂)
    (hη : ∀ t : ℝ, Real.sqrt (energyDensity om J u (pt s t)) ≤ η) (t₀ : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖chartRead (E := E) q u (pt s (t₀ + t)) - chartRead (E := E) q u (pt s t₀)‖ ≤ Λ.M * η := by
  obtain ⟨O, hO, hmem, hOs, hsrc, hf⟩ := h.exists_nhd
  have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => chartRead (E := E) q u (pt s (t₀ + τ)))
      (fderiv ℝ (chartRead (E := E) q u) (pt s (t₀ + τ)) Complex.I) τ := fun τ => by
    have h1 : HasDerivAt (fun τ : ℝ => pt s (t₀ + τ)) Complex.I τ := by
      simpa using (hasDerivAt_pt_im s (t₀ + τ)).comp_const_add t₀ τ
    exact (((hf.contDiffAt (hO.mem_nhds (hmem (pt s (t₀ + τ)) hs))).differentiableAt
      (by simp)).hasFDerivAt).comp_hasDerivAt τ h1
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun τ : ℝ => chartRead (E := E) q u (pt s (t₀ + t * τ))) (C := Λ.M * η)
    (f' := fun τ => t • fderiv ℝ (chartRead (E := E) q u) (pt s (t₀ + t * τ)) Complex.I)
    (fun τ _ => by
      have h3 : HasDerivAt (fun τ : ℝ => t * τ) t τ := by
        simpa using (hasDerivAt_id τ).const_mul t
      exact ((hd (t * τ)).scomp τ h3).hasDerivWithinAt) fun τ _ => by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      have h4 := Λ.norm_fderiv_chartRead_le h.mem (isOpen_strip a b) h.hol
        (h.strip (z := pt s (t₀ + t * τ)) hs) (h.maps _ hs) Complex.I
      rw [Complex.norm_I, one_mul] at h4
      have h5 := h4.trans (mul_le_mul_of_nonneg_left (hη (t₀ + t * τ)) Λ.M_pos.le)
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h5
  simpa using h2

/-- The isoperimetric inequality for the circles. -/
lemma abs_action_le (h : InChart Λ u a b s₁ s₂ q) {κ δ : ℝ}
    (hiso : ∀ q ∈ Λ.I, ∀ γ : ℝ → E, ContDiff ℝ 2 γ → γ 0 = γ 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall (chartAt E q q) (Λ.R q / 2)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - γ 0‖ ≤ δ) →
      |∫ t in (0 : ℝ)..1, (Λ.P q).lam (γ t) (deriv γ t)| ≤
        κ * ∫ t in (0 : ℝ)..1, chartSq om J q (γ t) (deriv γ t))
    {s η : ℝ} (hs : s ∈ Icc s₁ s₂)
    (hη : ∀ t : ℝ, Real.sqrt (energyDensity om J u (pt s t)) ≤ η) (hηδ : Λ.M * η ≤ δ) :
    |action Λ q u s| ≤ κ * mass om J u s := by
  obtain ⟨O, hO, hmem, hOs, hsrc, hf⟩ := h.exists_nhd
  set γ : ℝ → E := fun t => chartRead (E := E) q u (pt s t) with hγ
  have hat : ∀ t, ContDiffAt ℝ ∞ (chartRead (E := E) q u) (pt s t) := fun t =>
    hf.contDiffAt (hO.mem_nhds (hmem _ hs))
  have hd : ∀ t, deriv γ t = fderiv ℝ (chartRead (E := E) q u) (pt s t) Complex.I := fun t =>
    (((hat t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pt_im s t)).deriv
  have hγs : ContDiff ℝ 2 γ := by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    have h1 : ContDiff ℝ 2 fun t : ℝ => ptL (s, t) :=
      ptL.contDiff.comp (contDiff_const.prodMk contDiff_id)
    have h2 : (fun t : ℝ => ptL (s, t)) = fun t => pt s t := funext fun t => ptL_apply _
    rw [h2] at h1
    exact ((hat t).of_le two_le_infty).comp t h1.contDiffAt
  have h01 : γ 0 = γ 1 := by
    have h3 : pt s 1 = pt s 0 + Complex.I := by simpa using pt_add_one s 0
    simp only [hγ, chartRead]
    rw [h3, h.per]
  have h4 := hiso q h.mem γ hγs h01 (fun t _ => (h.maps (pt s t) hs).2) fun t ht => by
    have := h.norm_chartRead_sub_le hs hη 0 ht
    rw [zero_add] at this
    exact this.trans hηδ
  simp only [hd] at h4
  refine h4.trans (le_of_eq ?_)
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hz : (pt s t).re ∈ Icc s₁ s₂ := hs
  have hzm := h.maps _ hz
  simp only [← h.hol.sqNorm_I (h.strip hz)]
  rw [sqNorm_eq_chartSq om J q hzm.1, ← fderiv_chartRead hzm.1
    (h.hol.mdiff (isOpen_strip a b) (h.strip hz))]
  rfl

end InChart

end GWMemoir.General
