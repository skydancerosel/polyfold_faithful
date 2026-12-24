import GWMemoir.General.HolomorphicCylinders

/-!
# The decay estimate on long cylinders

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104) and the weights `δ ∈ (0, 2π)` of Section 1.2.  `(Q, ω)` is closed,
`J` is compatible with `ω`, and the cylinder is the strip `{s₁ ≤ Re z ≤ s₂}` with period `i`.

* `InChart.decay`: the decay as long as the image lies in one chart ball.
* **`ActionCover.exists_cylinder_decay`**: for every rate `μ < 2π` there are `η₀ > 0` and `C`,
  depending on `(Q, ω, J)` and `μ` only, such that a `J`-holomorphic map of the cylinder with
  `|du| ≤ η ≤ η₀` has its image in one chart ball and
  `|du(z)| ≤ C η e^{-μ d(z)}`, where `d(z)` is the distance of `z` to the ends.
* **`ActionCover.exists_cylinder_decay_derivatives`**: the same for all derivatives in the chart.
* **`ActionCover.exists_cylinder_decay_energy`**: the estimate in terms of the energy of the cylinder.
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

/-- The integral over the circle through any point. -/
lemma IsPeriodicMap.integral_circle {u : ℂ → Q} (h : IsPeriodicMap u) (s t₀ : ℝ) :
    ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), energyDensity om J u (pt s t) = InChart.mass om J u s := by
  have hp : Function.Periodic (fun t => energyDensity om J u (pt s t)) 1 := fun t => by
    simp only [pt_add_one, h.density_add]
  have h1 := hp.intervalIntegral_add_eq (t₀ - 1 / 2) 0
  rw [show t₀ - 1 / 2 + 1 = t₀ + 1 / 2 by ring, zero_add] at h1
  exact h1

/-- The energy of a disc of radius `1/2` is at most the energy of the cylinder around it. -/
lemma energy_ball_le_mass (ht : IsTame om J) {u : ℂ → Q} (hp : IsPeriodicMap u) (z₀ : ℂ)
    (hc : ContinuousOn (energyDensity om J u) {z | z.re ∈ Icc (z₀.re - 1 / 2) (z₀.re + 1 / 2)}) :
    energy om J u (ball z₀ (1 / 2)) ≤ ENNReal.ofReal
      (∫ s in (z₀.re - 1 / 2)..(z₀.re + 1 / 2), InChart.mass om J u s) := by
  have h1 := energy_rect (om := om) (J := J) (u := u) ht (a := z₀.re - 1 / 2)
    (b := z₀.re + 1 / 2) (c := z₀.im - 1 / 2) (d := z₀.im + 1 / 2) (by linarith) (by linarith)
    (hc.mono fun z hz => hz.1)
  simp only [hp.integral_circle] at h1
  rw [← h1]
  refine energy_mono u fun z hz => ?_
  rw [mem_ball, dist_eq_norm] at hz
  have h2 := (Complex.abs_re_le_norm (z - z₀)).trans_lt hz
  have h3 := (Complex.abs_im_le_norm (z - z₀)).trans_lt hz
  rw [Complex.sub_re, abs_lt] at h2
  rw [Complex.sub_im, abs_lt] at h3
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

namespace InChart

variable {Λ : ActionCover om J} {u : ℂ → Q} {a b s₁ s₂ : ℝ} {q : Q}

/-- The mean of the energy density over the circles, extended to a continuous function. -/
lemma exists_mass_ext (h : InChart Λ u a b s₁ s₂ q) (hs : s₁ ≤ s₂) :
    ∃ m : ℝ → ℝ, Continuous m ∧ ∀ s ∈ Icc s₁ s₂, m s = mass om J u s := by
  refine ⟨fun s => ∫ t in (0 : ℝ)..1, energyDensity om J u (pt (projIcc s₁ s₂ hs s) t), ?_, ?_⟩
  · refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    have h1 : Continuous fun p : ℝ × ℝ => pt (projIcc s₁ s₂ hs p.1) p.2 :=
      continuous_pt.comp ((continuous_subtype_val.comp
        ((continuous_projIcc (h := hs)).comp continuous_fst)).prodMk continuous_snd)
    exact h.density_cont.comp_continuous h1 fun p => (projIcc s₁ s₂ hs p.1).2
  · intro s hs'
    simp only [projIcc_of_mem hs hs']
    rfl

lemma mass_le (h : InChart Λ u a b s₁ s₂ q) (ht : IsTame om J) {s η : ℝ} (hs : s ∈ Icc s₁ s₂)
    (hη : ∀ z : ℂ, z.re ∈ Icc s₁ s₂ → Real.sqrt (energyDensity om J u z) ≤ η) :
    mass om J u s ≤ η ^ 2 := by
  have h1 : ContinuousOn (fun t => energyDensity om J u (pt s t)) (uIcc 0 1) :=
    h.density_cont.comp (continuous_pt.comp (continuous_const.prodMk
      continuous_id)).continuousOn fun t _ => hs
  have h0 : IntervalIntegrable (fun _ : ℝ => η ^ 2) volume 0 1 := intervalIntegrable_const
  have h2 := intervalIntegral.integral_mono_on (zero_le_one' ℝ) h1.intervalIntegrable h0
    fun t _ => by
      have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hη (pt s t) hs) 2
      rwa [Real.sq_sqrt (ht.energyDensity_nonneg u _)] at h3
  simpa [mass] using h2

/-- **The decay in one chart ball.** -/
theorem decay (h : InChart Λ u a b s₁ s₂ q) (ht : IsTame om J) {κ δ ε₀ C₀ η : ℝ} (hκ : 0 < κ)
    (hiso : ∀ q ∈ Λ.I, ∀ γ : ℝ → E, ContDiff ℝ 2 γ → γ 0 = γ 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall (chartAt E q q) (Λ.R q / 2)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - γ 0‖ ≤ δ) →
      |∫ t in (0 : ℝ)..1, (Λ.P q).lam (γ t) (deriv γ t)| ≤
        κ * ∫ t in (0 : ℝ)..1, chartSq om J q (γ t) (deriv γ t))
    (hC₀ : 0 < C₀) (hmv : ∀ (u : ℂ → Q) (c : ℂ) (r : ℝ), 0 < r → IsJHol J u (ball c r) →
      energy om J u (ball c r) < ENNReal.ofReal ε₀ →
      energyDensity om J u c ≤ C₀ * (energy om J u (ball c r)).toReal / r ^ 2)
    (hη0 : 0 ≤ η) (hηδ : Λ.M * η ≤ δ) (hηε : 2 * κ * η ^ 2 < ε₀)
    (hη : ∀ z : ℂ, z.re ∈ Icc s₁ s₂ → Real.sqrt (energyDensity om J u z) ≤ η) {z : ℂ}
    (hz : z.re ∈ Icc s₁ s₂) :
    Real.sqrt (energyDensity om J u z) ≤ (1 + Real.sqrt (8 * C₀ * κ)) *
      Real.exp (1 / (4 * κ)) * η * Real.exp (-(1 / (2 * κ) * min (z.re - s₁) (s₂ - z.re))) := by
  set d := min (z.re - s₁) (s₂ - z.re) with hd
  have hd0 : 0 ≤ d := le_min (by linarith [hz.1]) (by linarith [hz.2])
  have hd1 : s₁ ≤ z.re - d := by linarith [min_le_left (z.re - s₁) (s₂ - z.re)]
  have hd2 : z.re + d ≤ s₂ := by linarith [min_le_right (z.re - s₁) (s₂ - z.re)]
  have hexp : Real.exp (1 / (4 * κ)) * Real.exp (-(1 / (2 * κ) * d)) =
      Real.exp (-(d - 1 / 2) / (2 * κ)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hs0 : 0 ≤ Real.sqrt (8 * C₀ * κ) := Real.sqrt_nonneg _
  rw [show (1 + Real.sqrt (8 * C₀ * κ)) * Real.exp (1 / (4 * κ)) * η *
    Real.exp (-(1 / (2 * κ) * d)) = (1 + Real.sqrt (8 * C₀ * κ)) * η *
      (Real.exp (1 / (4 * κ)) * Real.exp (-(1 / (2 * κ) * d))) by ring, hexp]
  by_cases hhalf : d < 1 / 2
  · have h1 : 1 ≤ Real.exp (-(d - 1 / 2) / (2 * κ)) :=
      Real.one_le_exp (div_nonneg (by linarith) (by positivity))
    calc Real.sqrt (energyDensity om J u z) ≤ 1 * η * 1 := by simpa using hη z hz
      _ ≤ _ := by gcongr; linarith
  have hhalf' : 1 / 2 ≤ d := not_lt.1 hhalf
  obtain ⟨m, hmc, hm⟩ := h.exists_mass_ext (hz.1.trans hz.2)
  set Φ : ℝ → ℝ := fun T => ∫ s in (z.re - T)..(z.re + T), m s with hΦ
  have hin : ∀ T ∈ Icc 0 d, z.re + T ∈ Icc s₁ s₂ ∧ z.re - T ∈ Icc s₁ s₂ := fun T hT =>
    ⟨⟨by linarith [hz.1, hT.1], by linarith [hT.2]⟩, ⟨by linarith [hT.2], by linarith [hz.2, hT.1]⟩⟩
  have hΦm : ∀ T ∈ Icc 0 d, Φ T = ∫ s in (z.re - T)..(z.re + T), mass om J u s := fun T hT =>
    intervalIntegral.integral_congr fun s hs => hm s (uIcc_subset_Icc (hin T hT).2 (hin T hT).1 hs)
  have hder : ∀ T, HasDerivAt Φ (m (z.re + T) + m (z.re - T)) T := fun T => by
    have h1 : ∀ x, HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, m s) (m x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right (hmc.intervalIntegrable _ _)
        (hmc.stronglyMeasurableAtFilter _ _) hmc.continuousAt
    have h2 : HasDerivAt (fun T => ∫ s in (0 : ℝ)..(z.re + T), m s) (m (z.re + T)) T :=
      (h1 (z.re + T)).comp_const_add z.re T
    have h3 : HasDerivAt (fun T => ∫ s in (0 : ℝ)..(z.re - T), m s) (-m (z.re - T)) T :=
      (h1 (z.re - T)).comp_const_sub z.re T
    have h4 := h2.fun_sub h3
    rw [sub_neg_eq_add] at h4
    refine h4.congr_of_eventuallyEq (Eventually.of_forall fun T => ?_)
    exact (intervalIntegral.integral_interval_sub_left (hmc.intervalIntegrable _ _)
      (hmc.intervalIntegrable _ _)).symm
  have hle : ∀ T ∈ Icc 0 d, Φ T ≤ κ * (m (z.re + T) + m (z.re - T)) := fun T hT => by
    obtain ⟨h1, h2⟩ := hin T hT
    rw [hΦm T hT, h.integral_mass h2 h1, hm _ h1, hm _ h2]
    have h3 := h.abs_action_le hiso h1 (fun t => hη (pt _ t) h1) hηδ
    have h4 := h.abs_action_le hiso h2 (fun t => hη (pt _ t) h2) hηδ
    have h5 := le_abs_self (action Λ q u (z.re + T))
    have h6 := neg_abs_le (action Λ q u (z.re - T))
    linarith
  have hdd : d ∈ Icc 0 d := ⟨hd0, le_rfl⟩
  have hhd : (1 / 2 : ℝ) ∈ Icc 0 d := ⟨by norm_num, hhalf'⟩
  have hΦd : Φ d ≤ 2 * κ * η ^ 2 := by
    refine (hle d hdd).trans ?_
    rw [hm _ (hin d hdd).1, hm _ (hin d hdd).2]
    have h1 := h.mass_le ht (hin d hdd).1 hη
    have h2 := h.mass_le ht (hin d hdd).2 hη
    nlinarith
  have hdecay := exp_decay_of_le_deriv hκ (fun T _ => (hder T).hasDerivWithinAt) hle hhd
  have hΦ12 : Φ (1 / 2) ≤ Real.exp (-(d - 1 / 2) / κ) * (2 * κ * η ^ 2) :=
    hdecay.trans (mul_le_mul_of_nonneg_left hΦd (Real.exp_pos _).le)
  have hexp1 : Real.exp (-(d - 1 / 2) / κ) ≤ 1 := by
    rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hκ.le
  -- the mean value inequality
  have hstrip : {w : ℂ | w.re ∈ Icc (z.re - 1 / 2) (z.re + 1 / 2)} ⊆ {w : ℂ | w.re ∈ Icc s₁ s₂} :=
    fun w hw => ⟨(hin _ hhd).2.1.trans hw.1, hw.2.trans (hin _ hhd).1.2⟩
  have hE := energy_ball_le_mass ht h.per z (h.density_cont.mono hstrip)
  rw [← hΦm _ hhd] at hE
  have hball : ball z (1 / 2) ⊆ {w : ℂ | w.re ∈ Icc (z.re - 1 / 2) (z.re + 1 / 2)} := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    have h2 := (Complex.abs_re_le_norm (w - z)).trans_lt hw
    rw [Complex.sub_re, abs_lt] at h2
    exact ⟨by linarith, by linarith⟩
  have h2κ : 0 ≤ 2 * κ * η ^ 2 := by positivity
  have hε₀ : 0 < ε₀ := h2κ.trans_lt hηε
  have hlt : energy om J u (ball z (1 / 2)) < ENNReal.ofReal ε₀ := by
    refine hE.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε₀).2 (hΦ12.trans_lt ?_))
    exact (mul_le_of_le_one_left h2κ hexp1).trans_lt hηε
  have hmv' := hmv u z (1 / 2) (by norm_num)
    (h.hol.mono fun w hw => h.strip (hstrip (hball hw))) hlt
  have hEr : (energy om J u (ball z (1 / 2))).toReal ≤
      Real.exp (-(d - 1 / 2) / κ) * (2 * κ * η ^ 2) := by
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hE.trans (ENNReal.ofReal_le_ofReal hΦ12))
    rwa [ENNReal.toReal_ofReal (by positivity)] at h3
  have hsq : energyDensity om J u z ≤
      (Real.sqrt (8 * C₀ * κ) * η * Real.exp (-(d - 1 / 2) / (2 * κ))) ^ 2 := by
    have h4 : Real.exp (-(d - 1 / 2) / (2 * κ)) ^ 2 = Real.exp (-(d - 1 / 2) / κ) := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp; norm_num
    rw [mul_pow, mul_pow, h4, Real.sq_sqrt (by positivity)]
    refine hmv'.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    have h5 := mul_le_mul_of_nonneg_left hEr hC₀.le
    refine h5.trans (le_of_eq (by ring))
  refine (Real.sqrt_le_sqrt hsq).trans ?_
  rw [Real.sqrt_sq (by positivity)]
  gcongr
  linarith

end InChart

/-- A family of paths, parametrized by a compact interval, which starts in the closed set `P` and
which, as long as it stays in the open set `N ⊇ P`, lies in `P`, stays in `P`. -/
lemma family_stays {X : Type*} [TopologicalSpace X] {γ : ℝ × ℝ → X} {P N : Set X}
    (hP : IsClosed P) (hN : IsOpen N) (hPN : P ⊆ N)
    (hγ : ContinuousOn γ (Icc 0 1 ×ˢ Icc 0 1)) (h0 : ∀ y ∈ Icc (0 : ℝ) 1, γ (0, y) ∈ P)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (∀ τ ∈ Icc 0 t, ∀ y ∈ Icc (0 : ℝ) 1, γ (τ, y) ∈ N) →
      ∀ y ∈ Icc (0 : ℝ) 1, γ (t, y) ∈ P) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, γ (t, y) ∈ P := by
  set A : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc 0 1) ∩ γ ⁻¹' Nᶜ with hA
  have hAe : ¬ A.Nonempty := by
    intro hne
    have hAc : IsCompact A := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hγ.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) hN.isClosed_compl)
      inter_subset_left
    obtain ⟨t₀, ⟨p, hp, hpt⟩, hmin⟩ := (hAc.image continuous_fst).exists_isLeast (hne.image _)
    have h1 : ∀ τ ∈ Icc (0 : ℝ) 1, τ < t₀ → ∀ y ∈ Icc (0 : ℝ) 1, γ (τ, y) ∈ N :=
      fun τ hτ hlt y hy => by
        by_contra hcon
        exact absurd (hmin ⟨(τ, y), ⟨⟨hτ, hy⟩, hcon⟩, rfl⟩) (not_le.2 hlt)
    have hpI : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := hp.1
    have hpe : p = (t₀, p.2) := by rw [← hpt]
    have hpos : 0 < t₀ := by
      rcases hpI.1.1.eq_or_lt with h2 | h2
      · exfalso
        have h3 := hPN (h0 p.2 hpI.2)
        have h4 : p = (0, p.2) := by rw [h2]
        rw [← h4] at h3
        exact hp.2 h3
      · rwa [hpt] at h2
    have ht₀1 : t₀ ≤ 1 := by rw [← hpt]; exact hpI.1.2
    have h2 : ∀ᶠ τ in 𝓝[<] t₀, γ (τ, p.2) ∈ P := by
      filter_upwards [Ioo_mem_nhdsLT hpos] with τ hτ
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le.trans ht₀1⟩
      exact h τ hτ' (fun σ hσ => h1 σ ⟨hσ.1, hσ.2.trans hτ'.2⟩ (hσ.2.trans_lt hτ.2)) p.2 hpI.2
    have h3 : Tendsto (fun τ => γ (τ, p.2)) (𝓝[<] t₀) (𝓝 (γ (t₀, p.2))) := by
      have h4 : ContinuousWithinAt γ (Icc 0 1 ×ˢ Icc 0 1) (t₀, p.2) := by
        rw [← hpe]; exact hγ p hpI
      refine h4.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((continuous_id.prodMk continuous_const).tendsto t₀).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hpos] with τ hτ using
          ⟨⟨hτ.1.le, hτ.2.le.trans ht₀1⟩, hpI.2⟩
    have h5 := hPN (hP.mem_of_tendsto h3 h2)
    rw [← hpe] at h5
    exact hp.2 h5
  intro t ht
  refine h t ht fun τ hτ y hy => ?_
  by_contra hcon
  exact hAe ⟨(τ, y), ⟨⟨hτ.1, hτ.2.trans ht.2⟩, hy⟩, hcon⟩

lemma IsPeriodicMap.add_int {u : ℂ → Q} (h : IsPeriodicMap u) (n : ℤ) (z : ℂ) :
    u (z + n * Complex.I) = u z := by
  have hp : Function.Periodic u Complex.I := h
  simpa using hp.int_mul n z

/-- Every point of a circle is, up to the period, in the unit interval above `t₀`. -/
lemma IsPeriodicMap.exists_fract {u : ℂ → Q} (h : IsPeriodicMap u) (s t t₀ : ℝ) :
    ∃ τ ∈ Icc (0 : ℝ) 1, u (pt s t) = u (pt s (t₀ + τ)) := by
  refine ⟨Int.fract (t - t₀), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  rw [← h.add_int ⌊t - t₀⌋ (pt s (t₀ + Int.fract (t - t₀)))]
  congr 1
  apply Complex.ext
  · simp
  · have := Int.floor_add_fract (t - t₀)
    simp only [pt_im, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.I_im, mul_one,
      Complex.intCast_im, Complex.I_re, mul_zero, add_zero]
    linarith

/-- The displacement along the cylinder. -/
lemma InChart.norm_horizontal_le {Λ : ActionCover om J} {u : ℂ → Q} {a b s₁ s₂ : ℝ} {q : Q}
    (h : InChart Λ u a b s₁ s₂ q) (hs : s₁ ≤ s₂) {A μ : ℝ} (hA : 0 ≤ A) (hμ : 0 < μ)
    (hd : ∀ z : ℂ, z.re ∈ Icc s₁ s₂ → Real.sqrt (energyDensity om J u z) ≤
      A * Real.exp (-(μ * min (z.re - s₁) (s₂ - z.re)))) (t : ℝ) :
    ‖chartRead (E := E) q u (pt s₂ t) - chartRead (E := E) q u (pt s₁ t)‖ ≤
      Λ.M * (2 * A / μ) := by
  obtain ⟨O, hO, hmem, hOs, hsrc, hf⟩ := h.exists_nhd
  have hd' : ∀ s ∈ Icc s₁ s₂, HasDerivAt (fun s : ℝ => chartRead (E := E) q u (pt s t))
      (fderiv ℝ (chartRead (E := E) q u) (pt s t) 1) s := fun s hs => by
    have h1 : HasFDerivAt (chartRead (E := E) q u) (fderiv ℝ (chartRead (E := E) q u) (pt s t))
        (pt s t) :=
      ((hf.contDiffAt (hO.mem_nhds (hmem (pt s t) hs))).differentiableAt (by simp)).hasFDerivAt
    exact h1.comp_hasDerivAt s (hasDerivAt_pt_re s t)
  set β : ℝ → ℝ := fun s => Λ.M * (A / μ * (Real.exp (-(μ * (s₂ - s))) -
    Real.exp (-(μ * (s - s₁))) + 1 - Real.exp (-(μ * (s₂ - s₁))))) with hβ
  have hβd : ∀ s, HasDerivAt β (Λ.M * (A * (Real.exp (-(μ * (s₂ - s))) +
      Real.exp (-(μ * (s - s₁)))))) s := fun s => by
    have h1 : HasDerivAt (fun s => Real.exp (-(μ * (s₂ - s))))
        (Real.exp (-(μ * (s₂ - s))) * μ) s := by
      simpa using ((((hasDerivAt_id s).const_sub s₂).const_mul μ).neg).exp
    have h2 : HasDerivAt (fun s => Real.exp (-(μ * (s - s₁))))
        (Real.exp (-(μ * (s - s₁))) * (-μ)) s := by
      simpa using ((((hasDerivAt_id s).sub_const s₁).const_mul μ).neg).exp
    have h3 := ((((h1.fun_sub h2).add_const (1 : ℝ)).sub_const
      (Real.exp (-(μ * (s₂ - s₁))))).const_mul (A / μ)).const_mul Λ.M
    refine h3.congr_deriv ?_
    field_simp
    ring
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun s : ℝ => chartRead (E := E) q u (pt s t) - chartRead (E := E) q u (pt s₁ t))
    (B := β) (a := s₁) (b := s₂)
    (fun s hs => ((hd' s hs).sub_const _).continuousAt.continuousWithinAt)
    (fun s hs => ((hd' s (Ico_subset_Icc_self hs)).sub_const _).hasDerivWithinAt)
    (by simp [hβ]) (fun s _ => (hβd s).continuousAt.continuousWithinAt)
    (fun s _ => (hβd s).hasDerivWithinAt) (fun s hs => by
      have hs' := Ico_subset_Icc_self hs
      have h4 := Λ.norm_fderiv_chartRead_le h.mem (isOpen_strip a b) h.hol
        (h.strip (z := pt s t) hs') (h.maps _ hs') 1
      rw [norm_one, one_mul] at h4
      refine h4.trans (mul_le_mul_of_nonneg_left ((hd (pt s t) hs').trans
        (mul_le_mul_of_nonneg_left ?_ hA)) Λ.M_pos.le)
      rcases min_choice ((pt s t).re - s₁) (s₂ - (pt s t).re) with h5 | h5
      · rw [h5]; exact le_add_of_nonneg_left (Real.exp_pos _).le
      · rw [h5]; exact le_add_of_nonneg_right (Real.exp_pos _).le) (x := s₂) ⟨hs, le_rfl⟩
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ Λ.M_pos.le)
  have h6 := Real.exp_pos (-(μ * (s₂ - s₁)))
  have h7 : 2 * A / μ = A / μ * 2 := by ring
  rw [h7]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
  linarith

/-- **Exponential decay on long cylinders.**  For every rate `0 < μ < 2π` there are `η₀ > 0` and
`C`, depending on `(Q, ω, J)`, the charts and `μ` only: if `u` is `J`-holomorphic near the cylinder
`{s₁ ≤ Re z ≤ s₂}`, with period `i`, and `|du| ≤ η ≤ η₀` there, then `u` maps the cylinder into one
chart ball, and `|du(z)| ≤ C η e^{-μ d(z)}`, where `d(z)` is the distance to the ends. -/
theorem ActionCover.exists_cylinder_decay [CompactSpace Q] [T2Space Q] (Λ : ActionCover om J)
    (hJ : IsCompatible om J) {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < 2 * Real.pi) :
    ∃ η₀ C : ℝ, 0 < η₀ ∧ 0 < C ∧ ∀ (u : ℂ → Q) (a b s₁ s₂ t₀ η : ℝ) (q : Q),
      IsJHol J u {z | a < z.re ∧ z.re < b} → IsPeriodicMap u → a < s₁ → s₁ ≤ s₂ → s₂ < b →
      q ∈ Λ.I → u (pt s₁ t₀) ∈ Λ.start q → 0 ≤ η → η ≤ η₀ →
      (∀ z : ℂ, z.re ∈ Icc s₁ s₂ → Real.sqrt (energyDensity om J u z) ≤ η) →
      ∀ z : ℂ, z.re ∈ Icc s₁ s₂ → u z ∈ Λ.inner q ∧
        Real.sqrt (energyDensity om J u z) ≤
          C * η * Real.exp (-(μ * min (z.re - s₁) (s₂ - z.re))) := by
  have ht := hJ.isTame
  have hπ := Real.pi_pos
  set κ := 1 / (2 * μ) with hκdef
  have hκ0 : 0 < κ := by positivity
  have hκ : 1 / (4 * Real.pi) < κ :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hκμ : 1 / (2 * κ) = μ := by rw [hκdef]; field_simp
  obtain ⟨δ, hδ, hiso⟩ := Λ.exists_loop_inequality hJ hκ
  obtain ⟨ε₀, C₀, hε₀, hC₀, hmv⟩ := exists_mean_value_inequality ht
  set C := (1 + Real.sqrt (8 * C₀ * κ)) * Real.exp (1 / (4 * κ)) with hC
  have hC0 : 0 < C := by positivity
  have hM := Λ.M_pos
  have hρ := Λ.ρ_pos
  obtain ⟨η₀, hη₀, h1, h2, h3⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ Λ.M * η₀ ≤ δ ∧ 2 * κ * η₀ ^ 2 < ε₀ ∧
      2 * C * η₀ / μ + η₀ ≤ Λ.ρ := by
    have e1 : ∀ᶠ x in 𝓝 (0 : ℝ), Λ.M * x < δ :=
      (continuous_const.mul continuous_id).continuousAt.eventually_lt_const (by simpa using hδ)
    have e2 : ∀ᶠ x in 𝓝 (0 : ℝ), 2 * κ * x ^ 2 < ε₀ :=
      (continuous_const.mul (continuous_id.pow 2)).continuousAt.eventually_lt_const
        (by simpa using hε₀)
    have e3 : ∀ᶠ x in 𝓝 (0 : ℝ), 2 * C * x / μ + x < Λ.ρ :=
      (((continuous_const.mul continuous_id).div_const μ).add
        continuous_id).continuousAt.eventually_lt_const (by simpa using hρ)
    obtain ⟨x, ⟨⟨hx1, hx2⟩, hx3⟩, hx⟩ := (((e1.and e2).and e3).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists
    exact ⟨x, hx, hx1.le, hx2, hx3.le⟩
  refine ⟨η₀, C, hη₀, hC0, fun u a b s₁ s₂ t₀ η q hu hper ha hs hb hq hst hη0 hηle hη => ?_⟩
  have hηδ : Λ.M * η ≤ δ := (mul_le_mul_of_nonneg_left hηle hM.le).trans h1
  have hηε : 2 * κ * η ^ 2 < ε₀ := lt_of_le_of_lt (by gcongr) h2
  have hηρ : 2 * (C * η) / μ + η ≤ Λ.ρ := by
    refine le_trans ?_ h3
    have : 2 * (C * η) / μ ≤ 2 * C * η₀ / μ := by rw [← mul_assoc]; gcongr
    linarith
  -- the decay on a part of the cylinder which lies in the chart ball
  have hdec : ∀ s' ∈ Icc s₁ s₂, (∀ z : ℂ, z.re ∈ Icc s₁ s' → u z ∈ Λ.mid q) →
      ∀ z : ℂ, z.re ∈ Icc s₁ s' → Real.sqrt (energyDensity om J u z) ≤
        C * η * Real.exp (-(μ * min (z.re - s₁) (s' - z.re))) := by
    intro s' hs' hmap z hz
    have hI : InChart Λ u a b s₁ s' q := ⟨hu, hper, ha, hs'.2.trans_lt hb, hq, hmap⟩
    have h4 := hI.decay ht hκ0 hiso hC₀ hmv hη0 hηδ hηε
      (fun z hz => hη z ⟨hz.1, hz.2.trans hs'.2⟩) hz
    rwa [hκμ] at h4
  have hR := (Λ.dom q hq).pos
  set e := chartAt E q with he
  set N : Set Q := e.source ∩ e ⁻¹' ball (e q) (Λ.R q / 2) with hN
  have hNo : IsOpen N := e.isOpen_inter_preimage isOpen_ball
  have hPN : Λ.inner q ⊆ N := fun x hx => ⟨hx.1, closedBall_subset_ball (by linarith) hx.2⟩
  have hNm : N ⊆ Λ.mid q := fun x hx => ⟨hx.1, ball_subset_closedBall hx.2⟩
  have hstrip : ∀ z : ℂ, z.re ∈ Icc s₁ s₂ → z ∈ {z : ℂ | a < z.re ∧ z.re < b} := fun z hz =>
    ⟨ha.trans_le hz.1, hz.2.trans_lt hb⟩
  have hs₁ : s₁ ∈ Icc s₁ s₂ := ⟨le_rfl, hs⟩
  -- the first circle
  have hcirc := HolCover.capture (Λ := Λ.toHolCover) hq (isOpen_strip a b) hu.smooth
    (c := pt s₁ t₀) (w := Complex.I) (fun t _ => hstrip _ (by simpa using hs₁)) hst
    (β := fun t => η * t) (β' := fun _ => η)
    (fun t _ => by simpa using (hasDerivAt_id t).const_mul η)
    (fun t _ => by
      have hz : (pt s₁ t₀ + t • Complex.I).re ∈ Icc s₁ s₂ := by simpa using hs₁
      rw [hu.sqNorm_du (hstrip _ hz), Complex.norm_I, one_pow, one_mul]
      exact hη _ hz) (by
        have : 0 ≤ 2 * (C * η) / μ := by positivity
        linarith)
  have hcirc' : ∀ t ∈ Icc (0 : ℝ) 1, u (pt s₁ (t₀ + t)) ∈ Λ.inner q ∧
      ‖e (u (pt s₁ (t₀ + t))) - e (u (pt s₁ t₀))‖ ≤ Λ.M * η := fun t ht' => by
    have h5 := hcirc t ht'
    have h6 : pt s₁ t₀ + t • Complex.I = pt s₁ (t₀ + t) := by apply Complex.ext <;> simp
    rw [h6] at h5
    refine ⟨h5.1, h5.2.trans (mul_le_mul_of_nonneg_left ?_ hM.le)⟩
    rw [mul_zero, sub_zero]; exact mul_le_of_le_one_right hη0 ht'.2
  set γ : ℝ × ℝ → Q := fun p => u (pt (s₁ + p.1 * (s₂ - s₁)) (t₀ + p.2)) with hγ
  have hre : ∀ T ∈ Icc (0 : ℝ) 1, s₁ + T * (s₂ - s₁) ∈ Icc s₁ s₂ := fun T hT =>
    ⟨by nlinarith [hT.1], by nlinarith [hT.2]⟩
  have hγc : ContinuousOn γ (Icc 0 1 ×ˢ Icc 0 1) := by
    refine hu.smooth.continuousOn.comp (Continuous.continuousOn
      (continuous_pt.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
        (s₁ + p.1 * (s₂ - s₁), t₀ + p.2)))) fun p hp => hstrip _ (hre _ hp.1)
  have hstay := family_stays (HolCover.isClosed_inner hq) hNo hPN hγc
    (fun y hy => by simpa [hγ] using (hcirc' y hy).1) fun T hT hTN y hy => by
      set s' := s₁ + T * (s₂ - s₁) with hs'
      have hs'I := hre T hT
      have hmap : ∀ z : ℂ, z.re ∈ Icc s₁ s' → u z ∈ N := by
        intro z hz
        obtain ⟨τ, hτ, hτu⟩ := hper.exists_fract z.re z.im t₀
        rw [pt_re_im] at hτu
        rw [hτu]
        rcases hs.eq_or_lt with h12 | h12
        · have h7 : z.re = s₁ := le_antisymm (hz.2.trans (hs'I.2.trans h12.ge)) hz.1
          rw [h7]; exact hPN (hcirc' τ hτ).1
        · have h7 : z.re = s₁ + ((z.re - s₁) / (s₂ - s₁)) * (s₂ - s₁) := by
            rw [div_mul_cancel₀ _ (by linarith)]; ring
          have h8 := hTN ((z.re - s₁) / (s₂ - s₁))
            ⟨div_nonneg (by linarith [hz.1]) (by linarith), by
              rw [div_le_iff₀ (by linarith)]; linarith [hz.2]⟩ τ hτ
          simp only [hγ, ← h7] at h8
          exact h8
      have hI : InChart Λ u a b s₁ s' q :=
        ⟨hu, hper, ha, hs'I.2.trans_lt hb, hq, fun z hz => hNm (hmap z hz)⟩
      have h9 := hI.norm_horizontal_le hs'I.1 (A := C * η) (by positivity) hμ
        (hdec s' hs'I fun z hz => hNm (hmap z hz)) (t₀ + y)
      have h10 := (hcirc' y hy).2
      refine ⟨(hmap (pt s' (t₀ + y)) ⟨hs'I.1, le_rfl⟩).1, ?_⟩
      have h11 : dist (e (u (pt s₁ t₀))) (e q) < Λ.R q / 8 := hst.2
      have h12 : Λ.M * (2 * (C * η) / μ) + Λ.M * η ≤ Λ.R q / 8 := by
        rw [← mul_add]
        exact (mul_le_mul_of_nonneg_left hηρ hM.le).trans (Λ.ρ_le q hq)
      rw [mem_preimage, mem_closedBall]
      calc dist (e (u (pt s' (t₀ + y)))) (e q)
          ≤ dist (e (u (pt s' (t₀ + y)))) (e (u (pt s₁ (t₀ + y)))) +
            dist (e (u (pt s₁ (t₀ + y)))) (e (u (pt s₁ t₀))) + dist (e (u (pt s₁ t₀))) (e q) :=
          dist_triangle4 _ _ _ _
        _ ≤ Λ.M * (2 * (C * η) / μ) + Λ.M * η + Λ.R q / 8 := by
            rw [dist_eq_norm, dist_eq_norm]
            exact add_le_add (add_le_add h9 h10) h11.le
        _ ≤ _ := by linarith
  have hall : ∀ z : ℂ, z.re ∈ Icc s₁ s₂ → u z ∈ Λ.inner q := by
    intro z hz
    obtain ⟨τ, hτ, hτu⟩ := hper.exists_fract z.re z.im t₀
    rw [pt_re_im] at hτu
    rw [hτu]
    rcases hs.eq_or_lt with h12 | h12
    · have h7 : z.re = s₁ := le_antisymm (hz.2.trans h12.ge) hz.1
      rw [h7]; exact (hcirc' τ hτ).1
    · have h7 : z.re = s₁ + ((z.re - s₁) / (s₂ - s₁)) * (s₂ - s₁) := by
        rw [div_mul_cancel₀ _ (by linarith)]; ring
      have h8 := hstay ((z.re - s₁) / (s₂ - s₁))
        ⟨div_nonneg (by linarith [hz.1]) (by linarith), by
          rw [div_le_iff₀ (by linarith)]; linarith [hz.2]⟩ τ hτ
      simp only [hγ, ← h7] at h8
      exact h8
  exact fun z hz => ⟨hall z hz, hdec s₂ ⟨hs, le_rfl⟩ (fun z hz => hNm (hPN (hall z hz))) z hz⟩

/-- **Exponential decay of all derivatives**, read in the chart ball which contains the image. -/
theorem ActionCover.exists_cylinder_decay_derivatives [CompactSpace Q] [T2Space Q]
    (Λ : ActionCover om J) (hJ : IsCompatible om J) {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < 2 * Real.pi) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℂ → Q) (a b s₁ s₂ t₀ η : ℝ) (q : Q),
      IsJHol J u {z | a < z.re ∧ z.re < b} → IsPeriodicMap u → a < s₁ → s₁ ≤ s₂ → s₂ < b →
      q ∈ Λ.I → u (pt s₁ t₀) ∈ Λ.start q → 0 < η → η ≤ η₀ →
      (∀ z : ℂ, z.re ∈ Icc s₁ s₂ → Real.sqrt (energyDensity om J u z) ≤ η) →
      ∀ z : ℂ, z.re ∈ Icc (s₁ + 1 / 2) (s₂ - 1 / 2) →
        ‖iteratedFDeriv ℝ n (fderiv ℝ (chartRead (E := E) q u)) z‖ ≤
          C * η * Real.exp (-(μ * min (z.re - s₁) (s₂ - z.re))) := by
  obtain ⟨η₀, C, hη₀, hC, h⟩ := Λ.exists_cylinder_decay hJ hμ hμ'
  have hM := Λ.M_pos
  set A := Λ.M * C * Real.exp (μ / 2) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨min η₀ A⁻¹, lt_min hη₀ (inv_pos.2 hA0), fun n => ?_⟩
  obtain ⟨D, hD0, hD⟩ := exists_uniform_const Λ.I (P := fun q D => ∀ (f : ℂ → E) (c : ℂ) (ε : ℝ),
      0 < ε → ε ≤ 1 → IsLocalCurve (chartJ J q) (ball c (1 / 2)) f →
      MapsTo f (ball c (1 / 2)) (closedBall (chartAt E q q) (Λ.R q / 2)) →
      (∀ z ∈ ball c (1 / 2), ‖frameVec (chartJ J q) (chartAt E q q) f z‖ ≤ ε) →
      ∀ z ∈ ball c (1 / 4), ‖iteratedFDeriv ℝ n (fderiv ℝ f) z‖ ≤ D * ε)
    (fun q D D' hDD h f c ε h1 h2 h3 h4 h5 z hz => (h f c ε h1 h2 h3 h4 h5 z hz).trans
      (mul_le_mul_of_nonneg_right hDD h1.le)) fun q hq => by
        obtain ⟨D, -, hD⟩ := exists_curve_fderiv_bound (Λ.dom q hq).dom (isCompact_closedBall _ _)
          (Λ.dom q hq).half_sub n (r' := 1 / 4) (r := 1 / 2) (by norm_num)
        exact ⟨D, hD⟩
  refine ⟨D * A, by positivity,
    fun u a b s₁ s₂ t₀ η q hu hper ha hs hb hq hst hη0 hηle hη z hz => ?_⟩
  have h1 := h u a b s₁ s₂ t₀ η q hu hper ha hs hb hq hst hη0.le (hηle.trans (min_le_left _ _)) hη
  have hball : ∀ w ∈ ball z (1 / 2), |w.re - z.re| < 1 / 2 := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    simpa using (Complex.abs_re_le_norm (w - z)).trans_lt hw
  have hin : ∀ w ∈ ball z (1 / 2), w.re ∈ Icc s₁ s₂ := fun w hw => by
    have h2 := abs_lt.1 (hball w hw)
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hstrip : ball z (1 / 2) ⊆ {z : ℂ | a < z.re ∧ z.re < b} := fun w hw =>
    ⟨ha.trans_le (hin w hw).1, (hin w hw).2.trans_lt hb⟩
  have hsrc : MapsTo u (ball z (1 / 2)) (chartAt E q).source := fun w hw => (h1 w (hin w hw)).1.1
  set d := min (z.re - s₁) (s₂ - z.re) with hd
  set ε := A * η * Real.exp (-(μ * d)) with hε
  have hd0 : 0 ≤ d := le_min (by linarith [hz.1]) (by linarith [hz.2])
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    have h2 : A * η ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (hηle.trans (min_le_right _ _)) hA0.le
      rwa [mul_inv_cancel₀ hA0.ne'] at this
    have h3 : Real.exp (-(μ * d)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    exact mul_le_one₀ h2 (Real.exp_pos _).le h3
  have hmid : MapsTo (chartRead (E := E) q u) (ball z (1 / 2))
      (closedBall (chartAt E q q) (Λ.R q / 2)) := fun w hw =>
    HolCover.mem_half hq (h1 w (hin w hw)).1
  have h2 := hD q hq (chartRead (E := E) q u) z ε hε0 hε1
    ((hu.mono hstrip).isLocalCurve isOpen_ball hsrc) hmid (fun w hw => ?_) z
    (mem_ball_self (by norm_num))
  · refine h2.trans (le_of_eq ?_)
    rw [hε]; ring
  · refine ((HolCover.frameVec_compare hq (isOpen_strip a b) hu (hstrip hw) (hsrc hw)
      (hmid hw)).1).trans ?_
    refine (mul_le_mul_of_nonneg_left (h1 w (hin w hw)).2 hM.le).trans ?_
    have h3 := abs_lt.1 (hball w hw)
    have h4 : d - 1 / 2 ≤ min (w.re - s₁) (s₂ - w.re) := by
      refine le_min ?_ ?_
      · linarith [min_le_left (z.re - s₁) (s₂ - z.re)]
      · linarith [min_le_right (z.re - s₁) (s₂ - z.re)]
    have h5 : Real.exp (-(μ * min (w.re - s₁) (s₂ - w.re))) ≤
        Real.exp (μ / 2) * Real.exp (-(μ * d)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    calc Λ.M * (C * η * Real.exp (-(μ * min (w.re - s₁) (s₂ - w.re))))
        ≤ Λ.M * (C * η * (Real.exp (μ / 2) * Real.exp (-(μ * d)))) := by gcongr
      _ = ε := by rw [hε, hA]; ring

/-- **Exponential decay on long cylinders of small energy.**  For every rate `0 < μ < 2π` there are
`ε₀ > 0` and `C`, depending on `(Q, ω, J)`, the charts and `μ` only: if the energy `e` of `u` on
`[s₁, s₂] × S¹` is less than `ε₀`, then `u` maps `[s₁ + ½, s₂ - ½] × S¹` into one chart ball, and
`|du(z)| ≤ C e^{1/2} e^{-μ d(z)}` there. -/
theorem ActionCover.exists_cylinder_decay_energy [CompactSpace Q] [T2Space Q]
    (Λ : ActionCover om J) (hJ : IsCompatible om J) {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < 2 * Real.pi) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (u : ℂ → Q) (a b s₁ s₂ t₀ : ℝ) (q : Q),
      IsJHol J u {z | a < z.re ∧ z.re < b} → IsPeriodicMap u → a < s₁ → s₁ + 1 ≤ s₂ → s₂ < b →
      energy om J u {z | z.re ∈ Icc s₁ s₂ ∧ z.im ∈ Icc 0 1} < ENNReal.ofReal ε₀ →
      q ∈ Λ.I → u (pt (s₁ + 1 / 2) t₀) ∈ Λ.start q →
      ∀ z : ℂ, z.re ∈ Icc (s₁ + 1 / 2) (s₂ - 1 / 2) → u z ∈ Λ.inner q ∧
        Real.sqrt (energyDensity om J u z) ≤
          C * Real.sqrt (energy om J u {z | z.re ∈ Icc s₁ s₂ ∧ z.im ∈ Icc 0 1}).toReal *
            Real.exp (-(μ * min (z.re - s₁) (s₂ - z.re))) := by
  have ht := hJ.isTame
  obtain ⟨η₀, C, hη₀, hC, h⟩ := Λ.exists_cylinder_decay hJ hμ hμ'
  obtain ⟨ε₁, C₀, hε₁, hC₀, hmv⟩ := exists_mean_value_inequality ht
  set B := Real.sqrt (4 * C₀) with hB
  have hB0 : 0 < B := Real.sqrt_pos.2 (by positivity)
  refine ⟨min ε₁ ((η₀ / B) ^ 2), C * B * Real.exp (μ / 2), lt_min hε₁ (by positivity),
    by positivity, fun u a b s₁ s₂ t₀ q hu hper ha hs hb hE hq hst z hz => ?_⟩
  set D := {z : ℂ | z.re ∈ Icc s₁ s₂ ∧ z.im ∈ Icc (0 : ℝ) 1} with hD
  have hfin : energy om J u D ≠ ⊤ := (hE.trans ENNReal.ofReal_lt_top).ne
  set e := (energy om J u D).toReal with he
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  have hcont := hu.continuousOn_energyDensity (om := om) (isOpen_strip a b)
  have hη : ∀ w : ℂ, w.re ∈ Icc (s₁ + 1 / 2) (s₂ - 1 / 2) →
      Real.sqrt (energyDensity om J u w) ≤ B * Real.sqrt e := by
    intro w hw
    have h1 : {z : ℂ | z.re ∈ Icc (w.re - 1 / 2) (w.re + 1 / 2)} ⊆
        {z : ℂ | a < z.re ∧ z.re < b} := fun x hx =>
      ⟨by linarith [hx.1, hw.1], by linarith [hx.2, hw.2]⟩
    have h2 := energy_ball_le_mass ht hper w (hcont.mono h1)
    have h3 := energy_rect (om := om) (J := J) (u := u) ht (a := w.re - 1 / 2)
      (b := w.re + 1 / 2) (c := 0) (d := 1) (by linarith) zero_le_one
      (hcont.mono fun x hx => h1 hx.1)
    have h4 : energy om J u (ball w (1 / 2)) ≤ energy om J u D := by
      refine h2.trans ((le_of_eq h3.symm).trans (energy_mono u fun x hx => ⟨?_, hx.2⟩))
      exact ⟨by linarith [hx.1.1, hw.1], by linarith [hx.1.2, hw.2]⟩
    have h5 : ball w (1 / 2) ⊆ {z : ℂ | a < z.re ∧ z.re < b} := fun x hx => h1 (by
      rw [mem_ball, dist_eq_norm] at hx
      have h6 := (Complex.abs_re_le_norm (x - w)).trans_lt hx
      rw [Complex.sub_re, abs_lt] at h6
      exact ⟨by linarith, by linarith⟩)
    have h6 := hmv u w (1 / 2) (by norm_num) (hu.mono h5) (h4.trans_lt (hE.trans_le
      (ENNReal.ofReal_le_ofReal (min_le_left _ _))))
    have h7 : energyDensity om J u w ≤ 4 * C₀ * e := by
      refine h6.trans ?_
      rw [div_le_iff₀ (by norm_num)]
      have h8 := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin h4) hC₀.le
      refine h8.trans (le_of_eq (by ring))
    rw [hB, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt h7
  have hle : B * Real.sqrt e ≤ η₀ := by
    have h1 : e < (η₀ / B) ^ 2 := (ENNReal.lt_ofReal_iff_toReal_lt hfin).1
      (hE.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    have h2 : Real.sqrt e < η₀ / B := (Real.sqrt_lt' (by positivity)).2 h1
    rw [lt_div_iff₀ hB0] at h2
    linarith
  obtain ⟨h1, h2⟩ := h u a b (s₁ + 1 / 2) (s₂ - 1 / 2) t₀ (B * Real.sqrt e) q hu hper
    (by linarith) (by linarith) (by linarith) hq hst (by positivity) hle hη z hz
  refine ⟨h1, h2.trans ?_⟩
  have h3 : min (z.re - s₁) (s₂ - z.re) - 1 / 2 ≤
      min (z.re - (s₁ + 1 / 2)) (s₂ - 1 / 2 - z.re) := by
    refine le_min ?_ ?_
    · linarith [min_le_left (z.re - s₁) (s₂ - z.re)]
    · linarith [min_le_right (z.re - s₁) (s₂ - z.re)]
  have h4 : Real.exp (-(μ * min (z.re - (s₁ + 1 / 2)) (s₂ - 1 / 2 - z.re))) ≤
      Real.exp (μ / 2) * Real.exp (-(μ * min (z.re - s₁) (s₂ - z.re))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  calc _ ≤ C * (B * Real.sqrt e) *
        (Real.exp (μ / 2) * Real.exp (-(μ * min (z.re - s₁) (s₂ - z.re)))) := by gcongr
    _ = _ := by ring

end GWMemoir.General
