import GWMemoir.General.HolomorphicCharts

/-!
# The mean value inequality for `J`-holomorphic maps

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104).  `(Q, ω)` is a closed symplectic manifold and `J` a smooth almost
complex structure tamed by `ω`; `e(u) = ½ |du|²` is the energy density.

* `sq_setIntegral_le`: `(∫_A g)² ≤ |A| ∫_A g²`.
* **`exists_mean_value_inequality`**: there are `ε₀ > 0` and `C`, depending on `(Q, ω, J)` only,
  such that `E(u; B_r(c)) < ε₀` implies `e(u)(c) ≤ C E(u; B_r(c)) / r²`.
* **`exists_energy_threshold_plane`**: a `J`-holomorphic plane of energy less than `ε₀` has `du = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric

noncomputable section

namespace GWMemoir.General

/-- `(∫_A g)² ≤ |A| ∫_A g²`. -/
lemma sq_setIntegral_le {A : Set ℂ} {g : ℂ → ℝ} (hA : volume A ≠ ⊤)
    (h1 : IntegrableOn g A) (h2 : IntegrableOn (fun z => g z ^ 2) A) :
    (∫ z in A, g z) ^ 2 ≤ volume.real A * ∫ z in A, g z ^ 2 := by
  set a := volume.real A with ha
  have ha0 : 0 ≤ a := measureReal_nonneg
  set I := ∫ z in A, g z with hI
  have hI2 : 0 ≤ ∫ z in A, g z ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rcases ha0.eq_or_lt with h0 | h0
  · have h3 : volume A = 0 := by
      have : (volume A).toReal = 0 := h0.symm
      rcases (ENNReal.toReal_eq_zero_iff _).1 this with h | h
      · exact h
      · exact absurd h hA
    have h4 : I = 0 := by rw [hI, Measure.restrict_eq_zero.2 h3, integral_zero_measure]
    rw [h4, ← h0]; simp
  · have h3 : 0 ≤ ∫ z in A, (g z - I / a) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hc : IntegrableOn (fun _ : ℂ => (I / a) ^ 2) A := integrableOn_const hA
    have h4 : ∫ z in A, (g z - I / a) ^ 2 =
        (∫ z in A, g z ^ 2) - 2 * (I / a) * I + a * (I / a) ^ 2 := by
      have e : ∀ z, (g z - I / a) ^ 2 = (g z ^ 2 - 2 * (I / a) * g z) + (I / a) ^ 2 := fun z => by
        ring
      simp only [e]
      have i0 : IntegrableOn (fun z => 2 * (I / a) * g z) A := h1.const_mul _
      have i1 : IntegrableOn (fun z => g z ^ 2 - 2 * (I / a) * g z) A := h2.sub i0
      rw [integral_add i1 hc, integral_sub h2 i0,
        integral_const_mul, setIntegral_const, smul_eq_mul]
    rw [h4] at h3
    have h5 : a * (I / a) ^ 2 = I ^ 2 / a := by field_simp
    have h6 : 2 * (I / a) * I = 2 * (I ^ 2 / a) := by ring
    rw [h5, h6] at h3
    have h7 : I ^ 2 / a ≤ ∫ z in A, g z ^ 2 := by linarith
    rw [div_le_iff₀ h0] at h7
    linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}

/-- The estimate at one scale: if `|du| ≤ a` on a disc of radius `σ` with `σ a` small, then
`|du(c)| ≤ C (E^{1/2} / σ + σ a²)`. -/
theorem HolCover.exists_scale_estimate [T2Space Q] (Λ : HolCover om J) (ht : IsTame om J) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℂ → Q) (O : Set ℂ) (c : ℂ) (σ a : ℝ), IsOpen O → IsJHol J u O →
      0 < σ → closedBall c σ ⊆ O → σ * a ≤ Λ.ρ →
      (∀ z ∈ closedBall c σ, Real.sqrt (energyDensity om J u z) ≤ a) →
      Real.sqrt (energyDensity om J u c) ≤
        C * (Real.sqrt (∫ z in ball c σ, energyDensity om J u z) / σ + σ * a ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_uniform_const Λ.I (P := fun q C =>
      ∀ (f : ℂ → E) (O : Set ℂ), IsOpen O → IsLocalCurve (chartJ J q) O f →
      MapsTo f O (closedBall (chartAt E q q) (Λ.R q / 2)) →
      ∀ (c : ℂ) (r : ℝ), 0 < r → closedBall c r ⊆ O →
      ∀ B : ℝ, (∀ z ∈ closedBall c r, ‖frameVec (chartJ J q) (chartAt E q q) f z‖ ≤ B) →
      ‖frameVec (chartJ J q) (chartAt E q q) f c‖ ≤
        C * (r⁻¹ ^ 2 * (∫ z in ball c r, ‖frameVec (chartJ J q) (chartAt E q q) f z‖) + r * B ^ 2))
    (fun q C C' hCC h f O hO hf hm c r hr hs B hB => (h f O hO hf hm c r hr hs B hB).trans
      (mul_le_mul_of_nonneg_right hCC (add_nonneg (mul_nonneg (by positivity)
        (integral_nonneg fun _ => norm_nonneg _)) (by positivity))))
    fun q hq => by
      obtain ⟨C, -, hC⟩ := exists_frameVec_value_bound (Λ.dom q hq).dom
        (isCompact_closedBall _ _) (Λ.dom q hq).half_sub
      exact ⟨C, hC⟩
  have hM := Λ.M_pos
  refine ⟨Λ.M * C * (2 * Λ.M + Λ.M ^ 2) + 1, by positivity,
    fun u O c σ a hO hu hσ hsub hρ ha => ?_⟩
  obtain ⟨q, hq, hst⟩ := Λ.exists_start (u c)
  have hcap := HolCover.capture_closedBall hq hO hu hσ.le hsub hst ha hρ
  obtain ⟨O', hO', hAO', hO'O, hsrc, hloc, hmaps⟩ :=
    HolCover.exists_open_chartRead hq hO hu hsub fun z hz => (hcap z hz).1
  have hcmp := fun z (hz : z ∈ closedBall c σ) => HolCover.frameVec_compare hq hO hu (hsub hz)
    (hsrc (hAO' hz)) (hmaps (hAO' hz))
  set v := frameVec (chartJ J q) (chartAt E q q) (chartRead (E := E) q u) with hv
  have hcc : c ∈ closedBall c σ := mem_closedBall_self hσ.le
  have ha0 : 0 ≤ a := (Real.sqrt_nonneg _).trans (ha c hcc)
  have h1 := hC q hq _ O' hO' hloc hmaps c σ hσ hAO' (Λ.M * a) fun z hz =>
    ((hcmp z hz).1).trans (mul_le_mul_of_nonneg_left (ha z hz) hM.le)
  rw [← hv] at h1
  -- the integral
  set Ee := ∫ z in ball c σ, energyDensity om J u z with hEe
  have hec : ContinuousOn (energyDensity om J u) (closedBall c σ) :=
    (hu.continuousOn_energyDensity hO).mono hsub
  have hei : IntegrableOn (energyDensity om J u) (ball c σ) :=
    (hec.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hsi : IntegrableOn (fun z => Real.sqrt (energyDensity om J u z)) (ball c σ) :=
    ((Real.continuous_sqrt.comp_continuousOn hec).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hsq : ∀ z, Real.sqrt (energyDensity om J u z) ^ 2 = energyDensity om J u z := fun z =>
    Real.sq_sqrt (ht.energyDensity_nonneg u z)
  have h2 := sq_setIntegral_le (A := ball c σ) measure_ball_lt_top.ne hsi (by simpa only [hsq])
  simp only [hsq] at h2
  have hEe0 : 0 ≤ Ee := integral_nonneg fun z => ht.energyDensity_nonneg u z
  have hvol : volume.real (ball c σ) = σ ^ 2 * Real.pi := by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hσ.le]
    simp
  rw [hvol] at h2
  have h3 : ∫ z in ball c σ, Real.sqrt (energyDensity om J u z) ≤ 2 * σ * Real.sqrt Ee := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine h2.trans ?_
    rw [mul_pow, Real.sq_sqrt hEe0]
    have : (2 * σ) ^ 2 = σ ^ 2 * 4 := by ring
    rw [this]
    gcongr
    exact Real.pi_le_four
  have hvc : ContinuousOn v O' :=
    (hloc.contDiffOn_frameVec (Λ.dom q hq).dom hO' fun z hz =>
      (Λ.dom q hq).half_sub (hmaps hz)).continuousOn
  have h4 : ∫ z in ball c σ, ‖v z‖ ≤ Λ.M * (2 * σ * Real.sqrt Ee) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hM.le)
    rw [← integral_const_mul]
    refine setIntegral_mono_on ?_ (hsi.const_mul _) isOpen_ball.measurableSet fun z hz =>
      (hcmp z (ball_subset_closedBall hz)).1
    exact ((hvc.mono hAO').norm.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hs0 : 0 ≤ Real.sqrt Ee := Real.sqrt_nonneg _
  have h5 : σ⁻¹ ^ 2 * (∫ z in ball c σ, ‖v z‖) + σ * (Λ.M * a) ^ 2 ≤
      (2 * Λ.M + Λ.M ^ 2) * (Real.sqrt Ee / σ + σ * a ^ 2) := by
    have h6 : σ⁻¹ ^ 2 * (∫ z in ball c σ, ‖v z‖) ≤ 2 * Λ.M * (Real.sqrt Ee / σ) := by
      calc _ ≤ σ⁻¹ ^ 2 * (Λ.M * (2 * σ * Real.sqrt Ee)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by field_simp
    have h7 : 0 ≤ Real.sqrt Ee / σ := by positivity
    have h8 : 0 ≤ σ * a ^ 2 := by positivity
    have h9 : σ * (Λ.M * a) ^ 2 = Λ.M ^ 2 * (σ * a ^ 2) := by ring
    rw [h9]
    nlinarith [mul_nonneg hM.le h8, mul_nonneg (sq_nonneg Λ.M) h7]
  have hX : 0 ≤ Real.sqrt Ee / σ + σ * a ^ 2 := by positivity
  calc Real.sqrt (energyDensity om J u c) ≤ Λ.M * ‖v c‖ := (hcmp c hcc).2
    _ ≤ Λ.M * (C * ((2 * Λ.M + Λ.M ^ 2) * (Real.sqrt Ee / σ + σ * a ^ 2))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h5 hC0)) hM.le
    _ = (Λ.M * C * (2 * Λ.M + Λ.M ^ 2)) * (Real.sqrt Ee / σ + σ * a ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hX

lemma integral_energyDensity_le {u : ℂ → Q} {A B : Set ℂ} (ht : IsTame om J)
    (hAB : A ⊆ B) (hc : IntegrableOn (energyDensity om J u) A)
    (hfin : energy om J u B ≠ ⊤) :
    ∫ z in A, energyDensity om J u z ≤ (energy om J u B).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z =>
    ht.energyDensity_nonneg u z) hc.aestronglyMeasurable]
  exact ENNReal.toReal_mono hfin (energy_mono u hAB)

/-- **The mean value inequality.**  There are `ε₀ > 0` and `C`, depending on `(Q, ω, J)` only, such
that for every `J`-holomorphic `u` on the disc `B_r(c)` with `E(u; B_r(c)) < ε₀` the energy density
at `c` is at most `C E(u; B_r(c)) / r²`. -/
theorem exists_mean_value_inequality [CompactSpace Q] [T2Space Q] (ht : IsTame om J) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (u : ℂ → Q) (c : ℂ) (r : ℝ), 0 < r → IsJHol J u (ball c r) →
      energy om J u (ball c r) < ENNReal.ofReal ε₀ →
      energyDensity om J u c ≤ C * (energy om J u (ball c r)).toReal / r ^ 2 := by
  obtain ⟨Λ⟩ := exists_holCover ht
  obtain ⟨C, hC0, hC⟩ := Λ.exists_scale_estimate ht
  set κ := min (Λ.ρ / 2) (1 / (8 * C)) with hκ
  have hκ0 : 0 < κ := lt_min (by linarith [Λ.ρ_pos]) (by positivity)
  have hκ1 : κ * 2 ≤ Λ.ρ := by linarith [min_le_left (Λ.ρ / 2) (1 / (8 * C))]
  have hκ2 : 4 * C * κ ≤ 1 / 2 := by
    have h1 : κ ≤ 1 / (8 * C) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  refine ⟨(κ / (2 * C)) ^ 2, 16 * C ^ 2, by positivity, by positivity,
    fun u c r hr hu hE => ?_⟩
  set E₁ := (energy om J u (ball c r)).toReal with hEt
  have hfin : energy om J u (ball c r) ≠ ⊤ := (hE.trans ENNReal.ofReal_lt_top).ne
  have hE0 : 0 ≤ E₁ := ENNReal.toReal_nonneg
  have hE1 : Real.sqrt E₁ < κ / (2 * C) := by
    rw [Real.sqrt_lt' (by positivity)]
    exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).1 hE
  have hcont : ContinuousOn (fun z => Real.sqrt (energyDensity om J u z)) (ball c r) :=
    Real.continuous_sqrt.comp_continuousOn (hu.continuousOn_energyDensity isOpen_ball)
  have key : ∀ s, 0 < s → s < r → s * Real.sqrt (energyDensity om J u c) ≤ 4 * C * Real.sqrt E₁ := by
    intro s hs hsr
    have hsub : closedBall c s ⊆ ball c r := closedBall_subset_ball hsr
    set φ : ℂ → ℝ := fun z => (s - ‖z - c‖) * Real.sqrt (energyDensity om J u z) with hφ
    have hφc : ContinuousOn φ (closedBall c s) :=
      (Continuous.continuousOn (by fun_prop)).mul (hcont.mono hsub)
    obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_closedBall c s).exists_isMaxOn
      ⟨c, mem_closedBall_self hs.le⟩ hφc
    have hcc : s * Real.sqrt (energyDensity om J u c) ≤ φ z₀ := by
      have := hmax (mem_closedBall_self hs.le); simpa [hφ] using this
    refine hcc.trans ?_
    have hz₀' : ‖z₀ - c‖ ≤ s := by simpa [dist_eq_norm] using hz₀
    set d := s - ‖z₀ - c‖ with hd
    set a := Real.sqrt (energyDensity om J u z₀) with ha
    have hφz : φ z₀ = d * a := rfl
    rw [hφz]
    have hd0 : 0 ≤ d := by linarith
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    rcases hd0.eq_or_lt with hd0 | hd0
    · rw [← hd0, zero_mul]; positivity
    rcases ha0.eq_or_lt with ha0 | ha0
    · rw [← ha0, mul_zero]; positivity
    set σ := min (d / 2) (κ / a) with hσ
    have hσ0 : 0 < σ := lt_min (by positivity) (by positivity)
    have hσd : σ ≤ d / 2 := min_le_left _ _
    have hσa : σ * a ≤ κ := by rw [← le_div_iff₀ ha0]; exact min_le_right _ _
    have hball : ∀ z ∈ closedBall z₀ σ, d / 2 ≤ s - ‖z - c‖ := fun z hz => by
      have h1 : ‖z - z₀‖ ≤ σ := by simpa [dist_eq_norm] using hz
      have h2 : ‖z - c‖ ≤ ‖z - z₀‖ + ‖z₀ - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
    have hsub2 : closedBall z₀ σ ⊆ closedBall c s := fun z hz => by
      have := hball z hz
      rw [mem_closedBall, dist_eq_norm]; linarith
    have hbd : ∀ z ∈ closedBall z₀ σ, Real.sqrt (energyDensity om J u z) ≤ 2 * a := by
      intro z hz
      have h1 : φ z ≤ d * a := hmax (hsub2 hz)
      have h2 : d / 2 * Real.sqrt (energyDensity om J u z) ≤ φ z :=
        mul_le_mul_of_nonneg_right (hball z hz) (Real.sqrt_nonneg _)
      have h3 : d * Real.sqrt (energyDensity om J u z) ≤ d * (2 * a) := by linarith
      exact le_of_mul_le_mul_left h3 hd0
    have h1 := hC u (ball c r) z₀ σ (2 * a) isOpen_ball hu hσ0 (hsub2.trans hsub)
      (by linarith) hbd
    have hint : ∫ z in ball z₀ σ, energyDensity om J u z ≤ E₁ := by
      refine integral_energyDensity_le ht
        ((ball_subset_closedBall.trans hsub2).trans hsub) ?_ hfin
      exact (((hu.continuousOn_energyDensity isOpen_ball).mono
        (hsub2.trans hsub)).integrableOn_compact (isCompact_closedBall _ _)).mono_set
          ball_subset_closedBall
    have h2 : a ≤ C * (Real.sqrt E₁ / σ) + (4 * C * κ) * a := by
      calc a ≤ C * (Real.sqrt (∫ z in ball z₀ σ, energyDensity om J u z) / σ +
              σ * (2 * a) ^ 2) := h1
        _ ≤ C * (Real.sqrt E₁ / σ + σ * (2 * a) ^ 2) := by gcongr
        _ = C * (Real.sqrt E₁ / σ) + 4 * C * (σ * a) * a := by ring
        _ ≤ _ := by gcongr
    have h3 : a ≤ 2 * C * (Real.sqrt E₁ / σ) := by nlinarith
    have h4 : σ * a ≤ 2 * C * Real.sqrt E₁ := by
      calc σ * a ≤ σ * (2 * C * (Real.sqrt E₁ / σ)) := by gcongr
        _ = _ := by field_simp
    have h5 : 2 * C * Real.sqrt E₁ < κ := by
      rw [lt_div_iff₀ (by positivity)] at hE1; linarith
    have h6 : σ = d / 2 := by
      rcases min_choice (d / 2) (κ / a) with h | h
      · exact h
      · exfalso
        have h7 : σ * a = κ := by rw [hσ, h]; field_simp
        linarith
    rw [h6] at h4; linarith
  have hsq : Real.sqrt (energyDensity om J u c) ^ 2 = energyDensity om J u c :=
    Real.sq_sqrt (ht.energyDensity_nonneg u c)
  have h1 : r * Real.sqrt (energyDensity om J u c) ≤ 4 * C * Real.sqrt E₁ := by
    have h2 : Tendsto (fun s : ℝ => s * Real.sqrt (energyDensity om J u c)) (𝓝[<] r)
        (𝓝 (r * Real.sqrt (energyDensity om J u c))) :=
      ((continuous_id.mul continuous_const).tendsto r).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsLT hr] with s hs using key s hs.1 hs.2
  rw [le_div_iff₀ (by positivity)]
  have h3 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, mul_pow, hsq, Real.sq_sqrt hE0] at h3
  nlinarith

/-- **The energy threshold for planes**: a `J`-holomorphic map on `ℂ` of energy less than a constant
`ħ > 0`, which depends on `(Q, ω, J)` only, has `du = 0`. -/
theorem exists_energy_threshold_plane [CompactSpace Q] [T2Space Q] (ht : IsTame om J) :
    ∃ ħ : ℝ, 0 < ħ ∧ ∀ u : ℂ → Q, IsJHol J u univ → energy om J u univ < ENNReal.ofReal ħ →
      ∀ z, du E u z = 0 := by
  obtain ⟨ε₀, C, hε₀, hC, h⟩ := exists_mean_value_inequality ht
  refine ⟨ε₀, hε₀, fun u hu hE z => ?_⟩
  have hfin : energy om J u univ ≠ ⊤ := (hE.trans ENNReal.ofReal_lt_top).ne
  have h1 : ∀ r : ℝ, 0 < r →
      energyDensity om J u z ≤ C * (energy om J u univ).toReal / r ^ 2 := fun r hr => by
    have h2 := energy_mono (om := om) (J := J) u (subset_univ (ball z r))
    refine (h u z r hr (hu.mono (subset_univ _)) (h2.trans_lt hE)).trans ?_
    gcongr
  have h2 : Tendsto (fun r : ℝ => C * (energy om J u univ).toReal / r ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h3 : energyDensity om J u z ≤ 0 := by
    refine ge_of_tendsto h2 ?_
    filter_upwards [eventually_gt_atTop 0] with r hr using h1 r hr
  have h4 : energyDensity om J u z = 0 := le_antisymm h3 (ht.energyDensity_nonneg u z)
  ext w
  have h5 := hu.sqNorm_du (om := om) (mem_univ z) w
  rw [h4, mul_zero] at h5
  simpa using ht.sqNorm_eq_zero h5

end GWMemoir.General
