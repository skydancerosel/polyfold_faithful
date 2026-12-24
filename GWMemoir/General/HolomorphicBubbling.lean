import GWMemoir.General.RemovableSingularity

/-!
# Energy quantization and rescaling for `J`-holomorphic maps

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104).  `(Q, ω)` is a closed symplectic manifold.

* `eq_const_of_du_eq_zero`: a `J`-holomorphic plane with `du = 0` is constant.
* **`exists_energy_quantum`**: there is `ħ > 0`, depending on `(Q, ω, J)` only, such that every
  nonconstant `J`-holomorphic plane or sphere has energy at least `ħ`.
* `IsJSphere J u`: the plane `u` extends to a sphere; `isJSphere_of_energy`.
* **`energy_comp_hol`**: the conformal invariance of the energy.
* `exists_concentration_point`: Hofer's lemma.
* **`exists_bubble`**: where `|du_k|` is unbounded, rescaled maps converge in `C^∞_loc(ℂ)` to a
  nonconstant `J`-holomorphic sphere, whose energy is lost at the point.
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

/-! ## 1. Quantization -/

/-- A `J`-holomorphic map of the plane with `du = 0` is constant. -/
theorem eq_const_of_du_eq_zero {u : ℂ → Q} (hu : IsJHol J u univ) (h : ∀ z, du E u z = 0)
    (z w : ℂ) : u z = u w := by
  have hloc : IsLocallyConstant u := by
    refine (IsLocallyConstant.iff_eventually_eq u).2 fun z₀ => ?_
    have hc : Continuous u := continuousOn_univ.1 hu.smooth.continuousOn
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1
      ((chartAt E (u z₀)).open_source.preimage hc) z₀ (mem_chart_source E (u z₀))
    have hs : ContDiffOn ℝ ∞ (chartRead (E := E) (u z₀) u) (ball z₀ r) :=
      contDiffOn_chartRead (hu.smooth.mono (subset_univ _)) hsub
    have h0 : EqOn (fderiv ℝ (chartRead (E := E) (u z₀) u)) 0 (ball z₀ r) := fun x hx => by
      ext a
      rw [fderiv_chartRead (hsub hx) (hu.mdiff isOpen_univ (mem_univ x)), h x]
      simp
    filter_upwards [ball_mem_nhds z₀ hr] with x hx
    have h1 := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z₀ r).isPreconnected
      (hs.differentiableOn (by simp)) h0 hx (mem_ball_self hr)
    exact (chartAt E (u z₀)).injOn (hsub hx) (mem_chart_source E (u z₀)) h1
  exact hloc.apply_eq_of_preconnectedSpace z w

/-- **Energy quantization**: a constant `ħ > 0` bounds the energy of all nonconstant
`J`-holomorphic planes, hence of all nonconstant `J`-holomorphic spheres, from below. -/
theorem exists_energy_quantum [CompactSpace Q] [T2Space Q] (ht : IsTame om J) :
    ∃ ħ : ℝ, 0 < ħ ∧ ∀ u : ℂ → Q, IsJHol J u univ → (∃ z w, u z ≠ u w) →
      ENNReal.ofReal ħ ≤ energy om J u univ := by
  obtain ⟨ħ, hħ, h⟩ := exists_energy_threshold_plane ht
  refine ⟨ħ, hħ, fun u hu ⟨z, w, hzw⟩ => ?_⟩
  by_contra hlt
  exact hzw (eq_const_of_du_eq_zero hu (h u hu (not_le.1 hlt)) z w)

/-- The plane `u` is a `J`-holomorphic sphere without the point `∞`: the map `z ↦ u(1/z)` extends
over `0`. -/
def IsJSphere (J : AlmostComplexStructure E Q) (u : ℂ → Q) : Prop :=
  IsJHol J u univ ∧ ∃ x : Q, IsJHol J (Function.update (fun z => u z⁻¹) 0 x) univ

theorem isJSphere_of_energy [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) {u : ℂ → Q}
    (hu : IsJHol J u univ) (hE : energy om J u univ ≠ ⊤) : IsJSphere J u := by
  obtain ⟨x, -, hx⟩ := removable_singularity_at_infinity hJ hu hE
  exact ⟨hu, x, hx⟩

/-! ## 2. Conformal invariance -/

lemma det_mul_left (w : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ).det = ‖w‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.sq_norm, Complex.normSq_apply]

/-- **The conformal invariance of the energy**, for injective holomorphic functions. -/
theorem energy_comp_hol {u : ℂ → Q} {O V A : Set ℂ} (hu : IsJHol J u O)
    (hO : IsOpen O) (hV : IsOpen V) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ V) (hm : MapsTo φ V O)
    (hA : MeasurableSet A) (hAV : A ⊆ V) (hi : InjOn φ A) :
    energy om J (fun z => u (φ z)) A = energy om J u (φ '' A) := by
  have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA (f := φ)
    (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv φ z)).restrictScalars ℝ)
    (fun z hz => ((hφ.differentiableAt
      (hV.mem_nhds (hAV hz))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hi
    (fun z => ENNReal.ofReal (energyDensity om J u z))
  rw [energy, energy, h1]
  refine setLIntegral_congr_fun hA fun z hz => ?_
  rw [energyDensity_comp_hol hu hO (hφ.differentiableAt (hV.mem_nhds (hAV hz))) (hm (hAV hz)),
    det_mul_left, abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _)]

/-! ## 3. Points of concentration -/

/-- **Hofer's lemma** on a closed disc: near a point where `f` is large there is a point `x` and a
radius `d` with `f ≤ 2 f(x)` on the disc of radius `d` around `x` and `s f(c) ≤ 2 d f(x)`. -/
lemma exists_concentration_point {f : ℂ → ℝ} {c : ℂ} {s : ℝ} (hs : 0 < s)
    (hf : ContinuousOn f (closedBall c s)) (h0 : ∀ z, 0 ≤ f z) :
    ∃ (x : ℂ) (d : ℝ), x ∈ closedBall c s ∧ 0 ≤ d ∧ d ≤ s ∧ closedBall x d ⊆ closedBall c s ∧
      s * f c ≤ 2 * d * f x ∧ ∀ z ∈ closedBall x d, f z ≤ 2 * f x := by
  have hφc : ContinuousOn (fun z => (s - ‖z - c‖) * f z) (closedBall c s) :=
    (Continuous.continuousOn (by fun_prop)).mul hf
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall c s).exists_isMaxOn
    ⟨c, mem_closedBall_self hs.le⟩ hφc
  have hcc : s * f c ≤ (s - ‖x - c‖) * f x := by
    simpa using hmax (mem_closedBall_self hs.le)
  have hx' : ‖x - c‖ ≤ s := by simpa [dist_eq_norm] using hx
  have hn := norm_nonneg (x - c)
  have hz : ∀ z ∈ closedBall x ((s - ‖x - c‖) / 2), (s - ‖x - c‖) / 2 ≤ s - ‖z - c‖ :=
    fun z hz => by
      have h1 : ‖z - x‖ ≤ (s - ‖x - c‖) / 2 := by simpa [dist_eq_norm] using hz
      have h2 : ‖z - c‖ ≤ ‖z - x‖ + ‖x - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
  have hsub : closedBall x ((s - ‖x - c‖) / 2) ⊆ closedBall c s := fun z hz' => by
    have := hz z hz'
    rw [mem_closedBall, dist_eq_norm]; linarith
  refine ⟨x, (s - ‖x - c‖) / 2, hx, by linarith, by linarith, hsub, by linarith, fun z hz' => ?_⟩
  rcases hx'.eq_or_lt with h1 | h1
  · have h2 : z = x := by
      rw [h1, sub_self, zero_div, closedBall_zero] at hz'; exact hz'
    rw [h2]; linarith [h0 x]
  · have h3 : (s - ‖z - c‖) * f z ≤ (s - ‖x - c‖) * f x := hmax (hsub hz')
    have h4 : (s - ‖x - c‖) / 2 * f z ≤ (s - ‖z - c‖) * f z :=
      mul_le_mul_of_nonneg_right (hz z hz') (h0 z)
    have h5 : (s - ‖x - c‖) * f z ≤ (s - ‖x - c‖) * (2 * f x) := by linarith
    exact le_of_mul_le_mul_left h5 (by linarith)

/-- The energy of a map of the plane is the supremum of the energies of the discs `B_n(0)`. -/
lemma energy_univ_le {v : ℂ → Q} {C : ℝ≥0∞} (h : ∀ n : ℕ, energy om J v (ball 0 n) ≤ C) :
    energy om J v univ ≤ C := by
  have h1 : (⋃ n : ℕ, ball (0 : ℂ) n) = univ := iUnion_ball_nat 0
  have hd : Directed (· ⊆ ·) fun n : ℕ => ball (0 : ℂ) n :=
    (monotone_nat_of_le_succ fun n => ball_subset_ball (by push_cast; linarith)).directed_le
  rw [← h1, energy, setLIntegral_iUnion_of_directed _ hd]
  exact iSup_le h

/-- **Rescaling.**  Let `u k` be `J`-holomorphic on the disc `B_r(c)` with energies bounded by
`C < ∞`, and let `z k → c` with `|du_k(z k)| → ∞`.  Then, for a subsequence, there are points
`x k → c` and scales `l k → 0` such that the maps `z ↦ u k (x k + l k z)` converge in `C^∞_loc(ℂ)` to
a nonconstant `J`-holomorphic sphere `v`; its energy is at most every bound of the energies of the
`u k` on any small disc around `c`. -/
theorem exists_bubble [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) {u : ℕ → ℂ → Q}
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hu : ∀ k, IsJHol J (u k) (ball c r)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hE : ∀ k, energy om J (u k) (ball c r) ≤ C) {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 c))
    (hblow : Tendsto (fun k => Real.sqrt (energyDensity om J (u k) (z k))) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (x : ℕ → ℂ) (l : ℕ → ℝ) (v : ℂ → Q), StrictMono φ ∧
      Tendsto x atTop (𝓝 c) ∧ (∀ k, 0 < l k) ∧ Tendsto l atTop (𝓝 0) ∧
      SmoothLocConv E (fun k w => u (φ k) (x k + l k * w)) v univ ∧
      IsJSphere J v ∧ (∃ w w', v w ≠ v w') ∧ energyDensity om J v 0 = 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ∀ C' : ℝ≥0∞, (∀ᶠ k in atTop, energy om J (u (φ k)) (ball c ρ) ≤ C') →
        energy om J v univ ≤ C' := by
  have ht := hJ.isTame
  set a : ℕ → ℝ := fun k => Real.sqrt (energyDensity om J (u k) (z k)) with ha
  -- the first radii
  set s : ℕ → ℝ := fun k => (Real.sqrt (a k))⁻¹ with hs
  have hsa : Tendsto (fun k => Real.sqrt (a k)) atTop atTop := Real.tendsto_sqrt_atTop.comp hblow
  have hs0 : Tendsto s atTop (𝓝 0) := hsa.inv_tendsto_atTop
  have hev : ∀ᶠ k in atTop, 0 < a k ∧ closedBall (z k) (s k) ⊆ ball c r := by
    have h1 : Tendsto (fun k => s k + dist (z k) c) atTop (𝓝 (0 + 0)) :=
      hs0.add (tendsto_iff_dist_tendsto_zero.1 hz)
    filter_upwards [hblow.eventually_gt_atTop 0, h1.eventually_lt_const (by simpa using hr)]
      with k h2 h3
    exact ⟨h2, closedBall_subset_ball' h3⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hN' : ∀ k, N ≤ k + N := fun k => Nat.le_add_left _ _
  have hcont : ∀ k, ContinuousOn (fun w => Real.sqrt (energyDensity om J (u k) w)) (ball c r) :=
    fun k => Real.continuous_sqrt.comp_continuousOn ((hu k).continuousOn_energyDensity isOpen_ball)
  have hspos : ∀ k, 0 < s (k + N) := fun k =>
    inv_pos.2 (Real.sqrt_pos.2 (hN _ (hN' k)).1)
  -- the points of concentration
  have hconc := fun k => exists_concentration_point (hspos k)
    ((hcont (k + N)).mono (hN _ (hN' k)).2) fun w => Real.sqrt_nonneg _
  choose x d hx hd0 hds hsub hxa hbd using hconc
  set b : ℕ → ℝ := fun k => Real.sqrt (energyDensity om J (u (k + N)) (x k)) with hb
  have hsqa : ∀ k, s (k + N) * a (k + N) = Real.sqrt (a (k + N)) := fun k => by
    have h1 := (hN _ (hN' k)).1
    have h2 : 0 < Real.sqrt (a (k + N)) := Real.sqrt_pos.2 h1
    rw [hs]; simp only
    rw [inv_mul_eq_div, div_eq_iff h2.ne', Real.mul_self_sqrt h1.le]
  have hR : ∀ k, Real.sqrt (a (k + N)) ≤ 2 * (d k * b k) := fun k => by
    rw [← hsqa]; linarith [hxa k]
  have hapos : ∀ k, 0 < Real.sqrt (a (k + N)) := fun k => Real.sqrt_pos.2 (hN _ (hN' k)).1
  have hb0 : ∀ k, 0 < b k := fun k => by
    rcases (Real.sqrt_nonneg (energyDensity om J (u (k + N)) (x k))).eq_or_lt with h | h
    · exfalso
      have h1 := hR k
      rw [hb] at h1; simp only [← h, mul_zero] at h1
      linarith [hapos k]
    · exact h
  have hba : ∀ k, a (k + N) ≤ 2 * b k := fun k => by
    have h1 : s (k + N) * a (k + N) ≤ s (k + N) * (2 * b k) := by
      have h2 := mul_le_mul_of_nonneg_right (hds k) (hb0 k).le
      have h3 := hxa k
      change s (k + N) * a (k + N) ≤ 2 * d k * b k at h3
      linarith
    exact le_of_mul_le_mul_left h1 (hspos k)
  have hblow' : Tendsto (fun k => a (k + N)) atTop atTop :=
    (tendsto_add_atTop_iff_nat (f := a) N).2 hblow
  have hbt : Tendsto b atTop atTop :=
    tendsto_atTop_mono (fun k => by linarith [hba k]) (hblow'.atTop_div_const two_pos)
  have hRt : Tendsto (fun k => d k * b k) atTop atTop :=
    tendsto_atTop_mono (fun k => by
      have h1 := hR k
      simp only [Function.comp]
      linarith) ((Real.tendsto_sqrt_atTop.comp hblow').atTop_div_const two_pos)
  have hxc : Tendsto x atTop (𝓝 c) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun k => s (k + N) + dist (z (k + N)) c) atTop (𝓝 (0 + 0)) :=
      ((tendsto_add_atTop_iff_nat (f := s) N).2 hs0).add
        ((tendsto_add_atTop_iff_nat (f := fun k => dist (z k) c) N).2
          (tendsto_iff_dist_tendsto_zero.1 hz))
    rw [add_zero] at h1
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => (dist_triangle _ (z (k + N)) _).trans
      (add_le_add (hx k) le_rfl)) h1
  -- the rescaled maps
  set A : ℕ → ℂ → ℂ := fun k w => x k + ((b k)⁻¹ : ℝ) * w with hA
  have hAd : ∀ k w, HasDerivAt (A k) ((b k)⁻¹ : ℝ) w := fun k w =>
    (((hasDerivAt_id w).const_mul (((b k)⁻¹ : ℝ) : ℂ)).const_add (x k)).congr_deriv (mul_one _)
  have hAn : ∀ k, ‖(((b k)⁻¹ : ℝ) : ℂ)‖ = (b k)⁻¹ := fun k => by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (hb0 k)).le]
  have hAm : ∀ k, ∀ w ∈ ball (0 : ℂ) (d k * b k), A k w ∈ ball (x k) (d k) := fun k w hw => by
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball, dist_eq_norm, hA]
    simp only [add_sub_cancel_left]
    rw [norm_mul, hAn, inv_mul_lt_iff₀ (hb0 k)]; linarith
  have hAr : ∀ k, MapsTo (A k) (ball (0 : ℂ) (d k * b k)) (ball c r) := fun k w hw =>
    (hN _ (hN' k)).2 (hsub k (ball_subset_closedBall (hAm k w hw)))
  set V : ℕ → ℂ → Q := fun k w => u (k + N) (A k w) with hV
  have hVh : ∀ k, IsJHol J (V k) (ball 0 (d k * b k)) := fun k =>
    (hu (k + N)).comp_hol isOpen_ball isOpen_ball
      (fun w _ => (hAd k w).differentiableAt.differentiableWithinAt) (hAr k)
  have hVe : ∀ k, ∀ w ∈ ball (0 : ℂ) (d k * b k), Real.sqrt (energyDensity om J (V k) w) =
      (b k)⁻¹ * Real.sqrt (energyDensity om J (u (k + N)) (A k w)) := fun k w hw => by
    rw [hV]; simp only
    rw [sqrt_energyDensity_comp_hol (hu (k + N)) isOpen_ball (hAd k w).differentiableAt
      (hAr k hw), (hAd k w).deriv, hAn]
  have hVb : ∀ k, ∀ w ∈ ball (0 : ℂ) (d k * b k), Real.sqrt (energyDensity om J (V k) w) ≤ 2 :=
    fun k w hw => by
      rw [hVe k w hw, inv_mul_le_iff₀ (hb0 k)]
      have := hbd k _ (ball_subset_closedBall (hAm k w hw))
      change _ ≤ 2 * b k at this
      linarith
  have hexh : ∀ K : Set ℂ, IsCompact K → ∀ᶠ k in atTop, K ⊆ ball 0 (d k * b k) := fun K hK => by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    filter_upwards [hRt.eventually_ge_atTop R] with k hk
    exact hR.trans (ball_subset_ball hk)
  obtain ⟨ψ, v, hψ, hv, hconv⟩ := exists_convergent_subsequence ht isOpen_univ
    (fun k => isOpen_ball) hVh (fun K _ hK => hexh K hK) fun K _ hK =>
      ⟨2, (hexh K hK).mono fun k hk w hw => hVb k w (hk hw)⟩
  -- the limit is not constant
  have hv0 : energyDensity om J v 0 = 1 := by
    have h1 := hconv.tendsto_energyDensity (om := om) isOpen_univ hv (fun k => isOpen_ball)
      (fun k => hVh (ψ k)) (mem_univ 0) (hψ.tendsto_atTop.eventually
        ((hexh {0} isCompact_singleton).mono fun k hk => hk rfl))
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hψ.tendsto_atTop.eventually ((hexh {0} isCompact_singleton).mono
      fun k hk => hk rfl)] with k hk
    have h2 := hVe (ψ k) 0 hk
    have h3 : A (ψ k) 0 = x (ψ k) := by simp [hA]
    rw [h3] at h2
    have h4 : (b (ψ k))⁻¹ * Real.sqrt (energyDensity om J (u (ψ k + N)) (x (ψ k))) = 1 :=
      inv_mul_cancel₀ (hb0 (ψ k)).ne'
    rw [h4, Real.sqrt_eq_one] at h2
    exact h2.symm
  have hnc : ∃ w w', v w ≠ v w' := by
    by_contra hcon
    push Not at hcon
    have h1 : v = fun _ => v 0 := funext fun w => hcon w 0
    have h2 : du E v 0 = 0 := by rw [h1]; exact mfderiv_const
    have h3 : energyDensity om J v 0 = 0 := by
      simp [energyDensity, h2, sqNorm]
    rw [hv0] at h3
    exact one_ne_zero h3
  -- the energy
  have hbinv : Tendsto (fun k => (b k)⁻¹) atTop (𝓝 0) := hbt.inv_tendsto_atTop
  have hen : ∀ ρ : ℝ, 0 < ρ → ∀ C' : ℝ≥0∞,
      (∀ᶠ k in atTop, energy om J (u (ψ k + N)) (ball c ρ) ≤ C') → energy om J v univ ≤ C' := by
    intro ρ hρ C' hC'
    refine energy_univ_le fun n => ?_
    have h5 : ∀ᶠ k in atTop, ball (0 : ℂ) n ⊆ ball 0 (d k * b k) := by
      filter_upwards [hexh _ (isCompact_closedBall (0 : ℂ) n)] with k hk
      exact ball_subset_closedBall.trans hk
    refine hconv.energy_le (om := om) isOpen_univ hv (fun k => isOpen_ball) (fun k => hVh (ψ k))
      isOpen_ball.measurableSet (subset_univ _) (hψ.tendsto_atTop.eventually h5) ?_
    have h6 : ∀ᶠ k in atTop, dist (x k) c + (b k)⁻¹ * n < ρ := by
      have h7 : Tendsto (fun k => dist (x k) c + (b k)⁻¹ * n) atTop (𝓝 (0 + 0 * n)) :=
        (tendsto_iff_dist_tendsto_zero.1 hxc).add (hbinv.mul_const _)
      exact h7.eventually_lt_const (by simpa using hρ)
    filter_upwards [hC', hψ.tendsto_atTop.eventually h5, hψ.tendsto_atTop.eventually h6]
      with k h8 h9 h10
    have h11 := energy_comp_hol (om := om) (hu (ψ k + N)) isOpen_ball isOpen_ball
      (fun w _ => (hAd (ψ k) w).differentiableAt.differentiableWithinAt) (hAr (ψ k))
      isOpen_ball.measurableSet h9 fun w _ w' _ hww => by
        have h12 : (((b (ψ k))⁻¹ : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (inv_pos.2 (hb0 (ψ k))).ne'
        exact mul_left_cancel₀ h12 (add_left_cancel hww)
    refine (le_of_eq h11).trans ((energy_mono _ ?_).trans h8)
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball]
    refine lt_of_le_of_lt (dist_triangle _ (x (ψ k)) _) (lt_of_le_of_lt ?_ h10)
    rw [add_comm]
    refine add_le_add le_rfl ?_
    rw [dist_eq_norm, hA]; simp only [add_sub_cancel_left]
    rw [norm_mul, hAn]
    exact mul_le_mul_of_nonneg_left hw.le (inv_pos.2 (hb0 _)).le
  have hEv : energy om J v univ ≠ ⊤ :=
    ne_top_of_le_ne_top hC (hen r hr C (Eventually.of_forall fun k => hE _))
  refine ⟨fun k => ψ k + N, fun k => x (ψ k), fun k => (b (ψ k))⁻¹, v,
    fun i j hij => Nat.add_lt_add_right (hψ hij) N, hxc.comp hψ.tendsto_atTop,
    fun k => inv_pos.2 (hb0 _), hbinv.comp hψ.tendsto_atTop, hconv,
    isJSphere_of_energy hJ hv hEv, hnc, hv0, hen⟩

end GWMemoir.General
