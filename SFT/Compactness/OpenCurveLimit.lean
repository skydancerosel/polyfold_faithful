import SFT.Building.CurveLimit

/-!
# Limits of holomorphic maps on open subsets of the plane

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.1 and 10.2.2. The argument is ours; it is the one of `exists_curve_limit`, for open sets instead of the plane.

* **`exists_curve_limit_open`**: solutions of `f_t = J(f) f_s` near the points of an open set, with locally bounded gradient and bounded at every point, have a subsequence which converges with all derivatives, locally uniformly.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Jc : E → E →L[ℝ] E} {W : Set E}

/-- **Solutions with locally bounded gradient on an open set have a convergent subsequence.** -/
theorem exists_curve_limit_open (hs : ContDiff ℝ ∞ Jc) (hW : IsOpen W) (hsq : ∀ y ∈ W, ∀ v, Jc y (Jc y v) = -v) {O : Set ℂ} (hO : IsOpen O) {f : ℕ → ℂ → E}
    (hf : ∀ z ∈ O, ∃ r B : ℝ, 0 < r ∧ ball z r ⊆ O ∧ ∀ᶠ n in atTop, IsLocalCurve Jc (ball z r) (f n) ∧ ∀ w ∈ ball z r, ‖fderiv ℝ (f n) w‖ ≤ B)
    (hK : ∀ z ∈ O, ∃ K, IsCompact K ∧ K ⊆ W ∧ ∀ᶠ n in atTop, f n z ∈ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℂ → E, IsLocalCurve Jc O g ∧ (∀ z ∈ O, g z ∈ W) ∧
      ∀ z ∈ O, ∃ r, 0 < r ∧ ball z r ⊆ O ∧ ∀ i : ℕ, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ i (f (φ n))) (iteratedFDeriv ℝ i g) atTop (ball z r) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hK' : ∀ z, ∃ K : Set E, IsCompact K ∧ K.Nonempty ∧ (z ∈ O → K ⊆ W ∧ ∀ᶠ n in atTop, f n z ∈ K) := fun z => by
    by_cases hz : z ∈ O
    · obtain ⟨K, h1, h2, h3⟩ := hK z hz
      obtain ⟨n, hn⟩ := h3.exists
      exact ⟨K, h1, ⟨_, hn⟩, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨{0}, isCompact_singleton, singleton_nonempty _, fun h => absurd h hz⟩
  choose K hKc hne hKO using hK'
  -- convergence on a countable dense set
  set D := TopologicalSpace.denseSeq ℂ
  have hDd : Dense (range D) := TopologicalSpace.denseRange_denseSeq ℂ
  choose k₀ hk₀ using hne
  classical
  obtain ⟨x, -, φ, hφ, hx⟩ := (isCompact_univ_pi fun i => hKc (D i)).tendsto_subseq (x := fun n i => if f n (D i) ∈ K (D i) then f n (D i) else k₀ (D i)) fun n i _ => by
    by_cases h : f n (D i) ∈ K (D i)
    · simp only [h, if_true]
    · simp only [h, if_false]; exact hk₀ _
  have hDc : ∀ i, D i ∈ O → Tendsto (fun n => f (φ n) (D i)) atTop (𝓝 (x i)) := fun i hi => by
    refine (tendsto_pi_nhds.1 hx i).congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually (hKO _ hi).2] with n hn
    simp only [comp_apply, hn, if_true]
  -- pointwise convergence
  have hlip : ∀ (f' : ℂ → E) (z : ℂ) (r B : ℝ), IsLocalCurve Jc (ball z r) f' → (∀ w ∈ ball z r, ‖fderiv ℝ f' w‖ ≤ B) → ∀ x ∈ ball z r, ∀ y ∈ ball z r, ‖f' x - f' y‖ ≤ B * ‖x - y‖ :=
    fun f' z r B h1 h2 => lipschitz_of_fderiv_bound (fun z hz => ((h1.smooth.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt) h2
  have hpt : ∀ z, ∃ a, z ∈ O → Tendsto (fun n => f (φ n) z) atTop (𝓝 a) := fun z => by
    by_cases hz : z ∈ O
    swap
    · exact ⟨0, fun h => absurd h hz⟩
    obtain ⟨r, B, hr, hrO, hev⟩ := hf z hz
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually hev)
    have h1 := exists_tendsto_of_dense (S := ball z r) (D := range D) (hDd.open_subset_closure_inter isOpen_ball) (g := fun n => f (φ (n + N))) (L := B)
      (fun n => hlip _ _ _ _ (hN _ (Nat.le_add_left _ _)).1 (hN _ (Nat.le_add_left _ _)).2) (by
        rintro _ ⟨hy, i, rfl⟩
        exact ⟨x i, (tendsto_add_atTop_iff_nat (f := fun n => f (φ n) (D i)) N).2 (hDc i (hrO hy))⟩) (x := z) (mem_ball_self hr)
    obtain ⟨a, ha⟩ := h1
    exact ⟨a, fun _ => (tendsto_add_atTop_iff_nat (f := fun n => f (φ n) z) N).1 ha⟩
  choose g hg using hpt
  have hgW : ∀ z ∈ O, g z ∈ W := fun z hz => (hKO z hz).1 ((hKc z).isClosed.mem_of_tendsto (hg z hz) (hφ.tendsto_atTop.eventually (hKO z hz).2))
  -- the derivatives near a point
  have key : ∀ z₀ ∈ O, ∃ r, 0 < r ∧ ball z₀ r ⊆ O ∧ ContDiffOn ℝ ∞ g (ball z₀ r) ∧ ∀ i : ℕ, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ i (f (φ n))) (iteratedFDeriv ℝ i g) atTop (ball z₀ r) := fun z₀ hz₀ => by
    obtain ⟨R₀, hR₀, -, hΩ⟩ := exists_frameDomain hW hs.contDiffOn hsq (hgW z₀ hz₀)
    obtain ⟨r₁, B, hr₁, hrO, hev⟩ := hf z₀ hz₀
    have hB0 : 0 ≤ B := by obtain ⟨n, hn⟩ := hev.exists; exact (norm_nonneg _).trans (hn.2 z₀ (mem_ball_self hr₁))
    have hKs : closedBall (g z₀) (R₀ / 2) ⊆ ball (g z₀) R₀ := closedBall_subset_ball (by linarith)
    set r : ℝ := min r₁ (R₀ / (4 * (B + 1))) with hr
    have hr0 : 0 < r := lt_min hr₁ (by positivity)
    have hrB : B * r ≤ R₀ / 4 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hB0).trans ?_
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hsub : ball z₀ r ⊆ ball z₀ r₁ := ball_subset_ball (min_le_left _ _)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hφ.tendsto_atTop.eventually hev).and ((hg z₀ hz₀).eventually (closedBall_mem_nhds _ (show 0 < R₀ / 4 by positivity))))
    have hN' : ∀ n, N ≤ n + N := fun n => Nat.le_add_left _ _
    have hcur : ∀ n, IsLocalCurve Jc (ball z₀ r) (f (φ (n + N))) := fun n => (hN _ (hN' n)).1.1.mono hsub
    have hmap : ∀ n, MapsTo (f (φ (n + N))) (ball z₀ r) (closedBall (g z₀) (R₀ / 2)) := fun n z hz => by
      have h1 := hlip _ _ _ _ (hN _ (hN' n)).1.1 (hN _ (hN' n)).1.2 z (hsub hz) z₀ (hsub (mem_ball_self hr0))
      have h2 := mem_closedBall.1 (hN _ (hN' n)).2
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_closedBall, dist_eq_norm]
      rw [dist_eq_norm] at h2
      have h3 := norm_add_le (f (φ (n + N)) z - f (φ (n + N)) z₀) (f (φ (n + N)) z₀ - g z₀)
      rw [sub_add_sub_cancel] at h3
      have h4 : B * ‖z - z₀‖ ≤ B * r := mul_le_mul_of_nonneg_left hz.le hB0
      linarith
    obtain ⟨M, hM0, hM⟩ := exists_bound_on_compact (isCompact_closedBall (g z₀) (R₀ / 2)) (hΩ.contDiffOn_inverse.continuousOn.mono hKs)
    have hv : ∀ n, ∀ z ∈ ball z₀ r, ‖frameVec Jc (g z₀) (f (φ (n + N))) z‖ ≤ M * B := fun n z hz => by
      refine ((Ring.inverse (frame Jc (g z₀) (f (φ (n + N)) z))).le_of_opNorm_le (hM _ (hmap n hz)) _).trans (mul_le_mul_of_nonneg_left ?_ hM0)
      refine ((fderiv ℝ (f (φ (n + N))) z).le_opNorm 1).trans ?_
      rw [norm_one, mul_one]; exact (hN _ (hN' n)).1.2 z (hsub hz)
    have h5 := smooth_limit (c := z₀) (r := r / 2) (g := fun n => f (φ (n + N))) (g₀ := g) (fun n => (hcur n).smooth.mono (ball_subset_ball (by linarith))) (fun i => by
      obtain ⟨C, -, hC⟩ := exists_curve_iteratedFDeriv_bound_of_le hΩ (isCompact_closedBall _ _) hKs (M * B) i (half_lt_self hr0)
      exact ⟨C, fun n => hC _ z₀ (hcur n) (hmap n) (hv n)⟩) fun z hz => (tendsto_add_atTop_iff_nat (f := fun n => f (φ n) z) N).2
        (hg z (hrO (hsub (ball_subset_ball (by linarith) hz))))
    exact ⟨r / 2, half_pos hr0, (ball_subset_ball (by linarith)).trans (hsub.trans hrO), h5.1, fun i => tendstoUniformlyOn_of_shift N (h5.2 i)⟩
  refine ⟨φ, hφ, g, ⟨fun z hz => ?_, fun z hz => ?_⟩, hgW, fun z hz => ?_⟩
  · obtain ⟨r, hr, -, h1, -⟩ := key z hz
    exact (h1.contDiffAt (ball_mem_nhds z hr)).contDiffWithinAt
  · -- the equation
    obtain ⟨r, hr, -, -, hru⟩ := key z hz
    have h1 := (hru 1).tendsto_at (mem_ball_self hr)
    have h2 : ∀ w : ℂ, Tendsto (fun n => fderiv ℝ (f (φ n)) z w) atTop (𝓝 (fderiv ℝ g z w)) := fun w => by
      have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℂ) E (fun _ => w)).continuous.tendsto _).comp h1
      simpa [Function.comp_def, iteratedFDeriv_one_apply] using this
    have h4 : Tendsto (fun n => Jc (f (φ n) z)) atTop (𝓝 (Jc (g z))) := (hs.continuous.tendsto _).comp (hg z hz)
    refine tendsto_nhds_unique (h2 Complex.I) (((isBoundedBilinearMap_apply.continuous.tendsto _).comp (h4.prodMk_nhds (h2 1))).congr' ?_)
    obtain ⟨r₁, B, hr₁, -, hev⟩ := hf z hz
    filter_upwards [hφ.tendsto_atTop.eventually hev] with n hn
    exact (hn.1.holo z (mem_ball_self hr₁)).symm
  · obtain ⟨r, hr, h0, -, h1⟩ := key z hz
    exact ⟨r, hr, h0, h1⟩

end SFT
