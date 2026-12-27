import SFT.Orbit.CylinderDecayCompare
import SFT.Building.CylRegularRepFlat
import GWMemoir.General.HolomorphicLimits

/-!
# Limits of holomorphic planes near a periodic orbit

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 5.1 and 10.2; Hofer, *Pseudoholomorphic curves in symplectizations with
applications to the Weinstein conjecture in dimension three*, Invent. Math. 114 (1993), §3. The argument is ours.

The target is a neighbourhood of a loop in `ℝ × V`, with a smooth field of endomorphisms which does not depend on the first coordinate; the loop is an orbit of the Reeb vector field.

* **`exists_curve_limit`**: solutions of `f_t = J(f) f_s` on discs whose radii tend to `∞`, with bounded gradient and bounded at every point, have a subsequence which converges with all derivatives, locally uniformly.
* `eq_smul_deriv_of_range`: the derivative of a map with values in an embedded loop is tangent to the loop.
* `TubeLoop`: a neighbourhood of a periodic orbit.
* **`TubeLoop.exists_affine`**: a solution on the plane over the orbit with bounded gradient has an affine first coordinate.
* **`TubeLoop.exists_limit`**: solutions with bounded gradient whose distance to the orbit tends to `0` have a subsequence which converges to such a solution.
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

/-! ## 1. Limits of solutions -/

section Limit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Jc : E → E →L[ℝ] E} {W : Set E}

/-- **Solutions with bounded gradient have a convergent subsequence.** -/
theorem exists_curve_limit (hs : ContDiff ℝ ∞ Jc) (hW : IsOpen W) (hsq : ∀ y ∈ W, ∀ v, Jc y (Jc y v) = -v) {f : ℕ → ℂ → E} {B : ℝ}
    (hf : ∀ R : ℝ, ∀ᶠ n in atTop, IsLocalCurve Jc (ball 0 R) (f n) ∧ ∀ z ∈ ball (0 : ℂ) R, ‖fderiv ℝ (f n) z‖ ≤ B)
    (hK : ∀ z, ∃ K, IsCompact K ∧ K ⊆ W ∧ ∀ᶠ n in atTop, f n z ∈ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℂ → E, IsLocalCurve Jc univ g ∧ (∀ z, g z ∈ W) ∧
      ∀ z, ∃ r, 0 < r ∧ ∀ i : ℕ, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ i (f (φ n))) (iteratedFDeriv ℝ i g) atTop (ball z r) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  choose K hKc hKW hKf using hK
  -- convergence on a countable dense set
  set D := TopologicalSpace.denseSeq ℂ
  have hDd : Dense (range D) := TopologicalSpace.denseRange_denseSeq ℂ
  have hne : ∀ z, (K z).Nonempty := fun z => by obtain ⟨n, hn⟩ := (hKf z).exists; exact ⟨_, hn⟩
  choose k₀ hk₀ using hne
  classical
  obtain ⟨x, -, φ, hφ, hx⟩ := (isCompact_univ_pi fun i => hKc (D i)).tendsto_subseq (x := fun n i => if f n (D i) ∈ K (D i) then f n (D i) else k₀ (D i)) fun n i _ => by
    by_cases h : f n (D i) ∈ K (D i)
    · simp only [h, if_true]
    · simp only [h, if_false]; exact hk₀ _
  have hDc : ∀ i, Tendsto (fun n => f (φ n) (D i)) atTop (𝓝 (x i)) := fun i => by
    refine (tendsto_pi_nhds.1 hx i).congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually (hKf (D i))] with n hn
    simp only [comp_apply, hn, if_true]
  -- pointwise convergence
  have hB0 : 0 ≤ B := by obtain ⟨n, hn⟩ := (hf 1).exists; exact (norm_nonneg _).trans (hn.2 0 (mem_ball_self one_pos))
  have hlip : ∀ (f' : ℂ → E) (R : ℝ), IsLocalCurve Jc (ball 0 R) f' → (∀ z ∈ ball (0 : ℂ) R, ‖fderiv ℝ f' z‖ ≤ B) → ∀ x ∈ ball (0 : ℂ) R, ∀ y ∈ ball (0 : ℂ) R, ‖f' x - f' y‖ ≤ B * ‖x - y‖ :=
    fun f' R h1 h2 => lipschitz_of_fderiv_bound (fun z hz => ((h1.smooth.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt) h2
  have hpt : ∀ z, ∃ a, Tendsto (fun n => f (φ n) z) atTop (𝓝 a) := fun z => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually (hf (‖z‖ + 1)))
    have h1 := exists_tendsto_of_dense (S := ball (0 : ℂ) (‖z‖ + 1)) (D := range D) (hDd.open_subset_closure_inter isOpen_ball) (g := fun n => f (φ (n + N))) (L := B)
      (fun n => hlip _ _ (hN _ (Nat.le_add_left _ _)).1 (hN _ (Nat.le_add_left _ _)).2) (by
        rintro _ ⟨-, i, rfl⟩
        exact ⟨x i, (tendsto_add_atTop_iff_nat (f := fun n => f (φ n) (D i)) N).2 (hDc i)⟩) (x := z) (by rw [mem_ball_zero_iff]; linarith)
    obtain ⟨a, ha⟩ := h1
    exact ⟨a, (tendsto_add_atTop_iff_nat (f := fun n => f (φ n) z) N).1 ha⟩
  choose g hg using hpt
  have hgW : ∀ z, g z ∈ W := fun z => hKW z ((hKc z).isClosed.mem_of_tendsto (hg z) (hφ.tendsto_atTop.eventually (hKf z)))
  -- the derivatives near a point
  have key : ∀ z₀, ∃ r, 0 < r ∧ ContDiffOn ℝ ∞ g (ball z₀ r) ∧ ∀ i : ℕ, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ i (f (φ n))) (iteratedFDeriv ℝ i g) atTop (ball z₀ r) := fun z₀ => by
    obtain ⟨R₀, hR₀, -, hΩ⟩ := exists_frameDomain hW hs.contDiffOn hsq (hgW z₀)
    have hKs : closedBall (g z₀) (R₀ / 2) ⊆ ball (g z₀) R₀ := closedBall_subset_ball (by linarith)
    set r : ℝ := R₀ / (4 * (B + 1)) with hr
    have hr0 : 0 < r := by positivity
    have hrB : B * r ≤ R₀ / 4 := by
      rw [hr, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hsub : ball z₀ r ⊆ ball 0 (‖z₀‖ + r) := fun z hz => by
      rw [mem_ball_zero_iff]; rw [mem_ball, dist_eq_norm] at hz
      have := norm_add_le (z - z₀) z₀
      rw [sub_add_cancel] at this; linarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hφ.tendsto_atTop.eventually (hf (‖z₀‖ + r))).and ((hg z₀).eventually (closedBall_mem_nhds _ (show 0 < R₀ / 4 by positivity))))
    have hN' : ∀ n, N ≤ n + N := fun n => Nat.le_add_left _ _
    have hcur : ∀ n, IsLocalCurve Jc (ball z₀ r) (f (φ (n + N))) := fun n => (hN _ (hN' n)).1.1.mono hsub
    have hmap : ∀ n, MapsTo (f (φ (n + N))) (ball z₀ r) (closedBall (g z₀) (R₀ / 2)) := fun n z hz => by
      have h1 := hlip _ _ (hN _ (hN' n)).1.1 (hN _ (hN' n)).1.2 z (hsub hz) z₀ (hsub (mem_ball_self hr0))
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
      exact ⟨C, fun n => hC _ z₀ (hcur n) (hmap n) (hv n)⟩) fun z _ => (tendsto_add_atTop_iff_nat (f := fun n => f (φ n) z) N).2 (hg z)
    exact ⟨r / 2, half_pos hr0, h5.1, fun i => tendstoUniformlyOn_of_shift N (h5.2 i)⟩
  choose r hr0 hrs hru using key
  refine ⟨φ, hφ, g, ⟨fun z _ => ((hrs z).contDiffAt (ball_mem_nhds z (hr0 z))).contDiffWithinAt, fun z _ => ?_⟩, hgW, fun z => ⟨r z, hr0 z, hru z⟩⟩
  -- the equation
  have h1 := (hru z 1).tendsto_at (mem_ball_self (hr0 z))
  have h2 : ∀ w : ℂ, Tendsto (fun n => fderiv ℝ (f (φ n)) z w) atTop (𝓝 (fderiv ℝ g z w)) := fun w => by
    have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℂ) E (fun _ => w)).continuous.tendsto _).comp h1
    simpa [Function.comp_def, iteratedFDeriv_one_apply] using this
  have h4 : Tendsto (fun n => Jc (f (φ n) z)) atTop (𝓝 (Jc (g z))) := (hs.continuous.tendsto _).comp (hg z)
  refine tendsto_nhds_unique (h2 Complex.I) (((isBoundedBilinearMap_apply.continuous.tendsto _).comp (h4.prodMk_nhds (h2 1))).congr' ?_)
  filter_upwards [hφ.tendsto_atTop.eventually (hf (‖z‖ + 1))] with n hn
  exact (hn.1.holo z (by rw [mem_ball_zero_iff]; linarith)).symm

end Limit

/-! ## 2. Maps with values in a loop -/

section Loop

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : ℝ → V}

/-- Points of an embedded loop which are near in the space are near on the circle. -/
theorem exists_near_of_loop (hg : Continuous g) (hp : ∀ t, g (t + 1) = g t) (hi : ∀ t t', g t = g t' → ∃ n : ℤ, t' = t + n) (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η, 0 < η ∧ ∀ t, ‖g t - g t₀‖ < η → ∃ n : ℤ, |t + n - t₀| < δ := by
  have hpn : ∀ (n : ℤ) t, g (t + n) = g t := fun n t => by
    have := (show Function.Periodic g 1 from hp).int_mul n t
    rwa [mul_one] at this
  set K : Set ℝ := Icc (t₀ - 1 / 2) (t₀ + 1 / 2) ∩ {t | δ ≤ |t - t₀|} with hK
  have hKc : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  have hred : ∀ t : ℝ, ∃ n : ℤ, t + n ∈ Icc (t₀ - 1 / 2) (t₀ + 1 / 2) := fun t => by
    have := abs_le.1 (abs_sub_round (t - t₀))
    exact ⟨-round (t - t₀), by push_cast; linarith, by push_cast; linarith⟩
  rcases K.eq_empty_or_nonempty with h0 | h0
  · refine ⟨1, one_pos, fun t _ => ?_⟩
    obtain ⟨n, hn⟩ := hred t
    refine ⟨n, ?_⟩
    by_contra h
    exact (h0 ▸ (⟨hn, not_lt.1 h⟩ : t + n ∈ K) : t + n ∈ (∅ : Set ℝ))
  · obtain ⟨t₁, ht₁, hmin⟩ := hKc.exists_isMinOn h0 (f := fun t => ‖g t - g t₀‖) (by fun_prop)
    refine ⟨‖g t₁ - g t₀‖, norm_pos_iff.2 fun h => ?_, fun t ht => ?_⟩
    · obtain ⟨n, hn⟩ := hi _ _ (sub_eq_zero.1 h).symm
      have h1 := ht₁.2
      have h2 : |t₁ - t₀| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht₁.1.1], by linarith [ht₁.1.2]⟩
      have h3 : t₁ - t₀ = n := by rw [hn]; ring
      rw [mem_ofPred, h3] at h1
      rw [h3] at h2
      have h4 : n = 0 := by
        have : |(n : ℝ)| < 1 := by linarith
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      rw [h4] at h1; simp at h1; linarith
    · obtain ⟨n, hn⟩ := hred t
      refine ⟨n, ?_⟩
      by_contra h
      have := hmin (show t + n ∈ K from ⟨hn, not_lt.1 h⟩)
      simp only [mem_ofPred, hpn] at this
      linarith

/-- **The derivative of a map with values in an embedded loop is tangent to the loop.** -/
theorem eq_smul_deriv_of_range {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (hg : Continuous g) (hp : ∀ t, g (t + 1) = g t) (hi : ∀ t t', g t = g t' → ∃ n : ℤ, t' = t + n) {t₀ : ℝ} {g' : V}
    (hg' : HasDerivAt g g' t₀) (h0 : g' ≠ 0) {c : X → V} {D : X →L[ℝ] V} {z₀ : X} (hc : HasFDerivAt c D z₀) (hr : ∀ z, ∃ t, c z = g t) (hz : c z₀ = g t₀) (w : X) : ∃ β : ℝ, D w = β • g' := by
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) h0
  set N : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - ℓ.smulRight g' with hN
  have hNg : N g' = 0 := by simp [hN, hℓ]
  have hpn : ∀ (n : ℤ) t, g (t + n) = g t := fun n t => by
    have := (show Function.Periodic g 1 from hp).int_mul n t
    rwa [mul_one] at this
  have key : HasFDerivAt (fun z => N (c z)) (0 : X →L[ℝ] V) z₀ := by
    refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
    -- the map is Lipschitz at the point
    obtain ⟨C, hC⟩ := hc.isBigO_sub.bound
    set C' := |C| + 1 with hC'
    have hC'0 : 0 < C' := by positivity
    set ε' : ℝ := min (1 / (2 * (‖ℓ‖ + 1))) (ε / (2 * (‖N‖ + 1) * (‖ℓ‖ + 1) * C')) with hε'
    have hε'0 : 0 < ε' := lt_min (by positivity) (by positivity)
    have e1 : ‖ℓ‖ * ε' ≤ 1 / 2 := by
      have h1 : ε' * (2 * (‖ℓ‖ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
      nlinarith [norm_nonneg ℓ]
    have e2 : ε' * (2 * (‖N‖ + 1) * (‖ℓ‖ + 1) * C') ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 ((hasDerivAt_iff_isLittleO.1 hg').def hε'0)
    obtain ⟨η, hη, hn⟩ := exists_near_of_loop hg hp hi t₀ hδ
    have h1 : ∀ᶠ z in 𝓝 z₀, ‖c z - g t₀‖ < η := by
      have := hc.continuousAt.tendsto.eventually (ball_mem_nhds _ hη)
      filter_upwards [this] with z hz'
      rw [hz] at hz'; exact mem_ball_iff_norm.1 hz'
    filter_upwards [h1, hC] with z hz1 hz2
    obtain ⟨t, ht⟩ := hr z
    rw [ht] at hz1
    obtain ⟨n, hn1⟩ := hn t hz1
    set s := t + n with hs
    have h2 := hd (y := s) (by rwa [Real.dist_eq])
    have h3 : c z = g s := by rw [ht, hs, hpn]
    rw [Real.norm_eq_abs] at h2
    -- the distance on the circle
    have h4 : |s - t₀| ≤ 2 * ‖ℓ‖ * ‖g s - g t₀‖ := by
      have a1 : ℓ (g s - g t₀ - (s - t₀) • g') = ℓ (g s - g t₀) - (s - t₀) := by rw [map_sub, map_smul, hℓ, smul_eq_mul, mul_one]
      have a2 := ℓ.le_opNorm (g s - g t₀ - (s - t₀) • g')
      have a3 := ℓ.le_opNorm (g s - g t₀)
      rw [a1, Real.norm_eq_abs] at a2
      rw [Real.norm_eq_abs] at a3
      have a4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg ℓ)
      have a5 : ‖ℓ‖ * (ε' * |s - t₀|) ≤ 1 / 2 * |s - t₀| := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right e1 (abs_nonneg _)
      have a6 : |s - t₀| ≤ |ℓ (g s - g t₀)| + |ℓ (g s - g t₀) - (s - t₀)| := by
        have := abs_sub (ℓ (g s - g t₀)) (ℓ (g s - g t₀) - (s - t₀))
        rwa [sub_sub_cancel] at this
      linarith
    have h5 : N (c z) - N (c z₀) - (0 : X →L[ℝ] V) (z - z₀) = N (g s - g t₀ - (s - t₀) • g') := by
      rw [h3, hz, map_sub N, map_sub N, map_smul, hNg, smul_zero, sub_zero, _root_.zero_apply, sub_zero]
    rw [h5]
    rw [h3, hz] at hz2
    calc _ ≤ ‖N‖ * (ε' * |s - t₀|) := (N.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ ≤ ‖N‖ * (ε' * (2 * ‖ℓ‖ * (C' * ‖z - z₀‖))) := by
          have : ‖g s - g t₀‖ ≤ C' * ‖z - z₀‖ := hz2.trans (mul_le_mul_of_nonneg_right (by rw [hC']; linarith [le_abs_self C]) (norm_nonneg _))
          gcongr
          exact h4.trans (mul_le_mul_of_nonneg_left this (by positivity))
      _ = (ε' * (2 * ‖N‖ * ‖ℓ‖ * C')) * ‖z - z₀‖ := by ring
      _ ≤ (ε' * (2 * (‖N‖ + 1) * (‖ℓ‖ + 1) * C')) * ‖z - z₀‖ := by gcongr <;> linarith
      _ ≤ ε * ‖z - z₀‖ := mul_le_mul_of_nonneg_right e2 (norm_nonneg _)
  have h1 := (N.hasFDerivAt.comp z₀ hc).unique key
  have h2 : N (D w) = 0 := congrArg (fun L : X →L[ℝ] V => L w) h1
  refine ⟨ℓ (D w), ?_⟩
  simpa [hN, sub_eq_zero] using h2

end Loop

/-! ## 3. Harmonic functions with bounded gradient -/

/-- **A harmonic function on the plane with bounded gradient has constant gradient.** -/
theorem exists_fderiv_const {a : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hh : ∀ z, fderiv ℝ (fun z => fderiv ℝ a z 1) z 1 + fderiv ℝ (fun z => fderiv ℝ a z Complex.I) z Complex.I = 0) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ a z‖ ≤ B) (z : ℂ) : fderiv ℝ a z = fderiv ℝ a 0 := by
  have hd : ∀ w : ℂ, Differentiable ℝ fun z => fderiv ℝ a z w := fun w => ((ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
  have dd : Differentiable ℝ (fderiv ℝ a) := (ha.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  let F : ℂ → ℂ := fun z => (fderiv ℝ a z 1 : ℂ) - Complex.I * (fderiv ℝ a z Complex.I : ℂ)
  have hF : ∀ z, HasFDerivAt F (Complex.ofRealCLM.comp (fderiv ℝ (fun z => fderiv ℝ a z 1) z) - Complex.I • Complex.ofRealCLM.comp (fderiv ℝ (fun z => fderiv ℝ a z Complex.I) z)) z := fun z =>
    (Complex.ofRealCLM.hasFDerivAt.comp z (hd 1 z).hasFDerivAt).sub ((Complex.ofRealCLM.hasFDerivAt.comp z (hd Complex.I z).hasFDerivAt).const_mul Complex.I)
  have hsym : ∀ z, fderiv ℝ (fun z => fderiv ℝ a z 1) z Complex.I = fderiv ℝ (fun z => fderiv ℝ a z Complex.I) z 1 := fun z => by
    have h3 : ∀ w : ℂ, HasFDerivAt (fun p => fderiv ℝ a p w) ((fderiv ℝ (fderiv ℝ a) z).flip w) z := fun w => by
      simpa using (dd z).hasFDerivAt.clm_apply (hasFDerivAt_const w z)
    rw [(h3 _).fderiv, (h3 _).fderiv]
    exact (ha.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)).eq _ _
  have hol : Differentiable ℂ F := fun z => by
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨(hF z).differentiableAt, ?_⟩
    rw [(hF z).fderiv]
    have h1 := hh z
    have h2 := hsym z
    simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    rw [h2, eq_neg_of_add_eq_zero_right h1]
    push_cast
    linear_combination ((fderiv ℝ (fun z => fderiv ℝ a z Complex.I) z 1 : ℝ) : ℂ) * Complex.I_mul_I
  have hbd : Bornology.IsBounded (range F) := isBounded_iff_forall_norm_le.2 ⟨B + B, by
    rintro _ ⟨z, rfl⟩
    have b1 : ∀ w : ℂ, ‖w‖ = 1 → |fderiv ℝ a z w| ≤ B := fun w hw => by
      have := (fderiv ℝ a z).le_opNorm w
      rw [hw, mul_one] at this; exact this.trans (hB z)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real]; exact b1 1 norm_one
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; exact b1 _ Complex.norm_I⟩
  have hc : F z = F 0 := hol.apply_eq_apply_of_bounded hbd z 0
  have c1 : fderiv ℝ a z 1 = fderiv ℝ a 0 1 := by simpa [F] using congrArg Complex.re hc
  have c2 : fderiv ℝ a z Complex.I = fderiv ℝ a 0 Complex.I := by simpa [F] using congrArg Complex.im hc
  ext w
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    conv_lhs => rw [← Complex.re_add_im w]
    simp
  rw [hw, map_add, map_add, map_smul, map_smul, map_smul, map_smul, c1, c2]

/-! ## 4. The neighbourhood of a periodic orbit -/

/-- **A neighbourhood of a periodic orbit in `ℝ × V`**: `J` depends on the second coordinate only, `J² = -1` near the loop `g`, and `J ∂_a` is the Reeb vector field along the loop, `g' = τ J ∂_a`. -/
structure TubeLoop (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- the endomorphisms -/
  J : V → ℝ × V →L[ℝ] ℝ × V
  /-- the loop -/
  g : ℝ → V
  /-- the period of the loop -/
  τ : ℝ
  /-- the radius of the neighbourhood -/
  r : ℝ
  smooth_J : ContDiff ℝ ∞ J
  smooth_g : ContDiff ℝ ∞ g
  per : ∀ t, g (t + 1) = g t
  inj : ∀ t t', g t = g t' → ∃ n : ℤ, t' = t + n
  τ_pos : 0 < τ
  r_pos : 0 < r
  hol : ∀ t, J (g t) (1, 0) = (0, τ⁻¹ • deriv g t)
  sq : ∀ x t, ‖x - g t‖ < r → ∀ v, J x (J x v) = -v

namespace TubeLoop

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (Γ : TubeLoop V)

/-- The endomorphisms on `ℝ × V`. -/
def Jc (x : ℝ × V) : ℝ × V →L[ℝ] ℝ × V := Γ.J x.2

/-- The neighbourhood of `ℝ × g`. -/
def nb : Set (ℝ × V) := {x | ∃ t, ‖x.2 - Γ.g t‖ < Γ.r}

/-- The vector field `J ∂_a`. -/
def ρ (x : V) : V := (Γ.J x (1, 0)).2

theorem contDiff_Jc : ContDiff ℝ ∞ Γ.Jc := Γ.smooth_J.comp contDiff_snd

theorem contDiff_ρ : ContDiff ℝ ∞ Γ.ρ := contDiff_snd.comp (Γ.smooth_J.clm_apply contDiff_const)

theorem isOpen_nb : IsOpen Γ.nb := by
  have : Γ.nb = ⋃ t, {x : ℝ × V | ‖x.2 - Γ.g t‖ < Γ.r} := by ext x; simp [nb]
  rw [this]; exact isOpen_iUnion fun t => isOpen_lt (by fun_prop) continuous_const

theorem deriv_ne (t : ℝ) : deriv Γ.g t ≠ 0 := fun h => by
  have h1 := Γ.sq (Γ.g t) t (by rw [sub_self, norm_zero]; exact Γ.r_pos) (1, 0)
  rw [Γ.hol, h, smul_zero] at h1
  have h2 : Γ.J (Γ.g t) ((0 : ℝ), (0 : V)) = 0 := map_zero _
  rw [h2] at h1
  simpa using congrArg Prod.fst h1

theorem ρ_ne (t : ℝ) : Γ.ρ (Γ.g t) ≠ 0 := by
  rw [ρ, Γ.hol]; exact smul_ne_zero (inv_ne_zero Γ.τ_pos.ne') (Γ.deriv_ne t)

theorem J_deriv (t β : ℝ) : Γ.J (Γ.g t) (0, β • deriv Γ.g t) = (-(β * Γ.τ), 0) := by
  have h1 := Γ.sq (Γ.g t) t (by rw [sub_self, norm_zero]; exact Γ.r_pos) (1, 0)
  rw [Γ.hol] at h1
  have h2 : ((0 : ℝ), β • deriv Γ.g t) = (β * Γ.τ) • ((0 : ℝ), Γ.τ⁻¹ • deriv Γ.g t) := by
    rw [Prod.smul_mk, smul_zero, smul_smul, mul_assoc, mul_inv_cancel₀ Γ.τ_pos.ne', mul_one]
  rw [h2, map_smul, h1]
  ext <;> simp

variable {Γ} {f : ℂ → ℝ × V}

/-- **A solution over the orbit is tangent to the Reeb vector field.** -/
theorem flow (hf : IsLocalCurve Γ.Jc univ f) (hr : ∀ z, ∃ t, (f z).2 = Γ.g t) (z : ℂ) :
    fderiv ℝ (fun z => (f z).2) z 1 = -(fderiv ℝ (fun z => (f z).1) z Complex.I) • Γ.ρ (f z).2 ∧ fderiv ℝ (fun z => (f z).2) z Complex.I = fderiv ℝ (fun z => (f z).1) z 1 • Γ.ρ (f z).2 := by
  have hd : HasFDerivAt f (fderiv ℝ f z) z := ((hf.smooth.contDiffAt univ_mem).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun z => (f z).1) ((ContinuousLinearMap.fst ℝ ℝ V).comp (fderiv ℝ f z)) z := hasFDerivAt_fst.comp z hd
  have h2 : HasFDerivAt (fun z => (f z).2) ((ContinuousLinearMap.snd ℝ ℝ V).comp (fderiv ℝ f z)) z := hasFDerivAt_snd.comp z hd
  obtain ⟨t, ht⟩ := hr z
  obtain ⟨β, hβ⟩ := eq_smul_deriv_of_range Γ.smooth_g.continuous Γ.per Γ.inj ((Γ.smooth_g.differentiable (by simp) t).hasDerivAt) (Γ.deriv_ne t) h2 hr ht 1
  have h3 := hf.holo z (mem_univ z)
  rw [h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hβ ⊢
  set α : ℝ := (fderiv ℝ f z 1).1 with hα
  have h4 : fderiv ℝ f z 1 = α • ((1 : ℝ), (0 : V)) + (0, β • deriv Γ.g t) := by
    refine Prod.ext ?_ ?_
    · simp [hα]
    · simp [hβ]
  have h5 : fderiv ℝ f z Complex.I = (-(β * Γ.τ), α • (Γ.τ⁻¹ • deriv Γ.g t)) := by
    rw [h3, Jc, ht, h4, map_add, map_smul, Γ.hol, Γ.J_deriv]
    ext <;> simp
  rw [h5, hβ, ht, ρ, Γ.hol]
  refine ⟨?_, rfl⟩
  simp only
  rw [neg_neg, smul_smul, mul_assoc, mul_inv_cancel₀ Γ.τ_pos.ne', mul_one]

/-- **A solution on the plane over the orbit with bounded gradient has an affine first coordinate.** -/
theorem exists_affine (hf : IsLocalCurve Γ.Jc univ f) (hr : ∀ z, ∃ t, (f z).2 = Γ.g t) {B : ℝ} (hB : ∀ z, ‖fderiv ℝ f z‖ ≤ B) (z : ℂ) :
    fderiv ℝ (fun z => (f z).1) z = fderiv ℝ (fun z => (f z).1) 0 := by
  have hs : ContDiff ℝ ∞ f := contDiffOn_univ.1 hf.smooth
  have ha : ContDiff ℝ ∞ fun z => (f z).1 := contDiff_fst.comp hs
  have hv : ContDiff ℝ ∞ fun z => (f z).2 := contDiff_snd.comp hs
  refine exists_fderiv_const ha (fun z => ?_) (B := B) (fun z => ?_) z
  · let L : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm
    have hL1 : L (1, 0) = 1 := rfl
    have hL2 : L (0, 1) = Complex.I := rfl
    have c1 : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (h : ℂ → X), Differentiable ℝ h → ∀ p w, fderiv ℝ (fun p => h (L p)) p w = fderiv ℝ h (L p) (L w) := fun h hh p w => by
      have := ((hh (L p)).hasFDerivAt.comp p L.hasFDerivAt).fderiv
      exact congrArg (fun K : ℝ × ℝ →L[ℝ] _ => K w) this
    have d1 := ha.differentiable (by simp)
    have d2 := hv.differentiable (by simp)
    have hd : ∀ w : ℂ, Differentiable ℝ fun z => fderiv ℝ (fun z => (f z).1) z w := fun w => ((ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
    have h1 := harmonic_of_flow (a := fun p => (f (L p)).1) (v := fun p => (f (L p)).2) (ρ := Γ.ρ) (ha.comp L.contDiff) (hv.comp L.contDiff) Γ.contDiff_ρ
      (fun p => by rw [c1 _ d1, c1 _ d2, hL1, hL2]; exact (flow hf hr _).1) (fun p => by rw [c1 _ d1, c1 _ d2, hL1, hL2]; exact (flow hf hr _).2)
      (fun p => by obtain ⟨t, ht⟩ := hr (L p); rw [ht]; exact Γ.ρ_ne t) (z.re, z.im)
    have hLz : L (z.re, z.im) = z := rfl
    have e1 : ∀ w : ℝ × ℝ, (fun p => fderiv ℝ (fun p => (f (L p)).1) p w) = fun p => (fun z => fderiv ℝ (fun z => (f z).1) z (L w)) (L p) := fun w => funext fun p => c1 _ d1 p w
    rw [e1, e1, c1 _ (hd _), c1 _ (hd _), hL1, hL2, hLz] at h1
    exact h1
  · have hd : HasFDerivAt f (fderiv ℝ f z) z := (hs.differentiable (by simp) z).hasFDerivAt
    have h1 : HasFDerivAt (fun z => (f z).1) ((ContinuousLinearMap.fst ℝ ℝ V).comp (fderiv ℝ f z)) z := hasFDerivAt_fst.comp z hd
    rw [h1.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hB z)) fun w => ?_
    exact (norm_fst_le (fderiv ℝ f z w)).trans ((fderiv ℝ f z).le_of_opNorm_le (hB z) w)

/-- **Solutions near the orbit with bounded gradient converge to solutions over the orbit**, for a subsequence. -/
theorem exists_limit {f : ℕ → ℂ → ℝ × V} {B M : ℝ} (hf : ∀ R : ℝ, ∀ᶠ n in atTop, IsLocalCurve Γ.Jc (ball 0 R) (f n) ∧ ∀ z ∈ ball (0 : ℂ) R, ‖fderiv ℝ (f n) z‖ ≤ B)
    (h0 : ∀ᶠ n in atTop, |(f n 0).1| ≤ M) (hd : ∀ z, ∀ ε > 0, ∀ᶠ n in atTop, ∃ t, ‖(f n z).2 - Γ.g t‖ ≤ ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ℂ → ℝ × V, IsLocalCurve Γ.Jc univ F ∧ (∀ z, ∃ t, (F z).2 = Γ.g t) ∧ (∀ z, ‖fderiv ℝ F z‖ ≤ B) ∧
      ∀ z, ∃ r, 0 < r ∧ ∀ i : ℕ, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ i (f (φ n))) (iteratedFDeriv ℝ i F) atTop (ball z r) := by
  set S : Set V := Γ.g '' Icc 0 1 with hS
  have hSc : IsCompact S := isCompact_Icc.image Γ.smooth_g.continuous
  have hgS : ∀ t, Γ.g t ∈ S := fun t => by
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    have := (show Function.Periodic Γ.g 1 from Γ.per).sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one] at this
  obtain ⟨φ, hφ, F, h1, -, h3⟩ := exists_curve_limit (W := Γ.nb) (B := B) Γ.contDiff_Jc Γ.isOpen_nb (fun y hy v => by obtain ⟨t, ht⟩ := hy; exact Γ.sq _ t ht v) hf fun z => by
    refine ⟨closedBall 0 (M + B * ‖z‖) ×ˢ cthickening (Γ.r / 2) S, (isCompact_closedBall _ _).prod hSc.cthickening, ?_, ?_⟩
    · rintro x ⟨-, hx⟩
      obtain ⟨_, ⟨t, -, rfl⟩, hy⟩ := mem_thickening_iff.1 (cthickening_subset_thickening' Γ.r_pos (half_lt_self Γ.r_pos) _ hx)
      exact ⟨t, by rwa [← dist_eq_norm]⟩
    · filter_upwards [hf (‖z‖ + 1), h0, hd z (Γ.r / 2) (half_pos Γ.r_pos)] with n a1 a2 a3
      refine ⟨?_, ?_⟩
      · have a4 := lipschitz_of_fderiv_bound (fun z hz => ((a1.1.smooth.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt) a1.2 z (by rw [mem_ball_zero_iff]; linarith) 0
          (mem_ball_self (by positivity))
        rw [sub_zero] at a4
        have a5 := (norm_fst_le (f n z - f n 0)).trans a4
        rw [mem_closedBall_zero_iff]
        have a6 := norm_add_le ((f n z).1 - (f n 0).1) (f n 0).1
        rw [sub_add_cancel] at a6
        have a7 : ‖(f n 0).1‖ ≤ M := a2
        have a8 : ‖(f n z).1 - (f n 0).1‖ ≤ B * ‖z‖ := a5
        linarith
      · obtain ⟨t, ht⟩ := a3
        exact mem_cthickening_of_dist_le _ (Γ.g t) _ _ (hgS t) (by rwa [dist_eq_norm])
  have h0' : ∀ z, Tendsto (fun n => f (φ n) z) atTop (𝓝 (F z)) := fun z => by
    obtain ⟨r, hr, h4⟩ := h3 z
    have h5 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℂ) (ℝ × V) 0).continuous.tendsto _).comp ((h4 0).tendsto_at (mem_ball_self hr))
    simpa [Function.comp_def] using h5
  refine ⟨φ, hφ, F, h1, fun z => ?_, fun z => ?_, h3⟩
  · have h5 : (F z).2 ∈ closure S := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have a1 := ((continuous_snd.tendsto _).comp (h0' z)).eventually (ball_mem_nhds _ (half_pos hε))
      obtain ⟨n, hn1, t, hn2⟩ := (a1.and (hφ.tendsto_atTop.eventually (hd z (ε / 2) (half_pos hε)))).exists
      refine ⟨Γ.g t, hgS t, ?_⟩
      rw [← dist_eq_norm] at hn2
      rw [dist_comm] at hn1
      exact (dist_triangle _ _ _).trans_lt (by simp only [comp_apply] at hn1; linarith)
    rw [hSc.isClosed.closure_eq] at h5
    obtain ⟨t, -, ht⟩ := h5
    exact ⟨t, ht.symm⟩
  · obtain ⟨r, hr, h4⟩ := h3 z
    have h5 := ((h4 1).tendsto_at (mem_ball_self hr)).norm
    rw [norm_iteratedFDeriv_one] at h5
    refine le_of_tendsto h5 ?_
    filter_upwards [hφ.tendsto_atTop.eventually (hf (‖z‖ + 1))] with n hn
    rw [norm_iteratedFDeriv_one]
    exact hn.2 z (by rw [mem_ball_zero_iff]; linarith)

end TubeLoop

end SFT
