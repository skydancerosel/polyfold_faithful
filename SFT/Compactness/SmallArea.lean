import SFT.Compactness.PlaneLimit
import SFT.Compactness.ZeroArea
import SFT.Compactness.AreaMeasure

/-!
# Small area gives a bound for the gradient

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Lemma 5.11 (the first half). The argument is ours.

* **`exists_gradient_bound_of_area`**: there are `ħ > 0` and `C`, which depend on `J` and `Λ` only, such that a `J̃`-holomorphic map on the open disc `𝔻` with `λ`-energy at most `Λ` and with `ω`-area less than `ħ` on `D(1/2)` has `|dF(0)| ≤ C`.
* `exists_gradient_bound_near_of_area`: the same bound at all points of `D(1/4)`.

Otherwise there are maps with areas tending to zero and `|dF_n(0)| → ∞`. In the scale of the gradient at a point of concentration they have a limit on `ℂ` with `|dF| ≤ 2` and `|dF(0)| = 1`, without area and with finite `λ`-energy; such a limit is constant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit

noncomputable section

namespace SFT

/-! ## 1. Integrals -/

/-- The area integral under `z ↦ x + t z`. -/
theorem lintegral_rescale_le {S S' : Set ℂ} (hS : MeasurableSet S) {x : ℂ} {t : ℝ} (ht : t ≠ 0) (hm : MapsTo (fun z : ℂ => x + t • z) S S') (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in S, ENNReal.ofReal (t ^ 2) * g (x + t • z) ≤ ∫⁻ w in S', g w := by
  have h1 : ∀ z ∈ S, HasFDerivWithinAt (fun z : ℂ => x + t • z) (t • ContinuousLinearMap.id ℝ ℂ) S z := fun z _ => (((hasFDerivAt_id z).const_smul t).const_add x).hasFDerivWithinAt
  have h2 : InjOn (fun z : ℂ => x + t • z) S := fun z _ w _ h => smul_right_injective ℂ ht (add_left_cancel h)
  have h3 : (t • ContinuousLinearMap.id ℝ ℂ).det = t ^ 2 := by
    change LinearMap.det (t • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex, mul_one]
  have h4 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS h1 h2 g
  simp only [h3, abs_of_nonneg (sq_nonneg t)] at h4
  rw [← h4]
  exact lintegral_mono_set hm.image_subset

/-- **Fatou's lemma** for functions which are continuous for large `n`. -/
theorem lintegral_ofReal_le_of_tendsto {S : Set ℂ} (hS : MeasurableSet S) {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ} {c : ℕ → ℝ≥0∞} {C : ℝ≥0∞} (hc : Tendsto c atTop (𝓝 C))
    (h : ∀ᶠ n in atTop, ContinuousOn (f n) S ∧ ∫⁻ z in S, ENNReal.ofReal (f n z) ≤ c n) (hl : ∀ z ∈ S, Tendsto (fun n => f n z) atTop (𝓝 (g z))) : ∫⁻ z in S, ENNReal.ofReal (g z) ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hN' : ∀ n, N ≤ n + N := fun n => Nat.le_add_left _ _
  have h1 : ∫⁻ z in S, ENNReal.ofReal (g z) = ∫⁻ z in S, liminf (fun n => ENNReal.ofReal (f (n + N) z)) atTop := setLIntegral_congr_fun hS fun z hz =>
    (((ENNReal.continuous_ofReal.tendsto _).comp (hl z hz)).comp (tendsto_add_atTop_nat N)).liminf_eq.symm
  rw [h1]
  refine (lintegral_liminf_le' fun n => ((hN _ (hN' n)).1.aemeasurable hS).ennreal_ofReal).trans ?_
  rw [← (hc.comp (tendsto_add_atTop_nat N)).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => (hN _ (hN' n)).2)

/-- A bound on all discs is a bound on the plane. -/
theorem lintegral_le_of_ball {f : ℂ → ℝ≥0∞} {C : ℝ≥0∞} (h : ∀ R : ℝ, ∫⁻ z in ball (0 : ℂ) R, f z ≤ C) : ∫⁻ z, f z ≤ C := by
  have h1 := setLIntegral_iUnion_of_directed (μ := (volume : Measure ℂ)) f (s := fun n : ℕ => ball (0 : ℂ) n) (directed_of_isDirected_le fun m n hmn => ball_subset_ball (by exact_mod_cast hmn))
  rw [iUnion_ball_nat, setLIntegral_univ] at h1
  rw [h1]
  exact iSup_le fun n => h n

/-! ## 2. The densities in other coordinates -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]
  [FiniteDimensional ℝ E] [T2Space Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {O : Set ℂ} {a : ℂ → ℝ} {u : ℂ → Q}

theorem omDens_affine {x : ℂ} {t : ℝ} {w : ℂ} (hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (x + t • w)) : omDens H (fun w => u (x + t • w)) w = t ^ 2 * omDens H u (x + t • w) := by
  have h2 : HasFDerivAt (fun w : ℂ => x + t • w) (t • ContinuousLinearMap.id ℝ ℂ) w := ((hasFDerivAt_id w).const_smul t).const_add x
  have h3 : dQ E (fun w => u (x + t • w)) w = (dQ E u (x + t • w)).comp (t • ContinuousLinearMap.id ℝ ℂ) := (hu.hasMFDerivAt.comp w h2.hasMFDerivAt).mfderiv
  have h4 : ∀ v : ℂ, dQ E (fun w => u (x + t • w)) w v = t • dQ E u (x + t • w) v := fun v => by
    rw [h3, ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul]
  rw [omDens, omDens, h4, h4, ← twoL_apply, ← twoL_apply, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem gradDens_affine (φ : ℝ → ℝ) {x : ℂ} {t c : ℝ} {w : ℂ} (ha : DifferentiableAt ℝ a (x + t • w)) : gradDens φ (fun w => a (x + t • w) - c) w = t ^ 2 * gradDens (fun s => φ (s - c)) a (x + t • w) := by
  have h1 : fderiv ℝ (fun w => a (x + t • w) - c) w = t • fderiv ℝ a (x + t • w) := ((fderiv_rescale ha).sub_const c).fderiv
  simp only [gradDens, h1, _root_.smul_apply, smul_eq_mul]
  ring

/-- Translates of densities. -/
theorem IsEnergyDensity.shift {φ : ℝ → ℝ} (h : IsEnergyDensity φ) (c : ℝ) : IsEnergyDensity fun s => φ (s - c) where
  smooth := h.smooth.comp (contDiff_id.sub contDiff_const)
  compact := h.compact.comp_homeomorph (Homeomorph.subRight c)
  nonneg := fun s => h.nonneg _
  integral := (integral_sub_right_eq_self φ c).trans h.integral

section Amb

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Φ : Q → V} (hΦ : IsProperEmbedding E Φ)
include hΦ

namespace IsPlaneCurve

theorem contDiffOn_ambC (h : IsPlaneCurve J O a u) : ContDiffOn ℝ ∞ (ambC Φ a u) O := h.smooth_a.prodMk (hΦ.contMDiff.comp_contMDiffOn h.smooth_u).contDiffOn

theorem differentiableAt_ambC (h : IsPlaneCurve J O a u) (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) : DifferentiableAt ℝ (ambC Φ a u) z := ((h.contDiffOn_ambC hΦ).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)

theorem fderiv_fst (h : IsPlaneCurve J O a u) (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) (v : ℂ) : fderiv ℝ a z v = (fderiv ℝ (ambC Φ a u) z v).1 := by
  have h1 : HasFDerivAt a ((ContinuousLinearMap.fst ℝ ℝ V) ∘L fderiv ℝ (ambC Φ a u) z) z := (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.comp z (h.differentiableAt_ambC hΦ hO hz).hasFDerivAt
  rw [h1.fderiv]; rfl

theorem norm_fderiv_le (h : IsPlaneCurve J O a u) (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) : ‖fderiv ℝ a z‖ ≤ ‖fderiv ℝ (ambC Φ a u) z‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
    rw [h.fderiv_fst hΦ hO hz]
    exact (norm_fst_le _).trans (ContinuousLinearMap.le_opNorm _ _)

theorem fderiv_ambC_affine (h : IsPlaneCurve J O a u) (hO : IsOpen O) {x : ℂ} {t c : ℝ} {w : ℂ} (hw : x + t • w ∈ O) :
    fderiv ℝ (ambC Φ (fun w => a (x + t • w) - c) fun w => u (x + t • w)) w = t • fderiv ℝ (ambC Φ a u) (x + t • w) := by
  have h1 : (ambC Φ (fun w => a (x + t • w) - c) fun w => u (x + t • w)) = fun w => ambC Φ a u (x + t • w) - (c, 0) := funext fun w => Prod.ext rfl (sub_zero _).symm
  rw [h1]
  exact ((fderiv_rescale (h.differentiableAt_ambC hΦ hO hw)).sub_const _).fderiv

end IsPlaneCurve

end Amb

theorem IsPlaneCurve.continuousOn_gradDens (h : IsPlaneCurve J O a u) (hO : IsOpen O) {φ : ℝ → ℝ} (hφ : Continuous φ) : ContinuousOn (gradDens φ a) O := by
  have h2 : ∀ v, ContinuousOn (fun z => fderiv ℝ a z v) O := fun v => (h.smooth_a.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  exact (hφ.comp_continuousOn h.smooth_a.continuousOn).mul (((h2 1).pow 2).add ((h2 Complex.I).pow 2))

/-! ## 3. The bound -/

variable [CompactSpace Q] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Φ : Q → V}

/-- **Small area gives a bound for the gradient.** -/
theorem exists_gradient_bound_of_area (J : H.CompatibleJ) (hΦ : IsProperEmbedding E Φ) (Λ : ℝ) : ∃ ħ : ℝ, 0 < ħ ∧ ∃ C : ℝ, ∀ (a : ℂ → ℝ) (u : ℂ → Q), IsPlaneCurve J (ball 0 1) a u →
    (∀ φ, IsEnergyDensity φ → ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (gradDens φ a z) ≤ ENNReal.ofReal Λ) → ∫⁻ z in ball (0 : ℂ) (1 / 2), ENNReal.ofReal (omDens H u z) < ENNReal.ofReal ħ →
    ‖fderiv ℝ (ambC Φ a u) 0‖ ≤ C := by
  by_contra hcon
  push Not at hcon
  choose a u hu hE hA hC using fun m : ℕ => hcon (1 / ((m : ℝ) + 1)) (by positivity) m
  -- the points of concentration
  have hball : closedBall (0 : ℂ) (1 / 4) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hconc : ∀ m, ∃ x d, closedBall x d ⊆ closedBall (0 : ℂ) (1 / 4) ∧ 0 ≤ d ∧ 1 / 4 * ‖fderiv ℝ (ambC Φ (a m) (u m)) 0‖ ≤ 2 * d * ‖fderiv ℝ (ambC Φ (a m) (u m)) x‖ ∧
      ∀ z ∈ closedBall x d, ‖fderiv ℝ (ambC Φ (a m) (u m)) z‖ ≤ 2 * ‖fderiv ℝ (ambC Φ (a m) (u m)) x‖ := fun m => by
    obtain ⟨x, d, -, h3, -, h5, h6, h7⟩ := exists_concentration_point (c := 0) (s := 1 / 4) (by norm_num) (f := fun z => ‖fderiv ℝ (ambC Φ (a m) (u m)) z‖)
      (((((hu m).contDiffOn_ambC hΦ).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono hball).norm) fun _ => norm_nonneg _
    exact ⟨x, d, h5, h3, h6, h7⟩
  choose x d hxd hd0 hxC hx2 using hconc
  set M : ℕ → ℝ := fun m => ‖fderiv ℝ (ambC Φ (a m) (u m)) (x m)‖ with hM
  have hdM : ∀ m : ℕ, (m : ℝ) / 8 < d m * M m := fun m => by
    have h2 := hxC m
    have h3 := hC m
    have h4 : 2 * d m * ‖fderiv ℝ (ambC Φ (a m) (u m)) (x m)‖ = 2 * (d m * M m) := by rw [hM]; ring
    rw [h4] at h2; linarith
  have hM0 : ∀ m, 0 < M m := fun m => by
    refine lt_of_le_of_ne (norm_nonneg _) fun h2 => ?_
    have h3 := hdM m
    rw [← h2, mul_zero] at h3
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  -- the maps in the new coordinates
  set a₁ : ℕ → ℂ → ℝ := fun m z => a m (x m + (M m)⁻¹ • z) - a m (x m) with ha₁
  set u₁ : ℕ → ℂ → Q := fun m z => u m (x m + (M m)⁻¹ • z) with hu₁
  have hin : ∀ R : ℝ, ∀ᶠ m : ℕ in atTop, ∀ z ∈ ball (0 : ℂ) R, x m + (M m)⁻¹ • z ∈ closedBall (x m) (d m) := fun R => by
    obtain ⟨m₁, hm₁⟩ := exists_nat_ge (8 * R)
    filter_upwards [eventually_ge_atTop m₁] with m a2 z hz
    rw [mem_ball_zero_iff] at hz
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg (hM0 m).le, inv_mul_le_iff₀ (hM0 m)]
    have a3 : (m₁ : ℝ) ≤ m := by exact_mod_cast a2
    linarith [hdM m]
  have hin1 : ∀ m, closedBall (x m) (d m) ⊆ ball 0 1 := fun m => (hxd m).trans hball
  have hin2 : ∀ m, closedBall (x m) (d m) ⊆ ball 0 (1 / 2) := fun m => (hxd m).trans (closedBall_subset_ball (by norm_num))
  have hcur : ∀ R : ℝ, ∀ᶠ m in atTop, IsPlaneCurve J (ball 0 R) (a₁ m) (u₁ m) ∧ ∀ w ∈ ball (0 : ℂ) R, ‖fderiv ℝ (ambC Φ (a₁ m) (u₁ m)) w‖ ≤ 2 := fun R => by
    filter_upwards [hin R] with m hm
    refine ⟨(hu m).affine isOpen_ball (fun w hw => hin1 m (hm w hw)) _, fun w hw => ?_⟩
    rw [(hu m).fderiv_ambC_affine hΦ isOpen_ball (hin1 m (hm w hw)), norm_smul, norm_inv, Real.norm_of_nonneg (hM0 m).le, inv_mul_le_iff₀ (hM0 m), mul_comm]
    exact hx2 m _ (hm w hw)
  have hone : ∀ m, ‖fderiv ℝ (ambC Φ (a₁ m) (u₁ m)) 0‖ = 1 := fun m => by
    have h1 : x m + (M m)⁻¹ • (0 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [smul_zero, add_zero]; exact hin1 m (mem_closedBall_self (hd0 m))
    rw [(hu m).fderiv_ambC_affine hΦ isOpen_ball h1, norm_smul, norm_inv, Real.norm_of_nonneg (hM0 m).le, smul_zero, add_zero]
    exact inv_mul_cancel₀ (hM0 m).ne'
  -- area and energy
  have hsq : ∀ m, 0 ≤ (M m)⁻¹ ^ 2 := fun m => sq_nonneg _
  have harea : ∀ R : ℝ, ∀ᶠ m : ℕ in atTop, ∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (omDens H (u₁ m) z) ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) := fun R => by
    filter_upwards [hin R] with m hm
    refine le_trans (le_of_eq ?_) ((lintegral_rescale_le (S := ball 0 R) measurableSet_ball (inv_ne_zero (hM0 m).ne') (fun w hw => hin2 m (hm w hw)) fun z => ENNReal.ofReal (omDens H (u m) z)).trans (hA m).le)
    refine setLIntegral_congr_fun measurableSet_ball fun w hw => ?_
    simp only [hu₁]
    rw [omDens_affine (((hu m).smooth_u.contMDiffAt (isOpen_ball.mem_nhds (hin1 m (hm w hw)))).mdifferentiableAt (by simp)), ENNReal.ofReal_mul (hsq m)]
  have henergy : ∀ φ, IsEnergyDensity φ → ∀ R : ℝ, ∀ᶠ m : ℕ in atTop, ∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (gradDens φ (a₁ m) z) ≤ ENNReal.ofReal Λ := fun φ hφ R => by
    filter_upwards [hin R] with m hm
    refine le_trans (le_of_eq ?_) ((lintegral_rescale_le (S := ball 0 R) measurableSet_ball (inv_ne_zero (hM0 m).ne') (fun w hw => hin1 m (hm w hw)) fun z => ENNReal.ofReal (gradDens (fun s => φ (s - a m (x m))) (a m) z)).trans (hE m _ (hφ.shift _)))
    refine setLIntegral_congr_fun measurableSet_ball fun w hw => ?_
    simp only [ha₁]
    rw [gradDens_affine φ (((hu m).smooth_a.contDiffAt (isOpen_ball.mem_nhds (hin1 m (hm w hw)))).differentiableAt (by simp)), ENNReal.ofReal_mul (hsq m)]
  -- the limit
  have hballR : ∀ z : ℂ, ball z 1 ⊆ ball 0 (‖z‖ + 1) := fun z w hw => by
    rw [mem_ball_iff_norm] at hw
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' w z]
  obtain ⟨κ, hκ, a', u', h', -, hl⟩ := exists_planeCurve_limit J hΦ isOpen_univ isPreconnected_univ (mem_univ 0) (a := a₁) (u := u₁) fun z _ =>
    ⟨1, 2, one_pos, subset_univ _, (hcur (‖z‖ + 1)).mono fun m hm => ⟨hm.1.mono (hballR z), fun w hw => hm.2 w (hballR z hw)⟩⟩
  have hz0 : ∀ m, a₁ m 0 = 0 := fun m => by simp [ha₁]
  simp only [hz0, sub_zero] at hl
  have hκt := hκ.tendsto_atTop
  have hlim := fun z => tendsto_omDens_of_limit (H := H) hΦ isOpen_univ (a := fun m => a₁ (κ m)) (u := fun m => u₁ (κ m)) h'
    (fun z _ => (hκt.eventually (hcur (‖z‖ + 1))).mono fun m hm => ⟨1, one_pos, hm.1.mono (hballR z)⟩) hl (mem_univ z)
  have hD0 : ‖fderiv ℝ (ambC Φ a' u') 0‖ = 1 := tendsto_nhds_unique (hlim 0).1.norm (tendsto_const_nhds.congr fun m => (hone (κ m)).symm)
  have hD2 : ∀ z, ‖fderiv ℝ a' z‖ ≤ 2 := fun z => by
    refine (h'.norm_fderiv_le hΦ isOpen_univ (mem_univ z)).trans (le_of_tendsto (hlim z).1.norm ?_)
    exact (hκt.eventually (hcur (‖z‖ + 1))).mono fun m hm => hm.2 z (hballR z (mem_ball_self one_pos))
  -- the limit has no area
  have hom : ∀ z, omDens H u' z = 0 := by
    have h1 : ∫⁻ z, ENNReal.ofReal (omDens H u' z) ≤ 0 := lintegral_le_of_ball fun R => by
      have h2 : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / (((κ m : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hκt)
      refine lintegral_ofReal_le_of_tendsto measurableSet_ball h2 ?_ fun z _ => (hlim z).2.2
      filter_upwards [hκt.eventually (hcur R), hκt.eventually (harea R)] with m h3 h4
      exact ⟨continuousOn_omDens isOpen_ball h3.1.smooth_u, h4⟩
    have h2 : Continuous fun z => ENNReal.ofReal (omDens H u' z) := ENNReal.continuous_ofReal.comp (continuousOn_univ.1 (continuousOn_omDens isOpen_univ h'.smooth_u))
    have h3 := (lintegral_eq_zero_iff h2.measurable).1 (nonpos_iff_eq_zero.1 h1)
    have h4 := (Continuous.ae_eq_iff_eq volume h2 continuous_const).1 h3
    exact fun z => le_antisymm (ENNReal.ofReal_eq_zero.1 (congrFun h4 z)) (h'.omDens_nonneg (mem_univ z))
  -- and finite energy
  obtain ⟨φ, hφ⟩ := SFT.Compactness.exists_isEnergyDensity
  have hen : ∫⁻ z, ENNReal.ofReal (gradDens φ a' z) ≤ ENNReal.ofReal Λ := lintegral_le_of_ball fun R => by
    refine lintegral_ofReal_le_of_tendsto measurableSet_ball tendsto_const_nhds (f := fun m => gradDens φ (a₁ (κ m))) ?_ fun z _ => ?_
    · filter_upwards [hκt.eventually (hcur R), hκt.eventually (henergy φ hφ R)] with m h3 h4
      exact ⟨h3.1.continuousOn_gradDens isOpen_ball hφ.smooth.continuous, h4⟩
    · have h3 : ∀ v : ℂ, Tendsto (fun m => fderiv ℝ (a₁ (κ m)) z v) atTop (𝓝 (fderiv ℝ a' z v)) := fun v => by
        rw [h'.fderiv_fst hΦ isOpen_univ (mem_univ z)]
        refine ((((ContinuousLinearMap.fst ℝ ℝ V).comp (ContinuousLinearMap.apply ℝ (ℝ × V) v)).continuous.tendsto _).comp (hlim z).1).congr' ?_
        filter_upwards [hκt.eventually (hcur (‖z‖ + 1))] with m hm
        exact (hm.1.fderiv_fst hΦ isOpen_ball (hballR z (mem_ball_self one_pos)) v).symm
      exact ((hφ.smooth.continuous.tendsto _).comp (hlim z).2.1).mul (((h3 1).pow 2).add ((h3 Complex.I).pow 2))
  have hconst := h'.const_of_om_of_energy hom hD2 hφ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hen)
  have h1 : ambC Φ a' u' = fun _ => ambC Φ a' u' 0 := funext fun z => Prod.ext (hconst z).1 (congrArg Φ (hconst z).2)
  rw [h1, fderiv_const_apply, norm_zero] at hD0
  exact zero_ne_one hD0

/-- **The bound on `D(1/4)`.** -/
theorem exists_gradient_bound_near_of_area (J : H.CompatibleJ) (hΦ : IsProperEmbedding E Φ) (Λ : ℝ) : ∃ ħ : ℝ, 0 < ħ ∧ ∃ C : ℝ, ∀ (a : ℂ → ℝ) (u : ℂ → Q), IsPlaneCurve J (ball 0 1) a u →
    (∀ φ, IsEnergyDensity φ → ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (gradDens φ a z) ≤ ENNReal.ofReal Λ) → ∫⁻ z in ball (0 : ℂ) (1 / 2), ENNReal.ofReal (omDens H u z) < ENNReal.ofReal ħ →
    ∀ z ∈ ball (0 : ℂ) (1 / 4), ‖fderiv ℝ (ambC Φ a u) z‖ ≤ C := by
  obtain ⟨ħ, hħ, C, h⟩ := exists_gradient_bound_of_area J hΦ Λ
  refine ⟨ħ, hħ, 2 * C, fun a u hu hE hA z hz => ?_⟩
  rw [mem_ball_zero_iff] at hz
  have hm : ∀ r : ℝ, r ≤ 1 → MapsTo (fun w : ℂ => z + (1 / 2 : ℝ) • w) (ball 0 r) (ball 0 (1 / 4 + r / 2)) := fun r _ w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  have h1 : MapsTo (fun w : ℂ => z + (1 / 2 : ℝ) • w) (ball 0 1) (ball 0 1) := (hm 1 le_rfl).mono_right (ball_subset_ball (by norm_num))
  have h2 : MapsTo (fun w : ℂ => z + (1 / 2 : ℝ) • w) (ball 0 (1 / 2)) (ball 0 (1 / 2)) := (hm (1 / 2) (by norm_num)).mono_right (ball_subset_ball (by norm_num))
  have h3 := h _ _ (hu.affine isOpen_ball h1 0) (fun φ hφ => ?_) ?_
  · rw [hu.fderiv_ambC_affine hΦ isOpen_ball (h1 (mem_ball_self one_pos)), norm_smul, Real.norm_of_nonneg (by norm_num), smul_zero, add_zero] at h3
    linarith
  · refine le_trans (le_of_eq ?_) ((lintegral_rescale_le (S := ball 0 1) measurableSet_ball (by norm_num) h1 fun z => ENNReal.ofReal (gradDens (fun s => φ (s - 0)) a z)).trans (hE _ (hφ.shift 0)))
    refine setLIntegral_congr_fun measurableSet_ball fun w hw => ?_
    beta_reduce
    rw [gradDens_affine φ ((hu.smooth_a.contDiffAt (isOpen_ball.mem_nhds (h1 hw))).differentiableAt (by simp)), ENNReal.ofReal_mul (sq_nonneg _)]
  · refine lt_of_le_of_lt (le_trans (le_of_eq ?_) (lintegral_rescale_le (S := ball 0 (1 / 2)) measurableSet_ball (by norm_num) h2 fun z => ENNReal.ofReal (omDens H u z))) hA
    refine setLIntegral_congr_fun measurableSet_ball fun w hw => ?_
    beta_reduce
    rw [omDens_affine ((hu.smooth_u.contMDiffAt (isOpen_ball.mem_nhds (h1 (ball_subset_ball (by norm_num) hw)))).mdifferentiableAt (by simp)), ENNReal.ofReal_mul (sq_nonneg _)]

end SFT
