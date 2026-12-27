import SFT.Orbit.CylinderDecayCompare
import GWMemoir.General.HolomorphicBubbling
import GWMemoir.General.BubbleTreeJets

/-!
# Holomorphic maps which converge uniformly converge with all derivatives

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 10.2; McDuff–Salamon, *J-holomorphic curves and symplectic topology*, §4.1 and
Theorem B.4.2. The argument is ours: no bound of the energy is used, since the maps are uniformly close to a constant on small discs.

`J` is a smooth field of endomorphisms of `E` with `J² = -1`; the maps are solutions of `f_t = J(f) f_s` on discs in the plane.

* **`exists_osc_gradient`**: there is `ε > 0` such that a solution on a disc of radius `r` with values in a compact set and `|f - f(c)| ≤ ε` has gradient at most `8 / r` on the disc of radius `r / 4`.
  Otherwise a solution on the unit disc with gradient `1` at the centre, gradient at most `2`, and hence bounded second derivatives would be close to a constant.
* **`pointJetConv_of_local`**: solutions which converge uniformly near the points of a disc to a solution converge with all derivatives.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Jc : E → E →L[ℝ] E} {y₀ : E} {Ω K : Set E}

/-! ## 1. The gradient -/

/-- The derivative of `w ↦ f(x + t w)`. -/
theorem fderiv_rescale {f : ℂ → E} {x w : ℂ} {t : ℝ} (hf : DifferentiableAt ℝ f (x + t • w)) : HasFDerivAt (fun w : ℂ => f (x + t • w)) (t • fderiv ℝ f (x + t • w)) w := by
  have h1 : HasFDerivAt (fun w : ℂ => x + t • w) (t • ContinuousLinearMap.id ℝ ℂ) w := ((hasFDerivAt_id w).const_smul t).const_add x
  refine (hf.hasFDerivAt.comp w h1).congr_fderiv ?_
  ext v; simp

/-- A solution in a coordinate on a smaller disc. -/
theorem _root_.GWMemoir.General.IsLocalCurve.rescale {f : ℂ → E} {O O' : Set ℂ} (hO : IsOpen O) (h : IsLocalCurve Jc O f) {x : ℂ} {t : ℝ} (hm : MapsTo (fun w : ℂ => x + t • w) O' O) :
    IsLocalCurve Jc O' fun w => f (x + t • w) := by
  refine ⟨h.smooth.comp (ContDiff.contDiffOn (by fun_prop)) hm, fun w hw => ?_⟩
  have h1 := (fderiv_rescale ((h.smooth.contDiffAt (hO.mem_nhds (hm hw))).differentiableAt (by simp))).fderiv
  rw [h1, smul_apply, smul_apply, map_smul, h.holo _ (hm hw)]

/-- **A bound for the gradient from the oscillation.** -/
theorem exists_osc_gradient (hΩ : FrameDomain Jc y₀ Ω) (hKc : IsCompact K) (hK : K ⊆ Ω) :
    ∃ ε, 0 < ε ∧ ∀ (f : ℂ → E) (c : ℂ) (r : ℝ), 0 < r → IsLocalCurve Jc (ball c r) f → MapsTo f (ball c r) K → (∀ z ∈ ball c r, ‖f z - f c‖ ≤ ε) →
      ∀ z ∈ ball c (r / 4), ‖fderiv ℝ f z‖ ≤ 8 / r := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_on_compact hKc (hΩ.contDiffOn_inverse.continuousOn.mono hK)
  obtain ⟨C, hC0, hC⟩ := exists_curve_iteratedFDeriv_bound_of_le hΩ hKc hK (M * 2) 2 (r' := 1 / 2) (r := 1) (by norm_num)
  set ρ : ℝ := min (1 / 2) (1 / (4 * (C + 1))) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1 / 2 := min_le_left _ _
  have hρC : C * ρ ≤ 1 / 4 := by
    have h1 : ρ * (4 * (C + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  refine ⟨ρ / 16, by positivity, fun f c r hr hf hm ho z hz => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  have hzr : closedBall z (r / 2) ⊆ ball c r := fun w hw => by
    rw [mem_ball] at hz ⊢; rw [mem_closedBall] at hw
    linarith [dist_triangle w z c]
  have hdf : ∀ w ∈ ball c r, DifferentiableAt ℝ f w := fun w hw => (hf.smooth.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
  have hDc : ContinuousOn (fun w => ‖fderiv ℝ f w‖) (closedBall z (r / 2)) := ((hf.smooth.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono hzr).norm
  obtain ⟨x, d, hx, hd0, -, hsub, hdx, h2⟩ := exists_concentration_point (half_pos hr) hDc fun w => norm_nonneg _
  set m := ‖fderiv ℝ f x‖ with hmdef
  have h3 : 1 < d * m := by
    have : 8 < r * ‖fderiv ℝ f z‖ := by rwa [div_lt_iff₀ hr, mul_comm] at hcon
    linarith
  have hm0 : 0 < m := by
    by_contra h; have : m = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [this, mul_zero] at h3; linarith
  -- the solution in the coordinate `x + w / m`
  have hin : MapsTo (fun w : ℂ => x + m⁻¹ • w) (ball 0 1) (closedBall x d) := fun w hw => by
    rw [mem_ball_zero_iff] at hw
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hm0.le]
    have h4 : m⁻¹ ≤ d := by rw [inv_le_iff_one_le_mul₀ hm0]; exact h3.le
    nlinarith [norm_nonneg w, inv_pos.2 hm0]
  have hin' : MapsTo (fun w : ℂ => x + m⁻¹ • w) (ball 0 1) (ball c r) := fun w hw => hzr (hsub (hin hw))
  set g : ℂ → E := fun w => f (x + m⁻¹ • w) with hg
  have hgl : IsLocalCurve Jc (ball 0 1) g := hf.rescale isOpen_ball hin'
  have hgd : ∀ w ∈ ball (0 : ℂ) 1, fderiv ℝ g w = m⁻¹ • fderiv ℝ f (x + m⁻¹ • w) := fun w hw => (fderiv_rescale (hdf _ (hin' hw))).fderiv
  have hgb : ∀ w ∈ ball (0 : ℂ) 1, ‖fderiv ℝ g w‖ ≤ 2 := fun w hw => by
    rw [hgd w hw, norm_smul, norm_inv, Real.norm_of_nonneg hm0.le, inv_mul_le_iff₀ hm0, mul_comm]
    exact h2 _ (hin hw)
  have hg0 : ‖fderiv ℝ g 0‖ = 1 := by
    rw [hgd 0 (mem_ball_self one_pos), smul_zero, add_zero, norm_smul, norm_inv, Real.norm_of_nonneg hm0.le]
    exact inv_mul_cancel₀ hm0.ne'
  have h4 := hC g 0 hgl (fun w hw => hm (hin' hw)) fun w hw => by
    refine ((Ring.inverse (frame Jc y₀ (g w))).le_of_opNorm_le (hM _ (hm (hin' hw))) _).trans (mul_le_mul_of_nonneg_left ?_ hM0)
    refine ((fderiv ℝ g w).le_opNorm 1).trans ?_
    rw [norm_one, mul_one]; exact hgb w hw
  -- the derivative is nearly constant
  have hsm : ContDiffOn ℝ ∞ (fderiv ℝ g) (ball 0 1) := hgl.smooth.fderiv_of_isOpen isOpen_ball (by simp)
  have hρs : ball (0 : ℂ) ρ ⊆ ball 0 (1 / 2) := ball_subset_ball hρ1
  have hρs' : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball (hρ1.trans (by norm_num))
  have h5 : ∀ w ∈ ball (0 : ℂ) ρ, ‖fderiv ℝ g w - fderiv ℝ g 0‖ ≤ C * ρ := fun w hw => by
    have h6 := (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ g) (C := C)
      (fun y hy => (hsm.contDiffAt (isOpen_ball.mem_nhds (hρs' hy))).differentiableAt (by simp)) (fun y hy => by
        have h7 := h4 y (hρs hy)
        rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h7) (mem_ball_self hρ0) hw
    refine h6.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [sub_zero]; exact (mem_ball_zero_iff.1 hw).le
  have h6 : ∀ w ∈ ball (0 : ℂ) ρ, ‖fderiv ℝ g 0 w‖ ≤ ρ / 8 + C * ρ * ‖w‖ := fun w hw => by
    have h7 := (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := g) (C := C * ρ) (φ := fderiv ℝ g 0)
      (fun y hy => (hgl.smooth.contDiffAt (isOpen_ball.mem_nhds (hρs' hy))).differentiableAt (by simp)) h5 (mem_ball_self hρ0) hw
    rw [sub_zero] at h7
    have h8 : ‖g w - g 0‖ ≤ ρ / 8 := by
      have a1 := ho _ (hin' (hρs' hw))
      have a2 := ho _ (hin' (mem_ball_self one_pos))
      have a3 := norm_sub_le (g w - f c) (g 0 - f c)
      rw [sub_sub_sub_cancel_right] at a3
      calc _ ≤ _ := a3
        _ ≤ ρ / 16 + ρ / 16 := add_le_add a1 a2
        _ = ρ / 8 := by ring
    have h9 := norm_sub_le (g w - g 0) (g w - g 0 - fderiv ℝ g 0 w)
    rw [sub_sub_cancel] at h9
    linarith
  have h7 : ‖fderiv ℝ g 0‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    by_cases hv : v = 0
    · rw [hv, map_zero, norm_zero, norm_zero, mul_zero]
    have hn := norm_pos_iff.2 hv
    have hw : ‖(ρ / 2 / ‖v‖) • v‖ = ρ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
    have h8 := h6 ((ρ / 2 / ‖v‖) • v) (by rw [mem_ball_zero_iff, hw]; linarith)
    rw [map_smul, hw, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ρ / 2 / ‖v‖)] at h8
    have h9 : ρ / 2 * ‖fderiv ℝ g 0 v‖ ≤ (ρ / 8 + C * ρ * (ρ / 2)) * ‖v‖ := by
      have := mul_le_mul_of_nonneg_right h8 hn.le
      calc _ = ρ / 2 / ‖v‖ * ‖fderiv ℝ g 0 v‖ * ‖v‖ := by field_simp
        _ ≤ _ := this
    have h10 : (ρ / 8 + C * ρ * (ρ / 2)) * ‖v‖ ≤ ρ / 2 * (1 / 2 * ‖v‖) := by
      have : ρ / 8 + C * ρ * (ρ / 2) ≤ ρ / 4 := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_left (h9.trans h10) (half_pos hρ0)
  rw [hg0] at h7; norm_num at h7

/-! ## 2. Convergence of the derivatives -/

/-- A smooth field near a point which is smooth everywhere and agrees with the given one near the point. -/
theorem exists_smooth_extension {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E → F} {R : ℝ} (hR : 0 < R) (hA : ContDiffOn ℝ ∞ A (ball y₀ R)) :
    ∃ A' : E → F, ContDiff ℝ ∞ A' ∧ ∀ y ∈ ball y₀ (R / 2), A' y = A y := by
  let χ : ContDiffBump y₀ := ⟨R / 2, 3 * R / 4, by linarith, by linarith⟩
  refine ⟨fun y => χ y • A y, contDiff_iff_contDiffAt.2 fun y => ?_, fun y hy => ?_⟩
  · by_cases hy : y ∈ tsupport χ
    · refine χ.contDiff.contDiffAt.smul (hA.contDiffAt (isOpen_ball.mem_nhds ?_))
      rw [χ.tsupport_eq] at hy
      exact closedBall_subset_ball (show 3 * R / 4 < R by linarith) hy
    · refine contDiffAt_const (c := (0 : F)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with w hw
      rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]
  · dsimp only
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]

/-- **Solutions which converge uniformly converge with all derivatives.** -/
theorem pointJetConv_of_local {W : Set E} (hs : ContDiffOn ℝ ∞ Jc W) (hW : IsOpen W) (hsq : ∀ y ∈ W, ∀ v, Jc y (Jc y v) = -v) {ι : Type*} {l : Filter ι} {f : ι → ℂ → E} {g : ℂ → E}
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hf : ∀ᶠ n in l, IsLocalCurve Jc (ball c R) (f n)) (hg : IsLocalCurve Jc (ball c R) g) (hgW : g c ∈ W)
    (h : ∀ z ∈ ball c R, Tendsto (fun p : ι × ℂ => f p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (g z))) : PointJetConv ⊤ l f g c := by
  obtain ⟨R₀, hR₀, hsub, hΩ⟩ := exists_frameDomain hW hs hsq hgW
  obtain ⟨J', hJ's, hJ'⟩ := exists_smooth_extension hR₀ (hs.mono hsub)
  have hb2 : ball (g c) (R₀ / 2) ⊆ ball (g c) R₀ := ball_subset_ball (by linarith)
  obtain ⟨ε, hε, hE⟩ := exists_osc_gradient hΩ (isCompact_closedBall (g c) (R₀ / 4)) (closedBall_subset_ball (by linarith))
  set η := min (ε / 4) (R₀ / 8) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hgc : ∀ z ∈ ball c R, ContinuousAt g z := fun z hz => (hg.smooth.contDiffAt (isOpen_ball.mem_nhds hz)).continuousAt
  -- a small disc
  obtain ⟨r₁, hr₁, h1⟩ : ∃ r₁, 0 < r₁ ∧ closedBall c r₁ ⊆ ball c R ∧ ∀ z ∈ closedBall c r₁, ‖g z - g c‖ < η := by
    have h2 : ∀ᶠ z in 𝓝 c, z ∈ ball c R ∧ ‖g z - g c‖ < η := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR), Metric.tendsto_nhds.1 (hgc c (mem_ball_self hR)).tendsto η hη0] with z a b
      exact ⟨a, by rwa [← dist_eq_norm]⟩
    obtain ⟨r, hr, h3⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h2
    exact ⟨r, hr, fun z hz => (h3 hz).1, fun z hz => (h3 hz).2⟩
  have hU : TendstoUniformlyOn f g l (closedBall c r₁) := tendstoUniformlyOn_of_prod (isCompact_closedBall _ _) (fun z hz => (hgc z (h1.1 hz)).continuousWithinAt) fun z hz => h z (h1.1 hz)
  have hU' : ∀ e > 0, ∀ᶠ n in l, ∀ z ∈ closedBall c r₁, ‖f n z - g z‖ < e := fun e he => by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU e he] with n a z hz
    rw [← dist_eq_norm, dist_comm]; exact a z hz
  have hηε : η ≤ ε / 4 := min_le_left _ _
  have hηR : η ≤ R₀ / 8 := min_le_right _ _
  -- the gradients
  have hsb : ∀ c' ∈ ball c (r₁ / 2), ball c' (r₁ / 2) ⊆ closedBall c r₁ := fun c' hc' w hw => by
    rw [mem_closedBall]; rw [mem_ball] at hc' hw; linarith [dist_triangle w c' c]
  have hgrad : ∀ f' : ℂ → E, IsLocalCurve Jc (ball c R) f' → (∀ z ∈ closedBall c r₁, ‖f' z - g z‖ < η) → ∀ c' ∈ ball c (r₁ / 2), ‖fderiv ℝ f' c'‖ ≤ 8 / (r₁ / 2) := fun f' hf' hd c' hc' => by
    have a1 : ∀ z ∈ closedBall c r₁, ‖f' z - g c‖ < 2 * η := fun z hz => by
      have := norm_add_le (f' z - g z) (g z - g c)
      rw [sub_add_sub_cancel] at this
      linarith [hd z hz, h1.2 z hz]
    refine hE f' c' (r₁ / 2) (by positivity) (hf'.mono fun z hz => h1.1 (hsb c' hc' hz)) (fun z hz => ?_) (fun z hz => ?_) c' (mem_ball_self (by positivity))
    · rw [mem_closedBall, dist_eq_norm]; linarith [a1 z (hsb c' hc' hz)]
    · have a2 := norm_sub_le (f' z - g c) (f' c' - g c)
      rw [sub_sub_sub_cancel_right] at a2
      linarith [a1 z (hsb c' hc' hz), a1 c' (hsb c' hc' (mem_ball_self (by positivity)))]
  -- the comparison
  have hJ2 : ∀ f' : ℂ → E, IsLocalCurve Jc (ball c R) f' → (∀ z ∈ closedBall c r₁, ‖f' z - g z‖ < η) → IsLocalCurve J' (closedBall c r₁) f' := fun f' hf' hd =>
    ⟨hf'.smooth.mono h1.1, fun z hz => by
      rw [hJ' _ (by
        have := norm_add_le (f' z - g z) (g z - g c)
        rw [sub_add_sub_cancel] at this
        rw [mem_ball, dist_eq_norm]; linarith [hd z hz, h1.2 z hz])]
      exact hf'.holo z (h1.1 hz)⟩
  have hgg : ∀ z ∈ closedBall c r₁, ‖g z - g z‖ < η := fun z _ => by rwa [sub_self, norm_zero]
  obtain ⟨ρ, hρ, hcomp⟩ := SFT.CylDecay.exists_compare_bound hJ's (W := ball (g c) (R₀ / 2)) (K₀ := closedBall (g c) (R₀ / 4)) isOpen_ball
    (fun y hy v => by rw [hJ' y hy]; exact hsq y (hsub (hb2 hy)) v) (isCompact_closedBall _ _) (closedBall_subset_ball (by linarith)) (8 / (r₁ / 2)) (R := r₁ / 4) (by positivity)
  have hr4 : ball c (r₁ / 4) ∈ 𝓝 c := ball_mem_nhds c (by positivity)
  have hs4 : ∀ c' ∈ ball c (r₁ / 4), ball c' (r₁ / 4) ⊆ ball c (r₁ / 2) := fun c' hc' w hw => by
    rw [mem_ball] at hc' hw ⊢; linarith [dist_triangle w c' c]
  have hsc : ball c (r₁ / 2) ⊆ closedBall c r₁ := (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  have hsm : ∀ f' : ℂ → E, IsLocalCurve Jc (ball c R) f' → ∀ z ∈ ball c (r₁ / 4), ContDiffAt ℝ ∞ f' z := fun f' hf' z hz =>
    hf'.smooth.contDiffAt (isOpen_ball.mem_nhds (h1.1 (hsc (ball_subset_ball (by linarith) hz))))
  refine ⟨?_, Filter.mem_of_superset hr4 (hsm g hg), fun i _ => ?_⟩
  · filter_upwards [tendsto_fst.eventually hf, tendsto_snd.eventually hr4] with p a b using hsm _ a _ b
  obtain ⟨C, hC0, hC⟩ := hcomp i
  have hgi : ContinuousAt (iteratedFDeriv ℝ i g) c := ((hsm g hg c (mem_ball_self (by positivity))).iteratedFDeriv_right (m := 0) (i := i) (by exact_mod_cast le_top)).continuousAt
  rw [Metric.tendsto_nhds]
  intro e he
  set ε' := min ρ (e / (4 * (C + 1))) with hε'
  have hε'0 : 0 < ε' := lt_min hρ (by positivity)
  have hCe : C * ε' < e / 2 := by
    have h2 : ε' * (4 * (C + 1)) ≤ e := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  filter_upwards [tendsto_fst.eventually hf, tendsto_snd.eventually hr4, tendsto_fst.eventually (hU' η hη0), tendsto_fst.eventually (hU' ε' hε'0),
    tendsto_snd.eventually (Metric.tendsto_nhds.1 hgi.tendsto (e / 2) (by positivity))] with p a b d1 d2 d3
  have k1 := hC g (f p.1) p.2 ε' hε'0 (min_le_left _ _) ((hJ2 g hg hgg).mono ((hs4 _ b).trans hsc)) ((hJ2 _ a d1).mono ((hs4 _ b).trans hsc))
    (fun z hz => hgrad g hg hgg z (hs4 _ b hz)) (fun z hz => hgrad _ a d1 z (hs4 _ b hz))
    (by rw [mem_closedBall, dist_eq_norm]; linarith [h1.2 p.2 (hsc (hs4 _ b (mem_ball_self (by positivity))))])
    fun z hz => (d2 z (hsc (hs4 _ b hz))).le
  have k2 : iteratedFDeriv ℝ i (fun z => f p.1 z - g z) p.2 = iteratedFDeriv ℝ i (f p.1) p.2 - iteratedFDeriv ℝ i g p.2 :=
    fun_iteratedFDeriv_sub_apply ((hsm _ a _ b).of_le (by exact_mod_cast le_top)) ((hsm _ hg _ b).of_le (by exact_mod_cast le_top))
  rw [k2, ← dist_eq_norm] at k1
  calc _ ≤ _ := dist_triangle _ (iteratedFDeriv ℝ i g p.2) _
    _ < e / 2 + e / 2 := add_lt_add (k1.trans_lt hCe) d3
    _ = e := by ring

end SFT
