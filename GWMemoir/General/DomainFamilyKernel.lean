import GWMemoir.General.DomainFamilyCharts
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Cauchy integrals over a circle for the change of the plumbing parameters

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1.

Let `h` be holomorphic near `|w| ≤ R` with `h(0) = 0`, so that `h(w) = w Q(w)`.  Then
`Q(ξ) = (1/2πi) ∮ h(ζ) / (ζ (ζ - ξ)) dζ`, and the right hand side is defined for every continuous function on
the circle, is linear in it and smooth in `ξ`, `|ξ| < R`.

## Main results

* `circK R ξ`, `circInt`, `circQ R ξ g`: the kernel, the pairing and the integral.
* **`circQ_eq`**: `circQ R ξ g = Q(ξ)`.
* **`contDiffAt_circK`**: the kernel is smooth in `ξ` as a continuous function on the circle.
* **`exists_neckKernel`**: a smooth function `F(c, w)`, equal to `K(c / w) - K(0)` for small `c` and
  `2 R ≤ |w| ≤ 3 R`, with `F(0, w) = 0` and support in `R ≤ |w| ≤ 4 R`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

/-- The interval of the angles. -/
abbrev Ang : Type := Icc (0 : ℝ) (2 * π)

/-- The circle of radius `R`. -/
def circ (R : ℝ) : C(Ang, ℂ) := ⟨fun θ => circleMap 0 R θ, (continuous_circleMap 0 R).comp continuous_subtype_val⟩

/-- The kernel `(2π)⁻¹ (ζ - ξ)⁻¹`. -/
def circK (R : ℝ) (ξ : ℂ) : C(Ang, ℂ) := (2 * π)⁻¹ • Ring.inverse (circ R - ContinuousMap.const Ang ξ)

/-- The integral over the angles. -/
def angInt : C(Ang, ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ θ in (0 : ℝ)..2 * π, IccExtend Real.two_pi_pos.le f θ
      map_add' := fun f g => by
        rw [← intervalIntegral.integral_add (f.continuous.Icc_extend'.intervalIntegrable _ _)
          (g.continuous.Icc_extend'.intervalIntegrable _ _)]
        rfl
      map_smul' := fun r f => by
        rw [RingHom.id_apply, ← intervalIntegral.integral_smul]; rfl } (2 * π) fun f => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := ‖f‖)
      (f := IccExtend Real.two_pi_pos.le f) fun θ _ => f.norm_coe_le_norm _
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at h
    exact h.trans_eq (mul_comm _ _)

/-- The pairing of two functions of the angle. -/
def circInt : C(Ang, ℂ) →L[ℝ] C(Ang, ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.compL ℝ C(Ang, ℂ) C(Ang, ℂ) ℂ angInt).comp (ContinuousLinearMap.mul ℝ C(Ang, ℂ))

/-- **The Cauchy integral** `(1/2πi) ∮ g(ζ) / (ζ (ζ - ξ)) dζ`. -/
def circQ (R : ℝ) (ξ : ℂ) (g : C(Ang, ℂ)) : ℂ := circInt (circK R ξ) g

variable {R : ℝ} {ξ : ℂ}

lemma circ_sub_ne (hξ : ‖ξ‖ < R) (θ : ℝ) : circleMap 0 R θ - ξ ≠ 0 := fun h => by
  have h1 : ‖circleMap 0 R θ‖ = |R| := by simp
  rw [sub_eq_zero.1 h] at h1
  exact absurd (h1 ▸ hξ) (not_lt.2 (le_abs_self R))

lemma isUnit_circ_sub (hξ : ‖ξ‖ < R) : IsUnit (circ R - ContinuousMap.const Ang ξ) :=
  (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun θ => circ_sub_ne hξ θ

lemma circK_apply (hξ : ‖ξ‖ < R) (θ : Ang) :
    circK R ξ θ = (2 * π)⁻¹ • (circleMap 0 R θ - ξ)⁻¹ := by
  have h1 := Ring.mul_inverse_cancel _ (isUnit_circ_sub hξ)
  have h2 : (circleMap 0 R θ - ξ) * (Ring.inverse (circ R - ContinuousMap.const Ang ξ)) θ = 1 :=
    congrArg (fun f : C(Ang, ℂ) => f θ) h1
  change (2 * π)⁻¹ • (Ring.inverse (circ R - ContinuousMap.const Ang ξ)) θ = _
  rw [eq_inv_of_mul_eq_one_right h2]

/-- **The kernel is smooth in `ξ`.** -/
theorem contDiffAt_circK (hξ : ‖ξ‖ < R) : ContDiffAt ℝ ∞ (circK R) ξ := by
  obtain ⟨U, hU⟩ := isUnit_circ_sub hξ
  have h1 : ContDiffAt ℝ ∞ (fun ξ : ℂ => circ R - ContinuousMap.const Ang ξ) ξ := by
    refine contDiffAt_const.sub ?_
    let T : ℂ →L[ℝ] C(Ang, ℂ) := LinearMap.mkContinuous
      { toFun := fun ξ => ContinuousMap.const Ang ξ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } 1 fun ξ => by
      rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl
    exact T.contDiff.contDiffAt
  exact (ContDiffAt.comp ξ (g := Ring.inverse) (by rw [← hU]; exact contDiffAt_ringInverse ℝ U) h1).const_smul _

/-- **Cauchy's formula**: for `h(w) = w Q(w)` the integral is `Q(ξ)`. -/
theorem circQ_eq (hR : 0 < R) (hξ : ‖ξ‖ < R) {h Q : ℂ → ℂ} (hQ : DiffContOnCl ℂ Q (ball 0 R))
    (hh : ∀ w ∈ sphere (0 : ℂ) R, h w = w * Q w) {g : C(Ang, ℂ)} (hg : ∀ θ, g θ = h (circleMap 0 R θ)) :
    circQ R ξ g = Q ξ := by
  have h1 := hQ.circleIntegral_sub_inv_smul (mem_ball_zero_iff.2 hξ)
  rw [circleIntegral] at h1
  have h2 : circQ R ξ g = ∫ θ in (0 : ℝ)..2 * π, ((2 * π * Complex.I : ℂ))⁻¹ *
      (deriv (circleMap 0 R) θ • (circleMap 0 R θ - ξ)⁻¹ • Q (circleMap 0 R θ)) := by
    change (∫ θ in (0 : ℝ)..2 * π, IccExtend Real.two_pi_pos.le (circK R ξ * g) θ) = _
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le Real.two_pi_pos.le] at hθ
    rw [IccExtend_of_mem _ _ hθ]
    change circK R ξ ⟨θ, hθ⟩ * g ⟨θ, hθ⟩ = _
    rw [circK_apply hξ, hg, hh _ (circleMap_mem_sphere 0 hR.le θ), deriv_circleMap]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [smul_eq_mul, Complex.real_smul]
    push_cast
    field_simp
  rw [h2, intervalIntegral.integral_const_mul, h1, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  simp [Real.pi_ne_zero]

/-- `circQ` in terms of a function with a zero at the origin. -/
theorem circQ_mul (hR : 0 < R) (hξ : ‖ξ‖ < R) {h : ℂ → ℂ} {R' : ℝ} (hRR : R < R')
    (hd : DifferentiableOn ℂ h (ball 0 R')) (h0 : h 0 = 0) {g : C(Ang, ℂ)}
    (hg : ∀ θ, g θ = h (circleMap 0 R θ)) : ξ * circQ R ξ g = h ξ ∧ circQ R 0 g = deriv h 0 := by
  have hs : ∀ w, w * dslope h 0 w = h w := fun w => by
    have := sub_smul_dslope h 0 w
    simpa [h0] using this
  have hQ : DifferentiableOn ℂ (dslope h 0) (ball 0 R') :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ (hR.trans hRR))).2 hd
  have hQ' : DiffContOnCl ℂ (dslope h 0) (ball 0 R) := by
    refine DifferentiableOn.diffContOnCl (hQ.mono ?_)
    rw [closure_ball _ hR.ne']; exact closedBall_subset_ball hRR
  refine ⟨?_, ?_⟩
  · rw [circQ_eq hR hξ hQ' (fun w _ => (hs w).symm) hg, hs]
  · rw [circQ_eq hR (by rwa [norm_zero]) hQ' (fun w _ => (hs w).symm) hg, dslope_same]

/-- A radial cut-off function: `1` on `a ≤ |w| ≤ b` and `0` for `|w| ≤ a'` and `|w| ≥ b'`. -/
lemma exists_annulus_cutoff {a' a b b' : ℝ} (h1 : a' < a) (h2 : b < b') :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ w, a ≤ ‖w‖ → ‖w‖ ≤ b → χ w = 1) ∧
      ∀ w ∈ tsupport χ, a' ≤ ‖w‖ ∧ ‖w‖ ≤ b' := by
  set K : Set ℂ := {w | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} with hK
  set O : Set ℂ := {w | a' < ‖w‖ ∧ ‖w‖ < b'} with hO
  have hKc : IsClosed K := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hOo : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  obtain ⟨χ, h3, h4, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℂ) (n := (⊤ : ℕ∞))
    hOo.isClosed_compl hKc (disjoint_left.2 fun x hx hxK =>
      hx ⟨h1.trans_le hxK.1, hxK.2.trans_lt h2⟩)
  refine ⟨χ, χ.contMDiff.contDiff, fun w ha hb => h4 ⟨ha, hb⟩, fun w hw => ?_⟩
  have h5 : closure (support χ) ⊆ {w : ℂ | a' ≤ ‖w‖ ∧ ‖w‖ ≤ b'} := by
    refine closure_minimal (fun w hw => ?_) ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    by_contra h
    exact hw (h3 fun hwO => h ⟨hwO.1.le, hwO.2.le⟩)
  exact h5 hw

/-- **The kernel on the neck.** -/
theorem exists_neckKernel (hR : 0 < R) : ∃ F : ℂ × ℂ → C(Ang, ℂ), ContDiff ℝ ∞ F ∧
    (∀ w, F (0, w) = 0) ∧ (∀ c w, F (c, w) ≠ 0 → R ≤ ‖w‖ ∧ ‖w‖ ≤ 4 * R) ∧
    ∀ c w, ‖c‖ ≤ R ^ 2 / 4 → 2 * R ≤ ‖w‖ → ‖w‖ ≤ 3 * R → F (c, w) = circK R (c / w) - circK R 0 := by
  obtain ⟨χ, h1, h2, h3⟩ := exists_annulus_cutoff (show R < 2 * R by linarith) (show 3 * R < 4 * R by linarith)
  obtain ⟨θ, k1, k2, k3⟩ := exists_annulus_cutoff (show (-1 : ℝ) < 0 by norm_num)
    (show R ^ 2 / 4 < R ^ 2 / 2 by nlinarith [sq_pos_of_pos hR])
  have hsupp : ∀ p ∈ tsupport (fun p : ℂ × ℂ => θ p.1 * χ p.2), p.1 ∈ tsupport θ ∧ p.2 ∈ tsupport χ := by
    intro p hp
    have h5 : closure (support fun p : ℂ × ℂ => θ p.1 * χ p.2) ⊆ tsupport θ ×ˢ tsupport χ := by
      refine closure_minimal (fun q hq => ?_) ((isClosed_tsupport θ).prod (isClosed_tsupport χ))
      exact ⟨subset_tsupport _ (left_ne_zero_of_mul hq), subset_tsupport _ (right_ne_zero_of_mul hq)⟩
    exact h5 hp
  refine ⟨fun p => (θ p.1 * χ p.2) • (circK R (p.1 / p.2) - circK R 0), ?_, fun w => ?_, fun c w h => ?_,
    fun c w hc hw hw' => ?_⟩
  · refine contDiff_infty.2 fun n => contDiff_cutMul (((k1.comp contDiff_fst).mul
      (h1.comp contDiff_snd)).of_le (WithTop.coe_le_coe.2 le_top)) fun p hp => ?_
    obtain ⟨h4, h5⟩ := hsupp p hp
    have h6 := (k3 _ h4).2
    have h7 := h3 _ h5
    have h8 : p.2 ≠ 0 := norm_pos_iff.1 (hR.trans_le h7.1)
    refine ContDiffAt.sub ?_ contDiffAt_const
    refine ContDiffAt.of_le ?_ (WithTop.coe_le_coe.2 le_top)
    refine ContDiffAt.comp p (g := circK R) (f := fun p : ℂ × ℂ => p.1 / p.2) (contDiffAt_circK ?_) ?_
    · rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 h8)]
      nlinarith [h7.1, sq_pos_of_pos hR]
    · simp only [div_eq_mul_inv]
      exact contDiffAt_fst.mul (contDiffAt_snd.inv h8)
  · dsimp only; rw [zero_div, sub_self, smul_zero]
  · exact h3 w (subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_smul h)))
  · dsimp only
    rw [k2 c (norm_nonneg c) hc, h2 w hw hw', mul_one, one_smul]

end GWMemoir.General
