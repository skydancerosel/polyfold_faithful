import GWMemoir.Lift257Cut

/-!
# Theorem 2.57: smallness of the remainder far out on the half-cylinder

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, data (2) of
Theorem 2.57 (p. 57: "for sufficiently large `h > 0`"), and Appendix 5.1, (5.4)–(5.5).

`GWMemoir.Neck.Trans257.memoir_theorem_2_57_smallNormalForm` asks the remainders `r^±` of the
normal form to be `C¹`-small (`‖r‖, ‖Dr‖ ≤ η`) near and beyond the boundary circle.  The decay of
the normal form (`em257_Decay`) gives this far out on the half-cylinder: for every parameter
`p₀` there are a neighbourhood `U` and `h₀` with `‖r(p)(w)‖, ‖Dr(p)(w)‖ ≤ η` for `p ∈ U` and
`±Re w ≥ h₀` (`lift257_small_of_decay`).

For data given on the sub-cylinders `Z_a(-h)`, as in (2) of the memoir, the half-cylinders of the
spaces start at `s = h`; after the translation `s ↦ s - h` the remainder becomes
`r(p)(z + h)`, and the smallness above is the hypothesis `lift257_C1Small` on `Re z ≥ -1` once
`h ≥ h₀ + 1`, locally in the parameter.  Translating the data of Theorem 2.57 on `Z_a(-h)` into
data on `Z_{a'}` with `R(a') = R(a) - 2h` (and the corresponding reparametrization `a ↦ a'`) is
not carried out here.

## Main results

* `lift257_norm_fderiv_slice_le`: the derivative in `z` is bounded by the joint derivative.
* **`lift257_small_of_decay`**: decay gives `C¹`-smallness far out, locally in the parameter.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

section Far

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {r : ℂ × W → ℂ → ℂ}

lemma lift257_η_pos : 0 < lift257_η := by
  have hq : 0 < lift257_q := lt_min (by norm_num) pull257_ε₀_pos
  have := lift257_Kκ_nonneg
  unfold lift257_η; positivity

/-- The derivative in `z` is bounded by the joint derivative in `(p, z)`. -/
lemma lift257_norm_fderiv_slice_le (hr : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => r q.1 q.2)
    (p : ℂ × W) (w : ℂ) :
    ‖_root_.fderiv ℝ (r p) w‖ ≤
      ‖_root_.fderiv ℝ (fun q : (ℂ × W) × ℂ => r q.1 q.2) (p, w)‖ := by
  have hd : HasFDerivAt (fun y : ℂ => ((p, y) : (ℂ × W) × ℂ))
      (ContinuousLinearMap.inr ℝ (ℂ × W) ℂ) w :=
    (hasFDerivAt_const p w).prodMk (hasFDerivAt_id w)
  have hF : HasFDerivAt (fun q : (ℂ × W) × ℂ => r q.1 q.2)
      (_root_.fderiv ℝ (fun q : (ℂ × W) × ℂ => r q.1 q.2) (p, w)) (p, w) :=
    ((hr.differentiable (by simp)) _).hasFDerivAt
  rw [show r p = (fun q : (ℂ × W) × ℂ => r q.1 q.2) ∘ fun y : ℂ => ((p, y) : (ℂ × W) × ℂ)
    from rfl, (hF.comp w hd).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  refine ((_root_.fderiv ℝ (fun q : (ℂ × W) × ℂ => r q.1 q.2) (p, w)).le_opNorm _).trans
    (le_of_eq ?_)
  congr 1
  simp [Prod.norm_def]

/-- **Decay gives `C¹`-smallness far out on the half-cylinder**, locally uniformly in the
parameter. -/
theorem lift257_small_of_decay {B : Set (ℂ × W)} (hB : IsOpen B) {S : Set ℂ} {σ : ℝ}
    (hr : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => r q.1 q.2) (hdec : em257_Decay B S σ r)
    {p₀ : ℂ × W} (hp₀ : p₀ ∈ B) :
    ∃ U ∈ 𝓝 p₀, ∃ h₀ : ℝ, ∀ p ∈ U, ∀ w ∈ S, h₀ ≤ σ * w.re →
      ‖r p w‖ ≤ lift257_η ∧ ‖_root_.fderiv ℝ (r p) w‖ ≤ lift257_η := by
  have h1 : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨U₀, hU₀, C₀, hC₀⟩ := hdec 1 h1 0 p₀ hp₀
  obtain ⟨U₁, hU₁, C₁, hC₁⟩ := hdec 1 h1 1 p₀ hp₀
  have hη := lift257_η_pos
  set K := |C₀| + |C₁| + 1
  have hK : 0 < K := by positivity
  refine ⟨U₀ ∩ U₁ ∩ B, inter_mem (inter_mem hU₀ hU₁) (hB.mem_nhds hp₀), Real.log (K / lift257_η),
    fun p hp w hw hh => ?_⟩
  have he : Real.exp (-(1 * (σ * w.re))) ≤ lift257_η / K := by
    have e : Real.exp (-Real.log (K / lift257_η)) = lift257_η / K := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [← e]
    exact Real.exp_le_exp.2 (by linarith)
  have hb : ∀ C : ℝ, |C| ≤ K → C * Real.exp (-(1 * (σ * w.re))) ≤ lift257_η := by
    intro C hC
    calc C * Real.exp (-(1 * (σ * w.re))) ≤ |C| * (lift257_η / K) :=
          mul_le_mul (le_abs_self C) he (Real.exp_pos _).le (abs_nonneg C)
      _ ≤ K * (lift257_η / K) := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = lift257_η := by field_simp
  have k0 := hC₀ p ⟨hp.1.1, hp.2⟩ w hw
  have k1 := hC₁ p ⟨hp.1.2, hp.2⟩ w hw
  rw [norm_iteratedFDeriv_zero] at k0
  rw [norm_iteratedFDeriv_one] at k1
  have hK0 : |C₀| ≤ K := by simp only [K]; linarith [abs_nonneg C₁]
  have hK1 : |C₁| ≤ K := by simp only [K]; linarith [abs_nonneg C₀]
  exact ⟨k0.trans (hb C₀ hK0), (lift257_norm_fderiv_slice_le hr p w).trans (k1.trans (hb C₁ hK1))⟩

end Far

end GWMemoir.Neck.Trans257
