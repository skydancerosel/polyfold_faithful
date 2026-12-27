import SFT.Building.FiltrationAngle
import SFT.Building.AreaInvariance

/-!
# The `dλ`-area of a map with ends is the sum of the periods

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 and 3.4. Here `ω = dλ`, for example for a contact form `λ`. Let `u : S ∖ P → Q` be a map with periodic ends:

* `exists_end_decay`: the bounds `O(|w|^γ)` for `u - γ(ε k t)` and its derivatives in polar coordinates.
* `exists_global_prim`: a `1`-form on `V` which extends `λ`, for an embedding `e : Q → V`.
* **`IsEndMap.integral_eq_periods`**: `∫_S u*dλ = ∑_{x ∈ P} ε_x T_x`, with `T_x` the period of the orbit at `x` and `ε_x = 1` at the positive, `ε_x = -1` at the negative punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

local notation "S¹" => AddCircle (1 : ℝ)
local notation "β" => Real.smoothTransition

noncomputable section

namespace SFT

/-! ## 1. Decay in polar coordinates -/

/-- **The bounds `O(|w|^γ)`** for a function `F(e^{-2π(s+it)}) = g(t) + h(s, t)` with `h` of class `(k, δ)`, off the real axis. -/
theorem exists_end_decay {k : ℕ} {δ : ℝ} (hk : 3 ≤ k) (hδ : 0 < δ) {F : ℂ → ℝ} (hF : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ 1 F w) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (h : P1WiEnd k δ fun p => F (expPolar p) - g p.2) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ w in 𝓝[≠] (0 : ℂ), w.im ≠ 0 →
      |F w - g (areaPPre w).2| ≤ K * ‖w‖ ^ (δ / (2 * Real.pi)) ∧ |fderiv ℝ F w w| ≤ K * ‖w‖ ^ (δ / (2 * Real.pi)) ∧
        |-(2 * Real.pi) * fderiv ℝ F w (Complex.I * w) - deriv g (areaPPre w).2| ≤ K * ‖w‖ ^ (δ / (2 * Real.pi)) := by
  have hπ := Real.pi_pos
  set H : ℝ × ℝ → ℝ := fun p => F (expPolar p) - g p.2 with hH
  obtain ⟨s₁, hs₁⟩ := eventually_lt_of_end hk h one_pos
  obtain ⟨s₂, hc, -, -⟩ := id h
  obtain ⟨s₃, hs₃⟩ := exists_memH_of_end h
  set s := max s₁ (max s₂ s₃) with hs
  have e1 : s₁ ≤ s := le_max_left _ _
  have e2 : s₂ ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have e3 : s₃ ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  have hGc : Continuous fun p : ℝ × ℝ => β (p.1 - s) * H p := p1wi_rd_cont hc e2
  have hGb : ∀ p : ℝ × ℝ, |β (p.1 - s) * H p| ≤ 1 := fun p => by
    by_cases hp : p.1 ≤ s
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, abs_zero]; exact zero_le_one
    · push Not at hp
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_one₀ (Real.smoothTransition.le_one _) (abs_nonneg _) (hs₁ p (e1.trans hp.le)).le
  obtain ⟨K, g₁₀, g₀₁, hK⟩ := areaP_sobolev_rep hδ.le hGc hGb fun a b hab => hs₃ s e3 a b (hab.trans hk)
  have hK0 : 0 ≤ K := by
    have h1 : ((0 : ℝ), (1 / 2 : ℝ)) ∈ openStrip := ⟨mem_univ _, by norm_num, by norm_num⟩
    have := (abs_nonneg _).trans (hK _ h1).2.1
    simpa using this
  refine ⟨K, hK0, ?_⟩
  filter_upwards [hF, self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ)
    (Real.exp_pos (-2 * Real.pi * max (s + 1) 0)))] with w hw hw0 hwr him
  rw [mem_ball_zero_iff] at hwr
  set p := areaPPre w with hp
  have hps : max (s + 1) 0 < p.1 := areaPPre_fst_gt hw0 hwr
  have hp1 : s + 1 < p.1 := (le_max_left _ _).trans_lt hps
  have hp0 : 0 < p.1 := (le_max_right _ _).trans_lt hps
  have hwp : expPolar p = w := expPolar_areaPPre hw0
  obtain ⟨d1, d0, d2, d3⟩ := hK p (areaPPre_mem him)
  have hHd : HasFDerivAt H (g₁₀ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₀₁ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine d1.congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp1)] with q hq
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  have hFd : HasFDerivAt (fun q => F (expPolar q)) ((fderiv ℝ F w).comp (w • areaPLin)) p := by
    have h1 := areaP_hasFDerivAt_expPolar p
    rw [hwp] at h1
    refine HasFDerivAt.comp (g := F) p ?_ h1
    rw [hwp]; exact (hw.differentiableAt one_ne_zero).hasFDerivAt
  have hgd : HasFDerivAt (fun q : ℝ × ℝ => g q.2) (deriv g p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    ((hg.differentiable one_ne_zero) p.2).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd
  have hu := (hFd.sub hgd).unique hHd
  have c1 : fderiv ℝ F w (w * (-2 * Real.pi)) = g₁₀ p := by
    have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) hu
    simpa [areaPLin_apply] using this
  have c2 : fderiv ℝ F w (w * (-2 * Real.pi * Complex.I)) - deriv g p.2 = g₀₁ p := by
    have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) hu
    simpa [areaPLin_apply] using this
  have c1' : fderiv ℝ F w (w * (-2 * Real.pi)) = -(2 * Real.pi) * fderiv ℝ F w w := by
    rw [show w * (-2 * Real.pi) = (-(2 * Real.pi)) • w by rw [Complex.real_smul]; push_cast; ring, map_smul, smul_eq_mul]
  have c2' : fderiv ℝ F w (w * (-2 * Real.pi * Complex.I)) = -(2 * Real.pi) * fderiv ℝ F w (Complex.I * w) := by
    rw [show w * (-2 * Real.pi * Complex.I) = (-(2 * Real.pi)) • (Complex.I * w) by
      rw [Complex.real_smul]; push_cast; ring, map_smul, smul_eq_mul]
  have hexp : Real.exp (-(δ * |p.1|)) = ‖w‖ ^ (δ / (2 * Real.pi)) := by
    rw [abs_of_pos hp0, ← hwp, areaP_rpow_eq]
  have h2π : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have small : ∀ x : ℝ, |x| ≤ |-(2 * Real.pi) * x| := fun x => by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact le_mul_of_one_le_left (abs_nonneg _) h2π
  rw [← hexp]
  refine ⟨?_, (small _).trans (by rw [← c1', c1]; exact d2), by rw [← c2', c2]; exact d3⟩
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul] at d0
  simpa only [hH, hwp] using d0

/-- Bounds for the components give bounds for a vector. -/
theorem exists_bound_of_clm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Z : ℂ → V} {b : ℂ → ℝ} (hb : ∀ w, 0 ≤ b w) {l : Filter ℂ} {p : ℂ → Prop}
    (h : ∀ ℓ : V →L[ℝ] ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ w in l, p w → |ℓ (Z w)| ≤ K * b w) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ w in l, p w → ‖Z w‖ ≤ K * b w := by
  classical
  set n := Module.finrank ℝ V
  set e : V ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ V).equivFunL
  choose K hK h1 using fun i : Fin n => h ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp (e : V →L[ℝ] (Fin n → ℝ)))
  have hC0 : 0 ≤ ∑ j, K j := Finset.sum_nonneg fun j _ => hK j
  refine ⟨‖(e.symm : (Fin n → ℝ) →L[ℝ] V)‖ * ∑ j, K j, by positivity, ?_⟩
  filter_upwards [eventually_all.2 h1] with w hw hp
  have h2 : ‖e (Z w)‖ ≤ (∑ j, K j) * b w := (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 (hb w))).2 fun i =>
    (hw i hp).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i)) (hb w))
  have h3 := (e.symm : (Fin n → ℝ) →L[ℝ] V).le_opNorm (e (Z w))
  rw [show (e.symm : (Fin n → ℝ) →L[ℝ] V) (e (Z w)) = Z w from e.symm_apply_apply _] at h3
  exact h3.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

/-! ## 2. The integral of `λ` along the end -/

/-- `f` is a map near `0 ∈ ℂ`, bounded, with `r ∂_r f = O(|w|^γ)`, `∂_θ f` bounded and `λ(∂_θ f) = c + O(|w|^γ)`. -/
def AngBd {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : AreaPrim V) (c : ℝ) (f : ℂ → V) : Prop := ∃ γ C : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 ≤ C ∧ ∀ᶠ w in 𝓝[≠] (0 : ℂ),
  ContDiffAt ℝ 1 f w ∧ ‖f w‖ ≤ C ∧ |A.lam (f w) (fderiv ℝ f w (Complex.I * w)) - c| ≤ C * ‖w‖ ^ γ ∧ ‖fderiv ℝ f w w‖ ≤ C * ‖w‖ ^ γ ∧ ‖fderiv ℝ f w (Complex.I * w)‖ ≤ C

section Ang

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {A : AreaPrim V}

set_option linter.unusedSectionVars false

theorem le_of_off_axis {φ ψ : ℂ → ℝ} (h1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContinuousAt φ w) (h2 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContinuousAt ψ w)
    (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w.im ≠ 0 → φ w ≤ ψ w) : ∀ᶠ w in 𝓝[≠] (0 : ℂ), φ w ≤ ψ w := by
  filter_upwards [h1, h2, eventually_punct_nhds h] with w a b c using areaP_le_of_im a b c

theorem continuousAt_rpow_norm (K : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (w : ℂ) : ContinuousAt (fun w : ℂ => K * ‖w‖ ^ γ) w :=
  continuousAt_const.mul (continuous_norm.continuousAt.rpow_const (Or.inr hγ))

/-- The exponent may be taken `≤ 1`. -/
theorem AngBd.of_exponent {f : ℂ → V} {c γ C : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ 1 f w ∧ ‖f w‖ ≤ C ∧
    |A.lam (f w) (fderiv ℝ f w (Complex.I * w)) - c| ≤ C * ‖w‖ ^ γ ∧ ‖fderiv ℝ f w w‖ ≤ C * ‖w‖ ^ γ ∧ ‖fderiv ℝ f w (Complex.I * w)‖ ≤ C) : AngBd A c f := by
  refine ⟨min γ 1, C, lt_min hγ one_pos, min_le_right _ _, hC, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with w ⟨a1, a2, a3, a4, a5⟩ hw0 hw1
  rw [mem_ball_zero_iff] at hw1
  have h1 : C * ‖w‖ ^ γ ≤ C * ‖w‖ ^ (min γ 1) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 hw0) hw1.le (min_le_left _ _)) hC
  exact ⟨a1, a2, a3.trans h1, a4.trans h1, a5⟩

/-- `f` is asymptotic to the loop `G`, and `λ(G') = a` is constant: then `λ(∂_θ f) → -a/2π`. -/
theorem angBd_of_loop {k : ℕ} {δ : ℝ} (hk : 3 ≤ k) (hδ : 0 < δ) {f : ℂ → V} (hf : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ 1 f w) {G : ℝ → V} (hG : ContDiff ℝ 1 G) (hper : Function.Periodic G 1)
    (h : ∀ ℓ : V →L[ℝ] ℝ, P1WiEnd k δ fun p => ℓ (f (expPolar p)) - ℓ (G p.2)) {a : ℝ} (ha : ∀ t, A.lam (G t) (deriv G t) = a) : AngBd A (-(a / (2 * Real.pi))) f := by
  have hπ := Real.pi_pos
  set γ := δ / (2 * Real.pi) with hγ
  have hγ0 : 0 < γ := by positivity
  have hb : ∀ w : ℂ, 0 ≤ ‖w‖ ^ γ := fun w => by positivity
  -- the bounds off the real axis
  have h1 : ∀ ℓ : V →L[ℝ] ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ w in 𝓝[≠] (0 : ℂ), w.im ≠ 0 → |ℓ (f w - G (areaPPre w).2)| ≤ K * ‖w‖ ^ γ ∧ |ℓ (fderiv ℝ f w w)| ≤ K * ‖w‖ ^ γ ∧
      |ℓ ((-(2 * Real.pi)) • fderiv ℝ f w (Complex.I * w) - deriv G (areaPPre w).2)| ≤ K * ‖w‖ ^ γ := fun ℓ => by
    obtain ⟨K, hK, h2⟩ := exists_end_decay hk hδ (F := fun w => ℓ (f w)) (hf.mono fun w hw => ℓ.contDiff.contDiffAt.comp w hw) (g := fun t => ℓ (G t)) (ℓ.contDiff.comp hG) (h ℓ)
    refine ⟨K, hK, ?_⟩
    filter_upwards [h2, hf] with w hw hfw him
    obtain ⟨a1, a2, a3⟩ := hw him
    have e1 : fderiv ℝ (fun w => ℓ (f w)) w = ℓ.comp (fderiv ℝ f w) := (ℓ.hasFDerivAt.comp w (hfw.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    have e2 : ∀ t, deriv (fun t => ℓ (G t)) t = ℓ (deriv G t) := fun t => (ℓ.hasFDerivAt.comp_hasDerivAt t ((hG.differentiable one_ne_zero) t).hasDerivAt).deriv
    rw [e1] at a2 a3
    rw [e2] at a3
    refine ⟨by rw [map_sub]; exact a1, a2, by rw [map_sub, map_smul]; exact a3⟩
  obtain ⟨K₁, hK₁, b1⟩ := exists_bound_of_clm hb (p := fun w => w.im ≠ 0) fun ℓ => (h1 ℓ).imp fun K hK => ⟨hK.1, hK.2.mono fun w hw him => (hw him).1⟩
  obtain ⟨K₂, hK₂, b2⟩ := exists_bound_of_clm hb (p := fun w => w.im ≠ 0) fun ℓ => (h1 ℓ).imp fun K hK => ⟨hK.1, hK.2.mono fun w hw him => (hw him).2.1⟩
  obtain ⟨K₃, hK₃, b3⟩ := exists_bound_of_clm hb (p := fun w => w.im ≠ 0) fun ℓ => (h1 ℓ).imp fun K hK => ⟨hK.1, hK.2.mono fun w hw him => (hw him).2.2⟩
  -- the loop is bounded
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (hG.continuous_deriv (by simp)).continuousOn
  have hper' : Function.Periodic (deriv G) 1 := fun t => by
    rw [← deriv_comp_add_const]; exact congrArg (fun g => deriv g t) (funext fun t => hper t)
  have hM₀' : ∀ t, ‖G t‖ ≤ M₀ := fun t => by
    obtain ⟨t', ht', he⟩ := hper.exists_mem_Ico₀ one_pos t
    rw [he]; exact hM₀ t' ⟨ht'.1, ht'.2.le⟩
  have hM₁' : ∀ t, ‖deriv G t‖ ≤ M₁ := fun t => by
    obtain ⟨t', ht', he⟩ := hper'.exists_mem_Ico₀ one_pos t
    rw [he]; exact hM₁ t' ⟨ht'.1, ht'.2.le⟩
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀' 0)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁' 0)
  -- the bounds of `λ` on a ball
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : V) (M₀ + K₁)).exists_bound_of_continuousOn A.continuous_lam.continuousOn
  obtain ⟨M₃, hM₃⟩ := (isCompact_closedBall (0 : V) (M₀ + K₁)).exists_bound_of_continuousOn A.cont_lam'.continuousOn
  have hz : (0 : V) ∈ closedBall (0 : V) (M₀ + K₁) := mem_closedBall_self (by positivity)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 hz)
  have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 hz)
  have hLip : ∀ x ∈ closedBall (0 : V) (M₀ + K₁), ∀ y ∈ closedBall (0 : V) (M₀ + K₁), ‖A.lam y - A.lam x‖ ≤ M₃ * ‖y - x‖ := fun x hx y hy =>
    (convex_closedBall (0 : V) _).norm_image_sub_le_of_norm_hasFDerivWithin_le (fun z _ => (A.hasDeriv z).hasFDerivWithinAt) hM₃ hx hy
  have h2π : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have small : ∀ v : V, ‖v‖ ≤ ‖(-(2 * Real.pi)) • v‖ := fun v => by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _) h2π
  set C := max (M₀ + K₁) (max (M₃ * K₁ * (M₁ + K₃) + M₂ * K₃) (max K₂ (M₁ + K₃))) with hC
  have k1 : M₀ + K₁ ≤ C := le_max_left _ _
  have k2 : M₃ * K₁ * (M₁ + K₃) + M₂ * K₃ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have k3 : K₂ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have k4 : M₁ + K₃ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC0 : 0 ≤ C := (by positivity : 0 ≤ M₀ + K₁).trans k1
  have key : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w.im ≠ 0 → ‖f w‖ ≤ C ∧ |A.lam (f w) (fderiv ℝ f w (Complex.I * w)) - -(a / (2 * Real.pi))| ≤ C * ‖w‖ ^ γ ∧ ‖fderiv ℝ f w w‖ ≤ C * ‖w‖ ^ γ ∧
      ‖fderiv ℝ f w (Complex.I * w)‖ ≤ C := by
    filter_upwards [b1, b2, b3, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with w c1 c2 c3 hw1 him
    replace c1 := c1 him
    replace c2 := c2 him
    replace c3 := c3 him
    rw [mem_ball_zero_iff] at hw1
    have hp1 : ‖w‖ ^ γ ≤ 1 := Real.rpow_le_one (norm_nonneg _) hw1.le hγ0.le
    set t := (areaPPre w).2
    set D := (-(2 * Real.pi)) • fderiv ℝ f w (Complex.I * w) with hD
    have d1 : ‖f w‖ ≤ M₀ + K₁ := by
      have := norm_add_le (f w - G t) (G t)
      rw [sub_add_cancel] at this
      linarith [hM₀' t, mul_le_of_le_one_right hK₁ hp1]
    have d2 : ‖D‖ ≤ M₁ + K₃ := by
      have := norm_add_le (D - deriv G t) (deriv G t)
      rw [sub_add_cancel] at this
      linarith [hM₁' t, mul_le_of_le_one_right hK₃ hp1]
    have d3 : f w ∈ closedBall (0 : V) (M₀ + K₁) := mem_closedBall_zero_iff.2 d1
    have d4 : G t ∈ closedBall (0 : V) (M₀ + K₁) := mem_closedBall_zero_iff.2 ((hM₀' t).trans (le_add_of_nonneg_right hK₁))
    have d5 : |A.lam (f w) D - a| ≤ (M₃ * K₁ * (M₁ + K₃) + M₂ * K₃) * ‖w‖ ^ γ := by
      have e : A.lam (f w) D - a = (A.lam (f w) - A.lam (G t)) D + A.lam (G t) (D - deriv G t) := by
        rw [sub_apply, map_sub, ha]; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have g1 : |(A.lam (f w) - A.lam (G t)) D| ≤ M₃ * (K₁ * ‖w‖ ^ γ) * (M₁ + K₃) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((hLip _ d4 _ d3).trans (mul_le_mul_of_nonneg_left c1 hM₃0)) d2 (norm_nonneg _) (by positivity))
      have g2 : |A.lam (G t) (D - deriv G t)| ≤ M₂ * (K₃ * ‖w‖ ^ γ) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hM₂ _ d4) c3 (norm_nonneg _) hM₂0)
      linarith
    refine ⟨d1.trans k1, ?_, c2.trans (mul_le_mul_of_nonneg_right k3 (hb w)), (small _).trans (d2.trans k4)⟩
    have e : A.lam (f w) D - a = -(2 * Real.pi) * (A.lam (f w) (fderiv ℝ f w (Complex.I * w)) - -(a / (2 * Real.pi))) := by
      rw [hD, map_smul, smul_eq_mul]; field_simp; ring
    rw [e] at d5
    have g3 : ∀ x : ℝ, |x| ≤ |-(2 * Real.pi) * x| := fun x => by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact le_mul_of_one_le_left (abs_nonneg _) h2π
    exact (g3 _).trans (d5.trans (mul_le_mul_of_nonneg_right k2 (hb w)))
  have hD : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContinuousAt (fderiv ℝ f) w := hf.mono fun w hw => (hw.fderiv_right (m := 0) (by simp)).continuousAt
  have hψ : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContinuousAt (fun w : ℂ => C * ‖w‖ ^ γ) w := Eventually.of_forall fun w => continuousAt_rpow_norm C hγ0.le w
  have hI : ∀ w : ℂ, ContinuousAt (fun w : ℂ => Complex.I * w) w := fun w => continuousAt_const.mul continuousAt_id
  refine AngBd.of_exponent hγ0 hC0 (hf.and ((le_of_off_axis (φ := fun w => ‖f w‖) (ψ := fun _ => C) ?_ (Eventually.of_forall fun w => continuousAt_const) (key.mono fun w h him => (h him).1)).and
    ((le_of_off_axis (φ := fun w => |A.lam (f w) (fderiv ℝ f w (Complex.I * w)) - -(a / (2 * Real.pi))|) ?_ hψ (key.mono fun w h him => (h him).2.1)).and
    ((le_of_off_axis (φ := fun w => ‖fderiv ℝ f w w‖) ?_ hψ (key.mono fun w h him => (h him).2.2.1)).and
    (le_of_off_axis (φ := fun w => ‖fderiv ℝ f w (Complex.I * w)‖) (ψ := fun _ => C) ?_ (Eventually.of_forall fun w => continuousAt_const) (key.mono fun w h him => (h him).2.2.2))))))
  · exact hf.mono fun w hw => hw.continuousAt.norm
  · filter_upwards [hf, hD] with w a1 a2
    exact (((A.continuous_lam.continuousAt.comp a1.continuousAt).clm_apply (a2.clm_apply (hI w))).sub continuousAt_const).abs
  · exact hD.mono fun w a2 => (a2.clm_apply continuousAt_id).norm
  · exact hD.mono fun w a2 => (a2.clm_apply (hI w)).norm

/-- `f = T ∘ v`, and `v` converges to `v₀` with exponential decay: then `λ(∂_θ f) → 0`. -/
theorem angBd_of_class {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {k : ℕ} {δ : ℝ} (hk : 3 ≤ k) (hδ : 0 < δ) {v : ℂ → W} {v₀ : W}
    (hv : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ 1 v w) (ht : Tendsto v (𝓝[≠] 0) (𝓝 v₀)) (h : ∀ ℓ : W →L[ℝ] ℝ, P1WiEnd k δ fun p => ℓ (v (expPolar p) - v₀))
    {T : W → V} (hT : ContDiffAt ℝ 1 T v₀) {f : ℂ → V} (hf : ∀ᶠ w in 𝓝[≠] (0 : ℂ), f =ᶠ[𝓝 w] fun w => T (v w)) : AngBd A 0 f := by
  have hπ := Real.pi_pos
  set γ := δ / (2 * Real.pi) with hγ
  have hγ0 : 0 < γ := by positivity
  have hb : ∀ w : ℂ, 0 ≤ ‖w‖ ^ γ := fun w => by positivity
  have h1 : ∀ ℓ : W →L[ℝ] ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ w in 𝓝[≠] (0 : ℂ), w.im ≠ 0 → |ℓ (fderiv ℝ v w w)| ≤ K * ‖w‖ ^ γ ∧ |ℓ (fderiv ℝ v w (Complex.I * w))| ≤ K * ‖w‖ ^ γ := fun ℓ => by
    have h0 : P1WiEnd k δ fun p => (fun w => ℓ (v w - v₀)) (expPolar p) - (fun _ : ℝ => (0 : ℝ)) p.2 := by simpa using h ℓ
    obtain ⟨K, hK, h2⟩ := exists_end_decay hk hδ (F := fun w => ℓ (v w - v₀)) (hv.mono fun w hw => ℓ.contDiff.contDiffAt.comp w (hw.sub contDiffAt_const)) (g := fun _ => 0) contDiff_const h0
    refine ⟨K, hK, ?_⟩
    filter_upwards [h2, hv] with w hw hfw him
    obtain ⟨-, a2, a3⟩ := hw him
    have e1 : fderiv ℝ (fun w => ℓ (v w - v₀)) w = ℓ.comp (fderiv ℝ v w) := (ℓ.hasFDerivAt.comp w ((hfw.differentiableAt one_ne_zero).hasFDerivAt.sub_const v₀)).fderiv
    rw [e1] at a2 a3
    refine ⟨a2, le_trans ?_ a3⟩
    rw [deriv_const, sub_zero, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
  obtain ⟨K₁, hK₁, b1⟩ := exists_bound_of_clm hb (p := fun w => w.im ≠ 0) fun ℓ => (h1 ℓ).imp fun K hK => ⟨hK.1, hK.2.mono fun w hw him => (hw him).1⟩
  obtain ⟨K₂, hK₂, b2⟩ := exists_bound_of_clm hb (p := fun w => w.im ≠ 0) fun ℓ => (h1 ℓ).imp fun K hK => ⟨hK.1, hK.2.mono fun w hw him => (hw him).2⟩
  have hD : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContinuousAt (fderiv ℝ v) w := hv.mono fun w hw => (hw.fderiv_right (m := 0) (by simp)).continuousAt
  have c1 := le_of_off_axis (φ := fun w => ‖fderiv ℝ v w w‖) (hD.mono fun w a2 => (a2.clm_apply continuousAt_id).norm) (Eventually.of_forall fun w => continuousAt_rpow_norm K₁ hγ0.le w) b1
  have c2 := le_of_off_axis (φ := fun w => ‖fderiv ℝ v w (Complex.I * w)‖) (hD.mono fun w a2 => (a2.clm_apply (continuousAt_const.mul continuousAt_id)).norm)
    (Eventually.of_forall fun w => continuousAt_rpow_norm K₂ hγ0.le w) b2
  set M := ‖fderiv ℝ T v₀‖ + 1 with hM
  set N := ‖T v₀‖ + 1 with hN
  set L := ‖A.lam (T v₀)‖ + 1 with hL
  have hM0 : 0 ≤ M := by positivity
  have hN0 : 0 ≤ N := by positivity
  have hL0 : 0 ≤ L := by positivity
  have hTc : ∀ᶠ y in 𝓝 v₀, ContDiffAt ℝ 1 T y ∧ ‖fderiv ℝ T y‖ < M ∧ ‖T y‖ < N ∧ ‖A.lam (T y)‖ < L :=
    (hT.eventually (by simp)).and (((hT.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually_lt_const (lt_add_one _)).and
      ((hT.continuousAt.norm.eventually_lt_const (lt_add_one _)).and ((A.continuous_lam.continuousAt.comp hT.continuousAt).norm.eventually_lt_const (lt_add_one _))))
  refine AngBd.of_exponent (C := N + M * K₁ + M * K₂ + L * (M * K₂)) hγ0 (by positivity) ?_
  filter_upwards [hv, ht.eventually hTc, hf, c1, c2, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with w a1 ⟨a2, a3, a4, a5⟩ a6 a7 a8 hw1
  rw [mem_ball_zero_iff] at hw1
  have hp1 : ‖w‖ ^ γ ≤ 1 := Real.rpow_le_one (norm_nonneg _) hw1.le hγ0.le
  have e0 : ∀ z, fderiv ℝ f w z = fderiv ℝ T (v w) (fderiv ℝ v w z) := fun z => by
    rw [a6.fderiv_eq]
    exact congrArg (fun L : ℂ →L[ℝ] V => L z) (fderiv_comp w (a2.differentiableAt one_ne_zero) (a1.differentiableAt one_ne_zero))
  have e1 : ‖fderiv ℝ f w w‖ ≤ M * K₁ * ‖w‖ ^ γ := by
    rw [e0, mul_assoc]; exact ((fderiv ℝ T (v w)).le_opNorm _).trans (mul_le_mul a3.le a7 (norm_nonneg _) hM0)
  have e2 : ‖fderiv ℝ f w (Complex.I * w)‖ ≤ M * K₂ * ‖w‖ ^ γ := by
    rw [e0, mul_assoc]; exact ((fderiv ℝ T (v w)).le_opNorm _).trans (mul_le_mul a3.le a8 (norm_nonneg _) hM0)
  have e3 : |A.lam (f w) (fderiv ℝ f w (Complex.I * w))| ≤ L * (M * K₂) * ‖w‖ ^ γ := by
    rw [a6.self_of_nhds, mul_assoc]; exact ((A.lam _).le_opNorm _).trans (mul_le_mul a5.le e2 (norm_nonneg _) hL0)
  have g1 : 0 ≤ M * K₁ := by positivity
  have g2 : 0 ≤ M * K₂ := by positivity
  have g3 : 0 ≤ L * (M * K₂) := by positivity
  refine ⟨(ContDiffAt.comp (g := T) w a2 a1).congr_of_eventuallyEq a6, ?_, ?_, e1.trans (mul_le_mul_of_nonneg_right (by linarith) (hb w)), (e2.trans (mul_le_of_le_one_right g2 hp1)).trans (by linarith)⟩
  · rw [a6.self_of_nhds]; linarith
  · rw [sub_zero]; exact e3.trans (mul_le_mul_of_nonneg_right (by linarith) (hb w))

/-! ## 3. The correction by the angles -/

/-- `λ - ∑ c_i (x_i dy_i - y_i dx_i)` on `V × ℂ^ι`. -/
def corrPrim {ι : Type} [Fintype ι] (A : AreaPrim V) (c : ι → ℝ) : AreaPrim (V × (ι → ℂ)) :=
  primSub Finset.univ (primPull (ContinuousLinearMap.fst ℝ V (ι → ℂ)) A) c fun i => primPull ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i).comp (ContinuousLinearMap.snd ℝ V (ι → ℂ))) angPrim

theorem corrPrim_lam {ι : Type} [Fintype ι] (c : ι → ℝ) (x v : V × (ι → ℂ)) :
    (corrPrim A c).lam x v = A.lam x.1 v.1 - ∑ i, c i * angPrim.lam (x.2 i) (v.2 i) := by
  simp [corrPrim, primSub, primPull]

theorem corrPrim_om {ι : Type} [Fintype ι] (c : ι → ℝ) (x v w : V × (ι → ℂ)) :
    (corrPrim A c).om x v w = A.om x.1 v.1 w.1 - ∑ i, c i * angPrim.om (x.2 i) (v.2 i) (w.2 i) := by
  simp [corrPrim, primSub, primPull]

/-- **The modified primitive vanishes along the end.** -/
theorem tanBd_corr {ι : Type} [Fintype ι] {c : ι → ℝ} {a : ℝ} {f : ℂ → V} (h : AngBd A a f) {g : ℂ → ι → ℂ}
    (hg : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ 1 g w ∧ ‖g w‖ ≤ 1 ∧ fderiv ℝ g w w = 0 ∧ ‖fderiv ℝ g w (Complex.I * w)‖ ≤ 1 ∧
      ∑ i, c i * angPrim.lam (g w i) (fderiv ℝ g w (Complex.I * w) i) = a) : TanBd (corrPrim A c) fun w => (f w, g w) := by
  obtain ⟨γ, C, h1, h2, h3, h4⟩ := h
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : V × (ι → ℂ)) (max C 1)).exists_bound_of_continuousOn (corrPrim A c).continuous_lam.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : V × (ι → ℂ)) (max C 1)).exists_bound_of_continuousOn (corrPrim A c).cont_om.continuousOn
  set D := max (max C 1) (max M₁ M₂) with hD
  have k1 : C ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have k2 : 1 ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have k3 : M₁ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have k4 : M₂ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨γ, D, h1, h2, h3.trans k1, ?_⟩
  filter_upwards [h4, hg] with w ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩
  have hw : 0 ≤ ‖w‖ ^ γ := by positivity
  have e : ∀ z, fderiv ℝ (fun w => (f w, g w)) w z = (fderiv ℝ f w z, fderiv ℝ g w z) := fun z => by
    rw [((a1.differentiableAt one_ne_zero).hasFDerivAt.prodMk (b1.differentiableAt one_ne_zero).hasFDerivAt).fderiv]; rfl
  have hmem : (f w, g w) ∈ closedBall (0 : V × (ι → ℂ)) (max C 1) := by
    rw [mem_closedBall_zero_iff, Prod.norm_mk]; exact max_le_max a2 b2
  refine ⟨a1.prodMk b1, (hM₁ _ hmem).trans k3, ?_, (hM₂ _ hmem).trans k4, ?_, ?_⟩
  · rw [e, corrPrim_lam]
    simp only [b5]
    exact a3.trans (mul_le_mul_of_nonneg_right k1 hw)
  · rw [e, b3, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    exact a4.trans (mul_le_mul_of_nonneg_right k1 hw)
  · rw [e, Prod.norm_mk]
    exact max_le (a5.trans k1) (b4.trans k2)

end Ang

/-! ## 4. The integral as a sum over the ends -/

section Sum

variable {m : ℕ} {X : NodalSurface m} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable (X) in
/-- Near `x`, off `x`, the map `f` is `C¹`, and `λ(∂_θ f) → c` in a holomorphic coordinate. -/
def AngEnd (A : AreaPrim V) (c : ℝ) (f : X.S → V) (x : X.S) : Prop :=
  ∃ φ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X φ ∧ x ∈ φ.source ∧ φ x = 0 ∧ (∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) 1 f y) ∧ AngBd A c fun w => f (φ.symm w)

/-- A radius for which the disc is small. -/
theorem exists_angle_radius {φ : OpenPartialHomeomorph X.S ℂ} {p : X.S} (hp : p ∈ φ.source) (h0 : φ p = 0) {U : Set X.S} (hU : U ∈ 𝓝 p) :
    ∃ R : ℝ, 0 < R ∧ closedBall (0 : ℂ) (2 * R) ⊆ φ.target ∧ φ.symm '' closedBall (0 : ℂ) (2 * R) ⊆ U := by
  have h1 : (0 : ℂ) ∈ φ.target := h0 ▸ φ.map_source hp
  have h2 : φ.symm 0 = p := h0 ▸ φ.left_inv hp
  have h3 : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ φ.target ∧ φ.symm w ∈ U := (φ.open_target.eventually_mem h1).and ((φ.continuousAt_symm h1).eventually (by rwa [h2]))
  obtain ⟨r, hr, h4⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h3
  refine ⟨r / 2, by positivity, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ two_ne_zero]; exact fun w hw => (h4 hw).1
  · rw [mul_div_cancel₀ _ two_ne_zero]; rintro _ ⟨w, hw, rfl⟩; exact (h4 hw).2

/-- The limit of a punctured neighbourhood under the inverse of a chart. -/
theorem tendsto_symm_of_center {φ : OpenPartialHomeomorph X.S ℂ} {p : X.S} (hp : p ∈ φ.source) (h0 : φ p = 0) : Tendsto φ.symm (𝓝 0) (𝓝 p) := by
  have h1 : (0 : ℂ) ∈ φ.target := h0 ▸ φ.map_source hp
  have h2 := (φ.continuousAt_symm h1).tendsto
  rwa [show φ.symm 0 = p from h0 ▸ φ.left_inv hp] at h2

open Classical in
/-- The angle maps near one of the points. -/
theorem angles_near {ι : Type} [Fintype ι] {c : ι → ℝ} {R : ℝ} (hR : 0 < R) (p : ι) {g : ℂ → ι → ℂ} (hg : ∀ᶠ w in 𝓝[≠] (0 : ℂ), g =ᶠ[𝓝 w] fun w q => if q = p then angMap R w else 0) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ 1 g w ∧ ‖g w‖ ≤ 1 ∧ fderiv ℝ g w w = 0 ∧ ‖fderiv ℝ g w (Complex.I * w)‖ ≤ 1 ∧
      ∑ i, c i * angPrim.lam (g w i) (fderiv ℝ g w (Complex.I * w) i) = c p := by
  filter_upwards [hg, self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hR)] with w h1 hw hwR
  rw [mem_ball_zero_iff] at hwR
  have hw : w ≠ 0 := hw
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hd := ((contDiffAt_angMap R hw).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun (w : ℂ) (q : ι) => if q = p then angMap R w else 0) (ContinuousLinearMap.pi fun q => if q = p then fderiv ℝ (angMap R) w else 0) w := by
    refine hasFDerivAt_pi.2 fun q => ?_
    by_cases hq : q = p
    · simp only [if_pos hq]; exact hd
    · simp only [if_neg hq]; exact hasFDerivAt_const _ _
  have h3 : ∀ z q, fderiv ℝ g w z q = if q = p then fderiv ℝ (angMap R) w z else 0 := fun z q => by
    rw [h1.fderiv_eq, h2.fderiv, ContinuousLinearMap.pi_apply]
    split_ifs <;> rfl
  have h4 : angCut R =ᶠ[𝓝 ‖w‖] fun _ => 1 := by filter_upwards [Iio_mem_nhds hwR] with r' hr' using angCut_one hR (le_of_lt hr')
  have h5 : fderiv ℝ (angMap R) w w = 0 := by rw [fderiv_angMap_radial R hw, h4.deriv_eq, deriv_const, zero_smul]
  have h6 : fderiv ℝ (angMap R) w (Complex.I * w) = ‖w‖⁻¹ • (Complex.I * w) := by rw [fderiv_angMap_angle R hw, angCut_one hR hwR.le, one_div]
  have h7 : g w = fun q => if q = p then angMap R w else 0 := h1.self_of_nhds
  have h8 : angMap R w = ‖w‖⁻¹ • w := angMap_eq hR hwR.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ h1
    refine contDiffAt_pi.2 fun q => ?_
    by_cases hq : q = p
    · simp only [if_pos hq]; exact (contDiffAt_angMap R hw).of_le (by simp)
    · simp only [if_neg hq]; exact contDiffAt_const
  · rw [h7]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun q => ?_
    split_ifs
    · rw [h8, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · simp
  · funext q
    rw [h3, h5]; simp
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun q => ?_
    rw [h3]
    split_ifs
    · rw [h6, norm_smul, norm_inv, norm_norm, norm_mul, Complex.norm_I, one_mul, inv_mul_cancel₀ hn.ne']
    · simp
  · rw [Finset.sum_eq_single p (fun q _ hq => ?_) (fun h => absurd (Finset.mem_univ p) h)]
    · rw [h3, h7]
      simp only [if_true]
      rw [h6, h8]
      have e3 : ∀ (r : ℝ) (z v : ℂ), angPrim.lam (r • z) (r • v) = r ^ 2 * (z.re * v.im - z.im * v.re) := fun r z v => by
        rw [angPrim_lam]; simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
      rw [e3]
      have e2 : w.re * (Complex.I * w).im - w.im * (Complex.I * w).re = ‖w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp
      rw [e2]
      field_simp
    · rw [h3, h7]
      simp [hq]

/-- **The integral of `f*dλ` is `-2π ∑ c_p`**, where `c_p` is the limit of `λ(∂_θ f)` at the point `p`. -/
theorem integral_eq_sum_of_ends (A : AreaPrim V) {f : X.S → V} (P : Finset X.S) (c : X.S → ℝ) (hP : ∀ p ∈ P, AngEnd X A (c p) f p)
    (hf : ∀ z ∉ P, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) 1 f z) (hi : SurfIntegrable X (X.areaHPull A f)) :
    X.surfaceIntegral (X.areaHPull A f) = -(2 * Real.pi) * ∑ p ∈ P, c p := by
  classical
  choose φ hφ h1 h2 h3 h4 using fun p : P => hP p.1 p.2
  have hU : ∀ p : P, (extChartAt 𝓘(ℝ, E2) p.1).source ∩ ((P.erase p.1 : Finset X.S) : Set X.S)ᶜ ∈ 𝓝 p.1 := fun p =>
    inter_mem (extChartAt_source_mem_nhds _) ((P.erase p.1).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))
  choose R hR hR1 hR2 using fun p : P => exists_angle_radius (h1 p) (h2 p) (hU p)
  set h : P → X.S → ℂ := fun p => angAt (φ p) (R p) with hh
  set g : X.S → V × (P → ℂ) := fun z => (f z, fun p => h p z) with hg
  have hint := fun p : P => surfaceIntegral_angle (hφ p) (h1 p) (h2 p) (hR p) (hR1 p) ((hR2 p).trans inter_subset_left)
  have hhs : ∀ p : P, ∀ z, z ≠ p.1 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) 1 (h p) z := fun p z hz => contMDiffAt_angAt (hφ p) (hR p) (hR1 p) (h1 p) (h2 p) hz
  have hgs : ∀ z ∉ P, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V × (P → ℂ)) 1 g z := fun z hz =>
    (hf z hz).prodMk_space (contMDiffAt_pi_space.2 fun p => hhs p z fun he => hz (he ▸ p.2))
  -- the modified primitive vanishes along the ends
  have hz0 : ∀ p : P, (0 : ℂ) ∈ (φ p).target := fun p => h2 p ▸ (φ p).map_source (h1 p)
  have hT : ∀ p ∈ P, TangentEnd X (corrPrim A fun p : P => c p.1) g p := fun p hp => by
    refine ⟨φ ⟨p, hp⟩, hφ _, h1 _, h2 _, ?_, tanBd_corr (ι := P) (c := fun p : P => c p.1) (h4 ⟨p, hp⟩) (angles_near (ι := P) (c := fun p : P => c p.1) (hR ⟨p, hp⟩) (⟨p, hp⟩ : P) ?_)⟩
    · filter_upwards [nhdsWithin_le_nhds ((P.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (show p ∉ ((P.erase p : Finset X.S) : Set X.S) by simp)), self_mem_nhdsWithin] with z hz hzp
      exact hgs z fun h => hz (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hzp, h⟩))
    · have a1 : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ (φ ⟨p, hp⟩).target ∧ ∀ q : P, q ≠ ⟨p, hp⟩ → h q ((φ ⟨p, hp⟩).symm w) = 0 := by
        refine ((φ ⟨p, hp⟩).open_target.eventually_mem (hz0 ⟨p, hp⟩)).and (eventually_all.2 fun q => ?_)
        by_cases hq : q = ⟨p, hp⟩
        · exact Eventually.of_forall fun w h => absurd hq h
        · have a2 : p ∉ (φ q).symm '' closedBall (0 : ℂ) (2 * R q) := fun h => (hR2 q h).2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => hq (Subtype.ext h.symm), hp⟩))
          filter_upwards [(tendsto_symm_of_center (h1 ⟨p, hp⟩) (h2 ⟨p, hp⟩)).eventually ((isClosed_chartDisc (hR1 q)).isOpen_compl.mem_nhds a2)] with w hw _
          exact angAt_eq_zero (hR q) hw
      refine nhdsWithin_le_nhds (a1.eventually_nhds.mono fun w hw => ?_)
      filter_upwards [hw] with w' hw'
      funext q
      by_cases hq : q = ⟨p, hp⟩
      · subst hq
        rw [if_pos rfl]
        exact (angAt_of_mem ((φ _).map_target hw'.1)).trans (by rw [(φ _).right_inv hw'.1])
      · rw [if_neg hq]; exact hw'.2 q hq
  have hS := (stokes_tangentEnds P (corrPrim A fun p : P => c p.1) hT hgs).2
  -- the decomposition
  have hdec : ∀ z ∉ (P : Set X.S), X.areaHPull (corrPrim A fun p : P => c p.1) g z = X.areaHPull A f z + ∑ p : P, (-c p.1) • X.areaHPull angPrim (h p) z := fun z hz => by
    have b1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V × (P → ℂ)) g z := (hgs z hz).mdifferentiableAt one_ne_zero
    have b2 : X.areaMD f z = (ContinuousLinearMap.fst ℝ V (P → ℂ)).comp (X.areaMD g z) :=
      ((ContinuousLinearMap.fst ℝ V (P → ℂ)).hasFDerivAt.hasMFDerivAt.comp z b1.hasMFDerivAt).mfderiv
    have b3 : ∀ p : P, X.areaMD (h p) z = ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : P => ℂ) p).comp (ContinuousLinearMap.snd ℝ V (P → ℂ))).comp (X.areaMD g z) := fun p =>
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : P => ℂ) p).comp (ContinuousLinearMap.snd ℝ V (P → ℂ))).hasFDerivAt.hasMFDerivAt.comp z b1.hasMFDerivAt).mfderiv
    ext a b
    simp only [NodalSurface.areaHPull, ContinuousLinearMap.bilinearComp_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, b2, b3]
    rw [corrPrim_om, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [neg_mul, smul_eq_mul]
    rfl
  have hsum : SurfIntegrable X fun z => ∑ p : P, (-c p.1) • X.areaHPull angPrim (h p) z := SurfIntegrable.finsetSum _ fun p _ => (hint p).1.const_smul _
  rw [surfaceIntegral_congr_finite P.finite_toSet hdec, surfaceIntegral_add hi hsum, surfaceIntegral_finsetSum _ fun p _ => (hint p).1.const_smul _] at hS
  have e : ∀ p : P, X.surfaceIntegral (fun z => (-c p.1) • X.areaHPull angPrim (h p) z) = 2 * Real.pi * c p.1 := fun p => by
    rw [surfaceIntegral_smul, (hint p).2]; ring
  rw [Finset.sum_congr rfl fun p _ => e p, ← Finset.mul_sum, Finset.sum_coe_sort P c] at hS
  linarith

end Sum

/-! ## 5. Extension of the form `λ` -/

section Global

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {l : Form E Q 1}

/-- **A primitive on `V` which extends `λ`**: `e*λ_V = λ` and `u*dλ = (e ∘ u)*dλ_V`. -/
theorem exists_global_prim [CompactSpace Q] [Nonempty Q] (hl : IsSmoothForm l) {e : Q → V} (he : IsProperEmbedding E e) : ∃ A : AreaPrim V,
    (∀ q (v : E), A.lam (e q) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e q : E →L[ℝ] V) v) = l q ![v]) ∧
      ∀ {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {z : X.S}, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u z → pullOm (dForm l) u z = X.areaHPull A (fun y => e (u y)) z := by
  obtain ⟨O, π, hO, a1, a2, a3⟩ := exists_open_retraction he
  have hes : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e := he.contMDiff
  have hπ : ∀ y ∈ O, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ π y := fun y hy => a3.contMDiffAt (hO.mem_nhds hy)
  have hA : IsCompact (range e) := isCompact_range hes.continuous
  have hAO : range e ⊆ O := by rintro _ ⟨q, rfl⟩; exact a1 q
  obtain ⟨K, hK, hAK, hKO⟩ := exists_compact_between hA hO hAO
  obtain ⟨K', hK', hKK', hKO'⟩ := exists_compact_between hK hO hKO
  obtain ⟨χ, h1, h2, h3⟩ := exists_contMDiff_support_eq_eq_one_iff (modelWithCornersSelf ℝ V) (n := ⊤) isOpen_interior hK.isClosed hKK'
  have hχ : ContDiff ℝ ∞ χ := h1.contDiff
  have hχs : tsupport χ ⊆ O := (closure_minimal (h3.1.subset.trans interior_subset) hK'.isClosed).trans hKO'
  set lV : V → V →L[ℝ] ℝ := fun y => χ y • oneL V (pullV π l y) with hlV
  have hs : ContDiff ℝ ∞ lV := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ tsupport χ
    · exact hχ.contDiffAt.smul ((oneL V).contDiff.contDiffAt.comp y (contDiffAt_pullV hl (hπ y (hχs hy))))
    · refine contDiffAt_const (c := (0 : V →L[ℝ] ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp only [hlV, hz, Pi.zero_apply, zero_smul]
  have hnear : ∀ q, lV =ᶠ[𝓝 (e q)] fun y => oneL V (pullV π l y) := fun q => by
    filter_upwards [isOpen_interior.mem_nhds (hAK ⟨q, rfl⟩)] with y hy
    simp only [hlV, (h3.2 y).1 (interior_subset hy), one_smul]
  have hom : ∀ q, (primOf hs).om (e q) = retForm π (dForm l) (e q) := fun q => by
    ext a b
    have hd : DifferentiableAt ℝ (pullV π l) (e q) := (contDiffAt_pullV hl (hπ _ (a1 q))).differentiableAt (by simp)
    have b1 : ∀ a b, fderiv ℝ lV (e q) a b = fderiv ℝ (pullV π l) (e q) a ![b] := fun a b => by
      have b2 : fderiv ℝ lV (e q) = (oneL V).comp (fderiv ℝ (pullV π l) (e q)) := by
        rw [(hnear q).fderiv_eq]; exact ((oneL V).hasFDerivAt.comp _ hd.hasFDerivAt).fderiv
      rw [b2]; exact oneL_apply _ _
    rw [primOf_om, b1, b1, ← extDeriv_one_apply hd, extDeriv_pullV hl (hπ _ (a1 q))]
    exact (twoL_apply _ _ _).symm
  refine ⟨primOf hs, fun q v => ?_, fun {m X u z} hu => ?_⟩
  · have b1 : (primOf hs).lam (e q) = oneL V (pullV π l (e q)) := (hnear q).self_of_nhds
    have b2 : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) π (e q) : V →L[ℝ] E) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e q : E →L[ℝ] V) v) = v := by
      have b3 := ((hπ _ (a1 q)).mdifferentiableAt (by simp)).hasMFDerivAt.comp q ((hes q).mdifferentiableAt (by simp)).hasMFDerivAt
      have b4 : π ∘ e = id := funext a2
      rw [b4] at b3
      exact congrArg (fun L : E →L[ℝ] E => L v) (hasMFDerivAt_unique b3 (hasMFDerivAt_id q))
    rw [b1]
    refine (oneL_apply _ _).trans ((pullV_one _ _ _ _).trans ?_)
    rw [a2]
    exact congrArg (fun x : E => l q ![x]) b2
  · rw [pullOm_eq_formPull hes a2 (hπ _ (a1 _)) hu, formPull, NodalSurface.areaHPull, hom]

end Global

/-! ## 6. The periods -/

section Periods

set_option linter.unusedSectionVars false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {X : NodedSurface} {k : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem deriv_eq_of_smulRight {f : ℝ → V} {D : E →L[ℝ] V} {w : E} {t : ℝ} (h : HasFDerivAt f (D.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight w)) t) : deriv f t = D w := by
  rw [h.hasDerivAt.deriv]; simp

/-- The derivative of a loop in a periodic orbit, read in `V`. -/
theorem lam_deriv_loop {R : PeriodicOrbit E Q} (hR : IsReebOrbit H R) {γ : EmbeddedLoop E Q} (hγ : γ ∈ R.reps) {e : Q → V} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) {A : AreaPrim V}
    (hA : ∀ q (v : E), A.lam (e q) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e q : E →L[ℝ] V) v) = H.lam q ![v]) (ε t : ℝ) :
    A.lam (e (γ.1 ((ε * R.k * t : ℝ) : S¹))) (deriv (fun t : ℝ => e (γ.1 ((ε * R.k * t : ℝ) : S¹))) t) = ε * R.T := by
  set m : ℝ := ε * R.k with hm
  have h1 := IsMIntegralCurveOn.comp_mul (I := 𝓘(ℝ, E)) (γ := fun t : ℝ => γ.1 (t : S¹)) (v := fun q => R.minPeriod • H.reeb q) (s := univ) (hR γ hγ) m t (mem_univ _)
  have e1 : ((fun t : ℝ => γ.1 (t : S¹)) ∘ fun x => x * m) = fun t : ℝ => γ.1 ((m * t : ℝ) : S¹) := by funext t; simp only [comp_apply, mul_comm]
  rw [e1] at h1
  set q := γ.1 ((m * t : ℝ) : S¹) with hq
  set w : E := m • (R.minPeriod • H.reeb q) with hw
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ.1 ((m * t : ℝ) : S¹)) t ((ContinuousLinearMap.id ℝ ℝ).smulRight w) := h1.hasMFDerivAt univ_mem
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun t : ℝ => e (γ.1 ((m * t : ℝ) : S¹))) t ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e q : E →L[ℝ] V).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight w)) :=
    ((he q).mdifferentiableAt (by simp)).hasMFDerivAt.comp t h2
  have h4 : deriv (fun t : ℝ => e (γ.1 ((m * t : ℝ) : S¹))) t = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e q : E →L[ℝ] V) w := by
    exact deriv_eq_of_smulRight (E := E) (V := V) (D := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e q : E →L[ℝ] V)) (w := w) (hasMFDerivAt_iff_hasFDerivAt.1 h3)
  rw [h4, hA]
  have h5 : H.lam q ![w] = m * (R.minPeriod * H.lam q ![H.reeb q]) := by
    rw [← oneL_apply, ← oneL_apply, hw, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [h5, H.lam_reeb, mul_one, hm, PeriodicOrbit.minPeriod]
  have := R.k_pos
  field_simp

/-- **The end at a puncture.** -/
theorem angEnd_of_hasEnd [Nonempty X.S] {δ ε : ℝ} {u : X.S → Q} {x : X.S} {R : PeriodicOrbit E Q} {a : X.S → ℝ} (hε : IsEndSign ε) (hk : 3 ≤ k) (hδ : 0 < δ) (hR : IsReebOrbit H R)
    (ha : ∀ᶠ y in 𝓝[≠] x, ContinuousAt a y) (hu : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y) (h : X.HasEnd k δ ε R a u x) {e : Q → V} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) {A : AreaPrim V}
    (hA : ∀ q (v : E), A.lam (e q) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e q : E →L[ℝ] V) v) = H.lam q ![v]) : AngEnd X.conn A (-(ε * R.T / (2 * Real.pi))) (fun y => e (u y)) x := by
  obtain ⟨φ, hφ, c, γ, hγ, hr⟩ := h.exists_rep hε hδ.le ha (hu.mono fun y hy => hy.continuousAt)
  refine ⟨φ, hφ.holChart, hφ.1, hφ.2.1, hu.mono fun y hy => ((he.of_le (by simp)) _).comp y hy, ?_⟩
  refine angBd_of_loop hk hδ (hφ.contDiffAt_read hu he) (G := fun t => e (γ.1 ((ε * R.k * t : ℝ) : S¹))) ?_ (fun t => by simp only [hε.coe_add_one]) (fun ℓ => ?_) fun t => lam_deriv_loop hR hγ he hA ε t
  · have h1 : ContDiff ℝ ∞ fun t : ℝ => e (γ.1 (t : S¹)) := contMDiff_iff_contDiff.1 (he.comp γ.2.smooth)
    exact (h1.comp (contDiff_const.mul contDiff_id)).of_le (by simp)
  · exact hr.u_cls (fun q => ℓ (e q)) (ℓ.contDiff.contMDiff.comp he)

/-- **The end at a nodal point**: there `λ(∂_θ u) → 0`. -/
theorem angEnd_of_class [Nonempty X.S] {δ : ℝ} {u : X.S → Q} {x : X.S} {e : Q → V} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) (hk : 3 ≤ k) (hδ : 0 < δ) (hu0 : ContinuousAt u x)
    (hu : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y) (h : X.IsClassNear (F := E) k δ u x) (A : AreaPrim V) : AngEnd X.conn A 0 (fun y => e (u y)) x := by
  obtain ⟨φ, s₀, ⟨hφ, hs₀⟩, h1, h2⟩ := h
  set q := u x with hq
  set ψ := extChartAt 𝓘(ℝ, E) q with hψ
  have hut : Tendsto (fun w => u (φ.symm w)) (𝓝[≠] 0) (𝓝 q) := hu0.tendsto.comp (hφ.tendsto_symm.mono_right nhdsWithin_le_nhds)
  have h0t : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  have hsrc : ∀ᶠ w in 𝓝[≠] (0 : ℂ), u (φ.symm w) ∈ ψ.source := hut.eventually (extChartAt_source_mem_nhds q)
  have hv1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ 1 (fun w => ψ (u (φ.symm w))) w := by
    filter_upwards [hφ.tendsto_symm.eventually hu, nhdsWithin_le_nhds (φ.open_target.mem_nhds h0t), hsrc] with w h3 h4 h5
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := ψ) (f := fun w => u (φ.symm w)) w
      (contMDiffAt_extChartAt' (n := 1) ((extChartAt_source 𝓘(ℝ, E) q) ▸ h5)) (h3.comp w ((hφ.holChart.smooth_symm w h4).of_le (by simp))))
  refine ⟨φ, hφ.holChart, hφ.1, hφ.2.1, hu.mono fun y hy => ((he.of_le (by simp)) _).comp y hy, ?_⟩
  have hT : ContDiffAt ℝ 1 (fun v => e (ψ.symm v)) (ψ q) :=
    contMDiffAt_iff_contDiffAt.1 (((he _).comp _ ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt (extChartAt_target_mem_nhds q))).of_le (by simp))
  refine angBd_of_class hk hδ hv1 ((continuousAt_extChartAt q).tendsto.comp hut) (fun ℓ => ?_) hT ?_
  · obtain ⟨s₁, hs₁⟩ := hφ.continuousAt_read (hu.mono fun y hy => hy.continuousAt)
    refine end_of_memH hδ.le (s₀ := s₀) (s₁ := max s₀ s₁) (h2 ℓ) (fun p hp => ?_) fun s t _ => ?_
    · refine ℓ.continuous.continuousAt.comp ((ContinuousAt.comp (g := ψ) ?_ (hs₁ p ((le_max_right _ _).trans hp))).sub continuousAt_const)
      exact continuousAt_extChartAt' (h1 p ((le_max_left _ _).trans hp))
    · simp only [expPolar_add_one]
  · filter_upwards [eventually_punct_nhds hsrc] with w hw
    filter_upwards [hw] with w' hw'
    exact congrArg e (ψ.left_inv hw').symm

variable [T2Space Q] [CompactSpace Q] {P N : Set X.S} {u : X.S → Q}

/-- **`∫_S u*dλ = ∑ ε_x T_x`**, the sum over the punctures, for `ω = dλ`. -/
theorem IsEndMap.integral_eq_periods (hom : H.om = dForm H.lam) (hk : 3 ≤ k) (h : IsEndMap H X k P N u) {ε T : X.S → ℝ}
    (hT : ∀ x ∈ P, ∃ (d : ℝ) (R : PeriodicOrbit E Q) (a : X.S → ℝ), IsEndSign (ε x) ∧ 0 < d ∧ IsReebOrbit H R ∧ (∀ᶠ y in 𝓝[≠] x, ContinuousAt a y) ∧ X.HasEnd k d (ε x) R a u x ∧ R.T = T x) :
    X.surfaceIntegral (pullOm H.om u) = ∑ x ∈ h.finite_P.toFinset, ε x * T x := by
  classical
  rcases isEmpty_or_nonempty X.S with hX | ⟨⟨x₀⟩⟩
  · rw [NodedSurface.surfaceIntegral_of_isEmpty hX, Finset.sum_eq_zero fun x _ => hX.elim x]
  have : Nonempty X.S := ⟨x₀⟩
  have : Nonempty Q := ⟨u x₀⟩
  obtain ⟨m, e, he, he', he''⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := Q)
  have hE : IsProperEmbedding E e := IsProperEmbedding.of_compactSpace he he'.injective he''
  obtain ⟨A, hA1, hA2⟩ := exists_global_prim H.smooth_lam hE
  set F : Finset X.S := h.finite_P.toFinset ∪ h.finite_N.toFinset with hF
  have hmem : ∀ x, x ∈ F ↔ x ∈ P ∨ x ∈ N := fun x => by simp [hF]
  have hsm : ∀ z ∉ F, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u z := fun z hz => h.smooth z (fun a => hz ((hmem z).2 (Or.inl a))) fun a => hz ((hmem z).2 (Or.inr a))
  have e1 : ∀ z ∉ (F : Set X.S), pullOm H.om u z = X.conn.areaHPull A (fun y => e (u y)) z := fun z hz => by
    rw [hom]; exact hA2 (X := X.conn) ((hsm z hz).mdifferentiableAt one_ne_zero)
  have hi : SurfIntegrable X.conn (pullOm H.om u) := h.integrable hk ‹_›
  have key := integral_eq_sum_of_ends (X := X.conn) A (f := fun y => e (u y)) F (fun x => if x ∈ P then -(ε x * T x / (2 * Real.pi)) else 0) (fun x hx => ?_)
    (fun z hz => ((he.of_le (by simp)) _).comp z (hsm z hz)) (hi.congr_finite F.finite_toSet e1)
  · have hsum : -(2 * Real.pi) * ∑ x ∈ F, (if x ∈ P then -(ε x * T x / (2 * Real.pi)) else 0) = ∑ x ∈ h.finite_P.toFinset, ε x * T x := by
      rw [← Finset.sum_filter, show F.filter (fun x => x ∈ P) = h.finite_P.toFinset from by ext x; simp only [Finset.mem_filter, hmem, Set.Finite.mem_toFinset]; tauto, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have := Real.pi_pos
      field_simp
    exact (surfaceIntegral_congr_finite (X := X.conn) F.finite_toSet e1).trans (key.trans hsum)
  · by_cases hxP : x ∈ P
    · obtain ⟨d, R, a, b1, b2, b3, b4, b5, b6⟩ := hT x hxP
      simp only [if_pos hxP, ← b6]
      exact angEnd_of_hasEnd b1 hk b2 b3 b4 (h.eventually_smooth x) b5 he hA1
    · obtain ⟨b1, d, b2, b3⟩ := h.node x hxP (((hmem x).1 hx).resolve_left hxP)
      simp only [if_neg hxP]
      exact angEnd_of_class he hk b2 b1 (h.eventually_smooth x) b3 A

end Periods

end SFT
