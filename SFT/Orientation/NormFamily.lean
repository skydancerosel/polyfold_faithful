import SFT.Orientation.StrongFamily2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuity in the norm from the derivative in the parameter

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3: the operators at the points of a segment are compared by multiplications with coefficients which are smooth in the parameter of the segment.

`T_t`, `t ∈ ℝ`, are bounded operators whose values at the points are differentiable in `t`, and the derivatives are the values of operators `T'_t`. If `T'_t v` is continuous in `t` for every `v` and `‖T'_t‖` is locally bounded, then `T_t` is continuous in the norm:
`T_t v - T_{t₀} v = ∫ T'_s v ds`.

* **`continuous_of_strong_deriv`**.
* **`StrongCoeff.continuous_mul`**: the multiplications by `c_t` are continuous in the norm, if `c` and `∂_t c` are families of coefficients (`StrongCoeff`).
* **`EndBdd.map_per`**: near a puncture the map of a building is `G(m, v, x, t')` with `G` smooth and periodic in `t'`; the bounds of the derivatives follow by the chain rule.
-/

set_option autoImplicit false

set_option maxSynthPendingDepth 3

open Topology Filter Set MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Orientation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Continuity in the norm from the derivative in the parameter.** The continuous linear maps `Λ_i` separate the points of `F`, `d/dt Λ_i (T_t v) = Λ_i (T'_t v)`, and `T'` is strongly continuous and locally bounded. -/
theorem continuous_of_strong_deriv {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] [∀ i, CompleteSpace (G i)] (Λ : ∀ i, F →L[ℝ] G i) (sep : ∀ v w, (∀ i, Λ i v = Λ i w) → v = w) {T T' : ℝ → E →L[ℝ] F}
    (hd : ∀ i v t, HasDerivAt (fun t => Λ i (T t v)) (Λ i (T' t v)) t) (hc : ∀ v, Continuous fun t => T' t v) (hb : ∀ t₀, ∃ M, ∀ᶠ t in 𝓝 t₀, ‖T' t‖ ≤ M) : Continuous T := by
  have key : ∀ t₀ t v, T t v - T t₀ v = ∫ s in t₀..t, T' s v := fun t₀ t v => sep _ _ fun i => by
    rw [map_sub, ← (Λ i).intervalIntegral_comp_comm ((hc v).intervalIntegrable _ _)]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd i v s) (((Λ i).continuous.comp (hc v)).intervalIntegrable _ _)).symm
  refine continuous_iff_continuousAt.2 fun t₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  obtain ⟨M, hM⟩ := hb t₀
  obtain ⟨ε, hε, hM'⟩ := Metric.eventually_nhds_iff.1 hM
  have h1 : Tendsto (fun t => |M| * |t - t₀|) (𝓝 t₀) (𝓝 0) := by
    have h2 : Continuous fun t : ℝ => |M| * |t - t₀| := by fun_prop
    simpa using h2.tendsto t₀
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖T t v - T t₀ v‖ ≤ _
  rw [key]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |M| * ‖v‖) fun s hs => ?_).trans (le_of_eq (by ring))
  have h3 : dist s t₀ < ε := by
    have h4 : |s - t₀| ≤ |t - t₀| := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
    rw [Real.dist_eq]; exact h4.trans_lt (by rwa [Metric.mem_ball, Real.dist_eq] at ht)
  exact ((T' s).le_opNorm v).trans (mul_le_mul_of_nonneg_right ((hM' h3).trans (le_abs_self M)) (norm_nonneg _))

/-! ## Bounds near the punctures -/

/-- The derivatives of `p ↦ p.2 - n`. -/
lemma norm_iteratedFDeriv_angle_le (n : ℝ) {i : ℕ} (hi : 1 ≤ i) (p : ℝ × ℝ) : ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => p.2 - n) p‖ ≤ 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have e : fderiv ℝ (fun p : ℝ × ℝ => p.2 - n) = fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ := funext fun p => (hasFDerivAt_snd.sub_const n).fderiv
  rw [← norm_iteratedFDeriv_fderiv, e]
  rcases j with - | j
  · rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]; simp

/-- **The chain rule for functions which are periodic in the angle.** `G(q, τ)` is smooth and has the period `1` in `τ`; the family `f` has values in a compact set. Then all derivatives of `p ↦ G(f_t(p), p.2)` are bounded near the puncture, locally uniformly in `t`. -/
theorem EndBdd.map_per {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] {t₀ : ℝ} {f : ℝ → ℝ × ℝ → U} {G : U × ℝ → V} (hG : ContDiff ℝ ∞ G) (hper : ∀ q τ, G (q, τ + 1) = G (q, τ)) (hf : EndBdd t₀ f) {K : Set U} (hK : IsCompact K)
    {s₁ : ℝ} (hfK : ∀ᶠ t in 𝓝 t₀, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → f t p ∈ K) : EndBdd t₀ fun t p => G (f t p, p.2) := by
  have hperZ : ∀ (n : ℤ) q τ, G (q, τ - n) = G (q, τ) := fun n q τ => by
    have h : Function.Periodic (fun τ => G (q, τ)) 1 := hper q
    simpa using h.sub_int_mul_eq (x := τ) n
  obtain ⟨s₀, h1, h2⟩ := hf
  refine ⟨max s₀ s₁, ?_, fun k => ?_⟩
  · filter_upwards [h1] with t h3 p hp
    exact hG.contDiffAt.comp p ((h3 p ((le_max_left _ _).trans hp)).prodMk contDiffAt_snd)
  · obtain ⟨D, hD1, hD⟩ := EndBdd.bound_le h2 k
    have h3 : ∀ i : ℕ, ∃ C, ∀ x ∈ K ×ˢ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ i G x‖ ≤ C := fun i => (hK.prod isCompact_Icc).exists_bound_of_continuousOn
      (hG.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn
    choose C hC using h3
    refine ⟨k.factorial * (∑ i ∈ Finset.range (k + 1), |C i|) * D ^ k, ?_⟩
    filter_upwards [h1, hfK, hD] with t h3 h4 h5 p hp
    have hp0 := (le_max_left _ _).trans hp
    let n : ℤ := ⌊p.2⌋
    have e : (fun p : ℝ × ℝ => G (f t p, p.2)) = G ∘ fun p : ℝ × ℝ => (f t p, p.2 - (n : ℝ)) := funext fun p => (hperZ n _ _).symm
    have hin : (f t p, p.2 - (n : ℝ)) ∈ K ×ˢ Icc (0 : ℝ) 1 := ⟨h4 p ((le_max_right _ _).trans hp), sub_nonneg.2 (Int.floor_le _), by linarith [Int.lt_floor_add_one p.2]⟩
    have hs : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.2 - (n : ℝ)) p := contDiffAt_snd.sub contDiffAt_const
    rw [e]
    refine norm_iteratedFDeriv_comp_le_at hG.contDiffAt ((h3 p hp0).prodMk hs) k (fun i hi => ?_) fun i hi1 hi => ?_
    · exact (hC i _ hin).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))
    · have h7 : ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => (f t p, p.2 - (n : ℝ))) p‖ ≤ D := by
        rw [iteratedFDeriv_prodMk (h3 p hp0) hs (by exact_mod_cast le_top), ContinuousMultilinearMap.opNorm_prod]
        exact max_le (h5 p hp0 i hi) ((norm_iteratedFDeriv_angle_le _ hi1 p).trans hD1)
      exact h7.trans (le_self_pow₀ hD1 (by omega))

/-! ## Multiplications -/

open NodedSurface EndSystem EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {φ : X.S → OpenPartialHomeomorph X.S ℂ} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']

/-- **The multiplications by `c_t` are continuous in the norm**, on every level, for the maps which vanish at the points of `W`. The coefficients `c_t` and their derivatives `c'_t` in `t` are families of coefficients. -/
theorem StrongCoeff.continuous_mul (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) {c c' : ℝ → X.S → V →L[ℝ] V'} (hc' : StrongCoeff W φ c') (hd : ∀ t, ∀ y ∉ W.pts, HasDerivAt (fun t => c t y) (c' t y) t) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
    {T : ℝ → (W.free.sp V ℓ hℓ) m →L[ℝ] (W.free.sp V' ℓ hℓ) m} (hT : ∀ t v, ∀ y ∉ W.pts, W.free.ev V' hℓ m y (T t v) = c t y (W.free.ev V hℓ m y v)) : Continuous T := by
  choose A hA using fun t => (hc'.isCoeff hφ t).exists_op hℓ
  have hz : ∀ k (w : (W.free.sp V' ℓ hℓ) k), ∀ y ∈ W.pts, W.free.ev V' hℓ k y w = 0 := fun k w y hy => free_zero w hy
  have hb : ∀ k t₀, ∃ M, 0 ≤ M ∧ ∀ᶠ t in 𝓝 t₀, ∀ v, ‖A t k v‖ ≤ M * ‖v‖ := fun k t₀ => by
    obtain ⟨M, h0, hM⟩ := hc'.exists_bound hφ hℓ k t₀
    exact ⟨M, h0, hM.mono fun t ht v => ht v _ fun y _ => hA t k v y⟩
  have hbn : ∀ t₀, ∃ M, ∀ᶠ t in 𝓝 t₀, ‖A t m‖ ≤ M := fun t₀ => by
    obtain ⟨M, h0, hM⟩ := hb m t₀
    exact ⟨M, hM.mono fun t ht => ContinuousLinearMap.opNorm_le_bound _ h0 ht⟩
  have hcc : ∀ y ∉ W.pts, Continuous fun t => c' t y := fun y hy => continuous_iff_continuousAt.2 fun t =>
    (hc'.smooth t y hy).continuousAt.comp (f := fun t => (t, y)) (continuous_id.prodMk continuous_const).continuousAt
  refine continuous_of_strong_deriv (fun y : X.S => W.free.ev V' hℓ m y) (fun v w h => EndSystem.ev_injective h) (T' := fun t => A t m) (fun y v t => ?_) (fun v => ?_) hbn
  · by_cases hy : y ∈ W.pts
    · simp only [hz m _ y hy]; exact hasDerivAt_const _ _
    · simp only [hT _ v y hy, hA]
      exact ((ContinuousLinearMap.apply ℝ V' (W.free.ev V hℓ m y v)).hasFDerivAt.comp_hasDerivAt t (hd t y hy))
  · refine continuous_iff_continuousAt.2 fun t₀ => ?_
    refine strong_of_level (Λ := fun y : X.S => W.free.ev V' hℓ m y) (fun y => (W.free.ev V' hℓ m y).continuous) (fun v w h => EndSystem.ev_injective h) (T := fun t => A t m) (hbn t₀) ?_ (fun y v => ?_) v
    · obtain ⟨M, -, hM⟩ := hb (m + 1) t₀
      exact ⟨M, hM.mono fun t ht v => ⟨A t (m + 1) v, (A t).incl_comm m v, ht v⟩⟩
    · by_cases hy : y ∈ W.pts
      · simp only [hz m _ y hy]; exact continuousAt_const
      · simp only [hA]; exact ((hcc y hy).clm_apply continuous_const).continuousAt

end SFT.Orientation
