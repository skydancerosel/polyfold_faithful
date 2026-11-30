import GWMemoir.SobolevCompNC1J

/-!
# The shifted composition `G(c + r) - G(c)` is jointly `C¹` in `(c, r)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (2), (3)
(pp. 107, 165–169): in the neck the composed map is `c + r` with `c` the asymptotic constant,
which varies with the section, so the composition is needed as a `C¹` map of `(c, r)` jointly.
For `G : ℝⁿ → ℝ` smooth, `k ≥ 3`, `δ ≥ 0` and `Φ(c, r) = G(c + r) - G(c) ∈ H^{k,δ}`
(`sobCompN_compShift`):

* `sobCompNC1J_S G l c r = ∂_l G(c + r) - ∂_l G(c)`; it is continuous in `(c, r)`
  (`sobCompNC1J_continuous_S`), Lipschitz in `c` through the parametric shift
  (`sobCompNC1J_S_eq_shP`, `sobCompNC1J_shP_lip`).
* **The `c`-partial** `ĉ ↦ Σ_l ĉ_l S_l(c, r)` (`sobCompNC1J_Dc`), with the remainder
  `‖Φ(c + ĉ, r) - Φ(c, r) - Σ_l ĉ_l S_l(c, r)‖ ≤ C ‖ĉ‖² ‖r‖` (`sobCompNC1J_remainder_c_le`,
  from Hadamard's lemma), so `sobCompNC1J_hasFDerivAt_c`.
* **Joint `C¹`**: both partials are continuous in `(c, r)` (`sobCompNC1J_continuous_Dc`,
  `sobCompNC1J_continuous_Dr`), so `Φ` is strictly differentiable at every point with derivative
  `(ĉ, r̂) ↦ Σ_l ĉ_l S_l(c, r) + Σ_l ∂_l G(c + r) r̂_l` (`sobCompNC1J_hasStrictFDerivAt`, by
  `hasStrictFDerivAt_uncurry_coprod`) and **`sobCompNC1J_contDiff_one`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory Finset
open Polyfold Polyfold.CylinderSobolev GWMemoir.SobAlg GWMemoir.SobCompN
open GWMemoir.SobAlg.CompC1 (mulB)

noncomputable section

namespace GWMemoir.SobCompNC1

variable {n : ℕ}

/-! ## 1. Hadamard's lemma for `G(p + ĉ) - G(p)` -/

/-- `(q, p) ↦ G(q + p)`. -/
def sobCompNC1J_FG (G : (Fin n → ℝ) → ℝ) (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ := G (z.1 + z.2)

lemma sobCompNC1J_contDiff_FG {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (sobCompNC1J_FG G) :=
  hG.comp (contDiff_fst.add contDiff_snd)

/-- `V_l(q, p) = ∫₀¹ ∂_l G(p + s q) ds`. -/
def sobCompNC1J_V (G : (Fin n → ℝ) → ℝ) (l : Fin n) (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  sobCompNC1J_W (sobCompNC1J_FG G) l ((z.1, 0), z.2)

lemma sobCompNC1J_contDiff_V {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (l : Fin n) :
    ContDiff ℝ ∞ (sobCompNC1J_V G l) :=
  (sobCompNC1J_contDiff_W (sobCompNC1J_contDiff_FG hG) l).comp (by fun_prop)

lemma sobCompNC1J_V_hadamard {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (ĉ p : Fin n → ℝ) :
    G (p + ĉ) - G p = ∑ l, ĉ l * sobCompNC1J_V G l (ĉ, p) := by
  have h := sobCompNC1J_hadamard (sobCompNC1J_contDiff_FG hG) ĉ 0 p
  simp only [sobCompNC1J_FG, zero_add, sub_zero] at h
  rw [add_comm p ĉ]
  exact h

lemma sobCompNC1J_V_zero {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (l : Fin n)
    (p : Fin n → ℝ) : sobCompNC1J_V G l (0, p) = sobCompNC1_pd G l p := by
  simp only [sobCompNC1J_V, sobCompNC1J_W, sub_self, smul_zero, add_zero,
    intervalIntegral.integral_const, sub_zero, one_smul]
  have hd : HasFDerivAt (sobCompNC1J_FG G) ((fderiv ℝ G (0 + p)).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ) +
        ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))) (0, p) :=
    ((hG.differentiable (by simp)) _).hasFDerivAt.comp (0, p) (hasFDerivAt_fst.add hasFDerivAt_snd)
  rw [hd.fderiv]
  simp [sobCompNC1_pd]
  rfl

/-! ## 2. The coefficient blocks `S_l(c, r)` -/

section Blocks

variable {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)

/-- `S_l(c, r) = ∂_l G(c + r) - ∂_l G(c)`. -/
def sobCompNC1J_S (l : Fin n) (c : Fin n → ℝ) (r : Fin n → H k hδ) : H k hδ :=
  sobCompN_compShift hk hδ (sobCompNC1_contDiff_pd hG l) c r

/-- `(q, p) ↦ ∂_l G(q + p)`. -/
def sobCompNC1J_Fpd (G : (Fin n → ℝ) → ℝ) (l : Fin n) (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  sobCompNC1_pd G l (z.1 + z.2)

include hG in
lemma sobCompNC1J_contDiff_Fpd (l : Fin n) : ContDiff ℝ ∞ (sobCompNC1J_Fpd G l) :=
  (sobCompNC1_contDiff_pd hG l).comp (contDiff_fst.add contDiff_snd)

/-- `S_l(c, r)` as the parametric shift of `(q, p) ↦ ∂_l G(q + p)` at `(c, 0)`. -/
lemma sobCompNC1J_S_eq_shP (l : Fin n) (c : Fin n → ℝ) (r : Fin n → H k hδ) :
    sobCompNC1J_S hk hδ hG l c r =
      sobCompNC1J_shP hk hδ (sobCompNC1J_contDiff_Fpd hG l) (c, 0) r := by
  refine (sobCompN_eq_compShift hk hδ (sobCompNC1_contDiff_pd hG l) ?_).symm
  filter_upwards [sobCompNC1J_val_shP hk hδ (sobCompNC1J_contDiff_Fpd hG l) (c, 0) r] with x hx
  rw [hx]
  simp [sobCompNC1J_Fpd]

/-- **`S_l` is continuous in `(c, r)`**. -/
theorem sobCompNC1J_continuous_S (l : Fin n) :
    Continuous fun z : (Fin n → ℝ) × (Fin n → H k hδ) => sobCompNC1J_S hk hδ hG l z.1 z.2 := by
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  obtain ⟨L, hL0, hL⟩ := sobCompN_compShift_lip hk hδ (sobCompNC1_contDiff_pd hG l)
    (‖z0.1‖ + 1) (‖z0.2‖ + 1)
  obtain ⟨C, hC0, hC⟩ := sobCompNC1J_shP_lip hk hδ (sobCompNC1J_contDiff_Fpd hG l)
    (p := n) (‖z0.1‖ + 1) (‖z0.2‖ + 1)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun z : (Fin n → ℝ) × (Fin n → H k hδ) =>
      L * ‖z.2 - z0.2‖ + C * ‖z.1 - z0.1‖ * ‖z0.2‖) (𝓝 z0) (𝓝 0) := by
    have hc : Continuous fun z : (Fin n → ℝ) × (Fin n → H k hδ) =>
        L * ‖z.2 - z0.2‖ + C * ‖z.1 - z0.1‖ * ‖z0.2‖ := by fun_prop
    simpa using hc.tendsto z0
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [Metric.closedBall_mem_nhds z0 one_pos] with z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have h1 : ‖z.1 - z0.1‖ ≤ 1 := (norm_fst_le (z - z0)).trans hz
  have h2 : ‖z.2 - z0.2‖ ≤ 1 := (norm_snd_le (z - z0)).trans hz
  have hz1 : ‖z.1‖ ≤ ‖z0.1‖ + 1 := by
    have := norm_le_insert' z.1 z0.1; linarith
  have hz2 : ‖z.2‖ ≤ ‖z0.2‖ + 1 := by
    have := norm_le_insert' z.2 z0.2; linarith
  have h0 : ‖(0 : Fin n → ℝ)‖ ≤ ‖z0.1‖ + 1 := by rw [norm_zero]; positivity
  have e : sobCompNC1J_S hk hδ hG l z.1 z.2 - sobCompNC1J_S hk hδ hG l z0.1 z0.2 =
      (sobCompNC1J_S hk hδ hG l z.1 z.2 - sobCompNC1J_S hk hδ hG l z.1 z0.2) +
      (sobCompNC1J_S hk hδ hG l z.1 z0.2 - sobCompNC1J_S hk hδ hG l z0.1 z0.2) := by abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact hL z.1 hz1 z.2 z0.2 hz2 (by linarith [norm_nonneg z0.2])
  · rw [sobCompNC1J_S_eq_shP, sobCompNC1J_S_eq_shP]
    exact hC z.1 z0.1 0 hz1 (by linarith [norm_nonneg z0.1]) h0 z0.2
      (by linarith [norm_nonneg z0.2])

end Blocks

/-! ## 3. The `c`-partial -/

section Partial

variable {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)

/-- **The `c`-partial** `ĉ ↦ Σ_l ĉ_l S_l(c, r)`. -/
def sobCompNC1J_Dc (c : Fin n → ℝ) (r : Fin n → H k hδ) : (Fin n → ℝ) →L[ℝ] H k hδ :=
  ∑ l, (ContinuousLinearMap.proj l).smulRight (sobCompNC1J_S hk hδ hG l c r)

lemma sobCompNC1J_Dc_apply (c ĉ : Fin n → ℝ) (r : Fin n → H k hδ) :
    sobCompNC1J_Dc hk hδ hG c r ĉ = ∑ l, ĉ l • sobCompNC1J_S hk hδ hG l c r := by
  simp [sobCompNC1J_Dc, _root_.sum_apply]

theorem sobCompNC1J_continuous_Dc :
    Continuous fun z : (Fin n → ℝ) × (Fin n → H k hδ) => sobCompNC1J_Dc hk hδ hG z.1 z.2 := by
  refine continuous_finsetSum _ fun l _ => ?_
  exact (ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) (H k hδ)
    (ContinuousLinearMap.proj l)).continuous.comp (sobCompNC1J_continuous_S hk hδ hG l)

include hG in
/-- The pointwise identity behind the `c`-remainder. -/
lemma sobCompNC1J_remainder_pt (c ĉ y : Fin n → ℝ) :
    G (c + ĉ + y) - G (c + ĉ) - (G (c + y) - G c) -
        ∑ l, ĉ l * (sobCompNC1_pd G l (c + y) - sobCompNC1_pd G l c) =
      ∑ l, ĉ l * ((sobCompNC1J_V G l (ĉ, c + y) - sobCompNC1J_V G l (ĉ, c)) -
        (sobCompNC1J_V G l (0, c + y) - sobCompNC1J_V G l (0, c))) := by
  have h1 := sobCompNC1J_V_hadamard hG ĉ (c + y)
  have h2 := sobCompNC1J_V_hadamard hG ĉ c
  have e : G (c + ĉ + y) - G (c + ĉ) - (G (c + y) - G c) =
      (G (c + y + ĉ) - G (c + y)) - (G (c + ĉ) - G c) := by
    rw [show c + ĉ + y = c + y + ĉ by abel]; ring
  rw [e, h1, h2]
  simp only [sobCompNC1J_V_zero hG]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The `c`-remainder as a combination of parametric shifts. -/
lemma sobCompNC1J_remainder_eq (c ĉ : Fin n → ℝ) (r : Fin n → H k hδ) :
    sobCompN_compShift hk hδ hG (c + ĉ) r - sobCompN_compShift hk hδ hG c r -
        sobCompNC1J_Dc hk hδ hG c r ĉ =
      ∑ l, ĉ l • (sobCompNC1J_shP hk hδ (sobCompNC1J_contDiff_V hG l) (ĉ, c) r -
        sobCompNC1J_shP hk hδ (sobCompNC1J_contDiff_V hG l) (0, c) r) := by
  rw [sobCompNC1J_Dc_apply]
  apply valCLM_injective
  refine Lp.ext ?_
  set A := sobCompN_compShift hk hδ hG (c + ĉ) r
  set B := sobCompN_compShift hk hδ hG c r
  set D := ∑ l, ĉ l • sobCompNC1J_S hk hδ hG l c r
  set T := fun l => sobCompNC1J_shP hk hδ (sobCompNC1J_contDiff_V hG l) (ĉ, c) r -
    sobCompNC1J_shP hk hδ (sobCompNC1J_contDiff_V hG l) (0, c) r
  change (H.val (A - B - D) : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val (∑ l, ĉ l • T l)
  filter_upwards [val_sub_ae (A - B) D, val_sub_ae A B,
    sobCompN_val_compShift hk hδ hG (c + ĉ) r, sobCompN_val_compShift hk hδ hG c r,
    sobCompNC1_val_sum_ae (ι := Fin n) hδ Finset.univ fun l => ĉ l • sobCompNC1J_S hk hδ hG l c r,
    ae_all_iff.2 fun l => val_smul_ae (ĉ l) (sobCompNC1J_S hk hδ hG l c r),
    ae_all_iff.2 fun l => sobCompN_val_compShift hk hδ (sobCompNC1_contDiff_pd hG l) c r,
    sobCompNC1_val_sum_ae (ι := Fin n) hδ Finset.univ fun l => ĉ l • T l,
    ae_all_iff.2 fun l => val_smul_ae (ĉ l) (T l),
    ae_all_iff.2 fun l => val_sub_ae
      (sobCompNC1J_shP hk hδ (sobCompNC1J_contDiff_V hG l) (ĉ, c) r)
      (sobCompNC1J_shP hk hδ (sobCompNC1J_contDiff_V hG l) (0, c) r),
    ae_all_iff.2 fun l => sobCompNC1J_val_shP hk hδ (sobCompNC1J_contDiff_V hG l) (ĉ, c) r,
    ae_all_iff.2 fun l => sobCompNC1J_val_shP hk hδ (sobCompNC1J_contDiff_V hG l) (0, c) r]
    with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rw [h1, h2, h3, h4, h5, h8]
  simp only [h6, h9, smul_eq_mul]
  have e7 : ∀ l, H.val (sobCompNC1J_S hk hδ hG l c r) x =
      sobCompNC1_pd G l (c + fun m => H.val (r m) x) - sobCompNC1_pd G l c := fun l => h7 l
  have eT : ∀ l, H.val (T l) x = (sobCompNC1J_V G l (ĉ, c + fun m => H.val (r m) x) -
      sobCompNC1J_V G l (ĉ, c)) - (sobCompNC1J_V G l (0, c + fun m => H.val (r m) x) -
      sobCompNC1J_V G l (0, c)) := fun l => by rw [h10 l, h11 l, h12 l]
  simp only [e7, eT]
  exact sobCompNC1J_remainder_pt hG c ĉ _

/-- **The `c`-remainder is quadratic**: for all `ρ`, `R` there is `C` with
`‖Φ(c + ĉ, r) - Φ(c, r) - Σ_l ĉ_l S_l(c, r)‖ ≤ C ‖ĉ‖² ‖r‖` for `‖c‖, ‖ĉ‖ ≤ ρ`, `‖r‖ ≤ R`. -/
theorem sobCompNC1J_remainder_c_le (ρ R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ c ĉ : Fin n → ℝ, ‖c‖ ≤ ρ →
    ‖ĉ‖ ≤ ρ → ∀ r : Fin n → H k hδ, ‖r‖ ≤ R →
      ‖sobCompN_compShift hk hδ hG (c + ĉ) r - sobCompN_compShift hk hδ hG c r -
        sobCompNC1J_Dc hk hδ hG c r ĉ‖ ≤ C * ‖ĉ‖ ^ 2 * ‖r‖ := by
  choose L hL0 hL using fun l : Fin n =>
    sobCompNC1J_shP_lip hk hδ (sobCompNC1J_contDiff_V hG l) (p := n) ρ R
  refine ⟨∑ l, L l, Finset.sum_nonneg fun l _ => hL0 l, fun c ĉ hc hĉ r hr => ?_⟩
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hc
  rw [sobCompNC1J_remainder_eq]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l, ‖ĉ l • (sobCompNC1J_shP hk hδ (sobCompNC1J_contDiff_V hG l) (ĉ, c) r -
        sobCompNC1J_shP hk hδ (sobCompNC1J_contDiff_V hG l) (0, c) r)‖
      ≤ ∑ l, L l * ‖ĉ‖ ^ 2 * ‖r‖ := Finset.sum_le_sum fun l _ => by
        rw [norm_smul]
        have := hL l ĉ 0 c hĉ (by rw [norm_zero]; exact hρ) hc r hr
        rw [sub_zero] at this
        calc ‖ĉ l‖ * _ ≤ ‖ĉ‖ * (L l * ‖ĉ‖ * ‖r‖) :=
              mul_le_mul (norm_le_pi_norm ĉ l) this (norm_nonneg _) (norm_nonneg _)
          _ = L l * ‖ĉ‖ ^ 2 * ‖r‖ := by ring
    _ = (∑ l, L l) * ‖ĉ‖ ^ 2 * ‖r‖ := by rw [Finset.sum_mul, Finset.sum_mul]

/-- **`c ↦ G(c + r) - G(c)` is differentiable** with derivative `ĉ ↦ Σ_l ĉ_l S_l(c, r)`. -/
theorem sobCompNC1J_hasFDerivAt_c (c : Fin n → ℝ) (r : Fin n → H k hδ) :
    HasFDerivAt (fun c' => sobCompN_compShift hk hδ hG c' r) (sobCompNC1J_Dc hk hδ hG c r) c := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := sobCompNC1J_remainder_c_le hk hδ hG (max ‖c‖ 1) ‖r‖
  have hball : Metric.ball (0 : Fin n → ℝ) (min 1 (ε / (C * ‖r‖ + 1))) ∈ 𝓝 (0 : Fin n → ℝ) :=
    Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [hball] with ĉ hĉ
  rw [Metric.mem_ball, dist_zero_right] at hĉ
  have h1 : ‖ĉ‖ ≤ max ‖c‖ 1 := (lt_of_lt_of_le hĉ (min_le_left _ _)).le.trans (le_max_right _ _)
  have h2 : ‖ĉ‖ ≤ ε / (C * ‖r‖ + 1) := (lt_of_lt_of_le hĉ (min_le_right _ _)).le
  refine (hC c ĉ (le_max_left _ _) h1 r le_rfl).trans ?_
  have hCr : 0 ≤ C * ‖r‖ := by positivity
  have hk' : C * ‖r‖ * ‖ĉ‖ ≤ ε := by
    calc C * ‖r‖ * ‖ĉ‖ ≤ C * ‖r‖ * (ε / (C * ‖r‖ + 1)) := mul_le_mul_of_nonneg_left h2 hCr
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  calc C * ‖ĉ‖ ^ 2 * ‖r‖ = (C * ‖r‖ * ‖ĉ‖) * ‖ĉ‖ := by ring
    _ ≤ ε * ‖ĉ‖ := mul_le_mul_of_nonneg_right hk' (norm_nonneg _)

/-! ## 4. Joint `C¹` -/

/-- The `r`-partial `h ↦ Σ_l ∂_l G(c + r) h_l` is continuous in `(c, r)`. -/
theorem sobCompNC1J_continuous_Dr :
    Continuous fun z : (Fin n → ℝ) × (Fin n → H k hδ) =>
      sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG z.1) z.2 := by
  have e : (fun z : (Fin n → ℝ) × (Fin n → H k hδ) =>
      sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG z.1) z.2) = fun z =>
      ∑ l, (ContinuousLinearMap.compL ℝ (Fin n → H k hδ) (H k hδ) (H k hδ)).flip
        (ContinuousLinearMap.proj l) (sobCompNC1_pd G l z.1 • ContinuousLinearMap.id ℝ (H k hδ) +
          mulB hk hδ (sobCompNC1J_S hk hδ hG l z.1 z.2)) := by
    funext z
    simp only [sobCompNC1_dComp, sobCompNC1_dCompL, sobCompNC1_pd_Gc, add_zero,
      sobCompNC1_dG1_Gc hk hδ hG]
    rfl
  rw [e]
  refine continuous_finsetSum _ fun l _ => (ContinuousLinearMap.continuous _).comp ?_
  exact (((sobCompNC1_contDiff_pd hG l).continuous.comp continuous_fst).smul
    continuous_const).add ((mulB hk hδ).continuous.comp (sobCompNC1J_continuous_S hk hδ hG l))

/-- **`(c, r) ↦ G(c + r) - G(c)` is strictly differentiable** with derivative
`(ĉ, r̂) ↦ Σ_l ĉ_l S_l(c, r) + Σ_l ∂_l G(c + r) r̂_l`. -/
theorem sobCompNC1J_hasStrictFDerivAt (z : (Fin n → ℝ) × (Fin n → H k hδ)) :
    HasStrictFDerivAt (fun z : (Fin n → ℝ) × (Fin n → H k hδ) =>
        sobCompN_compShift hk hδ hG z.1 z.2)
      ((sobCompNC1J_Dc hk hδ hG z.1 z.2).coprod
        (sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG z.1) z.2)) z :=
  hasStrictFDerivAt_uncurry_coprod (f := fun c r => sobCompN_compShift hk hδ hG c r)
    (f₁ := fun c r => sobCompNC1J_Dc hk hδ hG c r)
    (f₂ := fun c r => sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG c) r)
    (Eventually.of_forall fun v => sobCompNC1J_hasFDerivAt_c hk hδ hG v.1 v.2)
    (Eventually.of_forall fun v => sobCompNC1_compShift_hasFDerivAt hk hδ hG v.1 v.2)
    (sobCompNC1J_continuous_Dc hk hδ hG).continuousAt
    (sobCompNC1J_continuous_Dr hk hδ hG).continuousAt

/-- **`(c, r) ↦ G(c + r) - G(c)` is `C¹`** on `ℝⁿ × (H^{k,δ})ⁿ`. -/
theorem sobCompNC1J_contDiff_one :
    ContDiff ℝ 1 (fun z : (Fin n → ℝ) × (Fin n → H k hδ) =>
      sobCompN_compShift hk hδ hG z.1 z.2) := by
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨fun z => (sobCompNC1J_Dc hk hδ hG z.1 z.2).comp (ContinuousLinearMap.fst ℝ _ _) +
      (sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG z.1) z.2).comp
        (ContinuousLinearMap.snd ℝ _ _), ?_, fun z => ?_⟩
  · exact ((sobCompNC1J_continuous_Dc hk hδ hG).clm_comp continuous_const).add
      ((sobCompNC1J_continuous_Dr hk hδ hG).clm_comp continuous_const)
  · exact (sobCompNC1J_hasStrictFDerivAt hk hδ hG z).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v => rfl)

end Partial

end GWMemoir.SobCompNC1
