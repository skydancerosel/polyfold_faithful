import GWMemoir.SobolevCompC1
import GWMemoir.SobolevCompNH

/-!
# Composition with smooth functions of several variables is `C¹` on `(H^{k,δ})ⁿ`, `k ≥ 3`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (2), (3)
(p. 107) and its proof (pp. 165–166): the correction `P` composes an `ℝⁿ`-valued section with a
smooth matrix function, and parts (2), (3) need this composition to be `C¹`.
`GWMemoir.SobolevCompNH` gives `G(u) = G ∘ (u₁, …, uₙ) ∈ H^{k,δ}` (`sobCompN_compH0`, `k ≥ 3`,
`δ ≥ 0`, `G 0 = 0`), Lipschitz on balls; `GWMemoir.SobolevCompC1` proves the one-variable case
of the statement here.

* `sobCompNC1_dComp G u : (H^{k,δ})ⁿ →L H^{k,δ}`, `h ↦ Σ_l ∂_l G(u) h_l`, with
  `∂_l G(u) = ∂_l G(0) + (∂_l G - ∂_l G(0))(u)` (`sobCompNC1_val_dComp`).
* **`sobCompNC1_norm_remainder_le`**: on every ball,
  `‖G(u + h) - G(u) - Σ_l ∂_l G(u) h_l‖_{k,δ} ≤ C ‖h‖²`.
* **`sobCompNC1_hasFDerivAt`**: `u ↦ G(u)` is Fréchet differentiable with derivative
  `sobCompNC1_dComp G u`; **`sobCompNC1_continuous_dComp`**: the derivative is continuous in `u`
  (operator norm); **`sobCompNC1_contDiff_one`**: `u ↦ G(u)` is `C¹`.

## The argument

As in `GWMemoir.SobolevCompC1`, through dyadic Riemann sums: with `D(v) h = Σ_l ∂_l G(v) h_l`,
`A₀(v, h) = (D(v) - D(u)) h` and `A_{j+1}(v, h) = A_j(v, h/2) + A_j(v + h/2, h/2)`
(`sobCompNC1_dyA`), `‖A_{j+1}(u, h) - A_j(u, h)‖ ≤ n C_m L ‖h‖² / 4 / 2ʲ`
(`sobCompNC1_norm_dyA_succ_sub_le`), so `A_j(u, h)` converges in `H^{k,δ}`; pointwise it is the
scalar sum `sobCompNC1_sa`, which converges to `G(p + q) - G(p) - Σ_l ∂_l G(p) q_l`
(`sobCompNC1_tendsto_sa`, from the Taylor bound `sobCompNC1_taylor` on `ℝⁿ`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory Finset
open Polyfold Polyfold.CylinderSobolev GWMemoir.SobAlg GWMemoir.SobCompN
open GWMemoir.SobAlg.CompC1 (mulB Cm Cm_nonneg norm_mulB_le val_mulB)

noncomputable section

namespace GWMemoir.SobCompNC1

variable {n : ℕ}

/-! ## 1. Several-variable estimates -/

/-- The partial derivative `∂_l G(y)`. -/
def sobCompNC1_pd (G : (Fin n → ℝ) → ℝ) (l : Fin n) (y : Fin n → ℝ) : ℝ :=
  fderiv ℝ G y (fun j => if l = j then 1 else 0)

lemma sobCompNC1_contDiff_pd {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (l : Fin n) :
    ContDiff ℝ ∞ (sobCompNC1_pd G l) :=
  (hG.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- The shifted partial derivative `∂_l G(y) - ∂_l G(0)`. -/
def sobCompNC1_pdS (G : (Fin n → ℝ) → ℝ) (l : Fin n) (y : Fin n → ℝ) : ℝ :=
  sobCompNC1_pd G l y - sobCompNC1_pd G l 0

lemma sobCompNC1_contDiff_pdS {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (l : Fin n) :
    ContDiff ℝ ∞ (sobCompNC1_pdS G l) :=
  (sobCompNC1_contDiff_pd hG l).sub contDiff_const

@[simp] lemma sobCompNC1_pdS_zero (G : (Fin n → ℝ) → ℝ) (l : Fin n) :
    sobCompNC1_pdS G l 0 = 0 := sub_self _

lemma sobCompNC1_fderiv_eq_sum (G : (Fin n → ℝ) → ℝ) (p q : Fin n → ℝ) :
    fderiv ℝ G p q = ∑ l, sobCompNC1_pd G l p * q l := by
  classical
  rw [show fderiv ℝ G p q = (fderiv ℝ G p).toLinearMap q from rfl,
    LinearMap.pi_apply_eq_sum_univ]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 1

/-- **Taylor's bound on `ℝⁿ`**: on the ball of radius `r`,
`|G(p + q) - G(p) - G'(p) q| ≤ M ‖q‖²`. -/
lemma sobCompNC1_taylor {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (r : ℝ) : ∃ M, 0 ≤ M ∧
    ∀ p q : Fin n → ℝ, ‖p‖ ≤ r → ‖p + q‖ ≤ r →
      |G (p + q) - G p - ∑ l, sobCompNC1_pd G l p * q l| ≤ M * ‖q‖ ^ 2 := by
  have hG1 : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (m := ∞) le_rfl
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin n → ℝ) r).exists_bound_of_continuousOn
    (hG1.continuous_fderiv (by simp)).continuousOn
  set B' := max B 0
  have hlip : ∀ y z : Fin n → ℝ, ‖y‖ ≤ r → ‖z‖ ≤ r →
      ‖fderiv ℝ G y - fderiv ℝ G z‖ ≤ B' * ‖y - z‖ := by
    intro y z hy hz
    refine Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hG1.differentiable (by simp)) x) (fun x hx => (hB x hx).trans
        (le_max_left _ _)) (convex_closedBall 0 r) ?_ ?_
    · simpa using hz
    · simpa using hy
  refine ⟨B', le_max_right _ _, fun p q hp hpq => ?_⟩
  have hdG := hG.differentiable (by simp)
  set g : (Fin n → ℝ) → ℝ := fun y => G y - fderiv ℝ G p y
  have hseg : segment ℝ p (p + q) ⊆ Metric.closedBall 0 r :=
    (convex_closedBall (0 : Fin n → ℝ) r).segment_subset (by simpa using hp)
      (by simpa using hpq)
  have hdist : ∀ y ∈ segment ℝ p (p + q), ‖y - p‖ ≤ ‖q‖ := by
    intro y hy
    rw [segment_eq_image'] at hy
    obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hy
    rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  have hgd : ∀ y, DifferentiableAt ℝ g y := fun y =>
    (hdG y).sub (fderiv ℝ G p).differentiableAt
  have hgf : ∀ y, fderiv ℝ g y = fderiv ℝ G y - fderiv ℝ G p := fun y => by
    have := ((hdG y).hasFDerivAt.sub (fderiv ℝ G p).hasFDerivAt).fderiv
    exact this
  have hbd : ∀ y ∈ segment ℝ p (p + q), ‖fderiv ℝ g y‖ ≤ B' * ‖q‖ := by
    intro y hy
    rw [hgf]
    have hy' := hseg hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy'
    exact (hlip y p hy' hp).trans (mul_le_mul_of_nonneg_left (hdist y hy) (le_max_right _ _))
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hgd y) hbd (convex_segment _ _)
    (left_mem_segment ℝ p (p + q)) (right_mem_segment ℝ p (p + q))
  rw [add_sub_cancel_left] at this
  have e : g (p + q) - g p = G (p + q) - G p - ∑ l, sobCompNC1_pd G l p * q l := by
    simp only [g]
    rw [map_add, sobCompNC1_fderiv_eq_sum G p q]; ring
  rw [e, Real.norm_eq_abs] at this
  exact this.trans (le_of_eq (by ring))

/-- The scalar dyadic sums: `sa G p₀ 0 p q = Σ_l (∂_l G(p) - ∂_l G(p₀)) q_l` and
`sa G p₀ (j+1) p q = sa G p₀ j p (q/2) + sa G p₀ j (p + q/2) (q/2)`. -/
def sobCompNC1_sa (G : (Fin n → ℝ) → ℝ) (p0 : Fin n → ℝ) :
    ℕ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | 0, p, q => ∑ l, (sobCompNC1_pdS G l p - sobCompNC1_pdS G l p0) * q l
  | j + 1, p, q => sobCompNC1_sa G p0 j p ((1 / 2 : ℝ) • q) +
      sobCompNC1_sa G p0 j (p + (1 / 2 : ℝ) • q) ((1 / 2 : ℝ) • q)

section Mid

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

lemma sobCompNC1_norm_mid_le {v h : V} {R : ℝ} (hv : ‖v‖ ≤ R) (hvh : ‖v + h‖ ≤ R) :
    ‖v + (1 / 2 : ℝ) • h‖ ≤ R := by
  have e : v + (1 / 2 : ℝ) • h = (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (v + h) := by module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

lemma sobCompNC1_mid_add_mid (v h : V) : v + (1 / 2 : ℝ) • h + (1 / 2 : ℝ) • h = v + h := by
  module

lemma sobCompNC1_norm_half (h : V) : ‖(1 / 2 : ℝ) • h‖ = ‖h‖ / 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring

end Mid

lemma sobCompNC1_abs_sa_sub_le {G : (Fin n → ℝ) → ℝ} {M r : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p q : Fin n → ℝ, ‖p‖ ≤ r → ‖p + q‖ ≤ r →
      |G (p + q) - G p - ∑ l, sobCompNC1_pd G l p * q l| ≤ M * ‖q‖ ^ 2)
    (p0 : Fin n → ℝ) : ∀ j (p q : Fin n → ℝ), ‖p‖ ≤ r → ‖p + q‖ ≤ r →
      |G (p + q) - G p - ∑ l, sobCompNC1_pd G l p0 * q l - sobCompNC1_sa G p0 j p q| ≤
        M * ‖q‖ ^ 2 / 2 ^ j
  | 0, p, q, hp, hpq => by
    simp only [sobCompNC1_sa, sobCompNC1_pdS, pow_zero, div_one]
    have e : ∑ l, sobCompNC1_pd G l p0 * q l + ∑ l, (sobCompNC1_pd G l p -
        sobCompNC1_pd G l 0 - (sobCompNC1_pd G l p0 - sobCompNC1_pd G l 0)) * q l =
        ∑ l, sobCompNC1_pd G l p * q l := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    have e2 : G (p + q) - G p - ∑ l, sobCompNC1_pd G l p0 * q l - ∑ l, (sobCompNC1_pd G l p -
        sobCompNC1_pd G l 0 - (sobCompNC1_pd G l p0 - sobCompNC1_pd G l 0)) * q l =
        G (p + q) - G p - ∑ l, sobCompNC1_pd G l p * q l := by
      rw [← e]; ring
    rw [e2]; exact hM p q hp hpq
  | j + 1, p, q, hp, hpq => by
    have hm := sobCompNC1_norm_mid_le hp hpq
    have h1 := sobCompNC1_abs_sa_sub_le hM0 hM p0 j p ((1 / 2 : ℝ) • q) hp hm
    have h2 := sobCompNC1_abs_sa_sub_le hM0 hM p0 j (p + (1 / 2 : ℝ) • q) ((1 / 2 : ℝ) • q) hm
      (by rw [sobCompNC1_mid_add_mid]; exact hpq)
    rw [sobCompNC1_mid_add_mid] at h2
    rw [sobCompNC1_norm_half] at h1 h2
    have hs : ∑ l, sobCompNC1_pd G l p0 * q l =
        ∑ l, sobCompNC1_pd G l p0 * ((1 / 2 : ℝ) • q) l +
          ∑ l, sobCompNC1_pd G l p0 * ((1 / 2 : ℝ) • q) l := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    have e : G (p + q) - G p - ∑ l, sobCompNC1_pd G l p0 * q l - sobCompNC1_sa G p0 (j + 1) p q =
        (G (p + (1 / 2 : ℝ) • q) - G p - ∑ l, sobCompNC1_pd G l p0 * ((1 / 2 : ℝ) • q) l -
          sobCompNC1_sa G p0 j p ((1 / 2 : ℝ) • q)) +
        (G (p + q) - G (p + (1 / 2 : ℝ) • q) -
          ∑ l, sobCompNC1_pd G l p0 * ((1 / 2 : ℝ) • q) l -
          sobCompNC1_sa G p0 j (p + (1 / 2 : ℝ) • q) ((1 / 2 : ℝ) • q)) := by
      rw [hs]; simp only [sobCompNC1_sa]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have e2 : M * ‖q‖ ^ 2 / 2 ^ (j + 1) =
        M * (‖q‖ / 2) ^ 2 / 2 ^ j + M * (‖q‖ / 2) ^ 2 / 2 ^ j := by
      rw [pow_succ]; ring
    rw [e2]
    exact add_le_add h1 h2

/-- **The scalar dyadic sums converge to the Taylor remainder**:
`sa G p₀ j p₀ q → G(p₀ + q) - G(p₀) - Σ_l ∂_l G(p₀) q_l`. -/
lemma sobCompNC1_tendsto_sa {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (p0 q : Fin n → ℝ) :
    Tendsto (fun j => sobCompNC1_sa G p0 j p0 q) atTop
      (𝓝 (G (p0 + q) - G p0 - ∑ l, sobCompNC1_pd G l p0 * q l)) := by
  obtain ⟨M, hM0, hM⟩ := sobCompNC1_taylor hG (max ‖p0‖ ‖p0 + q‖)
  have hb := fun j => sobCompNC1_abs_sa_sub_le hM0 hM p0 j p0 q (le_max_left _ _)
    (le_max_right _ _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun j : ℕ => M * ‖q‖ ^ 2 * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (M * ‖q‖ ^ 2)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h0
  rw [Real.norm_eq_abs, abs_sub_comm, one_div_pow, mul_one_div]
  exact hb j

/-! ## 2. The derivative -/

section Deriv

variable {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)

/-- The values of a finite sum. -/
lemma sobCompNC1_val_sum_ae {ι : Type*} (s : Finset ι) (f : ι → H k hδ) :
    (H.val (∑ i ∈ s, f i) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => ∑ i ∈ s, H.val (f i) x := by
  classical
  refine Finset.induction_on s (by simp only [Finset.sum_empty]; exact val_zero_ae) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha]
  filter_upwards [val_add_ae (f a) (∑ i ∈ s, f i), ih] with x h1 h2
  rw [h1, h2, Finset.sum_insert ha]

/-- `(∂_l G - ∂_l G(0))(u) ∈ H^{k,δ}`. -/
def sobCompNC1_dG1 (l : Fin n) (u : Fin n → H k hδ) : H k hδ :=
  sobCompN_compH0 hk hδ (sobCompNC1_contDiff_pdS hG l) (sobCompNC1_pdS_zero G l) u

lemma sobCompNC1_val_dG1 (l : Fin n) (u : Fin n → H k hδ) :
    (H.val (sobCompNC1_dG1 hk hδ hG l u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => sobCompNC1_pdS G l (fun m => H.val (u m) x) :=
  sobCompN_val_compH0 hk hδ (sobCompNC1_contDiff_pdS hG l) (sobCompNC1_pdS_zero G l) u

/-- `h ↦ ∂_l G(u) h = ∂_l G(0) h + (∂_l G - ∂_l G(0))(u) h` on `H^{k,δ}`. -/
def sobCompNC1_dCompL (l : Fin n) (u : Fin n → H k hδ) : H k hδ →L[ℝ] H k hδ :=
  sobCompNC1_pd G l 0 • ContinuousLinearMap.id ℝ (H k hδ) +
    mulB hk hδ (sobCompNC1_dG1 hk hδ hG l u)

/-- **The derivative** `h ↦ Σ_l ∂_l G(u) h_l`. -/
def sobCompNC1_dComp (u : Fin n → H k hδ) : (Fin n → H k hδ) →L[ℝ] H k hδ :=
  ∑ l, (ContinuousLinearMap.compL ℝ (Fin n → H k hδ) (H k hδ) (H k hδ)).flip
    (ContinuousLinearMap.proj l) (sobCompNC1_dCompL hk hδ hG l u)

lemma sobCompNC1_dComp_apply (u h : Fin n → H k hδ) :
    sobCompNC1_dComp hk hδ hG u h = ∑ l, sobCompNC1_dCompL hk hδ hG l u (h l) := by
  simp only [sobCompNC1_dComp, _root_.sum_apply]
  rfl

/-- `sobCompNC1_dComp G u h` represents `Σ_l ∂_l G(u) h_l`. -/
lemma sobCompNC1_val_dComp (u h : Fin n → H k hδ) :
    (H.val (sobCompNC1_dComp hk hδ hG u h) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, sobCompNC1_pd G l (fun m => H.val (u m) x) * H.val (h l) x := by
  rw [sobCompNC1_dComp_apply]
  have hl : ∀ l, (H.val (sobCompNC1_dCompL hk hδ hG l u (h l)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => sobCompNC1_pd G l (fun m => H.val (u m) x) * H.val (h l) x := by
    intro l
    have e : sobCompNC1_dCompL hk hδ hG l u (h l) =
        sobCompNC1_pd G l 0 • h l + mulB hk hδ (sobCompNC1_dG1 hk hδ hG l u) (h l) := rfl
    rw [e]
    filter_upwards [val_add_ae (sobCompNC1_pd G l 0 • h l)
        (mulB hk hδ (sobCompNC1_dG1 hk hδ hG l u) (h l)),
      val_smul_ae (sobCompNC1_pd G l 0) (h l), val_mulB hk hδ (sobCompNC1_dG1 hk hδ hG l u) (h l),
      sobCompNC1_val_dG1 hk hδ hG l u] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, smul_eq_mul, sobCompNC1_pdS]; ring
  filter_upwards [sobCompNC1_val_sum_ae (ι := Fin n) hδ Finset.univ _, ae_all_iff.2 hl] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => h2 l

/-- **The derivative is continuous in `u`**, in the operator norm. -/
theorem sobCompNC1_continuous_dComp : Continuous (sobCompNC1_dComp hk hδ hG) := by
  change Continuous fun u => ∑ l, (ContinuousLinearMap.compL ℝ (Fin n → H k hδ) (H k hδ)
    (H k hδ)).flip (ContinuousLinearMap.proj l) (sobCompNC1_dCompL hk hδ hG l u)
  refine continuous_finsetSum _ fun l _ => (ContinuousLinearMap.continuous _).comp ?_
  exact continuous_const.add ((mulB hk hδ).continuous.comp
    (sobCompN_continuous_compH0 hk hδ (sobCompNC1_contDiff_pdS hG l)
      (sobCompNC1_pdS_zero G l)))

/-! ## 3. The dyadic sums in `H^{k,δ}` -/

/-- `A₀(v, h) = (D(v) - D(u)) h`, `A_{j+1}(v, h) = A_j(v, h/2) + A_j(v + h/2, h/2)`. -/
def sobCompNC1_dyA (u : Fin n → H k hδ) :
    ℕ → (Fin n → H k hδ) → (Fin n → H k hδ) → H k hδ
  | 0, v, h => ∑ l, mulB hk hδ (sobCompNC1_dG1 hk hδ hG l v - sobCompNC1_dG1 hk hδ hG l u) (h l)
  | j + 1, v, h => sobCompNC1_dyA u j v ((1 / 2 : ℝ) • h) +
      sobCompNC1_dyA u j (v + (1 / 2 : ℝ) • h) ((1 / 2 : ℝ) • h)

lemma sobCompNC1_val_dyA (u : Fin n → H k hδ) : ∀ j (v h : Fin n → H k hδ),
    (H.val (sobCompNC1_dyA hk hδ hG u j v h) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => sobCompNC1_sa G (fun m => H.val (u m) x) j (fun m => H.val (v m) x)
        (fun m => H.val (h m) x)
  | 0, v, h => by
    simp only [sobCompNC1_dyA]
    filter_upwards [sobCompNC1_val_sum_ae (ι := Fin n) hδ Finset.univ _,
      ae_all_iff.2 fun l => val_mulB hk hδ
        (sobCompNC1_dG1 hk hδ hG l v - sobCompNC1_dG1 hk hδ hG l u) (h l),
      ae_all_iff.2 fun l => val_sub_ae (sobCompNC1_dG1 hk hδ hG l v)
        (sobCompNC1_dG1 hk hδ hG l u),
      ae_all_iff.2 fun l => sobCompNC1_val_dG1 hk hδ hG l u,
      ae_all_iff.2 fun l => sobCompNC1_val_dG1 hk hδ hG l v] with x h1 h2 h3 h4 h5
    rw [h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h2 l, h3 l, h4 l, h5 l]
  | j + 1, v, h => by
    simp only [sobCompNC1_dyA]
    filter_upwards [val_add_ae (sobCompNC1_dyA hk hδ hG u j v ((1 / 2 : ℝ) • h))
        (sobCompNC1_dyA hk hδ hG u j (v + (1 / 2 : ℝ) • h) ((1 / 2 : ℝ) • h)),
      sobCompNC1_val_dyA u j v ((1 / 2 : ℝ) • h),
      sobCompNC1_val_dyA u j (v + (1 / 2 : ℝ) • h) ((1 / 2 : ℝ) • h),
      ae_all_iff.2 fun m => val_smul_ae (1 / 2 : ℝ) (h m),
      ae_all_iff.2 fun m => val_add_ae (v m) ((1 / 2 : ℝ) • h m)] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3]
    have e1 : (fun m => H.val (((1 / 2 : ℝ) • h) m) x) =
        (1 / 2 : ℝ) • fun m => H.val (h m) x := funext fun m => h4 m
    have e2 : (fun m => H.val ((v + (1 / 2 : ℝ) • h) m) x) =
        (fun m => H.val (v m) x) + (1 / 2 : ℝ) • fun m => H.val (h m) x := by
      funext m
      change H.val (v m + (1 / 2 : ℝ) • h m) x = _
      rw [h5 m, h4 m]; rfl
    rw [e1, e2]
    rfl

/-- **The geometric bound** `‖A_{j+1}(v, h) - A_j(v, h)‖ ≤ n C_m L ‖h‖² / 4 / 2ʲ`, for `L` a
Lipschitz constant of the `(∂_l G - ∂_l G(0))(·)` on a ball containing `v` and `v + h`. -/
lemma sobCompNC1_norm_dyA_succ_sub_le (u : Fin n → H k hδ) {R L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ l (a b : Fin n → H k hδ), ‖a‖ ≤ R → ‖b‖ ≤ R →
      ‖sobCompNC1_dG1 hk hδ hG l a - sobCompNC1_dG1 hk hδ hG l b‖ ≤ L * ‖a - b‖) :
    ∀ j (v h : Fin n → H k hδ), ‖v‖ ≤ R → ‖v + h‖ ≤ R →
      ‖sobCompNC1_dyA hk hδ hG u (j + 1) v h - sobCompNC1_dyA hk hδ hG u j v h‖ ≤
        n * Cm k δ * L * ‖h‖ ^ 2 / 4 / 2 ^ j
  | 0, v, h, hv, hvh => by
    have hm := sobCompNC1_norm_mid_le hv hvh
    have hC := Cm_nonneg k δ
    have e : sobCompNC1_dyA hk hδ hG u 1 v h - sobCompNC1_dyA hk hδ hG u 0 v h =
        ∑ l, mulB hk hδ (sobCompNC1_dG1 hk hδ hG l (v + (1 / 2 : ℝ) • h) -
          sobCompNC1_dG1 hk hδ hG l v) (((1 / 2 : ℝ) • h) l) := by
      simp only [sobCompNC1_dyA]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Pi.smul_apply, map_sub, map_smul, sub_apply]
      module
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ l, ‖mulB hk hδ (sobCompNC1_dG1 hk hδ hG l (v + (1 / 2 : ℝ) • h) -
        sobCompNC1_dG1 hk hδ hG l v) (((1 / 2 : ℝ) • h) l)‖ ≤ Cm k δ * L * ‖h‖ ^ 2 / 4 := by
      intro l
      have ha : ‖sobCompNC1_dG1 hk hδ hG l (v + (1 / 2 : ℝ) • h) -
          sobCompNC1_dG1 hk hδ hG l v‖ ≤ L * (‖h‖ / 2) := by
        have := hL l _ _ hm hv
        rwa [add_sub_cancel_left, sobCompNC1_norm_half] at this
      have hb : ‖((1 / 2 : ℝ) • h) l‖ ≤ ‖h‖ / 2 :=
        (norm_le_pi_norm _ l).trans (sobCompNC1_norm_half h).le
      calc _ ≤ Cm k δ * ‖sobCompNC1_dG1 hk hδ hG l (v + (1 / 2 : ℝ) • h) -
            sobCompNC1_dG1 hk hδ hG l v‖ * ‖((1 / 2 : ℝ) • h) l‖ := norm_mulB_le hk hδ _ _
        _ ≤ Cm k δ * (L * (‖h‖ / 2)) * (‖h‖ / 2) := by gcongr
        _ = Cm k δ * L * ‖h‖ ^ 2 / 4 := by ring
    refine (Finset.sum_le_sum fun l _ => hterm l).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  | j + 1, v, h, hv, hvh => by
    have hm := sobCompNC1_norm_mid_le hv hvh
    have e : sobCompNC1_dyA hk hδ hG u (j + 1 + 1) v h - sobCompNC1_dyA hk hδ hG u (j + 1) v h =
        (sobCompNC1_dyA hk hδ hG u (j + 1) v ((1 / 2 : ℝ) • h) -
          sobCompNC1_dyA hk hδ hG u j v ((1 / 2 : ℝ) • h)) +
        (sobCompNC1_dyA hk hδ hG u (j + 1) (v + (1 / 2 : ℝ) • h) ((1 / 2 : ℝ) • h) -
          sobCompNC1_dyA hk hδ hG u j (v + (1 / 2 : ℝ) • h) ((1 / 2 : ℝ) • h)) := by
      have e1 : sobCompNC1_dyA hk hδ hG u (j + 1 + 1) v h =
          sobCompNC1_dyA hk hδ hG u (j + 1) v ((1 / 2 : ℝ) • h) +
          sobCompNC1_dyA hk hδ hG u (j + 1) (v + (1 / 2 : ℝ) • h) ((1 / 2 : ℝ) • h) := rfl
      have e2 : sobCompNC1_dyA hk hδ hG u (j + 1) v h =
          sobCompNC1_dyA hk hδ hG u j v ((1 / 2 : ℝ) • h) +
          sobCompNC1_dyA hk hδ hG u j (v + (1 / 2 : ℝ) • h) ((1 / 2 : ℝ) • h) := rfl
      rw [e1, e2]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := sobCompNC1_norm_dyA_succ_sub_le u hL0 hL j v ((1 / 2 : ℝ) • h) hv hm
    have h2 := sobCompNC1_norm_dyA_succ_sub_le u hL0 hL j (v + (1 / 2 : ℝ) • h)
      ((1 / 2 : ℝ) • h) hm (by rw [sobCompNC1_mid_add_mid]; exact hvh)
    rw [sobCompNC1_norm_half] at h1 h2
    have e2 : n * Cm k δ * L * ‖h‖ ^ 2 / 4 / 2 ^ (j + 1) =
        n * Cm k δ * L * (‖h‖ / 2) ^ 2 / 4 / 2 ^ j +
          n * Cm k δ * L * (‖h‖ / 2) ^ 2 / 4 / 2 ^ j := by
      rw [pow_succ]; ring
    rw [e2]
    exact add_le_add h1 h2

/-! ## 4. The quadratic remainder estimate and the derivative -/

variable (hG0 : G 0 = 0)

include hG0 in
/-- The limit of the dyadic sums is the remainder `G(u + h) - G(u) - D(u) h`. -/
lemma sobCompNC1_eq_remainder_of_tendsto (u h : Fin n → H k hδ) (w : H k hδ)
    (hw : Tendsto (fun j => sobCompNC1_dyA hk hδ hG u j u h) atTop (𝓝 w)) :
    w = sobCompN_compH0 hk hδ hG hG0 (u + h) - sobCompN_compH0 hk hδ hG hG0 u -
      sobCompNC1_dComp hk hδ hG u h := by
  apply valCLM_injective
  refine Lp.ext ?_
  have hL := ae_eq_of_tendsto_Lp (((valCLM k hδ).continuous.tendsto w).comp hw)
    (F := fun j x => sobCompNC1_sa G (fun m => H.val (u m) x) j (fun m => H.val (u m) x)
      (fun m => H.val (h m) x))
    (fun j => sobCompNC1_val_dyA hk hδ hG u j u h)
    (ae_of_all _ fun x => sobCompNC1_tendsto_sa hG (fun m => H.val (u m) x)
      (fun m => H.val (h m) x))
  refine hL.trans ?_
  filter_upwards [val_sub_ae (sobCompN_compH0 hk hδ hG hG0 (u + h) -
      sobCompN_compH0 hk hδ hG hG0 u) (sobCompNC1_dComp hk hδ hG u h),
    val_sub_ae (sobCompN_compH0 hk hδ hG hG0 (u + h)) (sobCompN_compH0 hk hδ hG hG0 u),
    sobCompN_val_compH0 hk hδ hG hG0 (u + h), sobCompN_val_compH0 hk hδ hG hG0 u,
    ae_all_iff.2 fun m => val_add_ae (u m) (h m), sobCompNC1_val_dComp hk hδ hG u h]
    with x h1 h2 h3 h4 h5 h6
  change _ = H.val (sobCompN_compH0 hk hδ hG hG0 (u + h) - sobCompN_compH0 hk hδ hG hG0 u -
    sobCompNC1_dComp hk hδ hG u h) x
  rw [h1, h2, h3, h4, h6]
  have e : (fun m => H.val ((u + h) m) x) =
      (fun m => H.val (u m) x) + fun m => H.val (h m) x := funext fun m => h5 m
  rw [e]

include hG0 in
/-- **The quadratic remainder estimate**: for every `R` there is `C` with
`‖G(u + h) - G(u) - Σ_l ∂_l G(u) h_l‖_{k,δ} ≤ C ‖h‖²` for `‖u‖, ‖h‖ ≤ R`. -/
theorem sobCompNC1_norm_remainder_le (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ u h : Fin n → H k hδ,
    ‖u‖ ≤ R → ‖h‖ ≤ R →
    ‖sobCompN_compH0 hk hδ hG hG0 (u + h) - sobCompN_compH0 hk hδ hG hG0 u -
      sobCompNC1_dComp hk hδ hG u h‖ ≤ C * ‖h‖ ^ 2 := by
  choose L hL0 hL using fun l : Fin n => sobCompN_lipschitz_compH0 hk hδ
    (sobCompNC1_contDiff_pdS hG l) (sobCompNC1_pdS_zero G l) (2 * R)
  set L' := ∑ l, L l
  have hL' : 0 ≤ L' := Finset.sum_nonneg fun l _ => hL0 l
  have hLl : ∀ l (a b : Fin n → H k hδ), ‖a‖ ≤ 2 * R → ‖b‖ ≤ 2 * R →
      ‖sobCompNC1_dG1 hk hδ hG l a - sobCompNC1_dG1 hk hδ hG l b‖ ≤ L' * ‖a - b‖ := by
    intro l a b ha hb
    refine (hL l a b ha hb).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact Finset.single_le_sum (fun l _ => hL0 l) (Finset.mem_univ l)
  have hC := Cm_nonneg k δ
  refine ⟨n * Cm k δ * L' / 2, by positivity, fun u h hu hh => ?_⟩
  have hu2 : ‖u‖ ≤ 2 * R := by linarith [norm_nonneg u]
  have huh : ‖u + h‖ ≤ 2 * R := (norm_add_le u h).trans (by linarith)
  have hgeo : ∀ j, dist (sobCompNC1_dyA hk hδ hG u j u h)
      (sobCompNC1_dyA hk hδ hG u (j + 1) u h) ≤ (n * Cm k δ * L' * ‖h‖ ^ 2 / 2) / 2 / 2 ^ j := by
    intro j
    rw [dist_comm, dist_eq_norm]
    refine (sobCompNC1_norm_dyA_succ_sub_le hk hδ hG u hL' hLl j u h hu2 huh).trans
      (le_of_eq ?_)
    ring
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hgeo)
  have hd := dist_le_of_le_geometric_two_of_tendsto₀ hgeo hw
  have h0 : sobCompNC1_dyA hk hδ hG u 0 u h = 0 := by simp [sobCompNC1_dyA]
  rw [h0, dist_comm, dist_zero_right] at hd
  rw [← sobCompNC1_eq_remainder_of_tendsto hk hδ hG hG0 u h w hw]
  exact hd.trans (le_of_eq (by ring))

include hG0 in
/-- **`u ↦ G(u)` is Fréchet differentiable on `(H^{k,δ})ⁿ`** (`k ≥ 3`), with derivative
`h ↦ Σ_l ∂_l G(u) h_l`. -/
theorem sobCompNC1_hasFDerivAt (u : Fin n → H k hδ) :
    HasFDerivAt (sobCompN_compH0 hk hδ hG hG0) (sobCompNC1_dComp hk hδ hG u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨C, hC0, hC⟩ := sobCompNC1_norm_remainder_le hk hδ hG hG0 (max ‖u‖ 1)
  have hball : Metric.ball (0 : Fin n → H k hδ) (min 1 (c / (C + 1))) ∈
      𝓝 (0 : Fin n → H k hδ) := Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [hball] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ max ‖u‖ 1 :=
    (lt_of_lt_of_le hh (min_le_left _ _)).le.trans (le_max_right _ _)
  have hh2 : ‖h‖ ≤ c / (C + 1) := (lt_of_lt_of_le hh (min_le_right _ _)).le
  refine (hC u h (le_max_left _ _) hh1).trans ?_
  have hCh : C * ‖h‖ ≤ c := by
    calc C * ‖h‖ ≤ C * (c / (C + 1)) := mul_le_mul_of_nonneg_left hh2 hC0
      _ ≤ c := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  calc C * ‖h‖ ^ 2 = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hCh (norm_nonneg h)

include hG0 in
theorem sobCompNC1_differentiable : Differentiable ℝ (sobCompN_compH0 hk hδ hG hG0) := fun u =>
  (sobCompNC1_hasFDerivAt hk hδ hG hG0 u).differentiableAt

include hG0 in
/-- `fderiv G(·) = sobCompNC1_dComp G`. -/
theorem sobCompNC1_fderiv : fderiv ℝ (sobCompN_compH0 hk hδ hG hG0) = sobCompNC1_dComp hk hδ hG :=
  funext fun u => (sobCompNC1_hasFDerivAt hk hδ hG hG0 u).fderiv

include hG0 in
/-- **`u ↦ G(u₁, …, uₙ)` is `C¹` on `(H^{k,δ})ⁿ`**, `k ≥ 3`, `δ ≥ 0`, for `G : ℝⁿ → ℝ` smooth
with `G 0 = 0`. -/
theorem sobCompNC1_contDiff_one : ContDiff ℝ 1 (sobCompN_compH0 hk hδ hG hG0) := by
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨sobCompNC1_differentiable hk hδ hG hG0, by simp, ?_⟩
  rw [sobCompNC1_fderiv, contDiff_zero]
  exact sobCompNC1_continuous_dComp hk hδ hG

end Deriv

end GWMemoir.SobCompNC1
