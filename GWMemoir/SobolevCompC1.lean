import GWMemoir.SobolevAlgebraCompH

/-!
# Composition with smooth functions is `C^∞` on `H^{k,δ}(ℝ × S¹)`, `k ≥ 3`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3 and §5: the nonlinear
Cauchy–Riemann section is built from compositions `u ↦ G ∘ u` of sections of class
`(3+m, δ_m)` with smooth functions.  `GWMemoir.SobolevAlgebraCompH` gives `compH G u ∈ H^{k,δ}`
(`k ≥ 3`, `δ ≥ 0`, `G 0 = 0`), Lipschitz on balls.  This file proves that it is smooth.

* `dComp G u : H^{k,δ} →L H^{k,δ}`, `h ↦ G'(u) h = G'(0) h + (G' - G'(0))(u) h` (`val_dComp`);
  it is defined for every smooth `G` (the factor `(G' - G'(0)) ∘ u` lies in `H^{k,δ}`).
* **`norm_remainder_le`**: on every ball,
  `‖G ∘ (u + h) - G ∘ u - G'(u) h‖_{k,δ} ≤ C ‖h‖²_{k,δ}`.
* **`hasFDerivAt_compH`**: `u ↦ G ∘ u` is Fréchet differentiable with derivative `dComp G u`;
  **`continuous_dComp`**: the derivative is continuous in `u` (operator norm);
  **`contDiff_one_compH`**: `u ↦ G ∘ u` is `C¹`; **`contDiff_compH`**: it is `C^∞`.
* `inclH_compH`, `inclH_dComp`: both commute with the inclusions `H^{k',δ'} → H^{k,δ}`;
  **`hasFDerivAt_compH_incl`**, **`contDiff_compH_incl`**: the map from level `(k+1, δ')` into level
  `(k, δ)`, the form used for sc¹ (`GWMemoir.SobolevCompC1Sc`).

## The argument

The Taylor formula `G(u+h) - G(u) - G'(u)h = h² ∫₀¹ (1-s) G''(u+sh) ds` is used through its
dyadic Riemann sums, which avoids integrals of `H^{k,δ}`-valued functions.  With
`D(v) h = G'(v) h`, set `A₀(v, h) = (D(v) - D(u)) h` and
`A_{n+1}(v, h) = A_n(v, h/2) + A_n(v + h/2, h/2)` (`dyA`).  Since `D` is Lipschitz on balls
(the Lipschitz estimate of `compH` for `G' - G'(0)` and the algebra property),
`‖A_{n+1}(u, h) - A_n(u, h)‖ ≤ K ‖h‖² / 4 / 2ⁿ` (`norm_dyA_succ_sub_le`), so `A_n(u, h)`
converges in `H^{k,δ}` to some `w` with `‖w‖ ≤ K ‖h‖² / 2`.  Pointwise, `A_n(u, h)(x)` is the
scalar sum `sa` and converges to `G(u+h) - G(u) - G'(u)h` at `x` (`tendsto_sa`, from the
one-variable bound `|G(p+q) - G(p) - G'(p) q| ≤ M q²`).  So
`w = G ∘ (u + h) - G ∘ u - D(u) h` (`ae_eq_of_tendsto_Lp`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory Finset
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.SobAlg.CompC1

/-! ## 1. One-variable estimates -/

/-- **Taylor's bound in one variable**: on `[-r, r]`, `|G(p+q) - G(p) - G'(p) q| ≤ M q²`. -/
lemma exists_taylor_bound {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (r : ℝ) : ∃ M, 0 ≤ M ∧
    ∀ p q, |p| ≤ r → |p + q| ≤ r → |G (p + q) - G p - deriv G p * q| ≤ M * q ^ 2 := by
  have hG' : ContDiff ℝ ∞ (deriv G) := hG.iterate_deriv 1
  obtain ⟨L, hL0, hL, -⟩ := exists_lip hG' r
  refine ⟨L, hL0, fun p q hp hpq => ?_⟩
  have hdG := hG.differentiable (by simp)
  set g : ℝ → ℝ := fun t => G (p + t) - deriv G p * t
  have hder : ∀ t ∈ uIcc 0 q, HasDerivWithinAt g (deriv G (p + t) - deriv G p) (uIcc 0 q) t := by
    intro t _
    have h1 : HasDerivAt (fun t => G (p + t)) (deriv G (p + t)) t :=
      HasDerivAt.comp_const_add p t (hdG (p + t)).hasDerivAt
    have h2 : HasDerivAt (fun t => deriv G p * t) (deriv G p) t := by
      simpa using (hasDerivAt_id t).const_mul (deriv G p)
    exact (h1.sub h2).hasDerivWithinAt
  have hmem : ∀ t ∈ uIcc 0 q, |p + t| ≤ r ∧ |t| ≤ |q| := by
    intro t ht
    rw [abs_le] at hp hpq
    rcases le_total 0 q with h | h
    · rw [uIcc_of_le h] at ht
      obtain ⟨h1, h2⟩ := ht
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by
        rw [abs_of_nonneg h1, abs_of_nonneg h]; exact h2⟩
    · rw [uIcc_of_ge h] at ht
      obtain ⟨h1, h2⟩ := ht
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by
        rw [abs_of_nonpos h2, abs_of_nonpos h]; linarith⟩
  have hbd : ∀ t ∈ uIcc 0 q, ‖deriv G (p + t) - deriv G p‖ ≤ L * |q| := by
    intro t ht
    obtain ⟨h1, h2⟩ := hmem t ht
    rw [Real.norm_eq_abs]
    refine (hL _ _ h1 hp).trans ?_
    rw [show p + t - p = t by ring]
    exact mul_le_mul_of_nonneg_left h2 hL0
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_uIcc 0 q)
    left_mem_uIcc right_mem_uIcc
  simp only [g, Real.norm_eq_abs, add_zero, mul_zero, sub_zero] at this
  calc |G (p + q) - G p - deriv G p * q| = |G (p + q) - deriv G p * q - G p| := by ring_nf
    _ ≤ L * |q| * |q| := this
    _ = L * q ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- The scalar dyadic sums: `sa G p₀ 0 p q = (G'(p) - G'(p₀)) q` and
`sa G p₀ (n+1) p q = sa G p₀ n p (q/2) + sa G p₀ n (p + q/2) (q/2)`. -/
def sa (G : ℝ → ℝ) (p0 : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, p, q => (shiftD G p - shiftD G p0) * q
  | n + 1, p, q => sa G p0 n p ((1 / 2 : ℝ) * q) + sa G p0 n (p + (1 / 2 : ℝ) * q) ((1 / 2 : ℝ) * q)

lemma abs_mid_le {p q r : ℝ} (hp : |p| ≤ r) (hpq : |p + q| ≤ r) : |p + 1 / 2 * q| ≤ r := by
  rw [abs_le] at hp hpq ⊢; constructor <;> linarith

lemma abs_sa_sub_le {G : ℝ → ℝ} {M r : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p q, |p| ≤ r → |p + q| ≤ r → |G (p + q) - G p - deriv G p * q| ≤ M * q ^ 2)
    (p0 : ℝ) : ∀ n p q, |p| ≤ r → |p + q| ≤ r →
      |G (p + q) - G p - deriv G p0 * q - sa G p0 n p q| ≤ M * q ^ 2 / 2 ^ n
  | 0, p, q, hp, hpq => by
    simp only [sa, shiftD, pow_zero, div_one]
    have e : G (p + q) - G p - deriv G p0 * q - (deriv G p - deriv G 0 - (deriv G p0 - deriv G 0)) * q =
        G (p + q) - G p - deriv G p * q := by ring
    rw [e]; exact hM p q hp hpq
  | n + 1, p, q, hp, hpq => by
    have hm := abs_mid_le hp hpq
    have h1 := abs_sa_sub_le hM0 hM p0 n p (1 / 2 * q) hp hm
    have h2 := abs_sa_sub_le hM0 hM p0 n (p + 1 / 2 * q) (1 / 2 * q) hm
      (by rw [show p + 1 / 2 * q + 1 / 2 * q = p + q by ring]; exact hpq)
    rw [show p + 1 / 2 * q + 1 / 2 * q = p + q by ring] at h2
    have e : G (p + q) - G p - deriv G p0 * q - sa G p0 (n + 1) p q =
        (G (p + 1 / 2 * q) - G p - deriv G p0 * (1 / 2 * q) - sa G p0 n p (1 / 2 * q)) +
        (G (p + q) - G (p + 1 / 2 * q) - deriv G p0 * (1 / 2 * q) -
          sa G p0 n (p + 1 / 2 * q) (1 / 2 * q)) := by
      simp only [sa]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have e2 : M * q ^ 2 / 2 ^ (n + 1) = M * (1 / 2 * q) ^ 2 / 2 ^ n + M * (1 / 2 * q) ^ 2 / 2 ^ n := by
      rw [pow_succ]; ring
    rw [e2]
    exact add_le_add h1 h2

/-- **The scalar dyadic sums converge to the Taylor remainder**:
`sa G p₀ n p₀ q → G(p₀+q) - G(p₀) - G'(p₀) q`. -/
lemma tendsto_sa {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (p0 q : ℝ) :
    Tendsto (fun n => sa G p0 n p0 q) atTop (𝓝 (G (p0 + q) - G p0 - deriv G p0 * q)) := by
  obtain ⟨M, hM0, hM⟩ := exists_taylor_bound hG (max |p0| |p0 + q|)
  have hb := fun n => abs_sa_sub_le hM0 hM p0 n p0 q (le_max_left _ _) (le_max_right _ _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ => M * q ^ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (M * q ^ 2)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
  rw [Real.norm_eq_abs, abs_sub_comm, one_div_pow, mul_one_div]
  exact hb n

/-! ## 2. The derivative -/

section Deriv

variable {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)

/-- The product of `H^{k,δ}` (`k ≥ 3`) as a continuous bilinear map. -/
def mulB : H k hδ →L[ℝ] H k hδ →L[ℝ] H k hδ :=
  (ContinuousLinearMap.compL ℝ (H k hδ) (H k (add_nonneg hδ hδ)) (H k hδ)
    (inclH hδ (add_nonneg hδ hδ) le_rfl (le_add_of_nonneg_right hδ))).comp
    (mulL hk (by omega) le_rfl hδ hδ)

lemma mulB_apply (u v : H k hδ) : mulB hk hδ u v = mulSelf hk hδ u v := rfl

lemma val_mulB (u v : H k hδ) :
    (H.val (mulB hk hδ u v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => H.val u x * H.val v x :=
  val_mulSelf hk hδ u v

/-- The constant of the product. -/
def Cm (k : ℕ) (δ : ℝ) : ℝ := Real.sqrt (Cprod k δ δ)

lemma Cm_nonneg (k : ℕ) (δ : ℝ) : 0 ≤ Cm k δ := Real.sqrt_nonneg _

lemma norm_mulB_le (u v : H k hδ) : ‖mulB hk hδ u v‖ ≤ Cm k δ * ‖u‖ * ‖v‖ :=
  norm_mulSelf_le hk hδ u v

lemma opNorm_mulB_le (u : H k hδ) : ‖mulB hk hδ u‖ ≤ Cm k δ * ‖u‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Cm_nonneg k δ) (norm_nonneg u))
    (norm_mulB_le hk hδ u)

/-- `(G' - G'(0)) ∘ u ∈ H^{k,δ}`. -/
def dG1 (u : H k hδ) : H k hδ := compH hk hδ (contDiff_shiftD hG) (shiftD_zero G) u

/-- **The derivative** `dComp G u h = G'(u) h = G'(0) h + (G' - G'(0))(u) h`. -/
def dComp (u : H k hδ) : H k hδ →L[ℝ] H k hδ :=
  deriv G 0 • ContinuousLinearMap.id ℝ (H k hδ) + mulB hk hδ (dG1 hk hδ hG u)

lemma dComp_apply (u h : H k hδ) :
    dComp hk hδ hG u h = deriv G 0 • h + mulB hk hδ (dG1 hk hδ hG u) h := rfl

/-- `dComp G u h` represents `G'(u) h`. -/
lemma val_dComp (u h : H k hδ) :
    (H.val (dComp hk hδ hG u h) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => deriv G (H.val u x) * H.val h x := by
  rw [dComp_apply]
  filter_upwards [val_add_ae (deriv G 0 • h) (mulB hk hδ (dG1 hk hδ hG u) h),
    val_smul_ae (deriv G 0) h, val_mulB hk hδ (dG1 hk hδ hG u) h,
    val_compH hk hδ (contDiff_shiftD hG) (shiftD_zero G) u] with x h1 h2 h3 h4
  rw [h1, h2, h3]
  change deriv G 0 • H.val h x + H.val (compH hk hδ (contDiff_shiftD hG) (shiftD_zero G) u) x *
    H.val h x = _
  rw [h4, smul_eq_mul, shiftD]; ring

/-- **The derivative is continuous in `u`**, in the operator norm. -/
theorem continuous_dComp : Continuous (dComp hk hδ hG) :=
  continuous_const.add ((mulB hk hδ).continuous.comp
    (continuous_compH hk hδ (contDiff_shiftD hG) (shiftD_zero G)))

/-- `‖dComp G u - dComp G v‖ ≤ Cm ‖(G'-G'(0))(u) - (G'-G'(0))(v)‖`. -/
lemma norm_dComp_sub_le (u v : H k hδ) :
    ‖dComp hk hδ hG u - dComp hk hδ hG v‖ ≤ Cm k δ * ‖dG1 hk hδ hG u - dG1 hk hδ hG v‖ := by
  have e : dComp hk hδ hG u - dComp hk hδ hG v = mulB hk hδ (dG1 hk hδ hG u - dG1 hk hδ hG v) := by
    rw [map_sub]; simp only [dComp]; abel
  rw [e]; exact opNorm_mulB_le hk hδ _

/-! ## 3. The dyadic sums in `H^{k,δ}` -/

/-- `A₀(v, h) = (D(v) - D(u)) h`, `A_{n+1}(v, h) = A_n(v, h/2) + A_n(v + h/2, h/2)`. -/
def dyA (u : H k hδ) : ℕ → H k hδ → H k hδ → H k hδ
  | 0, v, h => mulB hk hδ (dG1 hk hδ hG v - dG1 hk hδ hG u) h
  | n + 1, v, h => dyA u n v ((1 / 2 : ℝ) • h) + dyA u n (v + (1 / 2 : ℝ) • h) ((1 / 2 : ℝ) • h)

lemma val_dyA (u : H k hδ) : ∀ n v h, (H.val (dyA hk hδ hG u n v h) : ℝ × ℝ → ℝ) =ᵐ[cyl]
    fun x => sa G (H.val u x) n (H.val v x) (H.val h x)
  | 0, v, h => by
    simp only [dyA]
    filter_upwards [val_mulB hk hδ (dG1 hk hδ hG v - dG1 hk hδ hG u) h,
      val_sub_ae (dG1 hk hδ hG v) (dG1 hk hδ hG u),
      val_compH hk hδ (contDiff_shiftD hG) (shiftD_zero G) u,
      val_compH hk hδ (contDiff_shiftD hG) (shiftD_zero G) v] with x h1 h2 h3 h4
    rw [h1, h2]
    change (H.val (compH hk hδ (contDiff_shiftD hG) (shiftD_zero G) v) x -
      H.val (compH hk hδ (contDiff_shiftD hG) (shiftD_zero G) u) x) * H.val h x = _
    rw [h3, h4, sa]
  | n + 1, v, h => by
    simp only [dyA]
    filter_upwards [val_add_ae (dyA hk hδ hG u n v ((1 / 2 : ℝ) • h))
        (dyA hk hδ hG u n (v + (1 / 2 : ℝ) • h) ((1 / 2 : ℝ) • h)),
      val_dyA u n v ((1 / 2 : ℝ) • h), val_dyA u n (v + (1 / 2 : ℝ) • h) ((1 / 2 : ℝ) • h),
      val_smul_ae (1 / 2 : ℝ) h, val_add_ae v ((1 / 2 : ℝ) • h)] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h5, h4, sa, smul_eq_mul]

lemma norm_mid_le {v h : H k hδ} {R : ℝ} (hv : ‖v‖ ≤ R) (hvh : ‖v + h‖ ≤ R) :
    ‖v + (1 / 2 : ℝ) • h‖ ≤ R := by
  have e : v + (1 / 2 : ℝ) • h = (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (v + h) := by module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

lemma mid_add_mid (v h : H k hδ) : v + (1 / 2 : ℝ) • h + (1 / 2 : ℝ) • h = v + h := by module

lemma norm_half (h : H k hδ) : ‖(1 / 2 : ℝ) • h‖ = ‖h‖ / 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring

/-- **The geometric bound** `‖A_{n+1}(v, h) - A_n(v, h)‖ ≤ Cm L ‖h‖² / 4 / 2ⁿ`, for `L` a Lipschitz
constant of `(G' - G'(0)) ∘ ·` on a ball containing `v` and `v + h`. -/
lemma norm_dyA_succ_sub_le (u : H k hδ) {R L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ a b : H k hδ, ‖a‖ ≤ R → ‖b‖ ≤ R →
      ‖dG1 hk hδ hG a - dG1 hk hδ hG b‖ ≤ L * ‖a - b‖) :
    ∀ n (v h : H k hδ), ‖v‖ ≤ R → ‖v + h‖ ≤ R →
      ‖dyA hk hδ hG u (n + 1) v h - dyA hk hδ hG u n v h‖ ≤ Cm k δ * L * ‖h‖ ^ 2 / 4 / 2 ^ n
  | 0, v, h, hv, hvh => by
    have hm := norm_mid_le hδ hv hvh
    have e : dyA hk hδ hG u 1 v h - dyA hk hδ hG u 0 v h =
        mulB hk hδ (dG1 hk hδ hG (v + (1 / 2 : ℝ) • h) - dG1 hk hδ hG v) ((1 / 2 : ℝ) • h) := by
      simp only [dyA, map_sub, map_smul, FunLike.coe_sub, Pi.sub_apply]
      module
    rw [e]
    refine (norm_mulB_le hk hδ _ _).trans ?_
    have h1 := hL _ _ hm hv
    rw [add_sub_cancel_left, norm_half] at h1
    rw [norm_half]
    have hC := Cm_nonneg k δ
    calc Cm k δ * ‖dG1 hk hδ hG (v + (1 / 2 : ℝ) • h) - dG1 hk hδ hG v‖ * (‖h‖ / 2)
        ≤ Cm k δ * (L * (‖h‖ / 2)) * (‖h‖ / 2) := by gcongr
      _ = Cm k δ * L * ‖h‖ ^ 2 / 4 / 2 ^ 0 := by ring
  | n + 1, v, h, hv, hvh => by
    have hm := norm_mid_le hδ hv hvh
    have e : dyA hk hδ hG u (n + 1 + 1) v h - dyA hk hδ hG u (n + 1) v h =
        (dyA hk hδ hG u (n + 1) v ((1 / 2 : ℝ) • h) - dyA hk hδ hG u n v ((1 / 2 : ℝ) • h)) +
        (dyA hk hδ hG u (n + 1) (v + (1 / 2 : ℝ) • h) ((1 / 2 : ℝ) • h) -
          dyA hk hδ hG u n (v + (1 / 2 : ℝ) • h) ((1 / 2 : ℝ) • h)) := by
      have e1 : dyA hk hδ hG u (n + 1 + 1) v h = dyA hk hδ hG u (n + 1) v ((1 / 2 : ℝ) • h) +
          dyA hk hδ hG u (n + 1) (v + (1 / 2 : ℝ) • h) ((1 / 2 : ℝ) • h) := rfl
      have e2 : dyA hk hδ hG u (n + 1) v h = dyA hk hδ hG u n v ((1 / 2 : ℝ) • h) +
          dyA hk hδ hG u n (v + (1 / 2 : ℝ) • h) ((1 / 2 : ℝ) • h) := rfl
      rw [e1, e2]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_dyA_succ_sub_le u hL0 hL n v ((1 / 2 : ℝ) • h) hv hm
    have h2 := norm_dyA_succ_sub_le u hL0 hL n (v + (1 / 2 : ℝ) • h) ((1 / 2 : ℝ) • h) hm
      (by rw [mid_add_mid]; exact hvh)
    rw [norm_half] at h1 h2
    have e2 : Cm k δ * L * ‖h‖ ^ 2 / 4 / 2 ^ (n + 1) =
        Cm k δ * L * (‖h‖ / 2) ^ 2 / 4 / 2 ^ n + Cm k δ * L * (‖h‖ / 2) ^ 2 / 4 / 2 ^ n := by
      rw [pow_succ]; ring
    rw [e2]
    exact add_le_add h1 h2

/-! ## 4. The quadratic remainder estimate and the derivative -/

variable (hG0 : G 0 = 0)

include hG0 in
/-- The limit of the dyadic sums is the remainder `G ∘ (u + h) - G ∘ u - D(u) h`. -/
lemma eq_remainder_of_tendsto (u h w : H k hδ)
    (hw : Tendsto (fun n => dyA hk hδ hG u n u h) atTop (𝓝 w)) :
    w = compH hk hδ hG hG0 (u + h) - compH hk hδ hG hG0 u - dComp hk hδ hG u h := by
  apply valCLM_injective
  refine Lp.ext ?_
  have hL := ae_eq_of_tendsto_Lp (((valCLM k hδ).continuous.tendsto w).comp hw)
    (F := fun n x => sa G (H.val u x) n (H.val u x) (H.val h x))
    (fun n => val_dyA hk hδ hG u n u h)
    (ae_of_all _ fun x => tendsto_sa hG (H.val u x) (H.val h x))
  refine hL.trans ?_
  filter_upwards [val_sub_ae (compH hk hδ hG hG0 (u + h) - compH hk hδ hG hG0 u)
      (dComp hk hδ hG u h),
    val_sub_ae (compH hk hδ hG hG0 (u + h)) (compH hk hδ hG hG0 u),
    val_compH hk hδ hG hG0 (u + h), val_compH hk hδ hG hG0 u, val_add_ae u h,
    val_dComp hk hδ hG u h] with x h1 h2 h3 h4 h5 h6
  change _ = H.val (compH hk hδ hG hG0 (u + h) - compH hk hδ hG hG0 u - dComp hk hδ hG u h) x
  rw [h1, h2, h3, h4, h5, h6]

include hG0 in
/-- **The quadratic remainder estimate**: for every `R` there is `C` with
`‖G ∘ (u + h) - G ∘ u - G'(u) h‖_{k,δ} ≤ C ‖h‖²_{k,δ}` for `‖u‖, ‖h‖ ≤ R`. -/
theorem norm_remainder_le (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ u h : H k hδ, ‖u‖ ≤ R → ‖h‖ ≤ R →
    ‖compH hk hδ hG hG0 (u + h) - compH hk hδ hG hG0 u - dComp hk hδ hG u h‖ ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨L, hL0, hL⟩ := lipschitz_compH hk hδ (contDiff_shiftD hG) (shiftD_zero G) (2 * R)
  refine ⟨Cm k δ * L / 2, by have := Cm_nonneg k δ; positivity, fun u h hu hh => ?_⟩
  have hu2 : ‖u‖ ≤ 2 * R := by linarith [norm_nonneg u]
  have huh : ‖u + h‖ ≤ 2 * R := (norm_add_le u h).trans (by linarith)
  have hgeo : ∀ n, dist (dyA hk hδ hG u n u h) (dyA hk hδ hG u (n + 1) u h) ≤
      (Cm k δ * L * ‖h‖ ^ 2 / 2) / 2 / 2 ^ n := by
    intro n
    rw [dist_comm, dist_eq_norm]
    refine (norm_dyA_succ_sub_le hk hδ hG u hL0 (fun a b ha hb => hL a b ha hb) n u h hu2 huh).trans
      (le_of_eq ?_)
    ring
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hgeo)
  have hd := dist_le_of_le_geometric_two_of_tendsto₀ hgeo hw
  have h0 : dyA hk hδ hG u 0 u h = 0 := by simp [dyA]
  rw [h0, dist_comm, dist_zero_right] at hd
  rw [← eq_remainder_of_tendsto hk hδ hG hG0 u h w hw]
  exact hd.trans (le_of_eq (by ring))

include hG0 in
/-- **`u ↦ G ∘ u` is Fréchet differentiable on `H^{k,δ}`** (`k ≥ 3`), with derivative
`h ↦ G'(u) h`. -/
theorem hasFDerivAt_compH (u : H k hδ) :
    HasFDerivAt (compH hk hδ hG hG0) (dComp hk hδ hG u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨C, hC0, hC⟩ := norm_remainder_le hk hδ hG hG0 (max ‖u‖ 1)
  have hball : Metric.ball (0 : H k hδ) (min 1 (c / (C + 1))) ∈ 𝓝 (0 : H k hδ) :=
    Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [hball] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ max ‖u‖ 1 := (lt_of_lt_of_le hh (min_le_left _ _)).le.trans (le_max_right _ _)
  have hh2 : ‖h‖ ≤ c / (C + 1) := (lt_of_lt_of_le hh (min_le_right _ _)).le
  refine (hC u h (le_max_left _ _) hh1).trans ?_
  have hCh : C * ‖h‖ ≤ c := by
    calc C * ‖h‖ ≤ C * (c / (C + 1)) := mul_le_mul_of_nonneg_left hh2 hC0
      _ ≤ c := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  calc C * ‖h‖ ^ 2 = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hCh (norm_nonneg h)

include hG0 in
theorem differentiable_compH : Differentiable ℝ (compH hk hδ hG hG0) := fun u =>
  (hasFDerivAt_compH hk hδ hG hG0 u).differentiableAt

include hG0 in
/-- `fderiv (G ∘ ·) = dComp G`. -/
theorem fderiv_compH : fderiv ℝ (compH hk hδ hG hG0) = dComp hk hδ hG :=
  funext fun u => (hasFDerivAt_compH hk hδ hG hG0 u).fderiv

include hG0 in
/-- **`u ↦ G ∘ u` is `C¹` on `H^{k,δ}`**, `k ≥ 3`. -/
theorem contDiff_one_compH : ContDiff ℝ 1 (compH hk hδ hG hG0) := by
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨differentiable_compH hk hδ hG hG0, by simp, ?_⟩
  rw [fderiv_compH, contDiff_zero]
  exact continuous_dComp hk hδ hG

end Deriv

/-! ## 5. `C^∞` -/

section Smooth

variable {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ)

theorem contDiff_compH_nat : ∀ n : ℕ, ∀ {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hG0 : G 0 = 0),
    ContDiff ℝ n (compH hk hδ hG hG0)
  | 0, G, hG, hG0 => contDiff_zero.2 (continuous_compH hk hδ hG hG0)
  | n + 1, G, hG, hG0 => by
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨differentiable_compH hk hδ hG hG0, by simp, ?_⟩
    rw [fderiv_compH]
    exact contDiff_const.add ((mulB hk hδ).contDiff.comp
      (contDiff_compH_nat n (contDiff_shiftD hG) (shiftD_zero G)))

/-- **`u ↦ G ∘ u` is `C^∞` on `H^{k,δ}(ℝ × S¹)`**, `k ≥ 3`, `δ ≥ 0`, for `G` smooth with
`G 0 = 0`. -/
theorem contDiff_compH {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hG0 : G 0 = 0) :
    ContDiff ℝ ∞ (compH hk hδ hG hG0) :=
  contDiff_infty.2 fun n => contDiff_compH_nat hk hδ n hG hG0

/-- The derivative `u ↦ dComp G u` is `C^∞` as well. -/
theorem contDiff_dComp {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (dComp hk hδ hG) :=
  contDiff_const.add ((mulB hk hδ).contDiff.comp
    (contDiff_compH hk hδ (contDiff_shiftD hG) (shiftD_zero G)))

end Smooth

/-! ## 6. Compatibility with the inclusions, and the level-wise form -/

section Levels

variable {δ δ' : ℝ} {k k' : ℕ} (hk : 3 ≤ k) (hk' : 3 ≤ k') (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
  (hkk : k ≤ k') (hδδ : δ ≤ δ') {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hG0 : G 0 = 0)

lemma val_inclH (u : H k' hδ') : H.val (inclH hδ hδ' hkk hδδ u) = H.val u := rfl

/-- `G ∘ ·` commutes with the inclusions. -/
theorem inclH_compH (u : H k' hδ') :
    inclH hδ hδ' hkk hδδ (compH hk' hδ' hG hG0 u) = compH hk hδ hG hG0 (inclH hδ hδ' hkk hδδ u) :=
  eq_compH hk hδ hG hG0 (by rw [val_inclH, val_inclH]; exact val_compH hk' hδ' hG hG0 u)

/-- The derivatives commute with the inclusions. -/
theorem inclH_dComp (u h : H k' hδ') :
    inclH hδ hδ' hkk hδδ (dComp hk' hδ' hG u h) =
      dComp hk hδ hG (inclH hδ hδ' hkk hδδ u) (inclH hδ hδ' hkk hδδ h) := by
  apply valCLM_injective
  refine Lp.ext ?_
  change (H.val (inclH hδ hδ' hkk hδδ (dComp hk' hδ' hG u h)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
    H.val (dComp hk hδ hG (inclH hδ hδ' hkk hδδ u) (inclH hδ hδ' hkk hδδ h))
  rw [val_inclH]
  filter_upwards [val_dComp hk' hδ' hG u h,
    val_dComp hk hδ hG (inclH hδ hδ' hkk hδδ u) (inclH hδ hδ' hkk hδδ h)] with x h1 h2
  rw [h1, h2, val_inclH, val_inclH]

/-- **The level-wise form**: `u ↦ G ∘ u` from `H^{k',δ'}` into `H^{k,δ}` (e.g. level `m+1` into
level `m`) is differentiable with derivative `h ↦ G'(u) h`, the operator of the lower level. -/
theorem hasFDerivAt_compH_incl (u : H k' hδ') :
    HasFDerivAt (fun v => compH hk hδ hG hG0 (inclH hδ hδ' hkk hδδ v))
      ((dComp hk hδ hG (inclH hδ hδ' hkk hδδ u)).comp (inclH hδ hδ' hkk hδδ)) u :=
  (hasFDerivAt_compH hk hδ hG hG0 _).comp u (inclH hδ hδ' hkk hδδ).hasFDerivAt

/-- The same derivative, through the upper level: `ι ∘ dComp' u = dComp (ι u) ∘ ι`. -/
theorem inclH_comp_dComp (u : H k' hδ') :
    (inclH hδ hδ' hkk hδδ).comp (dComp hk' hδ' hG u) =
      (dComp hk hδ hG (inclH hδ hδ' hkk hδδ u)).comp (inclH hδ hδ' hkk hδδ) :=
  ContinuousLinearMap.ext fun h => inclH_dComp hk hk' hδ hδ' hkk hδδ hG u h

/-- The map from level `(k', δ')` into level `(k, δ)` is `C^∞`. -/
theorem contDiff_compH_incl :
    ContDiff ℝ ∞ (fun v => compH hk hδ hG hG0 (inclH hδ hδ' hkk hδδ v)) :=
  (contDiff_compH hk hδ hG hG0).comp (inclH hδ hδ' hkk hδδ).contDiff

end Levels

end GWMemoir.SobAlg.CompC1
