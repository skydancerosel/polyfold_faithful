import GWMemoir.ScSmoothHatOne
import GWMemoir.LinearModelFredholm

/-!
# The derivative of the shift-rotation in its parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, pp. 49–52.

The shift-rotation `τ_c u(s,t) = u(s - c₁, t - c₂)` (`shH c₁ c₂`) is not differentiable in `c` as a
family of operators on one level `H^{k,δ}`, but it is differentiable from `H^{k+1,δ}` to `H^{k,δ}`:
for `u ∈ H^{k+1,δ}`,
`d/dc τ_c u = -τ_c (c'₁ ∂_s u + c'₂ ∂_t u)` (one derivative in `s` or `t` is spent).

* `shH_toH_taylor`: on test functions the shift is `C²` in the parameter, with an explicit
  second-order bound;
* `shH_sub_eq_integral`: `τ_{c₀ + t e} u - τ_{c₀} u = -∫₀ᵗ τ_{c₀ + r e} (∂_e u) dr` in `H^{k,δ}`,
  for every `u ∈ H^{k+1,δ}` (from the test functions by density);
* `hasDerivAt_shH_s`, `hasDerivAt_shH_t`: the derivatives in `s` and in `t`;
* `hasFDerivAt_apply_of`: the product rule `d(T(c) v(c)) = T'(c) v(c) + T(c) v'(c)` for a
  strongly continuous, locally bounded family `T`;
* `hasFDerivAt_shH`: `c ↦ τ_c u` is differentiable on `ℝ²` from `H^{k+1,δ}` to `H^{k,δ}`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff
open Polyfold Polyfold.CylinderSobolev

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. Algebra of the shifts -/

section Alg

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

lemma shH_comp_shH (a b c e : ℝ) (u : H k hd) :
    shH a b (shH c e u) = shH (a + c) (b + e) u := by
  apply valCLM_injective
  apply Lp.ext
  have hq := (measurePreserving_shT a b).quasiMeasurePreserving
  filter_upwards [val_shH a b (shH c e u), hq.ae_eq_comp (val_shH c e u),
    val_shH (a + c) (b + e) u] with x h1 h2 h3
  simp only [Function.comp] at h2
  rw [h1, h2, h3]
  congr 1
  simp only [shT, rot_rot]
  congr 1; ring

lemma shH_zero_zero (u : H k hd) : shH 0 0 u = u := by
  have := shH_shH (0 : ℝ) 0 u
  rwa [neg_zero, shH_comp_shH, add_zero] at this

lemma dsH_shH (a b : ℝ) (u : H (k + 1) hd) : dsH k hd (shH a b u) = shH a b (dsH k hd u) := by
  apply valCLM_injective
  apply Lp.ext
  have hq := (measurePreserving_shT a b).quasiMeasurePreserving
  filter_upwards [coeFn_dsH (shH a b u), dv_shH a b u (idxS k), val_shH a b (dsH k hd u),
    hq.ae_eq_comp (coeFn_dsH u)] with x h1 h2 h3 h4
  simp only [Function.comp] at h4
  rw [h3]
  change H.val (dsH k hd (shH a b u)) x = H.val (dsH k hd u) (shT a b x)
  rw [h1, h2, h4]

lemma dtH_shH (a b : ℝ) (u : H (k + 1) hd) : dtH k hd (shH a b u) = shH a b (dtH k hd u) := by
  apply valCLM_injective
  apply Lp.ext
  have hq := (measurePreserving_shT a b).quasiMeasurePreserving
  filter_upwards [coeFn_dtH (shH a b u), dv_shH a b u (idxT k), val_shH a b (dtH k hd u),
    hq.ae_eq_comp (coeFn_dtH u)] with x h1 h2 h3 h4
  simp only [Function.comp] at h4
  rw [h3]
  change H.val (dtH k hd (shH a b u)) x = H.val (dtH k hd u) (shT a b x)
  rw [h1, h2, h4]

lemma inclH_shH {m m' : ℕ} {d d' : ℝ} {hd : 0 ≤ d} {hd' : 0 ≤ d'} (hm : m ≤ m') (hdd : d ≤ d')
    (a b : ℝ) (u : H m' hd') :
    inclH hd hd' hm hdd (shH a b u) = shH a b (inclH hd hd' hm hdd u) :=
  valCLM_injective rfl

lemma inclH_mulHL {m m' : ℕ} {d d' : ℝ} {hd : 0 ≤ d} {hd' : 0 ≤ d'} (hm : m ≤ m') (hdd : d ≤ d')
    {χ : ℝ → ℝ} (h1 : Mult m' χ) (h2 : Mult m χ) (u : H m' hd') :
    inclH hd hd' hm hdd (mulHL χ h1 u) = mulHL χ h2 (inclH hd hd' hm hdd u) := by
  apply valCLM_injective
  rw [valCLM_inclH]
  apply Lp.ext
  filter_upwards [val_mulHL χ h1 u, val_mulHL χ h2 (inclH hd hd' hm hdd u)] with x e1 e2
  rw [e1, e2, valCLM_inclH]

lemma inclH_dsH {m : ℕ} {d d' : ℝ} {hd : 0 ≤ d} {hd' : 0 ≤ d'} (hdd : d ≤ d')
    (u : H (m + 1) hd') :
    inclH hd hd' le_rfl hdd (dsH m hd' u) = dsH m hd (inclH hd hd' le_rfl hdd u) :=
  valCLM_injective ((val_dsH_eq (inclH hd hd' le_rfl hdd u) u rfl).symm)

lemma inclH_dtH {m : ℕ} {d d' : ℝ} {hd : 0 ≤ d} {hd' : 0 ≤ d'} (hdd : d ≤ d')
    (u : H (m + 1) hd') :
    inclH hd hd' le_rfl hdd (dtH m hd' u) = dtH m hd (inclH hd hd' le_rfl hdd u) :=
  valCLM_injective ((val_dtH_eq (inclH hd hd' le_rfl hdd u) u rfl).symm)

end Alg

/-! ## 2. Test functions: the shift is twice differentiable in the parameter -/

section Test

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- `|g(y - h e) - g(y) + h ∂_e g(y)| ≤ L h²` for a test function `g` with `∂_e g` a test
function. -/
lemma taylor_dir {g : ℝ × ℝ → ℝ} (hg : IsTest g) (e : ℝ × ℝ)
    (hG : IsTest fun x => fderiv ℝ g x e) :
    ∃ L, 0 ≤ L ∧ ∀ (y : ℝ × ℝ) (h : ℝ),
      |g (y - h • e) - g y + h * fderiv ℝ g y e| ≤ L * h ^ 2 := by
  obtain ⟨L, hL0, hL⟩ := test_lip hG
  refine ⟨L * ‖e‖, by positivity, fun y h => ?_⟩
  have hdiff : Differentiable ℝ g := hg.smooth.differentiable (by simp)
  have hf : ∀ t, HasDerivAt (fun t : ℝ => g (y - t • e) + t * fderiv ℝ g y e)
      (-(fderiv ℝ g (y - t • e) e) + fderiv ℝ g y e) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => y - t • e) (-e) t := by
      have := ((hasDerivAt_id t).smul_const e).const_sub y
      simpa using this
    have h2 := (hdiff (y - t • e)).hasFDerivAt.comp_hasDerivAt t h1
    have h3 := (hasDerivAt_id t).mul_const (fderiv ℝ g y e)
    exact (h2.add h3).congr_deriv (by simp)
  have hb : ∀ t ∈ Metric.closedBall (0 : ℝ) |h|,
      ‖-(fderiv ℝ g (y - t • e) e) + fderiv ℝ g y e‖ ≤ L * ‖e‖ * |h| := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
    rw [Real.norm_eq_abs, neg_add_eq_sub, abs_sub_comm]
    refine (hL (y - t • e) y).trans ?_
    rw [show y - t • e - y = -(t • e) by abel, norm_neg, norm_smul, Real.norm_eq_abs]
    calc L * (|t| * ‖e‖) ≤ L * (|h| * ‖e‖) := by gcongr
      _ = L * ‖e‖ * |h| := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hf t).hasDerivWithinAt) hb
    (convex_closedBall 0 |h|) (Metric.mem_closedBall_self (abs_nonneg h))
    (by simp : h ∈ Metric.closedBall (0 : ℝ) |h|)
  simp only [zero_smul, sub_zero, zero_mul, add_zero, Real.norm_eq_abs] at hmv
  calc |g (y - h • e) - g y + h * fderiv ℝ g y e|
      = |g (y - h • e) + h * fderiv ℝ g y e - g y| := by ring_nf
    _ ≤ L * ‖e‖ * |h| * |h| := hmv
    _ = L * ‖e‖ * h ^ 2 := by rw [mul_assoc (L * ‖e‖), ← sq, sq_abs]

/-- The weighted `L²` norm of the second-order remainder of the shift of a test function. -/
lemma eLpNorm_taylor_le (hd : 0 ≤ d) {g : ℝ × ℝ → ℝ} (hg : IsTest g) (e : ℝ × ℝ)
    (hG : IsTest fun x => fderiv ℝ g x e) (c₀ : ℝ × ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ h : ℝ, |h| ≤ 1 →
      eLpNorm (fun x : ℝ × ℝ => guE d x.1 * (g (x + (-(c₀ + h • e).1, -(c₀ + h • e).2)) -
        g (x + (-c₀.1, -c₀.2)) + h * fderiv ℝ g (x + (-c₀.1, -c₀.2)) e)) 2 cyl ≤
        ENNReal.ofReal (K * h ^ 2) := by
  obtain ⟨S, hS⟩ := hg.bddSupp
  have hS' : ∀ q : ℝ × ℝ, S < |q.1| → g q = 0 := fun q hq => hS q.1 q.2 hq
  obtain ⟨L, hL0, hL⟩ := taylor_dir hg e hG
  set S' := |S| + ‖c₀‖ + ‖e‖ + 1
  obtain ⟨A, hA0, hA⟩ := eLpNorm_le_slab S'
  refine ⟨A * (Real.exp (d * S') * L), by positivity, fun h hh => ?_⟩
  have hpt : ∀ x : ℝ × ℝ, x + (-(c₀ + h • e).1, -(c₀ + h • e).2) = (x + (-c₀.1, -c₀.2)) - h • e :=
    fun x => by ext <;> simp <;> ring
  have hvan : ∀ x : ℝ × ℝ, S' < |x.1| → g (x + (-(c₀ + h • e).1, -(c₀ + h • e).2)) = 0 ∧
      g (x + (-c₀.1, -c₀.2)) = 0 ∧ fderiv ℝ g (x + (-c₀.1, -c₀.2)) = 0 := by
    intro x hx
    have hc1 : |c₀.1| ≤ ‖c₀‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le c₀
    have he1 : |e.1| ≤ ‖e‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le e
    have hhe : |h * e.1| ≤ ‖e‖ := by
      rw [abs_mul]; nlinarith [abs_nonneg h, abs_nonneg e.1]
    have hS1 := le_abs_self S
    have hn1 := norm_nonneg e
    have hn2 := norm_nonneg c₀
    have k1 : S < |(x + (-c₀.1, -c₀.2)).1| := by
      have := abs_sub_abs_le_abs_sub x.1 c₀.1
      simp only [Prod.fst_add, ← sub_eq_add_neg]; linarith
    have k2 : S < |(x + (-(c₀ + h • e).1, -(c₀ + h • e).2)).1| := by
      have := abs_sub_abs_le_abs_sub x.1 (c₀.1 + h * e.1)
      have := abs_add_le c₀.1 (h * e.1)
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ← sub_eq_add_neg]; linarith
    exact ⟨hS' _ k2, hS' _ k1, fderiv_eq_zero_of_bdd hS k1⟩
  rw [show A * (Real.exp (d * S') * L) * h ^ 2 = A * (Real.exp (d * S') * (L * h ^ 2)) by ring]
  refine hA _ _ (by positivity) ?_ (fun x => ?_) (fun x hx => ?_)
  · refine ((measurable_guE d).comp measurable_fst).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable ?_)
    exact ((hg.smooth.continuous.comp (continuous_id.add continuous_const)).sub
      (hg.smooth.continuous.comp (continuous_id.add continuous_const))).add
      (continuous_const.mul (hG.smooth.continuous.comp (continuous_id.add continuous_const)))
  · by_cases hx : S' < |x.1|
    · obtain ⟨e1, e2, e3⟩ := hvan x hx
      rw [e1, e2, e3]
      have hz : |guE d x.1 * (0 - 0 + h * (0 : ℝ × ℝ →L[ℝ] ℝ) e)| = 0 := by simp
      rw [hz]
      positivity
    · rw [abs_mul, abs_of_pos (guE_pos _ _), hpt]
      refine mul_le_mul (show guE d x.1 ≤ Real.exp (d * S') from
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (not_lt.1 hx) hd))
        (hL _ _) (abs_nonneg _) (Real.exp_pos _).le
  · obtain ⟨e1, e2, e3⟩ := hvan x hx
    rw [e1, e2, e3]
    simp

/-- **Second-order bound on test functions**: `τ_{c₀ + h e} φ - τ_{c₀} φ + h τ_{c₀} ∂_e φ = O(h²)`
in `H^{k,δ}`. -/
theorem shH_toH_taylor {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (e : ℝ × ℝ)
    (hG : ∀ {ψ : ℝ × ℝ → ℝ}, IsTest ψ → IsTest fun x => fderiv ℝ ψ x e)
    (hGc : ∀ {ψ : ℝ × ℝ → ℝ}, IsTest ψ → ∀ a b,
      pD a b (fun x => fderiv ℝ ψ x e) = fun x => fderiv ℝ (pD a b ψ) x e)
    (c₀ : ℝ × ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ h : ℝ, |h| ≤ 1 →
      ‖shH (c₀ + h • e).1 (c₀ + h • e).2 (toH k hd hφ) - shH c₀.1 c₀.2 (toH k hd hφ) +
        h • shH c₀.1 c₀.2 (toH k hd (hG hφ))‖ ≤ K * h ^ 2 := by
  have hK : ∀ p : CylinderSobolev.idx k, ∃ K, 0 ≤ K ∧ ∀ h : ℝ, |h| ≤ 1 →
      eLpNorm (fun x : ℝ × ℝ => guE d x.1 *
        (pD p.1.1 p.1.2 φ (x + (-(c₀ + h • e).1, -(c₀ + h • e).2)) -
          pD p.1.1 p.1.2 φ (x + (-c₀.1, -c₀.2)) +
          h * fderiv ℝ (pD p.1.1 p.1.2 φ) (x + (-c₀.1, -c₀.2)) e)) 2 cyl ≤
        ENNReal.ofReal (K * h ^ 2) :=
    fun p => eLpNorm_taylor_le hd (hφ.pD _ _) e (hG (hφ.pD _ _)) c₀
  choose K hK0 hK using hK
  refine ⟨∑ p, K p, Finset.sum_nonneg fun p _ => hK0 p, fun h hh => ?_⟩
  set w := shH (c₀ + h • e).1 (c₀ + h • e).2 (toH k hd hφ) - shH c₀.1 c₀.2 (toH k hd hφ) +
    h • shH c₀.1 c₀.2 (toH k hd (hG hφ))
  have hw : w = (1 : ℝ) • ((1 : ℝ) • toH k hd (hφ.add_const (-(c₀ + h • e).1, -(c₀ + h • e).2)) +
      (-1 : ℝ) • toH k hd (hφ.add_const (-c₀.1, -c₀.2))) +
      h • toH k hd ((hG hφ).add_const (-c₀.1, -c₀.2)) := by
    simp only [w, shH_toH, one_smul, neg_one_smul, ← sub_eq_add_neg]
  have h1 := ofReal_norm_le_guSum w
  have h2 : guSum (guE d) w ≤ ∑ p : CylinderSobolev.idx k, ENNReal.ofReal (K p * h ^ 2) := by
    refine Finset.sum_le_sum fun p _ => ?_
    refine le_of_eq_of_le ?_ (hK p h hh)
    unfold guDv
    refine eLpNorm_congr_ae ?_
    rw [hw]
    filter_upwards [dv_lin (1 : ℝ) h _ (toH k hd ((hG hφ).add_const (-c₀.1, -c₀.2))) p,
      dv_lin (1 : ℝ) (-1 : ℝ) (toH k hd (hφ.add_const (-(c₀ + h • e).1, -(c₀ + h • e).2)))
        (toH k hd (hφ.add_const (-c₀.1, -c₀.2))) p,
      dv_toH_ae (hd := hd) (hφ.add_const (-(c₀ + h • e).1, -(c₀ + h • e).2)) p,
      dv_toH_ae (hd := hd) (hφ.add_const (-c₀.1, -c₀.2)) p,
      dv_toH_ae (hd := hd) ((hG hφ).add_const (-c₀.1, -c₀.2)) p] with x e1 e2 e3 e4 e5
    have e6 := pD_add (fun z => fderiv ℝ φ z e) (-c₀.1, -c₀.2) p.1.1 p.1.2
    rw [e1, e2, e3, e4, e5, pD_add, pD_add, e6, hGc hφ]
    ring
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => by have := hK0 p; positivity),
    ← Finset.sum_mul] at h2
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Finset.sum_nonneg fun p _ => hK0 p) (sq_nonneg _))).1 (h1.trans h2)

/-- On test functions, `t ↦ τ_{c₀ + t e} φ` has the derivative `-τ_{c₀ + t e} ∂_e φ`. -/
theorem hasDerivAt_shH_toH {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (e : ℝ × ℝ)
    (hG : ∀ {ψ : ℝ × ℝ → ℝ}, IsTest ψ → IsTest fun x => fderiv ℝ ψ x e)
    (hGc : ∀ {ψ : ℝ × ℝ → ℝ}, IsTest ψ → ∀ a b,
      pD a b (fun x => fderiv ℝ ψ x e) = fun x => fderiv ℝ (pD a b ψ) x e)
    (c₀ : ℝ × ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => shH (c₀ + t • e).1 (c₀ + t • e).2 (toH k hd hφ))
      (-(shH (c₀ + t₀ • e).1 (c₀ + t₀ • e).2 (toH k hd (hG hφ)))) t₀ := by
  obtain ⟨K, hK0, hK⟩ := shH_toH_taylor (k := k) (hd := hd) hφ e hG hGc (c₀ + t₀ • e)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
    (lt_min one_pos (show 0 < ε / (K + 1) by positivity))] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have e1 : c₀ + (t₀ + h) • e = (c₀ + t₀ • e) + h • e := by rw [add_smul]; abel
  change ‖shH (c₀ + (t₀ + h) • e).1 (c₀ + (t₀ + h) • e).2 (toH k hd hφ) -
    shH (c₀ + t₀ • e).1 (c₀ + t₀ • e).2 (toH k hd hφ) -
    h • -(shH (c₀ + t₀ • e).1 (c₀ + t₀ • e).2 (toH k hd (hG hφ)))‖ ≤ ε * ‖h‖
  rw [e1, smul_neg, sub_neg_eq_add]
  refine (hK h (hh.le.trans (min_le_left _ _))).trans ?_
  have hh2 : |h| < ε / (K + 1) := hh.trans_le (min_le_right _ _)
  have hKh : K * |h| ≤ ε := by
    calc K * |h| ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hh2.le hK0
      _ ≤ ε := by
        rw [mul_div_assoc']
        exact (div_le_iff₀ (by linarith)).2 (by nlinarith)
  rw [Real.norm_eq_abs, ← sq_abs, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hKh (abs_nonneg h)

end Test

/-! ## 3. All of `H^{k+1,δ}`: the fundamental theorem of calculus and density -/

section Dir

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

local notation "ι" => inclH hd hd (Nat.le_succ k) le_rfl

lemma continuous_shH_line (c₀ e : ℝ × ℝ) (Y : H k hd) :
    Continuous fun r : ℝ => shH (c₀ + r • e).1 (c₀ + r • e).2 Y := by
  have h0 : Continuous fun r : ℝ => c₀ + r • e := by fun_prop
  have h1 := (continuous_shH_joint (k := k) (hd := hd)).comp
    (continuous_id.prodMk continuous_const : Continuous fun c : ℝ × ℝ => (c, Y))
  have := h1.comp h0
  exact this

/-- `τ_{c₀ + t e} u - τ_{c₀} u = -∫₀ᵗ τ_{c₀ + r e} (∂_e u) dr` in `H^{k,δ}`, for `u ∈ H^{k+1,δ}`. -/
theorem shH_sub_eq_integral (e : ℝ × ℝ)
    (hG : ∀ {ψ : ℝ × ℝ → ℝ}, IsTest ψ → IsTest fun x => fderiv ℝ ψ x e)
    (hGc : ∀ {ψ : ℝ × ℝ → ℝ}, IsTest ψ → ∀ a b,
      pD a b (fun x => fderiv ℝ ψ x e) = fun x => fderiv ℝ (pD a b ψ) x e)
    (D : H (k + 1) hd →L[ℝ] H k hd)
    (hD : ∀ {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ), D (toH (k + 1) hd hφ) = toH k hd (hG hφ))
    (c₀ : ℝ × ℝ) (X : H (k + 1) hd) (t : ℝ) :
    shH (c₀ + t • e).1 (c₀ + t • e).2 (ι X) - shH c₀.1 c₀.2 (ι X) =
      ∫ r in (0 : ℝ)..t, -(shH (c₀ + r • e).1 (c₀ + r • e).2 (D X)) := by
  refine (dense_test (k + 1) hd).induction (P := fun X => shH (c₀ + t • e).1 (c₀ + t • e).2 (ι X) -
    shH c₀.1 c₀.2 (ι X) = ∫ r in (0 : ℝ)..t, -(shH (c₀ + r • e).1 (c₀ + r • e).2 (D X))) ?_ ?_ X
  · rintro _ ⟨φ, hφ, rfl⟩
    rw [hD hφ, inclH_toH]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ => shH (c₀ + r • e).1 (c₀ + r • e).2 (toH k hd hφ))
      (fun r _ => hasDerivAt_shH_toH hφ e hG hGc c₀ r)
      ((continuous_shH_line c₀ e _).neg.intervalIntegrable 0 t)]
    simp
  · refine isClosed_eq (by fun_prop) ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (X : H (k + 1) hd) (r : ℝ) => -(shH (c₀ + r • e).1 (c₀ + r • e).2 (D X))) ?_ 0 t
    exact ((continuous_shH_joint (k := k) (hd := hd)).comp
      ((continuous_const.add (continuous_snd.smul continuous_const)).prodMk
        (D.continuous.comp continuous_fst))).neg

theorem hasDerivAt_shH_dir (e : ℝ × ℝ)
    (hG : ∀ {ψ : ℝ × ℝ → ℝ}, IsTest ψ → IsTest fun x => fderiv ℝ ψ x e)
    (hGc : ∀ {ψ : ℝ × ℝ → ℝ}, IsTest ψ → ∀ a b,
      pD a b (fun x => fderiv ℝ ψ x e) = fun x => fderiv ℝ (pD a b ψ) x e)
    (D : H (k + 1) hd →L[ℝ] H k hd)
    (hD : ∀ {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ), D (toH (k + 1) hd hφ) = toH k hd (hG hφ))
    (c₀ : ℝ × ℝ) (X : H (k + 1) hd) :
    HasDerivAt (fun t : ℝ => shH (c₀ + t • e).1 (c₀ + t • e).2 (ι X))
      (-(shH c₀.1 c₀.2 (D X))) 0 := by
  have hc : Continuous fun r : ℝ => -(shH (c₀ + r • e).1 (c₀ + r • e).2 (D X)) :=
    (continuous_shH_line c₀ e (D X)).neg
  have h1 := (hc.integral_hasStrictDerivAt 0 0).hasDerivAt
  have h2 := h1.const_add (shH c₀.1 c₀.2 (ι X))
  refine (h2.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only
  rw [← shH_sub_eq_integral e hG hGc D hD c₀ X t]
  abel

lemma pD_Ds_comm {ψ : ℝ × ℝ → ℝ} (hψ : IsTest ψ) (a b : ℕ) :
    pD a b (fun x => fderiv ℝ ψ x (1, 0)) = fun x => fderiv ℝ (pD a b ψ) x (1, 0) := by
  change pD a b (Ds ψ) = Ds (pD a b ψ)
  rw [← pD_succ_s hψ.smooth]
  simp only [pD]
  rw [Function.iterate_succ_apply']

lemma iterate_Ds_Dt {χ : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ χ) : ∀ a, Ds^[a] (Dt χ) = Dt (Ds^[a] χ)
  | 0 => rfl
  | a + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iterate_Ds_Dt h a,
      Ds_Dt (contDiff_iterate_Ds h a)]

lemma pD_Dt_comm {ψ : ℝ × ℝ → ℝ} (hψ : IsTest ψ) (a b : ℕ) :
    pD a b (fun x => fderiv ℝ ψ x (0, 1)) = fun x => fderiv ℝ (pD a b ψ) x (0, 1) := by
  change pD a b (Dt ψ) = Dt (pD a b ψ)
  rw [← pD_succ_t]
  simp only [pD]
  rw [Function.iterate_succ_apply', iterate_Ds_Dt (contDiff_iterate_Dt hψ.smooth b)]

/-- **The `s`-derivative of the shift**: `d/dR u(s - R, t - ϑ) = -(∂_s u)(s - R, t - ϑ)`, from
`H^{k+1,δ}` to `H^{k,δ}`. -/
theorem hasDerivAt_shH_s (X : H (k + 1) hd) (R ϑ : ℝ) :
    HasDerivAt (fun r : ℝ => shH r ϑ (ι X)) (-(shH R ϑ (dsH k hd X))) R := by
  have h := hasDerivAt_shH_dir (1, 0) (fun hψ => hψ.ds) pD_Ds_comm (dsH k hd)
    (fun hφ => dsH_toH hφ) (R, ϑ) X
  have h2 := HasDerivAt.comp_sub_const R R (by rw [sub_self]; exact h)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp

/-- **The `t`-derivative of the shift**: `d/dϑ u(s - R, t - ϑ) = -(∂_t u)(s - R, t - ϑ)`. -/
theorem hasDerivAt_shH_t (X : H (k + 1) hd) (R ϑ : ℝ) :
    HasDerivAt (fun θ : ℝ => shH R θ (ι X)) (-(shH R ϑ (dtH k hd X))) ϑ := by
  have h := hasDerivAt_shH_dir (0, 1) (fun hψ => hψ.dt) pD_Dt_comm (dtH k hd)
    (fun hφ => dtH_toH hφ) (R, ϑ) X
  have h2 := HasDerivAt.comp_sub_const ϑ ϑ (by rw [sub_self]; exact h)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp

end Dir

/-! ## 4. The product rule for strongly continuous families -/

/-- **Product rule**: if `T` is a locally bounded, strongly continuous family of operators,
`v` is differentiable at `c₀` and `c ↦ T(c) v(c₀)` is differentiable at `c₀`, then
`c ↦ T(c) v(c)` is differentiable at `c₀` with derivative `T'(c₀) v(c₀) + T(c₀) v'(c₀)`. -/
theorem hasFDerivAt_apply_of {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T : ℝ × ℝ → Y →L[ℝ] Z) {c₀ : ℝ × ℝ} {C : ℝ}
    (hC : ∀ᶠ c in 𝓝 c₀, ‖T c‖ ≤ C) (hT : ∀ y, ContinuousAt (fun c => T c y) c₀)
    {v : ℝ × ℝ → Y} {v' : ℝ × ℝ →L[ℝ] Y} (hv : HasFDerivAt v v' c₀)
    {L : ℝ × ℝ →L[ℝ] Z} (hL : HasFDerivAt (fun c => T c (v c₀)) L c₀) :
    HasFDerivAt (fun c => T c (v c)) (L + (T c₀).comp v') c₀ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC.self_of_nhds
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hv hL ⊢
  refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
  have hlim : Tendsto (fun h : ℝ × ℝ => c₀ + h) (𝓝 0) (𝓝 c₀) := by
    have := (continuous_const.add continuous_id).tendsto (0 : ℝ × ℝ) (f := fun h : ℝ × ℝ => c₀ + h)
    simpa using this
  have e1 := hL.def (show 0 < ε / 3 by positivity)
  have e2 := hv.def (show 0 < ε / (3 * (C + 1)) by positivity)
  have e3 := hlim.eventually hC
  have hT' : ∀ y, Tendsto (fun h => ‖T (c₀ + h) y - T c₀ y‖) (𝓝 0) (𝓝 0) := fun y => by
    have := (((hT y).tendsto.comp hlim).sub_const (T c₀ y)).norm
    simpa using this
  have e4 := (hT' (v' (1, 0))).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 6 by positivity))
  have e5 := (hT' (v' (0, 1))).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 6 by positivity))
  filter_upwards [e1, e2, e3, e4, e5] with h h1 h2 h3 h4 h5
  have h1' : ‖T (c₀ + h) (v c₀) - T c₀ (v c₀) - L h‖ ≤ ε / 3 * ‖h‖ := h1
  have h2' : ‖v (c₀ + h) - v c₀ - v' h‖ ≤ ε / (3 * (C + 1)) * ‖h‖ := h2
  have hv'h : v' h = h.1 • v' (1, 0) + h.2 • v' (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
  have key : T (c₀ + h) (v (c₀ + h)) - T c₀ (v c₀) - (L + (T c₀).comp v') h =
      (T (c₀ + h) (v c₀) - T c₀ (v c₀) - L h) + T (c₀ + h) (v (c₀ + h) - v c₀ - v' h) +
      (h.1 • (T (c₀ + h) (v' (1, 0)) - T c₀ (v' (1, 0))) +
        h.2 • (T (c₀ + h) (v' (0, 1)) - T c₀ (v' (0, 1)))) := by
    simp only [add_apply, ContinuousLinearMap.comp_apply, map_sub]
    rw [hv'h]
    simp only [map_add, map_smul, smul_sub]
    abel
  change ‖T (c₀ + h) (v (c₀ + h)) - T c₀ (v c₀) - (L + (T c₀).comp v') h‖ ≤ ε * ‖h‖
  rw [key]
  have n1 : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
  have n2 : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
  have b2 : ‖T (c₀ + h) (v (c₀ + h) - v c₀ - v' h)‖ ≤ ε / 3 * ‖h‖ := by
    refine ((T (c₀ + h)).le_opNorm _).trans ?_
    calc ‖T (c₀ + h)‖ * ‖v (c₀ + h) - v c₀ - v' h‖ ≤ C * (ε / (3 * (C + 1)) * ‖h‖) :=
          mul_le_mul h3 h2' (norm_nonneg _) hC0
      _ ≤ ε / 3 * ‖h‖ := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  have b3 : ‖h.1 • (T (c₀ + h) (v' (1, 0)) - T c₀ (v' (1, 0))) +
      h.2 • (T (c₀ + h) (v' (0, 1)) - T c₀ (v' (0, 1)))‖ ≤ ε / 3 * ‖h‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have := mul_le_mul n1 h4.le (norm_nonneg _) (norm_nonneg _)
    have := mul_le_mul n2 h5.le (norm_nonneg _) (norm_nonneg _)
    linarith
  calc _ ≤ ‖T (c₀ + h) (v c₀) - T c₀ (v c₀) - L h‖ + ‖T (c₀ + h) (v (c₀ + h) - v c₀ - v' h)‖ +
        ‖h.1 • (T (c₀ + h) (v' (1, 0)) - T c₀ (v' (1, 0))) +
          h.2 • (T (c₀ + h) (v' (0, 1)) - T c₀ (v' (0, 1)))‖ := norm_add₃_le
    _ ≤ ε * ‖h‖ := by linarith

/-- `h ↦ h₁ y₁ + h₂ y₂`. -/
def dirCLM {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (y₁ y₂ : Y) : ℝ × ℝ →L[ℝ] Y :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight y₁ + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y₂

@[simp] lemma dirCLM_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (y₁ y₂ : Y)
    (h : ℝ × ℝ) : dirCLM y₁ y₂ h = h.1 • y₁ + h.2 • y₂ := rfl

lemma hasFDerivAt_comp_fst {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → Y}
    {f' : Y} {c₀ : ℝ × ℝ} (h : HasDerivAt f f' c₀.1) :
    HasFDerivAt (fun c : ℝ × ℝ => f c.1) (dirCLM f' 0) c₀ := by
  refine (h.hasFDerivAt.comp c₀ hasFDerivAt_fst).congr_fderiv ?_
  ext <;> simp

lemma hasFDerivAt_comp_snd {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → Y}
    {f' : Y} {c₀ : ℝ × ℝ} (h : HasDerivAt f f' c₀.2) :
    HasFDerivAt (fun c : ℝ × ℝ => f c.2) (dirCLM 0 f') c₀ := by
  refine (h.hasFDerivAt.comp c₀ hasFDerivAt_snd).congr_fderiv ?_
  ext <;> simp

/-! ## 5. The shift on `ℝ²` -/

section Joint

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

local notation "ι" => inclH hd hd (Nat.le_succ k) le_rfl

lemma norm_shH_le_near (c₀ : ℝ × ℝ) : ∀ᶠ c in 𝓝 c₀,
    ‖(shH c.1 c.2 : H k hd →L[ℝ] H k hd)‖ ≤ Fintype.card (CylinderSobolev.idx k) *
      Real.exp (d * (‖c₀‖ + 1)) := by
  filter_upwards [Metric.ball_mem_nhds c₀ one_pos] with c hc
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  refine (norm_shH_le c.1 c.2 u).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hd))
      (Nat.cast_nonneg _)) (norm_nonneg _))
  have h1 : |c.1| ≤ ‖c‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le c
  have h2 : ‖c‖ ≤ ‖c₀‖ + ‖c - c₀‖ := norm_le_insert' c c₀
  rw [mem_ball_iff_norm] at hc
  linarith

lemma continuousAt_shH_apply (c₀ : ℝ × ℝ) (y : H k hd) :
    ContinuousAt (fun c : ℝ × ℝ => shH c.1 c.2 y) c₀ :=
  ((continuous_shH_joint (k := k) (hd := hd)).comp
    (continuous_id.prodMk continuous_const)).continuousAt

/-- **The shift is differentiable in `c ∈ ℝ²`** from `H^{k+1,δ}` to `H^{k,δ}`:
`d/dc τ_c u = -τ_c (c'₁ ∂_s u + c'₂ ∂_t u)`. -/
theorem hasFDerivAt_shH (X : H (k + 1) hd) (c₀ : ℝ × ℝ) :
    HasFDerivAt (fun c : ℝ × ℝ => shH c.1 c.2 (ι X))
      (-(dirCLM (shH c₀.1 c₀.2 (dsH k hd X)) (shH c₀.1 c₀.2 (dtH k hd X)))) c₀ := by
  set T : ℝ × ℝ → H k hd →L[ℝ] H k hd := fun c => shH c.1 0
  set v : ℝ × ℝ → H k hd := fun c => shH 0 c.2 (ι X)
  have hf : (fun c : ℝ × ℝ => shH c.1 c.2 (ι X)) = fun c => T c (v c) := by
    funext c; simp only [T, v, shH_comp_shH, add_zero, zero_add]
  have hC : ∀ᶠ c in 𝓝 c₀, ‖T c‖ ≤ Fintype.card (CylinderSobolev.idx k) *
      Real.exp (d * (‖((c₀.1, (0 : ℝ)) : ℝ × ℝ)‖ + 1)) := by
    have hl : Tendsto (fun c : ℝ × ℝ => ((c.1, (0 : ℝ)) : ℝ × ℝ)) (𝓝 c₀) (𝓝 (c₀.1, 0)) :=
      (continuous_fst.prodMk continuous_const).tendsto c₀
    exact hl.eventually (norm_shH_le_near (k := k) (hd := hd) (c₀.1, 0))
  have hT : ∀ y, ContinuousAt (fun c => T c y) c₀ := fun y =>
    ((continuous_shH_joint (k := k) (hd := hd)).comp
      ((continuous_fst.prodMk continuous_const).prodMk continuous_const)).continuousAt
  have hv : HasFDerivAt v (dirCLM 0 (-(shH 0 c₀.2 (dtH k hd X)))) c₀ :=
    hasFDerivAt_comp_snd (f := fun θ => shH 0 θ (ι X)) (hasDerivAt_shH_t X 0 c₀.2)
  have hvc : v c₀ = ι (shH 0 c₀.2 X) := (inclH_shH _ _ _ _ X).symm
  have hL : HasFDerivAt (fun c => T c (v c₀))
      (dirCLM (-(shH c₀.1 0 (dsH k hd (shH 0 c₀.2 X)))) 0) c₀ := by
    rw [hvc]
    exact hasFDerivAt_comp_fst (f := fun r => shH r 0 (ι (shH 0 c₀.2 X)))
      (hasDerivAt_shH_s (shH 0 c₀.2 X) c₀.1 0)
  rw [hf]
  refine (hasFDerivAt_apply_of T hC hT hv hL).congr_fderiv ?_
  ext
  · simp [T, dsH_shH, shH_comp_shH]
  · simp [T, shH_comp_shH]

end Joint

end GWMemoir.Neck
