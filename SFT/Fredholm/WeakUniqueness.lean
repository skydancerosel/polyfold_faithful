import SFT.Fredholm.CylinderOperator
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Weak solutions of `±∂_s v - A v = 0` in `L²(ℝ × S¹)` vanish

Preparation for Fish–Hofer, *Polyfold and SFT Notes II*, Theorem G.4.

* `ode_const`: `W' = -μ W` weakly gives `W = c e^{-μ s}`.
* `ode_unique`: a function `W ∈ L²(ℝ)` with `W' = -μ W` weakly vanishes (`W = c e^{-μ s}` is in `L²` only for `c = 0`).
* **`weak_unique`**: if `w ∈ L²(ℝ × S¹, V)` satisfies `∫ ⟨w, σ ∂_s r + J ∂_t r + S r⟩ = 0` for all test maps `r`
  (`σ ≠ 0`), then `w = 0`.  Proof: the coefficients `⟨w(s,·), e_i⟩` in the eigenbasis of `A` satisfy the equation
  of `ode_unique`.  No condition on the spectrum is needed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

/-! ### One variable -/

/-- A function of compact support with integral `0` is the derivative of one of compact support. -/
theorem exists_primitive {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) (h0 : ∫ s, G s = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ deriv ψ = G := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hz : ∀ s, R < |s| → G s = 0 := fun s hs => by
    by_contra hne
    have := hR (subset_tsupport G hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    exact absurd this (not_le.2 hs)
  have hGc := hG.continuous
  let ψ : ℝ → ℝ := fun x => ∫ s in (-(|R| + 1))..x, G s
  have hd : ∀ x, HasDerivAt ψ (G x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable _ _)
      (hGc.stronglyMeasurableAtFilter _ _) hGc.continuousAt
  have hd' : deriv ψ = G := funext fun x => (hd x).deriv
  refine ⟨ψ, ?_, ?_, hd'⟩
  · rw [contDiff_infty_iff_deriv, hd']
    exact ⟨fun x => (hd x).differentiableAt, hG⟩
  · refine HasCompactSupport.intro (isCompact_Icc (a := -(|R| + 1)) (b := |R| + 1)) fun x hx => ?_
    have hR' := le_abs_self R
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · refine (intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => ?_).trans (by simp)
      rw [uIcc_of_ge hx.le] at hs
      refine hz s ?_
      rw [abs_of_nonpos (by linarith [hs.2, abs_nonneg R])]; linarith [hs.2]
    · change ∫ s in (-(|R| + 1))..x, G s = 0
      rw [← h0]
      refine intervalIntegral.integral_eq_integral_of_support_subset fun s hs => ?_
      have h1 : |s| ≤ R := not_lt.1 fun h => hs (hz s h)
      have h2 := abs_le.1 h1
      exact ⟨by linarith, by linarith⟩

/-- **`W' = -μ W` weakly gives `W = c e^{-μ s}`.** -/
theorem ode_const {μ : ℝ} {W : ℝ → ℝ} (h1 : LocallyIntegrable W)
    (h : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∫ s, W s * (deriv f s - μ * f s) = 0) :
    ∃ c, ∀ᵐ s, W s = c * Real.exp (-(μ * s)) := by
  let E : ℝ → ℝ := fun s => Real.exp (μ * s)
  have hE : ContDiff ℝ ∞ E := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hEd : ∀ s, HasDerivAt E (μ * E s) s := fun s => by
    have h1 := ((hasDerivAt_id s).const_mul μ).exp
    simp only [id, mul_one] at h1
    exact h1.congr_deriv (mul_comm _ _)
  let F : ℝ → ℝ := fun s => E s * W s
  have hF : LocallyIntegrable F := by
    rw [← locallyIntegrableOn_univ] at h1 ⊢
    exact h1.continuousOn_mul hE.continuous.continuousOn isOpen_univ.isLocallyClosed
  have hint : ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → Integrable fun s => F s * g s :=
    fun g hg hgc => by
      have := hF.integrable_smul_left_of_hasCompactSupport hg hgc
      exact this.congr (ae_of_all _ fun s => mul_comm _ _)
  have h1 : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ s, F s * deriv ψ s = 0 :=
    fun ψ hψ hψc => by
      rw [← h (fun s => E s * ψ s) (hE.mul hψ) hψc.mul_left]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      have h2 := (hEd s).mul ((hψ.differentiable (by simp) s).hasDerivAt)
      have h3 : deriv (fun s => E s * ψ s) s = μ * E s * ψ s + E s * deriv ψ s := h2.deriv
      simp only [h3]
      change E s * W s * deriv ψ s = _
      ring
  let β : ContDiffBump (0 : ℝ) := default
  let ψ0 : ℝ → ℝ := β.normed volume
  have b1 : ContDiff ℝ ∞ ψ0 := β.contDiff_normed
  have b2 : HasCompactSupport ψ0 := β.hasCompactSupport_normed
  have b3 : ∫ s, ψ0 s = 1 := β.integral_normed
  have b4 : Integrable ψ0 := b1.continuous.integrable_of_hasCompactSupport b2
  set c := ∫ s, F s * ψ0 s with hcdef
  have h2 : ∀ᵐ s, F s - c = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hF.sub (locallyIntegrable_const c))
      fun g hg hgc => ?_
    have g4 : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
    set a := ∫ s, g s with ha
    obtain ⟨ψ, p1, p2, p3⟩ := exists_primitive (G := fun s => g s - a * ψ0 s)
      (hg.sub (contDiff_const.mul b1)) (hgc.sub b2.mul_left) (by
        rw [integral_sub g4 (b4.const_mul a), integral_const_mul, b3, mul_one, sub_self])
    have h3 := h1 ψ p1 p2
    rw [p3] at h3
    have e1 : ∀ s, F s * (g s - a * ψ0 s) = F s * g s - a * (F s * ψ0 s) := fun s => by ring
    simp only [e1] at h3
    rw [integral_sub (hint g hg.continuous hgc) ((hint ψ0 b1.continuous b2).const_mul a),
      integral_const_mul, ← hcdef] at h3
    have e2 : ∀ s, g s • (F s - c) = F s * g s - c * g s := fun s => by rw [smul_eq_mul]; ring
    change ∫ s, g s • (F s - c) = 0
    simp only [e2]
    rw [integral_sub (hint g hg.continuous hgc) (g4.const_mul c), integral_const_mul, ← ha]
    linarith
  -- `W = c e^{-μ s}`
  refine ⟨c, h2.mono fun s hs => ?_⟩
  have h5 : E s * W s = c := by linarith
  rw [← h5]
  change _ = Real.exp (μ * s) * W s * Real.exp (-(μ * s))
  rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- **`W' = -μ W` weakly and `W ∈ L²(ℝ)` give `W = 0`.** -/
theorem ode_unique {μ : ℝ} {W : ℝ → ℝ} (hW : MemLp W 2 volume)
    (h : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∫ s, W s * (deriv f s - μ * f s) = 0) :
    ∀ᵐ s, W s = 0 := by
  obtain ⟨c, h4⟩ := ode_const (hW.locallyIntegrable (by norm_num)) h
  have hc0 : c = 0 := by
    by_contra hc0
    have h5 : Integrable fun s => (c * Real.exp (-(μ * s))) ^ 2 :=
      hW.integrable_sq.congr (h4.mono fun s hs => by simp only [hs])
    have h6 := h5.measure_ge_lt_top (ε := c ^ 2) (by positivity)
    have h7 : ∀ s, 0 ≤ -(μ * s) → c ^ 2 ≤ (c * Real.exp (-(μ * s))) ^ 2 := fun s hs => by
      rw [mul_pow]
      exact le_mul_of_one_le_right (sq_nonneg c) (one_le_pow₀ (Real.one_le_exp hs))
    rcases le_total 0 μ with hμ | hμ
    · have h8 : Iic (0 : ℝ) ⊆ {s | c ^ 2 ≤ (c * Real.exp (-(μ * s))) ^ 2} := fun s hs =>
        h7 s (by nlinarith [mem_Iic.1 hs])
      have := (measure_mono h8).trans_lt h6
      simp at this
    · have h8 : Ici (0 : ℝ) ⊆ {s | c ^ 2 ≤ (c * Real.exp (-(μ * s))) ^ 2} := fun s hs =>
        h7 s (by nlinarith [mem_Ici.1 hs])
      have := (measure_mono h8).trans_lt h6
      simp at this
  exact h4.mono fun s hs => by rw [hs, hc0, zero_mul]

/-! ### Slices -/

theorem ae_slice_memLp (w : Lp ℝ 2 cyl) :
    ∀ᵐ s : ℝ, MemLp (fun t => w (s, t)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have h1 : Integrable (fun x => w x ^ 2) (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    (Lp.memLp w).integrable_sq
  filter_upwards [h1.prod_right_ae] with s hs
  exact (memLp_two_iff_integrable_sq
    ((Lp.stronglyMeasurable w).comp_measurable measurable_prodMk_left).aestronglyMeasurable).2 hs

/-- `(∫ h)² ≤ ∫ h²` on `(0,1]`. -/
theorem sq_integral_le {h : ℝ → ℝ} (hh : MemLp h 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    (∫ t in Ioc (0 : ℝ) 1, h t) ^ 2 ≤ ∫ t in Ioc (0 : ℝ) 1, h t ^ 2 := by
  set a := ∫ t in Ioc (0 : ℝ) 1, h t with ha
  have i1 : Integrable h (volume.restrict (Ioc (0 : ℝ) 1)) := hh.integrable (by norm_num)
  have h1 : 0 ≤ ∫ t in Ioc (0 : ℝ) 1, (h t - a) ^ 2 := integral_nonneg fun t => sq_nonneg _
  have e : ∀ t, (h t - a) ^ 2 = h t ^ 2 - 2 * a * h t + a ^ 2 := fun t => by ring
  simp only [e] at h1
  have h2 : ∫ t in Ioc (0 : ℝ) 1, (h t ^ 2 - 2 * a * h t + a ^ 2) =
      (∫ t in Ioc (0 : ℝ) 1, h t ^ 2) - 2 * a * a + ∫ _ in Ioc (0 : ℝ) 1, a ^ 2 := by
    rw [integral_add (f := fun t => h t ^ 2 - 2 * a * h t)
      (hh.integrable_sq.sub (i1.const_mul _)) (integrable_const _),
      integral_sub hh.integrable_sq (i1.const_mul _), integral_const_mul]
  rw [h2] at h1
  simp at h1
  nlinarith

theorem memLp_mul_bdd {h ε : ℝ → ℝ} {μ : Measure ℝ} (hh : MemLp h 2 μ) (hε : Continuous ε) {C : ℝ}
    (hC : ∀ t, |ε t| ≤ C) : MemLp (fun t => h t * ε t) 2 μ :=
  hh.of_le_mul (c := C) (hh.1.mul hε.aestronglyMeasurable) (ae_of_all _ fun t => by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _))

/-- The coefficient `s ↦ ∫ w(s,t) ε(t) dt`. -/
def coefS (w : Lp ℝ 2 cyl) (ε : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in Ioc (0 : ℝ) 1, w (s, t) * ε t

theorem memLp_coefS (w : Lp ℝ 2 cyl) {ε : ℝ → ℝ} (hε : Continuous ε) {C : ℝ} (hC : ∀ t, |ε t| ≤ C) :
    MemLp (coefS w ε) 2 volume := by
  have hm : StronglyMeasurable fun x : ℝ × ℝ => w x * ε x.2 :=
    (Lp.stronglyMeasurable w).mul (hε.comp continuous_snd).stronglyMeasurable
  have h1 : Integrable (fun x => w x ^ 2) (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    (Lp.memLp w).integrable_sq
  have hsm : AEStronglyMeasurable (coefS w ε) volume := hm.integral_prod_right'.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hsm).2 ?_
  refine (h1.integral_prod_left.const_mul (C ^ 2)).mono' (hsm.pow 2) ?_
  filter_upwards [ae_slice_memLp w] with s hs
  have h2 : MemLp (fun t => w (s, t) * ε t) 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
    memLp_mul_bdd hs hε hC
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← integral_const_mul]
  refine (sq_integral_le h2).trans (integral_mono h2.integrable_sq (hs.integrable_sq.const_mul _) fun t => ?_)
  simp only
  rw [mul_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC t) 2

/-! ### Weak uniqueness -/

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}

theorem vec_inner (x : V) : vec b (fun k => ⟪b k, x⟫) = x := b.sum_repr' x

theorem vec_smul (c : ℝ) (r : Fin n → ℝ) : vec b (fun k => c * r k) = c • vec b r := by
  simp only [vec, mul_smul, Finset.smul_sum]

namespace EigenBasis

variable (B : EigenBasis J S)

variable (b) in
/-- The components `⟨b_k, e_i(t)⟩`. -/
def comp (i : B.ι) (k : Fin n) (t : ℝ) : ℝ := ⟪b k, B.e i (t : S¹)⟫

theorem contDiff_comp (hs : IsLoopSmooth S) (i : B.ι) (k : Fin n) : ContDiff ℝ ∞ (B.comp b i k) :=
  contDiff_const.inner ℝ ((B.eigen i).contDiff hs)

theorem periodic_comp (i : B.ι) (k : Fin n) : Periodic (B.comp b i k) 1 := fun t => by
  simp only [comp, AddCircle.coe_add, AddCircle.coe_period, add_zero]

theorem bdd_comp (hs : IsLoopSmooth S) (i : B.ι) (k : Fin n) : ∃ C, ∀ t, |B.comp b i k t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCoef_of_t (B.contDiff_comp hs i k) (B.periodic_comp i k)).bound
  exact ⟨C, fun t => hC (0, t)⟩

/-- **The equation for the coefficients**: if `∫ γ ⟨w, σ ∂_s r + J ∂_t r + S r⟩ = 0` for all test maps `r`, then
`W = γ ⟨w, e_i⟩` satisfies `σ W' + λ_i W = 0` weakly. -/
theorem coef_ode (hs : IsLoopSmooth S) (σ : ℝ) (w : Fin n → Lp ℝ 2 cyl) {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (h : ∀ r : Fin n → ℝ × ℝ → ℝ, (∀ k, IsTest (r k)) → ∑ k, ∫ x, w k x *
      (γ x.1 * (σ * Ds (r k) x + tFun (matJ b J) (matS b S) r k x)) ∂cyl = 0) (i : B.ι) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∫ s, (γ s * ∑ k, coefS (w k) (B.comp b i k) s) * (σ * deriv f s - B.lam i * f s) = 0 := by
  let r : Fin n → ℝ × ℝ → ℝ := fun k x => f x.1 * B.comp b i k x.2
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hr : ∀ k, IsTest (r k) := fun k =>
    { smooth := (hf.comp contDiff_fst).mul ((B.contDiff_comp hs i k).comp contDiff_snd)
      periodic := fun s t => by simp only [r, B.periodic_comp i k t]
      bddSupp := by
        obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall 0
        refine ⟨R, fun s t hst => ?_⟩
        have : f s = 0 := by
          by_contra hne
          have := hR (subset_tsupport f hne)
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
          exact absurd this (not_le.2 hst)
        simp only [r, this, zero_mul] }
  have hrd : ∀ k, Differentiable ℝ (r k) := fun k => (hr k).smooth.differentiable (by simp)
  have d1 : ∀ k x, Ds (r k) x = deriv f x.1 * B.comp b i k x.2 := fun k x =>
    (hasDerivAt_s (hrd k) x.1 x.2).unique ((hfd x.1).hasDerivAt.mul_const (B.comp b i k x.2))
  have d2 : ∀ k x, Dt (r k) x =
      f x.1 * ⟪b k, J.J (S x.2 (B.e i (x.2 : S¹)) + B.lam i • B.e i (x.2 : S¹))⟫ := fun k x => by
    refine (hasDerivAt_t (hrd k) x.1 x.2).unique (HasDerivAt.const_mul (f x.1) ?_)
    have := (hasDerivAt_const x.2 (b k)).inner ℝ (B.eigen i x.2)
    simpa [comp] using this
  have d3 : ∀ k x, tFun (matJ b J) (matS b S) r k x =
      -(B.lam i * f x.1 * B.comp b i k x.2) := fun k x => by
    rw [tFun_eq]
    have e1 : vec b (fun l => Dt (r l) x) =
        f x.1 • J.J (S x.2 (B.e i (x.2 : S¹)) + B.lam i • B.e i (x.2 : S¹)) := by
      simp only [d2]; rw [vec_smul, vec_inner]
    have e2 : vec b (fun l => r l x) = f x.1 • B.e i (x.2 : S¹) := by
      change vec b (fun l => f x.1 * ⟪b l, B.e i (x.2 : S¹)⟫) = _
      rw [vec_smul, vec_inner]
    rw [e1, e2, map_smul, J.sq, map_smul, ← smul_add, real_inner_smul_right]
    rw [show -(S (x.2 : S¹) (B.e i (x.2 : S¹)) + B.lam i • B.e i (x.2 : S¹)) +
      S (x.2 : S¹) (B.e i (x.2 : S¹)) = -(B.lam i • B.e i (x.2 : S¹)) by abel, inner_neg_right,
      real_inner_smul_right]
    simp only [comp]; ring
  have hk := h r hr
  let g : ℝ → ℝ := fun s => γ s * (σ * deriv f s - B.lam i * f s)
  have e3 : ∀ k, ∫ x, w k x * (γ x.1 * (σ * Ds (r k) x + tFun (matJ b J) (matS b S) r k x)) ∂cyl =
      ∫ s, g s * coefS (w k) (B.comp b i k) s := fun k => by
    have t1 : IsTest fun x => γ x.1 * (σ * Ds (r k) x + tFun (matJ b J) (matS b S) r k x) :=
      (((hr k).ds.const_mul σ).add (isTest_tFun (isCoef_matS hs) hr k)).mul_s hγ
    have i1 : Integrable
      (fun x => w k x * (γ x.1 * (σ * Ds (r k) x + tFun (matJ b J) (matS b S) r k x)))
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := t1.integrable_mul (Lp.memLp (w k))
    refine (integral_prod _ i1).trans ?_
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [coefS]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [d1, d3, g]; ring
  simp only [e3] at hk
  have i2 : ∀ k, Integrable fun s => g s * coefS (w k) (B.comp b i k) s := fun k => by
    have hgc : Continuous g := hγ.continuous.mul
      (((hf.continuous_deriv (by simp)).const_mul σ).sub (hf.continuous.const_mul _))
    have hgs : HasCompactSupport g := ((hfc.deriv.mul_left).sub hfc.mul_left).mul_left
    have h1 : LocallyIntegrable (coefS (w k) (B.comp b i k)) :=
      (memLp_coefS (w k) (B.contDiff_comp hs i k).continuous
        (B.bdd_comp hs i k).choose_spec).locallyIntegrable (by norm_num)
    exact h1.integrable_smul_left_of_hasCompactSupport hgc hgs
  rw [← integral_finsetSum _ fun k _ => i2 k] at hk
  rw [← hk]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [g]
  rw [← Finset.mul_sum]; ring

/-- **Completeness on a slice**: a function in `L²((0,1], V)` with vanishing coefficients vanishes. -/
theorem slice_zero (hs : IsLoopSmooth S) {q : Fin n → ℝ → ℝ}
    (h2 : ∀ k, MemLp (q k) 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (h1 : ∀ i, ∑ k, ∫ t in Ioc (0 : ℝ) 1, q k t * B.comp b i k t = 0) (k : Fin n) :
    ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), q k t = 0 := by
  let g : ℝ → V := fun t => vec b fun k => q k t
  have hg : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) (0 + 1))) := by
    rw [zero_add]
    refine memLp_finsetSum _ fun k _ => (h2 k).of_le_mul (c := ‖b k‖)
      ((h2 k).1.smul_const (b k)) (ae_of_all _ fun t => ?_)
    rw [norm_smul, mul_comm]
  have hG : MemLp (AddCircle.liftIoc 1 0 g) 2 (volume : Measure S¹) := by
    refine (hg.comp_measurePreserving
      ((measurePreserving_subtype_coe measurableSet_Ioc).comp
        (AddCircle.measurePreserving_equivIoc 1 (a := 0)))).ae_eq (ae_of_all _ fun x => rfl)
  have hzero : hG.toLp = 0 := by
    have h3 : ∀ i, ⟪B.b i, hG.toLp⟫ = 0 := fun i => by
      refine Eq.trans ?_ (h1 i)
      rw [← B.toL2_e, L2.inner_def]
      have e1 : ∫ x : S¹, ⟪(toL2 V (B.e i)) x, (hG.toLp _) x⟫ =
          ∫ x : S¹, ⟪B.e i x, AddCircle.liftIoc 1 0 g x⟫ := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_toL2 (B.e i), hG.coeFn_toLp] with x h4 h5
        rw [h4, h5]
      rw [e1, ← AddCircle.integral_preimage 1 0, zero_add]
      have e2 : ∀ t ∈ Ioc (0 : ℝ) 1, ⟪B.e i (t : S¹), AddCircle.liftIoc 1 0 g (t : S¹)⟫ =
          ∑ k, q k t * B.comp b i k t := fun t ht => by
        rw [AddCircle.liftIoc_coe_apply (by rwa [zero_add])]
        simp only [g, vec, inner_sum, real_inner_smul_right]
        exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]; rfl
      rw [setIntegral_congr_fun measurableSet_Ioc e2]
      refine integral_finsetSum _ fun k _ => ?_
      exact (memLp_mul_bdd (h2 k) (B.contDiff_comp hs i k).continuous
        (B.bdd_comp hs i k).choose_spec).integrable (by norm_num)
    have h5 := B.b.hasSum_repr hG.toLp
    simp only [HilbertBasis.repr_apply_apply, h3, zero_smul] at h5
    exact h5.unique hasSum_zero
  have h6 : ∀ᵐ x : S¹, AddCircle.liftIoc 1 0 g x = 0 := by
    have h7 := hG.coeFn_toLp
    rw [hzero] at h7
    filter_upwards [h7, Lp.coeFn_zero V 2 (volume : Measure S¹)] with x h8 h9
    rw [← h8, h9]; rfl
  have h7 := (AddCircle.measurePreserving_mk (1 : ℝ) 0).quasiMeasurePreserving.ae h6
  rw [zero_add] at h7
  filter_upwards [h7, ae_restrict_mem measurableSet_Ioc] with t h8 h9
  have h10 : g t = 0 := by
    rw [← h8]
    exact (AddCircle.liftIoc_coe_apply (by rwa [zero_add])).symm
  rw [← inner_vec (b := b) (fun k => q k t) k]
  change ⟪b k, g t⟫ = 0
  rw [h10, inner_zero_right]

end EigenBasis

/-- **A weak solution of `σ ∂_s w = A w` in `L²(ℝ × S¹)` vanishes.** -/
theorem weak_unique (hS : IsSymm S) (hs : IsLoopSmooth S) {σ : ℝ} (hσ : σ ≠ 0) (w : Fin n → Lp ℝ 2 cyl)
    (h : ∀ r : Fin n → ℝ × ℝ → ℝ, (∀ k, IsTest (r k)) →
      ∑ k, ∫ x, w k x * (σ * Ds (r k) x + tFun (matJ b J) (matS b S) r k x) ∂cyl = 0) : ∀ k, w k = 0 := by
  obtain ⟨B⟩ := exists_eigenBasis J hS
  have := B.countable
  -- the coefficients vanish
  have hW : ∀ i, ∀ᵐ s, ∑ k, coefS (w k) (B.comp b i k) s = 0 := fun i => by
    have hWL : MemLp (fun s => ∑ k, coefS (w k) (B.comp b i k) s) 2 volume :=
      memLp_finsetSum _ fun k _ => memLp_coefS (w k) (B.contDiff_comp hs i k).continuous
        (B.bdd_comp hs i k).choose_spec
    refine ode_unique (μ := B.lam i / σ) hWL fun f hf hfc => ?_
    have h1 := B.coef_ode (b := b) hs σ w (γ := fun _ => 1) contDiff_const
      (by simpa only [one_mul] using h) i hf hfc
    simp only [one_mul] at h1
    have e4 : ∀ s, (∑ k, coefS (w k) (B.comp b i k) s) * (deriv f s - B.lam i / σ * f s) =
        σ⁻¹ * ((∑ k, coefS (w k) (B.comp b i k) s) * (σ * deriv f s - B.lam i * f s)) := fun s => by
      field_simp
    simp only [e4]
    rw [integral_const_mul, h1, mul_zero]
  -- almost every slice vanishes
  have h1 : ∀ᵐ s : ℝ, ∀ k, ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), w k (s, t) = 0 := by
    filter_upwards [ae_all_iff.2 hW, ae_all_iff.2 fun k => ae_slice_memLp (w k)] with s h1 h2
    exact B.slice_zero hs h2 h1
  intro k
  refine Lp.ext ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 cyl).symm
  have hm : MeasurableSet {x : ℝ × ℝ | w k x = 0} :=
    (Lp.stronglyMeasurable (w k)).measurable (measurableSet_singleton 0)
  exact (Measure.ae_prod_mem_iff_ae_ae_mem hm).2 (h1.mono fun s hs => hs k)

end SFT.Fredholm
