import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Weyl's lemma in the plane

An integrable function `f` on `ℂ` with `∫ f Δψ = 0` for all test functions `ψ` with support in an
open set `U` is almost everywhere equal to a harmonic function near each point of `U`
(H. Weyl, *The method of orthogonal projection in potential theory*, 1940).

The proof: for a radial kernel `k` of total mass one and small support, `f ⋆ k` is smooth and
harmonic inside `U`.  If `ρ_n` is a sequence of mollifiers, then `f ⋆ ρ_n` is harmonic as well, so
`f ⋆ ρ_n = (f ⋆ ρ_n) ⋆ k = (f ⋆ k) ⋆ ρ_n` by the mean value property.  The left side tends to `f`
almost everywhere, the right side to `f ⋆ k`.

* `p1uaLap`: the Laplacian by second partial derivatives; `p1ua_lap_eq`: it is Mathlib's.
* `p1ua_radial`: the mean value property for a radial kernel.
* **`p1ua_weyl`**: Weyl's lemma.
-/

set_option maxSynthPendingDepth 3

open scoped ContDiff Topology Convolution
open Set Function Filter Metric MeasureTheory InnerProductSpace
open Complex (I)
open ContinuousLinearMap (mul)

noncomputable section

namespace GWMemoir

/-! ## 1. The Laplacian -/

/-- The Laplacian of a function on `ℂ`, `∂_x ∂_x ψ + ∂_y ∂_y ψ`. -/
def p1uaLap (ψ : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (fun w => fderiv ℝ ψ w 1) z 1 + fderiv ℝ (fun w => fderiv ℝ ψ w I) z I

lemma p1ua_contDiff_d {ψ : ℂ → ℝ} (h : ContDiff ℝ ∞ ψ) (v : ℂ) :
    ContDiff ℝ ∞ fun w => fderiv ℝ ψ w v :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma p1ua_hcs_d {ψ : ℂ → ℝ} (h : HasCompactSupport ψ) (v : ℂ) :
    HasCompactSupport fun w => fderiv ℝ ψ w v :=
  h.fderiv_apply (𝕜 := ℝ) v

lemma p1ua_lap_eq {ψ : ℂ → ℝ} (h : ContDiff ℝ ∞ ψ) : Laplacian.laplacian ψ = p1uaLap ψ := by
  have h2 : Differentiable ℝ (fderiv ℝ ψ) :=
    (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have e : ∀ v z, fderiv ℝ (fun w => fderiv ℝ ψ w v) z v = fderiv ℝ (fderiv ℝ ψ) z v v :=
    fun v z => by
      rw [fderiv_clm_apply (h2 z) (differentiableAt_const v)]
      simp
  funext z
  rw [laplacian_eq_iteratedFDeriv_complexPlane, p1uaLap, e, e]
  simp [iteratedFDeriv_two_apply]

lemma p1ua_continuous_lap {ψ : ℂ → ℝ} (h : ContDiff ℝ ∞ ψ) : Continuous (p1uaLap ψ) :=
  ((p1ua_contDiff_d (p1ua_contDiff_d h 1) 1).continuous).add
    (p1ua_contDiff_d (p1ua_contDiff_d h I) I).continuous

lemma p1ua_hcs_lap {ψ : ℂ → ℝ} (h : HasCompactSupport ψ) : HasCompactSupport (p1uaLap ψ) :=
  (p1ua_hcs_d (p1ua_hcs_d h 1) 1).add (p1ua_hcs_d (p1ua_hcs_d h I) I)

/-! ## 2. Convolution with a test function -/

section Conv

variable {f : ℂ → ℝ} (hf : Integrable f) {k : ℂ → ℝ} (hk : ContDiff ℝ ∞ k)
  (hkc : HasCompactSupport k)

include hf hk hkc

lemma p1ua_conv_contDiff : ContDiff ℝ ∞ (f ⋆[mul ℝ ℝ, volume] k) :=
  hkc.contDiff_convolution_right _ hf.locallyIntegrable hk

lemma p1ua_conv_d (v : ℂ) : (fun x => fderiv ℝ (f ⋆[mul ℝ ℝ, volume] k) x v) =
    f ⋆[mul ℝ ℝ, volume] fun z => fderiv ℝ k z v := by
  funext x
  rw [(hkc.hasFDerivAt_convolution_right (mul ℝ ℝ) hf.locallyIntegrable
    (hk.of_le (by simp)) x).fderiv]
  exact convolution_precompR_apply (mul ℝ ℝ) hf.locallyIntegrable (hkc.fderiv (𝕜 := ℝ))
    (hk.continuous_fderiv (by simp)) x v

lemma p1ua_conv_lap (x : ℂ) :
    p1uaLap (f ⋆[mul ℝ ℝ, volume] k) x = ∫ t, f t * p1uaLap k (x - t) := by
  have e : ∀ v, fderiv ℝ (fun w => fderiv ℝ (f ⋆[mul ℝ ℝ, volume] k) w v) x v =
      ∫ t, f t * fderiv ℝ (fun w => fderiv ℝ k w v) (x - t) v := fun v => by
    rw [p1ua_conv_d hf hk hkc v]
    exact congrFun (p1ua_conv_d hf (p1ua_contDiff_d hk v) (p1ua_hcs_d hkc v) v) x
  have hi : ∀ v, Integrable fun t => f t * fderiv ℝ (fun w => fderiv ℝ k w v) (x - t) v :=
    fun v => (p1ua_hcs_d (p1ua_hcs_d hkc v) v).convolutionExists_right (mul ℝ ℝ)
      hf.locallyIntegrable (p1ua_contDiff_d (p1ua_contDiff_d hk v) v).continuous x
  rw [p1uaLap, e, e, ← integral_add (hi 1) (hi I)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [p1uaLap]; ring

/-- `f ⋆ k` is harmonic where the support of `k(x - ·)` lies in `U`. -/
lemma p1ua_conv_harm {U : Set ℂ} (hU : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U → ∫ z, f z * p1uaLap ψ z = 0)
    {a : ℂ} {r s : ℝ} (hks : tsupport k ⊆ closedBall 0 r) (hs : closedBall a (r + s) ⊆ U) :
    HarmonicOnNhd (f ⋆[mul ℝ ℝ, volume] k) (ball a s) := by
  have hc := p1ua_conv_contDiff hf hk hkc
  have key : ∀ x ∈ ball a s, p1uaLap (f ⋆[mul ℝ ℝ, volume] k) x = 0 := by
    intro x hx
    rw [p1ua_conv_lap hf hk hkc]
    set ψ : ℂ → ℝ := fun t => k (x - t) with hψ
    have h1 : ContDiff ℝ ∞ ψ := hk.comp (contDiff_const.sub contDiff_id)
    have h2 : tsupport ψ ⊆ closedBall x r := by
      refine closure_minimal (fun t ht => ?_) isClosed_closedBall
      have := hks (subset_tsupport _ (show x - t ∈ support k from ht))
      rw [mem_closedBall_zero_iff] at this
      rwa [mem_closedBall, dist_comm, dist_eq_norm]
    have h3 : HasCompactSupport ψ :=
      (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _) h2
    have h4 := hU ψ h1 h3 (h2.trans fun t ht => hs (by
      rw [mem_closedBall] at ht ⊢
      rw [mem_ball] at hx
      linarith [dist_triangle t x a]))
    have e1 : ∀ (g : ℂ → ℝ), Differentiable ℝ g → ∀ v t,
        fderiv ℝ (fun t => g (x - t)) t v = -fderiv ℝ g (x - t) v := fun g hg v t => by
      have h5 : HasFDerivAt (fun t : ℂ => x - t) (-ContinuousLinearMap.id ℝ ℂ) t :=
        (hasFDerivAt_id t).const_sub x
      have := ((hg (x - t)).hasFDerivAt.comp t h5).fderiv
      rw [show (fun t => g (x - t)) = g ∘ fun t => x - t from rfl, this]
      simp
    have e2 : p1uaLap ψ = fun t => p1uaLap k (x - t) := by
      have h6 : ∀ v t, fderiv ℝ (fun w => fderiv ℝ ψ w v) t v =
          fderiv ℝ (fun w => fderiv ℝ k w v) (x - t) v := fun v t => by
        have : (fun w => fderiv ℝ ψ w v) = fun w => -(fun u => fderiv ℝ k u v) (x - w) := by
          funext w; exact e1 k (hk.differentiable (by simp)) v w
        rw [this, fderiv_fun_neg, neg_apply,
          e1 _ ((p1ua_contDiff_d hk v).differentiable (by simp)), neg_neg]
      funext t
      rw [p1uaLap, h6, h6, p1uaLap]
    rw [e2] at h4
    exact h4
  intro x hx
  refine ⟨(contDiff_infty.1 hc 2).contDiffAt, ?_⟩
  rw [p1ua_lap_eq hc]
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy using key y hy

omit hk in
/-- `(f ⋆ k) ⋆ l = f ⋆ (k ⋆ l)` for continuous kernels of compact support. -/
lemma p1ua_conv_assoc (hk : Continuous k) {l : ℂ → ℝ} (hl : Continuous l)
    (hlc : HasCompactSupport l) :
    (f ⋆[mul ℝ ℝ, volume] k) ⋆[mul ℝ ℝ, volume] l =
      f ⋆[mul ℝ ℝ, volume] (k ⋆[mul ℝ ℝ, volume] l) := by
  funext x
  refine convolution_assoc (mul ℝ ℝ) (mul ℝ ℝ) (mul ℝ ℝ) (mul ℝ ℝ)
    (fun a b c => by simp [mul_assoc]) hf.aestronglyMeasurable hk.aestronglyMeasurable
    hl.aestronglyMeasurable
    (Eventually.of_forall fun y => hkc.convolutionExists_right _ hf.locallyIntegrable hk y)
    (Eventually.of_forall fun y => hlc.norm.convolutionExists_right _
      hk.norm.locallyIntegrable hl.norm y) ?_
  exact (hkc.norm.convolution (mul ℝ ℝ) hlc.norm).convolutionExists_right _
    hf.norm.locallyIntegrable
    (hlc.norm.continuous_convolution_right _ hk.norm.locallyIntegrable hl.norm) x

end Conv

/-! ## 3. The mean value property with a radial kernel -/

/-- **The mean value property for a radial kernel.** -/
theorem p1ua_radial {g k : ℂ → ℝ} (hg : Continuous g) (hk : Continuous k)
    (hrad : ∀ (θ : ℝ) z, k (Complex.exp (θ * I) * z) = k z) {r : ℝ}
    (hks : ∀ z, r < ‖z‖ → k z = 0) {x : ℂ} (hh : HarmonicOnNhd g (closedBall x r)) :
    ∫ t, g (x + t) * k t = g x * ∫ t, k t := by
  have hkc : HasCompactSupport k := HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) r)
    fun z hz => hks z (by rwa [mem_closedBall_zero_iff, not_le] at hz)
  set A := ∫ t, g (x + t) * k t with hA
  set F : ℝ → ℂ → ℝ := fun θ t => g (x + Complex.exp (θ * I) * t) * k t with hF
  have hFc : Continuous (uncurry F) := by
    simp only [hF, uncurry_def]; fun_prop
  -- each rotation
  have h1 : ∀ θ : ℝ, ∫ t, F θ t = A := fun θ => by
    let R := rotation (Circle.exp θ)
    have hR : ∀ t, R t = Complex.exp (θ * I) * t := fun t => by
      simp [R, rotation_apply, Circle.coe_exp]
    have h2 := (R.measurePreserving.integral_comp
      R.toHomeomorph.measurableEmbedding (fun t => g (x + t) * k t))
    rw [hA, ← h2]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hF]
    rw [hR, hrad]
  -- the average over the rotations
  have h3 : ∀ t, ∫ θ in (0 : ℝ)..2 * Real.pi, F θ t = 2 * Real.pi * (g x * k t) := fun t => by
    by_cases ht : r < ‖t‖
    · simp [hF, hks t ht]
    · push Not at ht
      have h4 : Real.circleAverage g x ‖t‖ = g x := by
        refine InnerProductSpace.HarmonicOnNhd.circleAverage_eq fun z hz => hh z ?_
        rw [abs_norm] at hz
        exact closedBall_subset_closedBall ht hz
      rw [Real.circleAverage_eq_integral_add (Complex.arg t), smul_eq_mul,
        inv_mul_eq_iff_eq_mul₀ (by positivity)] at h4
      simp only [hF]
      rw [intervalIntegral.integral_mul_const, ← mul_assoc, ← h4]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [circleMap]
      congr 2
      nth_rewrite 1 [← Complex.norm_mul_exp_arg_mul_I t]
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
  have h5 : ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ t, F θ t = ∫ t, ∫ θ in (0 : ℝ)..2 * Real.pi, F θ t := by
    have h2p : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    simp only [intervalIntegral.integral_of_le h2p]
    refine integral_integral_swap ?_
    -- a continuous function with support in a compact set
    have hK : IsCompact ((Icc 0 (2 * Real.pi)) ×ˢ tsupport k) := isCompact_Icc.prod hkc
    have h6 : IntegrableOn (uncurry F) ((Icc 0 (2 * Real.pi)) ×ˢ univ) (volume.prod volume) := by
      refine (hFc.continuousOn.integrableOn_compact hK).of_forall_sdiff_eq_zero
        (measurableSet_Icc.prod MeasurableSet.univ) fun p hp => ?_
      have : p.2 ∉ tsupport k := fun h => hp.2 ⟨hp.1.1, h⟩
      simp [hF, uncurry, image_eq_zero_of_notMem_tsupport this]
    have h7 := h6.mono_set (prod_mono_left (t := (univ : Set ℂ)) Ioc_subset_Icc_self)
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h7
  simp only [h1, h3] at h5
  rw [intervalIntegral.integral_const, integral_const_mul, integral_const_mul, sub_zero,
    smul_eq_mul] at h5
  exact mul_left_cancel₀ (by positivity) h5

/-- **A radial kernel**: smooth, invariant under rotations, with support in the disc of radius `r`
and total mass one. -/
lemma p1ua_exists_kernel {r : ℝ} (hr : 0 < r) : ∃ k : ℂ → ℝ, ContDiff ℝ ∞ k ∧
    (∀ (θ : ℝ) z, k (Complex.exp (θ * I) * z) = k z) ∧ (∀ z, r ≤ ‖z‖ → k z = 0) ∧
    ∫ t, k t = 1 := by
  set q : ℂ → ℝ := fun z => Real.smoothTransition (1 - ‖z‖ ^ 2 / r ^ 2) with hq
  have h1 : ContDiff ℝ ∞ q :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))
  have h0 : ∀ z, r ≤ ‖z‖ → q z = 0 := fun z hz => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have : 1 ≤ ‖z‖ ^ 2 / r ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hr.le hz 2
    linarith
  have hc : HasCompactSupport q := HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) r)
    fun z hz => h0 z (by rw [mem_closedBall_zero_iff, not_le] at hz; exact hz.le)
  have hpos : 0 < ∫ t, q t := by
    refine h1.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc
      (fun z => Real.smoothTransition.nonneg _) (x := 0) ?_
    simp [hq]
  refine ⟨fun z => (∫ t, q t)⁻¹ * q z, contDiff_const.mul h1, fun θ z => ?_, fun z hz => ?_, ?_⟩
  · simp [hq, Complex.norm_exp_ofReal_mul_I]
  · simp [h0 z hz]
  · rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

/-! ## 4. Weyl's lemma -/

/-- **Weyl's lemma**: an integrable `f` on `ℂ` with `∫ f Δψ = 0` for all test functions `ψ` with
support in `U` is almost everywhere on the disc of radius `r` at `a` equal to a harmonic function,
if the disc of radius `3 r` lies in `U`. -/
theorem p1ua_weyl {f : ℂ → ℝ} (hf : Integrable f) {U : Set ℂ}
    (hU : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ z, f z * p1uaLap ψ z = 0)
    {a : ℂ} {r : ℝ} (hr : 0 < r) (hU3 : closedBall a (3 * r) ⊆ U) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ HarmonicOnNhd g (ball a r) ∧
      ∀ᵐ z, z ∈ ball a r → f z = g z := by
  obtain ⟨k, hk, hkrad, hks, hk1⟩ := p1ua_exists_kernel (r := r / 2) (by positivity)
  have hkt : tsupport k ⊆ closedBall 0 (r / 2) := closure_minimal (fun z hz => by
    by_contra h
    rw [mem_closedBall_zero_iff, not_le] at h
    exact hz (hks z h.le)) isClosed_closedBall
  have hkc : HasCompactSupport k :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hkt
  have hsub : ∀ {s t : ℝ}, s + t ≤ 3 * r → closedBall a (s + t) ⊆ U := fun h =>
    (closedBall_subset_closedBall h).trans hU3
  set g := f ⋆[mul ℝ ℝ, volume] k with hg
  have hgs : ContDiff ℝ ∞ g := p1ua_conv_contDiff hf hk hkc
  refine ⟨g, hgs, p1ua_conv_harm hf hk hkc hU hkt (hsub (by linarith)), ?_⟩
  -- the mollifiers
  let ρ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨r / 2 / (n + 1) / 2, r / 2 / (n + 1), by positivity, by
      have : (0 : ℝ) < r / 2 / (n + 1) := by positivity
      linarith⟩
  have hρ : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r / 2)
    simpa [ρ, div_eq_mul_inv] using this
  have hρr : ∀ n, (ρ n).rOut ≤ r / 2 := fun n =>
    div_le_self (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    (φ := ρ) (K := 2) hρ (Eventually.of_forall fun n => by simp only [ρ]; linarith)
    hf.locallyIntegrable
  filter_upwards [hlim] with x hx hxa
  have hlim' := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hρ
    hgs.continuous x
  refine tendsto_nhds_unique hx (hlim'.congr fun n => ?_)
  -- the identity `(f ⋆ k) ⋆ ρ = f ⋆ ρ` on the disc
  set p : ℂ → ℝ := (ρ n).normed volume with hp
  have hps : ContDiff ℝ ∞ p := (ρ n).contDiff_normed
  have hpc : HasCompactSupport p := (ρ n).hasCompactSupport_normed
  have hpt : tsupport p ⊆ closedBall 0 (r / 2) := by
    rw [hp, (ρ n).tsupport_normed_eq]; exact closedBall_subset_closedBall (hρr n)
  have hcomm : ∀ u v : ℂ → ℝ, u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v =
      v ⋆[mul ℝ ℝ, volume] u := fun u v => by
    rw [← convolution_flip]
    congr 1
    ext; simp
  have hcomm' : ∀ u v : ℂ → ℝ, u ⋆[mul ℝ ℝ, volume] v = v ⋆[mul ℝ ℝ, volume] u := fun u v => by
    rw [← convolution_flip]
    congr 1
    ext; simp
  rw [hcomm, hcomm, hg, p1ua_conv_assoc hf hkc hk.continuous hps.continuous hpc, hcomm' k p,
    ← p1ua_conv_assoc hf hpc hps.continuous hk.continuous hkc]
  set G := f ⋆[mul ℝ ℝ, volume] p with hG
  have hGh : HarmonicOnNhd G (ball a (2 * r)) :=
    p1ua_conv_harm hf hps hpc hU hpt (hsub (by linarith))
  have h1 := p1ua_radial (g := G) (x := x) (p1ua_conv_contDiff hf hps hpc).continuous
    hk.continuous hkrad (r := r / 2) (fun z hz => hks z hz.le) (hGh.mono fun z hz => by
      rw [mem_closedBall] at hz
      rw [mem_ball] at hxa ⊢
      linarith [dist_triangle z x a])
  rw [hk1, mul_one] at h1
  rw [convolution_def, ← h1, ← integral_sub_left_eq_self _ volume x]
  have hkneg : ∀ z, k (-z) = k z := fun z => by
    have := hkrad Real.pi z
    rwa [Complex.exp_pi_mul_I, neg_one_mul] at this
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [hkneg]

end GWMemoir
