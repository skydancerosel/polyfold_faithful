import GWMemoir.P1NLocAdd
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The exponential map of the round sphere is a local addition

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.6 (3).  For the
round metric of `S² ⊂ ℝ³` the exponential map is `exp_q(v) = cos|v| q + (sin|v| / |v|) v`; here
`v ∈ T_q S² = q^⊥` is read through `T ι = GWMemoir.incD`.

* `p1kvCos`, `p1kvSinc`: the smooth functions with `p1kvCos (x²) = cos x`, `p1kvSinc (x²) = sinc x`;
* **`p1kvRound`**: the exponential map on `{(q, v) : |v| < π}` is a `LocalAddition`;
  **`p1kvRound_coe`**: the formula;
* **`p1kvRound_curve`**: the curves `t ↦ exp_q(t v)` satisfy the equation `γ'' = -|v|² γ` of the
  great circles, with `γ(0) = q` and `γ'(0) = v`.  This is the geodesic equation of the sphere;
  that these curves minimize the Riemannian distance (`LocalAddition.IsGeodesicFor`) is not stated
  here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Nat
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. The functions `cos √t` and `sin √t / √t` -/

/-- The coefficients `(-1)ⁿ / (2n + j)!`. -/
def p1kvCf (j n : ℕ) : ℝ := (-1) ^ n / ((2 * n + j)! : ℝ)

lemma p1kvCf_radius (j : ℕ) :
    (FormalMultilinearSeries.ofScalars ℝ (p1kvCf j)).radius = ⊤ := by
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ _
    (Eventually.of_forall fun n => by unfold p1kvCf; positivity) ?_
  have h : ∀ n : ℕ, ‖p1kvCf j n.succ‖ / ‖p1kvCf j n‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
    unfold p1kvCf
    have e : 2 * n.succ + j = (2 * n + j) + 1 + 1 := by simp only [Nat.succ_eq_add_one]; ring
    rw [e, Nat.factorial_succ, Nat.factorial_succ]
    have hf : (0 : ℝ) < ((2 * n + j)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
    simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast]
    push_cast
    have h1 : (n : ℝ) + 1 ≤ (2 * n + j + 1 + 1) * (2 * n + j + 1) := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      have : (0 : ℝ) ≤ j := j.cast_nonneg
      nlinarith [mul_nonneg ‹(0 : ℝ) ≤ n› ‹(0 : ℝ) ≤ j›, sq_nonneg (n : ℝ), sq_nonneg (j : ℝ)]
    refine le_trans (le_of_eq ?_) (one_div_le_one_div_of_le (by positivity) h1)
    field_simp
  exact squeeze_zero (fun n => by positivity) h tendsto_one_div_add_atTop_nhds_zero_nat

/-- The function `Σ (-1)ⁿ tⁿ / (2n + j)!`. -/
def p1kvFn (j : ℕ) (t : ℝ) : ℝ := (FormalMultilinearSeries.ofScalars ℝ (p1kvCf j)).sum t

lemma p1kvFn_ball (j : ℕ) : HasFPowerSeriesOnBall (p1kvFn j)
    (FormalMultilinearSeries.ofScalars ℝ (p1kvCf j)) 0 ⊤ := by
  have h := (FormalMultilinearSeries.ofScalars ℝ (p1kvCf j)).hasFPowerSeriesOnBall
    (by rw [p1kvCf_radius]; exact ENNReal.zero_lt_top)
  rwa [p1kvCf_radius] at h

lemma p1kvFn_contDiff (j : ℕ) : ContDiff ℝ ∞ (p1kvFn j) :=
  contDiff_iff_contDiffAt.2 fun t => ((p1kvFn_ball j).analyticAt_of_mem (by simp)).contDiffAt

lemma p1kvFn_hasSum (j : ℕ) (t : ℝ) : HasSum (fun n => p1kvCf j n * t ^ n) (p1kvFn j t) := by
  have h := (p1kvFn_ball j).hasSum (y := t) (by simp)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using h

/-- `cos √t`, as a smooth function on `ℝ`. -/
def p1kvCos : ℝ → ℝ := p1kvFn 0

/-- `sin √t / √t`, as a smooth function on `ℝ`. -/
def p1kvSinc : ℝ → ℝ := p1kvFn 1

lemma p1kvCos_sq (x : ℝ) : p1kvCos (x ^ 2) = Real.cos x :=
  (p1kvFn_hasSum 0 (x ^ 2)).unique ((Real.hasSum_cos x).congr_fun fun n => by
    simp only [p1kvCf, add_zero, pow_mul]; ring)

lemma p1kvSinc_sq (x : ℝ) : p1kvSinc (x ^ 2) = Real.sinc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h := p1kvFn_hasSum 1 0
    have h1 := h.unique (hasSum_single 0 fun n hn => by rw [zero_pow hn, mul_zero])
    rw [Real.sinc_zero, zero_pow two_ne_zero]
    exact h1.trans (by simp [p1kvCf])
  · rw [Real.sinc_of_ne_zero hx, eq_div_iff hx]
    exact ((p1kvFn_hasSum 1 (x ^ 2)).mul_right x).unique ((Real.hasSum_sin x).congr_fun fun n => by
      simp only [p1kvCf, pow_succ, pow_mul]; ring)

/-! ## 2. The lift to `ℝ³` -/

/-- `(q, w) ↦ cos|w| q + (sin|w| / |w|) w`. -/
def p1kvRF (q w : E3) : E3 := p1kvCos (‖w‖ ^ 2) • q + p1kvSinc (‖w‖ ^ 2) • w

lemma p1kvRF_eq (q w : E3) : p1kvRF q w = Real.cos ‖w‖ • q + Real.sinc ‖w‖ • w := by
  rw [p1kvRF, p1kvCos_sq, p1kvSinc_sq]

lemma contDiff_p1kvRF : ContDiff ℝ ∞ fun z : E3 × E3 => p1kvRF z.1 z.2 :=
  (((p1kvFn_contDiff 0).comp (contDiff_snd.norm_sq ℝ)).smul contDiff_fst).add
    (((p1kvFn_contDiff 1).comp (contDiff_snd.norm_sq ℝ)).smul contDiff_snd)

lemma p1kv_sinc_mul (x : ℝ) : Real.sinc x * x = Real.sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]

lemma p1kvRF_inner {q w : E3} (hq : ‖q‖ = 1) (h : inner ℝ q w = 0) :
    inner ℝ q (p1kvRF q w) = Real.cos ‖w‖ := by
  rw [p1kvRF_eq, inner_add_right, inner_smul_right, inner_smul_right, h,
    real_inner_self_eq_norm_sq, hq]
  ring

lemma p1kvRF_norm {q w : E3} (hq : ‖q‖ = 1) (h : inner ℝ q w = 0) : ‖p1kvRF q w‖ = 1 := by
  have h1 : ‖p1kvRF q w‖ ^ 2 = 1 := by
    rw [p1kvRF_eq, norm_add_sq_real, inner_smul_left, inner_smul_right, h, norm_smul, norm_smul,
      hq, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, sq_abs]
    have h2 : (|Real.sinc ‖w‖| * ‖w‖) ^ 2 = Real.sin ‖w‖ ^ 2 := by
      rw [mul_pow, sq_abs, ← mul_pow, p1kv_sinc_mul]
    rw [h2]
    simp [Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (p1kvRF q w)]

/-- The derivative of `w ↦ cos|w| q + (sin|w| / |w|) w` at `0` is the identity. -/
lemma p1kvRF_deriv (q : E3) : HasFDerivAt (p1kvRF q) (ContinuousLinearMap.id ℝ E3) 0 := by
  have hs : HasFDerivAt (fun w : E3 => ‖w‖ ^ 2) (0 : E3 →L[ℝ] ℝ) 0 := by
    have h := (hasStrictFDerivAt_norm_sq (0 : E3)).hasFDerivAt
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp
  have key : ∀ j, HasFDerivAt (fun w : E3 => p1kvFn j (‖w‖ ^ 2)) (0 : E3 →L[ℝ] ℝ) 0 := fun j => by
    have h := ((p1kvFn_contDiff j).differentiable (by simp) (‖(0 : E3)‖ ^ 2)).hasFDerivAt.comp
      (0 : E3) hs
    rwa [ContinuousLinearMap.comp_zero] at h
  have h := ((key 0).smul_const q).add ((key 1).smul (hasFDerivAt_id (0 : E3)))
  have e1 : p1kvFn 1 0 = 1 := by
    have h := p1kvSinc_sq 0
    rwa [Real.sinc_zero, zero_pow two_ne_zero] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp [e1]

/-! ## 3. The exponential map -/

attribute [local irreducible] p1kvRF

/-- The exponential map of the round sphere. -/
def p1kvRex (p : TangentBundle 𝓘(ℝ, E2) S2) : S2 := retr (p1kvRF (p.proj : E3) (incD p.proj p.2))

lemma p1kvRex_ne (q : S2) (v : E2) : p1kvRF (q : E3) (incD q v) ≠ 0 := fun h => by
  have := p1kvRF_norm (norm_eq_of_mem_sphere q) (inner_incD q v)
  rw [h, norm_zero] at this
  exact zero_ne_one this

lemma p1kvRex_coe' (q : S2) (v : E2) :
    ((p1kvRex ⟨q, v⟩ : S2) : E3) = p1kvRF (q : E3) (incD q v) := by
  refine (ncM_retr_coe (p1kvRex_ne q v)).trans ?_
  rw [p1kvRF_norm (norm_eq_of_mem_sphere q) (inner_incD q v), inv_one, one_smul]

lemma contMDiff_p1kvRL : ContMDiff 𝓘(ℝ, E2).tangent 𝓘(ℝ, E3) ∞
    (fun p : TangentBundle 𝓘(ℝ, E2) S2 => p1kvRF (p.proj : E3) (incD p.proj p.2)) := by
  have h1 : ContMDiff 𝓘(ℝ, E3 × E3) 𝓘(ℝ, E3) ∞ (fun z : E3 × E3 => p1kvRF z.1 z.2) :=
    contDiff_p1kvRF.contMDiff
  have h2 : ContMDiff 𝓘(ℝ, E2).tangent 𝓘(ℝ, E3 × E3) ∞
      (fun p : TangentBundle 𝓘(ℝ, E2) S2 => ((p.proj : E3), incD p.proj p.2)) :=
    contMDiff_p1l_proj.prodMk_space contMDiff_p1l_incD
  exact ContMDiff.comp (g := fun z : E3 × E3 => p1kvRF z.1 z.2) h1 h2

lemma contMDiff_p1kvRex : ContMDiff 𝓘(ℝ, E2).tangent 𝓘(ℝ, E2) ∞ p1kvRex := fun p =>
  ContMDiffAt.comp (I' := 𝓘(ℝ, E3)) (g := retr)
    (f := fun p : TangentBundle 𝓘(ℝ, E2) S2 => p1kvRF (p.proj : E3) (incD p.proj p.2)) p
    (ncM_contMDiffAt_retr (p1kvRex_ne p.proj p.2)) (contMDiff_p1kvRL p)

lemma p1kvRex_zero (q : S2) : p1kvRex ⟨q, 0⟩ = q := Subtype.ext <| by
  refine (p1kvRex_coe' q (0 : E2)).trans ?_
  rw [map_zero, p1kvRF_eq]
  simp

lemma p1kvRex_deriv (q : S2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun v : E2 => p1kvRex ⟨q, v⟩) 0 = ContinuousLinearMap.id ℝ E2 := by
  have hl0 : HasFDerivAt (fun v : E2 => p1kvRF (q : E3) (incD q v)) (incD q) 0 := by
    have h0 : HasFDerivAt (p1kvRF (q : E3)) (ContinuousLinearMap.id ℝ E3) (incD q 0) := by
      rw [map_zero]; exact p1kvRF_deriv q
    exact h0.comp (0 : E2) (incD q).hasFDerivAt
  have hl : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (fun v : E2 => p1kvRF (q : E3) (incD q v)) 0 :=
    hl0.differentiableAt.mdifferentiableAt
  have hl' : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (fun v : E2 => p1kvRF (q : E3) (incD q v)) 0 = incD q := by
    rw [mfderiv_eq_fderiv, hl0.fderiv]
  have h0 : p1kvRF (q : E3) (incD q 0) = q := by rw [map_zero, p1kvRF_eq]; simp
  have hr : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (p1kvRF (q : E3) (incD q 0)) := by
    rw [h0]
    exact (contMDiffAt_retr q).mdifferentiableAt (by simp)
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (retr ∘ fun v : E2 => p1kvRF (q : E3) (incD q v)) 0 = _
  rw [mfderiv_comp 0 hr hl, hl']
  refine ContinuousLinearMap.ext fun e => ?_
  change mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (p1kvRF (q : E3) (incD q 0)) (incD q e) = e
  rw [h0]
  exact retrD_incD q e

/-! ## 4. The inverse -/

/-- The inverse of the exponential map at `q`, on `S² \ {-q}`. -/
def p1kvRinv (q y : S2) : E2 :=
  retrD q ((Real.sinc (Real.arccos (inner ℝ (q : E3) (y : E3))))⁻¹ •
    ((y : E3) - (inner ℝ (q : E3) (y : E3)) • (q : E3)))

lemma p1kv_sinc_pos {x : ℝ} (h0 : 0 ≤ x) (h : x < Real.pi) : 0 < Real.sinc x := by
  rcases h0.eq_or_lt with rfl | h0
  · simp
  · rw [Real.sinc_of_ne_zero h0.ne']; exact div_pos (Real.sin_pos_of_pos_of_lt_pi h0 h) h0

lemma p1kvRex_inner (q : S2) (v : E2) :
    inner ℝ (q : E3) ((p1kvRex ⟨q, v⟩ : S2) : E3) = Real.cos ‖incD q v‖ := by
  rw [p1kvRex_coe', p1kvRF_inner (norm_eq_of_mem_sphere q) (inner_incD q v)]

lemma p1kvRinv_ex (q : S2) {v : E2} (hv : ‖incD q v‖ < Real.pi) :
    p1kvRinv q (p1kvRex ⟨q, v⟩) = v := by
  unfold p1kvRinv
  rw [p1kvRex_inner, Real.arccos_cos (norm_nonneg _) hv.le, p1kvRex_coe', p1kvRF_eq,
    add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ (p1kv_sinc_pos (norm_nonneg _) hv).ne', one_smul, retrD_incD]

/-- The complement of `-q`. -/
def p1kvRD (q : S2) : Set S2 := {y | -1 < inner ℝ (q : E3) (y : E3)}

lemma p1kvRinv_cont (q : S2) : ContinuousOn (p1kvRinv q) (p1kvRD q) := by
  have hc : Continuous fun y : S2 => inner ℝ (q : E3) (y : E3) :=
    continuous_const.inner continuous_subtype_val
  refine (retrD q).continuous.comp_continuousOn (ContinuousOn.fun_smul ?_ ?_)
  · refine ((Real.continuous_sinc.comp Real.continuous_arccos).comp hc).continuousOn.inv₀
      fun y hy => (p1kv_sinc_pos (Real.arccos_nonneg _) ?_).ne'
    exact lt_of_le_of_ne (Real.arccos_le_pi _) fun h => not_le.2 hy (Real.arccos_eq_pi.1 h)
  · exact (continuous_subtype_val.sub (hc.smul continuous_const)).continuousOn

lemma p1kvRex_mem (q : S2) {v : E2} (hv : ‖incD q v‖ < Real.pi) :
    p1kvRex ⟨q, v⟩ ∈ p1kvRD q := by
  change -1 < inner ℝ (q : E3) ((p1kvRex ⟨q, v⟩ : S2) : E3)
  rw [p1kvRex_inner, ← Real.cos_pi]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (norm_nonneg _) le_rfl hv

/-- The set `|v| < π` of the tangent bundle. -/
def p1kvRO : Set (TangentBundle 𝓘(ℝ, E2) S2) := {p | ‖incD p.proj p.2‖ < Real.pi}

lemma p1kvRex_emb (q : S2) : Topology.IsEmbedding (fun v : {v : TangentSpace 𝓘(ℝ, E2) q //
      (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈ p1kvRO} => p1kvRex ⟨q, v.1⟩) := by
  set T := {v : TangentSpace 𝓘(ℝ, E2) q // (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈ p1kvRO}
  have hg : Continuous fun v : T => p1kvRex ⟨q, v.1⟩ := by
    have hi : Continuous fun v : E2 => (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E2) S2) :=
      FiberBundle.continuous_totalSpaceMk E2 (TangentSpace 𝓘(ℝ, E2)) q
    exact (contMDiff_p1kvRex.continuous.comp hi).comp continuous_subtype_val
  let g' : T → p1kvRD q := fun v => ⟨p1kvRex ⟨q, v.1⟩, p1kvRex_mem q v.2⟩
  have hg' : Continuous g' := hg.subtype_mk _
  have hh : Continuous fun y : p1kvRD q => p1kvRinv q y := (p1kvRinv_cont q).domRestrict
  have h1 : Topology.IsEmbedding (Subtype.val : T → E2) := Topology.IsEmbedding.subtypeVal
  have h2 : (fun y : p1kvRD q => p1kvRinv q y) ∘ g' = (Subtype.val : T → E2) :=
    funext fun v => p1kvRinv_ex q v.2
  exact Topology.IsEmbedding.subtypeVal.comp (.of_comp hg' hh (by rw [h2]; exact h1))

/-- **The exponential map of the round sphere is a local addition**, on the vectors of length less
than `π`. -/
def p1kvRound : LocalAddition E2 S2 where
  O := p1kvRO
  isOpen := isOpen_lt contMDiff_p1l_incD.continuous.norm continuous_const
  zero_mem q := by
    change ‖incD q 0‖ < Real.pi
    rw [map_zero, norm_zero]; exact Real.pi_pos
  convex q := by
    have h := (convex_ball (0 : E3) Real.pi).linear_preimage (incD q : E2 →ₗ[ℝ] E3)
    have e : {v : TangentSpace 𝓘(ℝ, E2) q | (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈ p1kvRO} =
        (incD q : E2 →ₗ[ℝ] E3) ⁻¹' ball (0 : E3) Real.pi :=
      Set.ext fun v => mem_ball_zero_iff.symm
    rw [e]; exact h
  ex := p1kvRex
  smooth := contMDiff_p1kvRex.contMDiffOn
  ex_zero := p1kvRex_zero
  deriv_zero := p1kvRex_deriv
  embedding := p1kvRex_emb

/-- **The formula** `exp_q(v) = cos|v| q + (sin|v| / |v|) v`. -/
theorem p1kvRound_coe (q : S2) (v : E2) : ((p1kvRound.ex ⟨q, v⟩ : S2) : E3) =
    Real.cos ‖incD q v‖ • (q : E3) + Real.sinc ‖incD q v‖ • incD q v :=
  (p1kvRex_coe' q v).trans (p1kvRF_eq _ _)

/-- **The curves `t ↦ exp_q(t v)` are the great circles**: with `γ` this curve in `ℝ³`, `γ(0) = q`,
`γ'(0) = v`, and `γ'' = -|v|² γ`. -/
theorem p1kvRound_curve (q : S2) (v : E2) : ∃ γ' : ℝ → E3,
    (∀ t : ℝ, HasDerivAt (fun t : ℝ => ((p1kvRound.ex ⟨q, (t • v : E2)⟩ : S2) : E3)) (γ' t) t) ∧
    γ' 0 = incD q v ∧
    ∀ t : ℝ, HasDerivAt γ'
      (-(‖incD q v‖ ^ 2 • ((p1kvRound.ex ⟨q, (t • v : E2)⟩ : S2) : E3))) t := by
  set w := incD q v with hw
  set θ := ‖w‖ with hθ
  rcases eq_or_ne θ 0 with h0 | h0
  · have hw0 : w = 0 := norm_eq_zero.1 h0
    have e : ∀ t : ℝ, ((p1kvRound.ex ⟨q, (t • v : E2)⟩ : S2) : E3) = q := fun t => by
      rw [p1kvRound_coe, map_smul, ← hw, hw0]; simp
    refine ⟨fun _ => 0, fun t => ?_, hw0.symm, fun t => ?_⟩
    · rw [funext e]; exact hasDerivAt_const _ _
    · rw [h0]; simpa using hasDerivAt_const t (0 : E3)
  have e : ∀ t : ℝ, ((p1kvRound.ex ⟨q, (t • v : E2)⟩ : S2) : E3) =
      Real.cos (t * θ) • (q : E3) + (Real.sin (t * θ) * θ⁻¹) • w := fun t => by
    rw [p1kvRound_coe, map_smul, ← hw, norm_smul, Real.norm_eq_abs, smul_smul]
    have h1 : |t| * θ = |t * θ| := by rw [abs_mul, abs_of_nonneg (norm_nonneg w)]
    have h2 : Real.sinc |t * θ| = Real.sinc (t * θ) := by
      rcases abs_choice (t * θ) with h | h <;> rw [h]
      exact Real.sinc_neg _
    rw [h1, Real.cos_abs, h2]
    congr 2
    rw [← p1kv_sinc_mul (t * θ)]
    field_simp
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t * θ) θ t := fun t => by
    simpa using (hasDerivAt_id t).mul_const θ
  refine ⟨fun t => (-Real.sin (t * θ) * θ) • (q : E3) + (Real.cos (t * θ) * θ * θ⁻¹) • w,
    fun t => ?_, by simp [h0], fun t => ?_⟩
  · rw [funext e]
    exact ((hd t).cos.smul_const _).add (((hd t).sin.mul_const _).smul_const _)
  · have h := (((hd t).sin.neg.mul_const θ).smul_const (q : E3)).add
      ((((hd t).cos.mul_const θ).mul_const θ⁻¹).smul_const w)
    refine h.congr_deriv ?_
    rw [e, smul_add, smul_smul, smul_smul, neg_add, ← neg_smul, ← neg_smul]
    congr 2 <;> ring

end GWMemoir
