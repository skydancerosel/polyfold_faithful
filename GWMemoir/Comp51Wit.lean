import GWMemoir.Comp51

/-!
# Theorem 5.1: a witness with `r ≠ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.1, Theorem 5.1.

The family, parametrized by `v ∈ B = (-κ, κ) ⊆ ℝ`:
`ψ_v(s, t) = (s, t) + d(v) + r(v)(s, t) = (s + v h(s), t + v)`, with `d(v) = (0, v)` (a rotation
of `S¹`) and `r(v)(s, t) = (v h(s), 0)`, `h` a smooth bump with `h = 1` on `[2, 4]` and support in
`[1, 5]`, and `κ = 1 / (2 (C + 1))` for a bound `C` of `|h'|`.  For `v ≠ 0`, `r(v)` is not
constant (`c51_wr_ne`).

* `c51_witness`: `(d, r)` satisfy `c51_NormalForm` on `B`, and `ψ_v` maps `{s > 0}` into itself;
* `c51_witness_scSmooth`: Theorem 5.1 for this family.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (Zs famDom)

noncomputable section

namespace GWMemoir.Comp51

/-! ## 1. The bump -/

/-- A smooth bump on `ℝ`: `1` on `[2, 4]`, `0` off `(1, 5)`. -/
def c51_hb : ContDiffBump (3 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The bump as a function. -/
def c51_h (s : ℝ) : ℝ := c51_hb s

lemma contDiff_c51_h : ContDiff ℝ ∞ c51_h := c51_hb.contDiff

lemma c51_h_nonneg (s : ℝ) : 0 ≤ c51_h s := c51_hb.nonneg

lemma c51_h_le_one (s : ℝ) : c51_h s ≤ 1 := c51_hb.le_one

lemma c51_h_three : c51_h 3 = 1 := c51_hb.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)

lemma c51_h_zero {s : ℝ} (hs : 2 ≤ |s - 3|) : c51_h s = 0 :=
  c51_hb.zero_of_le_dist (by rw [Real.dist_eq]; exact hs)

lemma c51_exists_deriv_bound : ∃ C, ∀ s, ‖deriv c51_h s‖ ≤ C := by
  obtain ⟨C, hC⟩ := (contDiff_c51_h.continuous_deriv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    (show HasCompactSupport c51_h from c51_hb.hasCompactSupport).deriv.norm
  exact ⟨C, fun s => hC ⟨s, rfl⟩⟩

/-- A bound of `|h'|`. -/
def c51_C : ℝ := |c51_exists_deriv_bound.choose|

lemma c51_deriv_le (s : ℝ) : |deriv c51_h s| ≤ c51_C :=
  (c51_exists_deriv_bound.choose_spec s).trans (le_abs_self _)

lemma c51_C_nonneg : 0 ≤ c51_C := abs_nonneg _

lemma c51_h_lip (a b : ℝ) : |c51_h a - c51_h b| ≤ c51_C * |a - b| := by
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (contDiff_c51_h.differentiable (by simp)) x)
    (fun x _ => (c51_deriv_le x : ‖deriv c51_h x‖ ≤ c51_C)) (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using this

/-! ## 2. The family -/

/-- `κ = 1 / (2 (C + 1))`. -/
def c51_κ : ℝ := 1 / (2 * (c51_C + 1))

lemma c51_κ_pos : 0 < c51_κ := by have := c51_C_nonneg; unfold c51_κ; positivity

lemma c51_κ_le : c51_κ ≤ 1 / 2 := by
  have := c51_C_nonneg
  unfold c51_κ
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma c51_κ_mul {v : ℝ} (hv : |v| < c51_κ) : |v| * c51_C < 1 / 2 := by
  have h1 := c51_C_nonneg
  have h2 : c51_κ * (c51_C + 1) = 1 / 2 := by unfold c51_κ; field_simp
  nlinarith [abs_nonneg v]

/-- The parameter set `B = (-κ, κ)`. -/
def c51_wB : Set ℝ := Ioo (-c51_κ) c51_κ

lemma c51_mem_wB {v : ℝ} : v ∈ c51_wB ↔ |v| < c51_κ := by
  rw [c51_wB, mem_Ioo, abs_lt]

/-- `d(v) = (0, v)`. -/
def c51_wd (v : ℝ) : ℝ × ℝ := (0, v)

/-- `r(v)(s, t) = (v h(s), 0)`. -/
def c51_wr (z : ℝ × (ℝ × ℝ)) : ℝ × ℝ := (z.1 * c51_h z.2.1, 0)

lemma c51_wnf (v : ℝ) (x : ℝ × ℝ) :
    c51_nf c51_wd c51_wr (v, x) = (x.1 + v * c51_h x.1, x.2 + v) := by
  simp only [c51_nf, c51_wd, c51_wr]
  ext <;> simp

/-- **`r(v)` is not constant for `v ≠ 0`.** -/
theorem c51_wr_ne {v : ℝ} (hv : v ≠ 0) :
    c51_wr (v, ((3 : ℝ), (0 : ℝ))) ≠ c51_wr (v, ((10 : ℝ), (0 : ℝ))) := by
  simp only [c51_wr, c51_h_three, c51_h_zero (show (2 : ℝ) ≤ |10 - 3| by norm_num [abs_of_pos]),
    mul_one, mul_zero, ne_eq, Prod.mk.injEq, and_true]
  exact hv

lemma c51_contDiff_wr : ContDiff ℝ ∞ c51_wr :=
  (contDiff_fst.mul (contDiff_c51_h.comp (contDiff_fst.comp contDiff_snd))).prodMk contDiff_const

lemma c51_bdd_wr : c51_Bdd c51_wB c51_wr := by
  have e : c51_wr = fun z => ContinuousLinearMap.inl ℝ ℝ ℝ
      ((fun z : ℝ × (ℝ × ℝ) => id z.1) z *
        c51_h (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) z)) := by
    funext z; simp [c51_wr]
  rw [e]
  have h1 : c51_Bdd c51_wB fun z : ℝ × (ℝ × ℝ) => id z.1 := c51_Bdd.ofParam contDiff_id
  have h2 : c51_Bdd c51_wB fun z : ℝ × (ℝ × ℝ) =>
      c51_h (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) z) :=
    c51_Bdd.ofGlobal contDiff_c51_h (c51_global_of_compact contDiff_c51_h c51_hb.hasCompactSupport) _
  have hs : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => id z.1 * c51_h
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) z) :=
    contDiff_fst.mul (contDiff_c51_h.comp (ContinuousLinearMap.contDiff _))
  exact (h1.mul contDiff_fst (contDiff_c51_h.comp (ContinuousLinearMap.contDiff _)) h2).clm_comp
    hs _

/-- The derivative of `y ↦ r(v)(y)`. -/
lemma c51_norm_fderiv_wr (v : ℝ) (x : ℝ × ℝ) :
    ‖_root_.fderiv ℝ (fun y => c51_wr (v, y)) x‖ ≤ |v| * c51_C := by
  have hh : HasFDerivAt c51_h ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv c51_h x.1)) x.1 :=
    ((contDiff_c51_h.differentiable (by simp)) x.1).hasDerivAt.hasFDerivAt
  have hd : HasFDerivAt (fun y : ℝ × ℝ => c51_wr (v, y))
      ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp
        (v • ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv c51_h x.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ))) x := by
    have := (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt.comp x
      ((hh.comp x hasFDerivAt_fst).const_mul v)
    have e : (fun y : ℝ × ℝ => c51_wr (v, y)) =
        ⇑(ContinuousLinearMap.inl ℝ ℝ ℝ) ∘ fun y => v * (c51_h ∘ Prod.fst) y := by
      funext y; simp [c51_wr]
    rw [e]; exact this
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg _) c51_C_nonneg)
    fun w => ?_
  change ‖(v * (w.1 * deriv c51_h x.1), (0 : ℝ))‖ ≤ _
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 : |w.1| ≤ ‖w‖ := abs_fst_le_norm' w
  have h2 := c51_deriv_le x.1
  have := abs_nonneg v
  have := abs_nonneg w.1
  calc |v| * (|w.1| * |deriv c51_h x.1|) ≤ |v| * (‖w‖ * c51_C) := by gcongr
    _ = |v| * c51_C * ‖w‖ := by ring

lemma c51_isUnit_id_add {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} (hA : ‖A‖ < 1) :
    (ContinuousLinearMap.id ℝ (ℝ × ℝ) + A).det ≠ 0 := by
  have hu : IsUnit (ContinuousLinearMap.id ℝ (ℝ × ℝ) + A) := by
    have e : ContinuousLinearMap.id ℝ (ℝ × ℝ) + A = ((Units.oneSub (-A) (by rwa [norm_neg])) :
        (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
      rw [Units.val_oneSub, sub_neg_eq_add]; rfl
    rw [e]; exact Units.isUnit _
  exact (LinearMap.isUnit_det _ (hu.map ContinuousLinearMap.toLinearMapRingHom)).ne_zero

/-- **The witness satisfies the hypotheses of Theorem 5.1.** -/
theorem c51_witness :
    c51_NormalForm c51_wB c51_wd c51_wr ∧
      ∀ v ∈ c51_wB, ∀ x : ℝ × ℝ, 0 < x.1 → 0 < (c51_nf c51_wd c51_wr (v, x)).1 := by
  refine ⟨{ isOpen := isOpen_Ioo
            smooth_d := contDiff_const.prodMk contDiff_id
            smooth_r := c51_contDiff_wr
            per_r := fun _ _ _ => rfl
            bdd_r := c51_bdd_wr
            decay := ?_
            inj := ?_
            det_ne := ?_ }, ?_⟩
  · intro p₀ _ ε hε
    refine ⟨5, Eventually.of_forall fun v x hx => ?_⟩
    have hU : {y : ℝ × ℝ | 2 < |y.1 - 3|} ∈ 𝓝 x := by
      refine IsOpen.mem_nhds (isOpen_lt continuous_const
        (continuous_abs.comp (continuous_fst.sub continuous_const))) ?_
      show 2 < |x.1 - 3|
      have := abs_sub_abs_le_abs_sub x.1 3
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)] at this
      linarith
    have hev : (fun y => c51_wr (v, y)) =ᶠ[𝓝 x] fun _ => ((0 : ℝ), (0 : ℝ)) := by
      filter_upwards [hU] with y hy
      simp only [c51_wr, c51_h_zero hy.le, mul_zero]
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    exact hε.le
  · intro v hv x y k hxy
    simp only [c51_wnf] at hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    simp only [Prod.fst_add, Prod.snd_add, add_zero] at h1 h2
    have hv' := c51_κ_mul (c51_mem_wB.1 hv)
    have hx1 : x.1 = y.1 := by
      have e : x.1 - y.1 = v * (c51_h y.1 - c51_h x.1) := by linarith
      have hl := c51_h_lip y.1 x.1
      have hl' : |c51_h y.1 - c51_h x.1| ≤ c51_C * |x.1 - y.1| := by
        rw [abs_sub_comm x.1 y.1]; exact hl
      have ha : |x.1 - y.1| ≤ |v| * c51_C * |x.1 - y.1| :=
        calc |x.1 - y.1| = |v| * |c51_h y.1 - c51_h x.1| := by rw [e, abs_mul]
          _ ≤ |v| * (c51_C * |x.1 - y.1|) := by gcongr
          _ = |v| * c51_C * |x.1 - y.1| := by ring
      have h0 : |x.1 - y.1| = 0 := by nlinarith [abs_nonneg (x.1 - y.1)]
      have := abs_eq_zero.1 h0
      linarith
    refine ⟨k, ?_⟩
    ext
    · simp [hx1]
    · simp only [Prod.snd_add]; linarith
  · intro v hv x
    rw [c51_fderiv_nf_slice c51_contDiff_wr]
    refine c51_isUnit_id_add ((c51_norm_fderiv_wr v x).trans_lt ?_)
    have := c51_κ_mul (c51_mem_wB.1 hv)
    linarith
  · intro v hv x hx
    rw [c51_wnf]
    by_cases hx1 : x.1 ≤ 1
    · rw [c51_h_zero (by rw [abs_of_nonpos (by linarith)]; linarith), mul_zero, add_zero]
      exact hx
    · have h1 : |v * c51_h x.1| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg (c51_h_nonneg _)]
        have := c51_mem_wB.1 hv
        have := c51_κ_le
        have := c51_h_le_one x.1
        have := c51_h_nonneg x.1
        nlinarith [abs_nonneg v]
      have := neg_abs_le (v * c51_h x.1)
      show 0 < x.1 + v * c51_h x.1
      linarith

/-- **Theorem 5.1 for the witness**: `Φ(v, [u]) = [u ∘ ψ̄_v]` is sc-smooth on
`(-κ, κ) ⊕ H^{ℓ+m,δ_m}(ℝ⁺ × S¹)`. -/
theorem c51_witness_scSmooth (ℓ : ℕ) (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0) (hmono : StrictMono δs) :
    IsScSmooth (famDom (c51_Hpos ℓ δs h0 hmono) c51_wB)
      (c51_Φpos ℓ δs h0 hmono (⟨c51_witness.1.mapHyp, c51_witness.2⟩ :
        c51_PosHyp c51_wB (c51_nf c51_wd c51_wr))) :=
  (memoir_theorem_5_1_nf ℓ δs h0 hmono c51_witness.1 c51_witness.2).1

/-- The parameter set contains a `v ≠ 0`. -/
lemma c51_wB_ne : c51_κ / 2 ∈ c51_wB ∧ c51_κ / 2 ≠ 0 := by
  have := c51_κ_pos
  refine ⟨c51_mem_wB.2 ?_, by positivity⟩
  rw [abs_of_pos (by positivity)]; linarith

end GWMemoir.Comp51
