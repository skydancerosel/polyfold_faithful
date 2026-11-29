import GWMemoir.GluingUniformConst
import GWMemoir.NeckNegFull
import GWMemoir.GlueFilledOps

/-!
# Tools for the centre estimate: a cut-off on the glued cylinder, weights, traces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, proof of Proposition 5.5
(pp. 152–160), the functions `α_k^τ` of Figure 5.2.

* `glCutZ R s = ψ_{R-7}(s - 3)`: `0` for `s ≤ 2` and for `s ≥ R - 3`, `1` on `[3, R - 4]`, with
  derivatives bounded independently of `R ≥ 8` (`bound_glCutZ`) and carried by
  `[2, 3] ∪ [R - 4, R - 3]` (`iteratedDeriv_deriv_glCutZ_out`).
* The weights of Proposition 4.16 centred at `R/2`: `e^{-d|s - R/2|} ≤ e^{δ} e^{-δR/2} e^{δ|s|}` on
  `s ≤ R/2 + 1` and the mirror bound on `s ≥ R/2 - 1`, for `0 ≤ δ ≤ d` (`wtC_le_guE`,
  `wtC_le_guE_sub`); on the support of `glCutZ'` the weight is at most `e^{-d(R/2 - 4)}`.
* `trH_congr_val`: the circle average depends only on the `L²` class.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal ContDiff
open Polyfold Polyfold.CylinderSobolev

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. The cut-off `glCutZ` -/

/-- `ψ_{R-7}(s - 3)`: `0` off `(2, R - 3)`, `1` on `[3, R - 4]`. -/
def glCutZ (R s : ℝ) : ℝ := bumpZ (R - 7) (s - 3)

lemma contDiff_glCutZ (R : ℝ) : ContDiff ℝ ∞ (glCutZ R) :=
  (contDiff_bumpZ (R - 7)).comp (contDiff_id.sub contDiff_const)

lemma glCutZ_lo {R s : ℝ} (hs : s ≤ 2) : glCutZ R s = 0 := bumpZ_lo (by linarith)

lemma glCutZ_hi {R s : ℝ} (hs : R - 3 ≤ s) : glCutZ R s = 0 := bumpZ_hi (by linarith)

lemma glCutZ_one {R s : ℝ} (h1 : 3 ≤ s) (h2 : s ≤ R - 4) : glCutZ R s = 1 :=
  bumpZ_one ⟨by linarith, by linarith⟩

lemma hasCompactSupport_glCutZ (R : ℝ) : HasCompactSupport (glCutZ R) :=
  HasCompactSupport.intro (K := Icc 2 (R - 3)) isCompact_Icc fun s hs => by
    simp only [mem_Icc, not_and_or, not_le] at hs
    rcases hs with hs | hs
    · exact glCutZ_lo hs.le
    · exact glCutZ_hi hs.le

lemma mult_glCutZ (R : ℝ) (m : ℕ) : Mult m (glCutZ R) :=
  mult_of_hasCompactSupport (contDiff_glCutZ R) (hasCompactSupport_glCutZ R) m

lemma contDiff_deriv_glCutZ (R : ℝ) : ContDiff ℝ ∞ (deriv (glCutZ R)) :=
  (contDiff_infty_iff_deriv.1 (contDiff_glCutZ R)).2

lemma mult_deriv_glCutZ (R : ℝ) (m : ℕ) : Mult m (deriv (glCutZ R)) :=
  mult_of_hasCompactSupport (contDiff_deriv_glCutZ R) (hasCompactSupport_glCutZ R).deriv m

/-- The derivatives of `glCutZ R` are bounded independently of `R ≥ 8`. -/
lemma bound_glCutZ (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ R, 8 ≤ R → ∀ i ≤ k, ∀ s,
    |iteratedDeriv i (glCutZ R) s| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := bound_bumpZ k
  refine ⟨C, hC0, fun R hR i hi s => ?_⟩
  have e : glCutZ R = fun s => bumpZ (R - 7) (s - 3) := rfl
  rw [e, iteratedDeriv_comp_sub_const i (bumpZ (R - 7)) 3]
  exact hC (R - 7) (by linarith) i hi _

lemma bound_deriv_glCutZ (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ R, 8 ≤ R → ∀ i ≤ k, ∀ s,
    |iteratedDeriv i (deriv (glCutZ R)) s| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := bound_glCutZ (k + 1)
  refine ⟨C, hC0, fun R hR i hi s => ?_⟩
  rw [← iteratedDeriv_succ']
  exact hC R hR (i + 1) (by omega) s

/-- The derivative of `glCutZ R` is carried by `[2, 3] ∪ [R - 4, R - 3]`. -/
lemma iteratedDeriv_deriv_glCutZ_out {R s : ℝ} (hs : s ∉ Icc 2 3 ∪ Icc (R - 4) (R - 3))
    (i : ℕ) : iteratedDeriv i (deriv (glCutZ R)) s = 0 := by
  rw [← iteratedDeriv_succ']
  simp only [mem_union, mem_Icc, not_or, not_and_or, not_le] at hs
  obtain ⟨h1, h2⟩ := hs
  have hc : ∃ c : ℝ, glCutZ R =ᶠ[𝓝 s] fun _ => c := by
    rcases h1 with h1 | h1
    · exact ⟨0, by filter_upwards [Iio_mem_nhds h1] with y hy using glCutZ_lo hy.le⟩
    rcases h2 with h2 | h2
    · refine ⟨1, ?_⟩
      filter_upwards [Ioo_mem_nhds h1 h2] with y hy
      exact glCutZ_one hy.1.le hy.2.le
    · exact ⟨0, by filter_upwards [Ioi_mem_nhds h2] with y hy using glCutZ_hi hy.le⟩
  obtain ⟨c, hc⟩ := hc
  rw [hc.iteratedDeriv_eq (i + 1), iteratedDeriv_succ', deriv_const']
  simp

/-! ## 2. The centred weights -/

/-- `e^{-d|s - R/2|} ≤ e^{δ} e^{-δR/2} e^{δ|s|}` for `0 ≤ δ ≤ d`. -/
lemma wtC_le_guE {δ d R s : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ d) :
    Real.exp (-d * |s - R / 2|) ≤ Real.exp δ * Real.exp (-(δ * R / 2)) * guE δ s := by
  rw [guE, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rcases le_total s (R / 2) with h | h
  · rw [abs_of_nonpos (by linarith : s - R / 2 ≤ 0)]
    have : δ * (R / 2 - s) ≤ d * (R / 2 - s) := mul_le_mul_of_nonneg_right hd (by linarith)
    have : δ * s ≤ δ * |s| := mul_le_mul_of_nonneg_left (le_abs_self s) hδ
    nlinarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ s - R / 2)]
    have h1 : 0 ≤ d * (s - R / 2) := mul_nonneg (hδ.trans hd) (by linarith)
    have h2 : δ * s ≤ δ * |s| := mul_le_mul_of_nonneg_left (le_abs_self s) hδ
    have h3 : δ * (R / 2) ≤ δ * (s + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ
    nlinarith

/-- `e^{-d|s - R/2|} ≤ e^{δ} e^{-δR/2} e^{δ|s - R|}` for `0 ≤ δ ≤ d`. -/
lemma wtC_le_guE_sub {δ d R s : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ d) :
    Real.exp (-d * |s - R / 2|) ≤ Real.exp δ * Real.exp (-(δ * R / 2)) * guE δ (s - R) := by
  have h := wtC_le_guE (R := R) (s := R - s) hδ hd
  rwa [show R - s - R / 2 = -(s - R / 2) by ring, abs_neg, show R - s = -(s - R) by ring,
    guE, abs_neg, ← guE] at h

/-- On `[2, 3] ∪ [R - 4, R - 3]`, `e^{-d|s - R/2|} ≤ e^{-d(R/2 - 4)}`. -/
lemma wtC_le_of_mem_ends {d R s : ℝ} (hd : 0 ≤ d) (hR : 8 ≤ R)
    (hs : s ∈ Icc 2 3 ∪ Icc (R - 4) (R - 3)) :
    Real.exp (-d * |s - R / 2|) ≤ Real.exp (-(d * (R / 2 - 4))) := by
  refine Real.exp_le_exp.2 ?_
  have : R / 2 - 4 ≤ |s - R / 2| := by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  nlinarith

lemma measurable_wtC (d R : ℝ) : Measurable fun s : ℝ => Real.exp (-d * |s - R / 2|) := by
  fun_prop

lemma measurable_wt0 (d : ℝ) : Measurable fun s : ℝ => Real.exp (-d * |s|) := by
  fun_prop

/-! ## 3. The circle average through `L²` classes -/

lemma dvCLM_p10_congr {k k' : ℕ} {d d' : ℝ} {hd : 0 ≤ d} {hd' : 0 ≤ d'} (hk : 1 ≤ k)
    (hk' : 1 ≤ k') (u : H k hd) (u' : H k' hd') (h : valCLM k hd u = valCLM k' hd' u') :
    dvCLM k hd (p10 hk) u = dvCLM k' hd' (p10 hk') u' := by
  apply Lp.ext
  refine (coeFn_dvCLM _ u).trans ((dv_unique (H.toSub u) (p10 hk) ?_
    (dv_memLp (H.toSub u') (p10 hk'))).trans (coeFn_dvCLM _ u').symm)
  have h' : (H.toSub u : Lp ℝ 2 cyl) = H.toSub u' := h
  rw [h']
  exact (dv_spec (H.toSub u') (p10 hk')).1

/-- **The circle average depends only on the `L²` class.** -/
lemma trH_congr_val {k k' : ℕ} {d d' : ℝ} {hd : 0 ≤ d} {hd' : 0 ≤ d'} (hk : 1 ≤ k)
    (hk' : 1 ≤ k') (σ : ℝ) (u : H k hd) (u' : H k' hd')
    (h : valCLM k hd u = valCLM k' hd' u') : trH hk σ u = trH hk' σ u' := by
  simp only [trH, add_apply, ContinuousLinearMap.comp_apply]
  rw [dvCLM_p10_congr hk hk' u u' h, h]

end GWMemoir.Neck
