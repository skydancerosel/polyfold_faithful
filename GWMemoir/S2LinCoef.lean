import GWMemoir.S2LinBlk

/-!
# The first-order coefficients of the section at `u = id`, at `η = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and (4.2) (p. 102) at `η = 0`, `u = id` on `sphere3`.  In the chart of `S²` at `z`
(`GWMemoir.S2MapChart`), along the zero section:

* `s2_D2_zero`: the fibre derivative of the local addition is the identity,
  `D₂ s2E (x, 0) = 1` (`d(ex_q)(0) = 1`);
* `s2_D1_zero`: the base derivative is the identity, `D₁ s2E (x, 0) = 1` (`s2E (x, 0) = x`);
* `GWMemoir.s2Gam_zero`: the transport is the identity;
* **`s2Qm_zero`**: the coefficient of `Dc̃` is `L ↦ ½ (L + J̃(x) L j̃(x))`, the Cauchy–Riemann
  operator of `(j̃, J̃)` read in the chart;
* **`s2Pm_zero`**: `s2Pm (x, 0) = ½ (1 + J̃(x) j̃(x))`, which vanishes for `J = jStd`
  (`s2Pm_zero_jStd`: `u = id` is `jStd`-holomorphic);
* **`s2gQ_y0`**, **`s2gP_y0_jStd`**: the cut-off coefficients of `GWMemoir.S2BlkCoef` at the
  points `(a(p), 0)` of the derivative of `GWMemoir.S2LinBlk`, for `p` in the closed disc.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold

/-- **`D₂ s2E (x, 0) = 1`**: the fibre derivative of the local addition along the zero section. -/
theorem s2_D2_zero (z : S2) (x : E2) : s2D2 z (x, 0) = ContinuousLinearMap.id ℝ E2 := by
  rw [s2D2_eq z (zero_mem_s2Dom z x)]
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply, map_zero]
  have h0 : ncM_localAddition.dex ((extChartAt 𝓘(ℝ, E2) z).symm x) (0 : E2) =
      ContinuousLinearMap.id ℝ E2 := ncM_localAddition.deriv_zero _
  rw [h0, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, s2Ex_zero]
  exact s2_tcc_inv' z _ (s2_symm_mem_source z x) w

/-- **`D₁ s2E (x, 0) = 1`**: `s2E (x, 0) = x`. -/
theorem s2_D1_zero (z : S2) (x : E2) : s2D1 z (x, 0) = ContinuousLinearMap.id ℝ E2 := by
  have hE : HasFDerivAt (s2E z) (fderiv ℝ (s2E z) (x, 0)) (x, 0) :=
    (differentiableAt_s2E z (zero_mem_s2Dom z x)).hasFDerivAt
  have hi : HasFDerivAt (fun x' : E2 => ((x', (0 : E2)) : E2 × E2))
      (ContinuousLinearMap.inl ℝ E2 E2) x := (hasFDerivAt_id x).prodMk (hasFDerivAt_const _ x)
  have h1 := hE.comp x hi
  have e : (s2E z ∘ fun x' : E2 => ((x', (0 : E2)) : E2 × E2)) = id :=
    funext fun x' => s2E_zero z x'
  rw [e] at h1
  exact h1.unique (hasFDerivAt_id x)

lemma s2_inverse_id : Ring.inverse (ContinuousLinearMap.id ℝ E2) = ContinuousLinearMap.id ℝ E2 :=
  Ring.inverse_one _

variable (J : AlmostComplexStructure E2 S2)

/-- **The coefficient of `Dc̃` at `c = 0`**: `L ↦ ½ (L + J̃(x) L j̃(x))`. -/
theorem s2Qm_zero (z : S2) (x : E2) (L : E2 →L[ℝ] E2) :
    s2Qm J z (x, 0) L = (1 / 2 : ℝ) • (L + s2J J z x ∘L L ∘L s2J jStd z x) := by
  simp only [s2Qm, s2Gam_zero, s2_D2_zero, s2E_zero, s2_inverse_id,
    ContinuousLinearMap.id_comp]

/-- **The coefficient free of `Dc̃` at `c = 0`**: `½ (1 + J̃(x) j̃(x))`. -/
theorem s2Pm_zero (z : S2) (x : E2) :
    s2Pm J z (x, 0) = (1 / 2 : ℝ) •
      (ContinuousLinearMap.id ℝ E2 + s2J J z x ∘L s2J jStd z x) := by
  simp only [s2Pm, s2Gam_zero, s2_D1_zero, s2E_zero, s2_inverse_id,
    ContinuousLinearMap.id_comp]

/-- `J̃(x)² = -1` in every chart. -/
theorem s2J_sq (z : S2) (x : E2) :
    s2J J z x ∘L s2J J z x = -ContinuousLinearMap.id ℝ E2 := by
  have hy := s2_symm_mem_source z x
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [s2J, qJMat, ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply]
  rw [s2_tcc_inv z _ hy]
  have hsq := congrArg (fun T : E2 →L[ℝ] E2 =>
    T (tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm x)
      ((extChartAt 𝓘(ℝ, E2) z).symm x) w)) (J.sq ((extChartAt 𝓘(ℝ, E2) z).symm x))
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply] at hsq
  rw [hsq, map_neg, s2_tcc_inv' z _ hy]

/-- **For `J = jStd`, `s2Pm (x, 0) = 0`**: `u = id` is holomorphic. -/
theorem s2Pm_zero_jStd (z : S2) (x : E2) : s2Pm jStd z (x, 0) = 0 := by
  rw [s2Pm_zero, s2J_sq, add_neg_cancel, smul_zero]

/-! ## The cut-off coefficients at `(a(p), 0)` -/

lemma s2xc_y0 (z : S2) (ε : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedDisc) :
    s2xc z ε (s2y0 p) = (sphere3.place z ε p, 0) := by
  have h1 : s2pt (s2y0 p) = p := s2pt_aPt hp 0
  have h2 : s2cv (s2y0 p) = 0 := by
    rw [s2y0, s2cv_elim]
    simp [ncAny_vec]
  simp only [s2xc, h1, h2]

/-- **The coefficient `Q_{kdd'l}` at `(a(p), 0)`**, `p` in the closed disc:
`e_k*(½ (B + J̃ B j̃) e_d)`, `B = s2Bm d' l`. -/
theorem s2gQ_y0 (z : S2) (ε ε₀ : ℝ) (hε₀ : 0 < ε₀) {p : ℝ × ℝ} (hp : p ∈ closedDisc) (k d d' l) :
    s2gQ J z ε ε₀ k d d' l (s2y0 p) =
      crd k (((1 / 2 : ℝ) • (s2Bm d' l + s2J J z (sphere3.place z ε p) ∘L s2Bm d' l ∘L
        s2J jStd z (sphere3.place z ε p))) (EuclideanSpace.single d 1)) := by
  have hp' : s2pt (s2y0 p) ∈ closedDisc := by
    have h1 : s2pt (s2y0 p) = p := s2pt_aPt hp 0
    rw [h1]; exact hp
  have hc : ‖s2cv (s2y0 p)‖ ≤ ε₀ / 2 := by
    have h2 : s2cv (s2y0 p) = 0 := by rw [s2y0, s2cv_elim]; simp [ncAny_vec]
    rw [h2, norm_zero]; positivity
  rw [s2gQ_eq hε₀ hp' hc, s2xc_y0 z ε hp, s2Qm_zero]

/-- **For `J = jStd`, the coefficient `P_{kd}` vanishes at `(a(p), 0)`**, `p` in the closed disc. -/
theorem s2gP_y0_jStd (z : S2) (ε ε₀ : ℝ) (hε₀ : 0 < ε₀) {p : ℝ × ℝ} (hp : p ∈ closedDisc)
    (k d) : s2gP jStd z ε ε₀ k d (s2y0 p) = 0 := by
  have hp' : s2pt (s2y0 p) ∈ closedDisc := by
    have h1 : s2pt (s2y0 p) = p := s2pt_aPt hp 0
    rw [h1]; exact hp
  have hc : ‖s2cv (s2y0 p)‖ ≤ ε₀ / 2 := by
    have h2 : s2cv (s2y0 p) = 0 := by rw [s2y0, s2cv_elim]; simp [ncAny_vec]
    rw [h2, norm_zero]; positivity
  rw [s2gP_eq hε₀ hp' hc, s2xc_y0 z ε hp, s2Pm_zero_jStd]
  simp

end GWMemoir
