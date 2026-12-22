import GWMemoir.P1Ori40
import GWMemoir.P1BunV2

/-!
# The Möbius maps depend holomorphically on the triple

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: the natural orientation) and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`M_p` is the Möbius map of `S²` which carries the standard triple to `p`.  It is read in `ℝ³` as a
quotient of polynomials in `p` and `y`.

* `p1olCv`: a curve of triples with prescribed velocity; `p1ol_den_cv`, `p1ol_num_cv0`,
  `p1ol_num_cv1`, `p1ol_num_cv2`: numerator and denominator along it;
* `p1ol_hasDerivAt_cv`, `p1olWc`, `p1ol_W_cross`: the velocity of `M_p(y)`, and its behaviour under
  `j`;
* `p1ol_MF_inj`, `p1ol_std_deriv`: `M_p` is injective, and the derivatives at the standard triple;
* **`p1ol_conf_holo`**: `p ↦ M_p(y)` has a complex linear derivative.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.flexible false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module

noncomputable section

namespace GWMemoir

/-! ## 1. The infinitesimal Möbius maps -/

section Inf

/-- The curve `t ↦ (e₀ + t u, e₁ + t v, e₂ + t w, y)`. -/
def p1olCv (u v w y : E3) (t : ℝ) : E3 × E3 × E3 × E3 :=
  (p1ME 0 + t • u, p1ME 1 + t • v, p1ME 2 + t • w, y)

variable {u v w : E3} (hu : u 0 = 0) (hv : v 1 = 0) (hw : w 2 = 0) (y : E3)

/-- The components of the infinitesimal Möbius map: the derivative of `M_p(y)` at `p = (e₀, e₁, e₂)`
in the direction `(u, v, w)`. -/
def p1olWc (u v w y : E3) : Fin 3 → ℝ :=
  ![-u 1 * y 0 ^ 2 / 2 - u 1 * y 0 * y 1 / 2 + u 1 * y 0 * y 2 / 2 - u 1 * y 1 / 2 - u 1 * y 2 /
    2 + u 1 / 2 - u 2 * y 0 ^ 2 / 2 + u 2 * y 0 * y 1 / 2 - u 2 * y 0 * y 2 / 2 - u 2 * y 1 / 2
    - u 2 * y 2 / 2 + u 2 / 2 - v 0 * y 0 ^ 2 / 2 - v 0 * y 0 * y 1 / 2 + v 0 * y 0 * y 2 / 2 +
    v 0 * y 1 / 2 - v 0 * y 2 / 2 + v 0 / 2 + v 2 * y 0 ^ 2 / 2 - v 2 * y 0 * y 1 / 2 - v 2 * y
    0 * y 2 / 2 + v 2 * y 1 / 2 + v 2 * y 2 / 2 - v 2 / 2 - w 0 * y 0 ^ 2 / 2 + w 0 * y 0 * y 1
    / 2 - w 0 * y 0 * y 2 / 2 - w 0 * y 1 / 2 + w 0 * y 2 / 2 + w 0 / 2 + w 1 * y 0 ^ 2 / 2 - w
    1 * y 0 * y 1 / 2 - w 1 * y 0 * y 2 / 2 + w 1 * y 1 / 2 + w 1 * y 2 / 2 - w 1 / 2,
    -u 1 * y 0 * y 1 / 2 + u 1 * y 0 / 2 - u 1 * y 1 ^ 2 / 2 + u 1 * y 1 * y 2 / 2 - u 1 * y 2 /
    2 + u 1 / 2 - u 2 * y 0 * y 1 / 2 + u 2 * y 0 / 2 + u 2 * y 1 ^ 2 / 2 - u 2 * y 1 * y 2 / 2
    + u 2 * y 2 / 2 - u 2 / 2 - v 0 * y 0 * y 1 / 2 - v 0 * y 0 / 2 - v 0 * y 1 ^ 2 / 2 + v 0 *
    y 1 * y 2 / 2 - v 0 * y 2 / 2 + v 0 / 2 + v 2 * y 0 * y 1 / 2 - v 2 * y 0 / 2 - v 2 * y 1 ^
    2 / 2 - v 2 * y 1 * y 2 / 2 - v 2 * y 2 / 2 + v 2 / 2 - w 0 * y 0 * y 1 / 2 + w 0 * y 0 / 2
    + w 0 * y 1 ^ 2 / 2 - w 0 * y 1 * y 2 / 2 + w 0 * y 2 / 2 - w 0 / 2 + w 1 * y 0 * y 1 / 2 -
    w 1 * y 0 / 2 - w 1 * y 1 ^ 2 / 2 - w 1 * y 1 * y 2 / 2 + w 1 * y 2 / 2 + w 1 / 2,
    -u 1 * y 0 * y 2 / 2 + u 1 * y 0 / 2 - u 1 * y 1 * y 2 / 2 + u 1 * y 1 / 2 + u 1 * y 2 ^ 2 /
    2 - u 1 / 2 - u 2 * y 0 * y 2 / 2 + u 2 * y 0 / 2 + u 2 * y 1 * y 2 / 2 - u 2 * y 1 / 2 - u
    2 * y 2 ^ 2 / 2 + u 2 / 2 - v 0 * y 0 * y 2 / 2 + v 0 * y 0 / 2 - v 0 * y 1 * y 2 / 2 + v 0
    * y 1 / 2 + v 0 * y 2 ^ 2 / 2 - v 0 / 2 + v 2 * y 0 * y 2 / 2 - v 2 * y 0 / 2 - v 2 * y 1 *
    y 2 / 2 + v 2 * y 1 / 2 - v 2 * y 2 ^ 2 / 2 + v 2 / 2 - w 0 * y 0 * y 2 / 2 - w 0 * y 0 / 2
    + w 0 * y 1 * y 2 / 2 - w 0 * y 1 / 2 - w 0 * y 2 ^ 2 / 2 + w 0 / 2 + w 1 * y 0 * y 2 / 2 -
    w 1 * y 0 / 2 - w 1 * y 1 * y 2 / 2 - w 1 * y 1 / 2 - w 1 * y 2 ^ 2 / 2 + w 1 / 2]

include hu hv hw in
theorem p1ol_den_cv (t : ℝ) : p1MDen (p1olCv u v w y t).1 (p1olCv u v w y t).2.1
    (p1olCv u v w y t).2.2.1 y = 1 + t * (u 1 * y 0 / 2 + u 1 * y 1 / 2 - u 1 * y 2 / 2 - u 1 / 2 + u 2 * y 0 / 2 - u 2 * y 1 /
          2 + u 2 * y 2 / 2 - u 2 / 2 + v 0 * y 0 / 2 + v 0 * y 1 / 2 - v 0 * y 2 / 2 - v 0 / 2
          - v 2 * y 0 / 2 + v 2 * y 1 / 2 + v 2 * y 2 / 2 - v 2 / 2 + w 0 * y 0 / 2 - w 0 * y 1
          / 2 + w 0 * y 2 / 2 - w 0 / 2 - w 1 * y 0 / 2 + w 1 * y 1 / 2 + w 1 * y 2 / 2 - w 1 /
          2) +
        t ^ 2 * (-u 1 * v 0 * y 0 / 2 - u 1 * v 0 * y 1 / 2 - u 1 * v 0 * y 2 / 2 + u 1 * v 0 / 2 + u 1
          * w 1 * y 0 / 2 - u 1 * w 1 * y 1 / 2 + u 1 * w 1 * y 2 / 2 - u 1 * w 1 / 2 + u 2 * v
          2 * y 0 / 2 + u 2 * v 2 * y 1 / 2 - u 2 * v 2 * y 2 / 2 - u 2 * v 2 / 2 - u 2 * w 0 *
          y 0 / 2 - u 2 * w 0 * y 1 / 2 - u 2 * w 0 * y 2 / 2 + u 2 * w 0 / 2 - v 0 * w 0 * y 0
          / 2 + v 0 * w 0 * y 1 / 2 + v 0 * w 0 * y 2 / 2 - v 0 * w 0 / 2 - v 2 * w 1 * y 0 / 2
          - v 2 * w 1 * y 1 / 2 - v 2 * w 1 * y 2 / 2 + v 2 * w 1 / 2) +
        t ^ 3 * (u 1 * v 2 * w 0 * y 0 / 2 + u 1 * v 2 * w 0 * y 1 / 2 + u 1 * v 2 * w 0 * y 2 / 2 - u
          1 * v 2 * w 0 / 2 + u 2 * v 0 * w 1 * y 0 / 2 + u 2 * v 0 * w 1 * y 1 / 2 + u 2 * v 0
          * w 1 * y 2 / 2 - u 2 * v 0 * w 1 / 2) := by
  simp [p1MDen, p1MNum, p1MDd, p1MNn, p1olCv, p1ME, inner_E3, p1m_crossL_zero, p1m_crossL_one,
    p1m_crossL_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, hu, hv, hw]
  ring

include hu hv hw in
theorem p1ol_num_cv0 (t : ℝ) : p1MNum (p1olCv u v w y t).1 (p1olCv u v w y t).2.1
    (p1olCv u v w y t).2.2.1 y 0 = y 0 + t * (-u 1 * y 0 / 2 - u 1 * y 1 / 2 - u 1 * y 2 / 2 + u 1 / 2 - u 2 * y 0 / 2 - u 2 * y 1 /
          2 - u 2 * y 2 / 2 + u 2 / 2 - v 0 * y 0 / 2 + v 0 * y 1 / 2 - v 0 * y 2 / 2 + v 0 / 2
          - v 2 * y 0 / 2 + v 2 * y 1 / 2 + v 2 * y 2 / 2 - v 2 / 2 - w 0 * y 0 / 2 - w 0 * y 1
          / 2 + w 0 * y 2 / 2 + w 0 / 2 - w 1 * y 0 / 2 + w 1 * y 1 / 2 + w 1 * y 2 / 2 - w 1 /
          2) +
        t ^ 2 * (u 1 * v 2 * y 0 / 2 + u 1 * v 2 * y 1 / 2 + u 1 * v 2 * y 2 / 2 - u 1 * v 2 / 2 + u 1
          * w 0 * y 0 / 2 + u 1 * w 0 * y 1 / 2 - u 1 * w 0 * y 2 / 2 - u 1 * w 0 / 2 + u 2 * v
          0 * y 0 / 2 - u 2 * v 0 * y 1 / 2 + u 2 * v 0 * y 2 / 2 - u 2 * v 0 / 2 + u 2 * w 1 *
          y 0 / 2 + u 2 * w 1 * y 1 / 2 + u 2 * w 1 * y 2 / 2 - u 2 * w 1 / 2 + v 0 * w 0 * y 0
          / 2 + v 0 * w 0 * y 1 / 2 + v 0 * w 0 * y 2 / 2 - 3 * v 0 * w 0 / 2 - v 2 * w 1 * y 0
          / 2 - v 2 * w 1 * y 1 / 2 - v 2 * w 1 * y 2 / 2 + v 2 * w 1 / 2) +
        t ^ 3 * (u 1 * v 0 * w 1 * y 0 / 2 - u 1 * v 0 * w 1 * y 1 / 2 + u 1 * v 0 * w 1 * y 2 / 2 - u
          1 * v 0 * w 1 / 2 + u 2 * v 2 * w 0 * y 0 / 2 + u 2 * v 2 * w 0 * y 1 / 2 - u 2 * v 2
          * w 0 * y 2 / 2 - u 2 * v 2 * w 0 / 2) := by
  simp [p1MDen, p1MNum, p1MDd, p1MNn, p1olCv, p1ME, inner_E3, p1m_crossL_zero, p1m_crossL_one,
    p1m_crossL_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, hu, hv, hw]
  ring

include hu hv hw in
theorem p1ol_num_cv1 (t : ℝ) : p1MNum (p1olCv u v w y t).1 (p1olCv u v w y t).2.1
    (p1olCv u v w y t).2.2.1 y 1 = y 1 + t * (u 1 * y 0 / 2 - u 1 * y 1 / 2 - u 1 * y 2 / 2 + u 1 / 2 + u 2 * y 0 / 2 - u 2 * y 1 /
          2 + u 2 * y 2 / 2 - u 2 / 2 - v 0 * y 0 / 2 - v 0 * y 1 / 2 - v 0 * y 2 / 2 + v 0 / 2
          - v 2 * y 0 / 2 - v 2 * y 1 / 2 - v 2 * y 2 / 2 + v 2 / 2 + w 0 * y 0 / 2 - w 0 * y 1
          / 2 + w 0 * y 2 / 2 - w 0 / 2 - w 1 * y 0 / 2 - w 1 * y 1 / 2 + w 1 * y 2 / 2 + w 1 /
          2) +
        t ^ 2 * (-u 1 * v 2 * y 0 / 2 + u 1 * v 2 * y 1 / 2 + u 1 * v 2 * y 2 / 2 - u 1 * v 2 / 2 + u 1
          * w 1 * y 0 / 2 + u 1 * w 1 * y 1 / 2 + u 1 * w 1 * y 2 / 2 - 3 * u 1 * w 1 / 2 + u 2
          * v 0 * y 0 / 2 + u 2 * v 0 * y 1 / 2 + u 2 * v 0 * y 2 / 2 - u 2 * v 0 / 2 - u 2 * w
          0 * y 0 / 2 - u 2 * w 0 * y 1 / 2 - u 2 * w 0 * y 2 / 2 + u 2 * w 0 / 2 + v 0 * w 1 *
          y 0 / 2 + v 0 * w 1 * y 1 / 2 - v 0 * w 1 * y 2 / 2 - v 0 * w 1 / 2 + v 2 * w 0 * y 0
          / 2 + v 2 * w 0 * y 1 / 2 + v 2 * w 0 * y 2 / 2 - v 2 * w 0 / 2) +
        t ^ 3 * (-u 1 * v 0 * w 0 * y 0 / 2 + u 1 * v 0 * w 0 * y 1 / 2 + u 1 * v 0 * w 0 * y 2 / 2 - u
          1 * v 0 * w 0 / 2 + u 2 * v 2 * w 1 * y 0 / 2 + u 2 * v 2 * w 1 * y 1 / 2 - u 2 * v 2
          * w 1 * y 2 / 2 - u 2 * v 2 * w 1 / 2) := by
  simp [p1MDen, p1MNum, p1MDd, p1MNn, p1olCv, p1ME, inner_E3, p1m_crossL_zero, p1m_crossL_one,
    p1m_crossL_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, hu, hv, hw]
  ring

include hu hv hw in
theorem p1ol_num_cv2 (t : ℝ) : p1MNum (p1olCv u v w y t).1 (p1olCv u v w y t).2.1
    (p1olCv u v w y t).2.2.1 y 2 = y 2 + t * (u 1 * y 0 / 2 + u 1 * y 1 / 2 - u 1 * y 2 / 2 - u 1 / 2 + u 2 * y 0 / 2 - u 2 * y 1 /
          2 - u 2 * y 2 / 2 + u 2 / 2 + v 0 * y 0 / 2 + v 0 * y 1 / 2 - v 0 * y 2 / 2 - v 0 / 2
          - v 2 * y 0 / 2 + v 2 * y 1 / 2 - v 2 * y 2 / 2 + v 2 / 2 - w 0 * y 0 / 2 - w 0 * y 1
          / 2 - w 0 * y 2 / 2 + w 0 / 2 - w 1 * y 0 / 2 - w 1 * y 1 / 2 - w 1 * y 2 / 2 + w 1 /
          2) +
        t ^ 2 * (-u 1 * v 0 * y 0 / 2 - u 1 * v 0 * y 1 / 2 - u 1 * v 0 * y 2 / 2 + u 1 * v 0 / 2 + u 1
          * w 0 * y 0 / 2 + u 1 * w 0 * y 1 / 2 + u 1 * w 0 * y 2 / 2 - u 1 * w 0 / 2 + u 2 * v
          2 * y 0 / 2 + u 2 * v 2 * y 1 / 2 + u 2 * v 2 * y 2 / 2 - 3 * u 2 * v 2 / 2 - u 2 * w
          1 * y 0 / 2 + u 2 * w 1 * y 1 / 2 + u 2 * w 1 * y 2 / 2 - u 2 * w 1 / 2 + v 0 * w 1 *
          y 0 / 2 + v 0 * w 1 * y 1 / 2 + v 0 * w 1 * y 2 / 2 - v 0 * w 1 / 2 + v 2 * w 0 * y 0
          / 2 - v 2 * w 0 * y 1 / 2 + v 2 * w 0 * y 2 / 2 - v 2 * w 0 / 2) +
        t ^ 3 * (u 1 * v 2 * w 1 * y 0 / 2 - u 1 * v 2 * w 1 * y 1 / 2 + u 1 * v 2 * w 1 * y 2 / 2 - u
          1 * v 2 * w 1 / 2 - u 2 * v 0 * w 0 * y 0 / 2 + u 2 * v 0 * w 0 * y 1 / 2 + u 2 * v 0
          * w 0 * y 2 / 2 - u 2 * v 0 * w 0 / 2) := by
  simp [p1MDen, p1MNum, p1MDd, p1MNn, p1olCv, p1ME, inner_E3, p1m_crossL_zero, p1m_crossL_one,
    p1m_crossL_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, hu, hv, hw]
  ring

/-- The derivative at `0` of a cubic polynomial. -/
theorem p1ol_cubic {f : ℝ → ℝ} {c₀ c₁ c₂ c₃ : ℝ}
    (h : ∀ t, f t = c₀ + t * c₁ + t ^ 2 * c₂ + t ^ 3 * c₃) : HasDerivAt f c₁ 0 := by
  rw [funext h]
  have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const c₁).const_add c₀).add
    (((hasDerivAt_pow 2 (0 : ℝ)).mul_const c₂).add ((hasDerivAt_pow 3 (0 : ℝ)).mul_const c₃))
  refine (h1.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp [add_assoc]

include hu hv hw in
theorem p1ol_hasDerivAt_cv (i : Fin 3) :
    HasDerivAt (fun t => p1MFq (p1olCv u v w y t) i) (p1olWc u v w y i) 0 := by
  have hD := p1ol_cubic (p1ol_den_cv hu hv hw y)
  have hD0 : p1MDen (p1olCv u v w y 0).1 (p1olCv u v w y 0).2.1 (p1olCv u v w y 0).2.2.1 y = 1 := by
    rw [p1ol_den_cv hu hv hw y]; ring
  have key : ∀ {N1 W : ℝ} {j : Fin 3}, HasDerivAt (fun t => p1MNum (p1olCv u v w y t).1
      (p1olCv u v w y t).2.1 (p1olCv u v w y t).2.2.1 y j) N1 0 →
      p1MNum (p1olCv u v w y 0).1 (p1olCv u v w y 0).2.1 (p1olCv u v w y 0).2.2.1 y j = y j →
      (∀ D1, HasDerivAt (fun t => p1MDen (p1olCv u v w y t).1 (p1olCv u v w y t).2.1
        (p1olCv u v w y t).2.2.1 y) D1 0 → W = -D1 * y j + N1) →
      HasDerivAt (fun t => p1MFq (p1olCv u v w y t) j) W 0 := by
    intro N1 W j hN hN0 hW
    have h := (hD.inv (by rw [hD0]; exact one_ne_zero)).mul hN
    rw [hW _ hD]
    refine h.congr_deriv ?_
    rw [Pi.inv_apply, hD0, hN0]
    ring
  match i with
  | 0 =>
    exact key (p1ol_cubic (p1ol_num_cv0 hu hv hw y))
      (by rw [p1ol_num_cv0 hu hv hw y]; ring) fun D1 h => by
        rw [h.unique hD]; simp only [p1olWc, Matrix.cons_val]; ring
  | 1 =>
    exact key (p1ol_cubic (p1ol_num_cv1 hu hv hw y))
      (by rw [p1ol_num_cv1 hu hv hw y]; ring) fun D1 h => by
        rw [h.unique hD]; simp only [p1olWc, Matrix.cons_val]; ring
  | 2 =>
    exact key (p1ol_cubic (p1ol_num_cv2 hu hv hw y))
      (by rw [p1ol_num_cv2 hu hv hw y]; ring) fun D1 h => by
        rw [h.unique hD]; simp only [p1olWc, Matrix.cons_val]; ring

/-- **The infinitesimal Möbius maps are complex linear in the direction**:
`y × W(u, v, w)(y) = W(e₀ × u, e₁ × v, e₂ × w)(y)` for `y ∈ S²`. -/
theorem p1ol_W_cross (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1) :
    crossL y (WithLp.toLp 2 (p1olWc u v w y)) =
      WithLp.toLp 2 (p1olWc (crossL (p1ME 0) u) (crossL (p1ME 1) v) (crossL (p1ME 2) w) y) := by
  ext i
  match i with
  | 0 =>
    simp [p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two, p1olWc, p1ME]
    linear_combination ((u 1 - u 2 + v 0 + v 2 - w 0 - w 1) / 2) * hy
  | 1 =>
    simp [p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two, p1olWc, p1ME]
    linear_combination (-(u 1 + u 2 + v 0 - v 2 - w 0 - w 1) / 2) * hy
  | 2 =>
    simp [p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two, p1olWc, p1ME]
    linear_combination ((u 1 + u 2 - v 0 - v 2 + w 0 - w 1) / 2) * hy

end Inf

/-! ## 2. The derivative in the triple -/

section Conf

theorem p1ol_comp_eq {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {g : G → H}
    {f : F → G} {g' : G →L[ℝ] H} {f' : F →L[ℝ] G} (x : F) {y : G} (hg : HasFDerivAt g g' y)
    (hf : HasFDerivAt f f' x) (h : f x = y) : HasFDerivAt (fun u => g (f u)) (g'.comp f') x := by
  subst h
  exact hg.comp x hf

/-- The derivative of a map with values in the unit sphere is orthogonal to its value. -/
theorem p1ol_perp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → E3} {u₀ : F}
    {G : F →L[ℝ] E3} (hg : HasFDerivAt g G u₀) (h1 : ∀ᶠ u in 𝓝 u₀, inner ℝ (g u) (g u) = (1 : ℝ))
    (v : F) : inner ℝ (g u₀) (G v) = (0 : ℝ) := by
  have h2 := hg.inner ℝ hg
  have h3 : HasFDerivAt (fun u => (inner ℝ (g u) (g u) : ℝ)) (0 : F →L[ℝ] ℝ) u₀ :=
    (hasFDerivAt_const (1 : ℝ) u₀).congr_of_eventuallyEq h1
  have h4 := DFunLike.congr_fun (h2.unique h3) v
  simp [real_inner_comm] at h4
  linarith

theorem p1ol_inner_self (y : S2) : inner ℝ (y : E3) (y : E3) = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, p1m_norm]; norm_num

/-- `y ↦ M_p(y)`, as a map of `ℝ³`, has an injective derivative on `y^⊥`. -/
theorem p1ol_MF_inj (p : p1Conf3) (y : S2) {a b : E3} (ha : inner ℝ (y : E3) a = (0 : ℝ))
    (hb : inner ℝ (y : E3) b = (0 : ℝ)) (h : fderiv ℝ (p1MF p) y a = fderiv ℝ (p1MF p) y b) :
    a = b := by
  by_contra hne
  have h0 : retrD y (a - b) ≠ 0 := fun h0 => hne (sub_eq_zero.1 (by
    rw [← incD_retrD_of_perp y (show inner ℝ (y : E3) (a - b) = 0 by
      rw [inner_sub_right, ha, hb, sub_zero]), h0, map_zero]))
  refine p1Mob_mfderiv_ne p y h0 ?_
  have h1 := incD_p1Mob p y (retrD y (a - b))
  rw [incD_retrD_of_perp y (show inner ℝ (y : E3) (a - b) = 0 by
      rw [inner_sub_right, ha, hb, sub_zero])] at h1
  replace h1 := h1.trans (show fderiv ℝ (p1MF p) y (a - b) = 0 by rw [map_sub, h, sub_self])
  have h2 := retrD_incD (p1Mob p y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob p) y (retrD y (a - b)))
  exact h2.symm.trans ((congrArg (retrD (p1Mob p y)) h1).trans (map_zero _))

/-- The map `(a, b, c) ↦ M_{(a,b,c)}(y)` has a derivative at `(e₀, e₁, e₂)`; on the vectors
orthogonal to the points it is the infinitesimal Möbius map. -/
theorem p1ol_std_deriv (y : S2) : ∃ W : (E3 × E3 × E3) →L[ℝ] E3,
    HasFDerivAt (fun t : E3 × E3 × E3 => p1MFq (t.1, t.2.1, t.2.2, (y : E3))) W
      (p1ME 0, p1ME 1, p1ME 2) ∧
    ∀ u v w : E3, u 0 = 0 → v 1 = 0 → w 2 = 0 →
      W (u, v, w) = WithLp.toLp 2 (p1olWc u v w y) := by
  have hD : p1MDen (p1ME 0) (p1ME 1) (p1ME 2) y ≠ 0 := by
    have h := p1ol_den_cv (u := 0) (v := 0) (w := 0) rfl rfl rfl (y : E3) 0
    simp only [p1olCv, zero_smul, add_zero] at h
    rw [h]; norm_num
  have h1 : ContDiffAt ℝ ∞ (fun t : E3 × E3 × E3 => p1MFq (t.1, t.2.1, t.2.2, (y : E3)))
      (p1ME 0, p1ME 1, p1ME 2) :=
    ContDiffAt.comp (g := p1MFq) (f := fun t : E3 × E3 × E3 => (t.1, t.2.1, t.2.2, (y : E3))) _
      (contDiffAt_p1MFq hD) (by fun_prop)
  refine ⟨_, (h1.differentiableAt (by simp)).hasFDerivAt, fun u v w hu hv hw => ?_⟩
  have h2 : HasDerivAt (fun t : ℝ => (p1ME 0 + t • u, p1ME 1 + t • v, p1ME 2 + t • w))
      (u, v, w) 0 := by
    have k : ∀ a b : E3, HasDerivAt (fun t : ℝ => a + t • b) b 0 := fun a b => by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
    exact (k _ u).prodMk ((k _ v).prodMk (k _ w))
  have h3 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (h1.differentiableAt (by simp)).hasFDerivAt
    h2 (by simp)
  ext i
  have h4 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  exact h4.unique (p1ol_hasDerivAt_cv hu hv hw (y : E3) i)

/-- **The Möbius maps depend holomorphically on the triple**: if `u ↦ c(u) ∈ Conf₃(S²)` has the
derivatives `Cᵢ` in its three points, then `u ↦ M_{c(u)}(y)` has a derivative `M`, and `M v' = j M v`
whenever `Cᵢ v' = j Cᵢ v` for the three points. -/
theorem p1ol_conf_holo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : F → p1Conf3}
    {u₀ : F} {C : Fin 3 → F →L[ℝ] E3}
    (hC : ∀ i, HasFDerivAt (fun u => (p1Pt (c u) i : E3)) (C i) u₀) (y : S2) :
    ∃ M : F →L[ℝ] E3, HasFDerivAt (fun u => (p1Mob (c u) y : E3)) M u₀ ∧
      ∀ v v', (∀ i, C i v' = crossL (p1Pt (c u₀) i) (C i v)) →
        M v' = crossL (p1Mob (c u₀) y) (M v) := by
  set p := c u₀ with hp
  let q : F → p1Conf3 := fun u => p1bvgConf (c u) p
  have hqi : ∀ u i, p1Pt (q u) i = p1MobInv p (p1Pt (c u) i) := fun u i => by fin_cases i <;> rfl
  have hq0 : ∀ i, p1Pt (q u₀) i = pt i := fun i => by rw [hqi, ← hp, p1MobInv_eval]
  have hG : ∀ i, DifferentiableAt ℝ (p1MG p) (p1Pt p i : E3) := fun i => by
    have h : ContDiffAt ℝ ∞ (fun x : E3 => p1MGq (p1a p, p1b p, p1c p, x)) (p1Pt p i : E3) :=
      ContDiffAt.comp (g := p1MGq) (f := fun x : E3 => (p1a p, p1b p, p1c p, x)) _
        (contDiffAt_p1MGq (p1m_iden_pos p (p1Pt p i)).ne') (by fun_prop)
    exact h.differentiableAt (by simp)
  let Q : Fin 3 → F →L[ℝ] E3 := fun i => (fderiv ℝ (p1MG p) (p1Pt p i : E3)).comp (C i)
  have hQ : ∀ i, HasFDerivAt (fun u => (p1Pt (q u) i : E3)) (Q i) u₀ := fun i => by
    have h := HasFDerivAt.comp (g := p1MG p) u₀ (hG i).hasFDerivAt (hC i)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun u => congrArg Subtype.val (hqi u i))
  have hQp : ∀ i v, inner ℝ (pt i : E3) (Q i v) = (0 : ℝ) := fun i v => by
    have h := p1ol_perp (hQ i) (Eventually.of_forall fun u => p1ol_inner_self _) v
    rwa [hq0] at h
  have hQC : ∀ i v, fderiv ℝ (p1MF p) (pt i : E3) (Q i v) = C i v := fun i v => by
    have h := p1ol_comp_eq (g := p1MF p) u₀
      (hasFDerivAt_p1MF p (p1m_den_pos p (pt i)).ne').differentiableAt.hasFDerivAt (hQ i)
      (congrArg Subtype.val (hq0 i))
    refine DFunLike.congr_fun (h.unique ((hC i).congr_of_eventuallyEq
      (Eventually.of_forall fun u => ?_))) v
    change (p1Mob p (p1Pt (q u) i) : E3) = _
    rw [hqi, p1Mob_p1MobInv]
  obtain ⟨W, hW, hWc⟩ := p1ol_std_deriv y
  have hpt : ∀ i, (pt i : E3) = p1ME i := fun i => rfl
  have h3 : HasFDerivAt (fun u => (p1Mob (q u) y : E3))
      (W.comp ((Q 0).prod ((Q 1).prod (Q 2)))) u₀ := by
    refine p1ol_comp_eq (g := fun t : E3 × E3 × E3 => p1MFq (t.1, t.2.1, t.2.2, (y : E3)))
      (f := fun u => ((p1Pt (q u) 0 : E3), (p1Pt (q u) 1 : E3), (p1Pt (q u) 2 : E3))) u₀ hW
      ((hQ 0).prodMk ((hQ 1).prodMk (hQ 2))) ?_
    rw [hq0, hq0, hq0, hpt, hpt, hpt]
  have hy0 : p1Mob (q u₀) y = y := by
    change p1Mob (p1bvgConf p p) y = y
    rw [p1bvgConf_mob, p1MobInv_p1Mob]
  have h4 := p1ol_comp_eq (g := p1MF p) u₀
      (hasFDerivAt_p1MF p (p1m_den_pos p y).ne').differentiableAt.hasFDerivAt h3
      (congrArg Subtype.val hy0)
  refine ⟨_, h4.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_), fun v v' h => ?_⟩
  · change _ = (p1Mob p (p1Mob (q u) y) : E3)
    rw [p1bvgConf_mob, p1Mob_p1MobInv]
  · have hQ' : ∀ i, Q i v' = crossL (p1ME i) (Q i v) := fun i => by
      refine p1ol_MF_inj p (pt i) (hQp i v') (inner_crossL_self _ _) ?_
      rw [hQC, h i, ← hQC, ← hpt, ← p1m_cross_deriv p (pt i) (hQp i v)]
      congr 2
      exact congrArg Subtype.val (p1Mob_eval p i).symm
    have hc : ∀ i v, Q i v i = 0 := fun i v => by
      have h := hQp i v
      rw [hpt, p1ME, EuclideanSpace.inner_single_left] at h
      simpa using h
    have hV : inner ℝ (y : E3) (W (Q 0 v, Q 1 v, Q 2 v)) = (0 : ℝ) := by
      have h := p1ol_perp h3 (Eventually.of_forall fun u => p1ol_inner_self _) v
      rwa [hy0] at h
    change fderiv ℝ (p1MF p) y (W (Q 0 v', Q 1 v', Q 2 v')) =
      crossL (p1MF p y) (fderiv ℝ (p1MF p) y (W (Q 0 v, Q 1 v, Q 2 v)))
    rw [p1m_cross_deriv p y hV, hWc _ _ _ (hc 0 v) (hc 1 v) (hc 2 v), p1ol_W_cross _ (S2_sq y),
      hWc _ _ _ (hc 0 v') (hc 1 v') (hc 2 v'), hQ' 0, hQ' 1, hQ' 2]

end Conf

end GWMemoir
