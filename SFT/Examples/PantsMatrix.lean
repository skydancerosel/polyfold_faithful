import SFT.Examples.PantsSolution
import SFT.Examples.MappingTorusHomology

/-!
# The solution for the matrix `(1 1; 3 4)`

For `B ∈ SL(2, ℤ)` with eigenvectors `e_U`, `e_S` and `v ∈ ℝ²`, the area of the solution of `PantsSolution.lean` for the coordinates of `v` is `ω(v, B v)/(tr B + 2)`. For `B = (1 1; 3 4)` and
`v = (1/3, 0)` it is `1/21`. The mapping torus is the example for the curves of Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §3.1.

* `EigenBasis.trace_eq`: `tr B = e^μ + e^{-μ}`.
* **`EigenBasis.exists_pants`**: the solution for `v` with `ω(v, B v) > 0`, and its area.
* `mat1134`, **`exists_pants_mat1134`**: the solution with the area `1/21`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open Pants E3

namespace EigenBasis

variable {A : SL(2, ℤ)} (e : EigenBasis A)

/-- The trace is the sum of the eigenvalues. -/
theorem trace_eq : ((A 0 0 + A 1 1 : ℤ) : ℝ) = Real.exp e.μ + Real.exp (-e.μ) := by
  have h1 := congrArg x e.map_eU
  have h2 := congrArg y e.map_eU
  have h3 := congrArg x e.map_eS
  have h4 := congrArg y e.map_eS
  rw [x_mapL] at h1 h3
  rw [y_mapL] at h2 h4
  change _ = Real.exp e.μ * x e.eU at h1
  change _ = Real.exp e.μ * y e.eU at h2
  change _ = Real.exp (-e.μ) * x e.eS at h3
  change _ = Real.exp (-e.μ) * y e.eS at h4
  have h5 := e.om'
  push_cast
  linear_combination (Real.exp e.μ + Real.exp (-e.μ) - A 0 0 - A 1 1) * h5 + y e.eS * h1 - x e.eS * h2 - y e.eU * h3 + x e.eU * h4

/-- `ω(v, B v) = -(e^μ - e^{-μ}) U(v) S(v)`. -/
theorem om_map (v : E3) (hv : t v = 0) : stdOm 1 ![v, mapL A v] = -((Real.exp e.μ - Real.exp (-e.μ)) * (e.U v * e.S v)) := by
  have h1 : mapL A v = (Real.exp e.μ * e.U v) • e.eU + (Real.exp (-e.μ) * e.S v) • e.eS := by
    conv_lhs => rw [e.eq_of_t_eq_zero hv]
    rw [map_add, map_smul, map_smul, e.map_eU, e.map_eS, smul_smul, smul_smul, mul_comm, mul_comm (e.S v)]
  rw [e.stdOm_eq_US, h1]
  simp only [map_add, map_smul, U_eU, U_eS, S_eU, S_eS, smul_eq_mul]
  ring

/-- **The area** in terms of `B` and `v`. -/
theorem kap_mul (v : E3) (hv : t v = 0) : -(kap e.μ * (e.U v * e.S v)) = stdOm 1 ![v, mapL A v] / ((A 0 0 + A 1 1 : ℤ) + 2) := by
  rw [e.trace_eq, e.om_map v hv, kap, Real.exp_neg]
  have h1 := Real.exp_pos e.μ
  field_simp
  ring

/-- **The solution for `v`**: if `ω(v, B v) > 0`, there is, after a shift `θ` of `t`, a solution with the monodromy of `v`, and its area is `ω(v, B v)/(tr B + 2)`. -/
theorem exists_pants (d : ℕ → dom.S → ℝ) (h0 : ∀ x, 0 < d 0 x) (hm : ∀ x, StrictMono fun m => d m x) (h2 : ∀ m x, d m x < 2 * Real.pi) (hd : ∀ m, ∀ x ∈ punct, d m x < e.μ * |limP x|) {v : E3} (hv : t v = 0) (hpos : 0 < stdOm 1 ![v, mapL A v]) :
    ∃ (θ : ℝ) (ξ : dom.S → ℂ), IsSol e.μ (Real.exp (-e.μ * θ) * e.U v) (Real.exp (e.μ * θ) * e.S v) ξ ∧
      (∀ x ∈ punct, ξ x = 0 ∧ ∀ m, P1WiEnd (3 + m) (d m x) fun p => ξ (dom.polar (chP x) p)) ∧
      SurfIntegrable Xs (areaF e.μ (Real.exp (-e.μ * θ) * e.U v) (Real.exp (e.μ * θ) * e.S v) ξ) ∧
      Xs.surfaceIntegral (areaF e.μ (Real.exp (-e.μ * θ) * e.U v) (Real.exp (e.μ * θ) * e.S v) ξ) = stdOm 1 ![v, mapL A v] / ((A 0 0 + A 1 1 : ℤ) + 2) := by
  have hab : e.U v * e.S v < 0 := by
    rw [e.om_map v hv] at hpos
    have h1 : 0 < Real.exp e.μ - Real.exp (-e.μ) := sub_pos.2 (Real.exp_lt_exp.2 (by linarith [e.pos]))
    by_contra h3
    push Not at h3
    linarith [mul_nonneg h1.le h3]
  obtain ⟨θ, ξ, a1, a2, a3, a4⟩ := exists_solution d h0 hm h2 e.pos hd hab
  exact ⟨θ, ξ, a1, a2, a3, a4.trans (e.kap_mul v hv)⟩

end EigenBasis

/-- The matrix `(1 1; 3 4)`. -/
def mat1134 : SL(2, ℤ) := ⟨!![1, 1; 3, 4], by decide⟩

theorem nonempty_eigenBasis_mat1134 : Nonempty (EigenBasis mat1134) := exists_eigenBasis (by decide)

/-- **The solution for `(1 1; 3 4)` and `v = (1/3, 0)`**; its area is `1/21`. -/
theorem exists_pants_mat1134 (e : EigenBasis mat1134) (d : ℕ → dom.S → ℝ) (h0 : ∀ x, 0 < d 0 x) (hm : ∀ x, StrictMono fun m => d m x) (h2 : ∀ m x, d m x < 2 * Real.pi) (hd : ∀ m, ∀ x ∈ punct, d m x < e.μ * |limP x|) :
    ∃ (θ : ℝ) (ξ : dom.S → ℂ), IsSol e.μ (Real.exp (-e.μ * θ) * e.U (E3.mk 0 (1 / 3) 0)) (Real.exp (e.μ * θ) * e.S (E3.mk 0 (1 / 3) 0)) ξ ∧
      (∀ x ∈ punct, ξ x = 0 ∧ ∀ m, P1WiEnd (3 + m) (d m x) fun p => ξ (dom.polar (chP x) p)) ∧
      SurfIntegrable Xs (areaF e.μ (Real.exp (-e.μ * θ) * e.U (E3.mk 0 (1 / 3) 0)) (Real.exp (e.μ * θ) * e.S (E3.mk 0 (1 / 3) 0)) ξ) ∧
      Xs.surfaceIntegral (areaF e.μ (Real.exp (-e.μ * θ) * e.U (E3.mk 0 (1 / 3) 0)) (Real.exp (e.μ * θ) * e.S (E3.mk 0 (1 / 3) 0)) ξ) = 1 / 21 := by
  have h3 : stdOm 1 ![E3.mk 0 (1 / 3) 0, mapL mat1134 (E3.mk 0 (1 / 3) 0)] = 1 / 3 := by
    rw [stdOm_eq, x_mapL, y_mapL]
    have a1 : mat1134 0 0 = 1 := rfl
    have a2 : mat1134 0 1 = 1 := rfl
    have a3 : mat1134 1 0 = 3 := rfl
    have a4 : mat1134 1 1 = 4 := rfl
    have b1 : x (E3.mk 0 (1 / 3) 0) = 1 / 3 := rfl
    have b2 : y (E3.mk 0 (1 / 3) 0) = 0 := rfl
    rw [a1, a2, a3, a4, b1, b2]
    norm_num
  obtain ⟨θ, ξ, a1, a2, a3, a4⟩ := e.exists_pants d h0 hm h2 hd (v := E3.mk 0 (1 / 3) 0) rfl (by rw [h3]; norm_num)
  refine ⟨θ, ξ, a1, a2, a3, a4.trans ?_⟩
  rw [h3, show mat1134 0 0 + mat1134 1 1 = 5 from rfl]
  norm_num

/-- There are such weights: the hypotheses of `exists_pants_mat1134` can be satisfied. -/
theorem exists_weights (e : EigenBasis mat1134) : ∃ d : ℕ → dom.S → ℝ, (∀ x, 0 < d 0 x) ∧ (∀ x, StrictMono fun m => d m x) ∧ (∀ m x, d m x < 2 * Real.pi) ∧ ∀ m, ∀ x ∈ punct, d m x < e.μ * |limP x| := by
  have hc : 0 < min (2 * Real.pi) e.μ := lt_min (by positivity) e.pos
  have h1 : ∀ m : ℕ, min (2 * Real.pi) e.μ * (1 - 1 / ((m : ℝ) + 2)) < min (2 * Real.pi) e.μ := fun m =>
    mul_lt_of_lt_one_right hc (sub_lt_self _ (by positivity))
  refine ⟨fun m _ => min (2 * Real.pi) e.μ * (1 - 1 / ((m : ℝ) + 2)), fun _ => mul_pos hc (by norm_num), fun _ => strictMono_nat_of_lt_succ fun m => ?_, fun m _ => (h1 m).trans_le (min_le_left _ _),
    fun m x _ => (h1 m).trans_le ((min_le_right _ _).trans (le_mul_of_one_le_right e.pos.le (abs_limP x)))⟩
  refine mul_lt_mul_of_pos_left (sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) ?_) _) hc
  push_cast; linarith

end SFT
