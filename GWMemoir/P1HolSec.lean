import GWMemoir.P1Hol
import GWMemoir.S2MobPull

/-!
# Lemma A for `ex_id(ξ)` and for Möbius-centred maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Theorem 1.12 (p. 9), for `sphere3`, `Q = S²`, `J = jStd` and the radial local addition
`ex(q, v) = (q + v)/‖q + v‖` (`ncM_localAddition`), at the centre `u = id` (`ncMU`).

For a section `ξ` of `u*TS²` (`Section E2 sphere3`, the tangent vector at `y` read through
`incD y : E2 → ℝ³`), `ex_id(ξ)(y) = ex(y, ξ(y))`.

* `p1h_norm_ex_sub_le`: `‖ex(y, v) - y‖ ≤ ‖incD y v‖` (the radial projection moves a point by at
  most the length of the tangent vector);  `p1h_eq_zero_of_ex_eq`: `ex(y, v) = y` only for `v = 0`;
* **`p1_section_eq_zero`**: if `‖incD y (ξ y)‖ < 1/50` for every `y`, `ξ(eᵢ) = 0` for
  `i = 0, 1, 2`, and `ex_id(ξ)` is differentiable with `∂̄_{jStd} ex_id(ξ) = 0`, then `ξ = 0`;
* **`p1_hol_aut_eq`**: for a holomorphic automorphism `Φ` (`HolAutS2`), a holomorphic `w` with
  `w(eᵢ) = Φ(eᵢ)` and `Φ⁻¹ ∘ w` within `1/50` of the identity is `Φ`;
* **`p1_section_aut_eq_zero`**: the section form centred at `Φ`: `Φ ∘ ex_id(ξ)` holomorphic,
  `ξ(eᵢ) = 0` and `ξ` small give `ξ = 0`;
* `p1_section_eq_zero_hyps`, `p1_section_aut_eq_zero_hyps`: `ξ = 0` satisfies the hypotheses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Metric Filter

noncomputable section

namespace GWMemoir

/-! ## 1. The radial local addition near the zero section -/

/-- `‖ex(y, v) - y‖² = 2 - 2/‖y + v‖` and `‖y + v‖² = 1 + ‖v‖²` (with `v` read in `ℝ³`). -/
lemma p1h_ex_sub_sq (y : S2) (v : E2) :
    ‖((ncM_localAddition.ex ⟨y, v⟩ : S2) : E3) - (y : E3)‖ ^ 2 =
        2 - 2 * ‖(y : E3) + incD y v‖⁻¹ ∧
      ‖(y : E3) + incD y v‖ ^ 2 = 1 + ‖incD y v‖ ^ 2 := by
  set u := incD y v
  have hy : ‖(y : E3)‖ = 1 := norm_eq_of_mem_sphere y
  have hyu : inner ℝ (y : E3) u = 0 := inner_incD y v
  have hN2 : ‖(y : E3) + u‖ ^ 2 = 1 + ‖u‖ ^ 2 := by
    rw [norm_add_sq_real, hyu, hy]; ring
  set N := ‖(y : E3) + u‖
  have hN : 0 < N := by
    by_contra hc
    push Not at hc
    have h0 : N = 0 := le_antisymm hc (norm_nonneg _)
    rw [h0] at hN2
    nlinarith [sq_nonneg ‖u‖]
  refine ⟨?_, hN2⟩
  rw [ncM_localAddition_ex_coe, norm_sub_sq_real, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ hN.ne', real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hy,
    real_inner_comm, hyu]
  ring

/-- **`ex` moves a point by at most the length of the tangent vector**:
`‖ex(y, v) - y‖ ≤ ‖v‖` in `ℝ³`. -/
theorem p1h_norm_ex_sub_le (y : S2) (v : E2) :
    ‖((ncM_localAddition.ex ⟨y, v⟩ : S2) : E3) - (y : E3)‖ ≤ ‖incD y v‖ := by
  obtain ⟨h1, h2⟩ := p1h_ex_sub_sq y v
  set N := ‖(y : E3) + incD y v‖
  have hN1 : 1 ≤ N := by
    have : 1 ≤ N ^ 2 := by rw [h2]; nlinarith [norm_nonneg (incD y v)]
    nlinarith [norm_nonneg ((y : E3) + incD y v)]
  have hsq : ‖((ncM_localAddition.ex ⟨y, v⟩ : S2) : E3) - (y : E3)‖ ^ 2 ≤ ‖incD y v‖ ^ 2 := by
    rw [h1]
    have hu : ‖incD y v‖ ^ 2 = N ^ 2 - 1 := by linarith
    rw [hu]
    have hNpos : 0 < N := by linarith
    have hinv : N * N⁻¹ = 1 := mul_inv_cancel₀ hNpos.ne'
    have hi0 : 0 < N⁻¹ := inv_pos.2 hNpos
    nlinarith [mul_nonneg (mul_nonneg hi0.le (sq_nonneg (N - 1))) (by linarith : (0 : ℝ) ≤ N + 2)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- **`ex(y, v) = y` only for `v = 0`.** -/
theorem p1h_eq_zero_of_ex_eq {y : S2} {v : E2} (h : ncM_localAddition.ex ⟨y, v⟩ = y) : v = 0 := by
  obtain ⟨h1, h2⟩ := p1h_ex_sub_sq y v
  rw [h, sub_self, norm_zero] at h1
  set N := ‖(y : E3) + incD y v‖
  have hN : N = 1 := by
    have hN0 : N ≠ 0 := by
      rintro h0
      rw [h0, inv_zero] at h1
      norm_num at h1
    have : N⁻¹ = 1 := by linarith
    exact inv_eq_one.1 this
  have hu : ‖incD y v‖ ^ 2 = 0 := by rw [hN] at h2; linarith
  have hu0 : incD y v = 0 := by
    rwa [sq_eq_zero_iff, norm_eq_zero] at hu
  rw [← retrD_incD y v, hu0, map_zero]

/-! ## 2. Lemma A for `ex_id(ξ)` -/

/-- `ex_id(ξ) : y ↦ ex(y, ξ(y))` at the centre `u = id`. -/
def p1Ex (η : Section E2 sphere3) (y : sphere3.S) : S2 := ncM_localAddition.ex ⟨ncMU y, η y⟩

lemma p1Ex_zero : p1Ex 0 = id := funext fun y => ncM_localAddition.ex_zero y

/-- **Lemma A for sections**: let `ξ` be a section of `u*TS²` at `u = id` with
`‖ξ(y)‖ < 1/50` (in `ℝ³`) for every `y` and `ξ(eᵢ) = 0` for `i = 0, 1, 2`.  If `ex_id(ξ)` is
differentiable at every point and `∂̄_{jStd} ex_id(ξ) = 0`, then `ξ = 0`.  The zeros of the
section `f_u(ξ) = Γ⁻¹ ∂̄_J ex_id(ξ)` of Memoir (4.2), p. 102, among such `ξ` reduce to `ξ = 0`. -/
theorem p1_section_eq_zero {η : Section E2 sphere3} (hsm : ∀ y : S2, ‖incD y (η y)‖ < p1HolEps)
    (hz : ∀ i, η (pt i) = 0)
    (hd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Ex η) y)
    (hcr : sphere3.dbar jStd (p1Ex η) = 0) : η = 0 := by
  have hid : p1Ex η = id := p1_hol_eq_id (h := p1Ex η) hd hcr
    (fun y => (p1h_norm_ex_sub_le y (η y)).trans_lt (hsm y))
    (fun i => by
      change ncM_localAddition.ex ⟨pt i, η (pt i)⟩ = pt i
      rw [hz i]
      exact ncM_localAddition.ex_zero (pt i))
  funext y
  exact p1h_eq_zero_of_ex_eq (congrFun hid y)

/-- **The hypotheses of `p1_section_eq_zero` are satisfiable**: `ξ = 0`. -/
theorem p1_section_eq_zero_hyps :
    (∀ y : S2, ‖incD y ((0 : Section E2 sphere3) y)‖ < p1HolEps) ∧
      (∀ i, (0 : Section E2 sphere3) (pt i) = 0) ∧
      (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Ex 0) y) ∧
      sphere3.dbar jStd (p1Ex 0) = 0 := by
  refine ⟨fun y => ?_, fun _ => rfl, fun y => ?_, ?_⟩
  · change ‖incD y (0 : E2)‖ < p1HolEps
    rw [map_zero, norm_zero]; exact p1HolEps_pos
  · rw [p1Ex_zero]; exact mdifferentiableAt_id
  · rw [p1Ex_zero]; exact dbar_ncMU

/-! ## 3. Möbius-centred maps -/

/-- **Lemma A centred at a holomorphic automorphism `Φ`**: a differentiable `w : S² → S²` with
`∂̄_{jStd} w = 0`, `w(eᵢ) = Φ(eᵢ)` and `‖Φ⁻¹(w(y)) - y‖ < 1/50` for every `y` is `Φ`. -/
theorem p1_hol_aut_eq (Φ : HolAutS2) {w : S2 → S2}
    (hd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y) (hcr : sphere3.dbar jStd w = 0)
    (hc : ∀ y : S2, ‖(Φ.ψ (w y) : E3) - (y : E3)‖ < p1HolEps)
    (hfix : ∀ i, w (pt i) = Φ.φ (pt i)) : w = Φ.φ := by
  have hdh : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Φ.ψ ∘ w) y := fun y =>
    ((Φ.smooth_ψ (w y)).mdifferentiableAt (by simp)).comp y (hd y)
  have hcrh : sphere3.dbar jStd (Φ.ψ ∘ w) = 0 := by
    funext y
    have e := Φ.symm.dbar_aut w y
    change sphere3.dbar jStd (Φ.ψ ∘ w) y = _ at e
    rw [e, hcr]
    exact ContinuousLinearMap.comp_zero _
  have hid := p1_hol_eq_id (h := Φ.ψ ∘ w) hdh hcrh hc (fun i => by
    change Φ.ψ (w (pt i)) = pt i
    rw [hfix i, Φ.left])
  funext y
  have := congrFun hid y
  change Φ.ψ (w y) = y at this
  calc w y = Φ.φ (Φ.ψ (w y)) := (Φ.right _).symm
    _ = Φ.φ y := by rw [this]

/-- **Lemma A for sections centred at `Φ`**: if `Φ ∘ ex_id(ξ)` is differentiable with
`∂̄_{jStd}(Φ ∘ ex_id(ξ)) = 0`, `ξ(eᵢ) = 0` and `‖ξ(y)‖ < 1/50`, then `ξ = 0`.  This is the form
`M_p ∘ ex_id(ξ)` of the objects of the smooth chart. -/
theorem p1_section_aut_eq_zero (Φ : HolAutS2) {η : Section E2 sphere3}
    (hsm : ∀ y : S2, ‖incD y (η y)‖ < p1HolEps) (hz : ∀ i, η (pt i) = 0)
    (hd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Φ.φ ∘ p1Ex η) y)
    (hcr : sphere3.dbar jStd (Φ.φ ∘ p1Ex η) = 0) : η = 0 := by
  have e : p1Ex η = Φ.ψ ∘ (Φ.φ ∘ p1Ex η) := funext fun y => (Φ.left _).symm
  refine p1_section_eq_zero hsm hz (fun y => ?_) ?_
  · rw [e]
    exact ((Φ.smooth_ψ _).mdifferentiableAt (by simp)).comp y (hd y)
  · rw [e]
    funext y
    have h := Φ.symm.dbar_aut (Φ.φ ∘ p1Ex η) y
    change sphere3.dbar jStd (Φ.ψ ∘ (Φ.φ ∘ p1Ex η)) y = _ at h
    rw [h, hcr]
    exact ContinuousLinearMap.comp_zero _

/-- **The hypotheses of `p1_section_aut_eq_zero` are satisfiable**: `ξ = 0`, for every `Φ`. -/
theorem p1_section_aut_eq_zero_hyps (Φ : HolAutS2) :
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Φ.φ ∘ p1Ex 0) y) ∧
      sphere3.dbar jStd (Φ.φ ∘ p1Ex 0) = 0 := by
  have e : Φ.φ ∘ p1Ex 0 = Φ.φ := by rw [p1Ex_zero]; rfl
  rw [e]
  exact ⟨fun y => (Φ.smooth_φ y).mdifferentiableAt (by simp), Φ.dbar_eq_zero⟩

end GWMemoir
