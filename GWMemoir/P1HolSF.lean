import GWMemoir.P1HolSec
import GWMemoir.S2BlkSc

/-!
# The zeros of `f_u` at `u = id` with the marked points fixed

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and the
solution set `S(∂̄_J)` of Theorem 1.12 (p. 9), for `sphere3`, `Q = S²`, `J = jStd`, at the centre
`u = id` with the section `s2F = f_u` on `H^{3,δ₀}_c(S², u*TS²)` (`GWMemoir.S2BlkSc`).

## The link between `s2F x = 0` and holomorphy of `ex_id(ξ)`

On the ball `‖x‖ < s2Rad jStd A` every `x` represents a continuous section `ξ` and `s2F x`
represents `f_u(ξ) = Γ(ex_id ξ, u)⁻¹ ∂̄_{jStd}(ex_id ξ)` (`s2F_rep_ball`).

* `p1_s2F_eq_zero_of_hol`: `∂̄_{jStd} ex_id(ξ) = 0` gives `s2F x = 0`;
* `p1_dbar_eq_zero_of_s2F`: conversely, if the form `f_u(ξ)` is continuous (`IsContForm`), then
  `s2F x = 0` gives `∂̄_{jStd} ex_id(ξ) = 0`: a continuous form with representative `0` is `0`
  (`IsFormRep.eq_zero`), and on the ball the transports `Γ` are invertible.

The representatives of `f_u(ξ)` are taken almost everywhere, so without the continuity of `f_u(ξ)`
only the first direction holds.

## The sup bound and the zero set

* `p1_incD_sup_bound`: `‖ξ(y)‖ ≤ p1IncK A · ‖x‖` in `ℝ³` for every `y` (the disc sup bound
  `s2_sup_bound` and the derivative of the inverse chart, bounded on the compact disc images);
* `p1SecRad A = min (s2Rad jStd A) (1/50 / (p1IncK A + 1))`; `p1_small_of_norm_lt`: on the ball
  of this radius `‖ξ(y)‖ < 1/50`, the closeness hypothesis of Lemma A
  (`GWMemoir.p1_section_eq_zero`);
* **`p1_s2F_zero_iff`**: for `‖x‖ < p1SecRad A` representing `ξ` with `ξ(eᵢ) = 0`, `ex_id(ξ)`
  differentiable and `f_u(ξ)` continuous, `s2F x = 0 ↔ x = 0`;
* `p1_s2F_zero_iff_hyps`: `x = 0` satisfies the hypotheses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Metric Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. `s2F x = 0` and `∂̄ ex_id(ξ) = 0` -/

section Link

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **A holomorphic `ex_id(ξ)` is a zero of `f_u`**: if `x` lies in the ball, represents the
continuous section `ξ`, and `∂̄_{jStd} ex_id(ξ) = 0`, then `s2F x = 0`. -/
theorem p1_s2F_eq_zero_of_hol {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    {x : (s2SecSc hA δ h0 hmono) 0} (hx : x ∈ ball 0 (s2Rad jStd A)) (hr : IsRep η x.1)
    (hcr : sphere3.dbar jStd (p1Ex η) = 0) : s2F jStd hA G δ h0 hmono x = 0 := by
  have h := s2F_rep_ball jStd hA G δ h0 hmono hc hx hr
  have e : s2Fu jStd ncMU η = 0 := by
    funext y
    change Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (η y)) ∘L
      sphere3.dbar jStd (p1Ex η) y = 0
    rw [hcr]
    exact ContinuousLinearMap.comp_zero _
  rw [e] at h
  exact Subtype.ext (h.unique (isFormRep_zero (A := A)))

/-- On the ball, the transport `Γ(ex(y, ξ(y)), y)` is invertible at every point. -/
lemma p1h_isUnit_transport {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    {x : (s2SecSc hA δ h0 hmono) 0} (hx : x ∈ ball 0 (s2Rad jStd A)) (hr : IsRep η x.1)
    (y : sphere3.S) : IsUnit (ncM_localAddition.transport jStd (ncMU y) (η y)) := by
  rw [mem_ball, dist_zero_right] at hx
  have hsm := s2_small_of_norm_lt jStd hc hr hx
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  · have hpK : p ∈ KP := discD_sub_KP (mem_discD_of_core hp)
    obtain ⟨hdom, hu⟩ := s2BlkEps_spec jStd A i p hpK _
      ((hsm i p hpK).trans (by linarith [s2BlkEps_pos jStd A]))
    exact isUnit_transport_of_s2Gam jStd (A.center i) η hdom hu
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j

/-- **A zero of `f_u` with continuous `f_u(ξ)` is holomorphic**: if `x` lies in the ball,
represents `ξ`, the form `f_u(ξ)` is continuous and `s2F x = 0`, then
`∂̄_{jStd} ex_id(ξ) = 0`. -/
theorem p1_dbar_eq_zero_of_s2F {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    {x : (s2SecSc hA δ h0 hmono) 0} (hx : x ∈ ball 0 (s2Rad jStd A)) (hr : IsRep η x.1)
    (hcont : IsContForm ncMU (s2Fu jStd ncMU η)) (hF : s2F jStd hA G δ h0 hmono x = 0) :
    sphere3.dbar jStd (p1Ex η) = 0 := by
  have h := s2F_rep_ball jStd hA G δ h0 hmono hc hx hr
  have h' : IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (s2Fu jStd ncMU η) 0 := by
    rw [hF] at h; exact h
  have hs := IsFormRep.eq_zero (X := sphere3) rfl hcont h'
  funext y
  have hU := p1h_isUnit_transport hA δ h0 hmono hc hx hr y
  have e := congrFun hs y
  change Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (η y)) ∘L
    sphere3.dbar jStd (p1Ex η) y = 0 at e
  set T := ncM_localAddition.transport jStd (ncMU y) (η y)
  calc sphere3.dbar jStd (p1Ex η) y = (T * Ring.inverse T) * sphere3.dbar jStd (p1Ex η) y := by
        rw [Ring.mul_inverse_cancel T hU, one_mul]
    _ = T * (Ring.inverse T ∘L sphere3.dbar jStd (p1Ex η) y) := by rw [mul_assoc]; rfl
    _ = 0 := by rw [e, mul_zero]

end Link

/-! ## 2. The sup bound in `ℝ³` -/

section Sup

/-- `ξ(q)` in `ℝ³` is the derivative of the inverse chart at `z` applied to the chart
coordinate `c̃(x) = Γ_{q → z} ξ(q)`, `q = ψ⁻¹ x`. -/
lemma p1h_incD_eq (z : S2) (η : Section E2 sphere3) (x : E2) :
    incD ((extChartAt 𝓘(ℝ, E2) z).symm x) (η ((extChartAt 𝓘(ℝ, E2) z).symm x)) =
      fderiv ℝ (s2Inc z) x (s2C z η x) := by
  rw [fderiv_s2Inc, ContinuousLinearMap.comp_apply, s2C_tcc]

variable (A : SectionAtlas (E := E2) sphere3 ncMU)

lemma p1h_exists_fderiv_bound (i : Fin A.nd) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ KP,
    ‖fderiv ℝ (s2Inc (A.center i)) (sphere3.place (A.center i) (A.ε i) p)‖ ≤ M := by
  have hK : IsCompact (sphere3.place (A.center i) (A.ε i) '' KP) :=
    isCompact_KP.image (continuous_place (X := sphere3) _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((contDiff_s2Inc (A.center i)).continuous_fderiv (by simp)).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun p hp => (hC _ ⟨p, hp, rfl⟩).trans (le_max_left _ _)⟩

/-- The constant of the sup bound in `ℝ³`. -/
def p1IncK : ℝ := (∑ i, (p1h_exists_fderiv_bound A i).choose) * s2SupK A

lemma p1IncK_nonneg : 0 ≤ p1IncK A :=
  mul_nonneg (Finset.sum_nonneg fun i _ => (p1h_exists_fderiv_bound A i).choose_spec.1)
    (s2SupK_nonneg A)

variable {A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The sup bound in `ℝ³`**: if `v` represents a continuous section `ξ` at `u = id`, then
`‖ξ(y)‖ ≤ p1IncK A · ‖v‖` for every `y` (the tangent vector read in `ℝ³` through `incD`). -/
theorem p1_incD_sup_bound {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) (y : S2) :
    ‖incD y (η y)‖ ≤ p1IncK A * ‖v‖ := by
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  swap
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j
  have hpK : p ∈ KP := discD_sub_KP (mem_discD_of_core hp)
  set z := A.center i
  set x := sphere3.place z (A.ε i) p
  have e : incD (sphere3.discPt z (A.ε i) p) (η (sphere3.discPt z (A.ε i) p)) =
      fderiv ℝ (s2Inc z) x (s2C z η x) := p1h_incD_eq z η x
  rw [e]
  obtain ⟨hM0, hM⟩ := (p1h_exists_fderiv_bound A i).choose_spec
  have hs := s2_sup_bound hc hr i hpK
  have hMle : (p1h_exists_fderiv_bound A i).choose ≤
      ∑ i, (p1h_exists_fderiv_bound A i).choose :=
    Finset.single_le_sum (f := fun i => (p1h_exists_fderiv_bound A i).choose)
      (fun i _ => (p1h_exists_fderiv_bound A i).choose_spec.1) (Finset.mem_univ i)
  have hK := s2SupK_nonneg A
  calc ‖fderiv ℝ (s2Inc z) x (s2C z η x)‖ ≤ ‖fderiv ℝ (s2Inc z) x‖ * ‖s2C z η x‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (p1h_exists_fderiv_bound A i).choose * (s2SupK A * ‖v‖) :=
        mul_le_mul (hM p hpK) hs (norm_nonneg _) hM0
    _ ≤ (∑ i, (p1h_exists_fderiv_bound A i).choose) * (s2SupK A * ‖v‖) :=
        mul_le_mul_of_nonneg_right hMle (mul_nonneg hK (norm_nonneg _))
    _ = p1IncK A * ‖v‖ := by rw [p1IncK, mul_assoc]

variable (A) in
/-- The radius of the ball of sections on which Lemma A applies. -/
def p1SecRad : ℝ := min (s2Rad jStd A) (p1HolEps / (p1IncK A + 1))

variable (A) in
lemma p1SecRad_pos : 0 < p1SecRad A :=
  lt_min (s2Rad_pos jStd A) (div_pos p1HolEps_pos (by linarith [p1IncK_nonneg A]))

lemma p1SecRad_le : p1SecRad A ≤ s2Rad jStd A := min_le_left _ _

/-- **On the ball of radius `p1SecRad A` the sections are `1/50`-small in `ℝ³`.** -/
theorem p1_small_of_norm_lt {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) (hv : ‖v‖ < p1SecRad A) (y : S2) :
    ‖incD y (η y)‖ < p1HolEps := by
  have hK := p1IncK_nonneg A
  have hK1 : 0 < p1IncK A + 1 := by linarith
  have hv' : ‖v‖ * (p1IncK A + 1) < p1HolEps :=
    (lt_div_iff₀ hK1).1 (hv.trans_le (min_le_right _ _))
  refine (p1_incD_sup_bound hc hr y).trans_lt ?_
  nlinarith [norm_nonneg v]

end Sup

/-! ## 3. The zero set on the ball -/

/-- Two block tuples representing the same section at `u = id` are equal. -/
lemma p1h_isRep_unique {A : SectionAtlas (E := E2) sphere3 ncMU} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
    {hmono : StrictMono δ} {η : Section E2 sphere3} {v w : (blocks A δ h0 hmono) 0}
    (h : IsRep η v) (h' : IsRep η w) : v = w :=
  Prod.ext (funext fun ik => H_ext_ae ((h.1 ik.1 ik.2).trans (h'.1 ik.1 ik.2).symm))
    (funext fun jk => Prod.ext ((h.2 jk.1 jk.2).1.trans (h'.2 jk.1 jk.2).1.symm)
      (H_ext_ae (((h.2 jk.1 jk.2).2).trans ((h'.2 jk.1 jk.2).2).symm)))

section Zero

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The zeros of `f_u` at `u = id` with the marked points fixed**: let `‖x‖ < p1SecRad A`
represent the continuous section `ξ` with `ξ(eᵢ) = 0` for `i = 0, 1, 2`, `ex_id(ξ)`
differentiable at every point and `f_u(ξ)` continuous.  Then `s2F x = 0` exactly when `x = 0`. -/
theorem p1_s2F_zero_iff {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    {x : (s2SecSc hA δ h0 hmono) 0} (hx : ‖x‖ < p1SecRad A) (hr : IsRep η x.1)
    (hz : ∀ i, η (pt i) = 0) (hd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Ex η) y)
    (hcont : IsContForm ncMU (s2Fu jStd ncMU η)) :
    s2F jStd hA G δ h0 hmono x = 0 ↔ x = 0 := by
  constructor
  · intro hF
    have hxb : x ∈ ball 0 (s2Rad jStd A) := by
      rw [mem_ball, dist_zero_right]; exact hx.trans_le p1SecRad_le
    have hcr := p1_dbar_eq_zero_of_s2F hA G δ h0 hmono hc hxb hr hcont hF
    have hη : η = 0 :=
      p1_section_eq_zero (fun y => p1_small_of_norm_lt hc hr hx y) hz hd hcr
    subst hη
    have hx0 : x.1 = 0 :=
      p1h_isRep_unique hr (isRep_zero (A := A) (δ := δ) (h0 := h0) (hmono := hmono))
    exact Subtype.ext hx0
  · rintro rfl
    exact s2F_zero hA G δ h0 hmono

/-- **The hypotheses of `p1_s2F_zero_iff` are satisfiable**: `x = 0` with `ξ = 0`. -/
theorem p1_s2F_zero_iff_hyps :
    IsContSection ncMU (0 : Section E2 sphere3) ∧
      ‖(0 : (s2SecSc hA δ h0 hmono) 0)‖ < p1SecRad A ∧
      IsRep (0 : Section E2 sphere3) (0 : (s2SecSc hA δ h0 hmono) 0).1 ∧
      (∀ i, (0 : Section E2 sphere3) (pt i) = 0) ∧
      (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Ex 0) y) ∧
      IsContForm ncMU (s2Fu jStd ncMU 0) := by
  refine ⟨isContSection_zero, by rw [norm_zero]; exact p1SecRad_pos A, isRep_zero, fun _ => rfl,
    p1_section_eq_zero_hyps.2.2.1, ?_⟩
  rw [s2Fu_id_zero]
  intro z
  have : formAt ncMU z (0 : Form E2 sphere3) = fun _ => 0 := funext (formAt_zero ncMU z)
  rw [this]
  exact continuousOn_const

end Zero

end GWMemoir
