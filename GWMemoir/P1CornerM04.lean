import GWMemoir.P1CornerDom
import GWMemoir.P1TripDomIso
import GWMemoir.NodeProp24Mob

/-!
# The corner charts of type `01` and the charts at `D₁₂₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 and
Proposition 3.12 (p. 69), for `M̄₀,₃(ℙ¹, 1)`: the domain of a corner chart in which the
ghost–ghost node `B ∼ C` is glued and the node `A ∼ B` is not (type `01`, `p1CDom01`) is a
domain of a chart at the stratum `D₁₂₃` (`p1TripDom0`): the glued ghost `S_{a₂}` carries
`z_k, z_i, z_j` and the node, a four-pointed sphere with the `M̄₀,₄` coordinate `κ_s(c₂)`.

In the coordinate `w = χ` of the glued ghost of type `01` the special points are
`z_k = 1`, the node `0`, `z_i = 1/c`, `z_j = i/c` (`c = c(a₂)`); on the ghost at `D₁₂₃` they
are `χ⁻¹(λ)`, `-e₂` (`w = ∞`), the node `0`, `χ⁻¹(λκ)`.  The Möbius map
`ψ_μ(w) = μw/(1 - w)` (`μ = λ(c - 1)`) keeps the node and the main sphere, and sends
`z_k ↦ ∞`, `z_i ↦ λ`, `z_j ↦ λ κ_s(c)`, where

  `κ_s(c) = (1 - c)/(1 + i c)`  (`p1cmKap`).

So the marked points match under the relabelling `p1cmPerm = (2 3)`: the points
`(σ₁, σ₂, χ⁻¹(λ), -e₂, χ⁻¹(λκ))` of `D₁₂₃` are `(σ₁, σ₂, z_i, z_k, z_j)`.  With the three
marked points of `M̄₀,₃` this is the corner label `τ₁ = (1 2)` (`p1cdTau 1`): the label `1`
sits at `z_k` and at `-e₂`.

## Main results

* `p1cmKap`, `p1cmKapA a₂ = κ_s(c(a₂))`; **`p1cmKap_cr`**: `κ_s(c)` is the cross-ratio
  `(z_i, z_k, node; z_j)` of the glued ghost, and `κ_s = 1/(1 - p1cco_X01)`
  (`p1cmKap_eq_X01`); **`p1cmKap_zero`**: `κ_s(0) = 1`, the boundary point of `M̄₀,₄` where
  `z_i` and `z_j` collide; `κ_s` is holomorphic on `|c| < 1` (`p1cmKap_differentiableOn`,
  `p1cmKap_analyticAt`) with `κ_s'(0) = -(1 + i)` (`p1cmKap_hasDerivAt`), and it is an
  involution (`p1cmKap_kap`).  In `a₂`: `|c(a₂)| ≤ |a₂|` (`p1cm_norm_c_le`), so
  `κ_s(c(a₂)) → 1` as `a₂ → 0` (`p1cmKapA_tendsto`).  The map `a ↦ c(a)` is not holomorphic
  (`c(a) = e^{-2π(R + 2)} a/|a|`), so holomorphy is stated in `c`.
* **`p1cmIso01c`**: for every `λ` with `κ_s(c) ∈ Λ_λ`, an isomorphism
  `p1CDom01c c` (relabelled by `(2 3)`) `≅ p1TripDom0 λ κ_s(c)`, the identity on the main
  sphere and `ψ_{λ(c-1)}` on the ghost; `p1cmIso01` for `c = c(a₂)`.  At `λ = λ_s(c) = 1/(c - 1)`
  (`p1cmLam`) the ghost map is `w ↦ w/(1 - w)`, independent of `a₂` (`p1cmIso01s`).
* **`p1cmIso01F`**: the forgetful domains `p1CDom01F τ₁ a₂ ≅ p1TripDom0F λ κ_s(c(a₂))`.
* **`p1cm_iso01_of_kap`**: conversely every `κ` with `0 < |κ - 1| < 1/5` is `κ_s(c)` for an
  admissible `c = κ_s(κ)`, and then `p1TripDom0 λ κ ≅ p1CDom01c c` (relabelled).
* Witnesses at `a₂ = 1/4`, `a₂ = 1/8` and `κ = 9/10`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck (glLength expProfile)

/-! ## 1. The ghost coordinate `κ_s` -/

/-- **The `M̄₀,₄` coordinate of the glued ghost of type `01`**: `κ_s(c) = (1 - c)/(1 + i c)`. -/
def p1cmKap (c : ℂ) : ℂ := (1 - c) / (1 + Complex.I * c)

/-- `κ_s(c(a₂))`, the ghost coordinate as a function of the gluing parameter. -/
def p1cmKapA (a₂ : ℂ) : ℂ := p1cmKap (nodeSa_c a₂)

/-- **The scaling `λ_s(c) = 1/(c - 1)`** for which the ghost map is `w ↦ w/(1 - w)`. -/
def p1cmLam (c : ℂ) : ℂ := 1 / (c - 1)

lemma p1cm_one_add_I_mul_ne {c : ℂ} (hc : ‖c‖ < 1) : 1 + Complex.I * c ≠ 0 := by
  intro h
  have h1 : Complex.I * c = -1 := by linear_combination h
  have h2 := congrArg norm h1
  rw [norm_mul, Complex.norm_I, one_mul, norm_neg, norm_one] at h2
  linarith

lemma p1cm_norm_one_add_I_mul_ge (c : ℂ) : 1 - ‖c‖ ≤ ‖1 + Complex.I * c‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (-(Complex.I * c))
  rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_I, one_mul] at h
  exact h

lemma p1cm_norm_one_add_I_mul_le (c : ℂ) : ‖1 + Complex.I * c‖ ≤ 1 + ‖c‖ := by
  have h := norm_add_le (1 : ℂ) (Complex.I * c)
  rwa [norm_one, norm_mul, Complex.norm_I, one_mul] at h

/-- **`κ_s(0) = 1`**: at `c = 0` the points `z_i`, `z_j` collide, the boundary point `κ = 1` of
`M̄₀,₄`. -/
theorem p1cmKap_zero : p1cmKap 0 = 1 := by simp [p1cmKap]

/-- `κ_s(c) ≠ 1` for `c ≠ 0`. -/
theorem p1cmKap_ne_one {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1) : p1cmKap c ≠ 1 := by
  intro h
  rw [p1cmKap, div_eq_one_iff_eq (p1cm_one_add_I_mul_ne hc)] at h
  have h2 : c * (1 + Complex.I) = 0 := by linear_combination -h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hc0 h3
  · exact p1tco_one_add_I_ne h3

/-- `κ_s(c) ≠ 0` for `c ≠ 1`. -/
theorem p1cmKap_ne_zero {c : ℂ} (hc1 : c ≠ 1) (hc : ‖c‖ < 1) : p1cmKap c ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 (Ne.symm hc1)) (p1cm_one_add_I_mul_ne hc)

/-- **`κ_s` is an involution**: `κ_s(κ_s(c)) = c`. -/
theorem p1cmKap_kap {c : ℂ} (hc : 1 + Complex.I * c ≠ 0) : p1cmKap (p1cmKap c) = c := by
  have hc' : 1 + c * Complex.I ≠ 0 := by rwa [mul_comm]
  have e1 : 1 - p1cmKap c = c * (1 + Complex.I) / (1 + Complex.I * c) := by
    unfold p1cmKap; field_simp; ring
  have e2 : 1 + Complex.I * p1cmKap c = (1 + Complex.I) / (1 + Complex.I * c) := by
    unfold p1cmKap; field_simp; ring
  have h := p1tco_one_add_I_ne
  conv_lhs => rw [p1cmKap, e1, e2]
  field_simp

/-- **`κ_s = 1/(1 - X₀₁)`**, `X₀₁ = p1cco_X01 c` the cross-ratio `(z_k, node, z_i; z_j)` of
`p1cd01_cr`. -/
theorem p1cmKap_eq_X01 {c : ℂ} (hc : ‖c‖ < 1) : p1cmKap c = 1 / (1 - p1cco_X01 c) := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm (p1tco_ne_one hc))
  have h2 := p1cm_one_add_I_mul_ne hc
  rw [p1cco_X01_eq, p1tco_m, p1cmKap]
  have e : 1 - -(1 + Complex.I) * c / (1 - c) = (1 + Complex.I * c) / (1 - c) := by
    field_simp; ring
  rw [e, one_div_div]

/-- **`κ_s(c)` is the cross-ratio `(z_i, z_k, node; z_j)` of the glued ghost of type `01`**,
read in `χ`: `(1/c, 1, 0; i/c)`. -/
theorem p1cmKap_cr {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1) :
    p1cco_cr (nodeU_chart (p1cdP c)) (nodeU_chart (pt 0)) (nodeU_chart (pt 2))
      (nodeU_chart (p1cdQ c)) = p1cmKap c := by
  rw [p1cdP, p1cdQ, nodeSa_chi_chi_symm, nodeSa_chi_chi_symm, p1cd_chi_pt0, p1cd_chi_pt2]
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm (p1tco_ne_one hc))
  have hI : Complex.I - c ≠ 0 := sub_ne_zero.2 (Ne.symm (p1tco_ne_I hc))
  have h2 := p1cm_one_add_I_mul_ne hc
  have hI' : Complex.I / c - 1 ≠ 0 := by
    rw [div_sub_one hc0]; exact div_ne_zero (sub_ne_zero.2 (Ne.symm (p1tco_ne_I hc))) hc0
  unfold p1cco_cr p1cmKap
  rw [sub_zero, sub_zero, div_eq_div_iff (mul_ne_zero hI' (one_div_ne_zero hc0)) h2]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **`κ_s` is holomorphic on `|c| < 1`.** -/
theorem p1cmKap_differentiableOn : DifferentiableOn ℂ p1cmKap (Metric.ball 0 1) := by
  intro c hc
  rw [Metric.mem_ball, dist_zero_right] at hc
  exact (((differentiableAt_const _).sub differentiableAt_id).div
    ((differentiableAt_const _).add ((differentiableAt_id (x := c)).const_mul Complex.I))
    (p1cm_one_add_I_mul_ne hc)).differentiableWithinAt

/-- **`κ_s` is analytic at `c = 0`.** -/
theorem p1cmKap_analyticAt : AnalyticAt ℂ p1cmKap 0 :=
  p1cmKap_differentiableOn.analyticAt (Metric.ball_mem_nhds 0 one_pos)

/-- **`κ_s'(0) = -(1 + i)`**: `κ_s` is a local biholomorphism at `0`. -/
theorem p1cmKap_hasDerivAt : HasDerivAt p1cmKap (-(1 + Complex.I)) 0 := by
  have h1 : HasDerivAt (fun c : ℂ => 1 - c) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_sub 1
  have h2 : HasDerivAt (fun c : ℂ => 1 + Complex.I * c) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul Complex.I).const_add 1
  have h := h1.div h2 (by simp)
  have e : (-1 * (1 + Complex.I * 0) - (1 - 0) * Complex.I) / (1 + Complex.I * 0) ^ 2 =
      -(1 + Complex.I) := by ring
  rw [e] at h
  exact h

/-! ## 2. `κ_s` along the gluing parameter -/

/-- **`|c(a)| ≤ |a|`** for `a ≠ 0`. -/
theorem p1cm_norm_c_le {a : ℂ} (ha : a ≠ 0) : ‖nodeSa_c a‖ ≤ ‖a‖ := by
  rw [nodeSa_norm_c]
  have hr : 0 < ‖a‖ := norm_pos_iff.2 ha
  set y := 2 * Real.pi * (glLength a + 2) with hy
  have hR : ‖a‖⁻¹ + 1 - Real.exp 1 ≤ glLength a := by
    unfold glLength expProfile
    linarith [Real.add_one_le_exp ‖a‖⁻¹]
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hy1 : ‖a‖⁻¹ ≤ y := by
    have : ‖a‖⁻¹ ≤ glLength a + 2 := by linarith
    have h0 : 0 ≤ glLength a + 2 := le_trans (inv_nonneg.2 hr.le) this
    nlinarith [Real.pi_gt_three]
  have hexp : Real.exp (-2 * Real.pi * (glLength a + 2)) = (Real.exp y)⁻¹ := by
    rw [← Real.exp_neg]; congr 1; rw [hy]; ring
  rw [hexp]
  have h2 : ‖a‖⁻¹ ≤ Real.exp y := le_trans hy1 (by linarith [Real.add_one_le_exp y])
  calc (Real.exp y)⁻¹ ≤ (‖a‖⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hr) h2
    _ = ‖a‖ := inv_inv _

/-- `c(a) → 0` as `a → 0`, `a ≠ 0`. -/
theorem p1cm_tendsto_c : Tendsto nodeSa_c (𝓝[≠] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_norm_zero.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact p1cm_norm_c_le ha

/-- **`κ_s(c(a₂)) → 1` as `a₂ → 0`**: the corner charts of type `01` approach the boundary point
`κ = 1` of the charts at `D₁₂₃`. -/
theorem p1cmKapA_tendsto : Tendsto p1cmKapA (𝓝[≠] 0) (𝓝 1) := by
  have h := (p1cmKap_hasDerivAt.continuousAt).tendsto.comp p1cm_tendsto_c
  rwa [p1cmKap_zero] at h

/-! ## 3. The parameter region `Λ_λ` at `κ_s` -/

lemma p1cm_exp_lt : Real.exp (-2 * Real.pi) < 1 / 7 := by
  have h := Real.add_one_le_exp (2 * Real.pi)
  rw [show -2 * Real.pi = -(2 * Real.pi) by ring, Real.exp_neg]
  rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  nlinarith [Real.pi_gt_three]

/-- For `|c| < 1/4`, `κ_s(c) ∈ Λ_λ` once `|λ| ≥ 1/7` and `|λ κ_s(c)| ≥ 1/7`. -/
lemma p1cm_lam_of {c l : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1) (hl : 1 / 7 ≤ ‖l‖)
    (hlk : 1 / 7 ≤ ‖l * p1cmKap c‖) : P1TripLam l (p1cmKap c) :=
  ⟨p1cmKap_ne_zero (p1tco_ne_one hc) hc, p1cmKap_ne_one hc0 hc,
    lt_of_lt_of_le p1cm_exp_lt hl, lt_of_lt_of_le p1cm_exp_lt hlk⟩

lemma p1cm_norm_kap_ge {c : ℂ} (hc : ‖c‖ < 1 / 4) : 1 / 2 ≤ ‖p1cmKap c‖ := by
  have hc1 : ‖c‖ < 1 := by linarith
  have h2 := p1cm_one_add_I_mul_ne hc1
  rw [p1cmKap, norm_div, le_div_iff₀ (norm_pos_iff.2 h2)]
  have h3 := p1cm_norm_one_add_I_mul_le c
  have h4 : 1 - ‖c‖ ≤ ‖1 - c‖ := by
    have := norm_sub_norm_le (1 : ℂ) c; rwa [norm_one] at this
  nlinarith [norm_nonneg c]

/-- **The chart `λ = 1`**: `κ_s(c) ∈ Λ₁` for `0 < |c| < 1/4`. -/
theorem p1cm_lam_one {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1 / 4) : P1TripLam 1 (p1cmKap c) :=
  p1cm_lam_of hc0 (by linarith) (by rw [norm_one]; norm_num)
    (by rw [one_mul]; linarith [p1cm_norm_kap_ge hc])

/-- `λ_s(c) κ_s(c) = -1/(1 + i c)`. -/
lemma p1cmLam_mul_kap {c : ℂ} (hc : ‖c‖ < 1) :
    p1cmLam c * p1cmKap c = -1 / (1 + Complex.I * c) := by
  have h1 : c - 1 ≠ 0 := sub_ne_zero.2 (p1tco_ne_one hc)
  unfold p1cmLam p1cmKap
  field_simp
  ring

/-- **The chart `λ = λ_s(c)`**: `κ_s(c) ∈ Λ_{λ_s(c)}` for `0 < |c| < 1/4`. -/
theorem p1cm_lam_s {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1 / 4) :
    P1TripLam (p1cmLam c) (p1cmKap c) := by
  have hc1 : ‖c‖ < 1 := by linarith
  refine p1cm_lam_of hc0 hc1 ?_ ?_
  · rw [p1cmLam, norm_div, norm_one, le_div_iff₀ (norm_pos_iff.2
      (sub_ne_zero.2 (p1tco_ne_one hc1)))]
    have := norm_sub_le c 1
    rw [norm_one] at this
    linarith
  · rw [p1cmLam_mul_kap hc1, norm_div, norm_neg, norm_one,
      le_div_iff₀ (norm_pos_iff.2 (p1cm_one_add_I_mul_ne hc1))]
    linarith [p1cm_norm_one_add_I_mul_le c]

/-- `|c(a)| < 1/4` for `0 < |a| < 1/2`. -/
lemma p1cm_c_lt {a : ℂ} (h0 : a ≠ 0) (h : ‖a‖ < 1 / 2) : ‖nodeSa_c a‖ < 1 / 4 :=
  nodeSa_norm_c_lt h0 h

/-! ## 4. The ghost map `ψ_μ(w) = μ w/(1 - w)` -/

lemma p1cm_hr : (-1 : ℂ) ≠ 0 := by norm_num

lemma p1cm_hd {μ : ℂ} (hμ : μ ≠ 0) : μ * 1 - 0 * -1 ≠ 0 := by simpa using hμ

/-- **The ghost map** `ψ_μ(w) = μw/(1 - w)`: `1 ↦ ∞`, `0 ↦ 0`. -/
def p1cmPsi (μ : ℂ) (hμ : μ ≠ 0) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  nodeSaMfd_mobD p1cm_hr (p1cm_hd hμ)

theorem p1cmPsi_holo {μ : ℂ} (hμ : μ ≠ 0) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cmPsi μ hμ) y).comp (jStdMap y) =
      (jStdMap (p1cmPsi μ hμ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cmPsi μ hμ) y) :=
  (nodeSaMfd_mob_smooth p1cm_hr (p1cm_hd hμ) y).2

/-- `ψ_μ(χ⁻¹ w) = χ⁻¹(μw/(1 - w))` for `w ≠ 1`. -/
lemma p1cmPsi_chi {μ : ℂ} (hμ : μ ≠ 0) {w : ℂ} (hw : w ≠ 1) :
    p1cmPsi μ hμ (nodeU_chart.symm w) = nodeU_chart.symm (μ * w / (1 - w)) := by
  change nodeSaMfd_mob μ 0 (-1) 1 (nodeU_chart.symm w) = _
  rw [nodeSaMfd_mob_of (nodeSa_chi_symm_ne w) (by rw [nodeSa_chi_chi_symm]; simpa using hw),
    nodeSa_chi_chi_symm]
  congr 1
  unfold nodeSaMfd_F
  congr 1 <;> ring

/-- `ψ_μ(e₂) = e₂`: the node stays. -/
lemma p1cmPsi_pt2 {μ : ℂ} (hμ : μ ≠ 0) : p1cmPsi μ hμ (pt 2) = pt 2 := by
  rw [p1cd_pt2_eq, p1cmPsi_chi hμ zero_ne_one]
  simp

/-- `ψ_μ(e₀) = -e₂`: the point `z_k` goes to `∞`. -/
lemma p1cmPsi_pt0 {μ : ℂ} (hμ : μ ≠ 0) : p1cmPsi μ hμ (pt 0) = -pt 2 := by
  change nodeSaMfd_mob μ 0 (-1) 1 (pt 0) = _
  exact nodeSaMfd_mob_pole (pt_ne_neg 0) (by rw [p1cd_chi_pt0]; norm_num)

/-! ## 5. Isomorphisms of nodal domains on `twoSpheres` -/

section TwoIso

variable {n : ℕ}

/-- **An isomorphism of relabelled nodal domains on `twoSpheres`** from two `j`-preserving
diffeomorphisms `A, B` of `S²` which keep the nodal point `e₂` and match the marked points. -/
def p1cmTwoIso {z z' : Fin n → S22} (hz : P1NMarkAdm z) (hz' : P1NMarkAdm z')
    (π : Equiv.Perm (Fin n)) (A B : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (hA : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) A x).comp (jStdMap x) =
      (jStdMap (A x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) A x))
    (hB : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) B x).comp (jStdMap x) =
      (jStdMap (B x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) B x))
    (hA2 : A (pt 2) = pt 2) (hB2 : B (pt 2) = pt 2)
    (hm : ∀ i, Diffeomorph.sumCongr A B (z (π i)) = z' i) :
    ((p1NDomM z hz).relabelMarked π).Iso (p1NDomM z' hz') where
  φ := Diffeomorph.sumCongr A B
  holo := by
    rintro (x | x)
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr A B) (Sum.inl x)).comp
          (jStdMap x) = (jStdMap (A x)).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr A B) (Sum.inl x))
      rw [nodeProp24_mfderiv_sum_inl]; exact hA x
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr A B) (Sum.inr x)).comp
          (jStdMap x) = (jStdMap (B x)).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr A B) (Sum.inr x))
      rw [nodeProp24_mfderiv_sum_inr]; exact hB x
  marked := hm
  nodes := by
    change Sym2.map (Diffeomorph.sumCongr A B) '' {s(Sum.inl (pt 2), Sum.inr (pt 2))} =
      {s(Sum.inl (pt 2), Sum.inr (pt 2))}
    rw [image_singleton, Sym2.map_mk]
    change {s(Sum.inl (A (pt 2)), Sum.inr (B (pt 2)))} = _
    rw [hA2, hB2]

lemma p1cm_holo_refl (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) x).comp (jStdMap x) =
      (jStdMap (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞ x)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) x) := by
  rw [Diffeomorph.coe_refl, mfderiv_id]
  rfl

/-- **An isomorphism of relabelled domains gives one of the forgetful domains**, for labels
`ι, ι'` with `π ∘ ι' = ι`. -/
def p1cmForgetIso {m : ℕ} {X Y : NodalSurface m} {π : Equiv.Perm (Fin m)}
    (f : (X.relabelMarked π).Iso Y) (ι : Fin n ↪ Fin m) (ι' : Fin n ↪ Fin m)
    (h : ∀ i, π (ι' i) = ι i) : (X.forgetMarked ι).Iso (Y.forgetMarked ι') where
  φ := f.φ
  holo := f.holo
  marked i := by
    have e := f.marked (ι' i)
    change f.φ (X.marked (π (ι' i))) = Y.marked (ι' i) at e
    change f.φ (X.marked (ι i)) = Y.marked (ι' i)
    rw [← h i]; exact e
  nodes := f.nodes

end TwoIso

/-! ## 6. The domain of type `01` is a domain at `D₁₂₃` -/

/-- **The relabelling** `(2 3)`: the points `(σ₁, σ₂, χ⁻¹(λ), -e₂, χ⁻¹(λκ))` of `D₁₂₃` are the
points `(σ₁, σ₂, z_i, z_k, z_j)` of the corner. -/
def p1cmPerm : Equiv.Perm (Fin 5) := Equiv.swap 2 3

/-- **The labels match**: the forgetful labels of `D₁₂₃` are those of the corner label
`τ₁ = (1 2)` (`p1cdTau 1`). -/
theorem p1cmPerm_lab (i : Fin 3) : p1cmPerm (p1TripLab i) = p1cdLab (p1cdTau 1) i := by
  fin_cases i <;> decide

section Iso01

variable {c l : ℂ} (hc : P1cdPar c)

lemma p1cm_mu_ne (hl : l ≠ 0) (hc1 : c ≠ 1) : l * (c - 1) ≠ 0 :=
  mul_ne_zero hl (sub_ne_zero.2 hc1)

include hc in
/-- The ghost map sends `z_i = χ⁻¹(1/c)` to `χ⁻¹(λ)`. -/
lemma p1cm_psi_P (hl : l ≠ 0) :
    p1cmPsi (l * (c - 1)) (p1cm_mu_ne hl hc.ne1) (p1cdP c) = nodeU_chart.symm l := by
  rw [p1cdP, p1cmPsi_chi _ hc.inv_ne1]
  congr 1
  have h0 := hc.ne0
  have h1 : c - 1 ≠ 0 := sub_ne_zero.2 hc.ne1
  field_simp

include hc in
/-- The ghost map sends `z_j = χ⁻¹(i/c)` to `χ⁻¹(λ κ_s(c))`. -/
lemma p1cm_psi_Q (hl : l ≠ 0) :
    p1cmPsi (l * (c - 1)) (p1cm_mu_ne hl hc.ne1) (p1cdQ c) =
      nodeU_chart.symm (l * p1cmKap c) := by
  rw [p1cdQ, p1cmPsi_chi _ hc.I_div_neI]
  congr 1
  have h0 := hc.ne0
  have hI : c - Complex.I ≠ 0 := sub_ne_zero.2 hc.neI
  have h2 := p1cm_one_add_I_mul_ne hc.lt1
  have h2' : 1 + c * Complex.I ≠ 0 := by rwa [mul_comm]
  unfold p1cmKap
  have hI' : 1 - Complex.I / c ≠ 0 := by
    rw [one_sub_div h0]; exact div_ne_zero (sub_ne_zero.2 hc.neI) h0
  rw [div_eq_iff hI']
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **The domain of type `01` is the domain at `D₁₂₃` with ghost coordinate `κ_s(c)`**: for
every `λ` with `κ_s(c) ∈ Λ_λ`, the identity on the main sphere and `ψ_{λ(c-1)}` on the ghost
form an isomorphism `p1CDom01c c` (relabelled by `(2 3)`) `≅ p1TripDom0 λ κ_s(c)`. -/
def p1cmIso01c (h : P1TripLam l (p1cmKap c)) :
    ((p1CDom01c c hc).relabelMarked p1cmPerm).Iso (p1TripDom0 l (p1cmKap c) h) :=
  p1cmTwoIso (p1cdAdm01 hc) (p1TripMarked_adm_lam h) p1cmPerm (Diffeomorph.refl _ _ _)
    (p1cmPsi (l * (c - 1)) (p1cm_mu_ne (p1tco_lam_ne_zero h) hc.ne1)) p1cm_holo_refl
    (p1cmPsi_holo _) rfl (p1cmPsi_pt2 _) (by
      have hl := p1tco_lam_ne_zero h
      intro i
      fin_cases i
      · rfl
      · rfl
      · change Sum.inr (p1cmPsi (l * (c - 1)) _ (p1cdP c)) = Sum.inr (nodeU_chart.symm l)
        rw [p1cm_psi_P hc hl]
      · change Sum.inr (p1cmPsi (l * (c - 1)) _ (pt 0)) = Sum.inr (-pt 2)
        rw [p1cmPsi_pt0]
      · change Sum.inr (p1cmPsi (l * (c - 1)) _ (p1cdQ c)) =
          Sum.inr (nodeU_chart.symm (l * p1cmKap c))
        rw [p1cm_psi_Q hc hl])

lemma p1cmIso01c_inl (h : P1TripLam l (p1cmKap c)) (x : S2) :
    (p1cmIso01c hc h).φ (Sum.inl x) = Sum.inl x := rfl

lemma p1cmIso01c_inr (h : P1TripLam l (p1cmKap c)) (x : S2) :
    (p1cmIso01c hc h).φ (Sum.inr x) =
      Sum.inr (p1cmPsi (l * (c - 1)) (p1cm_mu_ne (p1tco_lam_ne_zero h) hc.ne1) x) := rfl

end Iso01

/-- **The domain of type `01`**, `0 < |a₂| < 1/2`: `p1CDom01 a₂` (relabelled by `(2 3)`)
`≅ p1TripDom0 λ κ_s(c(a₂))`. -/
def p1cmIso01 {a₂ l : ℂ} (h0 : a₂ ≠ 0) (h : ‖a₂‖ < 1 / 2) (hl : P1TripLam l (p1cmKapA a₂)) :
    ((p1CDom01 a₂ h0 h).relabelMarked p1cmPerm).Iso (p1TripDom0 l (p1cmKapA a₂) hl) :=
  p1cmIso01c (p1cdPar_c h0 h) hl

/-- **At `λ = λ_s(c) = 1/(c - 1)`** the ghost map is `w ↦ w/(1 - w)` for every `c`. -/
def p1cmIso01s {a₂ : ℂ} (h0 : a₂ ≠ 0) (h : ‖a₂‖ < 1 / 2) :
    ((p1CDom01 a₂ h0 h).relabelMarked p1cmPerm).Iso
      (p1TripDom0 (p1cmLam (nodeSa_c a₂)) (p1cmKapA a₂)
        (p1cm_lam_s (nodeSa_c_ne_zero a₂) (p1cm_c_lt h0 h))) :=
  p1cmIso01 h0 h _

lemma p1cmLam_mu {c : ℂ} (hc1 : c ≠ 1) : p1cmLam c * (c - 1) = 1 := by
  unfold p1cmLam
  rw [one_div, inv_mul_cancel₀ (sub_ne_zero.2 hc1)]

/-- The ghost map of `p1cmIso01s` is `ψ₁ : w ↦ w/(1 - w)`. -/
theorem p1cmIso01s_inr {a₂ : ℂ} (h0 : a₂ ≠ 0) (h : ‖a₂‖ < 1 / 2) (x : S2) :
    (p1cmIso01s h0 h).φ (Sum.inr x) = Sum.inr (p1cmPsi 1 one_ne_zero x) := by
  have hc := p1cdPar_c h0 h
  have key : ∀ (μ : ℂ) (hμ : μ ≠ 0), μ = 1 → p1cmPsi μ hμ x = p1cmPsi 1 one_ne_zero x := by
    rintro μ hμ rfl; rfl
  change Sum.inr (p1cmPsi (p1cmLam (nodeSa_c a₂) * (nodeSa_c a₂ - 1)) _ x) = _
  rw [key _ _ (p1cmLam_mu hc.ne1)]

/-- **The forgetful domains**: `p1CDom01F τ₁ a₂ ≅ p1TripDom0F λ κ_s(c(a₂))`, `τ₁ = (1 2)`. -/
def p1cmIso01F {a₂ l : ℂ} (h0 : a₂ ≠ 0) (h : ‖a₂‖ < 1 / 2) (hl : P1TripLam l (p1cmKapA a₂)) :
    (p1CDom01F (p1cdTau 1) a₂ h0 h).Iso (p1TripDom0F l (p1cmKapA a₂) hl) :=
  p1cmForgetIso (p1cmIso01 h0 h hl) _ _ p1cmPerm_lab

/-! ## 7. Every ghost coordinate near `κ = 1` comes from a corner domain of type `01` -/

/-- An isomorphism `p1CDom01c c ≅ p1TripDom0 λ κ` whenever `κ = κ_s(c)`. -/
theorem p1cm_iso01_of_eq {c l κ : ℂ} (hc : P1cdPar c) (e : p1cmKap c = κ)
    (h : P1TripLam l κ) :
    Nonempty (((p1CDom01c c hc).relabelMarked p1cmPerm).Iso (p1TripDom0 l κ h)) := by
  subst e
  exact ⟨p1cmIso01c hc h⟩

lemma p1cm_norm_one_add_I_mul_ge' {κ : ℂ} (hκ : ‖κ - 1‖ < 1 / 5) :
    4 / 5 < ‖1 + Complex.I * κ‖ := by
  have e : 1 + Complex.I * κ = (1 + Complex.I) + Complex.I * (κ - 1) := by ring
  have hre : (1 + Complex.I * κ).re = 1 - (κ - 1).im := by simp; ring
  have him : |(κ - 1).im| ≤ ‖κ - 1‖ := Complex.abs_im_le_norm _
  have h1 : |(1 + Complex.I * κ).re| ≤ ‖1 + Complex.I * κ‖ := Complex.abs_re_le_norm _
  rw [hre] at h1
  have : (κ - 1).im < 1 / 5 := lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt him hκ)
  have h2 : 4 / 5 < 1 - (κ - 1).im := by linarith
  linarith [le_abs_self (1 - (κ - 1).im)]

/-- **For `0 < |κ - 1| < 1/5`, `c = κ_s(κ)` is admissible**, `|c| < 1/4`, and `κ_s(c) = κ`. -/
theorem p1cm_kap_inv {κ : ℂ} (hκ : ‖κ - 1‖ < 1 / 5) (hκ1 : κ ≠ 1) :
    P1cdPar (p1cmKap κ) ∧ ‖p1cmKap κ‖ < 1 / 4 ∧ p1cmKap (p1cmKap κ) = κ := by
  have hd := p1cm_norm_one_add_I_mul_ge' hκ
  have hd0 : 1 + Complex.I * κ ≠ 0 := by
    intro h; rw [h, norm_zero] at hd; linarith
  have hn : ‖p1cmKap κ‖ < 1 / 4 := by
    rw [p1cmKap, norm_div, div_lt_iff₀ (by linarith), ← norm_neg, neg_sub]
    linarith
  have hc1 : ‖p1cmKap κ‖ < 1 := by linarith
  refine ⟨⟨div_ne_zero (sub_ne_zero.2 (Ne.symm hκ1)) hd0, hc1⟩, hn, ?_⟩
  exact p1cmKap_kap hd0

/-- **Every domain at `D₁₂₃` with `0 < |κ - 1| < 1/5` is a corner domain of type `01`**:
`p1TripDom0 λ κ ≅ p1CDom01c (κ_s(κ))` (relabelled by `(2 3)`). -/
theorem p1cm_iso01_of_kap {l κ : ℂ} (hκ : ‖κ - 1‖ < 1 / 5) (hκ1 : κ ≠ 1)
    (h : P1TripLam l κ) :
    ∃ hc : P1cdPar (p1cmKap κ),
      Nonempty (((p1CDom01c (p1cmKap κ) hc).relabelMarked p1cmPerm).Iso (p1TripDom0 l κ h)) :=
  have hk := p1cm_kap_inv hκ hκ1
  ⟨hk.1, p1cm_iso01_of_eq hk.1 hk.2.2 h⟩

/-- `|c(a)| < 1/20` for `0 < |a| < 1/2` (from `|c(a)| < e^{-4π}`). -/
lemma p1cm_c_lt20 {a : ℂ} (h0 : a ≠ 0) (h : ‖a‖ < 1 / 2) : ‖nodeSa_c a‖ < 1 / 20 := by
  have h1 := p1tco_norm_c_lt h0 h
  have h2 : Real.exp (-4 * Real.pi) = Real.exp (-2 * Real.pi) * Real.exp (-2 * Real.pi) := by
    rw [← Real.exp_add]; ring_nf
  have h3 := p1cm_exp_lt
  have h4 := Real.exp_pos (-2 * Real.pi)
  rw [h2] at h1
  nlinarith

/-- **The gluing parameters give ghost coordinates in the punctured disc** `0 < |κ - 1| < 1/5`
around the boundary point `κ = 1`. -/
theorem p1cm_kapA_near {a₂ : ℂ} (h0 : a₂ ≠ 0) (h : ‖a₂‖ < 1 / 2) :
    p1cmKapA a₂ ≠ 1 ∧ ‖p1cmKapA a₂ - 1‖ < 1 / 5 := by
  have hc := p1cm_c_lt20 h0 h
  have hc1 : ‖nodeSa_c a₂‖ < 1 := by linarith
  refine ⟨p1cmKap_ne_one (nodeSa_c_ne_zero a₂) hc1, ?_⟩
  have h2 := p1cm_one_add_I_mul_ne hc1
  have h2' : 1 + nodeSa_c a₂ * Complex.I ≠ 0 := by rwa [mul_comm]
  have e : p1cmKap (nodeSa_c a₂) - 1 =
      -(1 + Complex.I) * nodeSa_c a₂ / (1 + Complex.I * nodeSa_c a₂) := by
    unfold p1cmKap; field_simp; ring
  have hnI : ‖(1 : ℂ) + Complex.I‖ ≤ 2 := by
    have := norm_add_le (1 : ℂ) Complex.I
    rw [norm_one, Complex.norm_I] at this; linarith
  have hd := p1cm_norm_one_add_I_mul_ge (nodeSa_c a₂)
  change ‖p1cmKap (nodeSa_c a₂) - 1‖ < 1 / 5
  rw [e, norm_div, norm_mul, norm_neg, div_lt_iff₀ (norm_pos_iff.2 h2)]
  nlinarith [norm_nonneg (nodeSa_c a₂)]

/-- **The domains of type `01` are domains at `D₁₂₃` near the boundary point**: for
`0 < |a₂| < 1/2` the coordinate `κ = κ_s(c(a₂))` satisfies `0 < |κ - 1| < 1/5`, and
`p1CDom01 a₂ ≅ p1TripDom0 1 κ` (relabelled). -/
theorem p1cm_iso01_near {a₂ : ℂ} (h0 : a₂ ≠ 0) (h : ‖a₂‖ < 1 / 2) :
    p1cmKapA a₂ ≠ 1 ∧ ‖p1cmKapA a₂ - 1‖ < 1 / 5 ∧
      Nonempty (((p1CDom01 a₂ h0 h).relabelMarked p1cmPerm).Iso
        (p1TripDom0 1 (p1cmKapA a₂) (p1cm_lam_one (nodeSa_c_ne_zero _) (p1cm_c_lt h0 h)))) :=
  ⟨(p1cm_kapA_near h0 h).1, (p1cm_kapA_near h0 h).2, ⟨p1cmIso01 h0 h _⟩⟩

/-! ## 8. Witnesses -/

lemma p1cm_quarter : (1 / 4 : ℂ) ≠ 0 ∧ ‖(1 / 4 : ℂ)‖ < 1 / 2 :=
  ⟨by norm_num, by rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num⟩

lemma p1cm_eighth : (1 / 8 : ℂ) ≠ 0 ∧ ‖(1 / 8 : ℂ)‖ < 1 / 2 :=
  ⟨by norm_num, by rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num⟩

/-- **Witness `a₂ = 1/4`**, chart `λ = 1`. -/
def p1cmIso01_quarter :
    ((p1CDom01 (1 / 4) p1cm_quarter.1 p1cm_quarter.2).relabelMarked p1cmPerm).Iso
      (p1TripDom0 1 (p1cmKapA (1 / 4))
        (p1cm_lam_one (nodeSa_c_ne_zero _) (p1cm_c_lt p1cm_quarter.1 p1cm_quarter.2))) :=
  p1cmIso01 _ _ _

/-- **Witness `a₂ = 1/8`**, chart `λ = λ_s`, and its forgetful form. -/
def p1cmIso01_eighth :
    ((p1CDom01 (1 / 8) p1cm_eighth.1 p1cm_eighth.2).relabelMarked p1cmPerm).Iso
      (p1TripDom0 (p1cmLam (nodeSa_c (1 / 8))) (p1cmKapA (1 / 8))
        (p1cm_lam_s (nodeSa_c_ne_zero _) (p1cm_c_lt p1cm_eighth.1 p1cm_eighth.2))) :=
  p1cmIso01s _ _

def p1cmIso01F_eighth :
    (p1CDom01F (p1cdTau 1) (1 / 8) p1cm_eighth.1 p1cm_eighth.2).Iso
      (p1TripDom0F (p1cmLam (nodeSa_c (1 / 8))) (p1cmKapA (1 / 8))
        (p1cm_lam_s (nodeSa_c_ne_zero _) (p1cm_c_lt p1cm_eighth.1 p1cm_eighth.2))) :=
  p1cmIso01F _ _ _

/-- **Witness `κ = 9/10`** in the chart `λ = 1`: the domain at `D₁₂₃` is a corner domain. -/
theorem p1cm_witness_kap :
    ∃ (h : P1TripLam 1 (9 / 10)) (hc : P1cdPar (p1cmKap (9 / 10))),
      Nonempty (((p1CDom01c (p1cmKap (9 / 10)) hc).relabelMarked p1cmPerm).Iso
        (p1TripDom0 1 (9 / 10) h)) := by
  have h : P1TripLam 1 (9 / 10) := p1tco_lam_one (by norm_num) (by
    rw [Complex.norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
    linarith [p1cm_exp_lt])
  have hk : ‖(9 / 10 : ℂ) - 1‖ < 1 / 5 := by
    rw [show (9 / 10 : ℂ) - 1 = -(1 / 10) by norm_num, norm_neg, Complex.norm_div, norm_one,
      Complex.norm_ofNat]
    norm_num
  obtain ⟨hc, hi⟩ := p1cm_iso01_of_kap hk (by norm_num) h
  exact ⟨h, hc, hi⟩

end GWMemoir
