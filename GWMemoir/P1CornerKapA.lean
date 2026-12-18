import GWMemoir.P1CornerM04
import GWMemoir.P1CornerUnifO
import GWMemoir.P1ParMap

/-!
# The ghost coordinate `κ_s` as a function of the gluing parameter `a₂`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 and
Proposition 3.12 (p. 69), for `M̄₀,₃(ℙ¹, 1)`.  `GWMemoir.P1CornerM04` identifies a domain at
the stratum `D₁₂₃` with coordinate `κ`, `0 < |κ - 1| < 1/5`, with a corner domain of type `01`
with gluing constant `c = κ_s(κ)` (`p1cm_iso01_of_kap`).  Here the gluing constant is read as
`c = c(a₂)` for a gluing parameter `a₂` of the corner chart, `|a₂| < ρ_C` (`p1cuRho`).

The map `a₂ ↦ κ = κ_s(c(a₂))` (`p1cmKapA`) is a composition of the holomorphic involution
`κ_s(c) = (1 - c)/(1 + ic)` with the exponential gluing profile `c(a) = e^{-2π(φ(|a|)+2)} a/|a|`,
which is smooth and injective on `ℂ^×` but not holomorphic.  Its inverse near `κ = 1` is
`κ ↦ c⁻¹(κ_s(κ))` (`p1ckInv`), with `c⁻¹(w) = w / (|w| log(e - 2 - log|w|/2π))` (`sdnl_cinv`).
Since `|c⁻¹(w)| = 1/log(e - 2 - log|w|/2π)` decreases to `0` with `|w|`, a small punctured disc
around `κ = 1` is reached from gluing parameters below any given radius `ρ`.

## Main results

* **`p1ck_norm_cinv_lt`**: `|w| < min(η, |c(ρ)|)`, `w ≠ 0`, gives `|c⁻¹(w)| < ρ`, with
  `|c(ρ)| = e^{-2π(e^{1/ρ} - e + 2)}` (`p1ckR`).
* **`p1ck_exists`**: for every `ρ > 0` there is `ρ₀ ∈ (0, 1/5]` such that every `κ` with
  `0 < |κ - 1| < ρ₀` is `κ_s(c(a₂))` for `a₂ = c⁻¹(κ_s(κ))`, `0 < |a₂| < min(ρ, 1/2)`.
* **`p1cm_iso01_of_kapA`**: for the corner chart `C`, there is `ρ₀ > 0` such that for
  `0 < |κ - 1| < ρ₀` and every `λ` with `κ ∈ Λ_λ` there is `a₂ ≠ 0`, `|a₂| < p1cuRho C`, with
  `κ = p1cmKapA a₂` and `p1CDom01 a₂ ≅ p1TripDom0 λ κ` (relabelled by `(2 3)`).
* **`p1ck_localDiffeo`**: off `0` the map `a₂ ↦ κ_s(c(a₂))` is C^∞ on `0 < |a₂| < 1/2`,
  `p1ckInv` is C^∞ on `0 < |κ - 1| < ρ₀`, `p1ckInv` is a left inverse of `p1cmKapA` on
  `0 < |a₂| < 1/2` and a right inverse on `0 < |κ - 1| < ρ₀`.
* Witnesses: `p1ck_witness` (`κ = 1 + ρ₀/2`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck (glLength expProfile)

/-! ## 1. `c⁻¹` on small discs -/

/-- `|c(ρ)| = e^{-2π(e^{1/ρ} - e + 2)}`. -/
def p1ckR (ρ : ℝ) : ℝ := Real.exp (-2 * Real.pi * (Real.exp ρ⁻¹ - Real.exp 1 + 2))

lemma p1ckR_pos (ρ : ℝ) : 0 < p1ckR ρ := Real.exp_pos _

/-- `|c⁻¹(w)| = 1 / log X(w)` for `0 < |w| < η`. -/
lemma p1ck_norm_cinv {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < sdnl_η) :
    ‖sdnl_cinv w‖ = (Real.log (sdnl_X w))⁻¹ := by
  have hX := sdnl_X_gt hw0 hw
  have hX0 : 0 < sdnl_X w := (Real.exp_pos 2).trans hX
  have hL : 2 < Real.log (sdnl_X w) := by
    rw [Real.lt_log_iff_exp_lt hX0]; exact hX
  have hn := norm_pos_iff.2 hw0
  have hr : 0 < (Real.log (sdnl_X w))⁻¹ * ‖w‖⁻¹ := by
    have : 0 < Real.log (sdnl_X w) := by linarith
    positivity
  rw [sdnl_cinv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_assoc,
    inv_mul_cancel₀ hn.ne', mul_one]

/-- **`|w| < |c(ρ)|` gives `|c⁻¹(w)| < ρ`** (for `0 < |w| < η`). -/
theorem p1ck_norm_cinv_lt {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hw0 : w ≠ 0) (hw : ‖w‖ < sdnl_η)
    (hwρ : ‖w‖ < p1ckR ρ) : ‖sdnl_cinv w‖ < ρ := by
  have hX := sdnl_X_gt hw0 hw
  have hX0 : 0 < sdnl_X w := (Real.exp_pos 2).trans hX
  have hL : 2 < Real.log (sdnl_X w) := by
    rw [Real.lt_log_iff_exp_lt hX0]; exact hX
  have hn := norm_pos_iff.2 hw0
  have hpi := Real.pi_pos
  have hlw : Real.log ‖w‖ < -2 * Real.pi * (Real.exp ρ⁻¹ - Real.exp 1 + 2) := by
    rw [Real.log_lt_iff_lt_exp hn]; exact hwρ
  have hXρ : Real.exp ρ⁻¹ < sdnl_X w := by
    unfold sdnl_X
    have : Real.log ‖w‖ / (2 * Real.pi) < -(Real.exp ρ⁻¹ - Real.exp 1 + 2) := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hlog : ρ⁻¹ < Real.log (sdnl_X w) := by
    rw [Real.lt_log_iff_exp_lt hX0]; exact hXρ
  rw [p1ck_norm_cinv hw0 hw, inv_lt_comm₀ (by linarith) hρ]
  exact hlog

/-! ## 2. Every `κ` near `1` is `κ_s(c(a₂))` with `a₂` small -/

/-- `|κ_s(κ)| < (5/4)|κ - 1|` for `|κ - 1| < 1/5`. -/
lemma p1ck_norm_kap_le {κ : ℂ} (hκ : ‖κ - 1‖ < 1 / 5) : ‖p1cmKap κ‖ ≤ 5 / 4 * ‖κ - 1‖ := by
  have hd := p1cm_norm_one_add_I_mul_ge' hκ
  rw [p1cmKap, norm_div, div_le_iff₀ (by linarith), ← norm_neg, neg_sub]
  nlinarith [norm_nonneg (κ - 1)]

/-- The radius `ρ₀(ρ) = min(1/5, (4/5) min(η, |c(ρ)|))`. -/
def p1ckRho0 (ρ : ℝ) : ℝ := min (1 / 5) (4 / 5 * min sdnl_η (p1ckR ρ))

lemma p1ckRho0_pos (ρ : ℝ) : 0 < p1ckRho0 ρ :=
  lt_min (by norm_num) (mul_pos (by norm_num) (lt_min p1pm_η_pos (p1ckR_pos ρ)))

lemma p1ckRho0_le (ρ : ℝ) : p1ckRho0 ρ ≤ 1 / 5 := min_le_left _ _

/-- **The inverse** `κ ↦ a₂ = c⁻¹(κ_s(κ))`. -/
def p1ckInv (κ : ℂ) : ℂ := sdnl_cinv (p1cmKap κ)

/-- For `0 < |κ - 1| < ρ₀(ρ)`: `c = κ_s(κ)` has `0 < |c| < min(η, |c(ρ)|)`. -/
lemma p1ck_kap_small {ρ : ℝ} {κ : ℂ} (hκ1 : κ ≠ 1) (hκ : ‖κ - 1‖ < p1ckRho0 ρ) :
    p1cmKap κ ≠ 0 ∧ ‖p1cmKap κ‖ < sdnl_η ∧ ‖p1cmKap κ‖ < p1ckR ρ ∧
      1 + Complex.I * κ ≠ 0 ∧ p1cmKap (p1cmKap κ) = κ := by
  have h5 : ‖κ - 1‖ < 1 / 5 := lt_of_lt_of_le hκ (p1ckRho0_le ρ)
  obtain ⟨hc, -, hkk⟩ := p1cm_kap_inv h5 hκ1
  have hle := p1ck_norm_kap_le h5
  have h2 : ‖κ - 1‖ < 4 / 5 * min sdnl_η (p1ckR ρ) := lt_of_lt_of_le hκ (min_le_right _ _)
  have h3 : ‖p1cmKap κ‖ < min sdnl_η (p1ckR ρ) := by nlinarith
  have hd := p1cm_norm_one_add_I_mul_ge' h5
  have hd0 : 1 + Complex.I * κ ≠ 0 := by
    intro h; rw [h, norm_zero] at hd; linarith
  exact ⟨hc.ne0, lt_of_lt_of_le h3 (min_le_left _ _), lt_of_lt_of_le h3 (min_le_right _ _),
    hd0, hkk⟩

/-- **For `0 < |κ - 1| < ρ₀(ρ)`, `a₂ = c⁻¹(κ_s(κ))` has `0 < |a₂| < min(ρ, 1/2)` and
`κ_s(c(a₂)) = κ`.** -/
theorem p1ckInv_spec {ρ : ℝ} (hρ : 0 < ρ) {κ : ℂ} (hκ1 : κ ≠ 1) (hκ : ‖κ - 1‖ < p1ckRho0 ρ) :
    p1ckInv κ ≠ 0 ∧ ‖p1ckInv κ‖ < ρ ∧ ‖p1ckInv κ‖ < 1 / 2 ∧ p1cmKapA (p1ckInv κ) = κ := by
  obtain ⟨hc0, hcη, hcρ, -, hkk⟩ := p1ck_kap_small hκ1 hκ
  obtain ⟨ha0, ha2, hca⟩ := sdnl_cinv_spec hc0 hcη
  refine ⟨ha0, p1ck_norm_cinv_lt hρ hc0 hcη hcρ, ha2, ?_⟩
  change p1cmKap (nodeSa_c (sdnl_cinv (p1cmKap κ))) = κ
  rw [hca, hkk]

/-- **Every `κ` with `0 < |κ - 1| < ρ₀` is `κ_s(c(a₂))` with `0 < |a₂| < min(ρ, 1/2)`.** -/
theorem p1ck_exists {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ρ₀ > 0, ρ₀ ≤ 1 / 5 ∧ ∀ κ : ℂ, κ ≠ 1 → ‖κ - 1‖ < ρ₀ →
      ∃ a₂ : ℂ, a₂ ≠ 0 ∧ ‖a₂‖ < ρ ∧ ‖a₂‖ < 1 / 2 ∧ p1cmKapA a₂ = κ :=
  ⟨p1ckRho0 ρ, p1ckRho0_pos ρ, p1ckRho0_le ρ, fun _ hκ1 hκ =>
    ⟨_, p1ckInv_spec hρ hκ1 hκ⟩⟩

/-! ## 3. The corner chart -/

/-- **The domains at `D₁₂₃` near the boundary point `κ = 1` are corner domains of type `01`
with gluing parameter in the corner chart**: for the corner chart `C` there is `ρ₀ > 0` such
that for `0 < |κ - 1| < ρ₀` and every `λ` with `κ ∈ Λ_λ` there is `a₂ ≠ 0` with
`|a₂| < p1cuRho C`, `κ = κ_s(c(a₂))`, and `p1CDom01 a₂ ≅ p1TripDom0 λ κ` (relabelled by
`(2 3)`). -/
theorem p1cm_iso01_of_kapA (C : NTChart chain3 ntCentre3) :
    ∃ ρ₀ > 0, ρ₀ ≤ 1 / 5 ∧ ∀ {l κ : ℂ}, κ ≠ 1 → ‖κ - 1‖ < ρ₀ → ∀ hl : P1TripLam l κ,
      ∃ (a₂ : ℂ) (h0 : a₂ ≠ 0) (hρ : ‖a₂‖ < p1cuRho C), p1cmKapA a₂ = κ ∧
        Nonempty (((p1CDom01 a₂ h0 (lt_of_lt_of_le hρ (p1cuRho_le_half C))).relabelMarked
          p1cmPerm).Iso (p1TripDom0 l κ hl)) := by
  refine ⟨p1ckRho0 (p1cuRho C), p1ckRho0_pos _, p1ckRho0_le _, fun {l κ} hκ1 hκ hl => ?_⟩
  obtain ⟨a₂, h0, hρ, -, hk⟩ : ∃ a₂ : ℂ, a₂ ≠ 0 ∧ ‖a₂‖ < p1cuRho C ∧ ‖a₂‖ < 1 / 2 ∧
      p1cmKapA a₂ = κ := ⟨_, p1ckInv_spec (p1cuRho_pos C) hκ1 hκ⟩
  subst hk
  exact ⟨a₂, h0, hρ, rfl, ⟨p1cmIso01 h0 _ hl⟩⟩

/-! ## 4. A local diffeomorphism off `0` -/

lemma p1ck_contDiffAt_kap {κ : ℂ} (hd : 1 + Complex.I * κ ≠ 0) :
    ContDiffAt ℝ ∞ p1cmKap κ := by
  have h : ContDiffAt ℂ ∞ (fun z : ℂ => (1 - z) / (1 + Complex.I * z)) κ :=
    (contDiffAt_const.sub contDiffAt_id).div
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) hd
  exact h.restrict_scalars ℝ

/-- **`a₂ ↦ κ_s(c(a₂))` is C^∞ on `0 < |a₂| < 1/2`.** -/
theorem p1ck_contDiffOn_kapA :
    ContDiffOn ℝ ∞ p1cmKapA {a : ℂ | a ≠ 0 ∧ ‖a‖ < 1 / 2} := by
  intro a ⟨ha0, ha⟩
  have hc1 : ‖nodeSa_c a‖ < 1 := by linarith [p1cm_c_lt20 ha0 ha]
  exact (ContDiffAt.comp (g := p1cmKap) a
    (p1ck_contDiffAt_kap (p1cm_one_add_I_mul_ne hc1)) (sdnl_contDiffAt_c ha0)).contDiffWithinAt

/-- **`κ ↦ c⁻¹(κ_s(κ))` is C^∞ on `0 < |κ - 1| < ρ₀(ρ)`.** -/
theorem p1ck_contDiffOn_inv (ρ : ℝ) :
    ContDiffOn ℝ ∞ p1ckInv {κ : ℂ | κ ≠ 1 ∧ ‖κ - 1‖ < p1ckRho0 ρ} := by
  intro κ ⟨hκ1, hκ⟩
  obtain ⟨hc0, hcη, -, hd0, -⟩ := p1ck_kap_small hκ1 hκ
  exact (ContDiffAt.comp (g := sdnl_cinv) κ (sdnl_contDiffAt_cinv hc0 hcη)
    (p1ck_contDiffAt_kap hd0)).contDiffWithinAt

/-- `c⁻¹(κ_s(κ_s(c(a₂)))) = a₂` for `0 < |a₂| < 1/2`. -/
theorem p1ckInv_kapA {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : p1ckInv (p1cmKapA a) = a := by
  have hc1 : ‖nodeSa_c a‖ < 1 := by linarith [p1cm_c_lt20 ha0 ha]
  change sdnl_cinv (p1cmKap (p1cmKap (nodeSa_c a))) = a
  rw [p1cmKap_kap (p1cm_one_add_I_mul_ne hc1), p1pm_cinv_c ha0]

/-- **Off `0`, `a₂ ↦ κ_s(c(a₂))` is a local diffeomorphism onto a punctured disc around
`κ = 1`**: both `p1cmKapA` (on `0 < |a₂| < 1/2`) and `p1ckInv` (on `0 < |κ - 1| < ρ₀(ρ)`) are
C^∞, `p1ckInv` maps the punctured disc into `0 < |a₂| < min(ρ, 1/2)`, it is a right inverse of
`p1cmKapA` there, and a left inverse on `0 < |a₂| < 1/2`.  So `p1cmKapA` restricts to a C^∞
diffeomorphism from `{0 < |a₂| < 1/2, 0 < |κ_s(c(a₂)) - 1| < ρ₀}` onto the punctured disc. -/
theorem p1ck_localDiffeo {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiffOn ℝ ∞ p1cmKapA {a : ℂ | a ≠ 0 ∧ ‖a‖ < 1 / 2} ∧
    ContDiffOn ℝ ∞ p1ckInv {κ : ℂ | κ ≠ 1 ∧ ‖κ - 1‖ < p1ckRho0 ρ} ∧
    MapsTo p1ckInv {κ : ℂ | κ ≠ 1 ∧ ‖κ - 1‖ < p1ckRho0 ρ}
      {a : ℂ | a ≠ 0 ∧ ‖a‖ < 1 / 2 ∧ ‖a‖ < ρ} ∧
    MapsTo p1cmKapA {a : ℂ | a ≠ 0 ∧ ‖a‖ < 1 / 2} {κ : ℂ | κ ≠ 1 ∧ ‖κ - 1‖ < 1 / 5} ∧
    (∀ κ ∈ {κ : ℂ | κ ≠ 1 ∧ ‖κ - 1‖ < p1ckRho0 ρ}, p1cmKapA (p1ckInv κ) = κ) ∧
    (∀ a ∈ {a : ℂ | a ≠ 0 ∧ ‖a‖ < 1 / 2}, p1ckInv (p1cmKapA a) = a) :=
  ⟨p1ck_contDiffOn_kapA, p1ck_contDiffOn_inv ρ,
    fun _ ⟨hκ1, hκ⟩ => have h := p1ckInv_spec hρ hκ1 hκ; ⟨h.1, h.2.2.1, h.2.1⟩,
    fun _ ⟨ha0, ha⟩ => p1cm_kapA_near ha0 ha,
    fun _ ⟨hκ1, hκ⟩ => (p1ckInv_spec hρ hκ1 hκ).2.2.2,
    fun _ ⟨ha0, ha⟩ => p1ckInv_kapA ha0 ha⟩

/-! ## 5. Witness -/

/-- **Witness**: for every `ρ > 0`, `κ = 1 + ρ₀(ρ)/2` lies in the punctured disc, and
`a₂ = c⁻¹(κ_s(κ))` is a nonzero gluing parameter with `|a₂| < min(ρ, 1/2)` and
`κ_s(c(a₂)) = κ`. -/
theorem p1ck_witness {ρ : ℝ} (hρ : 0 < ρ) :
    let κ : ℂ := 1 + ((p1ckRho0 ρ / 2 : ℝ) : ℂ)
    κ ≠ 1 ∧ ‖κ - 1‖ < p1ckRho0 ρ ∧ p1ckInv κ ≠ 0 ∧ ‖p1ckInv κ‖ < ρ ∧
      ‖p1ckInv κ‖ < 1 / 2 ∧ p1cmKapA (p1ckInv κ) = κ := by
  intro κ
  have hpos := p1ckRho0_pos ρ
  have hκ1 : κ ≠ 1 := by
    intro h
    have : ((p1ckRho0 ρ / 2 : ℝ) : ℂ) = 0 := by linear_combination h
    exact (by positivity : (0 : ℝ) < p1ckRho0 ρ / 2).ne' (Complex.ofReal_eq_zero.1 this)
  have hκ : ‖κ - 1‖ < p1ckRho0 ρ := by
    change ‖1 + ((p1ckRho0 ρ / 2 : ℝ) : ℂ) - 1‖ < p1ckRho0 ρ
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  exact ⟨hκ1, hκ, p1ckInv_spec hρ hκ1 hκ⟩

end GWMemoir
