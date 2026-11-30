import GWMemoir.NodeBelAcs
import GWMemoir.NodeKS

/-!
# The frozen structures of `NodeKS` as Beltrami structures

The freezing maps ψ_κ = z + (κ − κ₀)β of `GWMemoir.NodeKS` have Dψ_κ v = a v + b v̄ with
a = ∂ψ_κ and b = ∂̄ψ_κ (`nodeBel_delL_psiKS`, `nodeBel_dbarL_psiKS`), and the frozen structure
is j*(κ) = ψ_κ^* i (`nodeKS_psi_holo`).

* `nodeBel_muK_of_hol`: if L is injective, L ∘ k = iL and ∂L ≠ 0, then k² = −1, k(1) ≠ −i and
  μ_k = ∂̄L/∂L.
* **`nodeBel_jstar_beltrami`**: where |b| < |a|, j*(κ) = k_μ with μ = b/a, its Beltrami
  coefficient is b/a, and ψ_κ solves ∂̄ψ_κ = μ_{j*(κ)} ∂ψ_κ. So the chart family of `NodeKS`
  and the Beltrami description of `NodeBelAcs` agree.
* `nodeBel_jstar_beltrami_witness`: at every z, |b| < |a| for all κ near κ₀.
-/

set_option linter.unusedSectionVars false

open Complex Function Metric
open scoped ContDiff

noncomputable section

namespace GWMemoir

/-- If L is injective, L ∘ k = iL and ∂L ≠ 0, then k is a complex structure with k(1) ≠ −i and
μ_k = ∂̄L/∂L. -/
lemma nodeBel_muK_of_hol {L k : ℂ →L[ℝ] ℂ} (hL : ∀ v, L v = 0 → v = 0)
    (hh : ∀ v, L (k v) = I * L v) (hd : nodeBel_delL L ≠ 0) :
    (∀ v, k (k v) = -v) ∧ k 1 ≠ -I ∧ nodeBel_muK k = nodeBel_dbarL L / nodeBel_delL L := by
  have hk : ∀ v, k (k v) = -v := fun v => by
    have e : L (k (k v) - -v) = 0 := by
      rw [map_sub, hh, hh, map_neg]; linear_combination (L v) * I_sq
    exact sub_eq_zero.1 (hL _ e)
  have hp : k 1 ≠ -I := fun e => by
    apply hd
    have h1 := hh 1
    rw [e, map_neg] at h1
    rw [nodeBel_delL]
    linear_combination ((1 / 2 : ℂ) * I) * h1 + (1 / 2 : ℂ) * L 1 * I_sq
  refine ⟨hk, hp, ?_⟩
  have h := (nodeBel_hol_iff hk hp L).1 hh
  rw [h, mul_div_cancel_right₀ _ hd]

variable {κ₀ : ℂ} (h0 : κ₀ ≠ 0) (h1 : κ₀ ≠ 1)

lemma nodeBel_delL_psiKS (κ z : ℂ) :
    nodeBel_delL (fderiv ℝ (nodeKS_psi h0 h1 κ) z) = nodeKS_a h0 h1 κ z := by
  rw [nodeBel_delL, nodeKS_psi_fderiv, nodeKS_psi_fderiv]
  simp only [map_one, Complex.conj_I]
  linear_combination (-(1 / 2 : ℂ) * (nodeKS_a h0 h1 κ z - nodeKS_b h0 h1 κ z)) * I_sq

lemma nodeBel_dbarL_psiKS (κ z : ℂ) :
    nodeBel_dbarL (fderiv ℝ (nodeKS_psi h0 h1 κ) z) = nodeKS_b h0 h1 κ z := by
  rw [nodeBel_dbarL, nodeKS_psi_fderiv, nodeKS_psi_fderiv]
  simp only [map_one, Complex.conj_I]
  linear_combination ((1 / 2 : ℂ) * (nodeKS_a h0 h1 κ z - nodeKS_b h0 h1 κ z)) * I_sq

lemma nodeBel_D_eq (κ z : ℂ) :
    nodeKS_D h0 h1 κ z =
      ((‖nodeKS_a h0 h1 κ z‖ ^ 2 - ‖nodeKS_b h0 h1 κ z‖ ^ 2 : ℝ) : ℂ) := by
  rw [nodeKS_D, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]
  push_cast; ring

/-- **The frozen structures of `NodeKS` are Beltrami structures.** Where |∂̄ψ_κ| < |∂ψ_κ|, the
frozen structure j*(κ) = ψ_κ^* i at z is k_μ for μ = ∂̄ψ_κ/∂ψ_κ = b/a, its Beltrami
coefficient is b/a, and ψ_κ solves ∂̄ψ_κ = μ_{j*(κ)} ∂ψ_κ at z. -/
theorem nodeBel_jstar_beltrami {κ z : ℂ} (hab : ‖nodeKS_b h0 h1 κ z‖ < ‖nodeKS_a h0 h1 κ z‖) :
    nodeBel_muK (nodeKS_jstar h0 h1 κ z) = nodeKS_b h0 h1 κ z / nodeKS_a h0 h1 κ z ∧
      nodeKS_jstar h0 h1 κ z = nodeBel_kOf (nodeKS_b h0 h1 κ z / nodeKS_a h0 h1 κ z) ∧
      nodeBel_dbarF (nodeKS_psi h0 h1 κ) z =
        nodeBel_muK (nodeKS_jstar h0 h1 κ z) * nodeBel_delF (nodeKS_psi h0 h1 κ) z := by
  set a := nodeKS_a h0 h1 κ z
  set b := nodeKS_b h0 h1 κ z
  have ha : a ≠ 0 := fun e => by rw [e, norm_zero] at hab; linarith [norm_nonneg b]
  have hD : nodeKS_D h0 h1 κ z ≠ 0 := by
    rw [nodeBel_D_eq, Complex.ofReal_ne_zero]
    have := pow_lt_pow_left₀ hab (norm_nonneg _) two_ne_zero
    linarith
  set L := fderiv ℝ (nodeKS_psi h0 h1 κ) z
  have hinj : ∀ v, L v = 0 → v = 0 := fun v hv => by
    rw [nodeKS_psi_fderiv] at hv
    have e : a * v = -(b * (starRingEnd ℂ) v) := by linear_combination hv
    have hn := congrArg norm e
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_conj] at hn
    by_contra hv0
    have hp : 0 < ‖v‖ := norm_pos_iff.2 hv0
    nlinarith
  have hh : ∀ v, L (nodeKS_jstar h0 h1 κ z v) = I * L v := nodeKS_psi_holo h0 h1 κ z hD
  have hdL : nodeBel_delL L = a := nodeBel_delL_psiKS h0 h1 κ z
  have hbL : nodeBel_dbarL L = b := nodeBel_dbarL_psiKS h0 h1 κ z
  obtain ⟨hk, hp, hmu⟩ := nodeBel_muK_of_hol hinj hh (by rw [hdL]; exact ha)
  rw [hdL, hbL] at hmu
  have hlt : ‖b / a‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 ha)]; exact hab
  have him : 0 < (nodeKS_jstar h0 h1 κ z 1).im := by
    rw [← nodeBel_norm_muK_lt_iff hp, hmu]; exact hlt
  refine ⟨hmu, ?_, ?_⟩
  · rw [← hmu, nodeBel_kOf_muK hk him]
  · rw [hmu]
    change nodeBel_dbarL L = b / a * nodeBel_delL L
    rw [hdL, hbL, div_mul_cancel₀ _ ha]

/-- **Witness**: at every z the hypothesis of `nodeBel_jstar_beltrami` holds for all κ near κ₀,
κ ≠ κ₀ included. -/
lemma nodeBel_jstar_beltrami_witness (z : ℂ) :
    ∃ ε > 0, ∀ κ : ℂ, ‖κ - κ₀‖ < ε → ‖nodeKS_b h0 h1 κ z‖ < ‖nodeKS_a h0 h1 κ z‖ := by
  set A := ‖nodeKS_bz h0 h1 z‖ + ‖nodeKS_bzb h0 h1 z‖ + 1
  have hA : 0 < A := by positivity
  refine ⟨1 / (2 * A), by positivity, fun κ hκ => ?_⟩
  have hκA : ‖κ - κ₀‖ * A < 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hκ; linarith
  have hb : ‖nodeKS_b h0 h1 κ z‖ ≤ ‖κ - κ₀‖ * ‖nodeKS_bzb h0 h1 z‖ := by
    rw [nodeKS_b, norm_mul]
  have ha : 1 - ‖κ - κ₀‖ * ‖nodeKS_bz h0 h1 z‖ ≤ ‖nodeKS_a h0 h1 κ z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-((κ - κ₀) * nodeKS_bz h0 h1 z))
    rw [norm_one, norm_neg, norm_mul, sub_neg_eq_add] at this
    rw [nodeKS_a]; linarith
  have h1' : ‖κ - κ₀‖ * ‖nodeKS_bzb h0 h1 z‖ + ‖κ - κ₀‖ * ‖nodeKS_bz h0 h1 z‖ < 1 := by
    have : ‖κ - κ₀‖ * (‖nodeKS_bz h0 h1 z‖ + ‖nodeKS_bzb h0 h1 z‖) ≤ ‖κ - κ₀‖ * A :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    nlinarith
  linarith

end GWMemoir
