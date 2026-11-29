import GWMemoir.NcAnyLocBase

/-!
# A sup bound for the sections of `sphere3`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66): the norm of
`H^{3,δ₀}_c(S², u*TQ)` controls the values of the sections.  On `sphere3`, `Q = E`, with the
atlas at `0`: if the blocks `v` represent a continuous section `η`, then
`‖η(y)‖ ≤ K ‖v‖` for every `y` (`exists_sup_bound`).  Every point of the sphere lies in the core
of a disc chart (`SectionAtlas.cover`, there are no necks), where the disc representative is the
coordinate of `η`; the Sobolev embedding `H^{3,δ} → C⁰` on the cylinder (`abs_le_of_ae_eq_three`)
bounds it by `3` times the norm of the block.

So a ball of the section space is mapped into sections with values of norm `< ε`
(`norm_lt_of_mem_ball`), and the smooth points of the ball are the blocks of smooth sections with
values of norm `< ε` (`smooth_mem_ball`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- A vector is bounded by its coordinates. -/
lemma ncLoc_norm_le_crd (x : E) :
    ‖x‖ ≤ ∑ k, |crd k x| * ‖Module.finBasis ℝ E k‖ := by
  conv_lhs => rw [← (Module.finBasis ℝ E).sum_repr x]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [norm_smul, Real.norm_eq_abs]
  rfl

/-- The constant of the sup bound. -/
def ncLocK (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ℝ :=
  3 * ∑ k, ‖Module.finBasis ℝ E k‖

lemma ncLocK_nonneg : 0 ≤ ncLocK E :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- **The sup bound**: if `v` represents a continuous section `η` of `sphere3` (atlas at `0`),
then `‖η(y)‖ ≤ K ‖v‖` for every `y`. -/
theorem exists_sup_bound {η : Section E sphere3}
    (hc : IsContSection (fun _ : sphere3.S => (0 : E)) η) {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep η v) (y : sphere3.S) : ‖η y‖ ≤ ncLocK E * ‖v‖ := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  · have hk : ∀ k, |crd k (η (sphere3.discPt (A.center i) (A.ε i) p))| ≤ 3 * ‖v‖ := by
      intro k
      have h1 := abs_le_of_ae_eq_three (discBlock v i k) isOpen_discD discD_sub
        (continuousOn_discRep A continuous_const hc i k) (hr.1 i k) p (mem_discD_of_core hp)
      have e : discRep A i k η p = crd k (η (sphere3.discPt (A.center i) (A.ε i) p)) := by
        simp only [discRep, discCut_eq_one hp, one_mul,
          tangentCoordChange_self (mem_extChartAt_source (0 : E))]
      rw [e] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact (norm_le_pi_norm (v.1) (i, k)).trans (norm_fst_le v)
    refine (ncLoc_norm_le_crd _).trans ?_
    rw [ncLocK, mul_comm 3, mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_comm (‖Module.finBasis ℝ E k‖)]
    exact mul_le_mul_of_nonneg_right ((hk k).trans (le_of_eq (by ring))) (norm_nonneg _)
  · exact isEmptyElim j

/-- **Sections in a ball are small**: with `r = ε / (K + 1)`, if `‖x‖ < r` and `x` represents a
continuous `η`, then `‖η(y)‖ < ε` for every `y`. -/
theorem norm_lt_of_mem_ball {ε : ℝ} {x : (secSc A δ h0 hmono) 0}
    (hx : ‖x‖ < ε / (ncLocK E + 1)) {η : Section E sphere3}
    (hc : IsContSection (fun _ : sphere3.S => (0 : E)) η) (hr : IsRep η x.1) (y : sphere3.S) :
    ‖η y‖ < ε := by
  have hK := ncLocK_nonneg (E := E)
  have h1 := exists_sup_bound hc hr y
  have h2 : ‖x.1‖ = ‖x‖ := rfl
  have h3 : ncLocK E * ‖x‖ < ε := by
    have hK1 : 0 < ncLocK E + 1 := by linarith
    rw [lt_div_iff₀ hK1] at hx
    nlinarith [norm_nonneg x]
  rw [h2] at h1
  exact h1.trans_lt h3

/-- **The smooth points of the ball are small smooth sections.** -/
theorem smooth_mem_ball {ε : ℝ} (η : Section E sphere3)
    (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η)
    (hx : ncJ_pt (A := A) δ h0 hmono hη ∈ Metric.ball 0 (ε / (ncLocK E + 1))) (y : sphere3.S) :
    ‖η y‖ < ε := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  exact norm_lt_of_mem_ball hx (ncJ_isContSection hη.continuous)
    (isRep_smoothBlocks A δ h0 hmono hη) y

end GWMemoir
