import GWMemoir.P1NSmTo13

/-!
# The ghost-bubble chart and the smooth chart: the sup bound for the inputs

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (p. 72), for the
chart map `N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

The inputs of the section part (`GWMemoir.P1NSmTo9`) are blocks of the constant atlases
`p1nsCst E' As` of `S²`.  A continuous section represented by such blocks is bounded by their
norm (**`p1ns_cst_sup`**), and two of them are uniformly close when the blocks are close
(**`p1ns_cst_sup_sub`**).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {As : SectionAtlas (E := E2) sphere3 ncMU} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- A continuous map is a continuous section along the constant map `0`. -/
lemma p1ns_isContSection_cst {w : Section E' sphere3} (hw : Continuous w) :
    IsContSection (fun _ : sphere3.S => (0 : E')) w := fun x =>
  hw.continuousAt.congr (Eventually.of_forall fun y => by
    change w y = tangentCoordChange 𝓘(ℝ, E') (0 : E') (0 : E') (0 : E') (w y)
    rw [tangentCoordChange_self (mem_extChartAt_source _)])

/-- **The sup bound for the constant atlas**: `‖w(y)‖ ≤ K ‖v‖` for a continuous `w` represented
by `v`. -/
theorem p1ns_cst_sup {w : Section E' sphere3} (hw : Continuous w)
    {v : (blocks (p1nsCst E' As) δ h0 hmono) 0} (hr : IsRep (A := p1nsCst E' As) w v) (y : S2) :
    ‖w y‖ ≤ ncLocK E' * ‖v‖ := by
  rcases (p1nsCst E' As).cover y with ⟨j, q, hq, hyq⟩ | ⟨j, -⟩
  swap
  · exact (isEmpty_neck_of_nodes_empty rfl (p1nsCst E' As)).elim j
  have hqD : q ∈ discD := mem_discD_of_core hq
  have hk : ∀ k, |crd k (w y)| ≤ 3 * ‖v‖ := by
    intro k
    have h1 := abs_le_of_ae_eq_three (discBlock v j k) isOpen_discD discD_sub
      (continuousOn_discRep (p1nsCst E' As) continuous_const (p1ns_isContSection_cst hw) j k)
      (hr.1 j k) q hqD
    rw [p1ns_discRep_cst3, discCut_eq_one hq, one_mul] at h1
    have hyq' : sphere3.discPt (As.center j) (As.ε j) q = y := hyq.symm
    rw [hyq'] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (norm_le_pi_norm (v.1) (j, k)).trans (norm_fst_le v)
  refine (ncLoc_norm_le_crd _).trans ?_
  rw [ncLocK, mul_comm 3, mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_comm (‖Module.finBasis ℝ E' k‖)]
  exact mul_le_mul_of_nonneg_right ((hk k).trans (le_of_eq (by ring))) (norm_nonneg _)

/-- **Uniform closeness**: `‖w(y) - w'(y)‖ ≤ K ‖v - v'‖`. -/
theorem p1ns_cst_sup_sub {w w' : Section E' sphere3} (hw : Continuous w) (hw' : Continuous w')
    {v v' : (blocks (p1nsCst E' As) δ h0 hmono) 0} (hr : IsRep (A := p1nsCst E' As) w v)
    (hr' : IsRep (A := p1nsCst E' As) w' v') (y : S2) :
    ‖w y - w' y‖ ≤ ncLocK E' * ‖v - v'‖ := by
  have hrs : IsRep (A := p1nsCst E' As) (w + (-1 : ℝ) • w') (v + (-1 : ℝ) • v') :=
    hr.add (hr'.smul (-1))
  have hc : Continuous (w + (-1 : ℝ) • w') := hw.add (hw'.const_smul _)
  have h := p1ns_cst_sup hc hrs y
  have e1 : (w + (-1 : ℝ) • w') y = w y - w' y := by
    change w y + (-1 : ℝ) • w' y = _
    rw [neg_one_smul, sub_eq_add_neg]
  have e2 : v + (-1 : ℝ) • v' = v - v' := by rw [neg_one_smul, sub_eq_add_neg]
  rw [e1, e2] at h
  exact h

end GWMemoir
