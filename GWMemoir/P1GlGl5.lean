import GWMemoir.P1GlGl4

/-!
# The fields `off*` of `P1G2TransIn` at the glued points, through smooth models at smooth centres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75): transitions between gluing charts at glued
points, for the family `P1GData2` (`GWMemoir.P1Glob2Data`) and the transition inputs
`P1G2TransIn` (`GWMemoir.P1Glob2Trans`), read through the smooth models of
`GWMemoir.P1GlGl4` (centre a smooth map `u : S² → S²`, sections `η ∈ H^{3,δ₀}(S², u*TS²)`,
objects `(sphere3, ex(u, η))`).

The Möbius models of `GWMemoir.P1GlGl3` represent only maps with distinct values at the marked
points (`p1g2_not_rep_of_ev_eq`); the models at smooth centres have no such restriction.

## The reduction

* `P1g2CRep D i q`: the object of `q` is represented in the model at some smooth centre;
* `P1g2CChartsOff D i` (per chart): at every point `q ∉ V_i` and every centre `C` at which `q` is
  represented, `Ψ_i` has a local chart at `q` into the model at `C` (`P1gcChartAt`).  This is
  Lemma 3.17 at the glued points: the reading `q' ↦ ex(u, ·)⁻¹(glued map of q' on S²)` of a gluing
  chart is a local sc-diffeomorphism.
* **`p1g2_locAt_of_crep`**: at an overlap point `q ∉ V_i` which is represented at a centre, the
  local form of `τ` holds given `P1g2CChartsOff` for `Ψ_i` and `Ψ_{i'}` (the partner `τ q` is
  represented at the same centre, `p1g2_tau_crep`, and lies off `V_{i'}`);
* **`p1g2_scLocOff_of_cCharts`**: `P1gScLocOff Ψ_i Ψ_{i'} V_i` from the per-chart conditions and
  the local form at the overlap points off `V_i` represented at no centre
  (`P1g2CNonRepPart`; these include the points whose domain has a node);
* **`p1g2_transIn_of_cCharts`**: `P1G2TransIn D` from `csmInv`, the per-chart conditions and the
  five parts `P1g2CNonRepPart`.

## The glued parts

With `P1g2CRepOn D i S` (every point of `S` off `V_i` is represented at some smooth centre):

* **`p1g2_NNGl_of_cCharts`**, `p1g2_offNN_of_cCharts` (the pair `N_{s,j}`, `N_{s,j'}`);
* **`p1g2_TTGl_of_cCharts`**, **`p1g2_TCGl_of_cCharts`**, `p1g2_offTT_of_cCharts`,
  `p1g2_offTC_of_cCharts`;
* `p1g2_cGlPart`: every pair and every set `S`.

## Witnesses

`p1g2_cChartsOff_sm` (every point of `Ψ_sm` lies in `V_sm`), `p1g2_cNonRepPart_self`,
`p1g2_cRepOn_empty`; `p1ggc_rep_id` (`GWMemoir.P1GlGl4`) for the representation.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

section Glob

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-! ## 1. The per-chart condition -/

/-- **The point `q` of `Ψ_i` is represented at some smooth centre.** -/
def P1g2CRep (i : P1GIdx nN nT nC) (q : (p1g2Psi D i).O) : Prop :=
  ∃ (C : P1ggCentre) (R : ℝ) (z : p1ggcO C.W R), p1ggcRep C R ((p1g2Psi D i).obj q).1 z

/-- **The per-chart condition**: at every point `q ∉ V_i` and every centre at which `q` is
represented, `Ψ_i` has a local chart at `q` into the model at that centre. -/
def P1g2CChartsOff (i : P1GIdx nN nT nC) : Prop :=
  ∀ q, q ∉ p1g2V D i → ∀ (C : P1ggCentre) (R : ℝ) (z : p1ggcO C.W R),
    p1ggcRep C R ((p1g2Psi D i).obj q).1 z → P1gcChartAt C (p1g2Psi D i) q

/-- **The part of a field at the points represented at no centre.** -/
def P1g2CNonRepPart (i i' : P1GIdx nN nT nC) : Prop :=
  ∀ q ∈ p1nstV (p1g2Psi D i) (p1g2Psi D i'), q ∉ p1g2V D i → ¬ P1g2CRep D i q →
    P1g2LocAt D i i' q

/-- **The partner of a point represented at `C` is represented at `C`.** -/
theorem p1g2_tau_crep {i i' : P1GIdx nN nT nC} {q : (p1g2Psi D i).O}
    (hq : q ∈ p1nstV (p1g2Psi D i) (p1g2Psi D i')) {C : P1ggCentre} {R : ℝ} {z : p1ggcO C.W R}
    (h : p1ggcRep C R ((p1g2Psi D i).obj q).1 z) :
    p1ggcRep C R ((p1g2Psi D i').obj (p1nstTau (p1g2Psi D i) (p1g2Psi D i') q)).1 z := by
  obtain ⟨f⟩ := p1nstTau_iso hq
  exact p1ggc_rep_of_iso f.symm h

/-! ## 2. The reduction -/

/-- **The local form at an overlap point off `V_i` represented at a smooth centre.** -/
theorem p1g2_locAt_of_crep {i i' : P1GIdx nN nT nC} (H : P1g2CChartsOff D i)
    (H' : P1g2CChartsOff D i') {q : (p1g2Psi D i).O}
    (hq : q ∈ p1nstV (p1g2Psi D i) (p1g2Psi D i')) (hV : q ∉ p1g2V D i) (hr : P1g2CRep D i q) :
    P1g2LocAt D i i' q := by
  obtain ⟨C, R, z, hz⟩ := hr
  exact p1ggc_locAt_of_charts hq (H q hV C R z hz)
    (H' _ (p1g2_tau_not_V D hq hV) C R z (p1g2_tau_crep D hq hz))

/-- **`P1gScLocOff Ψ_i Ψ_{i'} V_i` from the per-chart conditions and the part represented at no
centre.** -/
theorem p1g2_scLocOff_of_cCharts {i i' : P1GIdx nN nT nC} (H : P1g2CChartsOff D i)
    (H' : P1g2CChartsOff D i') (H0 : P1g2CNonRepPart D i i') :
    P1gScLocOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i) := fun q hq hV => by
  by_cases hr : P1g2CRep D i q
  · exact p1g2_locAt_of_crep D H H' hq hV hr
  · exact H0 q hq hV hr

/-- **`P1G2TransIn D` through the smooth models at smooth centres.** -/
theorem p1g2_transIn_of_cCharts
    (csmInv : ∀ s j, P1CSmInvLoc D.CC D.hC1 D.hL Neck.isCutoff_stdCutoff (D.hRC s j) (D.hDC s j)
      (p1cdTau s) (p1g2Sub D (.C s j)) D.rSm_pos D.rSm_le (p1g2Sub D .sm) (haut := p1g2_haut D))
    (H : ∀ i, P1g2CChartsOff D i)
    (hNN : ∀ s j j', j < j' → P1g2CNonRepPart D (.N s j) (.N s j'))
    (hNC : ∀ s j s' j', P1g2CNonRepPart D (.N s j) (.C s' j'))
    (hTT : ∀ j j', j < j' → P1g2CNonRepPart D (.T j) (.T j'))
    (hTC : ∀ j s j', P1g2CNonRepPart D (.T j) (.C s j'))
    (hCC : ∀ s j s' j', P1g2CLt s j s' j' → P1g2CNonRepPart D (.C s j) (.C s' j')) :
    P1G2TransIn D where
  csmInv := csmInv
  offNN s j j' h := p1g2_scLocOff_of_cCharts D (H _) (H _) (hNN s j j' h)
  offNC s j s' j' := p1g2_scLocOff_of_cCharts D (H _) (H _) (hNC s j s' j')
  offTT j j' h := p1g2_scLocOff_of_cCharts D (H _) (H _) (hTT j j' h)
  offTC j s j' := p1g2_scLocOff_of_cCharts D (H _) (H _) (hTC j s j')
  offCC s j s' j' h := p1g2_scLocOff_of_cCharts D (H _) (H _) (hCC s j s' j' h)

/-! ## 3. The glued parts -/

/-- **Every point of `S` off `V_i` is represented at some smooth centre.** -/
def P1g2CRepOn (i : P1GIdx nN nT nC) (S : Set (p1g2Psi D i).O) : Prop :=
  ∀ q ∈ S, q ∉ p1g2V D i → P1g2CRep D i q

/-- **The local form at the overlap points of `S` off `V_i`.** -/
theorem p1g2_cGlPart {i i' : P1GIdx nN nT nC} {S : Set (p1g2Psi D i).O}
    (hS : P1g2CRepOn D i S) (H : P1g2CChartsOff D i) (H' : P1g2CChartsOff D i') :
    ∀ q ∈ p1nstV (p1g2Psi D i) (p1g2Psi D i'), q ∈ S → q ∉ p1g2V D i → P1g2LocAt D i i' q :=
  fun _ hq hS' hV => p1g2_locAt_of_crep D H H' hq hV (hS _ hS' hV)

/-- **The glued part of `offNN` (N–N)** from the representation of the glued points of `N_{s,j}`
at smooth centres and the per-chart conditions of `N_{s,j}`, `N_{s,j'}`. -/
theorem p1g2_NNGl_of_cCharts {s : Fin 3} {j j' : Fin nN}
    (hS : P1g2CRepOn D (.N s j) {q | p1g2NA D s j q ≠ 0})
    (H : P1g2CChartsOff D (.N s j)) (H' : P1g2CChartsOff D (.N s j')) :
    P1g2NNGl D s j j' := fun q hq ha hV => p1g2_cGlPart D hS H H' q hq ha hV

/-- **`offNN` from its part over `a = 0` and the smooth models at smooth centres.** -/
theorem p1g2_offNN_of_cCharts {s : Fin 3} {j j' : Fin nN} (H0 : P1g2NNZero D s j j')
    (hS : P1g2CRepOn D (.N s j) {q | p1g2NA D s j q ≠ 0})
    (H : P1g2CChartsOff D (.N s j)) (H' : P1g2CChartsOff D (.N s j')) :
    P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) (p1g2V D (.N s j)) :=
  (p1g2_offNN_iff D s j j').2 ⟨H0, p1g2_NNGl_of_cCharts D hS H H'⟩

/-- **The glued part of `offTT`.** -/
theorem p1g2_TTGl_of_cCharts {j j' : Fin nT}
    (hS : P1g2CRepOn D (.T j) {q | p1g2A D j q ≠ 0})
    (H : P1g2CChartsOff D (.T j)) (H' : P1g2CChartsOff D (.T j')) :
    P1g2TTGl D j j' := fun q hq ha hV => p1g2_cGlPart D hS H H' q hq ha hV

/-- **The glued part of `offTC`.** -/
theorem p1g2_TCGl_of_cCharts {j : Fin nT} {s : Fin 3} {j' : Fin nC}
    (hS : P1g2CRepOn D (.T j) {q | p1g2A D j q ≠ 0})
    (H : P1g2CChartsOff D (.T j)) (H' : P1g2CChartsOff D (.C s j')) :
    P1g2TCGl D j s j' := fun q hq ha hV => p1g2_cGlPart D hS H H' q hq ha hV

/-- **`offTT` from its part over `a = 0` and the smooth models at smooth centres.** -/
theorem p1g2_offTT_of_cCharts {j j' : Fin nT} (H0 : P1g2TTZero D j j')
    (hS : P1g2CRepOn D (.T j) {q | p1g2A D j q ≠ 0})
    (H : P1g2CChartsOff D (.T j)) (H' : P1g2CChartsOff D (.T j')) :
    P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) (p1g2V D (.T j)) :=
  (p1g2_offTT_iff D j j').2 ⟨H0, p1g2_TTGl_of_cCharts D hS H H'⟩

/-- **`offTC` from its part over `a = 0` and the smooth models at smooth centres.** -/
theorem p1g2_offTC_of_cCharts {j : Fin nT} {s : Fin 3} {j' : Fin nC} (H0 : P1g2TCZero D j s j')
    (hS : P1g2CRepOn D (.T j) {q | p1g2A D j q ≠ 0})
    (H : P1g2CChartsOff D (.T j)) (H' : P1g2CChartsOff D (.C s j')) :
    P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) (p1g2V D (.T j)) :=
  (p1g2_offTC_iff D j s j').2 ⟨H0, p1g2_TCGl_of_cCharts D hS H H'⟩

/-! ## 4. Witnesses -/

/-- **Every point of `Ψ_sm` lies in `V_sm`.** -/
lemma p1g2_mem_V_sm (z : (p1g2Psi D .sm).O) : z ∈ p1g2V D .sm := ⟨z, ⟨StableMap.Iso.refl _⟩⟩

/-- **The per-chart condition for `Ψ_sm`.** -/
theorem p1g2_cChartsOff_sm : P1g2CChartsOff D .sm := fun z hz => absurd (p1g2_mem_V_sm D z) hz

/-- **Witness for `P1g2CNonRepPart`**: a chart with itself. -/
theorem p1g2_cNonRepPart_self (i : P1GIdx nN nT nC) : P1g2CNonRepPart D i i :=
  fun q hq hV _ => p1g_scLocOff_self (p1g2V D i) q hq hV

/-- **Witness for `P1g2CRepOn`**: the empty set. -/
theorem p1g2_cRepOn_empty (i : P1GIdx nN nT nC) : P1g2CRepOn D i ∅ := fun _ h => absurd h id

end Glob

end GWMemoir
