import GWMemoir.P1GlGl12

/-!
# The fields `off*` of `P1G2TransIn` from one smooth centre per glued point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for the family `P1GData2` and the transition inputs `P1G2TransIn`
(`GWMemoir.P1Glob2Trans`).

With the change of centre of `GWMemoir.P1GlGl12`, the per-chart condition `P1g2CChartsOff`
(local charts into the model at every centre at which a point is represented) follows from
`P1g10CChartsOne` (a local chart into the model at one centre).  The glued points are
represented at smooth centres (`p1g8_cRepOn_N`, `p1g8_cRepOn_T`, `p1g8_cRepOn_C`), so each field
`off*` splits into its nodal part and the per-chart conditions.

* `P1g10NCZero`, `P1g10CCZero`: the nodal parts of `offNC` (`a = 0` on `N_{s,j}`) and `offCC`
  (`a₁ = 0` or `a₂ = 0` on `C_{s,j}`); with `P1g2NNZero`, `P1g2TTZero`, `P1g2TCZero` for the
  others;
* **`p1g10_offNN`**, **`p1g10_offNC`**, **`p1g10_offTT`**, **`p1g10_offTC`**, **`p1g10_offCC`**:
  the fields from their nodal parts and `P1g10CChartsOne` for the two charts;
* **`p1g10_transIn`**: `P1G2TransIn D` from `csmInv`, `P1g10CChartsOne` for every chart and the
  five nodal parts.

## Witnesses

`p1g10_cChartsOne_sm` (`GWMemoir.P1GlGl12`); `p1g10_NCZero_of_nodal`: the nodal part of `offNC`
holds when the overlap has no point over `a = 0` off `V`.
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

/-- The two gluing parameters of a point of the corner chart `C_{s,j}` are nonzero. -/
abbrev P1g10CGl (s : Fin 3) (j : Fin nC) (q : (p1g2Psi D (.C s j)).O) : Prop :=
  (p1cuPt q.down).1.1.1 ≠ 0 ∧ (p1cuPt q.down).1.1.2 ≠ 0

/-- **The nodal part of `offNC`**: the local form at the overlap points over `a = 0` off `V`. -/
def P1g10NCZero (s : Fin 3) (j : Fin nN) (s' : Fin 3) (j' : Fin nC) : Prop :=
  ∀ q ∈ p1nstV (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')), q ∉ p1g2V D (.N s j) →
    p1g2NA D s j q = 0 → P1g2LocAt D (.N s j) (.C s' j') q

/-- **The nodal part of `offCC`**: the local form at the overlap points with `a₁ = 0` or
`a₂ = 0` off `V`. -/
def P1g10CCZero (s : Fin 3) (j : Fin nC) (s' : Fin 3) (j' : Fin nC) : Prop :=
  ∀ q ∈ p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')), q ∉ p1g2V D (.C s j) →
    ¬ P1g10CGl D s j q → P1g2LocAt D (.C s j) (.C s' j') q

/-- **A field `off*` from a nodal part and the per-chart conditions**, for a set `S` of points
represented at smooth centres. -/
theorem p1g10_off_of_split {i i' : P1GIdx nN nT nC} {S : Set (p1g2Psi D i).O}
    (hS : P1g2CRepOn D i S)
    (H0 : ∀ q ∈ p1nstV (p1g2Psi D i) (p1g2Psi D i'), q ∉ p1g2V D i → q ∉ S → P1g2LocAt D i i' q)
    (H : P1g10CChartsOne D i) (H' : P1g10CChartsOne D i') :
    P1gScLocOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i) := fun q hq hV => by
  by_cases hqS : q ∈ S
  · exact p1g2_cGlPart D hS (p1g10_cChartsOff_of_one D H) (p1g10_cChartsOff_of_one D H') q hq
      hqS hV
  · exact H0 q hq hV hqS

/-- **`offNN` from its nodal part and one centre per glued point.** -/
theorem p1g10_offNN {s : Fin 3} {j j' : Fin nN} (H0 : P1g2NNZero D s j j')
    (H : P1g10CChartsOne D (.N s j)) (H' : P1g10CChartsOne D (.N s j')) :
    P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) (p1g2V D (.N s j)) :=
  p1g8_offNN D H0 (p1g10_cChartsOff_of_one D H) (p1g10_cChartsOff_of_one D H')

/-- **`offNC` from its nodal part and one centre per glued point.** -/
theorem p1g10_offNC {s : Fin 3} {j : Fin nN} {s' : Fin 3} {j' : Fin nC}
    (H0 : P1g10NCZero D s j s' j') (H : P1g10CChartsOne D (.N s j))
    (H' : P1g10CChartsOne D (.C s' j')) :
    P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')) (p1g2V D (.N s j)) :=
  p1g10_off_of_split D (p1g8_cRepOn_N D s j)
    (fun q hq hV ha => H0 q hq hV (not_not.1 ha)) H H'

/-- **`offTT` from its nodal part and one centre per glued point.** -/
theorem p1g10_offTT {j j' : Fin nT} (H0 : P1g2TTZero D j j') (H : P1g10CChartsOne D (.T j))
    (H' : P1g10CChartsOne D (.T j')) :
    P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) (p1g2V D (.T j)) :=
  p1g8_offTT D H0 (p1g10_cChartsOff_of_one D H) (p1g10_cChartsOff_of_one D H')

/-- **`offTC` from its nodal part and one centre per glued point.** -/
theorem p1g10_offTC {j : Fin nT} {s : Fin 3} {j' : Fin nC} (H0 : P1g2TCZero D j s j')
    (H : P1g10CChartsOne D (.T j)) (H' : P1g10CChartsOne D (.C s j')) :
    P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) (p1g2V D (.T j)) :=
  p1g8_offTC D H0 (p1g10_cChartsOff_of_one D H) (p1g10_cChartsOff_of_one D H')

/-- **`offCC` from its nodal part and one centre per glued point.** -/
theorem p1g10_offCC {s : Fin 3} {j : Fin nC} {s' : Fin 3} {j' : Fin nC}
    (H0 : P1g10CCZero D s j s' j') (H : P1g10CChartsOne D (.C s j))
    (H' : P1g10CChartsOne D (.C s' j')) :
    P1gScLocOff (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) (p1g2V D (.C s j)) :=
  p1g10_off_of_split D (p1g8_cRepOn_C D s j) (fun q hq hV hS => H0 q hq hV hS) H H'

/-- **`P1G2TransIn D` from one smooth centre per glued point and the nodal parts.** -/
theorem p1g10_transIn
    (csmInv : ∀ s j, P1CSmInvLoc D.CC D.hC1 D.hL Neck.isCutoff_stdCutoff (D.hRC s j) (D.hDC s j)
      (p1cdTau s) (p1g2Sub D (.C s j)) D.rSm_pos D.rSm_le (p1g2Sub D .sm) (haut := p1g2_haut D))
    (H : ∀ i, P1g10CChartsOne D i)
    (hNN : ∀ s j j', j < j' → P1g2NNZero D s j j')
    (hNC : ∀ s j s' j', P1g10NCZero D s j s' j')
    (hTT : ∀ j j', j < j' → P1g2TTZero D j j')
    (hTC : ∀ j s j', P1g2TCZero D j s j')
    (hCC : ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero D s j s' j') :
    P1G2TransIn D where
  csmInv := csmInv
  offNN s j j' h := p1g10_offNN D (hNN s j j' h) (H _) (H _)
  offNC s j s' j' := p1g10_offNC D (hNC s j s' j') (H _) (H _)
  offTT j j' h := p1g10_offTT D (hTT j j' h) (H _) (H _)
  offTC j s j' := p1g10_offTC D (hTC j s j') (H _) (H _)
  offCC s j s' j' h := p1g10_offCC D (hCC s j s' j' h) (H _) (H _)

/-! ## Witnesses -/

/-- **Witness for `P1g10NCZero`**: it holds when no overlap point off `V` lies over `a = 0`. -/
theorem p1g10_NCZero_of_nodal {s : Fin 3} {j : Fin nN} {s' : Fin 3} {j' : Fin nC}
    (h : ∀ q ∈ p1nstV (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')), q ∉ p1g2V D (.N s j) →
      p1g2NA D s j q ≠ 0) : P1g10NCZero D s j s' j' :=
  fun q hq hV ha => absurd ha (h q hq hV)

/-- **Witness for `P1g10CCZero`**: a corner chart with itself. -/
theorem p1g10_CCZero_self (s : Fin 3) (j : Fin nC) : P1g10CCZero D s j s j :=
  fun q hq hV _ => p1g_scLocOff_self (p1g2V D (.C s j)) q hq hV

end Glob

end GWMemoir
