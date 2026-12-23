import GWMemoir.P1He11
import GWMemoir.P1CCa20

/-!
# The relation of the maps of the chain and the splicing projection

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52) and Theorem 1.12 (p. 9), for the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* **`P1heCcRel.proj`**: the relation `GWMemoir.P1heCcRel`, with changes of target depending on the
  point, passes from a section `x'` to its projection `π_{a'} x'`.  For one automorphism this is
  `GWMemoir.P1ccRel.proj`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist glue)

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) {β : ℝ → ℝ} (hβ : IsCutoff β)

include h1 in
/-- **The relation of the maps passes to the splicing projection.** -/
theorem P1heCcRel.proj {GA GB GC : S2 → S2 → S2} {DA DB DC E : S2 → S2} {a a' : ℂ × ℂ}
    {u : chain3.X.S → S2} {x' : (ntEuSc C) 0}
    (H : P1heCcRel β GA GB GC DA DB DC E a a' u (p1ccUx x')) (ha' : ‖a'‖ < ntSpA1 C)
    (z1 : a'.1 = 0 ↔ a.1 = 0) (z2 : a'.2 = 0 ↔ a.2 = 0) :
    P1heCcRel β GA GB GC DA DB DC E a a' u (p1ccUx (ntProj C hβ (p1ccrPar a') x')) where
  A h y := by
    refine Eq.trans ?_ (H.A h y)
    rw [p1ccUx_A, p1ccUx_A]
    congr 2
    refine p1ij_off C h1 hβ a' x' fun j hj hy => ?_
    rcases p1ij_node_cases C h1 j with rfl | rfl
    · exact hj (z1.2 h)
    · rcases p1ij_mem_caps1 C h1 hy with h | h
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
  B h h' y := by
    have e : a' = 0 := Prod.ext (z1.2 h) (z2.2 h')
    rw [e, map_zero, ntProj_zero]
    exact H.B h h' y
  C h y := by
    refine Eq.trans ?_ (H.C h y)
    rw [p1ccUx_gh _ (by decide), p1ccUx_gh _ (by decide), p1ij_offC C h1 hβ a' x' (Or.inl (z2.2 h))]
  AB_main h h' w hw := (p1ij_gl10_proj C h1 hβ ha' (fun e => h (z1.1 e)) x' (z2.2 h')
    (Sum.inl w)).trans (H.AB_main h h' w hw)
  AB_ghost h h' w hw := (p1ij_gl10_proj C h1 hβ ha' (fun e => h (z1.1 e)) x' (z2.2 h')
    (Sum.inl w)).trans (H.AB_ghost h h' w hw)
  BC_main h h' w hw := (p1cc_gl01_proj C h1 hβ ha' (z1.2 h) (fun e => h' (z2.1 e)) x' w).trans
    (H.BC_main h h' w hw)
  BC_ghost h h' w hw := (p1cc_gl01_proj C h1 hβ ha' (z1.2 h) (fun e => h' (z2.1 e)) x' w).trans
    (H.BC_ghost h h' w hw)
  ABC_A h h' w hw := (p1ij_gl11_proj C h1 hβ ha' (fun e => h (z1.1 e)) x'
    (fun e => h' (z2.1 e)) w).trans (H.ABC_A h h' w hw)
  ABC_B h h' w hw hw' := (p1ij_gl11_proj C h1 hβ ha' (fun e => h (z1.1 e)) x'
    (fun e => h' (z2.1 e)) w).trans (H.ABC_B h h' w hw hw')
  ABC_C h h' w hw := (p1ij_gl11_proj C h1 hβ ha' (fun e => h (z1.1 e)) x'
    (fun e => h' (z2.1 e)) w).trans (H.ABC_C h h' w hw)

end GWMemoir
