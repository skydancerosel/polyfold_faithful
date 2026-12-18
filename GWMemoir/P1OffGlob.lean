import GWMemoir.P1OffStrata
import GWMemoir.P1OffTCGlob

/-!
# The strata of the nodal–nodal overlaps of the global model

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (p. 70), for the family of charts `P1GData`
(`GWMemoir.P1GlobData`) and the pairs of the fields `offNC`, `offTT`, `offCC` of `P1GTransIn`
(`GWMemoir.P1OffStrata`; the pair of `offTC` is in `GWMemoir.P1OffTCGlob`).  For `q` in the
overlap of the two charts and `τ q = p1nstTau q` its partner:

* **`p1g_NC_overlap`**, `(N_{s,j}, C_{p1NMain s, j'})`: `a₁(τ q) ≠ 0`, and `a(q) = 0` iff
  `a₂(τ q) = 0` (type `10` over `a = 0`, type `11` over `a ≠ 0`);
* **`p1g_TT_overlap`**, `(T_j, T_{j'})`: `a(q) = 0` iff `a(τ q) = 0`, and over `a = 0` the ghost
  cross-ratios agree, `κ₀ⱼ + λ(q) = κ₀ⱼ' + λ(τ q)`;
* **`p1g_CC_overlap`**, `(C_{s,j}, C_{s,j'})`: `τ` keeps `a₁ = 0` and `a₂ = 0`.

None of these uses a separation condition of `P1GData`; they hold for any centres.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {nN nT nC : ℕ} {D : P1GData nN nT nC}

/-- **`(N_{s,j}, C_{p1NMain s, j'})`**: the partner of an overlap point has `a₁ ≠ 0`, and
`a₂ = 0` iff `a = 0`. -/
theorem p1g_NC_overlap (s : Fin 3) (j : Fin nN) (j' : Fin nC) {q : (p1gPsi D (.N s j)).O}
    (hq : q ∈ p1nstV (p1gPsi D (.N s j)) (p1gPsi D (.C (p1NMain s) j'))) :
    (p1cuPt (p1nstTau (p1gPsi D (.N s j)) (p1gPsi D (.C (p1NMain s) j')) q).down).1.1.1 ≠ 0 ∧
      (q.down.1.1 = 0 ↔
        (p1cuPt (p1nstTau (p1gPsi D (.N s j)) (p1gPsi D (.C (p1NMain s) j')) q).down).1.1.2 =
          0) := by
  obtain ⟨f⟩ := p1nstTau_iso hq
  exact p1off_N_C_overlap (C := D.CC) (hβ' := Neck.isCutoff_stdCutoff) (hR := D.hRC _ j')
    (hD := D.hDN) (hG := D.hG) (hσ := D.hσ) (hδ0 := D.CT.hδ0) (hβ := Neck.isCutoff_stdCutoff)
    (s := s) (h := D.hRN s j) (hC1 := D.hC1) (hL := D.hL) (hDC := D.hDC _ j') (h1 := D.h1)
    (hS := D.hSN s j) _ _ f

/-- **`(T_j, T_{j'})`**: `a = 0` iff `a(τ q) = 0`, and over `a = 0` the ghost cross-ratios
agree. -/
theorem p1g_TT_overlap (j j' : Fin nT) {q : (p1gPsi D (.T j)).O}
    (hq : q ∈ p1nstV (p1gPsi D (.T j)) (p1gPsi D (.T j'))) :
    ((p1toPt D.CT D.hle Neck.isCutoff_stdCutoff (p1tuPt (p1t1In q.down))
          (p1tuPt_lt (p1t1In q.down))).1.1 = 0 ↔
        (p1toPt D.CT D.hle Neck.isCutoff_stdCutoff
          (p1tuPt (p1t1In (p1nstTau (p1gPsi D (.T j)) (p1gPsi D (.T j')) q).down))
          (p1tuPt_lt (p1t1In (p1nstTau (p1gPsi D (.T j)) (p1gPsi D (.T j')) q).down))).1.1 =
          0) ∧
      ((p1toPt D.CT D.hle Neck.isCutoff_stdCutoff (p1tuPt (p1t1In q.down))
          (p1tuPt_lt (p1t1In q.down))).1.1 = 0 →
        D.κT j + q.down.1.1.1 =
          D.κT j' + (p1nstTau (p1gPsi D (.T j)) (p1gPsi D (.T j')) q).down.1.1.1) := by
  obtain ⟨f⟩ := p1nstTau_iso hq
  exact p1off_T_T_overlap D.CT D.hle Neck.isCutoff_stdCutoff D.hE D.hT1 (D.hΛT j) (D.hRT j)
    (D.hST j) (D.hΛo j) (D.hκT j) (D.hρT j) (D.hΛT j') (D.hRT j') (D.hST j') (D.hΛo j')
    (D.hκT j') (D.hρT j') _ _ f

/-- **`(C_{s,j}, C_{s,j'})`**: `τ` keeps `a₁ = 0` and `a₂ = 0`. -/
theorem p1g_CC_overlap (s : Fin 3) (j j' : Fin nC) {q : (p1gPsi D (.C s j)).O}
    (hq : q ∈ p1nstV (p1gPsi D (.C s j)) (p1gPsi D (.C s j'))) :
    ((p1cuPt q.down).1.1.1 = 0 ↔
        (p1cuPt (p1nstTau (p1gPsi D (.C s j)) (p1gPsi D (.C s j')) q).down).1.1.1 = 0) ∧
      ((p1cuPt q.down).1.1.2 = 0 ↔
        (p1cuPt (p1nstTau (p1gPsi D (.C s j)) (p1gPsi D (.C s j')) q).down).1.1.2 = 0) := by
  obtain ⟨f⟩ := p1nstTau_iso hq
  exact p1off_C_C_overlap (D.hRC s j) (D.hRC s j') Neck.isCutoff_stdCutoff
    Neck.isCutoff_stdCutoff D.hC1 D.hL (D.hDC s j) (D.hDC s j') _ _ f

end GWMemoir
