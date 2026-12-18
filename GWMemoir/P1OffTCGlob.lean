import GWMemoir.P1OffTC
import GWMemoir.P1GlobTrans

/-!
# The pair `(T_j, C_{s,j'})`: the overlap lies over glued objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (p. 70), for a chart `T` at `D₁₂₃` (`p1t1Unif CT`, any centre)
and a corner chart on `p1gCC C₀ CT` (any Möbius map `κ'`, any labelling `τ_{s'}`), under
`P1crsGhostFar` on the parameter region of `T` (`GWMemoir.P1OffTC`): every point of the overlap
of `T` and `C_{s'}` lies over `a ≠ 0`, and the corresponding point of `C_{s'}` over `a₁ ≠ 0`,
`a₂ ≠ 0`.  So the field `offTC` of `P1GTransIn` asks the local form of the transition only at
points whose objects have smooth domains (`T` glued, corner of type `11`) and are not isomorphic
to objects of `Ψ_sm`; no nodal stratum is involved.

## Main results

* **`p1off_T_C_overlap`**: on the uniformizers, for any centres;
* **`p1g_TC_overlap`**: on the family `P1GData`, for every `j, s, j'`: a point of the overlap of
  `T_j` with `C_{s,j'}` lies over `a ≠ 0` and its image `p1nstTau` over `a₁ ≠ 0`, `a₂ ≠ 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. The uniformizers -/

section TCUnif

variable (CT : NTChart sphTree2 ntCentre2) (hle : P1NBLe CT) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {l : ℂ} {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) (hΛK : Λ₀ ⊆ {κ | P1crsGhostFar κ})
  {κ₀ : ℂ} {c : p1Conf3} {r ρ : ℝ}
  (hRT : P1NFRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) c r)
  (hS : P1NSGSig (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) p1nsgD r)
  (hE : P1TripObjE0 CT) (hT1 : ∀ j, (ntA2 CT).s0 j = 1) (hΛo : IsOpen Λ₀) (hκ : κ₀ ∈ Λ₀)
  (hρ : 0 < ρ)
  (C₀ : NTChart chain3 ntCentre3) (hC1 : ∀ j, (p1gCC C₀ CT).A.s0 j = 1)
  (hL : (p1gCC C₀ CT).L = p1NLoc) {β' : ℝ → ℝ} (hβ' : IsCutoff β') {κ' : p1Conf3} {r' : ℝ}
  (hR : P1coRad (p1gCC C₀ CT) κ' r') (hDC : P1csgRad (p1gCC C₀ CT) r')

include hΛK

/-- **The overlap of `T` and `C_{s'}` lies over glued objects**: an isomorphism of the objects of
`z ∈ T` and `z' ∈ C_{s'}` forces `a(z) ≠ 0` and `a₁(z') ≠ 0`, `a₂(z') ≠ 0`. -/
theorem p1off_T_C_overlap (s' : Fin 3)
    (z : (p1t1Unif CT hle hβ hΛ hRT hS hE hT1 hΛo hκ hρ).O)
    (z' : (p1CornerUnif (p1gCC C₀ CT) hC1 hL hβ' hR hDC (p1cdTau s')).O)
    (f : StableMap.Iso ((p1t1Unif CT hle hβ hΛ hRT hS hE hT1 hΛo hκ hρ).obj z).1
      ((p1CornerUnif (p1gCC C₀ CT) hC1 hL hβ' hR hDC (p1cdTau s')).obj z').1) :
    (p1toPt CT hle hβ (p1tuPt (p1t1In z.down)) (p1tuPt_lt (p1t1In z.down))).1.1 ≠ 0 ∧
      (p1cuPt z'.down).1.1.1 ≠ 0 ∧ (p1cuPt z'.down).1.1.2 ≠ 0 :=
  p1off_T_C_obj_type (p1gCC C₀ CT) hβ' hR hβ hRT (p1tuLam hΛ (p1t1In z.down))
    (hΛK (p1t1In z.down).2.1)
    (p1toPt CT hle hβ (p1tuPt (p1t1In z.down)) (p1tuPt_lt (p1t1In z.down))) (p1cuPt z'.down) f

end TCUnif

/-! ## 2. The family `P1GData` -/

section Glob

variable {nN nT nC : ℕ} {D : P1GData nN nT nC}

/-- **On the family: the overlap of `T_j` and `C_{s,j'}` lies over glued objects**: for `q` in
the overlap, `a(q) ≠ 0`, and the point `p1nstTau q` of `C_{s,j'}` has `a₁ ≠ 0`, `a₂ ≠ 0`. -/
theorem p1g_TC_overlap (j : Fin nT) (s : Fin 3) (j' : Fin nC) {q : (p1gPsi D (.T j)).O}
    (hq : q ∈ p1nstV (p1gPsi D (.T j)) (p1gPsi D (.C s j'))) :
    (p1toPt D.CT D.hle Neck.isCutoff_stdCutoff (p1tuPt (p1t1In q.down))
        (p1tuPt_lt (p1t1In q.down))).1.1 ≠ 0 ∧
      (p1cuPt (p1nstTau (p1gPsi D (.T j)) (p1gPsi D (.C s j')) q).down).1.1.1 ≠ 0 ∧
      (p1cuPt (p1nstTau (p1gPsi D (.T j)) (p1gPsi D (.C s j')) q).down).1.1.2 ≠ 0 := by
  obtain ⟨f⟩ := p1nstTau_iso hq
  exact p1off_T_C_overlap D.CT D.hle Neck.isCutoff_stdCutoff (D.hΛT j) (D.hΛK j) (D.hRT j)
    (D.hST j) D.hE D.hT1 (D.hΛo j) (D.hκT j) (D.hρT j) D.CC₀ D.hC1 D.hL
    Neck.isCutoff_stdCutoff (D.hRC s j') (D.hDC s j') s _ _ f

end Glob

end GWMemoir
