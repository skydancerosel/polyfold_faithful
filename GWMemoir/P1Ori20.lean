import GWMemoir.P1Fin4
import GWMemoir.P1Ori18

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the orientation over the maps on smooth
spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101) and Theorem 1.12 (p. 9).

The orientation input of `memoir_theorem_1_12_p1_main4` (`GWMemoir.P1Fin4`) is an orientation of
`∂̄_J` on all smooth points of the model, the nodal maps included.  With the bundle transitions
`T` as data, `p1ordT.P1ohGlued` is the statement over the glued points only (`GWMemoir.P1Ori18`):
the stable maps on one smooth sphere.

* `p1ordT.P1ohGlued`, `p1ordT.p1oh_glued_iff`: the variants with explicit transitions of
  `GWMemoir.P1Ori18` (produced by `p1ord_translate` and checked by the kernel);
* **`memoir_theorem_1_12_p1_main5`**: Theorem 1.12 with the value `1` on every `F : P1FinFam`,
  with `hgl : p1ordT.P1ohGlued` in place of `hor : p1ordT.P1OriModel`;
* `p1oh_glued_of_main4`: `hgl` asks no more than `hor`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1ord_translate GWMemoir.p1oh_glued_iff GWMemoir.p1ohGlued_nil

section Fam

variable (F : P1FinFam)
  (hNN : ∀ s j j', j < j' → P1g2NNZero F.D s j j')
  (hNC : ∀ s j s' j', P1g10NCZero F.D s j s' j')
  (hTT : ∀ j j', j < j' → P1g2TTZero F.D j j')
  (hTC : ∀ j s j', P1g2TCZero F.D j s j')
  (hCC : ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero F.D s j s' j')
  (hZ : P1p15NodZ F.D)

local notation "IN" => p1fin_transIn F hNN hNC hTT hTC hCC
local notation "H322" => p1fin_h322 F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ))
local notation "NN" => p1finNN F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ))

variable
  (T : MBCocycle (p1gbΨ F.D (p1fin_transIn F hNN hNC hTT hTC hCC)
    (p1fin_h322 F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ))))
    (p1gbAllB (p1finNN F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ)))))
  (hTr : P1ordTrans F.D (p1fin_transIn F hNN hNC hTT hTC hCC)
    (p1fin_h322 F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ)))
    (p1gbAllB (p1finNN F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ))))
    (p1gbAllG (p1finNN F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ)))) T)
  (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR (NN)
local notation "FB" => p1ordT.p1gbFb F.D (IN) (H322) T hTr
local notation "H39" => p1ordT.p1gb_proposition_3_39 F.D (IN) (H322) T hTr
local notation "CV" => p1ordT.p1gbCover F.D (IN) (H322) T hTr
local notation "CR" => p1ordT.p1gb_crProps F.D (IN) (H322) T hTr (C0) k' δ'
local notation "EV" => p1inp_evaluation F.D (IN) (H322)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
every covering family `F : P1FinFam`, with the inputs of `memoir_theorem_1_12_p1_main4` except
the orientation: `hgl : p1ordT.P1ohGlued` is an orientation of `∂̄_J` over the glued points of the
model only (the stable maps on one smooth sphere), continuous there, preserved by the morphisms
between glued points and equal to the complex orientation at the unperturbed maps `(p, 0)`.  Its
extension over the nodal maps is part of the conclusion (`p1ordT.p1oh_glued_iff`).  The complex
linearity of the transitions is a hypothesis for `hgl`, not for the deduction, so it is not
listed. -/
theorem memoir_theorem_1_12_p1_main5 (τD : P1DiscData)
    (hgl : p1ordT.P1ohGlued F.D (IN) (H322) (NN) T hTr k' δ')
    (hN : p1ordT.P1InzNodal F.D (IN) (H322) (NN) T hTr k' δ' (p1inyFamK F)) :
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1ordT.p1oriRep F.D (IN) (H322) (NN) T hTr k' δ'
      ((p1ordT.p1oh_glued_iff F.D (IN) (H322) (NN) T hTr k' δ').1 hgl)) (gwEv (EV) (CV)) τD 1 ∧
      (1 : ℝ) ≠ 0 := by
  p1ord_exact_app p1ordT.memoir_theorem_1_12_p1_main_inv3 F hNN hNC hTT hTC hCC
    (p1p13_nodal F (p1p19_nod F hZ)) T hTr k' δ' τD
    ((p1ordT.p1oh_glued_iff F.D (IN) (H322) (NN) T hTr k' δ').1 hgl) hN

/-- **The orientation over the glued points asks no more than the orientation input of
`memoir_theorem_1_12_p1_main4`.** -/
theorem p1oh_glued_of_main4 (hor : p1ordT.P1OriModel F.D (IN) (H322) (NN) T hTr k' δ') :
    p1ordT.P1ohGlued F.D (IN) (H322) (NN) T hTr k' δ' :=
  (p1ordT.p1oh_glued_iff F.D (IN) (H322) (NN) T hTr k' δ').2 hor

end Fam

end GWMemoir
