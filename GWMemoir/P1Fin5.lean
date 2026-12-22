import GWMemoir.P1Prop32
import GWMemoir.P1Inp45
import GWMemoir.P1Ori20

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, from the transitions and the orientation over
the glued points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9).

On a covering family `F : P1FinFam` whose corner charts reach the pairs of values near the
diagonal (`P1IjNear F.D`, a condition on the choice of the charts; such families exist,
`p1ij_exists_fam`), three inputs of `memoir_theorem_1_12_p1_main4` are met:

* the closure condition `hZ` is `p1pq_nodZ_fin` (`GWMemoir.P1Prop32`);
* the nodal compactness input `hN` is `p1ijt_nodal` (`GWMemoir.P1Inp45`);
* the orientation `hor` follows from the orientation over the glued points `hgl`
  (`p1ordT.p1oh_glued_iff`, `GWMemoir.P1Ori20`).

## Main results

* **`memoir_theorem_1_12_p1_main6`**: Theorem 1.12 with the value `1`, from the five nodal parts
  of the transitions, the bundle transitions `(T, hTr)` and the orientation over the glued points
  `hgl`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

section Fam

variable (F : P1FinFam)
  (hNN : ∀ s j j', j < j' → P1g2NNZero F.D s j j')
  (hNC : ∀ s j s' j', P1g10NCZero F.D s j s' j')
  (hTT : ∀ j j', j < j' → P1g2TTZero F.D j j')
  (hTC : ∀ j s j', P1g2TCZero F.D j s j')
  (hCC : ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero F.D s j s' j')

local notation "IN" => p1fin_transIn F hNN hNC hTT hTC hCC
local notation "H322" => p1pq_h322_fin F hNN hNC hTT hTC hCC
local notation "NN" => p1finNN F hNN hNC hTT hTC hCC (p1pq_nodal_fin F hNN hNC hTT hTC hCC)

variable
  (T : MBCocycle (p1gbΨ F.D (p1fin_transIn F hNN hNC hTT hTC hCC)
    (p1pq_h322_fin F hNN hNC hTT hTC hCC))
    (p1gbAllB (p1finNN F hNN hNC hTT hTC hCC (p1pq_nodal_fin F hNN hNC hTT hTC hCC))))
  (hTr : P1ordTrans F.D (p1fin_transIn F hNN hNC hTT hTC hCC)
    (p1pq_h322_fin F hNN hNC hTT hTC hCC)
    (p1gbAllB (p1finNN F hNN hNC hTT hTC hCC (p1pq_nodal_fin F hNN hNC hTT hTC hCC)))
    (p1gbAllG (p1finNN F hNN hNC hTT hTC hCC (p1pq_nodal_fin F hNN hNC hTT hTC hCC))) T)
  (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR (NN)
local notation "FB" => p1ordT.p1gbFb F.D (IN) (H322) T hTr
local notation "H39" => p1ordT.p1gb_proposition_3_39 F.D (IN) (H322) T hTr
local notation "CV" => p1ordT.p1gbCover F.D (IN) (H322) T hTr
local notation "CR" => p1ordT.p1gb_crProps F.D (IN) (H322) T hTr (C0) k' δ'
local notation "EV" => p1inp_evaluation F.D (IN) (H322)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
every covering family `F : P1FinFam` with `P1IjNear F.D`.  The inputs are

* the five nodal parts of the transitions `hNN`, `hNC`, `hTT`, `hTC`, `hCC`;
* the bundle transitions `(T, hTr)`;
* the orientation over the glued points `hgl`.

For the natural orientation (memoir Theorem 4.6) the transitions `T` have to be complex linear for
the complex structure `ξ ↦ ξ ∘ j` of the `(0,1)`-forms (`P1Bu1CxFor`); this serves to prove `hgl`
and is not used in the deduction. -/
theorem memoir_theorem_1_12_p1_main6 (hW : P1IjNear F.D) (τD : P1DiscData)
    (hgl : p1ordT.P1ohGlued F.D (IN) (H322) (NN) T hTr k' δ') :
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1ordT.p1oriRep F.D (IN) (H322) (NN) T hTr k' δ'
      ((p1ordT.p1oh_glued_iff F.D (IN) (H322) (NN) T hTr k' δ').1 hgl)) (gwEv (EV) (CV)) τD 1 ∧
      (1 : ℝ) ≠ 0 := by
  p1ord_exact_app memoir_theorem_1_12_p1_main5 F hNN hNC hTT hTC hCC
    (p1pq_nodZ_fin F hNN hNC hTT hTC hCC) T hTr k' δ' τD hgl
    (p1ijt_nodal F hNN hNC hTT hTC hCC (p1pq_nodZ_fin F hNN hNC hTT hTC hCC) T hTr k' δ' hW)

end Fam

end GWMemoir
