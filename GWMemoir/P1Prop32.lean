import GWMemoir.P1Prop31
import GWMemoir.P1Fin4

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, without the closure condition as an input

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 and
Theorem 1.12 (p. 9).

On every covering family `F : P1FinFam` the closure condition at nodal points for nodal targets
`P1p15NodZ F.D` follows from the five nodal parts of the transitions `hNN`, `hNC`, `hTT`, `hTC`,
`hCC` (`p1pq_nodZ` of `GWMemoir.P1Prop31`).  These are hypotheses of
`memoir_theorem_1_12_p1_main4`, so its input `hZ` is not needed.

## Main results

* **`p1pq_nodZ_fin`**: `P1p15NodZ F.D`; `p1pq_nodal_fin`: the field `nodal` of `P1G2Proper`;
* **`p1pq_h322_fin`**: Theorem 3.22 on `F` from the transitions alone;
* **`memoir_theorem_1_12_p1_pq`**: Theorem 1.12 with the value `1` on every `F : P1FinFam`, with
  the inputs of `memoir_theorem_1_12_p1_main4` except `hZ`.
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

include hNN hNC hTT hTC hCC in
/-- **The closure condition at nodal points for nodal targets on `F`**, from the nodal parts of
the transitions. -/
theorem p1pq_nodZ_fin : P1p15NodZ F.D :=
  p1pq_nodZ (p1fin_transIn F hNN hNC hTT hTC hCC)

include hNN hNC hTT hTC hCC in
/-- **The field `nodal` of `P1G2Proper` on `F`**, from the nodal parts of the transitions. -/
theorem p1pq_nodal_fin : ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi F.D i).O, o ∉ p1g2V F.D i →
    ∃ U : Set (p1g2Psi F.D i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedOff (p1g2Psi F.D i) (p1g2Psi F.D i') (p1g2V F.D i') U :=
  p1p13_nodal F (p1p19_nod F (p1pq_nodZ_fin F hNN hNC hTT hTC hCC))

include hNN hNC hTT hTC hCC in
/-- **Theorem 3.22 on `F`**, from the nodal parts of the transitions. -/
theorem p1pq_h322_fin :
    Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D (p1fin_transIn F hNN hNC hTT hTC hCC)) :=
  p1fin_h322 F hNN hNC hTT hTC hCC (p1pq_nodal_fin F hNN hNC hTT hTC hCC)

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
every covering family `F : P1FinFam`, with the inputs of `memoir_theorem_1_12_p1_main4` except
the closure condition `hZ`, which is `p1pq_nodZ_fin`:

* the five nodal parts of the transitions `hNN`, `hNC`, `hTT`, `hTC`, `hCC`;
* the bundle transitions `(T, hTr, hCx)`;
* the orientation on the model `hor`;
* the nodal compactness input `hN`. -/
theorem memoir_theorem_1_12_p1_pq (τD : P1DiscData)
    (hCx : P1TransCx F.D (IN) (H322) T)
    (hor : p1ordT.P1OriModel F.D (IN) (H322) (NN) T hTr k' δ')
    (hN : p1ordT.P1InzNodal F.D (IN) (H322) (NN) T hTr k' δ' (p1inyFamK F)) :
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1ordT.p1oriRep F.D (IN) (H322) (NN) T hTr k' δ' hor) (gwEv (EV) (CV)) τD 1 ∧
      (1 : ℝ) ≠ 0 := by
  p1ord_exact_app memoir_theorem_1_12_p1_main4 F hNN hNC hTT hTC hCC
    (p1pq_nodZ_fin F hNN hNC hTT hTC hCC) T hTr k' δ' τD hCx hor hN

end Fam

end GWMemoir
