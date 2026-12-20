import GWMemoir.P1Fin3
import GWMemoir.P1Prop14

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the field `nodal` reduced

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (properness of
the chart family at nodal points) and Theorem 1.12 (p. 9), for a covering family
`F : P1FinFam` (`GWMemoir.P1Fin2`).

The field `nodal` of `P1G2Proper`, an input of `memoir_theorem_1_12_p1_main`
(`GWMemoir.P1Fin3`), follows from its part at the points over the nodal strata
(`P1p12NodalNod`) on every `F : P1FinFam` (`p1p12_nodal_of_nod`, `GWMemoir.P1Prop14`): at the
glued points it is proved, for glued targets from the charts at glued points `P1FinFam.charts`
(`p1p12_nodal_glGl`) and for nodal targets by bubbling (`p1p12_nodalGlZ`, with `P1FinFam.mid`).

## Main results

* `p1p13_nodal`: the field `nodal` on `F` from `P1p12NodalNod`;
* `p1p13_nod_of`: `P1p12NodalNod` follows from Theorem 3.22 (it asks no more than the memoir);
  `p1p13_nod_nil`: it holds on a family without nodal charts;
* **`memoir_theorem_1_12_p1_p12`**: Theorem 1.12 with the value `1` on every `F : P1FinFam`,
  with `P1p12NodalNod` in place of the field `nodal`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The two parts -/

section Wit

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The part of the field `nodal` at the nodal points follows from Theorem 3.22** for the
transition data of `In` (`p1fin_nodal_of`, `p1p12_parts_of_nodal`). -/
theorem p1p13_nod_of (In : P1G2TransIn D) (h : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) :
    P1p12NodalNod D :=
  (p1p12_parts_of_nodal D (p1fin_nodal_of D In h)).1

/-- **`P1p12NodalNod` on a family without nodal charts** (no pair of charts meets). -/
theorem p1p13_nod_nil (D₀ : P1GData2 0 0 0) : P1p12NodalNod D₀ := by
  intro i i' hm
  cases i with
  | sm => exact absurd hm (by cases i' <;> simp [P1gMeet2])
  | N _ j => exact j.elim0
  | T j => exact j.elim0
  | C _ j => exact j.elim0

end Wit

/-! ## 2. Theorem 1.12 on the family -/

section Fam

variable (F : P1FinFam)
  (hNN : ∀ s j j', j < j' → P1g2NNZero F.D s j j')
  (hNC : ∀ s j s' j', P1g10NCZero F.D s j s' j')
  (hTT : ∀ j j', j < j' → P1g2TTZero F.D j j')
  (hTC : ∀ j s j', P1g2TCZero F.D j s j')
  (hCC : ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero F.D s j s' j')
  (hNod : P1p12NodalNod F.D)

include hNod in
/-- **The field `nodal` of `P1G2Proper` on `F`** from `P1p12NodalNod`, with the charts at glued
points `P1FinFam.charts` and `P1FinFam.mid` (`p1p12_nodal_of_nod`). -/
theorem p1p13_nodal :
    ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi F.D i).O, o ∉ p1g2V F.D i →
      ∃ U : Set (p1g2Psi F.D i).O, IsOpen U ∧ o ∈ U ∧
        T4gClosedOff (p1g2Psi F.D i) (p1g2Psi F.D i') (p1g2V F.D i') U :=
  p1p12_nodal_of_nod F.D F.charts F.mid hNod

variable
  (hT : P1GBTrans F.D (p1fin_transIn F hNN hNC hTT hTC hCC)
    (p1fin_h322 F hNN hNC hTT hTC hCC (p1p13_nodal F hNod))
    (p1gbAllB (p1finNN F hNN hNC hTT hTC hCC (p1p13_nodal F hNod)))
    (p1gbAllG (p1finNN F hNN hNC hTT hTC hCC (p1p13_nodal F hNod))))
  (k' : ℕ) (δ' : ℝ)

local notation "IN" => p1fin_transIn F hNN hNC hTT hTC hCC
local notation "H322" => p1fin_h322 F hNN hNC hTT hTC hCC (p1p13_nodal F hNod)
local notation "NN" => p1finNN F hNN hNC hTT hTC hCC (p1p13_nodal F hNod)
local notation "FB" => p1gbFb F.D (IN) (H322) hT
local notation "H39" => p1gb_proposition_3_39 F.D (IN) (H322) hT
local notation "CV" => p1gbCover F.D (IN) (H322) hT
local notation "C0" => p1gbAll_chartCR (NN)
local notation "CR" => p1gb_crProps F.D (IN) (H322) hT (C0) k' δ'
local notation "EV" => p1inp_evaluation F.D (IN) (H322)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
every covering family `F : P1FinFam`, as `memoir_theorem_1_12_p1_main` with the field `nodal` of
`P1G2Proper` replaced by its part at the points over the nodal strata
(`hNod : P1p12NodalNod`); the part at the glued points is proved (`p1p12_nodal_glGl`,
`p1p12_nodalGlZ`).  The other inputs are those of `memoir_theorem_1_12_p1_main`: the five
nodal parts of the transitions, `hT : P1GBTrans`, `hor : P1OriModel`, `hN : P1InvNodal`. -/
theorem memoir_theorem_1_12_p1_p12 (τD : P1DiscData)
    (hor : P1OriModel F.D (IN) (H322) (NN) hT k' δ')
    (hN : P1InvNodal F.D (IN) (H322) (NN) hT k' δ') :
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1oriRep F.D (IN) (H322) (NN) hT k' δ' hor) (gwEv (EV) (CV)) τD 1 ∧
      (1 : ℝ) ≠ 0 :=
  memoir_theorem_1_12_p1_main F hNN hNC hTT hTC hCC (p1p13_nodal F hNod) hT k' δ' τD hor hN

end Fam

end GWMemoir
