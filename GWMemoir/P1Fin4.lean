import GWMemoir.P1Ori13
import GWMemoir.P1Inp34
import GWMemoir.P1Prop19

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the restatements merged

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.39 (p. 98),
Theorem 3.22, Theorem 1.11 = Theorem 4.6 (p. 101) and Theorem 1.12 (p. 9: three marked points,
degree `1`), on every covering family `F : P1FinFam` (`GWMemoir.P1Fin2`).

Three restatements of `memoir_theorem_1_12_p1_main` (`GWMemoir.P1Fin3`) each shrink one input:

* `memoir_theorem_1_12_p1_main3` (`GWMemoir.P1Ori13`): the bundle transitions as data
  `(T, hTr : P1ordTrans …, hCx : P1TransCx …)` in place of `hT : P1GBTrans …`;
* `memoir_theorem_1_12_p1_p16` (`GWMemoir.P1Prop19`): `hZ : P1p15NodZ F.D` in place of the field
  `nodal` of `P1G2Proper` (through `p1p19_nod` and `p1p13_nodal`);
* `memoir_theorem_1_12_p1_main_inv3` (`GWMemoir.P1Inp34`): `P1InzNodal … (p1inyFamK F)` in place
  of `P1InvNodal`.

The variants with explicit transitions of the declarations of `GWMemoir.P1Inp27`–`P1Inp34`
(`p1ordT.P1InyNodal`, `p1ordT.P1InzNodal`, `p1ordT.memoir_theorem_1_12_p1_main_inv3`, …) are
produced here by the command `p1ord_translate` of `GWMemoir.P1Ori13`; each is checked by the
kernel.  The field `nodal` enters the chain only as a proof of a proposition, so the one obtained
from `hZ` may be used in each of them.

## Main results

* `p1ordT.P1InzNodal`, `p1ordT.memoir_theorem_1_12_p1_main_inv3`, `p1ordT.p1inz_nodal_of`,
  `p1ordT.p1iny_nodal_of` (produced by `p1ord_translate`);
* **`memoir_theorem_1_12_p1_main4`**: Theorem 1.12 with the value `1` on every `F : P1FinFam`
  from the five nodal parts of the transitions, `hZ : P1p15NodZ F.D`, the transitions
  `(T, hTr, hCx)`, the orientation `hor : p1ordT.P1OriModel` and the nodal compactness input
  `hN : p1ordT.P1InzNodal … (p1inyFamK F)`;
* the inputs ask no more than those of `memoir_theorem_1_12_p1_main`: `p1fn4_nodZ_of`
  (`hZ` from Theorem 3.22 `p1fin_h322`, built from `nodal`), `p1fn4_trans_of` (`(T, hTr)`
  from `hT`), `p1fn4_ori_of` (`hor` from the orientation input of `hT`), `p1fn4_inzNodal_of`
  (`hN` from `P1InvNodal`), and
  **`p1fn4_main_of_main4`**: the conclusion of `memoir_theorem_1_12_p1_main` at `T := hT.choose`
  from `memoir_theorem_1_12_p1_main4`, given `P1TransCx` for `hT.choose`.

`P1TransCx` has no counterpart among the inputs of `memoir_theorem_1_12_p1_main`; with
`P1ordTrans` and the orientation input it is met on the family with the smooth chart alone
(`GWMemoir.p1ord_nil_witness`, `GWMemoir.P1Ori14`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. The variants with explicit transitions of the nodal inputs `P1InyNodal`, `P1InzNodal` -/

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1ord_translate GWMemoir.memoir_theorem_1_12_p1_main_inv3 GWMemoir.p1inz_nodal_of
  GWMemoir.p1iny_nodal_of

/-! ## 2. Theorem 1.12 with the merged inputs -/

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
set_option linter.unusedVariables false in -- `hCx` is the hypothesis of the orientation `hor`
/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
every covering family `F : P1FinFam`, with the inputs of `memoir_theorem_1_12_p1_main3`,
`memoir_theorem_1_12_p1_p16` and `memoir_theorem_1_12_p1_main_inv3` together.  The inputs are
exactly:

* the five nodal parts of the transitions `hNN`, `hNC`, `hTT`, `hTC`, `hCC` (`P1g2NNZero`,
  `P1g10NCZero`, `P1g2TTZero`, `P1g2TCZero`, `P1g10CCZero`);
* the closure condition at nodal points for nodal targets `hZ : P1p15NodZ F.D` (the field
  `nodal` of `P1G2Proper` is `p1p13_nodal F (p1p19_nod F hZ)`);
* the bundle transitions as data: the cocycle `T`, its specification `hTr : P1ordTrans` and its
  complex linearity `hCx : P1TransCx`;
* the orientation on the model `hor : p1ordT.P1OriModel`;
* the nodal compactness input `hN : p1ordT.P1InzNodal … (p1inyFamK F)` (`exN` near the small
  diagonal, `contN` near it, `contT` off `p1inyFamK F`, `contC` over `a₁ = 0`).

The strong bundle `W → Z` is that of `T` (`p1ordT.p1gbFb`).  `hCx` is not used by the deduction:
it is the hypothesis under which `hor` is the natural complex orientation. -/
theorem memoir_theorem_1_12_p1_main4 (τD : P1DiscData)
    (hCx : P1TransCx F.D (IN) (H322) T)
    (hor : p1ordT.P1OriModel F.D (IN) (H322) (NN) T hTr k' δ')
    (hN : p1ordT.P1InzNodal F.D (IN) (H322) (NN) T hTr k' δ' (p1inyFamK F)) :
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1ordT.p1oriRep F.D (IN) (H322) (NN) T hTr k' δ' hor) (gwEv (EV) (CV)) τD 1 ∧
      (1 : ℝ) ≠ 0 := by
  p1ord_exact_app p1ordT.memoir_theorem_1_12_p1_main_inv3 F hNN hNC hTT hTC hCC
    (p1p13_nodal F (p1p19_nod F hZ)) T hTr k' δ' τD hor hN

end Fam

/-! ## 3. The inputs ask no more than those of `memoir_theorem_1_12_p1_main` -/

section Gen

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

/-- **`p1ordT.P1InzNodal K` at `T := hT.choose` follows from `P1InvNodal`**
(`p1ord_invNodal_choose`, `p1ordT.p1inx_nodal_of`, `p1ordT.p1iny_nodal_of`,
`p1ordT.p1inz_nodal_of`). -/
theorem p1fn4_inzNodal_of (K : Set ℂ) (H : P1InvNodal D In h322 N hT k' δ') :
    p1ordT.P1InzNodal D In h322 N hT.choose hT.choose_spec k' δ' K :=
  p1ordT.p1inz_nodal_of D In h322 N hT.choose hT.choose_spec k' δ'
    (p1ordT.p1iny_nodal_of D In h322 N hT.choose hT.choose_spec k' δ'
      (p1ordT.p1inx_nodal_of D In h322 N hT.choose hT.choose_spec k' δ'
        ((p1ord_invNodal_choose D In h322 N hT k' δ').1 H)))

end Gen

section Wit

variable (F : P1FinFam)
  (hNN : ∀ s j j', j < j' → P1g2NNZero F.D s j j')
  (hNC : ∀ s j s' j', P1g10NCZero F.D s j s' j')
  (hTT : ∀ j j', j < j' → P1g2TTZero F.D j j')
  (hTC : ∀ j s j', P1g2TCZero F.D j s j')
  (hCC : ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero F.D s j s' j')
  (nodal : ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi F.D i).O, o ∉ p1g2V F.D i →
    ∃ U : Set (p1g2Psi F.D i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedOff (p1g2Psi F.D i) (p1g2Psi F.D i') (p1g2V F.D i') U)

local notation "IN" => p1fin_transIn F hNN hNC hTT hTC hCC
local notation "H322" => p1fin_h322 F hNN hNC hTT hTC hCC nodal
local notation "NN" => p1finNN F hNN hNC hTT hTC hCC nodal

include hNN hNC hTT hTC hCC nodal in
/-- **`P1p15NodZ F.D` from the inputs of `memoir_theorem_1_12_p1_main`**: from Theorem 3.22
`p1fin_h322` on `F` (`p1p15_nodZ_of_322`). -/
theorem p1fn4_nodZ_of : P1p15NodZ F.D :=
  p1p15_nodZ_of_322 (IN) (H322)

variable
  (hT : P1GBTrans F.D (p1fin_transIn F hNN hNC hTT hTC hCC)
    (p1fin_h322 F hNN hNC hTT hTC hCC nodal) (p1gbAllB (p1finNN F hNN hNC hTT hTC hCC nodal))
    (p1gbAllG (p1finNN F hNN hNC hTT hTC hCC nodal)))
  (k' : ℕ) (δ' : ℝ)

include hT in
/-- **`(T, hTr)` from `hT`**: `T := hT.choose` with `hTr := hT.choose_spec`
(`p1ord_trans_iff`). -/
theorem p1fn4_trans_of :
    ∃ T, P1ordTrans F.D (IN) (H322) (p1gbAllB (NN)) (p1gbAllG (NN)) T :=
  (p1ord_trans_iff F.D (IN) (H322) _ _).1 hT

/-- **The orientation input for `T := hT.choose` is that for `hT`** (`p1ord_oriModel_choose`). -/
theorem p1fn4_ori_of (hor : P1OriModel F.D (IN) (H322) (NN) hT k' δ') :
    p1ordT.P1OriModel F.D (IN) (H322) (NN) hT.choose hT.choose_spec k' δ' :=
  p1ord_oriModel_choose F.D (IN) (H322) (NN) hT k' δ' ▸ hor

local notation "C0" => p1gbAll_chartCR (NN)
local notation "FB" => p1gbFb F.D (IN) (H322) hT
local notation "H39" => p1gb_proposition_3_39 F.D (IN) (H322) hT
local notation "CV" => p1gbCover F.D (IN) (H322) hT
local notation "CR" => p1gb_crProps F.D (IN) (H322) hT (C0) k' δ'
local notation "EV" => p1inp_evaluation F.D (IN) (H322)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The conclusion of `memoir_theorem_1_12_p1_main` from `memoir_theorem_1_12_p1_main4`** at
`T := hT.choose`, `hZ := p1fn4_nodZ_of`: the inputs of `memoir_theorem_1_12_p1_main` give all
inputs of `memoir_theorem_1_12_p1_main4` except the complex linearity `P1TransCx` of
`hT.choose`, which is asked here in addition. -/
theorem p1fn4_main_of_main4 (τD : P1DiscData)
    (hCx : P1TransCx F.D (IN) (H322) hT.choose)
    (hor : P1OriModel F.D (IN) (H322) (NN) hT k' δ')
    (hN : P1InvNodal F.D (IN) (H322) (NN) hT k' δ') :
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1oriRep F.D (IN) (H322) (NN) hT k' δ' hor) (gwEv (EV) (CV)) τD 1 ∧
      (1 : ℝ) ≠ 0 := by
  p1ord_exact_app memoir_theorem_1_12_p1_main4 F hNN hNC hTT hTC hCC
    (p1fn4_nodZ_of F hNN hNC hTT hTC hCC nodal) hT.choose hT.choose_spec k' δ' τD hCx
    (p1fn4_ori_of F hNN hNC hTT hTC hCC nodal hT k' δ' hor)
    (p1fn4_inzNodal_of F.D (IN) (H322) (NN) hT k' δ' (p1inyFamK F) hN)

end Wit

end GWMemoir
