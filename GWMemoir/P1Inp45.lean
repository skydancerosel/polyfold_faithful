import GWMemoir.P1Inp42
import GWMemoir.P1Inp44

/-!
# Theorem 1.12 without a nodal compactness input

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), three
marked points, degree `1`.

On a family `F : P1FinFam` whose corner charts reach the pairs of values at distance `< 4 ε_N`
(`P1IjNear F.D`), the nodal compactness input `p1ordT.P1InzNodal … (p1inyFamK F)` of
`memoir_theorem_1_12_p1_main4` holds for every choice of the other inputs (`p1ijt_nodal`).  The
condition `P1IjNear F.D` depends only on the family of charts, and there is a family with it
(`p1ij_exists_fam`); `p1ijFinFam` is a chosen one.

## Main results

* **`p1ijt_nodal`**: `p1ordT.P1InzNodal … (p1inyFamK F)` from `P1IjNear F.D`;
* **`memoir_theorem_1_12_p1_main4w`**: Theorem 1.12 with the value `1` on every `F : P1FinFam`
  with `P1IjNear F.D`, from the inputs of `memoir_theorem_1_12_p1_main4` other than `hN`;
* `p1ijFinFam`, `p1ijFinFam_near`: a chosen family with `P1IjNear`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. The variant with explicit transitions -/

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1ord_translate GWMemoir.p1ij_nodal

/-! ## 2. Theorem 1.12 -/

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
/-- **The nodal compactness input on a family with `P1IjNear F.D`**:
`p1ordT.P1InzNodal … (p1inyFamK F)`. -/
theorem p1ijt_nodal (hW : P1IjNear F.D) :
    p1ordT.P1InzNodal F.D (IN) (H322) (NN) T hTr k' δ' (p1inyFamK F) := by
  obtain ⟨hnf, -⟩ := p1ordT.p1fin_nf_trGP F (IN) (H322) T hTr k' δ'
  exact p1ijt_inzNodal F hNN hNC hTT hTC hCC hZ T hTr k' δ'
    (p1ordT.p1ij_nodal F.D (IN) (H322) (NN) T hTr k' δ' (p1fin_sig F) hnf hW)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
every covering family `F : P1FinFam` with `P1IjNear F.D`: the inputs are those of
`memoir_theorem_1_12_p1_main4` without the nodal compactness input `hN`, which is
`p1ijt_nodal`.  Families with `P1IjNear` exist (`p1ij_exists_fam`). -/
theorem memoir_theorem_1_12_p1_main4w (τD : P1DiscData)
    (hCx : P1TransCx F.D (IN) (H322) T)
    (hor : p1ordT.P1OriModel F.D (IN) (H322) (NN) T hTr k' δ')
    (hW : P1IjNear F.D) :
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1ordT.p1oriRep F.D (IN) (H322) (NN) T hTr k' δ' hor) (gwEv (EV) (CV)) τD 1 ∧
      (1 : ℝ) ≠ 0 :=
  memoir_theorem_1_12_p1_main4 F hNN hNC hTT hTC hCC hZ T hTr k' δ' τD hCx hor
    (p1ijt_nodal F hNN hNC hTT hTC hCC hZ T hTr k' δ' hW)

end Fam

/-! ## 3. A chosen family -/

/-- **A chosen covering family** with `P1IjNear` (`p1ij_exists_fam`). -/
def p1ijFinFam : P1FinFam := p1ij_exists_fam.choose

theorem p1ijFinFam_near : P1IjNear p1ijFinFam.D := p1ij_exists_fam.choose_spec

end GWMemoir
