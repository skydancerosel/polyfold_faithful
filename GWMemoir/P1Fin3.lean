import GWMemoir.P1Fin2
import GWMemoir.P1Inp19
import GWMemoir.P1Ori3
import GWMemoir.P1Inp6
import GWMemoir.P1GlGl13
import GWMemoir.P1CSmFin1
import GWMemoir.P1Prop11Fam

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the assembly on one covering family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
the polyfold of a covering family `F : P1FinFam` (`GWMemoir.P1Fin2`, inhabited by
`p1fin_nonempty`), with the transition inputs `p1g10_transIn`, Theorem 3.22 from
`p1prop11_proper_of_nodal`, and the nodal data `p1bw13Nodal`.

The inputs of the earlier statements are discharged as follows:

* the transitions: `csmInv` is `p1g2_csmInv`, the charts at glued points are `P1FinFam.charts`
  (`p1g59_exists_radii`); left are the five nodal parts `P1g2NNZero`, `P1g10NCZero`,
  `P1g2TTZero`, `P1g2TCZero`, `P1g10CCZero`;
* Theorem 3.22: the fields `ends` and `smAt` of `P1G2Proper` (`p1prop11_proper_of_nodal`); left
  is the field `nodal`;
* the nodal data `P1GBNodal`: `p1bw13Nodal`, with no input;
* the normal forms `P1InpNF`, transversality and general position: `p1fin_nf_trGP`
  (`p1orie_nodalOnto`, `p1oric_nodalNF`, `p1orie_trGP`), with no input;
* the graph charts of the smooth sheet: `p1inr_smLoc`;
* the compactness families: `p1ins_cptFamilies` from `P1InsNodal`, which follows from
  `P1InvNodal` (`p1inv_nodalK`, `p1inu_nodal_of_K`, `p1inu_insNodal`, with `P1InuFar`,
  `P1InuTCov D (p1invK D.CC)` and `P1InvCCov D` of the family);
* the orientation: `o = p1oriRep`, `ho = p1oriRep_a`, `hcar = p1ori_carried` from `P1OriModel`.

## Main results

* `p1fin_value_of`: Theorem 1.12 on the polyfold of any `D`, `In`, `h322`, `N`, `hT` with
  `P1InpNF`, `P1OrieTrGP`, `P1OriModel`, `P1InvNodal` and the coverage conditions;
* `p1fin_nf_trGP`: `P1InpNF` and `P1OrieTrGP` for `p1bw13Nodal` on `F`;
* `p1fin_nodalParts_of`, `p1fin_nodal_of`: the five nodal parts follow from `P1G2TransIn`, and
  the field `nodal` from Theorem 3.22 (the open inputs ask no more than the memoir states);
* `p1fin_transIn`, `p1fin_h322`, `p1finNN`: the transition inputs, Theorem 3.22 and the nodal
  data on `F`;
* **`memoir_theorem_1_12_p1_main`**: Theorem 1.12 with the value `1` on every `F : P1FinFam`,
  given the five nodal parts of the transitions, the field `nodal` of `P1G2Proper`, `P1GBTrans`,
  `P1OriModel` and `P1InvNodal`.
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

/-! ## 1. Theorem 1.12 on the polyfold of a family with the nodal inputs -/

section Gen

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "CR" => p1gb_crProps D In h322 hT (C0) k' δ'
local notation "EV" => p1inp_evaluation D In h322

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
the polyfold of `D` with `P1GBNodal` and `P1GBTrans`, given the normal forms `P1InpNF`,
transversality and general position `P1OrieTrGP`, the orientation `P1OriModel`, the nodal
compactness input `P1InvNodal`, and the coverage conditions `P1InuFar`,
`P1InuTCov D (p1invK D.CC)`, `P1InvCCov D`, `P1gcSig D.CC` of the family:
`memoir_theorem_1_12_p1_inp_of_nodal` with the families `p1insThN`, `p1insThT`, `p1insThC`, the
graph charts `p1inr_smLoc` and the orientation `p1oriRep`. -/
theorem p1fin_value_of (τD : P1DiscData) (NF : P1GBNFit D) (hF : P1InuFar D NF)
    (hK : P1InuTCov D (p1invK D.CC)) (hσ : P1gcSig D.CC) (hC : P1InvCCov D)
    (hnf : P1InpNF D In h322 N hT k' δ') (htg : P1OrieTrGP D In h322 N hT k' δ')
    (hor : P1OriModel D In h322 N hT k' δ') (hN : P1InvNodal D In h322 N hT k' δ') :
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1oriRep D In h322 N hT k' δ' hor) (gwEv (EV) (CV)) τD 1 ∧ (1 : ℝ) ≠ 0 := by
  have H : P1InsNodal D In h322 N hT k' δ' :=
    p1inu_insNodal D In h322 N hT k' δ' NF hF
      (p1inu_nodal_of_K D In h322 N hT k' δ' hK (p1inv_nodalK D In h322 N hT k' δ' hσ hC hN))
  exact memoir_theorem_1_12_p1_inp_of_nodal D In h322 N hT k' δ' τD _ _ _
    (p1ins_cont_n D In h322 N hT k' δ' hnf H) (p1ins_cont_t D In h322 N hT k' δ' hnf H)
    (p1ins_cont_c D In h322 N hT k' δ' hnf H) (p1ins_sol_n D In h322 N hT k' δ' H)
    (p1ins_sol_t D In h322 N hT k' δ' H) (p1ins_sol_c D In h322 N hT k' δ' H)
    (p1ins_hTn D In h322 N hT k' δ' H) (p1ins_hCn D In h322 N hT k' δ' H) hnf
    (p1oriRep D In h322 N hT k' δ' hor) (p1oriRep_a D In h322 N hT k' δ' hor) htg.1 htg.2
    (p1inr_smLoc D In h322 N hT k' δ') (p1ori_carried D In h322 N hT k' δ' hor)

end Gen

/-! ## 2. The normal forms, transversality and general position on the family -/

/-- **The normal forms of the zeros, transversality and general position for `p1bw13Nodal` on a
family `F : P1FinFam`**, for every `In`, `h322`, `hT`, `k'`, `δ'`, with no further input
(`p1orie_nodalOnto`, `p1oric_nodalNF`, `p1orie_trGP`). -/
theorem p1fin_nf_trGP (F : P1FinFam) (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In))
    (hT : P1GBTrans F.D In h322 (p1gbAllB (p1bw13Nodal F.CF In h322 F.hrN F.hrT F.hrC))
      (p1gbAllG (p1bw13Nodal F.CF In h322 F.hrN F.hrT F.hrC))) (k' : ℕ) (δ' : ℝ) :
    P1InpNF F.D In h322 (p1bw13Nodal F.CF In h322 F.hrN F.hrT F.hrC) hT k' δ' ∧
      P1OrieTrGP F.D In h322 (p1bw13Nodal F.CF In h322 F.hrN F.hrT F.hrC) hT k' δ' := by
  have hnod := p1orie_nodalOnto In h322 F.hrN F.hrT F.hrC hT k' δ' F.rad5 F.rad4 F.rCnear
    F.r10 F.r01 F.d10 F.far F.tcovE
  have hnf : P1InpNF F.D In h322 (p1bw13Nodal F.CF In h322 F.hrN F.hrT F.hrC) hT k' δ' :=
    (p1inq_nf_iff F.D In h322 _ hT k' δ').2 ⟨p1mob_smNear F.D In h322 _ hT k' δ',
      p1oric_nodalNF In h322 F.hrN F.hrT F.hrC F.rad4 (p1orid_oricHol F.CF In h322 F.hrC) hT k'
        δ'⟩
  exact ⟨hnf, p1orie_trGP F.D In h322 _ hT k' δ' hnf hnod⟩

/-- **The stabilization points of the chart on the chain of `F` lie at `e₀`, `e₁`.** -/
theorem p1fin_sig (F : P1FinFam) : P1gcSig F.D.CC := by
  obtain ⟨e, h⟩ := F.sig
  exact p1gc_sig_of_eq (C := F.D.CC) e h

/-! ## 3. The open inputs on the transitions are consequences of the memoir statements -/

section Wit

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The five nodal parts follow from the transition inputs** `P1G2TransIn D` (the fields
`off*` of the memoir's transition maps, restricted to the points over `a = 0`). -/
theorem p1fin_nodalParts_of (In : P1G2TransIn D) :
    (∀ s j j', j < j' → P1g2NNZero D s j j') ∧ (∀ s j s' j', P1g10NCZero D s j s' j') ∧
      (∀ j j', j < j' → P1g2TTZero D j j') ∧ (∀ j s j', P1g2TCZero D j s j') ∧
      ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero D s j s' j' :=
  ⟨fun s j j' h => ((p1g2_offNN_iff D s j j').1 (In.offNN s j j' h)).1,
    fun s j s' j' q hq hV _ => In.offNC s j s' j' q hq hV,
    fun j j' h => ((p1g2_offTT_iff D j j').1 (In.offTT j j' h)).1,
    fun j s j' => ((p1g2_offTC_iff D j s j').1 (In.offTC j s j')).1,
    fun s j s' j' h q hq hV _ => In.offCC s j s' j' h q hq hV⟩

/-- **The field `nodal` of `P1G2Proper` follows from Theorem 3.22** (Hausdorff and proper chart
family) for the transition data of `In`. -/
theorem p1fin_nodal_of (In : P1G2TransIn D) (h : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) :
    ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i →
      ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
        T4gClosedOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i') U :=
  (p1g2_proper_of_theorem_3_22 D In h).nodal

end Wit

/-! ## 4. The transition inputs, Theorem 3.22 and the nodal data on the family -/

section Fam

variable (F : P1FinFam)
  (hNN : ∀ s j j', j < j' → P1g2NNZero F.D s j j')
  (hNC : ∀ s j s' j', P1g10NCZero F.D s j s' j')
  (hTT : ∀ j j', j < j' → P1g2TTZero F.D j j')
  (hTC : ∀ j s j', P1g2TCZero F.D j s j')
  (hCC : ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero F.D s j s' j')
  (nodal : ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi F.D i).O, o ∉ p1g2V F.D i →
    ∃ U : Set (p1g2Psi F.D i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedOff (p1g2Psi F.D i) (p1g2Psi F.D i') (p1g2V F.D i') U)

include hNN hNC hTT hTC hCC in
/-- **The transition inputs on `F`** (`p1g10_transIn`): `csmInv` from `p1g2_csmInv`, the charts at
glued points from `P1FinFam.charts`, and the five nodal parts. -/
theorem p1fin_transIn : P1G2TransIn F.D :=
  p1g10_transIn F.D (p1g2_csmInv F.D F.sig) F.charts hNN hNC hTT hTC hCC

include nodal in
/-- **Theorem 3.22 on `F`** (`p1g2_theorem_3_22`, `p1prop11_proper_of_nodal`): from the field
`nodal` of `P1G2Proper`. -/
theorem p1fin_h322 :
    Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D (p1fin_transIn F hNN hNC hTT hTC hCC)) :=
  p1g2_theorem_3_22 F.D _ (p1prop11_proper_of_nodal F.D F.mid F.sig nodal)

/-- **The nodal data on `F`**: `p1bw13Nodal`. -/
def p1finNN :
    P1GBNodal F.D (p1fin_transIn F hNN hNC hTT hTC hCC)
      (p1fin_h322 F hNN hNC hTT hTC hCC nodal) :=
  p1bw13Nodal F.CF _ _ F.hrN F.hrT F.hrC

local notation "IN" => p1fin_transIn F hNN hNC hTT hTC hCC
local notation "H322" => p1fin_h322 F hNN hNC hTT hTC hCC nodal
local notation "NN" => p1finNN F hNN hNC hTT hTC hCC nodal

variable
  (hT : P1GBTrans F.D (p1fin_transIn F hNN hNC hTT hTC hCC)
    (p1fin_h322 F hNN hNC hTT hTC hCC nodal) (p1gbAllB (p1finNN F hNN hNC hTT hTC hCC nodal))
    (p1gbAllG (p1finNN F hNN hNC hTT hTC hCC nodal)))
  (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR (NN)
local notation "FB" => p1gbFb F.D (IN) (H322) hT
local notation "H39" => p1gb_proposition_3_39 F.D (IN) (H322) hT
local notation "IV" => p1gbFibRep F.D (IN) (H322) hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom F.D (IN) (H322) hT (C0) k' δ'
local notation "CV" => p1gbCover F.D (IN) (H322) hT
local notation "CR" => p1gb_crProps F.D (IN) (H322) hT (C0) k' δ'
local notation "EV" => p1inp_evaluation F.D (IN) (H322)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
the polyfold of every covering family `F : P1FinFam` (inhabited: `p1fin_nonempty`), with the
transition inputs `p1fin_transIn`, Theorem 3.22 `p1fin_h322`, the nodal data `p1finNN` and the
orientation `p1oriRep` of `P1OriModel`.  The inputs are exactly:

* the five nodal parts of the transitions `hNN`, `hNC`, `hTT`, `hTC`, `hCC` (`P1g2NNZero`,
  `P1g10NCZero`, `P1g2TTZero`, `P1g2TCZero`, `P1g10CCZero`);
* the field `nodal` of `P1G2Proper` (closedness of the overlaps of meeting nodal charts);
* the bundle transitions `hT : P1GBTrans`;
* the orientation on the model `hor : P1OriModel`;
* the nodal compactness input `hN : P1InvNodal` (`exN` near the small diagonal, `contN`,
  `contT`, `contC`).

Everything else is proved: the normal forms, transversality and general position
(`p1fin_nf_trGP`), the compactness families (`p1fin_value_of`), the graph charts of the smooth
sheet, `ho`, `hcar`. -/
theorem memoir_theorem_1_12_p1_main (τD : P1DiscData)
    (hor : P1OriModel F.D (IN) (H322) (NN) hT k' δ')
    (hN : P1InvNodal F.D (IN) (H322) (NN) hT k' δ') :
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1oriRep F.D (IN) (H322) (NN) hT k' δ' hor) (gwEv (EV) (CV)) τD 1 ∧
      (1 : ℝ) ≠ 0 := by
  obtain ⟨hnf, htg⟩ := p1fin_nf_trGP F (IN) (H322) hT k' δ'
  exact p1fin_value_of F.D (IN) (H322) (NN) hT k' δ' τD F.NF F.far F.tcovV (p1fin_sig F)
    F.ccov hnf htg hor hN

end Fam

end GWMemoir
