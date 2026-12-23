import GWMemoir.P1Zb23
import GWMemoir.P1Fin9
import GWMemoir.P1Jc7

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the value for every orientation with the conditions of
`P1OriModel`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); 2021
book, Definition 16.6.5 (p. 739).

`P1zbWit o` (`GWMemoir.P1Zb18`) says that the family `o` of orientations on the model of `W → Z` is
a continuous orientation of `∂̄_J`, invariant under the morphisms, and that over the smooth chart it
is the complex one at the maps `(p, 0)`; `p1zbRep o` is the orientation of the section it gives.
The theorems of `GWMemoir.P1Ori2` and `GWMemoir.P1Fin3` are about the orientation `p1oriRep`, given
by a chosen `o` with these conditions.  Here they are proved for every such `o`.

* `p1na_carried`: `p1zbRep o` is carried from the smooth chart;
* `p1na_value_of`, `p1na_value_fam`: the value `1` for `p1zbRep o`, on a covering family;
* `p1ordT.p1na_value_fam`: the same with the bundle transitions as data.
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

section Gen

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "CV" => p1gbCover D In h322 hT
local notation "CR" => p1gb_crProps D In h322 hT (C0) k' δ'
local notation "SS" => p1inpS hT
local notation "EV" => p1inp_evaluation D In h322

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- The representative of `p1zbRep o` is the model one. -/
theorem p1na_rep_a (o : P1Ori7Or D In h322 N hT k' δ') (h : P1zbWit D In h322 N hT k' δ' o) :
    (p1zbRep D In h322 N hT k' δ' o h).a =
      sectionRepOfFunctor (SS) rfl _ (dbarFunctor_mem_fredholm (CR)).1 :=
  rfl

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`p1zbRep o` is carried from the smooth chart along `p1inpObj`** (`P1OrCarried`), for every `o`
with the conditions of `P1OriModel`. -/
theorem p1na_carried (o : P1Ori7Or D In h322 N hT k' δ') (h : P1zbWit D In h322 N hT k' δ' o) :
    P1OrCarried D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs D.rSm_le_reg (CR)
      (p1zbRep D In h322 N hT k' δ' o h) (p1inpObj D In h322 N hT) := by
  obtain ⟨-, -, osm, hosm, heq⟩ := id h
  intro hfF hsec oo hoo y₀ _
  have e : oo = o := eq_of_heq hoo
  subst e
  have hx : p1inpObj D In h322 N hT y₀ ∈ range (Sigma.mk (ULift.up P1GIdx.sm)) := ⟨_, rfl⟩
  refine ⟨_, _, p1oriL D In h322 N hT, p1ori_hfL D In h322 N hT k' δ', hx, osm,
    p1inpConf y₀, p1ori_hev D In h322 N hT, p1oriL_ϕ D In h322 N hT _, hosm _, fun hs => ?_⟩
  exact heq _ hx hs

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`p1fin_value_of` for every orientation with the conditions of `P1OriModel`.** -/
theorem p1na_value_of (τD : P1DiscData) (NF : P1GBNFit D) (hF : P1InuFar D NF)
    (hK : P1InuTCov D (p1invK D.CC)) (hσ : P1gcSig D.CC) (hC : P1InvCCov D)
    (hnf : P1InpNF D In h322 N hT k' δ') (htg : P1OrieTrGP D In h322 N hT k' δ')
    (o : P1Ori7Or D In h322 N hT k' δ') (h : P1zbWit D In h322 N hT k' δ' o)
    (hN : P1InvNodal D In h322 N hT k' δ') :
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1zbRep D In h322 N hT k' δ' o h) (gwEv (EV) (CV)) τD 1 ∧ (1 : ℝ) ≠ 0 := by
  have H : P1InsNodal D In h322 N hT k' δ' :=
    p1inu_insNodal D In h322 N hT k' δ' NF hF
      (p1inu_nodal_of_K D In h322 N hT k' δ' hK (p1inv_nodalK D In h322 N hT k' δ' hσ hC hN))
  exact memoir_theorem_1_12_p1_inp_of_nodal D In h322 N hT k' δ' τD _ _ _
    (p1ins_cont_n D In h322 N hT k' δ' hnf H) (p1ins_cont_t D In h322 N hT k' δ' hnf H)
    (p1ins_cont_c D In h322 N hT k' δ' hnf H) (p1ins_sol_n D In h322 N hT k' δ' H)
    (p1ins_sol_t D In h322 N hT k' δ' H) (p1ins_sol_c D In h322 N hT k' δ' H)
    (p1ins_hTn D In h322 N hT k' δ' H) (p1ins_hCn D In h322 N hT k' δ' H) hnf
    (p1zbRep D In h322 N hT k' δ' o h) (p1na_rep_a D In h322 N hT k' δ' o h) htg.1 htg.2
    (p1inr_smLoc D In h322 N hT k' δ') (p1na_carried D In h322 N hT k' δ' o h)

end Gen

section Fam

variable (F : P1FinFam) (In : P1G2TransIn F.D) (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In))
  (hT : P1GBTrans F.D In h322 (p1gbAllB (p1bw13Nodal F.CF In h322 F.hrN F.hrT F.hrC))
    (p1gbAllG (p1bw13Nodal F.CF In h322 F.hrN F.hrT F.hrC))) (k' : ℕ) (δ' : ℝ)

local notation "NN" => p1bw13Nodal F.CF In h322 F.hrN F.hrT F.hrC
local notation "C0" => p1gbAll_chartCR (NN)
local notation "FB" => p1gbFb F.D In h322 hT
local notation "H39" => p1gb_proposition_3_39 F.D In h322 hT
local notation "CV" => p1gbCover F.D In h322 hT
local notation "CR" => p1gb_crProps F.D In h322 hT (C0) k' δ'
local notation "EV" => p1inp_evaluation F.D In h322

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The value `1` on a covering family `F`, for every orientation with the conditions of
`P1OriModel`**, given the nodal compactness input `P1InzNodal` (which holds for `P1IjNear F.D`). -/
theorem p1na_value_fam (τD : P1DiscData) (o : P1Ori7Or F.D In h322 (NN) hT k' δ')
    (h : P1zbWit F.D In h322 (NN) hT k' δ' o)
    (hN : P1InzNodal F.D In h322 (NN) hT k' δ' (p1inyFamK F)) :
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1zbRep F.D In h322 (NN) hT k' δ' o h) (gwEv (EV) (CV)) τD 1 ∧
      (1 : ℝ) ≠ 0 := by
  obtain ⟨hnf, htg⟩ := p1fin_nf_trGP F In h322 hT k' δ'
  exact p1na_value_of F.D In h322 (NN) hT k' δ' τD F.NF F.far F.tcovV (p1fin_sig F) F.ccov hnf htg
    o h (p1inx_invNodal F.D In h322 (NN) hT k' δ' F.NF F.far hnf
      (p1iny_inxNodal F.D In h322 (NN) hT k' δ' (p1iny_fam_tcov F) hnf
        (p1inz_inyNodal F.D In h322 (NN) hT k' δ' F.NF F.far (p1iny_fam_tcov F) hnf hN)))

end Fam

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1ord_translate GWMemoir.p1na_value_fam GWMemoir.p1na_rep_a

end GWMemoir
