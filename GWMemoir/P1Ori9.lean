import GWMemoir.P1Ori8
import GWMemoir.P1Ori3
import GWMemoir.P1Mob9

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the orientation from the topology of
the objects isomorphic to the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for the
polyfold of a family `D : P1GData2` whose radii are below the radii of the zeros and of the normal
forms (the family of `p1mob9_exists_cover`), with the nodal data `p1bwNodal` (from
`P1BWCGlued`).

`memoir_theorem_1_12_p1_ori` with: the normal forms `P1InpNF` from `P1Mob4Rad D` and the
holomorphy of the nodal zeros (`p1mob7_hol`, as in `memoir_theorem_1_12_p1_mob9`), and the
orientation `P1OriModel` from `P1Ori8Top` and the star shape of the sets `Λ_j`
(`p1ori8_model`).

## Main results

* **`memoir_theorem_1_12_p1_ori9`**: the value `1` with the orientation `p1oriRep` of
  `p1ori8_model`; the inputs beyond those of `memoir_theorem_1_12_p1_mob9` without `o, ho, htr,
  hgp, hcar` are `P1OriNodalOnto` (the nodal linearizations onto at the zeros outside the smooth
  normal form), `P1Ori8Top` and the star shape of the sets `Λ_j`.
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

section FinalOri9

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)
  (hσ : ∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e)
  (hmid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0))
  (offNN : ∀ s j j', j < j' →
    P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) (p1g2V D (.N s j)))
  (offNC : ∀ s j s' j',
    P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')) (p1g2V D (.N s j)))
  (offTT : ∀ j j', j < j' →
    P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) (p1g2V D (.T j)))
  (offTC : ∀ j s j', P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) (p1g2V D (.T j)))
  (offCC : ∀ s j s' j', P1g2CLt s j s' j' →
    P1gScLocOff (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) (p1g2V D (.C s j)))
  (smAt : ∀ i, i ≠ .sm → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i → ∃ U : Set (p1g2Psi D i).O,
    IsOpen U ∧ o ∈ U ∧ T4gClosedAt (p1g2Psi D i) (p1g2Psi D .sm) U)
  (nodal : ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i →
    ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i') U)
  {NF : P1GBNFit D} {TF : P1GBTFit D} {CF : P1GBCFit D}
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bwCRad D)

local notation "IN" => p1g2fin_transIn D hσ offNN offNC offTT offTC offCC
local notation "H322" => p1g2_theorem_3_22 D (IN) (p1g2fin_proper D hmid smAt nodal)

variable
  (hgl : P1BWCGlued CF (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
    (p1g2_theorem_3_22 D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
      (p1g2fin_proper D hmid smAt nodal)))
  (hT : P1GBTrans D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
    (p1g2_theorem_3_22 D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
      (p1g2fin_proper D hmid smAt nodal))
    (p1gbAllB (p1bwNodal (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
      (p1g2_theorem_3_22 D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
        (p1g2fin_proper D hmid smAt nodal)) hrN hrT hrC hgl))
    (p1gbAllG (p1bwNodal (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
      (p1g2_theorem_3_22 D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
        (p1g2fin_proper D hmid smAt nodal)) hrN hrT hrC hgl)))
  (k' : ℕ) (δ' : ℝ)

local notation "NN" => p1bwNodal (IN) (H322) hrN hrT hrC hgl
local notation "C0" => p1gbAll_chartCR (NN)
local notation "FB" => p1gbFb D (IN) (H322) hT
local notation "H39" => p1gb_proposition_3_39 D (IN) (H322) hT
local notation "IV" => p1gbFibRep D (IN) (H322) hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D (IN) (H322) hT (C0) k' δ'
local notation "CV" => p1gbCover D (IN) (H322) hT
local notation "CR" => p1gb_crProps D (IN) (H322) hT (C0) k' δ'
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)
local notation "EV" => p1inp_evaluation D (IN) (H322)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
a family `D : P1GData2` whose radii are below the radii of the zeros and of the normal forms (the
family of `p1mob9_exists_cover`), for the nodal data `p1bwNodal`: the orientation is `p1oriRep`
of `p1ori8_model` (from `P1Ori8Top` and the star shape of the sets `Λ_j`), the normal forms of the
zeros come from `P1Mob4Rad D` and `p1mob7_hol`, and transversality and general position from
`P1OriNodalOnto` (`memoir_theorem_1_12_p1_ori`). -/
theorem memoir_theorem_1_12_p1_ori9 (hrad : P1Mob4Rad D) (τD : P1DiscData)
    (Θn : Fin 3 → Fin 3 → S2 × S2 × ℂ → (SA).X.OrbitSpace)
    (Θt : Fin 3 → Fin 3 → ℂ → S2 × ℂ × ℂ → (SA).X.OrbitSpace)
    (Θc : Fin 3 → Fin 3 → Fin 3 → S2 × ℂ × ℂ → (SA).X.OrbitSpace)
    (cont_n : ∀ s m, ContinuousOn (Θn s m) {z | P1cmNDom m z})
    (cont_t : ∀ i j l, ContinuousOn (Θt i j l) {z | P1cmTDom i j l z})
    (cont_c : ∀ m i j, ContinuousOn (Θc m i j) {z | P1cmCDom i j z})
    (sol_n : ∀ s m z, P1cmNDom m z → ∃ x ∈ ZS, (SA).X.π x = Θn s m z ∧
        p1cptNP s (EVc x) = p1cmNTrip m z)
    (sol_t : ∀ i j l z, P1cmTDom i j l z → ∃ x ∈ ZS, (SA).X.π x = Θt i j l z ∧
        EVc x = p1cmTCfg i j l z)
    (sol_c : ∀ m i j z, P1cmCDom i j z → ∃ x ∈ ZS, (SA).X.π x = Θc m i j z ∧
        p1cptCP m (EVc x) = p1cmCTrip i j z)
    (hTn : ∀ (i j : Fin 3) (l : ℂ) (q : S2) (κ : ℂ) (hz : P1cmTDom i j l (q, 0, κ)),
      ∃ y : (SA).Obj, (SA).X.π y = Θt i j l (q, 0, κ) ∧
        ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsTNF (LB y) l κ hz.2.2 b)
    (hCn : ∀ (m i j : Fin 3) (q : S2) (a₂ : ℂ), P1cmCDom i j (q, 0, a₂) →
      ∃ y : (SA).Obj, (SA).X.π y = Θc m i j (q, 0, a₂) ∧
        ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsC0NF (LB y) m a₂ b)
    (hloc : P1InpSmLoc D (IN) (H322) (NN) hT k' δ')
    (hnod : P1OriNodalOnto (NN))
    (hst : ∀ j, StarConvex ℝ (D.κT j) (D.ΛT j))
    (htop : P1Ori8Top D (IN) (H322) (NN) hT) :
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1oriRep D (IN) (H322) (NN) hT k' δ' (p1ori8_model D (IN) (H322) (NN) hT k' δ'
      hst htop)) (gwEv (EV) (CV)) τD 1 ∧ (1 : ℝ) ≠ 0 :=
  memoir_theorem_1_12_p1_ori D hσ hmid offNN offNC offTT offTC offCC smAt nodal (NN) hT k' δ'
    τD Θn Θt Θc cont_n cont_t cont_c sol_n sol_t sol_c hTn hCn
    ((p1inq_nf_iff D (IN) (H322) (NN) hT k' δ').2
      ⟨p1mob_smNear D (IN) (H322) (NN) hT k' δ',
        p1mob4_nodalNF D (IN) (H322) (NN) hT k' δ' hrad
          (p1mob7_hol (IN) (H322) hrN hrT hrC hgl hT k' δ')⟩)
    hloc hnod (p1ori8_model D (IN) (H322) (NN) hT k' δ' hst htop)

end FinalOri9

end GWMemoir
