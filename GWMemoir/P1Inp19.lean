import GWMemoir.P1Inp18

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the existence conditions over the small
diagonal discharged

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) and
Remark 4.10 (compactness), for the polyfold of a family `D : P1GData2`.

On a family whose charts at `D₁₂₃` reach every node value and every cross-ratio of
`K = p1invK D.CC` (`P1InuTCov D K`) and whose corner charts reach every node value
(`P1InvCCov D`), the existence conditions `exT` and `exC` of the nodal input hold
(`GWMemoir.p1inu_exT_cov`, `GWMemoir.p1inu_exC_cov` on `K`, `GWMemoir.p1inv_exT_off`,
`GWMemoir.p1inv_exC_off` off `K`).  The input left is `P1InvNodal`: the zeros near the small
diagonal and the continuity of the classes `Θ` at the nodal parameters.  The family of
`GWMemoir.p1inv_exists_cover` meets all the hypotheses on `D`.

## Main results

* `p1inv_sig`: `P1gcSig D.CC` from the stabilization points of `D.CC₀`;
* **`memoir_theorem_1_12_p1_inv`**: `GWMemoir.memoir_theorem_1_12_p1_inuK` with
  `K = p1invK D.CC`, the hypothesis `P1InvCCov D` and the input `P1InvNodal`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- **The stabilization points of the chart on the chain of a family lie at `e₀`, `e₁`** when
those of `D.CC₀` are `ntSig3`. -/
theorem p1inv_sig {nN nT nC : ℕ} (D : P1GData2 nN nT nC)
    (hσ : ∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) : P1gcSig D.CC := by
  obtain ⟨e, h⟩ := hσ
  exact p1gc_sig_of_eq (C := D.CC) e h

section FinalInv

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

local notation "IN" => p1g2fin_transIn D hσ offNN offNC offTT offTC offCC
local notation "H322" => p1g2_theorem_3_22 D (IN) (p1g2fin_proper D hmid smAt nodal)

variable
  (N : P1GBNodal D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
    (p1g2_theorem_3_22 D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
      (p1g2fin_proper D hmid smAt nodal)))
  (hT : P1GBTrans D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
    (p1g2_theorem_3_22 D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
      (p1g2fin_proper D hmid smAt nodal)) (p1gbAllB N) (p1gbAllG N))
  (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D (IN) (H322) hT
local notation "H39" => p1gb_proposition_3_39 D (IN) (H322) hT
local notation "IV" => p1gbFibRep D (IN) (H322) hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D (IN) (H322) hT (C0) k' δ'
local notation "CV" => p1gbCover D (IN) (H322) hT
local notation "CR" => p1gb_crProps D (IN) (H322) hT (C0) k' δ'
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
the polyfold of a covering family `D : P1GData2` with a fit `NF` whose ghost-bubble charts reach
the pairs far from the diagonal (`P1InuFar`), whose charts at `D₁₂₃` reach every node value and
every cross-ratio of `p1invK D.CC` and whose corner charts reach every node value
(`P1InvCCov D`); all are met by the family of `p1inv_exists_cover`.  The existence conditions
over the small diagonal are proved (`p1inv_nodalK`); the nodal input is `P1InvNodal`. -/
theorem memoir_theorem_1_12_p1_inv (τD : P1DiscData)
    (hnod : P1InqNodalNF D (IN) (H322) N hT k' δ')
    (NF : P1GBNFit D) (hF : P1InuFar D NF) (hK : P1InuTCov D (p1invK D.CC))
    (hC : P1InvCCov D) (hN : P1InvNodal D (IN) (H322) N hT k' δ')
    (o : OrientationRep (dbarSection (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV) (CR)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)) rfl _
      (dbarFunctor_mem_fredholm (CR)).1)
    (htr : IsTransversal (A := (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A)
      (dbarFunctor (FB) (H39) (IV) (HD) (CV))
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A))
    (hgp : IsInGeneralPosition (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A
      (dbarFunctor (FB) (H39) (IV) (HD) (CV))
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A))
    (hcar : P1OrCarried D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
      D.rSm_le_reg (CR) o (p1inpObj D (IN) (H322) N hT)) :
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) o (gwEv (p1inp_evaluation D (IN) (H322)) (CV)) τD 1 ∧ (1 : ℝ) ≠ 0 :=
  memoir_theorem_1_12_p1_inuK D hσ hmid offNN offNC offTT offTC offCC smAt nodal N hT k' δ' τD
    hnod NF hF (p1invK D.CC) hK
    (p1inv_nodalK D (IN) (H322) N hT k' δ' (p1inv_sig D hσ) hC hN) o ho htr hgp hcar

end FinalInv

end GWMemoir
