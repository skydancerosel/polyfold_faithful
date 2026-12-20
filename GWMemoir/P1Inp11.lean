import GWMemoir.P1Inp10

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the nodal input with the zeros far from the
diagonal discharged

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) and
Remark 4.10 (compactness), for the polyfold of a family `D : P1GData2` with a fit `NF` of its
ghost-bubble charts.

The existence condition `exN` of `GWMemoir.P1InsNodal` asks for a zero with every configuration
`p` with exactly two equal values.  When the spread `p1inuSpr p` (the distance of the two values)
is at least `4 εN`, the zero is a holomorphic object of a ghost-bubble chart over `a = 0`
(`GWMemoir.p1inu_exN_far`, under `P1InuFar D NF`, which holds for the family of
`GWMemoir.p1inu_exists_cover`).  Below `4 εN` the configurations are reached by the corner charts
over `a₂ = 0`, `a₁ ≠ 0`, and the zeros there are glued maps.

## Main results

* **`P1InuNodal`**: `GWMemoir.P1InsNodal` with `exN` only for spread below `4 εN`;
* **`p1inu_insNodal`**: `P1InsNodal` from `P1InuNodal` and `P1InuFar D NF`;
  `p1inu_nodal_of_ins`: `P1InuNodal` follows from `P1InsNodal` (the input is weaker);
* **`memoir_theorem_1_12_p1_inu`**: `GWMemoir.memoir_theorem_1_12_p1_ins` with the input
  `P1InuNodal` and the hypothesis `P1InuFar D NF` on the family.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Nod

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)

/-- **The nodal part of the compactness input near the diagonal**: `GWMemoir.P1InsNodal` with
the existence condition `exN` asked only for the configurations of spread below `4 εN`. -/
structure P1InuNodal : Prop where
  exN : ∀ p : S2 × S2 × S2, p ∉ p1Conf3 → ¬ P1cmDiag p → p1inuSpr p < 4 * D.εN →
    ∃ x ∈ ZS, EVc x = p
  exT : ∀ (i j : Fin 3) (l : ℂ) (q : S2) (κ : ℂ) (hz : P1cmTDom i j l (q, 0, κ)),
    ∃ x ∈ ZS, EVc x = (q, q, q) ∧ ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧
      ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsTNF (LB y) l κ hz.2.2 b
  exC : ∀ (m i j : Fin 3) (q : S2) (a₂ : ℂ), P1cmCDom i j (q, 0, a₂) →
    ∃ x ∈ ZS, EVc x = (q, q, q) ∧ ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧
      ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsC0NF (LB y) m a₂ b
  contN : ∀ (s m : Fin 3) (z : S2 × S2 × ℂ), P1cmNDom m z → z.2.2 = 0 →
    ContinuousWithinAt (p1insThN D In h322 N hT k' δ' s m) {z | P1cmNDom m z} z
  contT : ∀ (i j : Fin 3) (l : ℂ) (z : S2 × ℂ × ℂ), P1cmTDom i j l z → z.2.1 = 0 →
    ContinuousWithinAt (p1insThT D In h322 N hT k' δ' i j l) {z | P1cmTDom i j l z} z
  contC : ∀ (m i j : Fin 3) (z : S2 × ℂ × ℂ), P1cmCDom i j z → (z.2.1 = 0 ∨ z.2.2 = 0) →
    ContinuousWithinAt (p1insThC D In h322 N hT k' δ' m i j) {z | P1cmCDom i j z} z


/-- **`P1InsNodal` from `P1InuNodal`** when the ghost-bubble charts reach the pairs far from the
diagonal (`P1InuFar D NF`): the configurations of spread at least `4 εN` by `p1inu_exN_far`, the
others and the remaining fields from `P1InuNodal`. -/
theorem p1inu_insNodal (NF : P1GBNFit D) (hF : P1InuFar D NF)
    (H : P1InuNodal D In h322 N hT k' δ') : P1InsNodal D In h322 N hT k' δ' where
  exN p h1 h2 := by
    by_cases hd : 4 * D.εN ≤ p1inuSpr p
    · exact p1inu_exN_far D In h322 N hT k' δ' NF hF h1 h2 hd
    · exact H.exN p h1 h2 (not_le.1 hd)
  exT := H.exT
  exC := H.exC
  contN := H.contN
  contT := H.contT
  contC := H.contC

/-- **`P1InuNodal` is weaker than `P1InsNodal`.** -/
theorem p1inu_nodal_of_ins (H : P1InsNodal D In h322 N hT k' δ') :
    P1InuNodal D In h322 N hT k' δ' where
  exN p h1 h2 _ := H.exN p h1 h2
  exT := H.exT
  exC := H.exC
  contN := H.contN
  contT := H.contT
  contC := H.contC

end Nod

section FinalInu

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
the pairs far from the diagonal (`P1InuFar`, met by the family of `p1inu_exists_cover`):
`memoir_theorem_1_12_p1_ins` with the zeros with two equal values and spread at least `4 εN`
proved (`p1inu_exN_far`); the nodal input is `P1InuNodal`, whose existence condition `exN` is
asked only for spread below `4 εN`. -/
theorem memoir_theorem_1_12_p1_inu (τD : P1DiscData)
    (hnod : P1InqNodalNF D (IN) (H322) N hT k' δ')
    (NF : P1GBNFit D) (hF : P1InuFar D NF) (hN : P1InuNodal D (IN) (H322) N hT k' δ')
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
  memoir_theorem_1_12_p1_ins D hσ hmid offNN offNC offTT offTC offCC smAt nodal N hT k' δ' τD hnod
    (p1inu_insNodal D (IN) (H322) N hT k' δ' NF hF hN) o ho htr hgp hcar

end FinalInu

end GWMemoir
