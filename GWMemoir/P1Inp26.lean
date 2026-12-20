import GWMemoir.P1Inp25
import GWMemoir.P1Fin3

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the continuity of `Θ_N` far from the
diagonal proved

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the charts at a ghost
bubble) and Theorem 1.12 (three marked points, degree 1: compactness).

The nodal compactness input `P1InvNodal` of `memoir_theorem_1_12_p1_main` (`GWMemoir.P1Fin3`)
asks for the continuity `contN` of the classes `Θ_N` at every nodal parameter `(k₀, q₀, 0)`.
Under `P1InuFar` it holds when `d(k₀, q₀) ≥ 4 εN` (`p1inx_contN_far`, `GWMemoir.P1Inp25`): the
ghost-bubble charts reach these configurations, and the points `x_{w(z)}(b(z))` of a chart are
zeros with the configuration of `z`, continuous in `z`.  So `P1InvNodal` reduces to
`P1InxNodal`, in which `contN` is asked only for `d(k₀, q₀) < 4 εN`.

## Main results

* `P1InxNodal`: `P1InvNodal` with `contN` only at the nodal parameters with `d(k₀, q₀) < 4 εN`;
* **`p1inx_invNodal`**: `P1InvNodal` from `P1InxNodal`, `P1InuFar` and `P1InpNF`;
* `p1inx_nodal_of`: `P1InxNodal` from `P1InvNodal` (it asks no more);
* **`memoir_theorem_1_12_p1_main_inv`**: Theorem 1.12 with the value `1` on every
  `F : P1FinFam`, as `memoir_theorem_1_12_p1_main` with `P1InvNodal` replaced by `P1InxNodal`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. The nodal input with `contN` near the diagonal -/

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
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)

/-- **The nodal input with `contN` near the diagonal**: `P1InvNodal` with the continuity of
`Θ_N` asked only at the nodal parameters `(k₀, q₀, 0)` with `d(k₀, q₀) < 4 εN`. -/
structure P1InxNodal : Prop where
  exN : ∀ p : S2 × S2 × S2, p ∉ p1Conf3 → ¬ P1cmDiag p → p1inuSpr p < 4 * D.εN →
    ∃ x ∈ ZS, EVc x = p
  contN : ∀ (s m : Fin 3) (z : S2 × S2 × ℂ), P1cmNDom m z → z.2.2 = 0 →
    dist z.1 z.2.1 < 4 * D.εN →
    ContinuousWithinAt (p1insThN D In h322 N hT k' δ' s m) {z | P1cmNDom m z} z
  contT : ∀ (i j : Fin 3) (l : ℂ) (z : S2 × ℂ × ℂ), P1cmTDom i j l z → z.2.1 = 0 →
    ContinuousWithinAt (p1insThT D In h322 N hT k' δ' i j l) {z | P1cmTDom i j l z} z
  contC : ∀ (m i j : Fin 3) (z : S2 × ℂ × ℂ), P1cmCDom i j z → (z.2.1 = 0 ∨ z.2.2 = 0) →
    ContinuousWithinAt (p1insThC D In h322 N hT k' δ' m i j) {z | P1cmCDom i j z} z

/-- **`P1InvNodal` from `P1InxNodal`**, under `P1InuFar` and the normal forms `P1InpNF`: the
continuity of `Θ_N` far from the diagonal is `p1inx_contN_far`. -/
theorem p1inx_invNodal (NF : P1GBNFit D) (hF : P1InuFar D NF)
    (hnf : P1InpNF D In h322 N hT k' δ') (H : P1InxNodal D In h322 N hT k' δ') :
    P1InvNodal D In h322 N hT k' δ' where
  exN := H.exN
  contN s m z hz ha := by
    by_cases hd : 4 * D.εN ≤ dist z.1 z.2.1
    · exact p1inx_contN_far D In h322 N hT k' δ' NF hnf hF s m hz ha hd
    · exact H.contN s m z hz ha (not_le.1 hd)
  contT := H.contT
  contC := H.contC

/-- **`P1InxNodal` asks no more than `P1InvNodal`.** -/
theorem p1inx_nodal_of (H : P1InvNodal D In h322 N hT k' δ') :
    P1InxNodal D In h322 N hT k' δ' where
  exN := H.exN
  contN s m z hz ha _ := H.contN s m z hz ha
  contT := H.contT
  contC := H.contC

end Gen

/-! ## 2. Theorem 1.12 on the family -/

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
local notation "CV" => p1gbCover F.D (IN) (H322) hT
local notation "CR" => p1gb_crProps F.D (IN) (H322) hT (C0) k' δ'
local notation "EV" => p1inp_evaluation F.D (IN) (H322)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
every covering family `F : P1FinFam`, as `memoir_theorem_1_12_p1_main` with the nodal input
`P1InvNodal` replaced by `P1InxNodal`: the continuity of `Θ_N` at the nodal parameters with
`d(k₀, q₀) ≥ 4 εN` is proved (`p1inx_invNodal`, from `P1FinFam.far` and `p1fin_nf_trGP`).  The
other inputs are those of `memoir_theorem_1_12_p1_main`. -/
theorem memoir_theorem_1_12_p1_main_inv (τD : P1DiscData)
    (hor : P1OriModel F.D (IN) (H322) (NN) hT k' δ')
    (hN : P1InxNodal F.D (IN) (H322) (NN) hT k' δ') :
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1oriRep F.D (IN) (H322) (NN) hT k' δ' hor) (gwEv (EV) (CV)) τD 1 ∧
      (1 : ℝ) ≠ 0 := by
  obtain ⟨hnf, -⟩ := p1fin_nf_trGP F (IN) (H322) hT k' δ'
  exact memoir_theorem_1_12_p1_main F hNN hNC hTT hTC hCC nodal hT k' δ' τD hor
    (p1inx_invNodal F.D (IN) (H322) (NN) hT k' δ' F.NF F.far hnf hN)

end Fam

end GWMemoir
