import GWMemoir.P1Inp14

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the nodal input with the zeros over the small
diagonal at a compact set of cross-ratios discharged

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) and
Remark 4.10 (compactness), for the polyfold of a family `D : P1GData2`.

Under `P1InuTCov D K` the charts at `D₁₂₃` give, for every node value `q` and every cross-ratio
`κ ∈ K`, a zero with the values `(q, q, q)` in the normal form `P1ClsTNF λ κ`
(`GWMemoir.p1inu_exT_cov`).  A normal form at `D₁₂₃` with `κ = κ_m(c(a₂))` is a corner normal
form of type `01` (`GWMemoir.p1cls_TNF_C01`), so the existence condition `exC` also holds for
`a₂ ≠ 0` with `κ_m(c(a₂)) ∈ K` (`p1inu_exC_cov`).  For `K = P1cptKRegion ρ` what is left of
`exT` and `exC` are the cross-ratios near `0`, `1`, `∞` and the chains at `a₂ = 0`, reached by
the corner charts over `a₁ = 0`.

## Main results

* **`p1inu_exC_cov`**: `exC` for `a₂ ≠ 0` with `κ_m(c(a₂)) ∈ K`, under `P1InuTCov D K`;
* **`P1InuNodalK K`**: `P1InuNodal` with `exT` only for `κ ∉ K` and `exC` only for `a₂ = 0` or
  `κ_m(c(a₂)) ∉ K`; **`p1inu_nodal_of_K`**: `P1InuNodal` from `P1InuNodalK K` and
  `P1InuTCov D K`; `p1inu_nodalK_of`: `P1InuNodalK K` follows from `P1InuNodal`;
* **`memoir_theorem_1_12_p1_inuK`**: `GWMemoir.memoir_theorem_1_12_p1_inu` with the input
  `P1InuNodalK K` and the hypothesis `P1InuTCov D K` on the family.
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

/-- **`exC` at the cross-ratios of `K`**: under `P1InuTCov D K`, for `a₂ ≠ 0` with
`κ_m(c(a₂)) ∈ K` there is a zero with the values `(q, q, q)` and an object of its class in the
corner normal form `P1ClsC0NF m a₂` at some `b` with `b₂ = q`. -/
theorem p1inu_exC_cov {K : Set ℂ} (hK : P1InuTCov D K) (m i j : Fin 3) (q : S2) (a₂ : ℂ)
    (hz : P1cmCDom i j (q, 0, a₂)) (h0 : a₂ ≠ 0) (hκ : p1clsKap m a₂ ∈ K) :
    ∃ x ∈ ZS, EVc x = (q, q, q) ∧ ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧
      ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsC0NF (LB y) m a₂ b := by
  have ha : ‖a₂‖ < 1 / 2 := hz.2.2
  obtain ⟨l, hl⟩ := p1cls_kap_lam m h0 ha
  have hzT : P1cmTDom i j l (q, 0, p1clsKap m a₂) :=
    ⟨hz.1, by simp only [norm_zero]; norm_num, hl⟩
  obtain ⟨x, hx, hev, y, hy, b, hb, hn⟩ :=
    p1inu_exT_cov D In h322 N hT k' δ' hK i j l q _ hzT hκ
  exact ⟨x, hx, hev, y, hy, b, hb, Or.inr ⟨h0, ha, p1cls_TNF_C01 h0 ha hn⟩⟩

/-- **The nodal part of the compactness input off the region `K`**: `P1InuNodal` with the
existence conditions `exT` asked only for `κ ∉ K` and `exC` only for `a₂ = 0` or
`κ_m(c(a₂)) ∉ K`. -/
structure P1InuNodalK (K : Set ℂ) : Prop where
  exN : ∀ p : S2 × S2 × S2, p ∉ p1Conf3 → ¬ P1cmDiag p → p1inuSpr p < 4 * D.εN →
    ∃ x ∈ ZS, EVc x = p
  exT : ∀ (i j : Fin 3) (l : ℂ) (q : S2) (κ : ℂ) (hz : P1cmTDom i j l (q, 0, κ)), κ ∉ K →
    ∃ x ∈ ZS, EVc x = (q, q, q) ∧ ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧
      ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsTNF (LB y) l κ hz.2.2 b
  exC : ∀ (m i j : Fin 3) (q : S2) (a₂ : ℂ), P1cmCDom i j (q, 0, a₂) →
    (a₂ = 0 ∨ p1clsKap m a₂ ∉ K) →
    ∃ x ∈ ZS, EVc x = (q, q, q) ∧ ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧
      ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsC0NF (LB y) m a₂ b
  contN : ∀ (s m : Fin 3) (z : S2 × S2 × ℂ), P1cmNDom m z → z.2.2 = 0 →
    ContinuousWithinAt (p1insThN D In h322 N hT k' δ' s m) {z | P1cmNDom m z} z
  contT : ∀ (i j : Fin 3) (l : ℂ) (z : S2 × ℂ × ℂ), P1cmTDom i j l z → z.2.1 = 0 →
    ContinuousWithinAt (p1insThT D In h322 N hT k' δ' i j l) {z | P1cmTDom i j l z} z
  contC : ∀ (m i j : Fin 3) (z : S2 × ℂ × ℂ), P1cmCDom i j z → (z.2.1 = 0 ∨ z.2.2 = 0) →
    ContinuousWithinAt (p1insThC D In h322 N hT k' δ' m i j) {z | P1cmCDom i j z} z

/-- **`P1InuNodal` from `P1InuNodalK K`** when the charts at `D₁₂₃` reach every node value and
every cross-ratio of `K` (`p1inu_exT_cov`, `p1inu_exC_cov`). -/
theorem p1inu_nodal_of_K {K : Set ℂ} (hK : P1InuTCov D K)
    (H : P1InuNodalK D In h322 N hT k' δ' K) : P1InuNodal D In h322 N hT k' δ' where
  exN := H.exN
  exT i j l q κ hz := by
    by_cases hκ : κ ∈ K
    · exact p1inu_exT_cov D In h322 N hT k' δ' hK i j l q κ hz hκ
    · exact H.exT i j l q κ hz hκ
  exC m i j q a₂ hz := by
    by_cases h : a₂ ≠ 0 ∧ p1clsKap m a₂ ∈ K
    · exact p1inu_exC_cov D In h322 N hT k' δ' hK m i j q a₂ hz h.1 h.2
    · refine H.exC m i j q a₂ hz ?_
      by_cases h0 : a₂ = 0
      · exact Or.inl h0
      · exact Or.inr fun hκ => h ⟨h0, hκ⟩
  contN := H.contN
  contT := H.contT
  contC := H.contC

/-- **`P1InuNodalK K` is weaker than `P1InuNodal`.** -/
theorem p1inu_nodalK_of {K : Set ℂ} (H : P1InuNodal D In h322 N hT k' δ') :
    P1InuNodalK D In h322 N hT k' δ' K where
  exN := H.exN
  exT i j l q κ hz _ := H.exT i j l q κ hz
  exC m i j q a₂ hz _ := H.exC m i j q a₂ hz
  contN := H.contN
  contT := H.contT
  contC := H.contC

end Nod

section FinalInuK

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
the pairs far from the diagonal (`P1InuFar`) and whose charts at `D₁₂₃` reach every node value
and every cross-ratio of a set `K` (`P1InuTCov D K`); both are met by the family of
`p1inu_exists_cover_K` for every compact `K ⊆ ℂ \ {0, 1}`, e.g. `K = P1cptKRegion ρ`:
`memoir_theorem_1_12_p1_inu` with the zeros over the small diagonal at the cross-ratios of `K`
proved (`p1inu_exT_cov`, `p1inu_exC_cov`); the nodal input is `P1InuNodalK K`. -/
theorem memoir_theorem_1_12_p1_inuK (τD : P1DiscData)
    (hnod : P1InqNodalNF D (IN) (H322) N hT k' δ')
    (NF : P1GBNFit D) (hF : P1InuFar D NF) (K : Set ℂ) (hK : P1InuTCov D K)
    (hN : P1InuNodalK D (IN) (H322) N hT k' δ' K)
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
  memoir_theorem_1_12_p1_inu D hσ hmid offNN offNC offTT offTC offCC smAt nodal N hT k' δ' τD hnod
    NF hF (p1inu_nodal_of_K D (IN) (H322) N hT k' δ' hK hN) o ho htr hgp hcar

end FinalInuK

end GWMemoir
