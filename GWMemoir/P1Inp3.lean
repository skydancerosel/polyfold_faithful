import GWMemoir.P1Inp2

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the inputs of `memoir_theorem_1_12_p1_of_nodal`
with the evaluation, the solution family and the solution cover built

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) and
Remark 4.10, for the polyfold of a family `D : P1GData2` (`GWMemoir.P1BunG4`) and for the
covering families of `GWMemoir.P1Glob2Fin`.

Of the inputs `hcs, o, ho, hev, htr, hgp, obj, ha, hb, hcar` of
`memoir_theorem_1_12_p1_of_nodal`:

* `hev` is `p1inp_evaluation`;
* `obj` is `p1inpObj` (`y ↦ (sm, (χ̂⁻¹ ∘ y, 0))`), and `ha` is `p1inp_smFamily` from its local
  part `P1InpSmLoc` (the zeros near `obj y₀` and the graph charts `P1SmChartAt`);
* `hb` is `p1inp_solCover` from the normal forms of the zeros `P1InpNF`;
* `hcs` is `p1_gromovCompactness_of_families` with `p1inp_cptFamilies`: from the ghost-bubble,
  `D₁₂₃` and corner families of `P1CptFamilies` with their continuity and solution fields, the
  normal forms of `Θ_T(q, 0, κ)`, `Θ_C(q, 0, a₂)`, and `P1InpNF` (the smooth family, `uniq`,
  `diag` and the reflection of isomorphisms are built);
* `o`, `ho`, `htr`, `hgp`, `hcar` stay inputs (`hcar` for `obj = p1inpObj`).

## Main results

* **`memoir_theorem_1_12_p1_inp_of_nodal`**: on the polyfold of a family `D` with transition
  inputs, Theorem 3.22, `P1GBNodal` and `P1GBTrans`;
* **`memoir_theorem_1_12_p1_inp`**: on the covering families of `p1g2fin_exists_cover`, with the
  inputs of `memoir_theorem_1_12_p1_fin` reduced as above.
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

/-! ## 1. On the polyfold of a family with the nodal data -/

section Nodal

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
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)
local notation "EV" => p1inp_evaluation D In h322

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
the polyfold of `D` with `P1GBNodal` and `P1GBTrans`: `memoir_theorem_1_12_p1_of_nodal` with
`hev`, `obj`, `hb` built, `ha` from `P1InpSmLoc` and `hcs` from the nodal families of
`P1CptFamilies` and the normal forms of the zeros `P1InpNF`. -/
theorem memoir_theorem_1_12_p1_inp_of_nodal (τD : P1DiscData)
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
    (hnf : P1InpNF D In h322 N hT k' δ')
    (o : OrientationRep (dbarSection (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV) (CR)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)) rfl _
      (dbarFunctor_mem_fredholm (CR)).1)
    (htr : IsTransversal (A := (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A)
      (dbarFunctor (FB) (H39) (IV) (HD) (CV))
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A))
    (hgp : IsInGeneralPosition (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A
      (dbarFunctor (FB) (H39) (IV) (HD) (CV))
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A))
    (hloc : P1InpSmLoc D In h322 N hT k' δ')
    (hcar : P1OrCarried D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
      D.rSm_le_reg (CR) o (p1inpObj D In h322 N hT)) :
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) o (gwEv (EV) (CV)) τD 1 ∧ (1 : ℝ) ≠ 0 :=
  memoir_theorem_1_12_p1_of_nodal D In h322 N hT k' δ' τD
    (p1_gromovCompactness_of_families (CR)
      (p1inp_cptFamilies D In h322 N hT k' δ' Θn Θt Θc cont_n cont_t cont_c sol_n sol_t sol_c
        hTn hCn hnf))
    o ho (EV) htr hgp (p1inpObj D In h322 N hT) (p1inp_smFamily D In h322 N hT k' δ' hloc)
    (p1inp_solCover D In h322 N hT k' δ' hnf) hcar

end Nodal

/-! ## 2. On the covering families -/

section Final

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
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)
local notation "EV" => p1inp_evaluation D (IN) (H322)

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
the polyfold of a covering family `D : P1GData2` of `p1g2fin_exists_cover` (the hypotheses `hσ`,
`hmid`): `memoir_theorem_1_12_p1_fin` with `hev = p1inp_evaluation`, `obj = p1inpObj`,
`hb = p1inp_solCover`, `ha` from its local part `P1InpSmLoc`, and `hcs` from the nodal families
of `P1CptFamilies` and the normal forms of the zeros `P1InpNF`
(`memoir_theorem_1_12_p1_inp_of_nodal`).  The other inputs are those of
`memoir_theorem_1_12_p1_fin`: the transitions off the smooth chart, `smAt`, `nodal`, `N`, `hT`,
and `o`, `ho`, `htr`, `hgp`, `hcar`. -/
theorem memoir_theorem_1_12_p1_inp (τD : P1DiscData)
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
    (hnf : P1InpNF D (IN) (H322) N hT k' δ')
    (o : OrientationRep (dbarSection (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV) (CR)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)) rfl _
      (dbarFunctor_mem_fredholm (CR)).1)
    (htr : IsTransversal (A := (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A)
      (dbarFunctor (FB) (H39) (IV) (HD) (CV))
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A))
    (hgp : IsInGeneralPosition (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A
      (dbarFunctor (FB) (H39) (IV) (HD) (CV))
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A))
    (hloc : P1InpSmLoc D (IN) (H322) N hT k' δ')
    (hcar : P1OrCarried D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
      D.rSm_le_reg (CR) o (p1inpObj D (IN) (H322) N hT)) :
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) o (gwEv (EV) (CV)) τD 1 ∧ (1 : ℝ) ≠ 0 :=
  memoir_theorem_1_12_p1_inp_of_nodal D (IN) (H322) N hT k' δ' τD Θn Θt Θc cont_n cont_t cont_c
    sol_n sol_t sol_c hTn hCn hnf o ho htr hgp hloc hcar

end Final

end GWMemoir
