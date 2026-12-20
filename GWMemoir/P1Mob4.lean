import GWMemoir.P1Mob2
import GWMemoir.P1Mob3

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the zeros of the nodal summands at every
gluing parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
the polyfold of a family `D : P1GData2` with `P1GBNodal` and `P1GBTrans` (`GWMemoir.P1Inp2`).

A point of a nodal summand `N_{s,j}`, `T_j`, `C_{s,j}` is a gluing parameter (`|a| < a₁ ≤ 1/2`,
`|a₁|, |a₂| < 1/2` on the corner charts) and a section of norm below the radius of the chart.
The holomorphic chart objects are in normal form for every gluing parameter once the section is
small (`p1mob3_N_nf_all`, `p1mob3_T_nf_all`, `p1mob3_C_nf_all`), with a radius depending only on
the centre of the chart (`p1mob4RadN`, `p1mob4RadT`, `p1mob4RadC`).  So on a family whose nodal
charts have radii below these (`P1Mob4Rad`), every zero of a nodal summand whose object is
holomorphic is in normal form, whatever its chart norm:

* `P1Mob4Rad D`: `rN s j`, `rT j`, `rC s j` below the radii of the normal forms;
  `p1mob4_rad_nil`: it holds when there is no nodal chart;
* `P1Mob4Hol`: the objects of the zeros of the nodal summands are holomorphic;
  **`p1mob4_hol_of_cont`**: it holds when their `∂̄_J` is continuous (the field `hz1` of
  `P1GBNodal`, `p1inq_hol`); `p1mob4_hol_nil`;
* **`p1mob4_nodalNF`**: `P1InqNodalNF` from `P1Mob4Rad` and `P1Mob4Hol`;
* **`memoir_theorem_1_12_p1_mob4`**: `memoir_theorem_1_12_p1_mob` with `P1InqNodalNF` replaced
  by `P1Mob4Rad D` and `P1Mob4Hol`.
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

/-! ## 1. The radii of the normal forms -/

section Rad

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

/-- **The radius of the normal forms of the ghost-bubble chart of the stratum `s` at `c`**
(`p1mob3_N_nf_all`). -/
def p1mob4RadN (s : Fin 3) (c : p1Conf3) : ℝ :=
  Classical.choose (p1mob3_N_nf_all hA δ h0 hmono hD s c)

lemma p1mob4RadN_pos (s : Fin 3) (c : p1Conf3) : 0 < p1mob4RadN hA δ h0 hmono hD s c :=
  (Classical.choose_spec (p1mob3_N_nf_all hA δ h0 hmono hD s c)).1

lemma p1mob4RadN_spec (s : Fin 3) (c : p1Conf3) {hG : GlueCharts A}
    {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {rc : ℝ}
    (h : P1NFRad hA δ h0 hmono hD c rc) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ rc)
    (hx : ‖x.1.2‖ < p1mob4RadN hA δ h0 hmono hD s c) (hhol : (p1nfObj s h x).IsHolomorphic jStd) :
    P1ClsNF (p1nfObj s h x) ∨ P1ClsDNF (p1nfObj s h x) :=
  (Classical.choose_spec (p1mob3_N_nf_all hA δ h0 hmono hD s c)).2 h x hx hhol

/-- **The radius of the normal forms of the chart at `D₁₂₃` at `c`** (`p1mob3_T_nf_all`). -/
def p1mob4RadT (c : p1Conf3) : ℝ :=
  Classical.choose (p1mob3_T_nf_all hA δ h0 hmono hD c)

lemma p1mob4RadT_pos (c : p1Conf3) : 0 < p1mob4RadT hA δ h0 hmono hD c :=
  (Classical.choose_spec (p1mob3_T_nf_all hA δ h0 hmono hD c)).1

lemma p1mob4RadT_spec (c : p1Conf3) {hG : GlueCharts A} {hσ : P1NSigDisc A}
    {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {l κ : ℂ} (h : P1TripLam l κ) {rc : ℝ}
    (hR : P1NFRad hA δ h0 hmono hD c rc) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ rc)
    (hx : ‖x.1.2‖ < p1mob4RadT hA δ h0 hmono hD c)
    (hhol : (p1TripObjF h hR x).IsHolomorphic jStd) :
    P1ClsNF (p1TripObjF h hR x) ∨ P1ClsDNF (p1TripObjF h hR x) :=
  (Classical.choose_spec (p1mob3_T_nf_all hA δ h0 hmono hD c)).2 h hR x hx hhol

end Rad

/-- **The radius of the normal forms of the corner chart `C` with the Möbius map `M_κ`**
(`p1mob3_C_nf_all`). -/
def p1mob4RadC (C : NTChart chain3 ntCentre3) (κ : p1Conf3) : ℝ :=
  Classical.choose (p1mob3_C_nf_all C κ)

lemma p1mob4RadC_pos (C : NTChart chain3 ntCentre3) (κ : p1Conf3) : 0 < p1mob4RadC C κ :=
  (Classical.choose_spec (p1mob3_C_nf_all C κ)).1

lemma p1mob4RadC_spec (C : NTChart chain3 ntCentre3) (κ : p1Conf3) {rc : ℝ}
    (hR : P1coRad C κ rc) {β : ℝ → ℝ} (hβ : IsCutoff β) (q : p1coO C rc) (m : Fin 3)
    (hx : ‖q.1.2‖ < p1mob4RadC C κ) (hhol : (p1CObjF hR hβ q (p1cdTau m)).IsHolomorphic jStd) :
    P1ClsNF (p1CObjF hR hβ q (p1cdTau m)) ∨ P1ClsDNF (p1CObjF hR hβ q (p1cdTau m)) :=
  (Classical.choose_spec (p1mob3_C_nf_all C κ)).2 hR hβ q m hx hhol

/-- **The radii of the nodal charts of `D` lie below the radii of the normal forms.** -/
def P1Mob4Rad {nN nT nC : ℕ} (D : P1GData2 nN nT nC) : Prop :=
  (∀ s j, D.rN s j ≤ p1mob4RadN D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s (D.cN s j)) ∧
  (∀ j, D.rT j ≤ p1mob4RadT (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
    (D.cT j)) ∧
  ∀ s j, D.rC s j ≤ p1mob4RadC D.CC (D.κC s j)

/-- **`P1Mob4Rad` holds when there is no nodal chart.** -/
theorem p1mob4_rad_nil (D : P1GData2 0 0 0) : P1Mob4Rad D :=
  ⟨fun _ j => j.elim0, fun j => j.elim0, fun _ j => j.elim0⟩

/-! ## 2. The normal forms on the nodal summands -/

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
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)

/-- **The objects of the zeros of the nodal summands are holomorphic.** -/
def P1Mob4Hol : Prop :=
  ∀ x ∈ ZS, x.1.down ≠ .sm → (LB x).IsHolomorphic jStd

/-- **`P1Mob4Hol` from the continuity of `∂̄_J` at the zeros of the nodal summands** (the field
`hz1` of `P1GBNodal`, `p1inq_hol`). -/
theorem p1mob4_hol_of_cont
    (hc : ∀ (i : P1GIdx nN nT nC), i ≠ .sm → ∀ x : (p1g2Psi D i).O,
      (⟨ULift.up i, x⟩ : (SA).Obj) ∈ ZS →
      IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 i).obj x)).u
        (((p1gbLabel D).obj ((p1gbΨ D In h322 i).obj x)).dbar jStd)) :
    P1Mob4Hol D In h322 N hT k' δ' := by
  rintro ⟨⟨i⟩, x⟩ hz hi
  exact p1inq_hol D In h322 N hT k' δ' hi x hz (hc i hi x hz)

/-- **`P1InqNodalNF` from the radii and the holomorphy of the zeros**: on a family whose nodal
charts have radii below the radii of the normal forms, every zero of a nodal summand whose object
is holomorphic is in normal form (`p1mob4RadN_spec`, `p1mob4RadT_spec`, `p1mob4RadC_spec`: the
section of a chart point has norm below the radius of the chart). -/
theorem p1mob4_nodalNF (hrad : P1Mob4Rad D) (hhol : P1Mob4Hol D In h322 N hT k' δ') :
    P1InqNodalNF D In h322 N hT k' δ' := by
  obtain ⟨hN, hTr, hC⟩ := hrad
  rintro ⟨⟨i⟩, x⟩ hz hi
  have hh := hhol _ hz hi
  cases i with
  | sm => exact absurd rfl hi
  | N s j =>
    exact p1mob4RadN_spec D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s (D.cN s j) (D.hRN s j) x.down
      ((p1to_lt x.down).trans_le (hN s j)) hh
  | T j =>
    exact p1mob4RadT_spec (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
      (D.cT j) (p1tuLam (D.hΛT j) (p1t1In x.down)) (D.hRT j) (p1inqTPt D j x)
      ((p1to_lt _).trans_le (hTr j)) hh
  | C s j =>
    exact p1mob4RadC_spec D.CC (D.κC s j) (D.hRC s j) isCutoff_stdCutoff (p1cuPt x.down) s
      ((p1co_lt _).trans_le (hC s j)) hh

/-- **`P1Mob4Hol` holds for the family with the smooth chart alone** (there is no nodal
summand). -/
theorem p1mob4_hol_nil (D : P1GData2 0 0 0) (In : P1G2TransIn D)
    (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
    (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ) :
    P1Mob4Hol D In h322 N hT k' δ' := by
  rintro ⟨⟨i⟩, z⟩ _ hi
  cases i with
  | sm => exact absurd rfl hi
  | N s j => exact j.elim0
  | T j => exact j.elim0
  | C s j => exact j.elim0

end Nodal

/-! ## 3. Theorem 1.12 with the radii of the nodal charts -/

section FinalMob4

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
the polyfold of a covering family `D : P1GData2` of `p1g2fin_exists_cover`:
`memoir_theorem_1_12_p1_mob` with the normal forms on the nodal summands `P1InqNodalNF`
replaced by the radii `P1Mob4Rad D` of the nodal charts and the holomorphy `P1Mob4Hol` of the
objects of the zeros of the nodal summands (`p1mob4_nodalNF`). -/
theorem memoir_theorem_1_12_p1_mob4 (τD : P1DiscData)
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
    (hrad : P1Mob4Rad D) (hhol : P1Mob4Hol D (IN) (H322) N hT k' δ')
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
  memoir_theorem_1_12_p1_inp_of_nodal D (IN) (H322) N hT k' δ' τD Θn Θt Θc cont_n cont_t
    cont_c sol_n sol_t sol_c hTn hCn
    ((p1inq_nf_iff D (IN) (H322) N hT k' δ').2
      ⟨p1mob_smNear D (IN) (H322) N hT k' δ',
        p1mob4_nodalNF D (IN) (H322) N hT k' δ' hrad hhol⟩) o ho htr hgp hloc hcar

end FinalMob4

end GWMemoir
