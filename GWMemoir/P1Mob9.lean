import GWMemoir.P1Mob7
import GWMemoir.P1Mob8
import GWMemoir.P1GlGl18

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, on a covering family with every radius bound

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.9, 3.11,
Theorem 3.13 (p. 70) and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The radius bounds used so far on the nodal charts depend only on the chosen tree charts
`p1mob8CT`, `p1mob8CN`, `p1mob8CC` and on the centres of the charts:

* on `N_{s,j}`: the radius of the zeros `p1bzRad` of the tree chart (`GWMemoir.p1bz_exists_cover`),
  the radii of the normal forms `p1mob4RadN` (`GWMemoir.P1Mob4Rad`), a radius of `P1g18Rad`
  (`GWMemoir.p1g19_exists_cover`): `p1mob9RhoN`;
* on `T_j`: `p1mob4RadT` and `p1bzRad` of `D.CT` (`GWMemoir.p1bwTRad`): `p1mob9RhoT`;
* on `C_{s,j}`: `p1mob4RadC` and `p1bwRad` of `D.CC` (`GWMemoir.p1bwCRad`): `p1mob9RhoC`.

So one application of `GWMemoir.p1mob8_exists_cover` gives all of them at once:

* **`p1mob9_exists_cover`**: for every `nT` a family `D : P1GData2 nN nT nC` with the conclusions
  of `GWMemoir.p1bc_exists_cover`, fits `NF`, `TF`, `CF`, and `rN s j ≤ p1bzRadF NF`,
  `rT j ≤ p1bwTRad TF`, `rC s j ≤ p1bwCRad D`, `P1Mob4Rad D`, `P1g18Rad … (rN s j)`;
* **`memoir_theorem_1_12_p1_mob9`**: `memoir_theorem_1_12_p1_mob4` for the nodal data
  `p1bwNodal`, with the holomorphy `P1Mob4Hol` proved (`GWMemoir.p1mob7_hol`) and the radii
  `P1Mob4Rad D`, `rN s j ≤ p1bzRadF NF`, `rT j ≤ p1bwTRad TF`, `rC s j ≤ p1bwCRad D` as
  hypotheses on the family, all met by the family of `p1mob9_exists_cover`; it keeps the other
  inputs of `memoir_theorem_1_12_p1_mob4` and the corner zeros over `(a₁, a₂) ≠ 0`
  (`P1BWCGlued`);
* `p1mob9_cover_sat`: the hypotheses on the family of `memoir_theorem_1_12_p1_mob9` hold for the
  family of `p1mob9_exists_cover`.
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

/-! ## 1. The chosen tree charts -/

lemma p1mob9_hs0N : ∀ o, p1mob8CN.A.s0 o = 1 := p1gb10_chart.choose_spec.1

lemma p1mob9_h1N : ∀ j, (ntA2 p1mob8CN).s0 j = 1 := p1gb10_chart.choose_spec.2.1

lemma p1mob9_hLN : p1mob8CN.L = p1NLoc := p1gb10_chart.choose_spec.2.2.2.1

lemma p1mob9_hT1 : ∀ j, (ntA2 p1mob8CT).s0 j = 1 := p1nb_D123.choose_spec.1

lemma p1mob9_hs0T : ∀ o, p1mob8CT.A.s0 o = 1 := fun o => p1mob9_hT1 o

lemma p1mob9_hLT : p1mob8CT.L = p1NLoc := p1nb_D123.choose_spec.2.2.1

lemma p1mob9_hLC : (p1gCC p1mob8CC p1mob8CT).L = p1NLoc := by
  obtain ⟨-, hL, -⟩ := p1corner_exists_chart.choose_spec
  exact hL

lemma p1mob9_hA : IsStdNeck (ntA2 p1mob8CN) := p1nb_isStdNeck p1mob8CN

lemma p1mob9_hDN : P1NDense p1mob9_hA p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono :=
  p1n_dense p1mob9_hA p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono (p1nb_glueCharts p1mob8CN)
    p1mob8CT.hδ p1mob8CT.hδ0

/-- **A radius of `P1g18Rad`** on the chosen charts (`GWMemoir.p1g18_exists_rad`). -/
def p1mob9R18 : ℝ :=
  (p1g18_exists_rad p1mob9_hA p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono p1mob9_hDN p1mob9_h1N).choose

lemma p1mob9R18_pos : 0 < p1mob9R18 :=
  (p1g18_exists_rad p1mob9_hA p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono p1mob9_hDN
    p1mob9_h1N).choose_spec.1

lemma p1mob9R18_spec :
    P1g18Rad p1mob9_hA p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono p1mob9_hDN p1mob9R18 :=
  (p1g18_exists_rad p1mob9_hA p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono p1mob9_hDN
    p1mob9_h1N).choose_spec.2

/-! ## 2. The radius bounds -/

/-- **The bound on the radii of the ghost-bubble charts** at the centre `c`, for the stratum
`s`: `p1mob4RadN`, `p1bzRad` of the tree chart, `p1mob9R18`. -/
def p1mob9RhoN (s : Fin 3) (c : p1Conf3) : ℝ :=
  min (p1mob4RadN p1mob9_hA p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono p1mob9_hDN s c)
    (min (p1bzRad p1mob8CN p1mob9_hLN p1mob9_hs0N) p1mob9R18)

lemma p1mob9RhoN_pos (s : Fin 3) (c : p1Conf3) : 0 < p1mob9RhoN s c :=
  lt_min (p1mob4RadN_pos _ _ _ _ _ _ _) (lt_min (p1bzRad_pos _ _ _) p1mob9R18_pos)

/-- **The bound on the radii of the charts at `D₁₂₃`** at the centre `c`: `p1mob4RadT` and
`p1bzRad` of the chart at `D₁₂₃`. -/
def p1mob9RhoT (c : p1Conf3) : ℝ :=
  min (p1mob4RadT (p1nb_isStdNeck p1mob8CT) p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
    (p1nb_dense p1mob8CT) c) (p1bzRad p1mob8CT p1mob9_hLT p1mob9_hs0T)

lemma p1mob9RhoT_pos (c : p1Conf3) : 0 < p1mob9RhoT c :=
  lt_min (p1mob4RadT_pos _ _ _ _ _ _) (p1bzRad_pos _ _ _)

/-- **The bound on the radii of the corner charts** at the centre `c`: `p1mob4RadC` and
`p1bwRad` of the corner chart. -/
def p1mob9RhoC (_ : Fin 3) (c : p1Conf3) : ℝ :=
  min (p1mob4RadC (p1gCC p1mob8CC p1mob8CT) c)
    (p1bwRad (p1gCC p1mob8CC p1mob8CT) ntNodeDiscs_centre3
      (ntCapBall_p1NLoc _ p1mob9_hLC _))

lemma p1mob9RhoC_pos (s : Fin 3) (c : p1Conf3) : 0 < p1mob9RhoC s c :=
  lt_min (p1mob4RadC_pos _ _) (p1bwRad_pos _ _ _)

/-! ## 3. The bounds of a family on the chosen charts -/

lemma p1mob9_bzRad_congr {C C' : NTChart sphTree2 ntCentre2} (e : C = C') (hL : C.L = p1NLoc)
    (hs : ∀ o, C.A.s0 o = 1) (hL' : C'.L = p1NLoc) (hs' : ∀ o, C'.A.s0 o = 1) :
    p1bzRad C hL hs = p1bzRad C' hL' hs' := by
  subst e; rfl

lemma p1mob9_bwRad_congr {C C' : NTChart chain3 ntCentre3} (e : C = C')
    (hb : NTCapBall C (ntPtdRad C ntNodeDiscs_centre3))
    (hb' : NTCapBall C' (ntPtdRad C' ntNodeDiscs_centre3)) :
    p1bwRad C ntNodeDiscs_centre3 hb = p1bwRad C' ntNodeDiscs_centre3 hb' := by
  subst e; rfl

lemma p1mob9_radN_congr {A A' : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    {CT CT' : NTChart sphTree2 ntCentre2} (eA : A = A') (eC : CT = CT') (hA : IsStdNeck A)
    (hA' : IsStdNeck A') (hD : P1NDense hA CT.δ CT.h0 CT.hmono)
    (hD' : P1NDense hA' CT'.δ CT'.h0 CT'.hmono) (s : Fin 3) (c : p1Conf3) :
    p1mob4RadN hA CT.δ CT.h0 CT.hmono hD s c = p1mob4RadN hA' CT'.δ CT'.h0 CT'.hmono hD' s c := by
  subst eA eC; rfl

lemma p1mob9_radT_congr {CT CT' : NTChart sphTree2 ntCentre2} (eC : CT = CT') (c : p1Conf3) :
    p1mob4RadT (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) c =
      p1mob4RadT (p1nb_isStdNeck CT') CT'.δ CT'.h0 CT'.hmono (p1nb_dense CT') c := by
  subst eC; rfl

lemma p1mob9_g18_congr {A A' : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    {CT CT' : NTChart sphTree2 ntCentre2} (eA : A = A') (eC : CT = CT') (hA : IsStdNeck A)
    (hA' : IsStdNeck A') (hD : P1NDense hA CT.δ CT.h0 CT.hmono)
    (hD' : P1NDense hA' CT'.δ CT'.h0 CT'.hmono) (r : ℝ) :
    P1g18Rad hA CT.δ CT.h0 CT.hmono hD r ↔ P1g18Rad hA' CT'.δ CT'.h0 CT'.hmono hD' r := by
  subst eA eC; rfl

section Bounds

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D) (TF : P1GBTFit D)
  (hCT : D.CT = p1mob8CT) (hCC : D.CC₀ = p1mob8CC) (hNC : NF.C = p1mob8CN)

include hNC in
lemma p1mob9_A_eq : D.A = ntA2 p1mob8CN := NF.hA.trans (by rw [hNC])

include hNC in
lemma p1mob9_rN_bz (hr : ∀ s j, D.rN s j ≤ p1mob9RhoN s (D.cN s j)) (s : Fin 3) (j : Fin nN) :
    D.rN s j ≤ p1bzRadF NF :=
  ((hr s j).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq
    (p1mob9_bzRad_congr hNC.symm _ _ _ _)

include hCT hNC in
lemma p1mob9_rN_nf (hr : ∀ s j, D.rN s j ≤ p1mob9RhoN s (D.cN s j)) (s : Fin 3) (j : Fin nN) :
    D.rN s j ≤ p1mob4RadN D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s (D.cN s j) :=
  ((hr s j).trans (min_le_left _ _)).trans_eq
    (p1mob9_radN_congr (p1mob9_A_eq NF hNC).symm hCT.symm _ _ _ _ _ _)

include hCT hNC in
lemma p1mob9_rN_g18 (hr : ∀ s j, D.rN s j ≤ p1mob9RhoN s (D.cN s j)) (s : Fin 3) (j : Fin nN) :
    P1g18Rad D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (D.rN s j) :=
  (p1mob9_g18_congr (p1mob9_A_eq NF hNC).symm hCT.symm _ _ _ _ _).1
    (p1mob9R18_spec.mono ((hr s j).trans ((min_le_right _ _).trans (min_le_right _ _))))

include hCT in
lemma p1mob9_rT_bw (hr : ∀ j, D.rT j ≤ p1mob9RhoT (D.cT j)) (j : Fin nT) :
    D.rT j ≤ p1bwTRad TF :=
  ((hr j).trans (min_le_right _ _)).trans_eq (p1mob9_bzRad_congr hCT.symm _ _ _ _)

include hCT in
lemma p1mob9_rT_nf (hr : ∀ j, D.rT j ≤ p1mob9RhoT (D.cT j)) (j : Fin nT) :
    D.rT j ≤ p1mob4RadT (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
      (D.cT j) :=
  ((hr j).trans (min_le_left _ _)).trans_eq (p1mob9_radT_congr hCT.symm _)

include hCT hCC in
lemma p1mob9_CC_eq : D.CC = p1gCC p1mob8CC p1mob8CT := by
  change p1gCC D.CC₀ D.CT = _
  rw [hCC, hCT]

include hCT hCC in
lemma p1mob9_rC_bw (hr : ∀ s j, D.rC s j ≤ p1mob9RhoC s (D.κC s j)) (s : Fin 3) (j : Fin nC) :
    D.rC s j ≤ p1bwCRad D :=
  ((hr s j).trans (min_le_right _ _)).trans_eq
    (p1mob9_bwRad_congr (p1mob9_CC_eq hCT hCC).symm _ _)

include hCT hCC in
lemma p1mob9_rC_nf (hr : ∀ s j, D.rC s j ≤ p1mob9RhoC s (D.κC s j)) (s : Fin 3) (j : Fin nC) :
    D.rC s j ≤ p1mob4RadC D.CC (D.κC s j) := by
  rw [p1mob9_CC_eq hCT hCC]
  exact (hr s j).trans (min_le_left _ _)

end Bounds

/-! ## 4. The covering family with every radius bound -/

/-- **A covering family with every radius bound**: for every `nT` a family
`D : P1GData2 nN nT nC` with the conclusions of `GWMemoir.p1bc_exists_cover`, fits `NF`, `TF`,
`CF`, the radii of the zeros (`rN s j ≤ p1bzRadF NF`, `rT j ≤ p1bwTRad TF`,
`rC s j ≤ p1bwCRad D`), the radii of the normal forms `P1Mob4Rad D`, and `P1g18Rad` at every
radius `rN s j` (`p1mob8_exists_cover` with the bounds `p1mob9RhoN`, `p1mob9RhoT`,
`p1mob9RhoC`). -/
theorem p1mob9_exists_cover (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      ∃ (NF : P1GBNFit D) (TF : P1GBTFit D) (_ : P1GBCFit D),
        (∀ s j, D.rN s j ≤ p1bzRadF NF) ∧ (∀ j, D.rT j ≤ p1bwTRad TF) ∧
        (∀ s j, D.rC s j ≤ p1bwCRad D) ∧ P1Mob4Rad D ∧
        ∀ s j, P1g18Rad D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (D.rN s j) := by
  obtain ⟨nN, nC, D, h1, h2, h3, h4, hCT, hCC, NF, TF, CF, hNC, hrN, hrT, hrC⟩ :=
    p1mob8_exists_cover nT p1mob9RhoN p1mob9RhoN_pos p1mob9RhoT p1mob9RhoT_pos p1mob9RhoC
      p1mob9RhoC_pos
  exact ⟨nN, nC, D, h1, h2, h3, h4, NF, TF, CF, p1mob9_rN_bz NF hNC hrN,
    p1mob9_rT_bw TF hCT hrT, p1mob9_rC_bw hCT hCC hrC,
    ⟨p1mob9_rN_nf NF hCT hNC hrN, p1mob9_rT_nf hCT hrT, p1mob9_rC_nf hCT hCC hrC⟩,
    p1mob9_rN_g18 NF hCT hNC hrN⟩

/-! ## 5. Theorem 1.12 with the radii and the holomorphy of the nodal zeros discharged -/

section FinalMob9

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

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
a family `D : P1GData2` whose radii are below the radii of the zeros and of the normal forms (the
family of `p1mob9_exists_cover`), for the nodal data `p1bwNodal`: `memoir_theorem_1_12_p1_mob4`
with the radii `P1Mob4Rad D` given and the holomorphy `P1Mob4Hol` of the zeros of the nodal
summands proved (`p1mob7_hol`). -/
theorem memoir_theorem_1_12_p1_mob9 (hrad : P1Mob4Rad D) (τD : P1DiscData)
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
    (o : OrientationRep (dbarSection (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV) (CR)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)) rfl _
      (dbarFunctor_mem_fredholm (CR)).1)
    (htr : IsTransversal (A := (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A)
      (dbarFunctor (FB) (H39) (IV) (HD) (CV))
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A))
    (hgp : IsInGeneralPosition (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A
      (dbarFunctor (FB) (H39) (IV) (HD) (CV))
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A))
    (hloc : P1InpSmLoc D (IN) (H322) (NN) hT k' δ')
    (hcar : P1OrCarried D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
      D.rSm_le_reg (CR) o (p1inpObj D (IN) (H322) (NN) hT)) :
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) o (gwEv (EV) (CV)) τD 1 ∧ (1 : ℝ) ≠ 0 :=
  memoir_theorem_1_12_p1_mob4 D hσ hmid offNN offNC offTT offTC offCC smAt nodal (NN) hT k' δ'
    τD Θn Θt Θc cont_n cont_t cont_c sol_n sol_t sol_c hTn hCn hrad
    (p1mob7_hol (IN) (H322) hrN hrT hrC hgl hT k' δ') o ho htr hgp hloc hcar

end FinalMob9

/-- **The hypotheses on the family of `memoir_theorem_1_12_p1_mob9` hold together**: for every
`nT` the family of `p1mob9_exists_cover` has the corner constraints `hσ`, the bound `hmid`, fits
`NF`, `TF`, `CF` with the radii of the zeros, and `P1Mob4Rad D`. -/
theorem p1mob9_cover_sat (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC) (NF : P1GBNFit D) (TF : P1GBTFit D)
      (_ : P1GBCFit D), P1G2Cover D ∧ (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ s j, D.rN s j ≤ p1bzRadF NF) ∧ (∀ j, D.rT j ≤ p1bwTRad TF) ∧
      (∀ s j, D.rC s j ≤ p1bwCRad D) ∧ P1Mob4Rad D := by
  obtain ⟨nN, nC, D, h1, h2, -, h4, NF, TF, CF, hrN, hrT, hrC, hrad, -⟩ := p1mob9_exists_cover nT
  exact ⟨nN, nC, D, NF, TF, CF, h1, h4, h2, hrN, hrT, hrC, hrad⟩

end GWMemoir
