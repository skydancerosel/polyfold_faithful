import GWMemoir.P1OriC4
import GWMemoir.P1OriC5
import GWMemoir.P1OriC6
import GWMemoir.P1OriC7
import GWMemoir.P1OriC8
import GWMemoir.P1Mob2

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: transversality at the corner zeros far from
the chart centre, by isomorphic zeros over `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
the nodal data `GWMemoir.p1bw13Nodal`; read through the 2021 book, Theorem 15.1.1 (the
linearization along morphisms).

The corner zeros of types `10`, `01` with `‖(a₁, a₂)‖ ≥ ρ₀ = p1oricNear D.CC` (the input
`P1OricCornerFar` of `GWMemoir.p1oric_exists_K`) are handled through isomorphic zeros where the
filling is onto (`P1OrieNodalOnto`, `GWMemoir.p1orie_isTransversal`):

* **type `10`** (`a₁ ≠ 0 = a₂`): the object is a ghost-bubble normal form
  `P1ClsNNF (p1NMain s) c` with `d(c₀, c₂) ≥ dC(κ_{s,j})` (`GWMemoir.p1orie_C10_far`); on a
  family with `4 εN ≤ dC(κ_{s,j})` (`GWMemoir.p1orie_exists_cover_K`), `P1InuFar` gives a zero of
  a ghost-bubble chart over `a = 0` with the same marked values (`p1inu_N_of_mem`), in normal form
  (`P1InqNodalNF`), hence isomorphic (`p1cls_iso_of_nf`), where the filling is onto
  (`p1ori4N_onto`);
* **type `01`** (`a₁ = 0 ≠ a₂`): the object is a corner normal form of type `01`
  (`p1c7_CObjF_nf`), a normal form at `D₁₂₃` with `κ = κ_s(c(a₂)) ∈ p1orieK ρ₀`
  (`GWMemoir.p1orieK_mem`); `P1InuTCov D (p1orieK ρ₀)` gives a zero of a chart `T_j` over `a = 0`
  in the normal form at `D₁₂₃` with the same `κ` and node value (`p1inu_T_obj`), isomorphic
  (`p1cls_iso_T`), where the filling is onto (`p1ori4T_onto`).

## Main results

* `p1orieR10`, `p1orieD10`, `p1orieR01`: the radii and distances of the corner chart;
* `p1orieRhoC`, **`p1orie_exists_cover_K2`**: a covering family with all radii, `4 εN ≤ dC`,
  `P1InuTCov D K` and `P1InuTCov D (p1orieK ρ₀)`;
* **`p1orie_far10`**, **`p1orie_far01`**: the isomorphic zeros at the far corner zeros;
* **`p1orie_nodalOnto`**: `P1OrieNodalOnto (p1bw13Nodal …)` with no named input;
* **`p1orie_exists_K`**: on one covering family, for every `In`, `h322`, `hT`, `k'`, `δ'`:
  `P1OrieNodalOnto`, the normal forms `P1InpNF`, and `(∂̄_J, Λ₀)` transversal and in general
  position (`P1OrieTrGP`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The radii and distances of the corner chart -/

section Rad

variable (C : NTChart chain3 ntCentre3)

/-- The radius of `p1orie_C10_far` for the chart `C`. -/
def p1orieR10 : ℝ := (p1orie_C10_far C).choose

lemma p1orieR10_pos : 0 < p1orieR10 C := (p1orie_C10_far C).choose_spec.1

/-- **The distance of the marked values at the holomorphic objects of type `10` with
`|a₁| ≥ p1oricNear C`**, at the centre `κ` (`p1orie_C10_far`). -/
def p1orieD10 (κ : p1Conf3) : ℝ :=
  ((p1orie_C10_far C).choose_spec.2 κ (p1oricNear_pos C ntNodeDiscs_centre3)).choose

lemma p1orieD10_pos (κ : p1Conf3) : 0 < p1orieD10 C κ :=
  ((p1orie_C10_far C).choose_spec.2 κ (p1oricNear_pos C ntNodeDiscs_centre3)).choose_spec.1

lemma p1orieD10_spec (κ : p1Conf3) {rc : ℝ} (hR : P1coRad C κ rc) {β : ℝ → ℝ} (hβ : IsCutoff β)
    (q : p1coO C rc) (m : Fin 3) (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 = 0)
    (hρ : p1oricNear C ntNodeDiscs_centre3 ≤ ‖q.1.1.1‖) (hx : ‖q.1.2‖ < p1orieR10 C)
    (hhol : (p1CObjF hR hβ q (p1cdTau m)).IsHolomorphic jStd) :
    ∃ c : p1Conf3, P1ClsNNF (p1CObjF hR hβ q (p1cdTau m)) (p1NMain m) c ∧
      p1orieD10 C κ ≤ dist (p1Pt c 0) (p1Pt c 2) :=
  ((p1orie_C10_far C).choose_spec.2 κ (p1oricNear_pos C ntNodeDiscs_centre3)).choose_spec.2
    hR hβ q m h₁ h₂ hρ hx hhol

/-- The radius of the corner normal forms over `a₁ = 0` (`p1c7_CObjF_nf`) at the centre `κ`. -/
def p1orieR01 (κ : p1Conf3) : ℝ := (p1c7_CObjF_nf C κ).choose

lemma p1orieR01_pos (κ : p1Conf3) : 0 < p1orieR01 C κ := (p1c7_CObjF_nf C κ).choose_spec.1

lemma p1orieR01_spec (κ : p1Conf3) {rc : ℝ} (hR : P1coRad C κ rc) {β : ℝ → ℝ} (hβ : IsCutoff β)
    (q : p1coO C rc) (m : Fin 3) (h₁ : q.1.1.1 = 0) (hx : ‖q.1.2‖ < p1orieR01 C κ)
    (hhol : (p1CObjF hR hβ q (p1cdTau m)).IsHolomorphic jStd) :
    ∃ c' : p1Conf3, P1ClsC0NF (p1CObjF hR hβ q (p1cdTau m)) m q.1.1.2 c' :=
  (p1c7_CObjF_nf C κ).choose_spec.2 hR hβ q m h₁ hx hhol

end Rad

/-! ## 2. A covering family with all radii -/

section Cover

/-- **The bound on the radii of the corner charts**: `p1oricRhoC` and the radii `p1orieR10`,
`p1orieR01` of the chosen corner chart. -/
def p1orieRhoC (s : Fin 3) (c : p1Conf3) : ℝ :=
  min (p1oricRhoC s c) (min (p1orieR10 (p1gCC p1mob8CC p1mob8CT))
    (p1orieR01 (p1gCC p1mob8CC p1mob8CT) c))

lemma p1orieRhoC_pos (s : Fin 3) (c : p1Conf3) : 0 < p1orieRhoC s c :=
  lt_min (p1oricRhoC_pos s c) (lt_min (p1orieR10_pos _) (p1orieR01_pos _ _))

/-- **A covering family with all radii** (`p1oric_exists_cover_K` on `p1orie_exists_cover_K`):
for a compact `K ⊆ ℂ \ {0, 1}`, the radii of `p1bw13Nodal`, `P1Mob4Rad`, `P1g18Rad`,
`P1Ori5Rad`, `rC s j ≤ p1oricNear D.CC`, `P1InuFar`, `P1InuTCov D K`, and for the far corner
zeros `rC s j ≤ p1orieR10 D.CC`, `rC s j ≤ p1orieR01 D.CC κ_{s,j}`,
`4 εN ≤ p1orieD10 D.CC κ_{s,j}` and `P1InuTCov D (p1orieK (p1oricNear D.CC))`. -/
theorem p1orie_exists_cover_K2 {K : Set ℂ} (hK : IsCompact K) (h0 : (0 : ℂ) ∉ K)
    (h1 : (1 : ℂ) ∉ K) :
    ∃ (nN nT nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      ∃ (NF : P1GBNFit D) (TF : P1GBTFit D) (_ : P1GBCFit D),
        (∀ s j, D.rN s j ≤ p1bzRadF NF) ∧ (∀ j, D.rT j ≤ p1bwTRad TF) ∧
        (∀ s j, D.rC s j ≤ p1bw12Rad D) ∧ P1Mob4Rad D ∧
        (∀ s j, P1g18Rad D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (D.rN s j)) ∧
        P1Ori5Rad NF ∧ (∀ s j, D.rC s j ≤ p1oricNear D.CC ntNodeDiscs_centre3) ∧
        P1InuFar D NF ∧ P1InuTCov D K ∧
        (∀ s j, D.rC s j ≤ p1orieR10 D.CC) ∧ (∀ s j, D.rC s j ≤ p1orieR01 D.CC (D.κC s j)) ∧
        (∀ s j, 4 * D.εN ≤ p1orieD10 D.CC (D.κC s j)) ∧
        P1InuTCov D (p1orieK (p1oricNear D.CC ntNodeDiscs_centre3)) := by
  set ρ₀ := p1oricNear (p1gCC p1mob8CC p1mob8CT) ntNodeDiscs_centre3 with hρ₀
  have hK' : IsCompact (K ∪ p1orieK ρ₀) := hK.union (p1orieK_compact ρ₀)
  have h0' : (0 : ℂ) ∉ K ∪ p1orieK ρ₀ := fun h => h.elim h0 (p1orieK_zero ρ₀)
  have h1' : (1 : ℂ) ∉ K ∪ p1orieK ρ₀ := fun h => h.elim h1 (p1orieK_one ρ₀)
  obtain ⟨nN, nT, nC, D, hc1, h2, h3, h4, hCT, hCC, NF, TF, CF, hNC, hrN, hrT, hrCe, hF, hTC,
    hdC⟩ := p1orie_exists_cover_K hK' h0' h1' p1ori5RhoN p1ori5RhoN_pos p1ori5RhoT
      p1ori5RhoT_pos p1orieRhoC p1orieRhoC_pos (p1orieD10 (p1gCC p1mob8CC p1mob8CT))
      (p1orieD10_pos _)
  have hrC : ∀ s j, D.rC s j ≤ p1oricRhoC s (D.κC s j) :=
    fun s j => (hrCe s j).trans (min_le_left _ _)
  have hrC5 : ∀ s j, D.rC s j ≤ p1ori5RhoC s (D.κC s j) :=
    fun s j => (hrC s j).trans (min_le_left _ _)
  have hrN9 : ∀ s j, D.rN s j ≤ p1mob9RhoN s (D.cN s j) :=
    fun s j => (hrN s j).trans (min_le_left _ _)
  have hrT9 : ∀ j, D.rT j ≤ p1mob9RhoT (D.cT j) := fun j => (hrT j).trans (min_le_left _ _)
  have hrC9 : ∀ s j, D.rC s j ≤ p1mob9RhoC s (D.κC s j) :=
    fun s j => (hrC5 s j).trans (min_le_left _ _)
  have eCC := p1mob9_CC_eq hCT hCC
  refine ⟨nN, nT, nC, D, hc1, h2, h3, h4, NF, TF, CF, p1mob9_rN_bz NF hNC hrN9,
    p1mob9_rT_bw TF hCT hrT9, fun s j => le_min (p1mob9_rC_bw hCT hCC hrC9 s j) ?_,
    ⟨p1mob9_rN_nf NF hCT hNC hrN9, p1mob9_rT_nf hCT hrT9, p1mob9_rC_nf hCT hCC hrC9⟩,
    p1mob9_rN_g18 NF hCT hNC hrN9, ⟨fun s j => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩,
      fun s j => ⟨?_, ?_⟩⟩, fun s j => ?_, hF, fun q κ hκ => hTC q κ (Or.inl hκ),
    fun s j => ?_, fun s j => ?_, fun s j => ?_, fun q κ hκ => hTC q κ (Or.inr ?_)⟩
  · refine ((hrC s j).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq ?_
    rw [eCC]
  · exact ((hrN s j).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq
      (p1ori5_smN_congr (p1mob9_A_eq NF hNC).symm hCT.symm _ _ _ _)
  · refine ((hrN s j).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq ?_
    rw [hNC]
  · exact ((hrT j).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq
      (p1ori5_smT_congr hCT.symm)
  · refine ((hrT j).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq ?_
    rw [hCT]
  · refine ((hrC5 s j).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq ?_
    rw [eCC]
  · refine ((hrC5 s j).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq ?_
    rw [eCC]
  · refine ((hrC s j).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq ?_
    rw [eCC]
  · refine ((hrCe s j).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq ?_
    rw [eCC]
  · refine ((hrCe s j).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq ?_
    rw [eCC]
  · refine (hdC s j).trans_eq ?_
    rw [eCC]
  · rw [eCC] at hκ
    exact hκ

end Cover

/-! ## 3. The far corner zeros -/

section Far

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  {CF : P1GBCFit D} (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)
  (hT : P1GBTrans D In h322 (p1gbAllB (p1bw13Nodal CF In h322 hrN hrT hrC))
    (p1gbAllG (p1bw13Nodal CF In h322 hrN hrT hrC))) (k' : ℕ) (δ' : ℝ)

local notation "NN" => p1bw13Nodal CF In h322 hrN hrT hrC
local notation "C0" => p1gbAll_chartCR (NN)
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)

/-- The holomorphy of the object at a zero of a corner chart. -/
lemma p1orie_hol (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O)
    (h0 : (NN).g (.C s j) x = 0) :
    (p1CObjF (D.hRC s j) isCutoff_stdCutoff (p1cuPt x.down) (p1cdTau s)).IsHolomorphic jStd := by
  have hd := p1oricC_hz1 In h322 hrC (p1orid_oricHol CF In h322 hrC) s j x h0
  exact fun y => congrFun hd y

include hT k' δ' in
/-- **The far corner zeros of type `10` have an isomorphic zero of a ghost-bubble chart over
`a = 0` with a surjective filling.** -/
theorem p1orie_far10 (hrad : P1Ori5Rad NF) (hrad4 : P1Mob4Rad D)
    (hr10 : ∀ s j, D.rC s j ≤ p1orieR10 D.CC)
    (hd10 : ∀ s j, 4 * D.εN ≤ p1orieD10 D.CC (D.κC s j)) (hF : P1InuFar D NF)
    (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O) (h0 : (NN).g (.C s j) x = 0)
    (h₁ : x.down.1.1.1 ≠ 0) (h₂ : x.down.1.1.2 = 0)
    (hle : p1oricNear D.CC ntNodeDiscs_centre3 ≤ ‖x.down.1.1.1‖) :
    ∃ (i' : P1GIdx nN nT nC) (y : (p1gbΨ D In h322 i').O), i' ≠ P1GIdx.sm ∧ (NN).g i' y = 0 ∧
      Nonempty (((p1g2Psi D i').obj y).1.Iso ((p1g2Psi D (.C s j)).obj x).1) ∧
      (y ∈ (p1gbΨ D In h322 i').P.smoothSet →
        T4zmFillerOnto ((NN).B i').B (fun z => ((NN).B i').lift z ((NN).g i' z)) y) := by
  obtain ⟨hN, -, -⟩ := hrad
  have hx : ‖(p1cuPt x.down).1.2‖ < p1orieR10 D.CC := (p1co_lt _).trans_le (hr10 s j)
  obtain ⟨c, hc, hdc⟩ := p1orieD10_spec D.CC (D.κC s j) (D.hRC s j) isCutoff_stdCutoff
    (p1cuPt x.down) s h₁ h₂ hle hx (p1orie_hol In h322 hrN hrT hrC s j x h0)
  set s' := p1NMain s with hs'
  obtain ⟨j', hj'⟩ := hF (p1Pt c 0) (p1Pt c 2) ((hd10 s j).trans hdc) s'
  obtain ⟨y, hY, hya, hev⟩ := p1inu_N_of_mem D In h322 (NN) hT k' δ' NF s' j' hj'
  set X : (SA).Obj := ⟨ULift.up (.C s j), x⟩ with hX
  have hcX : P1ClsNNF (LB X) s' c := hc
  have hevX : p1cptNP s' (EVc X) = (p1Pt c 0, p1Pt c 2, p1Pt c 2) := by
    obtain ⟨hm, hg⟩ := p1cls_NNF_val hcX
    exact Prod.ext hm (Prod.ext (hg 0) (hg 1))
  have he : p1cmObjEv (LB ⟨ULift.up (.N s' j'), y⟩) = p1cmObjEv (LB X) :=
    p1cm_NP_injective s' (hev.trans hevX.symm)
  have hnfY : P1ClsNF (LB ⟨ULift.up (.N s' j'), y⟩) := by
    rcases p1oric_nodalNF In h322 hrN hrT hrC hrad4 (p1orid_oricHol CF In h322 hrC) hT k' δ'
      _ hY (by simp) with h | h
    · exact h
    · exfalso
      have hd := p1cls_DNF_diag h
      rw [he] at hd
      exact p1cls_nf_not_diag (Or.inr ⟨s', c, hcX⟩) hd
  obtain ⟨f⟩ := p1cls_iso_of_nf hnfY (Or.inr ⟨s', c, hcX⟩) he
  have hg : p1gbAllG (NN) (.N s' j') y = 0 := (p1inp_zero_iff D In h322 (NN) hT k' δ' _).1 hY
  refine ⟨.N s' j', y, by simp, hg, ⟨f⟩, fun hys => ?_⟩
  exact p1ori4N_onto NF In h322 (p1ori5Near_spec (NF.hmain fun _ => ntcE_smooth NF.C)) s' j'
    y hys hya ((p1bz_norm_lt In h322 s' j' y).trans_le (hN s' j').2) hg

include hT k' δ' in
/-- **The far corner zeros of type `01` have an isomorphic zero of a chart `T_j` over `a = 0`
with a surjective filling.** -/
theorem p1orie_far01 (hrad : P1Ori5Rad NF)
    (hr01 : ∀ s j, D.rC s j ≤ p1orieR01 D.CC (D.κC s j))
    (hTC : P1InuTCov D (p1orieK (p1oricNear D.CC ntNodeDiscs_centre3)))
    (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O) (h0 : (NN).g (.C s j) x = 0)
    (h₁ : x.down.1.1.1 = 0) (h₂ : x.down.1.1.2 ≠ 0)
    (hle : p1oricNear D.CC ntNodeDiscs_centre3 ≤ ‖x.down.1.1.2‖) :
    ∃ (i' : P1GIdx nN nT nC) (y : (p1gbΨ D In h322 i').O), i' ≠ P1GIdx.sm ∧ (NN).g i' y = 0 ∧
      Nonempty (((p1g2Psi D i').obj y).1.Iso ((p1g2Psi D (.C s j)).obj x).1) ∧
      (y ∈ (p1gbΨ D In h322 i').P.smoothSet →
        T4zmFillerOnto ((NN).B i').B (fun z => ((NN).B i').lift z ((NN).g i' z)) y) := by
  obtain ⟨-, hTr, -⟩ := hrad
  have hx : ‖(p1cuPt x.down).1.2‖ < p1orieR01 D.CC (D.κC s j) :=
    (p1co_lt _).trans_le (hr01 s j)
  obtain ⟨c', hc'⟩ := p1orieR01_spec D.CC (D.κC s j) (D.hRC s j) isCutoff_stdCutoff
    (p1cuPt x.down) s h₁ hx (p1orie_hol In h322 hrN hrT hrC s j x h0)
  rcases hc' with ⟨hz, -⟩ | ⟨ha0, ha, hC01⟩
  · exact absurd hz h₂
  have hκ := p1orieK_mem (p1oricNear_pos D.CC ntNodeDiscs_centre3) s ha0 hle ha
  obtain ⟨j', hκj, hq⟩ := hTC (p1Pt c' 2) _ hκ
  obtain ⟨hw, hz, e2⟩ := hq
  obtain ⟨hY, hTY⟩ := p1inu_T_obj D In h322 (NN) hT k' δ' j' hκj hw hz
  set y := p1inuTPt j' hκj hw hz with hy
  have hb : p1Pt (p1intQ (D.cT j') (p1inuPT (p1intHit (D.cT j') (p1Pt (D.cT j') 0,
      p1Pt c' 2)))) 2 = p1Pt c' 2 := by
    rw [p1intQ_pt, p1inuPT_pt2]; exact e2
  obtain ⟨l, hl⟩ := p1cls_kap_lam s ha0 ha
  have hTX : P1ClsTNF (LB (⟨ULift.up (.C s j), x⟩ : (SA).Obj)) l (p1clsKap s _) hl c' :=
    p1cls_C01_T hl hC01
  obtain ⟨f⟩ := p1cls_iso_T hTY hTX hb
  have hg : p1gbAllG (NN) (.T j') y = 0 := (p1inp_zero_iff D In h322 (NN) hT k' δ' _).1 hY
  refine ⟨.T j', y, by simp, hg, ⟨f⟩, fun hys => ?_⟩
  exact p1ori4T_onto TF In h322 (p1ori5Near_spec (TF.hmain fun _ => ntcE_smooth D.CT)) j' y
    hys rfl (((p1bwT_mem In h322 j' y).2.2).trans_le (hTr j').2) hg

include hT k' δ' in
/-- **A surjective filling at an isomorphic nodal zero, for the nodal data `p1bw13Nodal`**, with
no named input: as in `p1oric_nodalOnto` the filling is onto at the nodal zeros over `a = 0`, at
the corner zeros of types `10`, `01` with `‖(a₁, a₂)‖ < p1oricNear D.CC`, and the other nodal zeros
are in the smooth normal form; the far corner zeros of types `10`, `01` have isomorphic zeros
with a surjective filling (`p1orie_far10`, `p1orie_far01`). -/
theorem p1orie_nodalOnto (hrad : P1Ori5Rad NF) (hrad4 : P1Mob4Rad D)
    (hrC' : ∀ s j, D.rC s j ≤ p1oricNear D.CC ntNodeDiscs_centre3)
    (hr10 : ∀ s j, D.rC s j ≤ p1orieR10 D.CC)
    (hr01 : ∀ s j, D.rC s j ≤ p1orieR01 D.CC (D.κC s j))
    (hd10 : ∀ s j, 4 * D.εN ≤ p1orieD10 D.CC (D.κC s j)) (hF : P1InuFar D NF)
    (hTC : P1InuTCov D (p1orieK (p1oricNear D.CC ntNodeDiscs_centre3))) :
    P1OrieNodalOnto (NN) := by
  have hrad' := hrad
  obtain ⟨hN, hT', hC⟩ := hrad'
  intro i hi x hx h0 hnf
  cases i with
  | sm => exact absurd rfl hi
  | N s j =>
    refine ⟨.N s j, x, hi, h0, ⟨StableMap.Iso.refl _⟩, fun _ => ?_⟩
    have hd := p1mob6_hz1 In h322 hrN s j x h0
    have hxr := p1bz_norm_lt In h322 s j x
    by_cases ha0 : x.down.1.1 = 0
    · exact p1ori4N_onto NF In h322 (p1ori5Near_spec (NF.hmain fun _ => ntcE_smooth NF.C)) s j
        x hx ha0 (hxr.trans_le (hN s j).2) h0
    · exfalso
      obtain ⟨p, hp⟩ := (p1mob3_N_nf D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN).choose_spec.2 s
        (D.hRN s j) x.down ha0 (hxr.trans_le (hN s j).1) (fun y => congrFun hd y)
      exact hnf p hp
  | T j =>
    refine ⟨.T j, x, hi, h0, ⟨StableMap.Iso.refl _⟩, fun _ => ?_⟩
    have hd := p1mob7T_hz1 In h322 hrT j x h0
    have hxr : ‖x.down.1.2‖ < D.rT j := (p1bwT_mem In h322 j x).2.2
    by_cases ha0 : x.down.1.1.2 p1nbJ = 0
    · exact p1ori4T_onto TF In h322 (p1ori5Near_spec (TF.hmain fun _ => ntcE_smooth D.CT)) j
        x hx ha0 (hxr.trans_le (hT' j).2) h0
    · exfalso
      obtain ⟨p, hp⟩ := (p1mob3_T_nf (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono
        (p1nb_dense D.CT)).choose_spec.2 (p1tuLam (D.hΛT j) (p1t1In x.down)) (D.hRT j)
        (p1inqTPt D j x) ha0 ((p1to_lt _).trans_le (hT' j).1) (fun y => congrFun hd y)
      exact hnf p hp
  | C s j =>
    have hxr := p1bwC_norm_lt In h322 s j x
    by_cases ha0 : x.down.1.1 = 0
    · exact ⟨.C s j, x, hi, h0, ⟨StableMap.Iso.refl _⟩, fun _ =>
        p1ori4C_onto CF In h322 (p1ori5Near_spec (CF.hmain fun _ => ntcE_smooth D.CC)) s j
          x hx ha0 (hxr.trans_le (hC s j).2) h0⟩
    · by_cases h12 : x.down.1.1.1 = 0 ∨ x.down.1.1.2 = 0
      · by_cases hlt : ‖x.down.1.1‖ < p1oricNear D.CC ntNodeDiscs_centre3
        · have hη := hxr.trans_le (hrC' s j)
          have hr : ‖x.down.1‖ < p1oricNear D.CC ntNodeDiscs_centre3 := by
            rw [Prod.norm_def]; exact max_lt hlt hη
          exact ⟨.C s j, x, hi, h0, ⟨StableMap.Iso.refl _⟩, fun _ =>
            p1oricC_onto CF In h322 (p1oricNear_spec (CF.hmain fun _ => ntcE_smooth D.CC)) s j
              x hx hr h0⟩
        · have hle := not_lt.1 hlt
          by_cases h₁ : x.down.1.1.1 = 0
          · have h₂ : x.down.1.1.2 ≠ 0 := fun h₂ => ha0 (Prod.ext h₁ h₂)
            have hle' : p1oricNear D.CC ntNodeDiscs_centre3 ≤ ‖x.down.1.1.2‖ := by
              rw [Prod.norm_def, h₁, norm_zero, max_eq_right (norm_nonneg _)] at hle
              exact hle
            exact p1orie_far01 In h322 hrN hrT hrC hT k' δ' hrad hr01 hTC s j x h0 h₁ h₂ hle'
          · have h₂ : x.down.1.1.2 = 0 := h12.resolve_left h₁
            have hle' : p1oricNear D.CC ntNodeDiscs_centre3 ≤ ‖x.down.1.1.1‖ := by
              rw [Prod.norm_def, h₂, norm_zero, max_eq_left (norm_nonneg _)] at hle
              exact hle
            exact p1orie_far10 In h322 hrN hrT hrC hT k' δ' hrad hrad4 hr10 hd10 hF s j x h0 h₁
              h₂ hle'
      · exfalso
        push Not at h12
        have hd := (p1bw10_glued11 CF In h322 hrC s j x h12.1 h12.2).2
          (p1bwC_eta_smooth_of_zero CF In h322 s j x h0) h0
        obtain ⟨p, hp⟩ := (p1mob3_C11_nf D.CC).choose_spec.2 (D.hRC s j) isCutoff_stdCutoff
          (p1cuPt x.down) (p1cdTau s) h12.1 h12.2 ((p1co_lt _).trans_le (hC s j).1)
          (fun y => congrFun hd y)
        exact hnf p hp

end Far

/-! ## 4. Transversality and general position on one covering family -/

/-- **Transversality and general position for `p1bw13Nodal` on one covering family, with no named
input**: for a compact `K ⊆ ℂ \ {0, 1}` a family `D` (`p1orie_exists_cover_K2`, on the charts of
`p1orie_cover2_of`) with `P1Mob4Rad D`, `P1InuFar D NF`, `P1InuTCov D K` and the radii of
`p1bw13Nodal`, such that for every `In`, `h322`, `hT`, `k'`, `δ'`: `P1OrieNodalOnto`, the normal
forms `P1InpNF` (`p1mob_smNear`, `GWMemoir.p1orid_exists_K`), and `(∂̄_J, Λ₀)` transversal and in
general position on the model (`P1OrieTrGP`, `GWMemoir.p1orie_trGP`). -/
theorem p1orie_exists_K {K : Set ℂ} (hK : IsCompact K) (h0 : (0 : ℂ) ∉ K) (h1 : (1 : ℂ) ∉ K) :
    ∃ (nN nT nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      ∃ (NF : P1GBNFit D) (TF : P1GBTFit D) (CF : P1GBCFit D)
        (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
        (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D), P1Mob4Rad D ∧
        (∀ s j, P1g18Rad D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (D.rN s j)) ∧
        P1InuFar D NF ∧ P1InuTCov D K ∧
        ∀ (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
          (hT : P1GBTrans D In h322 (p1gbAllB (p1bw13Nodal CF In h322 hrN hrT hrC))
            (p1gbAllG (p1bw13Nodal CF In h322 hrN hrT hrC))) (k' : ℕ) (δ' : ℝ),
          P1OrieNodalOnto (p1bw13Nodal CF In h322 hrN hrT hrC) ∧
          P1InpNF D In h322 (p1bw13Nodal CF In h322 hrN hrT hrC) hT k' δ' ∧
          P1OrieTrGP D In h322 (p1bw13Nodal CF In h322 hrN hrT hrC) hT k' δ' := by
  obtain ⟨nN, nT, nC, D, h1', h2, h3, h4, NF, TF, CF, hrN, hrT, hrC, hrad4, h18, hrad, hrC',
    hF, hTC, hr10, hr01, hd10, hTC'⟩ := p1orie_exists_cover_K2 hK h0 h1
  refine ⟨nN, nT, nC, D, h1', h2, h3, h4, NF, TF, CF, hrN, hrT, hrC, hrad4, h18, hF, hTC,
    fun In h322 hT k' δ' => ?_⟩
  have hnod : P1OrieNodalOnto (p1bw13Nodal CF In h322 hrN hrT hrC) :=
    p1orie_nodalOnto In h322 hrN hrT hrC hT k' δ' hrad hrad4 hrC' hr10 hr01 hd10 hF hTC'
  have hnf : P1InpNF D In h322 (p1bw13Nodal CF In h322 hrN hrT hrC) hT k' δ' :=
    (p1inq_nf_iff D In h322 _ hT k' δ').2 ⟨p1mob_smNear D In h322 _ hT k' δ',
      p1oric_nodalNF In h322 hrN hrT hrC hrad4 (p1orid_oricHol CF In h322 hrC) hT k' δ'⟩
  exact ⟨hnod, hnf, p1orie_trGP D In h322 _ hT k' δ' hnf hnod⟩

end GWMemoir
