import GWMemoir.P1Fin1
import GWMemoir.P1OriC9
import GWMemoir.P1GlGl59

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: one covering family with every radius bound
and every coverage condition

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.9, 3.11,
Theorem 3.13 (p. 70), Lemmas 3.14–3.17 and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The covering families of `GWMemoir.p1orie_exists_cover_K2` (transversality and general position),
`GWMemoir.p1inv_exists_cover` (the existence conditions over the small diagonal) and
`GWMemoir.p1g59_exists_cover2` (the charts at glued points) are all built on the tree charts
`p1mob8CT`, `p1mob8CN`, `p1mob8CC` with radius bounds and extra centres.  Here one family carries
all of them: the radius bounds are the minima of those of the three families, the cross-ratios
reached by the charts at `D₁₂₃` are `p1invK D.CC ∪ p1orieK ρ₀`, and the corner centres are those
of `GWMemoir.p1fin_cover_of`.

## Main results

* **`P1FinFam`**: a covering family `D` with its fits `NF`, `TF`, `CF`, the radii of
  `p1bw13Nodal`, `P1Mob4Rad`, `P1Ori5Rad`, the bounds of the far corner zeros, `P1InuFar`,
  `P1InuTCov D (p1orieK ρ₀)`, `P1InuTCov D (p1invK D.CC)`, `P1InvCCov D` and
  `∀ i, P1g10CChartsOne D i`;
* **`p1fin_exists_cover`**: all these conditions on one family; **`p1fin_nonempty`**:
  `Nonempty P1FinFam`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- **The cross-ratios reached by the charts at `D₁₂₃`**: `p1invK` and `p1orieK ρ₀` of the chart
`p1invCC` on the chain, `ρ₀ = p1oricNear p1invCC`. -/
def p1finK : Set ℂ := p1invK p1invCC ∪ p1orieK (p1oricNear p1invCC ntNodeDiscs_centre3)

lemma p1finK_compact : IsCompact p1finK :=
  (p1invK_compact _).union (p1orieK_compact _)

lemma p1finK_zero : (0 : ℂ) ∉ p1finK := fun h =>
  h.elim (p1invK_ne _).1 (p1orieK_zero _)

lemma p1finK_one : (1 : ℂ) ∉ p1finK := fun h =>
  h.elim (p1invK_ne _).2 (p1orieK_one _)

/-- **One covering family with all the radius bounds and coverage conditions**: those of
`p1orie_exists_cover_K2`, `P1InuTCov D (p1invK D.CC)`, `P1InvCCov D` (`p1inv_exists_cover`) and
`∀ i, P1g10CChartsOne D i` (`p1g59_exists_radii`), on the tree charts `p1mob8CT`, `p1mob8CC`. -/
theorem p1fin_exists_cover :
    ∃ (nN nT nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      D.CT = p1mob8CT ∧ D.CC₀ = p1mob8CC ∧
      ∃ (NF : P1GBNFit D) (TF : P1GBTFit D) (_ : P1GBCFit D),
        (∀ s j, D.rN s j ≤ p1bzRadF NF) ∧ (∀ j, D.rT j ≤ p1bwTRad TF) ∧
        (∀ s j, D.rC s j ≤ p1bw12Rad D) ∧ P1Mob4Rad D ∧
        P1Ori5Rad NF ∧ (∀ s j, D.rC s j ≤ p1oricNear D.CC ntNodeDiscs_centre3) ∧
        P1InuFar D NF ∧
        (∀ s j, D.rC s j ≤ p1orieR10 D.CC) ∧ (∀ s j, D.rC s j ≤ p1orieR01 D.CC (D.κC s j)) ∧
        (∀ s j, 4 * D.εN ≤ p1orieD10 D.CC (D.κC s j)) ∧
        P1InuTCov D (p1orieK (p1oricNear D.CC ntNodeDiscs_centre3)) ∧
        P1InuTCov D (p1invK D.CC) ∧ P1InvCCov D ∧ ∀ i, P1g10CChartsOne D i := by
  obtain ⟨gN, hgN, gT, hgT, gC, hgC, HG⟩ := p1g59_exists_radii
  obtain ⟨nN, nT, nC, D, hc1, h2, -, h4, hCT, hCC, NF, TF, CF, hNC, hrN0, hrT0, hrCe0, hF, hTC,
    hCCov, hdC⟩ := p1fin_exists_cover_K p1finK_compact p1finK_zero p1finK_one
      (fun s c => min (p1ori5RhoN s c) gN) (fun s c => lt_min (p1ori5RhoN_pos s c) hgN)
      (fun c => min (p1ori5RhoT c) gT) (fun c => lt_min (p1ori5RhoT_pos c) hgT)
      (fun s c => min (p1orieRhoC s c) gC) (fun s c => lt_min (p1orieRhoC_pos s c) hgC)
      (p1orieD10 (p1gCC p1mob8CC p1mob8CT)) (p1orieD10_pos _)
  have hrN : ∀ s j, D.rN s j ≤ p1ori5RhoN s (D.cN s j) :=
    fun s j => (hrN0 s j).trans (min_le_left _ _)
  have hrT : ∀ j, D.rT j ≤ p1ori5RhoT (D.cT j) := fun j => (hrT0 j).trans (min_le_left _ _)
  have hrCe : ∀ s j, D.rC s j ≤ p1orieRhoC s (D.κC s j) :=
    fun s j => (hrCe0 s j).trans (min_le_left _ _)
  have hG := HG D h4 hCT hCC NF hNC (fun s j => (hrN0 s j).trans (min_le_right _ _))
    (fun j => (hrT0 j).trans (min_le_right _ _)) (fun s j => (hrCe0 s j).trans (min_le_right _ _))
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
  have eCC' : D.CC = p1invCC := by
    change p1gCC D.CC₀ D.CT = _
    rw [hCT, hCC]
  refine ⟨nN, nT, nC, D, hc1, h2, h4, hCT, hCC, NF, TF, CF, p1mob9_rN_bz NF hNC hrN9,
    p1mob9_rT_bw TF hCT hrT9, fun s j => le_min (p1mob9_rC_bw hCT hCC hrC9 s j) ?_,
    ⟨p1mob9_rN_nf NF hCT hNC hrN9, p1mob9_rT_nf hCT hrT9, p1mob9_rC_nf hCT hCC hrC9⟩,
    ⟨fun s j => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩,
      fun s j => ⟨?_, ?_⟩⟩, fun s j => ?_, hF,
    fun s j => ?_, fun s j => ?_, fun s j => ?_, fun q κ hκ => hTC q κ (Or.inr ?_),
    fun q κ hκ => hTC q κ (Or.inl ?_), hCCov, hG⟩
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
  · rw [eCC'] at hκ
    exact hκ

/-- **A covering family with all the radius bounds and coverage conditions used in the assembly
of Theorem 1.12**: the family `D`, its fits, the radii of the nodal data `p1bw13Nodal`, the bounds
of `p1orie_nodalOnto`, the coverage conditions `P1InuFar`, `P1InuTCov`, `P1InvCCov` and the charts
at glued points `P1g10CChartsOne`.  Inhabited by `p1fin_nonempty`. -/
structure P1FinFam where
  /-- The number of ghost-bubble charts at each main component. -/
  nN : ℕ
  /-- The number of charts at `D₁₂₃`. -/
  nT : ℕ
  /-- The number of corner charts at each corner. -/
  nC : ℕ
  /-- The family of charts. -/
  D : P1GData2 nN nT nC
  cover : P1G2Cover D
  mid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)
  sig : ∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e
  /-- The fit of the ghost-bubble charts. -/
  NF : P1GBNFit D
  /-- The fit of the charts at `D₁₂₃`. -/
  TF : P1GBTFit D
  /-- The fit of the corner charts. -/
  CF : P1GBCFit D
  hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF
  hrT : ∀ j, D.rT j ≤ p1bwTRad TF
  hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D
  rad4 : P1Mob4Rad D
  rad5 : P1Ori5Rad NF
  rCnear : ∀ s j, D.rC s j ≤ p1oricNear D.CC ntNodeDiscs_centre3
  far : P1InuFar D NF
  r10 : ∀ s j, D.rC s j ≤ p1orieR10 D.CC
  r01 : ∀ s j, D.rC s j ≤ p1orieR01 D.CC (D.κC s j)
  d10 : ∀ s j, 4 * D.εN ≤ p1orieD10 D.CC (D.κC s j)
  tcovE : P1InuTCov D (p1orieK (p1oricNear D.CC ntNodeDiscs_centre3))
  tcovV : P1InuTCov D (p1invK D.CC)
  ccov : P1InvCCov D
  charts : ∀ i, P1g10CChartsOne D i

/-- **`P1FinFam` is inhabited** (`p1fin_exists_cover`). -/
theorem p1fin_nonempty : Nonempty P1FinFam := by
  obtain ⟨nN, nT, nC, D, hc, hmid, hσ, -, -, NF, TF, CF, hrN, hrT, hrC, h4, h5, hn, hF, h10,
    h01, hd, hE, hV, hCC, hG⟩ := p1fin_exists_cover
  exact ⟨⟨nN, nT, nC, D, hc, hmid, hσ, NF, TF, CF, hrN, hrT, hrC, h4, h5, hn, hF, h10, h01, hd,
    hE, hV, hCC, hG⟩⟩

/-- **A chosen family** with all the conditions of `P1FinFam`. -/
def p1finFam : P1FinFam := Classical.choice p1fin_nonempty

end GWMemoir
