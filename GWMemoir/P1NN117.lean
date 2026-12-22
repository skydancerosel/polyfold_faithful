import GWMemoir.P1NN116
import GWMemoir.P1Fin4

/-!
# The nodal part of the transitions between two ghost-bubble charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58) and
Proposition 3.39 (p. 94).

* **`p1ng1_NNZero`**: `P1g2NNZero D s j j'` for all `s, j, j'`, when the radii of the ghost-bubble
  charts satisfy `r_{s,j} ≤ R(c_{s,j})` for a radius function `R` (`GWMemoir.P1ng1Rad`);
* `p1ng1_exists_rhoN`: one radius function for all families on the chosen tree charts;
* **`p1ng1_exists_fam`**: a family `P1FinFam` whose radii satisfy any given positive bounds that
  depend on the centres;
* **`p1ng1_exists_fam_NN`**: such a family with `P1g2NNZero F.D s j j'` for all `s, j, j'`;
* `p1ng1_lift_NN`: at every point over `a = 0` of the overlap of two ghost-bubble charts, the
  two lifts with all of their data.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. `P1g2NNZero` from the radii -/

section Zero

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- The radius function for the ghost-bubble charts of `D`. -/
abbrev P1ng1RadD (R : p1Conf3 → ℝ) : Prop :=
  P1ng1Rad D.hA D.hDN D.hG D.hσ isCutoff_stdCutoff R

/-- **The nodal part of the transitions between two ghost-bubble charts.** -/
theorem p1ng1_NNZero {R : p1Conf3 → ℝ} (hR : P1ng1RadD D R)
    (hr : ∀ s j, D.rN s j ≤ R (D.cN s j)) (s : Fin 3) (j j' : Fin nN) :
    P1g2NNZero D s j j' := by
  intro q hq _ ha
  haveI := p1g2_hG D (.N s j)
  haveI := p1g2_hG D (.N s j')
  exact p1ng1_scLocAt s (D.hRN s j) (D.hSN s j) (D.hRN s j') (D.hSN s j') D.h1 _ _ hR (hr s j)
    (hr s j') hq ha

/-- **The two lifts with their data** at a point over `a = 0` of the overlap of `N_{s,j}` and
`N_{s,j'}`. -/
theorem p1ng1_lift_NN {R : p1Conf3 → ℝ} (hR : P1ng1RadD D R)
    (hr : ∀ s j, D.rN s j ≤ R (D.cN s j)) {s : Fin 3} {j j' : Fin nN}
    {q : (p1g2Psi D (.N s j)).O} {q' : (p1g2Psi D (.N s j')).O} (ha : q.down.1.1 = 0)
    (hiso : Nonempty (StableMap.Iso ((p1g2Psi D (.N s j)).obj q).1
      ((p1g2Psi D (.N s j')).obj q').1)) :
    q'.down.1.1 = 0 ∧
    ∃ (c₁ : p1Conf3) (x₁ : (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN) 0) (Q₁ Q₂ : S2)
      (h₁ : ℂ × ℂ → ℂ) (ρ₁ : ℝ) (Z₁ : E2 → ℂ)
      (v₁ : (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN) 0 → E2)
      (V₁ : Set (((ScBanach.const ℂ).prod (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)) 0))
      (F₁ : ((ScBanach.const ℂ).prod (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)) 0 →
        ((ScBanach.const ℂ).prod (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)) 0)
      (h₂ : ℂ × ℂ → ℂ) (ρ₂ : ℝ) (Z₂ : E2 → ℂ)
      (v₂ : (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN) 0 → E2)
      (V₂ : Set (((ScBanach.const ℂ).prod (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)) 0))
      (F₂ : ((ScBanach.const ℂ).prod (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)) 0 →
        ((ScBanach.const ℂ).prod (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)) 0),
      P1ng1Lift D.hA D.hDN D.hG D.hσ isCutoff_stdCutoff (D.cN s j) c₁ univ q.down.1.2 x₁ h₁
        (nodeU_chart Q₁) ρ₁ Z₁ v₁ V₁ F₁ ∧
      P1ng1Lift D.hA D.hDN D.hG D.hσ isCutoff_stdCutoff c₁ (D.cN s j') {x | ‖x‖ < D.rN s j'}
        x₁ q'.down.1.2 h₂ (nodeU_chart Q₂) ρ₂ Z₂ v₂ V₂ F₂ := by
  have hm := (mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
    isCutoff_stdCutoff).1 q.down.2
  have hm' := (mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
    isCutoff_stdCutoff).1 q'.down.2
  obtain ⟨f⟩ := id hiso
  have ha' : q'.down.1.1 = 0 :=
    (p1nn_iso_zero_iff_zero s (D.hRN s j) (D.hRN s j') q.down q'.down f).1 ha
  obtain ⟨Q, hQ0, hQ2, hrel⟩ :=
    (p1nn_iso_zero_iff s (D.hRN s j) (D.hRN s j') q.down q'.down ha ha').1 hiso
  exact ⟨ha', hR.2 _ _ _ _ Q hQ0 hQ2 (hm.2.2.trans_le (hr s j)) (hm'.2.2.trans_le (hr s j'))
    ⟨fun y => hrel (Sum.inl y), fun y => hrel (Sum.inr y)⟩ {x | ‖x‖ < D.rN s j'}
    (isOpen_lt continuous_norm continuous_const) hm'.2.2⟩

end Zero

/-! ## 2. The radius function on the chosen charts -/

/-- **One radius function for all families on the chosen tree charts.** -/
theorem p1ng1_exists_rhoN : ∃ R : p1Conf3 → ℝ, (∀ c, 0 < R c) ∧
    ∀ {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (NF : P1GBNFit D), D.CT = p1mob8CT →
      NF.C = p1mob8CN → P1ng1RadD D R := by
  have hδ : p1mob8CT.δ = nodeWeights := p1nb_D123.choose_spec.2.2.2.2.1
  have hs1 : ∀ j, (ntA2 p1mob8CN).s0 j = 1 := p1gb10_chart.choose_spec.2.1
  have hW : ∃ κw Dw, P1ndtWt p1mob8CT.δ κw Dw := ⟨_, _, by rw [hδ]; exact p1ndtWt_nodeWeights⟩
  obtain ⟨κw, Dw, hW⟩ := hW
  have hδ2 : ∀ m, p1mob8CT.δ m < 2 * Real.pi := by rw [hδ]; exact nodeWeights_spec.2.2
  by_cases H : GlueCharts (ntA2 p1mob8CN) ∧ P1NSigDisc (ntA2 p1mob8CN)
  · obtain ⟨R, hR⟩ := p1ng1_exists_rad p1mob9_hA p1mob9_hDN H.1 H.2 isCutoff_stdCutoff
      p1mob8CT.hδ0 hδ2 hW hs1
    refine ⟨R, hR.1, fun D NF hCT hNC => ?_⟩
    have key : ∀ {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
        {CT : NTChart sphTree2 ntCentre2} (hA : IsStdNeck A) (hD : P1NDense hA CT.δ CT.h0 CT.hmono)
        (hG : GlueCharts A) (hσ : P1NSigDisc A), A = ntA2 p1mob8CN → CT = p1mob8CT →
        P1ng1Rad hA hD hG hσ isCutoff_stdCutoff R := by
      rintro _ _ hA hD hG hσ rfl rfl
      exact hR
    exact key D.hA D.hDN D.hG D.hσ (p1mob9_A_eq NF hNC) hCT
  · refine ⟨fun _ => 1, fun _ => one_pos, fun D NF hCT hNC => absurd ?_ H⟩
    have e := p1mob9_A_eq NF hNC
    exact ⟨e ▸ D.hG, e ▸ D.hσ⟩

/-! ## 3. Families with small radii -/

/-- **A family with all conditions of `P1FinFam` and radii below given positive bounds**, which
may depend on the centres. -/
theorem p1ng1_exists_fam (ρN : Fin 3 → p1Conf3 → ℝ) (hρN : ∀ s c, 0 < ρN s c)
    (ρT : p1Conf3 → ℝ) (hρT : ∀ c, 0 < ρT c) (ρC : Fin 3 → p1Conf3 → ℝ)
    (hρC : ∀ s c, 0 < ρC s c) :
    ∃ F : P1FinFam, F.D.CT = p1mob8CT ∧ F.D.CC₀ = p1mob8CC ∧ F.NF.C = p1mob8CN ∧
      (∀ s j, F.D.rN s j ≤ ρN s (F.D.cN s j)) ∧ (∀ j, F.D.rT j ≤ ρT (F.D.cT j)) ∧
      ∀ s j, F.D.rC s j ≤ ρC s (F.D.κC s j) := by
  obtain ⟨gN, hgN, gT, hgT, gC, hgC, HG⟩ := p1g59_exists_radii
  obtain ⟨nN, nT, nC, D, hc1, h2, -, h4, hCT, hCC, NF, TF, CF, hNC, hrN1, hrT1, hrCe1, hF, hTC,
    hCCov, hdC⟩ := p1fin_exists_cover_K p1finK_compact p1finK_zero p1finK_one
      (fun s c => min (min (p1ori5RhoN s c) gN) (ρN s c))
      (fun s c => lt_min (lt_min (p1ori5RhoN_pos s c) hgN) (hρN s c))
      (fun c => min (min (p1ori5RhoT c) gT) (ρT c))
      (fun c => lt_min (lt_min (p1ori5RhoT_pos c) hgT) (hρT c))
      (fun s c => min (min (p1orieRhoC s c) gC) (ρC s c))
      (fun s c => lt_min (lt_min (p1orieRhoC_pos s c) hgC) (hρC s c))
      (p1orieD10 (p1gCC p1mob8CC p1mob8CT)) (p1orieD10_pos _)
  have hrN0 : ∀ s j, D.rN s j ≤ min (p1ori5RhoN s (D.cN s j)) gN :=
    fun s j => (hrN1 s j).trans (min_le_left _ _)
  have hrT0 : ∀ j, D.rT j ≤ min (p1ori5RhoT (D.cT j)) gT :=
    fun j => (hrT1 j).trans (min_le_left _ _)
  have hrCe0 : ∀ s j, D.rC s j ≤ min (p1orieRhoC s (D.κC s j)) gC :=
    fun s j => (hrCe1 s j).trans (min_le_left _ _)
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
  refine ⟨⟨nN, nT, nC, D, hc1, h2, h4, NF, TF, CF, p1mob9_rN_bz NF hNC hrN9,
    p1mob9_rT_bw TF hCT hrT9, fun s j => le_min (p1mob9_rC_bw hCT hCC hrC9 s j) ?_,
    ⟨p1mob9_rN_nf NF hCT hNC hrN9, p1mob9_rT_nf hCT hrT9, p1mob9_rC_nf hCT hCC hrC9⟩,
    ⟨fun s j => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩,
      fun s j => ⟨?_, ?_⟩⟩, fun s j => ?_, hF,
    fun s j => ?_, fun s j => ?_, fun s j => ?_, fun q κ hκ => hTC q κ (Or.inr ?_),
    fun q κ hκ => hTC q κ (Or.inl ?_), hCCov, hG⟩, hCT, hCC, hNC,
    fun s j => (hrN1 s j).trans (min_le_right _ _), fun j => (hrT1 j).trans (min_le_right _ _),
    fun s j => (hrCe1 s j).trans (min_le_right _ _)⟩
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

/-- **A family with the nodal parts of the transitions between the ghost-bubble charts**, and
radii below given positive bounds. -/
theorem p1ng1_exists_fam_NN (ρN : Fin 3 → p1Conf3 → ℝ) (hρN : ∀ s c, 0 < ρN s c)
    (ρT : p1Conf3 → ℝ) (hρT : ∀ c, 0 < ρT c) (ρC : Fin 3 → p1Conf3 → ℝ)
    (hρC : ∀ s c, 0 < ρC s c) :
    ∃ F : P1FinFam, F.D.CT = p1mob8CT ∧ F.D.CC₀ = p1mob8CC ∧ F.NF.C = p1mob8CN ∧
      (∀ s j, F.D.rN s j ≤ ρN s (F.D.cN s j)) ∧ (∀ j, F.D.rT j ≤ ρT (F.D.cT j)) ∧
      (∀ s j, F.D.rC s j ≤ ρC s (F.D.κC s j)) ∧
      ∀ s j j', P1g2NNZero F.D s j j' := by
  obtain ⟨R, hR0, hR⟩ := p1ng1_exists_rhoN
  obtain ⟨F, hCT, hCC, hNC, h1, h2, h3⟩ := p1ng1_exists_fam (fun s c => min (ρN s c) (R c))
    (fun s c => lt_min (hρN s c) (hR0 c)) ρT hρT ρC hρC
  exact ⟨F, hCT, hCC, hNC, fun s j => (h1 s j).trans (min_le_left _ _), h2, h3,
    p1ng1_NNZero F.D (hR F.D F.NF hCT hNC) fun s j => (h1 s j).trans (min_le_right _ _)⟩

end GWMemoir
