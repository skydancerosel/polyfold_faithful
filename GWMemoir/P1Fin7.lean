import GWMemoir.P1Fin5
import GWMemoir.P1Fin6
import GWMemoir.P1NN117

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, on families with small sizes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) and
Theorem 2.57 (p. 58).

The five nodal parts of the transitions are proved for families whose radii lie below functions of
the centres.  This file collects such conditions.  A `P1faSize` consists of positive functions of
the centres: bounds for the radii of the ghost-bubble charts, the charts at `D₁₂₃` and the corner
charts, for the size of the regions of cross-ratios, and for `4 εN` at the corner centres.
`P1faFit ρ F` says that `F` is built on the chosen tree charts, lies below `ρ`, and has
`P1IjNear F.D`.  A property of families is *small* (`P1faSmall`) when it holds on all families
that fit some `ρ`; small properties are closed under conjunction (`P1faSmall.and`), and every small
property is met on some family (`P1faSmall.exists`).

## Main results

* **`p1fa_exists_fit`**: for every `ρ : P1faSize` there is `F` with `P1faFit ρ F`;
* **`p1fa_exists_fam`**, **`p1fa_exists_fam_NN`**: the same with the bounds written out, and with
  `P1g2NNZero F.D s j j'` for all `s, j, j'`;
* `p1fa_small_NN`: the nodal part of the transitions between two ghost-bubble charts is small;
* **`memoir_theorem_1_12_p1_main7`**: Theorem 1.12 with the value `1` for `F` with `P1IjNear F.D`
  and `r_{N} ≤ R(c)`, from the four other nodal parts, the bundle transitions `(T, hTr)` and the
  orientation over the glued points `hgl`;
* **`p1fa_exists_inputs`**: if the four other nodal parts are small, there is a family with all the
  conditions of `memoir_theorem_1_12_p1_main7` on the charts and their transitions.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Sizes as functions of the centres -/

/-- **Positive functions of the centres** that bound the sizes of a family of charts.  The
functions of the cross-ratio `κ` are positive off `{0, 1}`. -/
structure P1faSize where
  /-- The bound for the radii of the ghost-bubble charts. -/
  N : Fin 3 → p1Conf3 → ℝ
  /-- The bound for the radii of the charts at `D₁₂₃`, at the cross-ratio `κ` and the centre `c`. -/
  T : ℂ → p1Conf3 → ℝ
  /-- The bound for the radii of the corner charts. -/
  C : Fin 3 → p1Conf3 → ℝ
  /-- The bound for the size of the regions of cross-ratios. -/
  reg : ℂ → ℝ
  /-- The bound for `4 εN` at the corner centres. -/
  d : p1Conf3 → ℝ
  hN : ∀ s c, 0 < N s c
  hT : ∀ κ c, κ ≠ 0 → κ ≠ 1 → 0 < T κ c
  hC : ∀ s c, 0 < C s c
  hreg : ∀ κ, κ ≠ 0 → κ ≠ 1 → 0 < reg κ
  hd : ∀ c, 0 < d c

/-- The sizes `1`. -/
def p1faOne : P1faSize where
  N _ _ := 1
  T _ _ := 1
  C _ _ := 1
  reg _ := 1
  d _ := 1
  hN _ _ := one_pos
  hT _ _ _ _ := one_pos
  hC _ _ := one_pos
  hreg _ _ _ := one_pos
  hd _ := one_pos

/-- The minimum of two sizes. -/
def P1faSize.inf (ρ ρ' : P1faSize) : P1faSize where
  N s c := min (ρ.N s c) (ρ'.N s c)
  T κ c := min (ρ.T κ c) (ρ'.T κ c)
  C s c := min (ρ.C s c) (ρ'.C s c)
  reg κ := min (ρ.reg κ) (ρ'.reg κ)
  d c := min (ρ.d c) (ρ'.d c)
  hN s c := lt_min (ρ.hN s c) (ρ'.hN s c)
  hT κ c h0 h1 := lt_min (ρ.hT κ c h0 h1) (ρ'.hT κ c h0 h1)
  hC s c := lt_min (ρ.hC s c) (ρ'.hC s c)
  hreg κ h0 h1 := lt_min (ρ.hreg κ h0 h1) (ρ'.hreg κ h0 h1)
  hd c := lt_min (ρ.hd c) (ρ'.hd c)

/-- **The family `F` fits the sizes `ρ`**: it is built on the tree charts `p1mob8CT`, `p1mob8CC`,
`p1mob8CN`, its corner charts reach the pairs of values near the diagonal, and its sizes lie below
`ρ` at the centres. -/
structure P1faFit (ρ : P1faSize) (F : P1FinFam) : Prop where
  CT : F.D.CT = p1mob8CT
  CC₀ : F.D.CC₀ = p1mob8CC
  CN : F.NF.C = p1mob8CN
  near : P1IjNear F.D
  rN : ∀ s j, F.D.rN s j ≤ ρ.N s (F.D.cN s j)
  rT : ∀ j, F.D.rT j ≤ ρ.T (F.D.κT j) (F.D.cT j)
  rC : ∀ s j, F.D.rC s j ≤ ρ.C s (F.D.κC s j)
  κT : ∀ j, F.D.κT j ≠ 0 ∧ F.D.κT j ≠ 1
  lT : ∀ j, F.D.lT j = p1inuKLam (F.D.κT j)
  ΛT : ∀ j, F.D.ΛT j ⊆ ball (F.D.κT j) (ρ.reg (F.D.κT j))
  eps : ∀ s j, 4 * F.D.εN ≤ ρ.d (F.D.κC s j)

lemma P1faFit.left {ρ ρ' : P1faSize} {F : P1FinFam} (h : P1faFit (ρ.inf ρ') F) : P1faFit ρ F :=
  ⟨h.CT, h.CC₀, h.CN, h.near, fun s j => (h.rN s j).trans (min_le_left _ _),
    fun j => (h.rT j).trans (min_le_left _ _), fun s j => (h.rC s j).trans (min_le_left _ _),
    h.κT, h.lT, fun j => (h.ΛT j).trans (ball_subset_ball (min_le_left _ _)),
    fun s j => (h.eps s j).trans (min_le_left _ _)⟩

lemma P1faFit.right {ρ ρ' : P1faSize} {F : P1FinFam} (h : P1faFit (ρ.inf ρ') F) : P1faFit ρ' F :=
  ⟨h.CT, h.CC₀, h.CN, h.near, fun s j => (h.rN s j).trans (min_le_right _ _),
    fun j => (h.rT j).trans (min_le_right _ _), fun s j => (h.rC s j).trans (min_le_right _ _),
    h.κT, h.lT, fun j => (h.ΛT j).trans (ball_subset_ball (min_le_right _ _)),
    fun s j => (h.eps s j).trans (min_le_right _ _)⟩

/-- **For all sizes `ρ` there is a family that fits `ρ`.** -/
theorem p1fa_exists_fit (ρ : P1faSize) : ∃ F : P1FinFam, P1faFit ρ F := by
  have hσC : P1gcSig p1invCC := p1ij_sig_CC
  obtain ⟨gN, hgN, gT, hgT, gC, hgC, HG⟩ := p1g59_exists_radii
  obtain ⟨nN, nT, nC, D, hc1, h2, -, h4, hCT, hCC, NF, TF, CF, hNC, hrN1, hrT1, hrCe1, hF, hTC,
    hCCov, hdC, hWn, hreg⟩ := p1fa_exists_cover_K p1finK_compact p1finK_zero p1finK_one
      (fun s c => min (min (p1ori5RhoN s c) gN) (ρ.N s c))
      (fun s c => lt_min (lt_min (p1ori5RhoN_pos s c) hgN) (ρ.hN s c))
      (fun κ c => min (min (p1ori5RhoT c) gT) (ρ.T κ c))
      (fun κ c h0 h1 => lt_min (lt_min (p1ori5RhoT_pos c) hgT) (ρ.hT κ c h0 h1)) ρ.reg ρ.hreg
      (fun s c => min (min (p1orieRhoC s c) gC) (ρ.C s c))
      (fun s c => lt_min (lt_min (p1orieRhoC_pos s c) hgC) (ρ.hC s c))
      (fun c => min (p1orieD10 (p1gCC p1mob8CC p1mob8CT) c) (ρ.d c))
      (fun c => lt_min (p1orieD10_pos _ c) (ρ.hd c))
      (p1ijWC p1invCC) (fun c _ hr => p1ijWC_mem_nhds p1invCC c hσC hr)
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
    fun q κ hκ => hTC q κ (Or.inl ?_), hCCov, hG⟩, hCT, hCC, hNC, fun m X Y hXY => ?_,
    fun s j => (hrN1 s j).trans (min_le_right _ _), fun j => (hrT1 j).trans (min_le_right _ _),
    fun s j => (hrCe1 s j).trans (min_le_right _ _),
    fun j => ⟨fun h => p1finK_zero (h ▸ (hreg j).1), fun h => p1finK_one (h ▸ (hreg j).1)⟩,
    fun j => (hreg j).2.1, fun j => (hreg j).2.2, fun s j => (hdC s j).trans (min_le_right _ _)⟩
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
  · refine ((hdC s j).trans (min_le_left _ _)).trans_eq ?_
    rw [eCC]
  · rw [eCC] at hκ
    exact hκ
  · rw [eCC'] at hκ
    exact hκ
  · obtain ⟨j, hj⟩ := hWn m X Y hXY
    refine ⟨j, ?_⟩
    change (X, Y) ∈ p1ijWC D.CC (D.κC m j) (D.rC m j)
    rw [eCC']
    exact hj

/-! ## 2. Small properties of families -/

/-- **A property of families is small** if it holds on all families that fit some sizes `ρ`. -/
def P1faSmall (P : P1FinFam → Prop) : Prop := ∃ ρ : P1faSize, ∀ F, P1faFit ρ F → P F

theorem P1faSmall.mono {P Q : P1FinFam → Prop} (h : P1faSmall P) (H : ∀ F, P F → Q F) :
    P1faSmall Q := by
  obtain ⟨ρ, hρ⟩ := h
  exact ⟨ρ, fun F hF => H F (hρ F hF)⟩

/-- **Small properties are closed under conjunction.** -/
theorem P1faSmall.and {P Q : P1FinFam → Prop} (h : P1faSmall P) (h' : P1faSmall Q) :
    P1faSmall fun F => P F ∧ Q F := by
  obtain ⟨ρ, hρ⟩ := h
  obtain ⟨ρ', hρ'⟩ := h'
  exact ⟨ρ.inf ρ', fun F hF => ⟨hρ F hF.left, hρ' F hF.right⟩⟩

/-- **A small property is met on some family**, below any given sizes. -/
theorem P1faSmall.exists_fit {P : P1FinFam → Prop} (h : P1faSmall P) (ρ : P1faSize) :
    ∃ F : P1FinFam, P1faFit ρ F ∧ P F := by
  obtain ⟨ρ', hρ'⟩ := h
  obtain ⟨F, hF⟩ := p1fa_exists_fit (ρ.inf ρ')
  exact ⟨F, hF.left, hρ' F hF.right⟩

theorem P1faSmall.exists {P : P1FinFam → Prop} (h : P1faSmall P) : ∃ F, P F := by
  obtain ⟨F, -, hF⟩ := h.exists_fit p1faOne
  exact ⟨F, hF⟩

/-- **`P1IjNear F.D` is small.** -/
theorem p1fa_small_near : P1faSmall fun F => P1IjNear F.D := ⟨p1faOne, fun _ hF => hF.near⟩

/-- **The radius condition of `p1ng1_NNZero` is small.** -/
theorem p1fa_small_rad : P1faSmall fun F => ∃ R : p1Conf3 → ℝ, P1ng1RadD F.D R ∧
    ∀ s j, F.D.rN s j ≤ R (F.D.cN s j) := by
  obtain ⟨R, hR0, hR⟩ := p1ng1_exists_rhoN
  exact ⟨{ p1faOne with N := fun _ c => R c, hN := fun _ c => hR0 c },
    fun F hF => ⟨R, hR F.D F.NF hF.CT hF.CN, hF.rN⟩⟩

/-- **The nodal part of the transitions between two ghost-bubble charts is small.** -/
theorem p1fa_small_NN : P1faSmall fun F => ∀ s j j', P1g2NNZero F.D s j j' :=
  p1fa_small_rad.mono fun F ⟨_, hR, hr⟩ => p1ng1_NNZero F.D hR hr

/-! ## 3. The families with the bounds written out -/

/-- **A family with `P1IjNear F.D` and all sizes below given positive functions of the centres**:
`r_{N} ≤ ρN(c)`, `r_{T} ≤ ρT(κ, c)`, `r_{C} ≤ ρC(c)`, `Λ ⊆ B(κ, η(κ))`, `4 εN ≤ dC(c)`. -/
theorem p1fa_exists_fam (ρN : Fin 3 → p1Conf3 → ℝ) (hρN : ∀ s c, 0 < ρN s c)
    (ρT : ℂ → p1Conf3 → ℝ) (hρT : ∀ κ c, κ ≠ 0 → κ ≠ 1 → 0 < ρT κ c)
    (ρC : Fin 3 → p1Conf3 → ℝ) (hρC : ∀ s c, 0 < ρC s c)
    (η : ℂ → ℝ) (hη : ∀ κ, κ ≠ 0 → κ ≠ 1 → 0 < η κ) (dC : p1Conf3 → ℝ) (hdC : ∀ c, 0 < dC c) :
    ∃ F : P1FinFam, F.D.CT = p1mob8CT ∧ F.D.CC₀ = p1mob8CC ∧ F.NF.C = p1mob8CN ∧
      (∀ s j, F.D.rN s j ≤ ρN s (F.D.cN s j)) ∧ (∀ j, F.D.rT j ≤ ρT (F.D.κT j) (F.D.cT j)) ∧
      (∀ s j, F.D.rC s j ≤ ρC s (F.D.κC s j)) ∧
      (∀ j, F.D.ΛT j ⊆ ball (F.D.κT j) (η (F.D.κT j))) ∧
      (∀ s j, 4 * F.D.εN ≤ dC (F.D.κC s j)) ∧ P1IjNear F.D := by
  obtain ⟨F, h⟩ := p1fa_exists_fit ⟨ρN, ρT, ρC, η, dC, hρN, hρT, hρC, hη, hdC⟩
  exact ⟨F, h.CT, h.CC₀, h.CN, h.rN, h.rT, h.rC, h.ΛT, h.eps, h.near⟩

/-- **`p1fa_exists_fam` with the nodal parts of the transitions between the ghost-bubble
charts.** -/
theorem p1fa_exists_fam_NN (ρN : Fin 3 → p1Conf3 → ℝ) (hρN : ∀ s c, 0 < ρN s c)
    (ρT : ℂ → p1Conf3 → ℝ) (hρT : ∀ κ c, κ ≠ 0 → κ ≠ 1 → 0 < ρT κ c)
    (ρC : Fin 3 → p1Conf3 → ℝ) (hρC : ∀ s c, 0 < ρC s c)
    (η : ℂ → ℝ) (hη : ∀ κ, κ ≠ 0 → κ ≠ 1 → 0 < η κ) (dC : p1Conf3 → ℝ) (hdC : ∀ c, 0 < dC c) :
    ∃ F : P1FinFam, F.D.CT = p1mob8CT ∧ F.D.CC₀ = p1mob8CC ∧ F.NF.C = p1mob8CN ∧
      (∀ s j, F.D.rN s j ≤ ρN s (F.D.cN s j)) ∧ (∀ j, F.D.rT j ≤ ρT (F.D.κT j) (F.D.cT j)) ∧
      (∀ s j, F.D.rC s j ≤ ρC s (F.D.κC s j)) ∧
      (∀ j, F.D.ΛT j ⊆ ball (F.D.κT j) (η (F.D.κT j))) ∧
      (∀ s j, 4 * F.D.εN ≤ dC (F.D.κC s j)) ∧ P1IjNear F.D ∧
      ∀ s j j', P1g2NNZero F.D s j j' := by
  obtain ⟨F, h, hNN⟩ := p1fa_small_NN.exists_fit ⟨ρN, ρT, ρC, η, dC, hρN, hρT, hρC, hη, hdC⟩
  exact ⟨F, h.CT, h.CC₀, h.CN, h.rN, h.rT, h.rC, h.ΛT, h.eps, h.near, hNN⟩

/-- **The conditions of `memoir_theorem_1_12_p1_main7` on the charts and their transitions**: they
are met on one family, below any given sizes, if the four nodal parts other than the one between
the ghost-bubble charts are small. -/
theorem p1fa_exists_inputs
    (hNC : P1faSmall fun F => ∀ s j s' j', P1g10NCZero F.D s j s' j')
    (hTT : P1faSmall fun F => ∀ j j', j < j' → P1g2TTZero F.D j j')
    (hTC : P1faSmall fun F => ∀ j s j', P1g2TCZero F.D j s j')
    (hCC : P1faSmall fun F => ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero F.D s j s' j')
    (ρ : P1faSize) :
    ∃ F : P1FinFam, P1faFit ρ F ∧ P1IjNear F.D ∧
      (∃ R : p1Conf3 → ℝ, P1ng1RadD F.D R ∧ ∀ s j, F.D.rN s j ≤ R (F.D.cN s j)) ∧
      (∀ s j s' j', P1g10NCZero F.D s j s' j') ∧ (∀ j j', j < j' → P1g2TTZero F.D j j') ∧
      (∀ j s j', P1g2TCZero F.D j s j') ∧
      ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero F.D s j s' j' := by
  obtain ⟨F, hF, h1, h2, h3, h4, h5⟩ :=
    (p1fa_small_rad.and (hNC.and (hTT.and (hTC.and hCC)))).exists_fit ρ
  exact ⟨F, hF, hF.near, h1, h2, h3, h4, h5⟩

/-! ## 4. Theorem 1.12 -/

section Fam

variable (F : P1FinFam) {R : p1Conf3 → ℝ} (hR : P1ng1RadD F.D R)
  (hr : ∀ s j, F.D.rN s j ≤ R (F.D.cN s j))

include hR hr in
/-- The nodal parts `hNN` of `memoir_theorem_1_12_p1_main6`, from the radii. -/
theorem p1fa_hNN (s : Fin 3) (j j' : Fin F.nN) (_ : j < j') : P1g2NNZero F.D s j j' :=
  p1ng1_NNZero F.D hR hr s j j'

variable
  (hNC : ∀ s j s' j', P1g10NCZero F.D s j s' j')
  (hTT : ∀ j j', j < j' → P1g2TTZero F.D j j')
  (hTC : ∀ j s j', P1g2TCZero F.D j s j')
  (hCC : ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero F.D s j s' j')

local notation "HN" => p1fa_hNN F hR hr
local notation "IN" => p1fin_transIn F (HN) hNC hTT hTC hCC
local notation "H322" => p1pq_h322_fin F (HN) hNC hTT hTC hCC
local notation "NN" => p1finNN F (HN) hNC hTT hTC hCC (p1pq_nodal_fin F (HN) hNC hTT hTC hCC)

variable
  (T : MBCocycle (p1gbΨ F.D (p1fin_transIn F (p1fa_hNN F hR hr) hNC hTT hTC hCC)
    (p1pq_h322_fin F (p1fa_hNN F hR hr) hNC hTT hTC hCC))
    (p1gbAllB (p1finNN F (p1fa_hNN F hR hr) hNC hTT hTC hCC
      (p1pq_nodal_fin F (p1fa_hNN F hR hr) hNC hTT hTC hCC))))
  (hTr : P1ordTrans F.D (p1fin_transIn F (p1fa_hNN F hR hr) hNC hTT hTC hCC)
    (p1pq_h322_fin F (p1fa_hNN F hR hr) hNC hTT hTC hCC)
    (p1gbAllB (p1finNN F (p1fa_hNN F hR hr) hNC hTT hTC hCC
      (p1pq_nodal_fin F (p1fa_hNN F hR hr) hNC hTT hTC hCC)))
    (p1gbAllG (p1finNN F (p1fa_hNN F hR hr) hNC hTT hTC hCC
      (p1pq_nodal_fin F (p1fa_hNN F hR hr) hNC hTT hTC hCC))) T)
  (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR (NN)
local notation "FB" => p1ordT.p1gbFb F.D (IN) (H322) T hTr
local notation "H39" => p1ordT.p1gb_proposition_3_39 F.D (IN) (H322) T hTr
local notation "CV" => p1ordT.p1gbCover F.D (IN) (H322) T hTr
local notation "CR" => p1ordT.p1gb_crProps F.D (IN) (H322) T hTr (C0) k' δ'
local notation "EV" => p1inp_evaluation F.D (IN) (H322)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
every covering family `F : P1FinFam` with `P1IjNear F.D` and `r_{s,j} ≤ R(c_{s,j})` for the
ghost-bubble charts, `R` a radius function in the sense of `P1ng1RadD`.  The inputs are

* the four nodal parts of the transitions `hNC`, `hTT`, `hTC`, `hCC`;
* the bundle transitions `(T, hTr)`;
* the orientation over the glued points `hgl`.

Families with these conditions on the charts exist below all sizes (`p1fa_small_rad`,
`P1faSmall.exists_fit`), and with the four nodal parts as soon as these are small
(`p1fa_exists_inputs`). -/
theorem memoir_theorem_1_12_p1_main7 (hW : P1IjNear F.D) (τD : P1DiscData)
    (hgl : p1ordT.P1ohGlued F.D (IN) (H322) (NN) T hTr k' δ') :
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1ordT.p1oriRep F.D (IN) (H322) (NN) T hTr k' δ'
      ((p1ordT.p1oh_glued_iff F.D (IN) (H322) (NN) T hTr k' δ').1 hgl)) (gwEv (EV) (CV)) τD 1 ∧
      (1 : ℝ) ≠ 0 := by
  p1ord_exact_app memoir_theorem_1_12_p1_main6 F (HN) hNC hTT hTC hCC T hTr k' δ' hW τD hgl

end Fam

end GWMemoir
