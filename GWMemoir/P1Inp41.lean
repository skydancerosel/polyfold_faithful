import GWMemoir.P1Inp40
import GWMemoir.P1Inp34

/-!
# Continuity of `Θ_T` and `Θ_C` near the small diagonal off the cross-ratios reached at `D₁₂₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the charts at `D₁₂₃`
and the corner charts) and Theorem 1.12 (three marked points, degree 1: compactness).

A cross-ratio `κ₀ ∉ p1invK D.CC`, `κ₀ ≠ 0, 1`, is `κ_m(c(a₂))` for a corner `m` and
`0 < |a₂| < p1invRa D.CC` (`p1inv_kap_reach`), and the corner charts `C_{m,j}` reach every node
value (`P1InvCCov D`).  The configuration of `(q, a, κ)` in `T_λ` in the order of `τ_m` is
`p1ijCf i j (q, c(a), S_m(λ, κ))` with `S_0 = (1/λ, 1/(λκ), 0)`, `S_1 = (0, 1/λ, 1/(λκ))`,
`S_2 = (1/(λκ), 1/λ, 0)`, and `R₀(S_m(λ, κ_m(c))) = c`; the one of `(q, a₁, a₂)` in a corner is
`p1ijCf i j (q, c(a₁), (1, c₂, -i c₂))`, `c₂ = c(a₂)`, with `R₀ = c₂`.  So the map `cl` of
`p1ij_univ` gives:

* **`p1ij_contT`**: `Θ_T` is continuous within its domain at `(q₀, 0, κ₀)`, `κ₀ ∉ p1invK D.CC`;
* **`p1ij_contC`**: `Θ_C` is continuous within its domain at `(q₀, 0, a₂)`,
  `|a₂| < p1invRa D.CC`, in particular at `(q₀, 0, 0)`;
* `P1IjNodal`: the nodal input reduced to its fields at the charts `N_s` near the diagonal, and
  **`p1ij_inzNodal`**: `P1InzNodal K` for `p1invK D.CC ⊆ K` from it;
* **`memoir_theorem_1_12_p1_main_inv4`**: Theorem 1.12 with the input `P1IjNodal`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The slopes of the two families -/

section Slopes

/-- The slopes of the configuration of `T_λ` in the order of `τ_m`. -/
def p1ijS (l : ℂ) : Fin 3 → ℂ → ℂ × ℂ × ℂ
  | 0, κ => (1 / l, 1 / (l * κ), 0)
  | 1, κ => (0, 1 / l, 1 / (l * κ))
  | 2, κ => (1 / (l * κ), 1 / l, 0)

/-- `κ_m` as a function of `c`. -/
def p1ijKap : Fin 3 → ℂ → ℂ
  | 0, c => p1cmKap0 c
  | 1, c => p1cmKap c
  | 2, c => p1cmKap2 c

lemma p1ij_kap_eq (m : Fin 3) {a : ℂ} (ha : a ≠ 0) :
    p1clsKap m a = p1ijKap m (nodeDef212_cc a) := by
  rw [nodeDef212_cc_of_ne ha]
  fin_cases m <;> rfl

lemma p1ij_continuousAt_S {l κ : ℂ} (m : Fin 3) (hl : l ≠ 0) (hκ : κ ≠ 0) :
    ContinuousAt (p1ijS l m) κ := by
  have h : ContinuousAt (fun κ : ℂ => 1 / (l * κ)) κ :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id) (mul_ne_zero hl hκ)
  fin_cases m
  · exact continuousAt_const.prodMk (h.prodMk continuousAt_const)
  · exact continuousAt_const.prodMk (continuousAt_const.prodMk h)
  · exact h.prodMk (continuousAt_const.prodMk continuousAt_const)

/-- The numerators and denominators of `R₀(S_m(λ, κ))`. -/
lemma p1ij_S_CW {l κ : ℂ} (hl : l ≠ 0) (hκ : κ ≠ 0) (m : Fin 3) :
    p1ijKap m (p1ijR0 (p1ijS l m κ)) = κ ∨ p1ccnC 0 (p1ijS l m κ) = 0 := by
  by_cases hC : p1ccnC 0 (p1ijS l m κ) = 0
  · exact Or.inr hC
  left
  have hI := Complex.I_sq
  have hI1 : (1 + Complex.I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hlk := mul_ne_zero hl hκ
  set W := p1ccnW 0 (p1ijS l m κ) with hW
  set C := p1ccnC 0 (p1ijS l m κ) with hCd
  have hR : p1ijR0 (p1ijS l m κ) = W / C := rfl
  rw [hR]
  have e1 : 1 + Complex.I * (W / C) = (C + Complex.I * W) / C := by field_simp
  fin_cases m
  · have eW : (1 + Complex.I) * W = 1 / (l * κ) := by
      rw [hW, p1ij_W_zero]; simp only [p1ijS]; linear_combination (-(1 / (l * κ)) / 2) * hI
    have eC : C + Complex.I * W = 1 / l := by
      rw [hCd, hW, p1ij_C_zero', p1ij_W_zero]; simp only [p1ijS]
      linear_combination (-(1 / (l * κ)) / 2) * hI
    change p1cmKap0 (W / C) = κ
    rw [p1cmKap0, e1, eC, show (1 + Complex.I) * (W / C) = ((1 + Complex.I) * W) / C by ring, eW]
    field_simp
  · have eC : C + Complex.I * W = -(1 / (l * κ)) := by
      rw [hCd, hW, p1ij_C_zero', p1ij_W_zero]; simp only [p1ijS]
      linear_combination ((1 / (l * κ) - 1 / l) / 2) * hI
    have eW : C - W = -(1 / l) := by
      rw [hCd, hW, p1ij_C_zero', p1ij_W_zero]; simp only [p1ijS]; ring
    change p1cmKap (W / C) = κ
    rw [p1cmKap, e1, eC, show 1 - W / C = (C - W) / C by field_simp, eW]
    field_simp
  · have eW : (1 + Complex.I) * W = 1 / l := by
      rw [hW, p1ij_W_zero]; simp only [p1ijS]; linear_combination (-(1 / l) / 2) * hI
    have eC : C + Complex.I * W = 1 / (l * κ) := by
      rw [hCd, hW, p1ij_C_zero', p1ij_W_zero]; simp only [p1ijS]
      linear_combination (-(1 / l) / 2) * hI
    change p1cmKap2 (W / C) = κ
    rw [p1cmKap2, e1, eC, show (1 + Complex.I) * (W / C) = ((1 + Complex.I) * W) / C by ring, eW]
    field_simp

/-- **`R₀(S_m(λ, κ_m(c))) = c`** for `0 < |c| < 1`. -/
lemma p1ij_S_kap {l c : ℂ} (hl : l ≠ 0) (hc : ‖c‖ < 1) (hc0 : c ≠ 0) (m : Fin 3) :
    p1ccnC 0 (p1ijS l m (p1ijKap m c)) ≠ 0 ∧ p1ijR0 (p1ijS l m (p1ijKap m c)) = c := by
  have hI := Complex.I_sq
  have hI1 : (1 + Complex.I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hD : 1 + Complex.I * c ≠ 0 := p1cm_one_add_I_mul_ne hc
  have hc1 : 1 - c ≠ 0 := by
    intro h
    have : c = 1 := by linear_combination -h
    rw [this, norm_one] at hc; exact lt_irrefl _ hc
  have key : ∀ {C W : ℂ}, C ≠ 0 → W = c * C → W / C = c := fun hC h => by
    rw [h, mul_div_cancel_right₀ _ hC]
  fin_cases m
  · have e : (1 : ℂ) / (l * p1cmKap0 c) = (1 + Complex.I) * c / (l * (1 + Complex.I * c)) := by
      rw [p1cmKap0]; field_simp
    have eC : p1ccnC 0 (p1ijS l 0 (p1cmKap0 c)) = 1 / (l * (1 + Complex.I * c)) := by
      rw [p1ij_C_zero']; simp only [p1ijS]; rw [e]
      field_simp
      linear_combination (-c) * hI
    have hC : p1ccnC 0 (p1ijS l 0 (p1cmKap0 c)) ≠ 0 := by
      rw [eC]; exact one_div_ne_zero (mul_ne_zero hl hD)
    refine ⟨hC, key hC ?_⟩
    change p1ccnW 0 (p1ijS l 0 (p1cmKap0 c)) = c * p1ccnC 0 (p1ijS l 0 (p1cmKap0 c))
    rw [eC, p1ij_W_zero]; simp only [p1ijS]; rw [e]
    field_simp
    linear_combination (-c) * hI
  · have e : (1 : ℂ) / (l * p1cmKap c) = (1 + Complex.I * c) / (l * (1 - c)) := by
      rw [p1cmKap]; field_simp
    have eC : p1ccnC 0 (p1ijS l 1 (p1cmKap c)) = -(1 / (l * (1 - c))) := by
      rw [p1ij_C_zero']; simp only [p1ijS]; rw [e]
      field_simp
      linear_combination c * hI
    have hC : p1ccnC 0 (p1ijS l 1 (p1cmKap c)) ≠ 0 := by
      rw [eC]; exact neg_ne_zero.2 (one_div_ne_zero (mul_ne_zero hl hc1))
    refine ⟨hC, key hC ?_⟩
    change p1ccnW 0 (p1ijS l 1 (p1cmKap c)) = c * p1ccnC 0 (p1ijS l 1 (p1cmKap c))
    rw [eC, p1ij_W_zero]; simp only [p1ijS]; rw [e]
    field_simp
    linear_combination c * hI
  · have e : (1 : ℂ) / (l * p1cmKap2 c) = (1 + Complex.I * c) / (l * ((1 + Complex.I) * c)) := by
      rw [p1cmKap2]; field_simp
    have eC : p1ccnC 0 (p1ijS l 2 (p1cmKap2 c)) = 1 / (l * ((1 + Complex.I) * c)) := by
      rw [p1ij_C_zero']; simp only [p1ijS]; rw [e]
      field_simp
      linear_combination (-c) * hI
    have hC : p1ccnC 0 (p1ijS l 2 (p1cmKap2 c)) ≠ 0 := by
      rw [eC]; exact one_div_ne_zero (mul_ne_zero hl (mul_ne_zero hI1 hc0))
    refine ⟨hC, key hC ?_⟩
    change p1ccnW 0 (p1ijS l 2 (p1cmKap2 c)) = c * p1ccnC 0 (p1ijS l 2 (p1cmKap2 c))
    rw [eC, p1ij_W_zero]; simp only [p1ijS]
    field_simp
    linear_combination (-1 : ℂ) * hI

/-- The slopes `(1, c, -i c)` of a corner: `c̃₁ = 1` and `R₀ = c`. -/
lemma p1ij_corner_CR (c : ℂ) : p1ccnC 0 (1, c, -Complex.I * c) = 1 ∧
    p1ijR0 (1, c, -Complex.I * c) = c := by
  have hI := Complex.I_sq
  have eC : p1ccnC 0 (1, c, -Complex.I * c) = 1 := by
    rw [p1ij_C_zero']; linear_combination (-c / 2) * hI
  refine ⟨eC, ?_⟩
  rw [p1ijR0, eC, div_one, p1ij_W_zero]
  linear_combination (-c / 2) * hI

/-- **The configuration of `T_λ` in the order of `τ_m`.** -/
lemma p1ij_T_cfg (m i j : Fin 3) (l : ℂ) {z : S2 × ℂ × ℂ} (hQ : (pt i, pt j, z.1) ∈ p1Conf3) :
    p1ijCf i j (z.1, nodeDef212_cc z.2.1, p1ijS l m z.2.2) = p1cptCP m (p1cmTCfg i j l z) := by
  have h2 := (p1cpt_mob_pt _ hQ).2.2
  fin_cases m <;>
  · simp only [p1ijCf, p1ccnP, p1ijS, p1cmTCfg, mul_zero, nodeSa_chi_symm_zero, mul_one_div, h2]
    rfl

/-- **The configuration of a corner.** -/
lemma p1ij_C_cfg (i j : Fin 3) (z : S2 × ℂ × ℂ) :
    p1ijCf i j (z.1, nodeDef212_cc z.2.1, (1, nodeDef212_cc z.2.2,
      -Complex.I * nodeDef212_cc z.2.2)) = p1cmCTrip i j z := by
  simp only [p1ijCf, p1ccnP, p1cmCTrip, mul_one, mul_left_comm]

end Slopes

/-! ## 2. The continuity -/

section Cont

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)
  (hσ : P1gcSig D.CC) (hC : P1InvCCov D)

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
local notation "ThC" => p1insThC D In h322 N hT k' δ'
local notation "ThN" => p1insThN D In h322 N hT k' δ'
local notation "ThT" => p1insThT D In h322 N hT k' δ'

include hσ hC in
/-- **`Θ_T` is continuous at the cross-ratios reached by the corner charts**: at every
`(q₀, 0, κ₀)` of its domain with `κ₀ ∉ p1invK D.CC`. -/
theorem p1ij_contT (hnf : P1InpNF D In h322 N hT k' δ') (i j : Fin 3) (l : ℂ)
    {z₀ : S2 × ℂ × ℂ} (hz : P1cmTDom i j l z₀) (ha : z₀.2.1 = 0) (hK : z₀.2.2 ∉ p1invK D.CC) :
    ContinuousWithinAt (ThT i j l) {z | P1cmTDom i j l z} z₀ := by
  obtain ⟨q₀, a₀, κ₀⟩ := z₀
  change a₀ = 0 at ha
  subst ha
  change κ₀ ∉ p1invK D.CC at hK
  have hl : l ≠ 0 := p1tco_lam_ne_zero hz.2.2
  have hκ0 : κ₀ ≠ 0 := hz.2.2.1
  have hκ1 : κ₀ ≠ 1 := hz.2.2.2.1
  obtain ⟨m, a₂, ha0, haR, hka⟩ := p1inv_kap_reach (p1invRa_pos D.CC) hκ0 hκ1 hK
  obtain ⟨jC, hq⟩ := hC m q₀
  have ha2 : ‖a₂‖ < 1 / 2 := haR.trans_le (p1invRa_le_half D.CC)
  rw [p1ij_kap_eq m ha0] at hka
  have hcr : ‖nodeDef212_cc a₂‖ < nodeDef212_r0 := nodeDef212_norm_cc_lt ha2
  have hc1 : ‖nodeDef212_cc a₂‖ < 1 := by linarith [p1ins_norm_cc ha2]
  obtain ⟨hC0, hR0⟩ := p1ij_S_kap hl hc1 (nodeDef212_cc_ne_zero ha0) m
  rw [hka] at hC0 hR0
  set s₀ := p1ijS l m κ₀ with hs₀
  obtain ⟨cl, hclc, hcl⟩ := p1ij_univ D In h322 N hT k' δ' hσ m jC i j hq hz.1 hC0
    (by rw [hR0]; exact hcr) (by rw [hR0, nodeDef212_ccInv_cc]; exact haR)
  set G : S2 × ℂ × ℂ → S2 × ℂ × (ℂ × ℂ × ℂ) :=
    fun z => (z.1, nodeDef212_cc z.2.1, p1ijS l m z.2.2) with hG
  have hG0 : G (q₀, 0, κ₀) = (q₀, 0, s₀) := by simp only [hG, nodeDef212_cc_zero, hs₀]
  have hSc : ContinuousAt (fun z : S2 × ℂ × ℂ => p1ijS l m z.2.2) (q₀, 0, κ₀) :=
    ContinuousAt.comp (g := p1ijS l m) (f := fun z : S2 × ℂ × ℂ => z.2.2)
      (p1ij_continuousAt_S m hl hκ0) (continuous_snd.comp continuous_snd).continuousAt
  have hGc : ContinuousAt G (q₀, 0, κ₀) :=
    continuous_fst.continuousAt.prodMk ((nodeDef212_continuous_cc.comp
      (continuous_fst.comp continuous_snd)).continuousAt.prodMk hSc)
  have hGt : Tendsto G (𝓝 (q₀, 0, κ₀)) (𝓝 (q₀, 0, s₀)) := by
    have h := hGc.tendsto; rwa [hG0] at h
  have hcont : ContinuousAt (fun z => cl (G z)) (q₀, 0, κ₀) :=
    ContinuousAt.comp (g := cl) (f := G) (by rw [hG0]; exact hclc) hGc
  -- the second coordinate near `κ₀`
  have hSt : Tendsto (fun z : S2 × ℂ × ℂ => p1ijS l m z.2.2) (𝓝 (q₀, 0, κ₀)) (𝓝 s₀) := hSc.tendsto
  have hCc : Continuous fun s : ℂ × ℂ × ℂ => p1ccnC 0 s := by
    have : (fun s : ℂ × ℂ × ℂ => p1ccnC 0 s) =
        fun s => (s.1 - s.2.1) + (Complex.I - 1) * (s.2.2 - s.2.1) / 2 := funext p1ij_C_zero'
    rw [this]; fun_prop
  have hWc : Continuous fun s : ℂ × ℂ × ℂ => p1ccnW 0 s := by
    have : (fun s : ℂ × ℂ × ℂ => p1ccnW 0 s) =
        fun s => (Complex.I - 1) * (s.2.2 - s.2.1) / 2 := funext p1ij_W_zero
    rw [this]; fun_prop
  have eC : ∀ᶠ z in 𝓝 (q₀, (0 : ℂ), κ₀), p1ccnC 0 (p1ijS l m z.2.2) ≠ 0 :=
    hSt.eventually (hCc.continuousAt.eventually_ne hC0)
  have hRc : ContinuousAt p1ijR0 s₀ := hWc.continuousAt.div hCc.continuousAt hC0
  have eR : ∀ᶠ z in 𝓝 (q₀, (0 : ℂ), κ₀), ‖p1ijR0 (p1ijS l m z.2.2)‖ < nodeDef212_r0 :=
    hSt.eventually (hRc.norm.eventually_lt_const
      (show ‖p1ijR0 s₀‖ < nodeDef212_r0 by rw [hR0]; exact hcr))
  have eR0 : ∀ᶠ z in 𝓝 (q₀, (0 : ℂ), κ₀), p1ijR0 (p1ijS l m z.2.2) ≠ 0 :=
    hSt.eventually (hRc.eventually_ne (by rw [hR0]; exact nodeDef212_cc_ne_zero ha0))
  have heq : ∀ᶠ z in 𝓝 (q₀, (0 : ℂ), κ₀), z ∈ {z | P1cmTDom i j l z} →
      ThT i j l z = cl (G z) := by
    filter_upwards [hGt.eventually hcl, eC, eR, eR0] with z ⟨x, hx, hπ, h1, h0⟩ zC zR zR0 hzD
    rw [hπ]
    by_cases ht : z.2.1 = 0
    · obtain ⟨b, hb, hnf0⟩ := h0 (by change nodeDef212_cc z.2.1 = 0; rw [ht, nodeDef212_cc_zero])
      change P1ClsC0NF (LB x) m (nodeDef212_ccInv (p1ijR0 (p1ijS l m z.2.2))) b at hnf0
      change p1Pt b 2 = z.1 at hb
      set a' := nodeDef212_ccInv (p1ijR0 (p1ijS l m z.2.2)) with ha'
      have hcc : nodeDef212_cc a' = p1ijR0 (p1ijS l m z.2.2) := nodeDef212_cc_ccInv zR
      have ha'0 : a' ≠ 0 := fun h => zR0 (by rw [← hcc, h, nodeDef212_cc_zero])
      have hkz : p1clsKap m a' = z.2.2 := by
        rw [p1ij_kap_eq m ha'0, hcc]
        exact (p1ij_S_CW hl hzD.2.2.1 m).resolve_right zC
      rcases hnf0 with ⟨h, -⟩ | ⟨h0', hah, h01⟩
      · exact absurd h ha'0
      have key : ∀ κ (_ : p1clsKap m a' = κ) (hκ : P1TripLam l κ), P1ClsTNF (LB x) l κ hκ b := by
        rintro _ rfl hκ
        exact p1cls_C01_T hκ h01
      have hTNF := key _ hkz hzD.2.2
      have hevX : EVc x = p1cmTCfg i j l z := by
        have hzz : z = (z.1, 0, z.2.2) := Prod.ext rfl (Prod.ext ht rfl)
        rw [hzz, p1cm_TCfg_zero i j l hzD.1 z.2.2]
        exact (p1cls_TNF_ev hTNF).trans (by rw [hb])
      obtain ⟨x', -, hπ', -, hn'⟩ := p1ins_thT_spec (D := D) (In := In) (h322 := h322)
        (N := N) (hT := hT) (k' := k') (δ' := δ')
        ⟨_, hx, hevX, fun _ => ⟨_, rfl, hzD.2.2, _, hb, hTNF⟩⟩
      obtain ⟨y', hy', _, b', hb', hn''⟩ := hn' ht
      rw [← hπ', ← hy']
      exact p1cls_pi_eq_of_iso (p1inp_labelReflIso D) (p1cls_iso_T hn'' hTNF (hb'.trans hb.symm))
    · have hevX : EVc x = p1cmTCfg i j l z :=
        p1cm_CP_injective m ((h1 (nodeDef212_cc_ne_zero ht)).trans (p1ij_T_cfg m i j l hzD.1))
      rw [p1ins_thT_eq_sm D In h322 N hT k' δ' hnf hzD ht]
      exact (p1ins_cls_eq_sm D In h322 N hT k' δ' hnf hx (p1ins_TCfg_mem hzD ht) hevX).symm
  exact hcont.continuousWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_iff.2 heq)
    (heq.self_of_nhds hz)

include hσ hC in
/-- **`Θ_C` is continuous over `a₁ = 0` for `|a₂| < p1invRa D.CC`**, in particular at the
parameters `(q₀, 0, 0)` of the chains. -/
theorem p1ij_contC (hnf : P1InpNF D In h322 N hT k' δ') (m i j : Fin 3)
    {z₀ : S2 × ℂ × ℂ} (hz : P1cmCDom i j z₀) (h1 : z₀.2.1 = 0) (h2 : ‖z₀.2.2‖ < p1invRa D.CC) :
    ContinuousWithinAt (ThC m i j) {z | P1cmCDom i j z} z₀ := by
  obtain ⟨q₀, a₁, a₂⟩ := z₀
  change a₁ = 0 at h1
  subst h1
  change ‖a₂‖ < p1invRa D.CC at h2
  obtain ⟨jC, hq⟩ := hC m q₀
  have ha2 : ‖a₂‖ < 1 / 2 := hz.2.2
  obtain ⟨hC1, hR0⟩ := p1ij_corner_CR (nodeDef212_cc a₂)
  obtain ⟨cl, hclc, hcl⟩ := p1ij_univ D In h322 N hT k' δ' hσ m jC i j hq hz.1
    (by rw [hC1]; exact one_ne_zero) (by rw [hR0]; exact nodeDef212_norm_cc_lt ha2)
    (by rw [hR0, nodeDef212_ccInv_cc]; exact h2)
  set G : S2 × ℂ × ℂ → S2 × ℂ × (ℂ × ℂ × ℂ) := fun z => (z.1, nodeDef212_cc z.2.1,
    (1, nodeDef212_cc z.2.2, -Complex.I * nodeDef212_cc z.2.2)) with hG
  have hG0 : G (q₀, 0, a₂) = (q₀, 0, (1, nodeDef212_cc a₂, -Complex.I * nodeDef212_cc a₂)) := by
    simp only [hG, nodeDef212_cc_zero]
  have hc2 : Continuous fun z : S2 × ℂ × ℂ => nodeDef212_cc z.2.2 :=
    nodeDef212_continuous_cc.comp (continuous_snd.comp continuous_snd)
  have hGc : Continuous G :=
    continuous_fst.prodMk ((nodeDef212_continuous_cc.comp
      (continuous_fst.comp continuous_snd)).prodMk
        (continuous_const.prodMk (hc2.prodMk (continuous_const.mul hc2))))
  have hGt : Tendsto G (𝓝 (q₀, 0, a₂))
      (𝓝 (q₀, 0, (1, nodeDef212_cc a₂, -Complex.I * nodeDef212_cc a₂))) := by
    have h := hGc.tendsto (q₀, 0, a₂); rwa [hG0] at h
  have hcont : ContinuousAt (fun z => cl (G z)) (q₀, 0, a₂) :=
    ContinuousAt.comp (g := cl) (f := G) (by rw [hG0]; exact hclc) hGc.continuousAt
  have heq : ∀ᶠ z in 𝓝 (q₀, (0 : ℂ), a₂), z ∈ {z | P1cmCDom i j z} →
      ThC m i j z = cl (G z) := by
    filter_upwards [hGt.eventually hcl] with z ⟨x, hx, hπ, h1, h0⟩ hzD
    rw [hπ]
    by_cases ht : z.2.1 = 0
    · obtain ⟨b, hb, hnf0⟩ := h0 (by change nodeDef212_cc z.2.1 = 0; rw [ht, nodeDef212_cc_zero])
      change P1ClsC0NF (LB x) m (nodeDef212_ccInv (p1ijR0 (1, nodeDef212_cc z.2.2,
        -Complex.I * nodeDef212_cc z.2.2))) b at hnf0
      change p1Pt b 2 = z.1 at hb
      rw [(p1ij_corner_CR (nodeDef212_cc z.2.2)).2, nodeDef212_ccInv_cc] at hnf0
      have hevX : p1cptCP m (EVc x) = p1cmCTrip i j z := by
        have hzz : z = (z.1, 0, z.2.2) := Prod.ext rfl (Prod.ext ht rfl)
        rw [hzz, p1cm_CTrip_zero i j hzD.1 z.2.2]
        have e : EVc x = (z.1, z.1, z.1) := (p1inv_C0NF_ev hnf0).trans (by rw [hb])
        rw [e]; exact p1cm_CP_diag m z.1
      obtain ⟨x', -, hπ', -, hn'⟩ := p1ins_thC_spec (D := D) (In := In) (h322 := h322)
        (N := N) (hT := hT) (k' := k') (δ' := δ') (m := m) (i := i) (j := j) (z := z)
        ⟨_, hx, hevX, fun _ => ⟨_, rfl, _, hb, hnf0⟩⟩
      obtain ⟨y', hy', b', hb', hn''⟩ := hn' ht
      rw [← hπ', ← hy']
      exact p1cls_pi_eq_of_iso (p1inp_labelReflIso D) (p1cls_iso_C0 hn'' hnf0 (hb'.trans hb.symm))
    · have hevX : p1cptCP m (EVc x) = p1cmCTrip i j z :=
        (h1 (nodeDef212_cc_ne_zero ht)).trans (p1ij_C_cfg i j z)
      obtain ⟨x', hx', hπ', hev', -⟩ := p1ins_thC_spec (D := D) (In := In) (h322 := h322)
        (N := N) (hT := hT) (k' := k') (δ' := δ') (m := m) (i := i) (j := j) (z := z)
        ⟨_, hx, hevX, fun h => absurd h ht⟩
      rw [← hπ']
      refine p1ins_uniq D In h322 N hT k' δ' hnf x' hx' x hx
        (p1cm_CP_injective m (hev'.trans hevX.symm)) ?_
      have e : EVc x' = p1insCPinv m (p1cmCTrip i j z) :=
        p1cm_CP_injective m (hev'.trans (p1ins_CP_inv m _).symm)
      rw [e]
      exact p1inz_cfg_not_diag hzD ht
  exact hcont.continuousWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_iff.2 heq)
    (heq.self_of_nhds hz)

/-- **The nodal input near the diagonal of two values**: `P1InzNodal` without the continuity of
`Θ_T` and `Θ_C`. -/
structure P1IjNodal : Prop where
  exN : ∀ p : S2 × S2 × S2, p ∉ p1Conf3 → ¬ P1cmDiag p → p1inuSpr p < 4 * D.εN →
    ∃ x ∈ ZS, EVc x = p
  contN : ∀ (s m : Fin 3) (z : S2 × S2 × ℂ), P1cmNDom m z → z.2.2 = 0 →
    dist z.1 z.2.1 < 4 * D.εN → ContinuousWithinAt (ThN s m) {z | P1cmNDom m z} z

include hσ hC in
/-- **`P1InzNodal K` from `P1IjNodal`** for `p1invK D.CC ⊆ K`, when the corner charts reach every
node value: `contT` is `p1ij_contT`, and `contC` is `p1ij_contC` at `a₂ = 0` and
`p1inz_contC_of_contT` with `p1ij_contT` at `a₂ ≠ 0`. -/
theorem p1ij_inzNodal {K : Set ℂ} (hK : p1invK D.CC ⊆ K) (hnf : P1InpNF D In h322 N hT k' δ')
    (H : P1IjNodal D In h322 N hT k' δ') : P1InzNodal D In h322 N hT k' δ' K where
  exN := H.exN
  contN := H.contN
  contT i j l z hz ha hk := p1ij_contT D In h322 N hT k' δ' hσ hC hnf i j l hz ha
    fun h => hk (hK h)
  contC m i j z hz h1 h := by
    by_cases h0 : z.2.2 = 0
    · exact p1ij_contC D In h322 N hT k' δ' hσ hC hnf m i j hz h1
        (by rw [h0, norm_zero]; exact p1invRa_pos D.CC)
    · obtain ⟨l, hl⟩ := p1cls_kap_lam m h0 hz.2.2
      exact p1inz_contC_of_contT D In h322 N hT k' δ' hnf hz h1 h0 hl
        (p1ij_contT D In h322 N hT k' δ' hσ hC hnf i j l
          ⟨hz.1, by rw [norm_zero]; norm_num, hl⟩ rfl fun h' => h.resolve_left h0 (hK h'))

/-- **`P1IjNodal` asks no more than `P1InzNodal K`.** -/
theorem p1ij_nodal_of {K : Set ℂ} (H : P1InzNodal D In h322 N hT k' δ' K) :
    P1IjNodal D In h322 N hT k' δ' where
  exN := H.exN
  contN := H.contN

end Cont

/-! ## 3. Theorem 1.12 on the family -/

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
every covering family `F : P1FinFam`, as `memoir_theorem_1_12_p1_main_inv3` with the nodal input
`P1InzNodal (p1inyFamK F)` replaced by `P1IjNodal`: the continuity of `Θ_T` and `Θ_C` over
`a₁ = 0` off the cross-ratios reached at `D₁₂₃` is proved (`p1ij_inzNodal`, from `P1FinFam.ccov`,
`p1fin_sig` and `p1fin_nf_trGP`).  The other inputs are those of
`memoir_theorem_1_12_p1_main_inv3`. -/
theorem memoir_theorem_1_12_p1_main_inv4 (τD : P1DiscData)
    (hor : P1OriModel F.D (IN) (H322) (NN) hT k' δ')
    (hN : P1IjNodal F.D (IN) (H322) (NN) hT k' δ') :
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1oriRep F.D (IN) (H322) (NN) hT k' δ' hor) (gwEv (EV) (CV)) τD 1 ∧
      (1 : ℝ) ≠ 0 := by
  obtain ⟨hnf, -⟩ := p1fin_nf_trGP F (IN) (H322) hT k' δ'
  exact memoir_theorem_1_12_p1_main_inv3 F hNN hNC hTT hTC hCC nodal hT k' δ' τD hor
    (p1ij_inzNodal F.D (IN) (H322) (NN) hT k' δ' (p1fin_sig F) F.ccov subset_union_left hnf hN)

end Fam

end GWMemoir
