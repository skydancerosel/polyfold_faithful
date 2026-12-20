import GWMemoir.P1Inp16
import GWMemoir.P1CornerKapA

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the zeros over the small diagonal at the
cross-ratios near `0`, `1`, `∞` and on the chains, from the corner charts over `a₁ = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the corner charts),
Theorem 1.12 (p. 9) and Remark 4.10 (compactness), for genus `0`, three marked points,
`Q = ℙ¹ = S²`.

The ghost coordinates of the three corners are `κ₁(c) = (1 - c)/(1 + ic)` (near `1`),
`κ₀(c) = (1 + ic)/((1 + i)c)` (near `∞`) and `κ₂(c) = (1 + i)c/(1 + ic)` (near `0`), with the
inverses `c = κ₁(κ)`, `c = 1/(κ(1 + i) - i)` and `c = κ/((1 + i) - iκ)`; `a₂ = c⁻¹(c)` is small
for `c` small.  So for `ρ = p1invRho ρa` every `κ ≠ 0, 1` off the region `P1cptKRegion ρ` is
`κ_m(c(a₂))` for some corner `m` and some `0 < |a₂| < ρa` (`p1inv_kap_reach`).  When the corner
charts of a family reach every node value (`P1InvCCov D`), the zeros of `GWMemoir.p1inv_C_of_mem`
over `a₁ = 0`, `a₂ ≠ 0` give the normal forms at `D₁₂₃` for these `κ` (`p1cls_C01_T`), and the
zeros over `a₁ = a₂ = 0` the chain normal forms: the existence conditions `exT` and `exC` of
`GWMemoir.P1InuNodalK` for `K = p1invK D.CC`.

## Main results

* `p1inv_kap0`, `p1inv_kap2`: the inverses of `κ₀` and `κ₂`; `p1invRho`, `p1invRho_pos`;
  **`p1inv_kap_reach`**: every `κ ≠ 0, 1` off `P1cptKRegion (p1invRho ρa)` is `κ_m(c(a₂))`,
  `0 < |a₂| < ρa`;
* `P1InvCCov D`: the corner charts `C_{s,j}` reach every node value, for every `s`;
* **`p1inv_exT_off`**, **`p1inv_exC_off`**: `exT` for `κ ∉ p1invK D.CC` and `exC` for `a₂ = 0` or
  `κ_m(c(a₂)) ∉ p1invK D.CC`;
* `P1InvNodal`: `P1InuNodalK` without `exT` and `exC`; **`p1inv_nodalK`**: `P1InuNodalK` for
  `K = p1invK D.CC` from `P1InvNodal` and `P1InvCCov D`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The cross-ratios off a compact region -/

section Kap

lemma p1inv_one_add_I_ne : (1 + Complex.I : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

lemma p1inv_one_le_norm : (1 : ℝ) ≤ ‖(1 + Complex.I : ℂ)‖ := by
  have h := Complex.abs_re_le_norm (1 + Complex.I)
  simpa using h

/-- **The inverse of `κ₀`**: `κ₀(1/(κ(1 + i) - i)) = κ`. -/
lemma p1inv_kap0 {κ : ℂ} (hD : κ * (1 + Complex.I) - Complex.I ≠ 0) :
    p1cmKap0 (1 / (κ * (1 + Complex.I) - Complex.I)) = κ := by
  have h1 := p1inv_one_add_I_ne
  unfold p1cmKap0
  field_simp
  ring

/-- **The inverse of `κ₂`**: `κ₂(κ/((1 + i) - iκ)) = κ`. -/
lemma p1inv_kap2 {κ : ℂ} (hD : (1 + Complex.I) - Complex.I * κ ≠ 0) :
    p1cmKap2 (κ / ((1 + Complex.I) - Complex.I * κ)) = κ := by
  have h1 := p1inv_one_add_I_ne
  unfold p1cmKap2
  have h2 : (1 + Complex.I) - Complex.I * κ + Complex.I * κ ≠ 0 := by ring_nf; exact h1
  field_simp
  ring

/-- `a₂ = c⁻¹(c)` for `0 < |c| < min(η, p1ckR ρa)`: `0 < |a₂| < ρa`, `c(a₂) = c`. -/
lemma p1inv_cinv {ρa : ℝ} (hρa : 0 < ρa) {c : ℂ} (hc0 : c ≠ 0)
    (hc : ‖c‖ < min sdnl_η (p1ckR ρa)) :
    sdnl_cinv c ≠ 0 ∧ ‖sdnl_cinv c‖ < ρa ∧ nodeSa_c (sdnl_cinv c) = c := by
  have hη : ‖c‖ < sdnl_η := hc.trans_le (min_le_left _ _)
  obtain ⟨h0, -, he⟩ := sdnl_cinv_spec hc0 hη
  exact ⟨h0, p1ck_norm_cinv_lt hρa hc0 hη (hc.trans_le (min_le_right _ _)), he⟩

/-- **The size of the region left to the corners**:
`ρ = min (1/2, ρ₀(ρa), min(η, p1ckR ρa)/2)`. -/
def p1invRho (ρa : ℝ) : ℝ := min (1 / 2) (min (p1ckRho0 ρa) (min sdnl_η (p1ckR ρa) / 2))

lemma p1invRho_pos (ρa : ℝ) : 0 < p1invRho ρa :=
  lt_min (by norm_num) (lt_min (p1ckRho0_pos ρa)
    (half_pos (lt_min p1pm_η_pos (p1ckR_pos ρa))))

lemma p1invRho_le_half (ρa : ℝ) : p1invRho ρa ≤ 1 / 2 := min_le_left _ _

lemma p1invRho_le_rho0 (ρa : ℝ) : p1invRho ρa ≤ p1ckRho0 ρa :=
  (min_le_right _ _).trans (min_le_left _ _)

lemma p1invRho_two_mul (ρa : ℝ) : 2 * p1invRho ρa ≤ min sdnl_η (p1ckR ρa) := by
  have h : p1invRho ρa ≤ min sdnl_η (p1ckR ρa) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  linarith

/-- **Near `∞`**: for `|κ| > ρ⁻¹`, `ρ ≤ 1/2`, `c = 1/(κ(1 + i) - i)` has `0 < |c| < 2ρ`. -/
lemma p1inv_c0_small {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) {κ : ℂ} (hκ : ρ⁻¹ < ‖κ‖) :
    κ * (1 + Complex.I) - Complex.I ≠ 0 ∧
      ‖1 / (κ * (1 + Complex.I) - Complex.I)‖ < 2 * ρ := by
  have hρκ : 1 < ρ * ‖κ‖ := by
    have := mul_lt_mul_of_pos_left hκ hρ
    rwa [mul_inv_cancel₀ hρ.ne'] at this
  have hD : ‖κ‖ - 1 ≤ ‖κ * (1 + Complex.I) - Complex.I‖ := by
    have h1 := p1inv_one_le_norm
    have h2 := norm_sub_norm_le (κ * (1 + Complex.I)) Complex.I
    rw [norm_mul, Complex.norm_I] at h2
    nlinarith [norm_nonneg κ]
  have hpos : 0 < ‖κ * (1 + Complex.I) - Complex.I‖ := by nlinarith
  refine ⟨norm_pos_iff.1 hpos, ?_⟩
  rw [norm_div, norm_one, div_lt_iff₀ hpos]
  nlinarith

/-- **Near `0`**: for `0 < |κ| < ρ ≤ 1/2`, `c = κ/((1 + i) - iκ)` has `0 < |c| < 2ρ`. -/
lemma p1inv_c2_small {ρ : ℝ} (hρ2 : ρ ≤ 1 / 2) {κ : ℂ} (hκ0 : κ ≠ 0) (hκ : ‖κ‖ < ρ) :
    (1 + Complex.I) - Complex.I * κ ≠ 0 ∧ κ / ((1 + Complex.I) - Complex.I * κ) ≠ 0 ∧
      ‖κ / ((1 + Complex.I) - Complex.I * κ)‖ < 2 * ρ := by
  have hD : 1 - ‖κ‖ ≤ ‖(1 + Complex.I) - Complex.I * κ‖ := by
    have h1 := p1inv_one_le_norm
    have h2 := norm_sub_norm_le (1 + Complex.I) (Complex.I * κ)
    rw [norm_mul, Complex.norm_I, one_mul] at h2
    linarith
  have hpos : 0 < ‖(1 + Complex.I) - Complex.I * κ‖ := by linarith
  have hne := norm_pos_iff.1 hpos
  refine ⟨hne, div_ne_zero hκ0 hne, ?_⟩
  rw [norm_div, div_lt_iff₀ hpos]
  nlinarith [norm_nonneg κ]

/-- **The cross-ratios off `P1cptKRegion (p1invRho ρa)` are corner coordinates**: every
`κ ≠ 0, 1` with `κ ∉ P1cptKRegion (p1invRho ρa)` is `κ_m(c(a₂))` for a corner `m` and some
`0 < |a₂| < ρa` (`m = 2` near `0`, `m = 1` near `1`, `m = 0` near `∞`). -/
theorem p1inv_kap_reach {ρa : ℝ} (hρa : 0 < ρa) {κ : ℂ} (h0 : κ ≠ 0) (h1 : κ ≠ 1)
    (hK : ¬ P1cptKRegion (p1invRho ρa) κ) :
    ∃ (m : Fin 3) (a₂ : ℂ), a₂ ≠ 0 ∧ ‖a₂‖ < ρa ∧ p1clsKap m a₂ = κ := by
  set ρ := p1invRho ρa with hρdef
  have hρ : 0 < ρ := p1invRho_pos ρa
  have hρ2 : ρ ≤ 1 / 2 := p1invRho_le_half ρa
  have hρc : 2 * ρ ≤ min sdnl_η (p1ckR ρa) := p1invRho_two_mul ρa
  by_cases ha : ‖κ‖ < ρ
  · obtain ⟨hD, hc0, hc⟩ := p1inv_c2_small hρ2 h0 ha
    obtain ⟨a0, aρ, ac⟩ := p1inv_cinv hρa hc0 (hc.trans_le hρc)
    refine ⟨2, _, a0, aρ, ?_⟩
    change p1cmKap2 (nodeSa_c _) = κ
    rw [ac, p1inv_kap2 hD]
  by_cases hb : ρ⁻¹ < ‖κ‖
  · obtain ⟨hD, hc⟩ := p1inv_c0_small hρ hρ2 hb
    have hc0 : 1 / (κ * (1 + Complex.I) - Complex.I) ≠ 0 := one_div_ne_zero hD
    obtain ⟨a0, aρ, ac⟩ := p1inv_cinv hρa hc0 (hc.trans_le hρc)
    refine ⟨0, _, a0, aρ, ?_⟩
    change p1cmKap0 (nodeSa_c _) = κ
    rw [ac, p1inv_kap0 hD]
  have hc : ‖κ - 1‖ < ρ := by
    by_contra h
    exact hK ⟨not_lt.1 ha, not_lt.1 hb, not_lt.1 h⟩
  obtain ⟨a0, aρ, -, hk⟩ := p1ckInv_spec hρa h1 (hc.trans_le (p1invRho_le_rho0 ρa))
  exact ⟨1, _, a0, aρ, hk⟩

/-- **The region of cross-ratios of a chart on the chain**: `P1cptKRegion (p1invRho ρa)`,
`ρa = p1invRa C`. -/
def p1invK (C : NTChart chain3 ntCentre3) : Set ℂ :=
  {κ | P1cptKRegion (p1invRho (p1invRa C)) κ}

lemma p1invK_compact (C : NTChart chain3 ntCentre3) : IsCompact (p1invK C) :=
  p1inu_kRegion_compact _

lemma p1invK_ne (C : NTChart chain3 ntCentre3) : (0 : ℂ) ∉ p1invK C ∧ (1 : ℂ) ∉ p1invK C :=
  p1inu_kRegion_ne (p1invRho_pos _)

lemma p1invRa_le_half (C : NTChart chain3 ntCentre3) : p1invRa C ≤ 1 / 2 :=
  (min_le_right _ _).trans (p1cuRho_le_half C)

end Kap

/-! ## 2. `exT` and `exC` off the region -/

/-- **The corner charts reach every node value**: for every corner `s` and every `q ∈ S²` there
is a chart `C_{s,j}` with `q ∈ p1invUC D.CC κ_{s,j} r_{s,j}`. -/
def P1InvCCov {nN nT nC : ℕ} (D : P1GData2 nN nT nC) : Prop :=
  ∀ (s : Fin 3) (q : S2), ∃ j : Fin nC, q ∈ p1invUC D.CC (D.κC s j) (D.rC s j)

section Off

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

include hσ hC in
/-- **`exT` off the region**: under `P1InvCCov D`, for `κ ∉ p1invK D.CC` there is a zero with
the values `(q, q, q)` in the normal form `P1ClsTNF λ κ` at some `b` with `b₂ = q`: a zero of a
corner chart over `a₁ = 0` at `a₂` with `κ_m(c(a₂)) = κ` (`p1cls_C01_T`). -/
theorem p1inv_exT_off (i j : Fin 3) (l : ℂ) (q : S2) (κ : ℂ) (hz : P1cmTDom i j l (q, 0, κ))
    (hκ : κ ∉ p1invK D.CC) :
    ∃ x ∈ ZS, EVc x = (q, q, q) ∧ ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧
      ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsTNF (LB y) l κ hz.2.2 b := by
  obtain ⟨m, a₂, h0, ha, hk⟩ := p1inv_kap_reach (p1invRa_pos D.CC) hz.2.2.1 hz.2.2.2.1 hκ
  subst hk
  obtain ⟨j', hq⟩ := hC m q
  obtain ⟨x, hx, hev, b, hb, hn⟩ := p1inv_C_of_mem D In h322 N hT k' δ' hσ m j' hq ha
  rcases hn with ⟨h, -⟩ | ⟨h0', ha', hn⟩
  · exact absurd h h0
  · exact ⟨x, hx, hev, x, rfl, b, hb, p1cls_C01_T hz.2.2 hn⟩

include hσ hC in
/-- **`exC` off the region**: under `P1InvCCov D`, for `a₂ = 0` (a zero of a corner chart over
`a₁ = a₂ = 0`) or `κ_m(c(a₂)) ∉ p1invK D.CC` (`p1inv_exT_off` and `p1cls_TNF_C01`). -/
theorem p1inv_exC_off (m i j : Fin 3) (q : S2) (a₂ : ℂ) (hz : P1cmCDom i j (q, 0, a₂))
    (h : a₂ = 0 ∨ p1clsKap m a₂ ∉ p1invK D.CC) :
    ∃ x ∈ ZS, EVc x = (q, q, q) ∧ ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧
      ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsC0NF (LB y) m a₂ b := by
  by_cases h0 : a₂ = 0
  · subst h0
    obtain ⟨j', hq⟩ := hC m q
    obtain ⟨x, hx, hev, b, hb, hn⟩ := p1inv_C_of_mem D In h322 N hT k' δ' hσ m j' hq
      (by rw [norm_zero]; exact p1invRa_pos D.CC)
    exact ⟨x, hx, hev, x, rfl, b, hb, hn⟩
  · have hκ : p1clsKap m a₂ ∉ p1invK D.CC := h.resolve_left h0
    have ha : ‖a₂‖ < 1 / 2 := hz.2.2
    obtain ⟨l, hl⟩ := p1cls_kap_lam m h0 ha
    have hzT : P1cmTDom i j l (q, 0, p1clsKap m a₂) :=
      ⟨hz.1, by simp only [norm_zero]; norm_num, hl⟩
    obtain ⟨x, hx, hev, y, hy, b, hb, hn⟩ :=
      p1inv_exT_off D In h322 N hT k' δ' hσ hC i j l q _ hzT hκ
    exact ⟨x, hx, hev, y, hy, b, hb, Or.inr ⟨h0, ha, p1cls_TNF_C01 h0 ha hn⟩⟩

/-- **The nodal input left**: `P1InuNodalK` without the existence conditions `exT` and `exC`,
i.e. the zeros over the small diagonal near it (`exN` for spread `< 4 εN`) and the continuity of
the classes `Θ` at the nodal parameters. -/
structure P1InvNodal : Prop where
  exN : ∀ p : S2 × S2 × S2, p ∉ p1Conf3 → ¬ P1cmDiag p → p1inuSpr p < 4 * D.εN →
    ∃ x ∈ ZS, EVc x = p
  contN : ∀ (s m : Fin 3) (z : S2 × S2 × ℂ), P1cmNDom m z → z.2.2 = 0 →
    ContinuousWithinAt (p1insThN D In h322 N hT k' δ' s m) {z | P1cmNDom m z} z
  contT : ∀ (i j : Fin 3) (l : ℂ) (z : S2 × ℂ × ℂ), P1cmTDom i j l z → z.2.1 = 0 →
    ContinuousWithinAt (p1insThT D In h322 N hT k' δ' i j l) {z | P1cmTDom i j l z} z
  contC : ∀ (m i j : Fin 3) (z : S2 × ℂ × ℂ), P1cmCDom i j z → (z.2.1 = 0 ∨ z.2.2 = 0) →
    ContinuousWithinAt (p1insThC D In h322 N hT k' δ' m i j) {z | P1cmCDom i j z} z

include hσ hC in
/-- **`P1InuNodalK` for `K = p1invK D.CC` from `P1InvNodal`** when the corner charts reach every
node value: `exT` and `exC` are `p1inv_exT_off` and `p1inv_exC_off`. -/
theorem p1inv_nodalK (H : P1InvNodal D In h322 N hT k' δ') :
    P1InuNodalK D In h322 N hT k' δ' (p1invK D.CC) where
  exN := H.exN
  exT := p1inv_exT_off D In h322 N hT k' δ' hσ hC
  exC := p1inv_exC_off D In h322 N hT k' δ' hσ hC
  contN := H.contN
  contT := H.contT
  contC := H.contC

/-- **`P1InvNodal` is weaker than `P1InuNodalK`** (witness of satisfiability relative to the
earlier input). -/
theorem p1inv_nodal_of {K : Set ℂ} (H : P1InuNodalK D In h322 N hT k' δ' K) :
    P1InvNodal D In h322 N hT k' δ' where
  exN := H.exN
  contN := H.contN
  contT := H.contT
  contC := H.contC

end Off

end GWMemoir
