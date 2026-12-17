import GWMemoir.NTIdxZero

/-!
# The level-`0` operators of the filled section of a tree chart for `a ≠ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.23 (1)
(p. 118) and (4.18) (p. 116), for the filled section `f̃(a, x) = S_a x + N(x) + c(a)` of a tree
chart (`GWMemoir.nt_fill_eq`); the generalization of `GWMemoir.P1NCUFill` §§2–5 from one node to
the nodes of a tree.

Write `P_a(x) = S_a + D N(x)` on level `0`.  At the node `j`, for `0 < |b| < r⁽ʲ⁾`, the model is
`T⁽ʲ⁾_b = H_b (D + K_b)` (`GWMemoir.ntSmGlueFam_eq_hatScale`), `H_b = 1 + Θ_b` the hat scale at
the two necks of `j`, `Θ_b = 1 − π̂_b` an idempotent, `K_b` sc⁺.  So

  `T⁽ʲ⁾_b − T⁽ʲ⁾_0 = Θ⁽ʲ⁾_b D + H_b K_b`   (`ntIdx_filled_sub`; `Θ⁽ʲ⁾_0 = 0`, `K⁽ʲ⁾_0 = 0`).

With `Uⱼ = Θ⁺ⱼ`, `R₂ⱼ = Θ⁻ⱼ`, `Q₂ⱼ` and the second identity `D R₂ⱼ = Q₂ⱼ P_0(x) + K₂ⱼ`
(`GWMemoir.ntIdx_DR₂`):

  `P_a(x) = P_0(x) + Σⱼ Uⱼ Θ⁽ʲ⁾_{aⱼ} Q₂ⱼ P_0(x) + C`,  `C = Σⱼ Uⱼ (Θ⁽ʲ⁾_{aⱼ} K₂ⱼ + H K R₂ⱼ)`

compact (**`ntIdx_factor`**).  The values of `Θ⁽ʲ⁾` have no disc blocks and neck rows only at the
necks of `j`, so `Q₂ᵢ Uⱼ Θ⁽ʲ⁾ = δᵢⱼ Θ⁽ʲ⁾` (`ntIdx_Q₂_up`, from `GWMemoir.ntPtd_Q₂_up_self`,
`GWMemoir.ntPtd_Q₂_up_of_ne`).  By `GWMemoir.ntIdx_fredholm_factor`, `P_a(x)` is Fredholm with
the index of `P_0(x)` (**`ntIdx_HF`**).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Metric Module
open Polyfold

noncomputable section

namespace GWMemoir

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "FC" => fibreSc jStd C.A C.δ C.h0 C.hmono (ntRegFD C)
local notation "VV" => Fin T.k → ℂ

set_option quotPrecheck false in
local notation "TT" j => (ntFiMod C j).M.T
set_option quotPrecheck false in
local notation "UU" j => ntFiUp C j (ntFiMod C j).hdF
set_option quotPrecheck false in
local notation "PN" j => T.ntSmNodeAt jStd C.G C.δ C.h0 C.hmono C.hA C.hG C.hδ0 C.hδ j

/-! ## 1. The hat scale and `K` at a node -/

section Node

open scoped Classical in
/-- **`Θ⁽ʲ⁾_b = H_b − 1 = 1 − π̂_b`** at the two necks of the node `j` on level `0` of the fibre
along the constant map, for `0 < |b| < r⁽ʲ⁾`; `0` otherwise. -/
def ntIdxTh (j : Fin T.k) (b : ℂ) : (FC) 0 →L[ℝ] (FC) 0 :=
  if h : ntSmSmall (PN j) b then
    ((ntSmHatScale jStd C.δ C.h0 C.hmono (PN j) h.1 h.2).lvl 0 : (FC) 0 →L[ℝ] (FC) 0) - 1
  else 0

open scoped Classical in
/-- **`H_b K_b`** at the node `j` on level `0`, for `0 < |b| < r⁽ʲ⁾`; `0` otherwise. -/
def ntIdxK (j : Fin T.k) (b : ℂ) : (SC) 0 →L[ℝ] (FC) 0 :=
  if h : ntSmSmall (PN j) b then
    ((ntSmHatScale jStd C.δ C.h0 C.hmono (PN j) h.1 h.2).lvl 0 : (FC) 0 →L[ℝ] (FC) 0).comp
      ((ntSmGlueK jStd C.δ C.h0 C.hmono (PN j) h.1 h.2).toScOperator 0)
  else 0

/-- The value of `Θ⁽ʲ⁾_b` on the blocks: `1 − π̂_b` at the two necks of `j`. -/
lemma ntIdxTh_val (j : Fin T.k) {b : ℂ} (h : ntSmSmall (PN j) b) (z : (FC) 0) :
    (ntIdxTh C j b z).1 = ntThL C.δ C.h0 C.hmono Neck.isCutoff_stdCutoff (Neck.glLength b)
      (Neck.glTwist b)
      (ntNodeX C.A j) (ntNodeY C.A j) 0 z.1 := by
  unfold ntIdxTh
  rw [dif_pos h]
  change ((ntSmHatScale jStd C.δ C.h0 C.hmono (PN j) h.1 h.2).lvl 0 z).1 - z.1 = _
  change (z.1 + (1 : ℝ) • _) - z.1 = _
  rw [one_smul, add_sub_cancel_left]
  rfl

/-- **`Θ⁽ʲ⁾_b` is idempotent.** -/
lemma ntIdxTh_idem (j : Fin T.k) (b : ℂ) (z : (FC) 0) :
    ntIdxTh C j b (ntIdxTh C j b z) = ntIdxTh C j b z := by
  by_cases h : ntSmSmall (PN j) b
  · apply Subtype.ext
    rw [ntIdxTh_val C j h, ntIdxTh_val C j h]
    exact ntThL_idem (ntNodeX_ne_ntNodeY C.A j) _
  · unfold ntIdxTh
    rw [dif_neg h]
    rfl

/-- **The values of `Θ⁽ʲ⁾_b` have no disc blocks and neck rows only at the necks of `j`.** -/
lemma ntIdxTh_rows (j : Fin T.k) (b : ℂ) (z : (FC) 0) :
    (ntIdxTh C j b z).1.1 = 0 ∧ ∀ o, ¬ ntNeckOf C j o.1 → (ntIdxTh C j b z).1.2 o = 0 := by
  by_cases h : ntSmSmall (PN j) b
  · rw [ntIdxTh_val C j h]
    refine ⟨ntThL_fst _, fun o ho => ?_⟩
    have hx : o.1 ≠ ntNodeX C.A j := fun e => ho (e ▸ ntPtd_neckOf_X C j)
    have hy : o.1 ≠ ntNodeY C.A j := fun e => ho (e ▸ ntPtd_neckOf_Y C j)
    exact ntThL_other hx hy _ o.2
  · have e : ntIdxTh C j b z = 0 := by
      unfold ntIdxTh
      rw [dif_neg h]
      rfl
    rw [e]
    exact ⟨rfl, fun _ _ => rfl⟩

/-- `H_b K_b` is compact on level `0`. -/
lemma ntIdxK_isCompactOperator (j : Fin T.k) (b : ℂ) : IsCompactOperator (ntIdxK C j b) := by
  unfold ntIdxK
  split_ifs with h
  · exact ((ntSmGlueK jStd C.δ C.h0 C.hmono (PN j) h.1 h.2).isCompactOperator 0).clm_comp
      ((ntSmHatScale jStd C.δ C.h0 C.hmono (PN j) h.1 h.2).lvl 0 : (FC) 0 →L[ℝ] (FC) 0)
  · exact isCompactOperator_zero

/-- **`T⁽ʲ⁾_b − T⁽ʲ⁾_0 = Θ⁽ʲ⁾_b T⁽ʲ⁾_0 + H_b K_b`** on level `0`, for every `b`. -/
lemma ntIdx_filled_sub (j : Fin T.k) (b : ℂ) (v : (SC) 0) :
    (TT j) b 0 v - (TT j) 0 0 v = ntIdxTh C j b ((TT j) 0 0 v) + ntIdxK C j b v := by
  have h0 : (TT j) 0 = ntCrSc jStd (PN j).hX (PN j).hsm (PN j).G C.δ C.h0 C.hmono (PN j).hdS
      (PN j).hdF :=
    ntSmGlueFam_of_not jStd C.δ C.h0 C.hmono (PN j) fun h => h.1 rfl
  by_cases h : ntSmSmall (PN j) b
  · have e : (TT j) b 0 v = (ntSmHatScale jStd C.δ C.h0 C.hmono (PN j) h.1 h.2).lvl 0
        (ntSmGluePOp jStd C.δ C.h0 C.hmono (PN j) b 0 v) :=
      ntSmGlueFam_eq_hatScale jStd C.δ C.h0 C.hmono (PN j) h 0 v
    rw [e, ntSmGluePOp, ntSmGlueKPlus_of jStd C.δ C.h0 C.hmono (PN j) h, h0]
    unfold ntIdxTh ntIdxK
    rw [dif_pos h, dif_pos h]
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, _root_.one_apply_eq_self,
      ContinuousLinearEquiv.coe_coe, ScOperator.add_apply, map_add]
    abel
  · have e : (TT j) b = (TT j) 0 := by
      change ntSmGlueFam jStd C.δ C.h0 C.hmono (PN j) b = (TT j) 0
      rw [ntSmGlueFam_of_not jStd C.δ C.h0 C.hmono (PN j) h, h0]
    unfold ntIdxTh ntIdxK
    rw [dif_neg h, dif_neg h, e, sub_self]
    simp

/-- **`Q₂ᵢ Uⱼ Θ⁽ʲ⁾ = δᵢⱼ Θ⁽ʲ⁾`.** -/
lemma ntIdx_Q₂_up (i j : Fin T.k) (b : ℂ) (z : (FC) 0) :
    ntRegQ₂ C i 0 ((UU j) 0 (ntIdxTh C j b z)) = if i = j then ntIdxTh C j b z else 0 := by
  obtain ⟨h1, h2⟩ := ntIdxTh_rows C j b z
  split_ifs with hij
  · subst hij
    exact Subtype.ext (ntPtd_Q₂_up_self C i h1 h2)
  · have hu := ntPtd_thUp_of_fst (ntNChi3_for C j) h1
    have hu1 : (ntUB C j 0 (ntIdxTh C j b z).1).1 = 0 := by
      rw [ntUB, ntUpFB_zero]
      exact hu.1
    exact Subtype.ext (ntPtd_Q₂_up_of_ne C (Ne.symm hij) hu1)

end Node

/-! ## 2. The factorization -/

section Factor

variable (hcap : NTNodeDiscs c)

local notation "PP" => ppOp (ntS C) (ntDiscN C hcap) 0

/-- `S_a = S_0 + Σⱼ Uⱼ (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0) R₂ⱼ` on level `0`. -/
lemma ntIdx_P_sub (a : VV) (x h : (ntEuSc C) 0) :
    PP a x h = PP (0 : VV) x h +
      ∑ j, (UU j) 0 ((TT j) (a j) 0 (ntFiDn C j 0 h) - (TT j) 0 0 (ntFiDn C j 0 h)) := by
  unfold ppOp
  rw [_root_.add_apply, _root_.add_apply, ntS_apply, ntS_zero]
  abel

/-- The compact part `C = Σⱼ Uⱼ (Θ⁽ʲ⁾_{aⱼ} K₂ⱼ + H K R₂ⱼ)`. -/
def ntIdxC (a : VV) : (ntEuSc C) 0 →L[ℝ] (ntFib C) 0 :=
  ∑ j, ((UU j) 0).comp ((ntIdxTh C j (a j)).comp ((ntPtdK₂j C j).toScOperator 0) +
    (ntIdxK C j (a j)).comp (ntFiDn C j 0))

lemma ntIdxC_isCompactOperator (a : VV) : IsCompactOperator (ntIdxC C a) :=
  ntIdx_isCompactOperator_sum _ fun j _ =>
    ((((ntPtdK₂j C j).isCompactOperator 0).clm_comp (ntIdxTh C j (a j))).add
      ((ntIdxK_isCompactOperator C j (a j)).comp_clm (ntFiDn C j 0))).clm_comp ((UU j) 0)

/-- **`P_a(x) = P_0(x) + Σⱼ Uⱼ Θ⁽ʲ⁾_{aⱼ} Q₂ⱼ P_0(x) + C`** on level `0`, for `‖x‖` in the ball of
the patching data, under `NTCapBall`. -/
theorem ntIdx_factor (hb : NTCapBall C (ntPtdRad C hcap)) (a : VV) {x : (ntEuSc C) 0}
    (hx : ‖x‖ < ntPtdRad C hcap) (h : (ntEuSc C) 0) :
    PP a x h = PP (0 : VV) x h +
      ∑ j, (UU j) 0 (ntIdxTh C j (a j) (ntRegQ₂ C j 0 (PP (0 : VV) x h))) + ntIdxC C a h := by
  rw [ntIdx_P_sub, add_assoc]
  congr 1
  have hC : ntIdxC C a h = ∑ j, (UU j) 0 (ntIdxTh C j (a j)
      ((ntPtdK₂j C j).toScOperator 0 h) + ntIdxK C j (a j) (ntFiDn C j 0 h)) := by
    unfold ntIdxC
    rw [_root_.sum_apply]
    rfl
  rw [hC, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ntIdx_filled_sub, ntIdx_DR₂ C hcap hb j hx]
  simp only [map_add, add_assoc]

/-! ## 3. The Fredholm property and the index -/

/-- **The operators `S_a + D N(x)` on level `0` are Fredholm of index `ind D'`** for
every `a` and `‖x‖ < ntIdxRad C hcap`, when `D'` is Fredholm, under `NTCapBall` (the node
model at `j` is `D` unless `0 < |aⱼ| < r⁽ʲ⁾`). -/
theorem ntIdx_HF (hb : NTCapBall C (ntPtdRad C hcap)) (hF : (ntD C 0).IsFredholm) (a : VV)
    {x : (ntEuSc C) 0} (hx : ‖x‖ < ntIdxRad C hcap) :
    (PP a x).IsFredholm ∧ fredholmIndex (PP a x) = fredholmIndex (ntD C 0) := by
  obtain ⟨hF0, hi⟩ := ntIdx_P0_fredholm C hcap hF hx
  obtain ⟨h1, h2⟩ := ntIdx_fredholm_factor hF0 (fun j => (UU j) 0) (fun j => ntRegQ₂ C j 0)
    (fun j => ntIdxTh C j (a j)) (fun j z => ntIdxTh_idem C j (a j) z)
    (fun i j z => ntIdx_Q₂_up C i j (a j) z) (ntIdxC_isCompactOperator C a)
    (ntIdx_factor C hcap hb a (hx.trans_le (ntIdxRad_le C hcap)))
  exact ⟨h1, h2.trans hi⟩

end Factor

end GWMemoir
