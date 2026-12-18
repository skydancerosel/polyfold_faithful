import GWMemoir.P1BunN
import GWMemoir.NTIdxGlue
import GWMemoir.NTFillG

/-!
# The projections `ρ_a` of the forms of a tree chart onto the forms along the glued map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing
`⊕̂_a`, the hat anti-gluing `⊖̂_a` and the projection `π̂_a` of Theorem 2.50, pp. 49–52) and §4
(the bundle of `(0,1)`-forms over a chart with gluing parameters, pp. 101–121), for genus `0`,
`Q = ℙ¹ = S²`, `J = jStd`, on a chart `C : NTChart T c` on a tree of round spheres (one gluing
parameter `aⱼ` per node `j`).

At the node `j` the forms are read along the constant map `e₂` by `Q₂ⱼ` (`ntRegQ₂`) and put back
by `Uⱼ = Θ⁺ⱼ` (`ntFiUp`); on the forms along `e₂`, `Θ⁽ʲ⁾_b = 1 − π̂_b` is the projection onto the
hat anti-glued part at the two necks of `j` along the hat glued part (`0` unless
`0 < |b| < r⁽ʲ⁾`; `ntIdxTh`).  On the forms `F_c = ntFib C` of the chart,

  `ρ_a ξ = ξ − Σⱼ Uⱼ Θ⁽ʲ⁾_{aⱼ} Q₂ⱼ ξ`   (`p1b3Rho`).

`Q₂ᵢ Uⱼ Θ⁽ʲ⁾ = δᵢⱼ Θ⁽ʲ⁾` (`GWMemoir.ntIdx_Q₂_up`) and `Θ⁽ʲ⁾` is idempotent, so `ρ_a` is a
projection.  Its image is the space of forms whose node readings have hat anti-gluing part `0` at
every node with `aⱼ ≠ 0`: the forms along the glued map; its kernel is the image of
`Σⱼ Uⱼ Θ⁽ʲ⁾_{aⱼ}`, the forms on the anti-glued cylinders.

## Main results

* `p1b3Th C j b`: `Θ⁽ʲ⁾_b` as an sc-operator of the forms along `e₂`, on every level
  (`p1b3Th_lvl0`: on level `0` it is `ntIdxTh`; `p1b3Th_eq_theta`: it is the map
  `ntSmGlueThetaMap` of the gluing family at the node);
* `p1b3Tau C a = Σⱼ Uⱼ Θ⁽ʲ⁾_{aⱼ} Q₂ⱼ` on level `0`; **`p1b3Tau_Q₂`**: `Q₂ⱼ τ_a = Θ⁽ʲ⁾_{aⱼ} Q₂ⱼ`;
  **`p1b3Tau_idem`**;
* `p1b3Rho C a`: `ρ_a` as an sc-operator; `p1b3Rho_apply`; **`p1b3Rho_idem`**: `ρ_a ∘ ρ_a = ρ_a`
  for every `a`; `p1b3Rho_zero`: `ρ_0 = 1`;
* **`p1b3Rho_eq_self_iff`**: `ρ_a ξ = ξ` iff `Θ⁽ʲ⁾_{aⱼ}(Q₂ⱼ ξ) = 0` at every node `j`;
  `p1b3Rho_eq_self_of`: it suffices at the nodes with `aⱼ ≠ 0`;
  **`p1b3Rho_eq_zero_iff`**: `ρ_a ξ = 0` iff `ξ = τ_a ξ`;
* **`p1b3Rho_isScSmooth`**: `(a, ξ) ↦ ρ_a ξ` is sc-smooth on `{‖a‖ < ntA0 C} ⊂ ℂ^{T.k} ⊕ F_c`
  (Theorem 2.50 (2) at every node, `ntSmGlueThetaScSmooth_std`);
* **`p1b3Fam C`**: the family `ρ_a` as a `P1FibFam (Fin T.k → ℂ)` with radius `ntA0 C`;
* `p1b3Fam_sphTree2`, `p1b3Fam_chain3`: on the tree charts of `nt_exists_chart_sphTree2` and
  `nt_exists_chart_chain3` the family exists, and over a parameter `a` with `0 < |aⱼ| < r⁽ʲ⁾` its
  fibre is the set of forms whose node reading at `j` has `Θ⁽ʲ⁾_{aⱼ}`-part `0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Metric Module
open Polyfold

noncomputable section

namespace GWMemoir

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "FC" => fibreSc jStd C.A C.δ C.h0 C.hmono (ntRegFD C)
local notation "VV" => Fin T.k → ℂ

set_option quotPrecheck false in
local notation "UU" j => ntFiUp C j (ntFiMod C j).hdF
set_option quotPrecheck false in
local notation "PN" j => T.ntSmNodeAt jStd C.G C.δ C.h0 C.hmono C.hA C.hG C.hδ0 C.hδ j

/-! ## 1. `Θ⁽ʲ⁾_b` on every level -/

section Theta

/-- `H − 1` for an sc-isomorphism `H` of an sc-Banach space. -/
def p1b3ThOf {E : ScBanach} (H : ScIso E E) : ScOperator E E where
  lvl n := (H n : E n →L[ℝ] E n) - ContinuousLinearMap.id ℝ _
  incl_comm n x := by
    change E.incl n (H.lvl (n + 1) x - x) = H.lvl n (E.incl n x) - E.incl n x
    rw [map_sub, H.incl_comm]

/-- The zero sc-operator. -/
def p1b3ZeroOp (E : ScBanach) : ScOperator E E where
  lvl _ := 0
  incl_comm n x := by
    change E.incl n 0 = 0
    exact map_zero _

open scoped Classical in
/-- **`Θ⁽ʲ⁾_b = H_b − 1 = 1 − π̂_b`** at the two necks of the node `j`, as an sc-operator of the
forms along the constant map `e₂` (`0` unless `0 < |b| < r⁽ʲ⁾`). -/
def p1b3Th (j : Fin T.k) (b : ℂ) : ScOperator (FC) (FC) :=
  if h : ntSmSmall (PN j) b then p1b3ThOf (ntSmHatScale jStd C.δ C.h0 C.hmono (PN j) h.1 h.2)
  else p1b3ZeroOp _

/-- On level `0`, `Θ⁽ʲ⁾_b` is `ntIdxTh`. -/
lemma p1b3Th_lvl0 (j : Fin T.k) (b : ℂ) (z : (FC) 0) : p1b3Th C j b 0 z = ntIdxTh C j b z := by
  unfold p1b3Th ntIdxTh
  split_ifs with h
  · rfl
  · rfl

/-- `Θ⁽ʲ⁾_b` is the map `(b, z) ↦ (1 − π̂_b) z` of the gluing family at the node. -/
lemma p1b3Th_eq_theta (j : Fin T.k) (b : ℂ) (z : (FC) 0) :
    p1b3Th C j b 0 z = ntSmGlueThetaMap jStd C.δ C.h0 C.hmono (PN j) (b, z) := by
  unfold p1b3Th ntSmGlueThetaMap
  split_ifs with h
  · rfl
  · rfl

/-- `Θ⁽ʲ⁾_0 = 0`. -/
lemma ntIdxTh_zero (j : Fin T.k) (z : (FC) 0) : ntIdxTh C j 0 z = 0 := by
  unfold ntIdxTh
  rw [dif_neg fun h => h.1 rfl]
  rfl

end Theta

/-! ## 2. `τ_a = Σⱼ Uⱼ Θ⁽ʲ⁾_{aⱼ} Q₂ⱼ` and `ρ_a = 1 − τ_a` -/

section Rho

/-- **`τ_a = Σⱼ Uⱼ Θ⁽ʲ⁾_{aⱼ} Q₂ⱼ`** on level `0` of the forms of the chart. -/
def p1b3Tau (a : VV) : (ntFib C) 0 →L[ℝ] (ntFib C) 0 :=
  ∑ j, ((UU j) 0).comp ((ntIdxTh C j (a j)).comp (ntRegQ₂ C j 0))

lemma p1b3Tau_apply (a : VV) (ξ : (ntFib C) 0) :
    p1b3Tau C a ξ = ∑ j, (UU j) 0 (ntIdxTh C j (a j) (ntRegQ₂ C j 0 ξ)) := by
  simp only [p1b3Tau, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply]

/-- **`Q₂ⱼ τ_a = Θ⁽ʲ⁾_{aⱼ} Q₂ⱼ`.** -/
theorem p1b3Tau_Q₂ (a : VV) (ξ : (ntFib C) 0) (i : Fin T.k) :
    ntRegQ₂ C i 0 (p1b3Tau C a ξ) = ntIdxTh C i (a i) (ntRegQ₂ C i 0 ξ) := by
  rw [p1b3Tau_apply, map_sum]
  simp_rw [ntIdx_Q₂_up C i]
  rw [Finset.sum_ite_eq]
  simp

/-- **`τ_a ∘ τ_a = τ_a`.** -/
theorem p1b3Tau_idem (a : VV) (ξ : (ntFib C) 0) : p1b3Tau C a (p1b3Tau C a ξ) = p1b3Tau C a ξ := by
  rw [p1b3Tau_apply C a (p1b3Tau C a ξ)]
  simp_rw [p1b3Tau_Q₂, ntIdxTh_idem]
  rw [p1b3Tau_apply]

/-- **`ρ_a = 1 − Σⱼ Uⱼ Θ⁽ʲ⁾_{aⱼ} Q₂ⱼ`** as an sc-operator of the forms of the chart. -/
def p1b3Rho (a : VV) : ScOperator (ntFib C) (ntFib C) where
  lvl n := ContinuousLinearMap.id ℝ _ -
    ∑ j, ((UU j) n).comp (((p1b3Th C j (a j)) n).comp (ntRegQ₂ C j n))
  incl_comm n x := by
    simp only [_root_.sub_apply, ContinuousLinearMap.coe_id', id_eq,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, map_sub,
      map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ScOperator.incl_comm, ScOperator.incl_comm, ScOperator.incl_comm]

/-- `ρ_a ξ = ξ − τ_a ξ` on level `0`. -/
lemma p1b3Rho_apply (a : VV) (ξ : (ntFib C) 0) : p1b3Rho C a 0 ξ = ξ - p1b3Tau C a ξ := by
  change ((ContinuousLinearMap.id ℝ ((ntFib C) 0) -
    ∑ j, ((UU j) 0).comp (((p1b3Th C j (a j)) 0).comp (ntRegQ₂ C j 0)) :
      (ntFib C) 0 →L[ℝ] (ntFib C) 0)) ξ = _
  simp only [_root_.sub_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_id', id_eq]
  simp_rw [p1b3Th_lvl0]
  rw [p1b3Tau_apply]

/-- **`ρ_a ∘ ρ_a = ρ_a`**, for every `a`. -/
theorem p1b3Rho_idem (a : VV) (ξ : (ntFib C) 0) :
    p1b3Rho C a 0 (p1b3Rho C a 0 ξ) = p1b3Rho C a 0 ξ := by
  rw [p1b3Rho_apply, p1b3Rho_apply, map_sub, p1b3Tau_idem, sub_self, sub_zero]

/-- `τ_0 = 0`. -/
lemma p1b3Tau_zero (ξ : (ntFib C) 0) : p1b3Tau C 0 ξ = 0 := by
  rw [p1b3Tau_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Pi.zero_apply, ntIdxTh_zero, map_zero]

/-- **`ρ_0 = 1`.** -/
theorem p1b3Rho_zero (ξ : (ntFib C) 0) : p1b3Rho C 0 0 ξ = ξ := by
  rw [p1b3Rho_apply, p1b3Tau_zero, sub_zero]

/-- **The fibre over `a`**: `ρ_a ξ = ξ` iff `Θ⁽ʲ⁾_{aⱼ}(Q₂ⱼ ξ) = 0` at every node `j`. -/
theorem p1b3Rho_eq_self_iff (a : VV) (ξ : (ntFib C) 0) :
    p1b3Rho C a 0 ξ = ξ ↔ ∀ j, ntIdxTh C j (a j) (ntRegQ₂ C j 0 ξ) = 0 := by
  rw [p1b3Rho_apply, sub_eq_self]
  constructor
  · intro h j
    rw [← p1b3Tau_Q₂, h, map_zero]
  · intro h
    rw [p1b3Tau_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [h j, map_zero]

/-- The condition is only needed at the nodes with `aⱼ ≠ 0`. -/
theorem p1b3Rho_eq_self_of (a : VV) (ξ : (ntFib C) 0)
    (h : ∀ j, a j ≠ 0 → ntIdxTh C j (a j) (ntRegQ₂ C j 0 ξ) = 0) : p1b3Rho C a 0 ξ = ξ := by
  refine (p1b3Rho_eq_self_iff C a ξ).2 fun j => ?_
  by_cases hj : a j = 0
  · rw [hj, ntIdxTh_zero]
  · exact h j hj

/-- **The kernel of `ρ_a`**: `ρ_a ξ = 0` iff `ξ = τ_a ξ`, a sum of forms `Uⱼ Θ⁽ʲ⁾_{aⱼ} zⱼ` on
the anti-glued cylinders. -/
theorem p1b3Rho_eq_zero_iff (a : VV) (ξ : (ntFib C) 0) :
    p1b3Rho C a 0 ξ = 0 ↔ ξ = p1b3Tau C a ξ := by
  rw [p1b3Rho_apply, sub_eq_zero]

end Rho

/-! ## 3. sc-smoothness and the family -/

section Smooth

/-- **`(a, ξ) ↦ ρ_a ξ` is sc-smooth** on `{‖a‖ < ntA0 C} ⊂ ℂ^{T.k} ⊕ F_c` (Theorem 2.50 (2) at
every node, `ntSmGlueThetaScSmooth_std`). -/
theorem p1b3Rho_isScSmooth :
    IsScSmooth (E := parDom VV (ntFib C)) (F := ntFib C) (parU VV (ntFib C) (ntA0 C))
      fun p => p1b3Rho C p.1 0 p.2 := by
  have hU : IsScDomain (parDom VV (ntFib C)) (parU VV (ntFib C) (ntA0 C)) := isScDomain_parU
  have hterm : ∀ j : Fin T.k, IsScSmooth (parU VV (ntFib C) (ntA0 C))
      fun p : (parDom VV (ntFib C)) 0 =>
        (UU j) 0 (ntSmGlueThetaMap jStd C.δ C.h0 C.hmono (PN j) (p.1 j, ntRegQ₂ C j 0 p.2)) := by
    intro j
    have hj : ∀ p ∈ parU VV (ntFib C) (ntA0 C), ‖p.1 j‖ < (ntFiMod C j).r := fun p hp =>
      ((norm_le_pi_norm p.1 j).trans_lt hp).trans_le (ntA0_le C j)
    have hfst : IsScSmooth (E := parDom VV (ntFib C)) (F := ScBanach.const ℂ)
        (parU VV (ntFib C) (ntA0 C)) fun p => p.1 j :=
      ((ScOperator.ofConst (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T.k => ℂ) j)).comp
        ((ScBanach.const VV).prodFstOp (ntFib C))).isScSmooth hU
    have hQ : IsScSmooth (E := parDom VV (ntFib C)) (F := FC) (parU VV (ntFib C) (ntA0 C))
        fun p => ntRegQ₂ C j 0 p.2 :=
      ((ntRegQ₂ C j).comp ((ScBanach.const VV).prodSndOp (ntFib C))).isScSmooth hU
    have h3 := hfst.scPair hU hQ
    have h4 := IsScSmooth.comp hU isScDomain_linFamU
      (ntSmGlueThetaScSmooth_std jStd C.δ C.h0 C.hmono (ntBNode C j)) h3 fun p hp => hj p hp
    have h5 := IsScSmooth.comp hU (isScDomain_univ _)
      ((UU j).isScSmooth (isScDomain_univ _)) h4 (mapsTo_univ _ _)
    exact h5.congr hU fun p _ => rfl
  have hid : IsScSmooth (E := parDom VV (ntFib C)) (F := ntFib C) (parU VV (ntFib C) (ntA0 C))
      fun p => p.2 := ((ScBanach.const VV).prodSndOp (ntFib C)).isScSmooth hU
  refine (hid.sub hU (IsScSmooth.finsetSum hU Finset.univ fun j _ => hterm j)).congr hU
    fun p _ => ?_
  rw [p1b3Rho_apply, p1b3Tau_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← p1b3Th_lvl0, p1b3Th_eq_theta]

/-- **The family `ρ_a` of the forms of a tree chart** as a `P1FibFam (Fin T.k → ℂ)`, with
radius `ntA0 C`. -/
def p1b3Fam : P1FibFam VV where
  X := ntFib C
  r := ntA0 C
  r_pos := ntA0_pos C
  P := p1b3Rho C
  smooth := p1b3Rho_isScSmooth C
  idem a _ x := p1b3Rho_idem C a x
  zero x := p1b3Rho_zero C x

lemma p1b3Fam_P (a : VV) (ξ : (ntFib C) 0) : (p1b3Fam C).P a 0 ξ = ξ - p1b3Tau C a ξ :=
  p1b3Rho_apply C a ξ

end Smooth

/-! ## 4. Witnesses -/

/-- **The family exists on the chart of `sphTree2`** (one node): for the chart of
`nt_exists_chart_sphTree2`, `ρ_a` is a `P1FibFam` on the forms of the chart, and over `a` its
fibre consists of the forms whose node reading has `Θ_{a₀}`-part `0`. -/
theorem p1b3Fam_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, NeckSmooth C.A ∧ C.L = p1NLoc ∧
      (p1b3Fam C).X = ntFib C ∧ (p1b3Fam C).r = ntA0 C ∧
      ∀ (a : Fin sphTree2.k → ℂ) (ξ : (ntFib C) 0),
        (p1b3Fam C).P a 0 ξ = ξ ↔ ∀ j, ntIdxTh C j (a j) (ntRegQ₂ C j 0 ξ) = 0 := by
  obtain ⟨C, hN, hL, -⟩ := nt_exists_chart_sphTree2
  exact ⟨C, hN, hL, rfl, rfl, fun a ξ => p1b3Rho_eq_self_iff C a ξ⟩

/-- **The family exists on the chart of `chain3`** (two nodes). -/
theorem p1b3Fam_chain3 :
    ∃ C : NTChart chain3 ntCentre3, NeckSmooth C.A ∧ C.L = p1NLoc ∧
      (p1b3Fam C).X = ntFib C ∧ (p1b3Fam C).r = ntA0 C ∧
      ∀ (a : Fin chain3.k → ℂ) (ξ : (ntFib C) 0),
        (p1b3Fam C).P a 0 ξ = ξ ↔ ∀ j, ntIdxTh C j (a j) (ntRegQ₂ C j 0 ξ) = 0 := by
  obtain ⟨C, hN, hL, -⟩ := nt_exists_chart_chain3
  exact ⟨C, hN, hL, rfl, rfl, fun a ξ => p1b3Rho_eq_self_iff C a ξ⟩

end GWMemoir
