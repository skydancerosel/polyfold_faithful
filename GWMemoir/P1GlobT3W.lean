import GWMemoir.P1GlobT3

/-!
# Families of charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` with nodal charts, and the separation conditions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.10 and
Theorem 3.13 (pp. 69–70), for the families of charts `P1GData nN nT nC` (`GWMemoir.P1GlobData`).

**A family with nodal charts of every kind.**  `p1gData_const nN nT nC`: for all `nN, nT, nC`
there is a family with `nN` ghost-bubble charts per stratum, `nT` charts at `D₁₂₃` and `nC`
corner charts per labelling, all centred at `p1Std = (e₀, e₁, e₂)`, with `Λ₀ = {|κ + 1| < 1/2}`
(`p1trcLam`), `κ₀ = -1`, `λ = 1` on the charts at `D₁₂₃`; the separation conditions hold since
all centres share `c₁ = e₁` (`p1crs_farV_of_eq`, `p1crs_far_self`, `p1crs_trcLam_far`).  In
particular `P1GData 1 1 1` is nonempty (`p1gData_one`).

**The separation condition `P1crsFarV` and the node values.**  `P1crsFarV v κ'` asks that every
`y` with `M_{κ'}(y) = v` lies off the disc `‖χ(y)‖ < 3/4` around `e₂` (`χ = nodeU_chart`).  So it
does not hold for any `v` in the image under `M_{κ'}` of that disc, an open neighbourhood of
`M_{κ'}(e₂) = κ'₂`, the value at the node of the charts centred at `κ'`
(`p1crs_not_farV_of_chart`, `p1crs_not_farV_node`).  In every family `P1GData`:

* the value `c₁` of the stabilization point of a ghost-bubble chart `N_{s,j}` avoids this
  neighbourhood of the node value of every chart `N_{s',j'}`, `s' ≠ s`, of every chart `T_{j'}`
  and of every corner chart `C_{s',j'}` with `s' ≠ p1NMain s` (`P1GData.cN_one_ne_NN`,
  `P1GData.cN_one_ne_NT`, `P1GData.cN_one_ne_NC`);
* `M_κ(e₀)` of a corner chart `C_{s,j}` avoids the same neighbourhood for every corner chart
  `C_{s',j'}`, `s' ≠ s` (`P1GData.κC_zero_ne_CC`).

A family whose ghost-bubble charts of a stratum `s'` reach configurations with ghost value
`c₁` of some chart `N_{s,j}`, `s ≠ s'`, has a chart `N_{s',j'}` whose node value lies near `c₁`;
when the configurations covered by one chart lie within the disc above, the two conditions
conflict.  So the separation conditions of `P1GData` are met by families of charts at few
centres (as `p1gData_const`), and they are not the conditions under which the charts of the
compactness cover `p1cpt_cover_all` (centres `(p_k, e_m, q)` with node values `q` near every point
of `S²`) are kept apart; for those the evaluation conditions of `GWMemoir.P1EvSep`
(`p1es_N_N_empty`, `p1es_N_C_empty`, `p1es_N_T_empty`) apply.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. A family with nodal charts -/

/-- **A family of charts with `nN, nT, nC` nodal charts of each kind**, all centred at `p1Std`:
the chart `CT` at `D₁₂₃` of `p1t1_exists_chart` (weights `nodeWeights`) with `Λ₀ = p1trcLam`,
`κ₀ = -1`, `λ = 1`, `ρ = 1`; the corner chart of `p1corner_exists_chart` (also with the weights
`nodeWeights`, so `p1gCC CC₀ CT = CC₀`); an atlas of `twoSpheres` of `p1n_exists_atlas` with a
radius at `p1Std`; an atlas of `sphere3` with open cores. -/
theorem p1gData_const (nN nT nC : ℕ) : Nonempty (P1GData nN nT nC) := by
  obtain ⟨As, hAs, hcov⟩ := exists_atlas_openCores
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto As rfl
  obtain ⟨CT, hle, hT1, hE, -, -, -, hδT, -, -, HT⟩ := p1t1_exists_chart
  obtain ⟨rT, -, hRT, hST, -⟩ := HT p1Std isCutoff_stdCutoff
  obtain ⟨CC₀, hC1, hL, -, -, hδC, -, -, -, HC⟩ := p1corner_exists_chart
  have hCC : p1gCC CC₀ CT = CC₀ := p1gCC_eq (hδC.trans hδT.symm)
  obtain ⟨rC, -, hRC, hDC, -⟩ := HC p1Std isCutoff_stdCutoff
  obtain ⟨A, hA, h1, hG, -, -, hσ⟩ := p1n_exists_atlas
  have hDN : P1NDense hA CT.δ CT.h0 CT.hmono := p1n_dense hA CT.δ CT.h0 CT.hmono hG CT.hδ CT.hδ0
  have hs1 : ∀ j, 1 ≤ A.s0 j := fun j => (h1 j).ge
  have hs0 : ∀ j, 0 ≤ A.s0 j := fun j => by rw [h1 j]; norm_num
  obtain ⟨r₀, hR₀⟩ := p1nf_exists_rad hA CT.δ CT.h0 CT.hmono hDN hs1 CT.hδ0 (CT.hδ 0) p1Std
  obtain ⟨r₂, hr₂, hS₂⟩ := p1np_exists_sigRad hA CT.δ CT.h0 CT.hmono hDN hs0
  have hr : 0 < min r₀ r₂ := lt_min hR₀.pos hr₂
  have hRN := hR₀.mono hr (min_le_left _ _)
  have hSN := hS₂.mono (min_le_right _ _ : min r₀ r₂ ≤ r₂)
  have hF : P1crsFarV (p1Pt p1Std 1) p1Std := p1crs_farV_of_eq rfl
  have hRC' : P1coRad (p1gCC CC₀ CT) p1Std rC := by rw [hCC]; exact hRC
  have hDC' : P1csgRad (p1gCC CC₀ CT) rC := by rw [hCC]; exact hDC
  exact ⟨{
    As := As, hAs := hAs, hcov := hcov, GS := GS, δs := CT.δ, h0s := CT.h0,
    hmonos := CT.hmono, hδs := CT.hδ0, CT := CT, hle := hle, hE := hE, hT1 := hT1, A := A,
    hA := hA, hDN := hDN, hG := hG, hσ := hσ, h1 := h1,
    cN := fun _ _ => p1Std, rN := fun _ _ => min r₀ r₂, hRN := fun _ _ => hRN,
    hSN := fun _ _ => hSN, lT := fun _ => 1, ΛT := fun _ => (p1trcLam : Set ℂ),
    hΛT := fun _ => p1tu_lam_sub, κT := fun _ => -1, cT := fun _ => p1Std,
    rT := fun _ => rT, ρT := fun _ => 1, hRT := fun _ => hRT.rad, hST := fun _ => hST,
    hΛo := fun _ => p1trcLam.isOpen, hκT := fun _ => p1trcLam_mem, hρT := fun _ => one_pos,
    CC₀ := CC₀, hC1 := hC1, hL := hL, κC := fun _ _ => p1Std, rC := fun _ _ => rC,
    hRC := fun _ _ => hRC', hDC := fun _ _ => hDC',
    hFNN := fun _ _ _ _ _ => hF, hFNT := fun _ _ _ => hF, hΛK := fun _ => p1crs_trcLam_far,
    hFNC := fun _ _ _ _ _ => hF, hFCC := fun _ _ _ _ _ => p1crs_far_self p1Std }⟩

/-- **A family with one nodal chart of each kind per stratum or labelling** (`nN = nT = nC = 1`). -/
theorem p1gData_one : Nonempty (P1GData 1 1 1) := p1gData_const 1 1 1

/-! ## 2. `P1crsFarV` near the node value -/

/-- **`P1crsFarV` does not hold on the image of the disc `‖χ‖ < 3/4` around `e₂`.** -/
theorem p1crs_not_farV_of_chart (κ' : p1Conf3) {y : S2} (hy : ‖nodeU_chart y‖ < 3 / 4) :
    ¬ P1crsFarV (p1Mob κ' y) κ' :=
  fun h => absurd (h y rfl).2 (not_le.2 hy)

/-- **`P1crsFarV` does not hold at the node value `κ'₂ = M_{κ'}(e₂)`.** -/
theorem p1crs_not_farV_node (κ' : p1Conf3) : ¬ P1crsFarV (p1Pt κ' 2) κ' := by
  rw [← p1Mob_eval]
  refine p1crs_not_farV_of_chart κ' ?_
  rw [show nodeU_chart (pt 2) = 0 from holChart_neg_pt2, norm_zero]
  norm_num

namespace P1GData

variable {nN nT nC : ℕ} (D : P1GData nN nT nC)

/-- In a family `P1GData`, `c₁` of `N_{s,j}` is not the value of `M_{c'}` on the disc
`‖χ‖ < 3/4` for a centre `c'` of `N_{s',j'}`, `s' ≠ s`. -/
theorem cN_one_ne_NN {s s' : Fin 3} (hss : s ≠ s') (j j' : Fin nN) {y : S2}
    (hy : ‖nodeU_chart y‖ < 3 / 4) : p1Pt (D.cN s j) 1 ≠ p1Mob (D.cN s' j') y := fun e =>
  p1crs_not_farV_of_chart _ hy (e ▸ D.hFNN s s' j j' hss)

/-- The same for the centre `c'` of a chart `T_{j'}` at `D₁₂₃`. -/
theorem cN_one_ne_NT (s : Fin 3) (j : Fin nN) (j' : Fin nT) {y : S2}
    (hy : ‖nodeU_chart y‖ < 3 / 4) : p1Pt (D.cN s j) 1 ≠ p1Mob (D.cT j') y := fun e =>
  p1crs_not_farV_of_chart _ hy (e ▸ D.hFNT s j j')

/-- The same for the centre `κ` of a corner chart `C_{s',j'}`, `s' ≠ p1NMain s`. -/
theorem cN_one_ne_NC {s s' : Fin 3} (hm : p1NMain s ≠ s') (j : Fin nN) (j' : Fin nC) {y : S2}
    (hy : ‖nodeU_chart y‖ < 3 / 4) : p1Pt (D.cN s j) 1 ≠ p1Mob (D.κC s' j') y := fun e =>
  p1crs_not_farV_of_chart _ hy (e ▸ D.hFNC s j s' j' hm)

/-- `M_κ(e₀)` of a corner chart `C_{s,j}` is not the value of `M_{κ'}` on the disc `‖χ‖ < 3/4`
for the centre `κ'` of a corner chart `C_{s',j'}`, `s' ≠ s`. -/
theorem κC_zero_ne_CC {s s' : Fin 3} (hss : s ≠ s') (j j' : Fin nC) {y : S2}
    (hy : ‖nodeU_chart y‖ < 3 / 4) : p1Mob (D.κC s j) (pt 0) ≠ p1Mob (D.κC s' j') y := fun e => by
  have h : P1crsFarV (p1Mob (D.κC s j) (pt 0)) (D.κC s' j') := D.hFCC s s' j j' hss
  rw [e] at h
  exact p1crs_not_farV_of_chart _ hy h

/-- **In a family `P1GData`, the value `c₁` of a ghost-bubble chart of one stratum is never the
node value of a ghost-bubble chart of another stratum.** -/
theorem cN_one_ne_node {s s' : Fin 3} (hss : s ≠ s') (j j' : Fin nN) :
    p1Pt (D.cN s j) 1 ≠ p1Pt (D.cN s' j') 2 := fun e =>
  p1crs_not_farV_node _ (e ▸ D.hFNN s s' j j' hss)

end P1GData

end GWMemoir
