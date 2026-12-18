import GWMemoir.P1CSmTo8

/-!
# The corner charts and the smooth chart: an atlas of `twoSpheres` at the second node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and Lemma 3.17
(p. 72), for the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

The reading `ζ₂ = (η_B ∘ r, η_C)` of a section `η` of the chain at its second node lives on
`twoSpheres`, the first sphere carrying `B` read through the half-turn `r` about the first axis
(which exchanges `±e₂`), the second `C`.  This file builds the atlas in which it is represented:

* `p1cs_R_eq_rot`: the rotation `gwIso_R` of `GWMemoir.GwIsoAut` is `r = rotS ntFlip`;
  `p1cs_R_symm`: `r(σ₋₁⁻¹(w)) = σ₁⁻¹(w)`; `p1cs_R_dp`: `r` maps the disc points at `r(z)` to
  those at `z`, the strip coordinate rotated about `(0, 1/2)` (`gwIso_ψ` of
  `GWMemoir.GwIsoScChart`);
* **`p1csA2`**: the atlas of `twoSpheres` with one disc of scale `1/4` at the point `-e₂` of the
  first sphere, the discs of a corner chart on `B` moved by `r` to the first sphere, those on `C`
  on the second sphere, and those on `A` replaced by the disc at `-e₂`; the necks `σ₋₁` at the two
  copies of `e₂`, starting where the necks of the corner chart at `B(-e₂)` and `C(e₂)` do;
* **`p1csA2_isStdNeck`**, **`p1csA2_glueCharts`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The rotation -/

section Rot

/-- **`gwIso_R` is the half-turn `r = rotS ntFlip`.** -/
lemma p1cs_R_eq_rot (y : S2) : gwIso_R y = rotS ntFlip y := by
  apply Subtype.ext
  rw [gwIso_R_coe, rotS_coe, gwIso_L_apply]
  ext i
  fin_cases i <;> simp [gwIso_Lfun, ntFlip_apply]

lemma p1csS1_target (w : ℂ) : w ∈ p1csS1.target := by
  change w ∈ (ntSgnHol false).target
  rw [ntSgnHol_target]; trivial

/-- **`r(σ₋₁⁻¹(w)) = σ₁⁻¹(w)`.** -/
lemma p1cs_R_symm (w : ℂ) : gwIso_R (nodeU_chart.symm w) = p1csS1.symm w := by
  set x := p1csS1.symm w
  have hx : x ∈ p1csS1.source := p1csS1.map_target (p1csS1_target w)
  have h1 : nodeU_chart (rotS ntFlip x) = w := by
    rw [← nt_holChart_one_eq_rot]; exact p1csS1.right_inv (p1csS1_target w)
  have h2 : rotS ntFlip x ∈ nodeU_chart.source := (nt_holChart_one_source_iff x).1 hx
  have h3 : nodeU_chart.symm w = rotS ntFlip x := by
    rw [← h1]; exact nodeU_chart.left_inv h2
  rw [h3, ← p1cs_R_eq_rot, gwIso_R_R]

lemma p1cs_R_symm' (w : ℂ) : gwIso_R (p1csS1.symm w) = nodeU_chart.symm w := by
  rw [← p1cs_R_symm, gwIso_R_R]

/-- **`r` maps the disc points at `r(z)` to those at `z`.** -/
lemma p1cs_R_dp (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    gwIso_R (p1nsDp (gwIso_R z) ε p) = p1nsDp z ε (gwIso_ψ (gwIso_R z) p) := by
  have h := gwIso_R_discPt (gwIso_R z) ε p
  rw [gwIso_R_R] at h
  exact h

lemma p1cs_R_dp' (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    gwIso_R (p1nsDp z ε p) = p1nsDp (gwIso_R z) ε (gwIso_ψ z p) :=
  gwIso_R_discPt z ε p

lemma p1cs_ψ_closedDisc (c : S2) {p : ℝ × ℝ} (hp : p ∈ closedDisc) :
    gwIso_ψ c p ∈ closedDisc := by
  simp only [closedDisc, mem_ofPred_eq] at hp ⊢
  rw [gwIso_ψ_rad]; exact hp

end Rot

/-! ## 2. The atlas at the second node -/

section A2

variable (C : NTChart chain3 ntCentre3)

/-- The centre on `twoSpheres` of a disc of the chain centred at `v(z)`: `r(z)` on the first
sphere for `v = B`, `z` on the second for `v = C`, and `-e₂` on the first for `v = A`. -/
def p1csC2 (v : Fin (chain3.k + 1)) (z : S2) : S22 :=
  if v = 1 then Sum.inl (gwIso_R z) else if v = 2 then Sum.inr z else Sum.inl (-pt 2)

/-- The scale on `twoSpheres` of a disc of the chain on the component `v`. -/
def p1csE2 (v : Fin (chain3.k + 1)) (ε : ℝ) : ℝ := if v = 1 ∨ v = 2 then ε else 1 / 4

lemma p1csC2_zero (z : S2) : p1csC2 0 z = Sum.inl (-pt 2) := by
  rw [p1csC2, if_neg (by decide), if_neg (by decide)]
lemma p1csC2_one (z : S2) : p1csC2 1 z = Sum.inl (gwIso_R z) := if_pos rfl
lemma p1csC2_two (z : S2) : p1csC2 2 z = Sum.inr z := by
  rw [p1csC2, if_neg (by decide), if_pos rfl]
lemma p1csE2_zero (ε : ℝ) : p1csE2 0 ε = 1 / 4 := if_neg (by decide)
lemma p1csE2_one (ε : ℝ) : p1csE2 1 ε = ε := if_pos (Or.inl rfl)
lemma p1csE2_two (ε : ℝ) : p1csE2 2 ε = ε := if_pos (Or.inr rfl)

/-- The centres of `p1csA2`: `-e₂` on the first sphere, then those of the discs of `C.A`. -/
def p1csA2Ctr (i : Fin (C.A.nd + 1)) : S22 :=
  Fin.cases (Sum.inl (-pt 2)) (fun i => p1csC2 (NTSph.proj chain3.k (C.A.center i)).1
    (NTSph.proj chain3.k (C.A.center i)).2) i

/-- The scales of `p1csA2`. -/
def p1csA2Eps (i : Fin (C.A.nd + 1)) : ℝ :=
  Fin.cases (1 / 4) (fun i => p1csE2 (NTSph.proj chain3.k (C.A.center i)).1 (C.A.ε i)) i

lemma p1csA2Ctr_succ {i : Fin C.A.nd} {v : Fin (chain3.k + 1)} {z : S2}
    (hc : NTSph.comp chain3.k v z = C.A.center i) : p1csA2Ctr C i.succ = p1csC2 v z := by
  simp only [p1csA2Ctr, Fin.cases_succ, ← hc, NTSph.proj_comp]

lemma p1csA2Eps_succ {i : Fin C.A.nd} {v : Fin (chain3.k + 1)} {z : S2}
    (hc : NTSph.comp chain3.k v z = C.A.center i) : p1csA2Eps C i.succ = p1csE2 v (C.A.ε i) := by
  simp only [p1csA2Eps, Fin.cases_succ, ← hc, NTSph.proj_comp]

/-- The disc points of the disc at `-e₂` of the first sphere. -/
lemma p1cs_discPt_extra' (p : ℝ × ℝ) :
    twoSpheres.discPt (Sum.inl (-pt 2) : S22) (1 / 4) p = Sum.inl (p1nsDp (-pt 2) (1 / 4) p) :=
  p1ns_discPt_inl _ _ _

/-- **The discs of `p1csA2` avoid the two copies of `e₂`.** -/
lemma p1csA2_ne (i : Fin (C.A.nd + 1)) {p : ℝ × ℝ} (hp : p ∈ closedDisc) :
    twoSpheres.discPt (p1csA2Ctr C i) (p1csA2Eps C i) p ≠ Sum.inl (pt 2) ∧
      twoSpheres.discPt (p1csA2Ctr C i) (p1csA2Eps C i) p ≠ Sum.inr (pt 2) := by
  have hex : twoSpheres.discPt (Sum.inl (-pt 2) : S22) (1 / 4) p ≠ Sum.inl (pt 2) ∧
      twoSpheres.discPt (Sum.inl (-pt 2) : S22) (1 / 4) p ≠ Sum.inr (pt 2) := by
    rw [p1cs_discPt_extra']
    exact ⟨fun h => p1cs_dp_neg_ne _ p (Sum.inl_injective h), Sum.inl_ne_inr⟩
  induction i using Fin.cases with
  | zero => exact hex
  | succ i =>
    obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
    rw [p1csA2Ctr_succ C hc, p1csA2Eps_succ C hc]
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · rw [p1csC2_zero, p1csE2_zero]
      exact hex
    · rw [p1csC2_one, p1csE2_one, p1ns_discPt_inl]
      have h := C.hG.avoid i (gwIso_ψ (gwIso_R z) p) (p1cs_ψ_closedDisc _ hp) (p1csJB' C)
      rw [← hc, p1cs_discPt_comp, p1csJB'_node] at h
      refine ⟨fun h' => h ?_, Sum.inl_ne_inr⟩
      have e := congrArg gwIso_R (Sum.inl_injective h')
      rw [p1cs_R_dp, gwIso_R_pt2] at e
      rw [e]
    · rw [p1csC2_two, p1csE2_two, p1ns_discPt_inr]
      have h := C.hG.avoid i p hp (p1csJC C)
      rw [← hc, p1cs_discPt_comp, p1csJC_node] at h
      exact ⟨Sum.inr_ne_inl, fun h' => h (congrArg _ (Sum.inr_injective h'))⟩

/-- **The atlas of `twoSpheres` at the second node of a corner chart**: the disc of scale `1/4`
at `-e₂` on the first sphere and the discs of `C.A` (those on `B` moved by `r` to the first sphere,
those on `C` on the second, those on `A` replaced by the disc at `-e₂`); the necks `σ₋₁` at the
two copies of `e₂`, starting where the necks of `C.A` at `B(-e₂)` and `C(e₂)` do. -/
def p1csA2 : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)) where
  nd := C.A.nd + 1
  center := p1csA2Ctr C
  ε := p1csA2Eps C
  ε_pos i := by
    induction i using Fin.cases with
    | zero => norm_num [p1csA2Eps]
    | succ i =>
      obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
      rw [p1csA2Eps_succ C hc]
      rcases p1cec_fin3 v with rfl | rfl | rfl
      · rw [p1csE2_zero]; norm_num
      · rw [p1csE2_one]; exact C.A.ε_pos i
      · rw [p1csE2_two]; exact C.A.ε_pos i
  disc_chart i p _ := ⟨Set.eq_univ_iff_forall.1 (twoSpheres_target _) _, mem_extChartAt_source _⟩
  disc_avoid i p hp q hq hmem := by
    obtain rfl : q = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hq
    have h := p1csA2_ne C i (p := p) (by simp only [closedDisc, mem_ofPred_eq]; linarith)
    rcases Sym2.mem_iff.1 hmem with h' | h'
    exacts [h.1 h', h.2 h']
  nn := 2
  node := p1csNd
  hol j := nodeChart (p1csNd j)
  s0 := ![C.A.s0 (p1csJB' C), C.A.s0 (p1csJC C)]
  isHol j := isHolChart_nodeChart _ (p1csNd_nodal j)
  neck_chart j p _ := ⟨Set.eq_univ_iff_forall.1 (nodeChart_target _) _, mem_extChartAt_source _⟩
  node_nodal j := (p1csNd_nodal j)
  nodal_node q hq x hx := by
    rcases twoSpheres_nodal_cases ⟨q, hq, hx⟩ with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  cover y := by
    have hextra : ∀ x : S2, x ≠ pt 2 → ‖extChartAt 𝓘(ℝ, E2) (-pt 2 : S2) x‖ ≤ 1 / 16 →
        ∃ i, ∃ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧
          (Sum.inl x : S22) = twoSpheres.discPt (p1csA2Ctr C i) (p1csA2Eps C i) p := by
      intro x hx hn
      obtain ⟨p, hp, hy⟩ := p1cs_extra_cover hx hn
      refine ⟨0, p, hp, ?_⟩
      change _ = twoSpheres.discPt (Sum.inl (-pt 2) : S22) (1 / 4) p
      rw [p1cs_discPt_extra', ← hy]
    rcases y with x | x
    · have hxR : x = gwIso_R (gwIso_R x) := (gwIso_R_R x).symm
      rcases C.A.cover (NTSph.comp chain3.k 1 (gwIso_R x)) with
        ⟨i, p, hp, hx⟩ | ⟨j, hj | ⟨p, hp, hx⟩⟩
      · obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
        rw [← hc, p1cs_discPt_comp] at hx
        obtain ⟨rfl, hx'⟩ := NTSph.comp_inj.1 hx
        refine Or.inl ⟨i.succ, gwIso_ψ z p, by rw [gwIso_ψ_rad]; exact hp, ?_⟩
        rw [p1csA2Ctr_succ C hc, p1csA2Eps_succ C hc, p1csC2_one, p1csE2_one,
          p1ns_discPt_inl, hxR, hx', p1cs_R_dp']
      · rcases (p1cs_comp_nodal (hj ▸ C.node_nodal j)).2 with h | h
        · rw [h, gwIso_R_pt2] at hxR
          exact Or.inl (hextra x (hxR ▸ p1cs_pt2_ne.symm) (by
            rw [hxR, gwIso_extChartAt_self, norm_zero]; norm_num))
        · rw [h, gwIso_R_neg_pt2] at hxR
          exact Or.inr ⟨0, Or.inl (by rw [hxR]; rfl)⟩
      · obtain ⟨v, b, hn, hpol⟩ := p1cs_neck_polar C j
        rw [hpol] at hx
        obtain ⟨rfl, hx'⟩ := NTSph.comp_inj.1 hx
        rw [hx'] at hxR
        cases b
        · have hj : j = p1csJB' C := p1cs_node_injective C (hn.trans (p1csJB'_node C).symm)
          subst hj
          refine Or.inr ⟨0, Or.inr ⟨p, hp, ?_⟩⟩
          change _ = holChartInl.symm (expPolar p)
          rw [nodeSec_holChartInl_symm, hxR]
          exact congrArg Sum.inl (p1cs_R_symm' (expPolar p))
        · have hs : 2 ≤ p.1 := by linarith [C.hs0 j]
          change x = gwIso_R (nodeU_chart.symm (expPolar p)) at hxR
          rw [p1cs_R_symm] at hxR
          subst hxR
          refine Or.inl (hextra _ (p1csS1_symm_ne _) ?_)
          rw [p1cs_chart_neg_symm, norm_expPolar]
          exact p1cs_exp_le hs
    · rcases C.A.cover (NTSph.comp chain3.k 2 x) with ⟨i, p, hp, hx⟩ | ⟨j, hj | ⟨p, hp, hx⟩⟩
      · obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
        rw [← hc, p1cs_discPt_comp] at hx
        obtain ⟨rfl, rfl⟩ := NTSph.comp_inj.1 hx
        refine Or.inl ⟨i.succ, p, hp, ?_⟩
        rw [p1csA2Ctr_succ C hc, p1csA2Eps_succ C hc, p1csC2_two, p1csE2_two,
          p1ns_discPt_inr]
      · have hx2 := (p1cs_comp_nodal (hj ▸ C.node_nodal j)).1 (by decide)
        exact Or.inr ⟨1, Or.inl (by rw [hx2]; rfl)⟩
      · obtain ⟨v, b, hn, hpol⟩ := p1cs_neck_polar C j
        rw [hpol] at hx
        obtain ⟨rfl, rfl⟩ := NTSph.comp_inj.1 hx
        have hb := (p1cs_comp_nodal (hn ▸ C.node_nodal j)).1 (by decide)
        cases b
        · exact absurd hb.symm p1cs_pt2_ne
        have hj : j = p1csJC C := p1cs_node_injective C (hn.trans (p1csJC_node C).symm)
        subst hj
        refine Or.inr ⟨1, Or.inr ⟨p, hp, ?_⟩⟩
        change _ = holChartInr.symm (expPolar p)
        rw [nodeSec_holChartInr_symm]
        rfl

/-- **`p1csA2` has the standard necks.** -/
theorem p1csA2_isStdNeck : IsStdNeck (p1csA2 C) := fun _ => rfl

/-- **`p1csA2` satisfies `GlueCharts`.** -/
theorem p1csA2_glueCharts : GlueCharts (p1csA2 C) :=
  glueCharts_of_isStdNeck (p1csA2_isStdNeck C) p1csNd_injective fun i p hp j => by
    fin_cases j
    exacts [(p1csA2_ne C i hp).1, (p1csA2_ne C i hp).2]

end A2

end GWMemoir
