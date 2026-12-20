import GWMemoir.P1NN80
import GWMemoir.P1NCRKer
import GWMemoir.P1NFamNeck

/-!
# The hypotheses of the neck identity between two ghost-bubble charts, together

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–70), Theorem
2.57 and Lemmas 3.14–3.17 (transitions between ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`).

`GWMemoir.p1nf2_neck_chart` is the neck part of the transition between two ghost-bubble charts,
read in the chart `φ` of `S²` at `e₂`.  This file shows that its hypotheses hold together, for a
section which collapses the neck: the vector field `ξ_c` of `S²` whose reading in the chart at
`e₂` is `−c(y) φ(y)`, `c` a cut-off in the height (`1` above `4/5`, `0` below `3/5`).  Its map
`exp_{u₀}(ξ_c)` is `φ⁻¹((1 − c) φ)` on the main sphere and `e₂` on the ghost sphere, so the glued
neck function of the section is minus the glued reading of the centre, and the output of Theorem
2.57 for it is `0`.

* `p1nf3Fld`, **`p1nf3_fld_sm`**: the collapsing field is smooth (`P1NCSm`);
  `p1nf3_fld_read`: `Γ_{y → e₂} ξ_c(y) = −c(y) φ(y)`;
* `p1nf3Eta = p1ncExt ξ_c`, `p1nf3Ex`, `p1nf3_pre`, `p1nf3_phi_ex`: `exp_{u₀}` of the section;
  **`p1nf3_neckHyp`**: `P1NFNeckHyp`; **`p1nf3_gluNeck`**: `P1NGluNeck 1 δ₀ η_c (p1nfZeta η_c)`;
  `p1nf3_exists_rep`: blocks representing `η_c` (`p1ncBlk`);
* `p1nf3_rep_X`, `p1nf3_rep_Y`, **`p1nf3_gl`**: the neck representatives and the glued neck
  function, `p1nezGl β R ϑ η_c k = −p1nf2BgGl β R k`;
* `p1nf3_G_zero`: the real Möbius change for `c′ = c` fixes `0`;
* **`p1nf3_out_zero`**: for the source section `η_c` and a background `b₀` whose glued function
  is `p1nf2BgGl`, the solution of the equations of Theorem 2.57 is `0`;
* **`p1nf3_neck_chart_witness`**: all hypotheses of `p1nf2_neck_chart` at once (`η = η′ = η_c`,
  `b₀ = −N(x)`, `η_o = 0`, `u = v = 0`, `S = 1`, `L = p1NLoc`, `ρ = 1`);
  `p1nf3_neck_chart_collapse`: `p1nf2_neck_chart` applied to these data.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The collapsing field -/

section Fld

def p1nf3Cut : S2 → ℝ := p1nsCut (3 / 5) (4 / 5)

def p1nf3Fld (y : S2) : E2 :=
  -(p1nf3Cut y • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y (φp y))

lemma p1nf3_cut_zero {y : S2} (hy : p1nsHt y ≤ 3 / 5) : p1nf3Cut y = 0 :=
  p1nsCut_eq_zero (by norm_num) hy

lemma p1nf3_cut_one {y : S2} (hy : 4 / 5 ≤ p1nsHt y) : p1nf3Cut y = 1 :=
  p1nsCut_eq_one (by norm_num) hy

lemma p1nf3_cut_mem (y : S2) : 0 ≤ p1nf3Cut y ∧ p1nf3Cut y ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma p1nf3_fld_zero {y : S2} (hy : p1nsHt y ≤ 3 / 5) : p1nf3Fld y = 0 := by
  rw [p1nf3Fld, p1nf3_cut_zero hy, zero_smul, neg_zero]

lemma p1nf3_fld_read {y : S2} (hy : y ≠ -pt 2) :
    tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (p1nf3Fld y) = -(p1nf3Cut y • φp y) := by
  have hs : y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := p1ns_mem_source hy
  have hy' : y ∈ (extChartAt 𝓘(ℝ, E2) y).source := mem_extChartAt_source y
  rw [p1nf3Fld, map_neg, map_smul, tangentCoordChange_comp ⟨⟨hs, hy'⟩, hs⟩,
    tangentCoordChange_self hs]

lemma p1nf3_fld_pt2 : p1nf3Fld (pt 2) = 0 := by
  rw [p1nf3Fld, p1ng_phi_pt2, map_zero, smul_zero, neg_zero]

/-- `y ↦ Γ_{e₂ → x}(y) φ(y)` is smooth on the charts at `e₂` and `x`. -/
lemma p1nf3_tcc_smooth (x : S2) {y : S2} (hy : y ≠ -pt 2)
    (hx : y ∈ (extChartAt 𝓘(ℝ, E2) x).source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
      (fun y' => tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) x y' (φp y')) y := by
  have hs : y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := p1ns_mem_source hy
  have hinst : IsManifold 𝓘(ℝ, E2) (∞ + 1) S2 := by
    have e : ((∞ : ℕ∞ω) + 1) = ∞ := by simp
    rw [e]; infer_instance
  have hF := contDiffOn_fderiv_coord_change (I := 𝓘(ℝ, E2)) (n := ∞)
    ⟨chartAt E2 (pt 2 : S2), chart_mem_atlas E2 (pt 2 : S2)⟩ ⟨chartAt E2 x, chart_mem_atlas E2 x⟩
  set U := (((chartAt E2 (pt 2 : S2)).extend 𝓘(ℝ, E2)).symm ≫
    (chartAt E2 x).extend 𝓘(ℝ, E2)).source with hU
  have hUo : IsOpen U := by
    have e : U = (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm ⁻¹'
        (extChartAt 𝓘(ℝ, E2) x).source := by
      rw [hU, PartialEquiv.trans_source]
      change (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).target ∩ _ = _
      rw [S2_target, univ_inter]
      rfl
    rw [e]
    exact (isOpen_extChartAt_source x).preimage p1ng_continuous_symm
  have hyU : φp y ∈ U := by
    refine ⟨?_, ?_⟩
    · change φp y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).target
      rw [S2_target]; trivial
    · change (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm (φp y) ∈ (extChartAt 𝓘(ℝ, E2) x).source
      rw [(extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).left_inv hs]; exact hx
  have hD : ContDiffAt ℝ ∞ (fun v : E2 => fderivWithin ℝ ((chartAt E2 x).extend 𝓘(ℝ, E2) ∘
      ((chartAt E2 (pt 2 : S2)).extend 𝓘(ℝ, E2)).symm) (range 𝓘(ℝ, E2)) v v) (φp y) :=
    ((hF.contDiffAt (hUo.mem_nhds hyU)).clm_apply contDiffAt_id)
  have hφ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ φp y :=
    contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E2)])
  exact hD.comp_contMDiffAt hφ

/-- **The collapsing field is smooth.** -/
theorem p1nf3_fld_sm : P1NCSm p1nf3Fld := by
  intro x y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hy2 : y = -pt 2
  · have ho : IsOpen {y : S2 | p1nsHt y < 3 / 5} :=
      isOpen_lt contMDiff_p1nsHt.continuous continuous_const
    have hy' : p1nsHt y < 3 / 5 := by rw [hy2, p1nsHt_neg_two]; norm_num
    have hev : (fun y' : S2 => tangentCoordChange 𝓘(ℝ, E2) y' x y' (p1nf3Fld y'))
        =ᶠ[𝓝 y] fun _ => (0 : E2) := by
      filter_upwards [ho.mem_nhds hy'] with z hz
      rw [p1nf3_fld_zero (le_of_lt hz), map_zero]
    exact contMDiffAt_const.congr_of_eventuallyEq hev
  · have hs : y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := p1ns_mem_source hy2
    have key : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y' => -(p1nf3Cut y' •
        tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) x y' (φp y'))) y :=
      ((contMDiff_p1nsCut _ _).contMDiffAt.smul (p1nf3_tcc_smooth x hy2 hy)).neg
    refine key.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) x).mem_nhds hy,
      (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds hs] with z hz1 hz2
    rw [p1nf3Fld, map_neg, map_smul,
      tangentCoordChange_comp ⟨⟨hz2, mem_extChartAt_source z⟩, hz1⟩]

end Fld

/-! ## 2. The collapsing section and its map `exp_{u₀}` -/

section Ex

/-- **The collapsing section** along `u₀`: the field `p1nf3Fld` on the main sphere, the constant
`p1nf3Fld e₂ = 0` on the ghost sphere. -/
abbrev p1nf3Eta : Section E2 twoSpheres := p1ncExt p1nf3Fld

lemma p1nf3_eta_inr (y : S2) : p1nf3Eta (Sum.inr y) = 0 := p1nf3_fld_pt2

/-- `exp` of the collapsing field on the main sphere. -/
def p1nf3Ex (y : S2) : S2 := p1NLoc.ex ⟨y, p1nf3Fld y⟩

lemma p1nf3_ex_low {y : S2} (hy : p1nsHt y ≤ 3 / 5) : p1nf3Ex y = y := by
  rw [p1nf3Ex, p1nf3_fld_zero hy]
  exact p1NLoc.ex_zero y

/-- **On the chart at `e₂`**: `exp(y) = φ⁻¹((1 − c(y)) φ(y))`. -/
lemma p1nf3_ex_eq {y : S2} (hy : y ≠ -pt 2) :
    p1nf3Ex y = (φp).symm ((1 - p1nf3Cut y) • φp y) := by
  have hs : y ∈ (φp).source := p1ns_mem_source hy
  by_cases hh : 1 / 2 ≤ p1nsHt y
  · rw [p1nf3Ex, p1NLoc_chart hs (p1lCen_eq_pt hh), p1nf3_fld_read hy, sub_smul, one_smul,
      sub_eq_add_neg]
  · have hl : p1nsHt y ≤ 3 / 5 := by linarith
    rw [p1nf3_ex_low hl, p1nf3_cut_zero hl, sub_zero, one_smul, (φp).left_inv hs]

lemma p1nf3_phi_ex (y : S2) : φp (p1nf3Ex y) = (1 - p1nf3Cut y) • φp y := by
  by_cases hy : y = -pt 2
  · have hl : p1nsHt y ≤ 3 / 5 := by rw [hy, p1nsHt_neg_two]; norm_num
    rw [p1nf3_ex_low hl, p1nf3_cut_zero hl, sub_zero, one_smul]
  · rw [p1nf3_ex_eq hy, p1ng_phi_symm]

/-- `exp` of the collapsing field is smooth. -/
lemma p1nf3_ex_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ p1nf3Ex := by
  intro y
  by_cases hy : y = -pt 2
  · have ho : IsOpen {y : S2 | p1nsHt y < 3 / 5} :=
      isOpen_lt contMDiff_p1nsHt.continuous continuous_const
    have hy' : p1nsHt y < 3 / 5 := by rw [hy, p1nsHt_neg_two]; norm_num
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hy'] with z hz
    exact p1nf3_ex_low (le_of_lt hz)
  · have hs : y ∈ (φp).source := p1ns_mem_source hy
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y' => (1 - p1nf3Cut y') • φp y') y :=
      (contMDiff_const.sub (contMDiff_p1nsCut _ _)).contMDiffAt.smul
        (contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E2)]))
    have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (φp).symm ((1 - p1nf3Cut y) • φp y) :=
      (contMDiffOn_extChartAt_symm (n := ∞) (pt 2 : S2)).contMDiffAt
        ((isOpen_extChartAt_target (pt 2 : S2)).mem_nhds (by rw [S2_target]; trivial))
    refine (h2.comp y h1).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds hs]
      with z hz
    exact p1nf3_ex_eq (fun h => by rw [p1ng_source] at hz; exact hz h)

/-- `exp_{u₀}` of the collapsing section: `p1nf3Ex` on the main sphere, `e₂` on the ghost. -/
lemma p1nf3_pre : p1NPre p1NLoc p1nf3Eta = Sum.elim p1nf3Ex (fun _ => pt 2) := by
  funext z
  rcases z with y | y
  · rfl
  · change p1NLoc.ex ⟨pt 2, p1nf3Fld (pt 2)⟩ = pt 2
    rw [p1nf3_fld_pt2]
    exact p1NLoc.ex_zero _

/-- Above the height `3/5` the chart at `e₂` has norm `< 1`. -/
lemma p1nf3_norm_phi_lt {y : S2} (hy : 3 / 5 < p1nsHt y) : ‖φp y‖ < 1 := by
  have hne : y ≠ -pt 2 := by
    intro h; rw [h, p1nsHt_neg_two] at hy; norm_num at hy
  rw [p1ng_norm_phi hne]
  have hsrc : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hne
  have e := p1nsHt_symm (nodeU_chart y)
  rw [nodeU_chart.left_inv hsrc] at e
  rw [e, lt_div_iff₀ (by positivity)] at hy
  have hr := norm_nonneg (nodeU_chart y)
  nlinarith

/-- **The hypotheses on `exp_{u₀}` of the collapsing section** (`P1NFNeckHyp`). -/
theorem p1nf3_neckHyp : P1NFNeckHyp p1nf3Eta where
  cont := by
    rw [p1nf3_pre]
    exact (p1nf3_ex_smooth.sumElim contMDiff_const).continuous
  close := by
    intro z hz
    rw [p1nf3_pre]
    rcases hz with ⟨y, ⟨hy, -⟩, rfl⟩ | ⟨y, rfl⟩
    · refine ⟨?_, ?_⟩
      · change p1nf3Ex y ∈ (φp).source
        rw [p1nf3_ex_eq hy]
        exact p1ns_mem_source (p1ng_symm_ne _)
      · change ‖φp (p1nf3Ex y) - φp y‖ < 1
        rw [p1nf3_phi_ex, sub_smul, one_smul, sub_sub_cancel_left, norm_neg, norm_smul]
        by_cases hh : p1nsHt y ≤ 3 / 5
        · rw [p1nf3_cut_zero hh, norm_zero, zero_mul]; exact one_pos
        · push_neg at hh
          have h1 := p1nf3_norm_phi_lt hh
          have h2 : ‖p1nf3Cut y‖ ≤ 1 := by
            rw [Real.norm_eq_abs, abs_of_nonneg (p1nf3_cut_mem y).1]
            exact (p1nf3_cut_mem y).2
          nlinarith [norm_nonneg (p1nf3Cut y), norm_nonneg (φp y)]
    · refine ⟨mem_extChartAt_source _, ?_⟩
      change ‖φp (pt 2) - φp (pt 2)‖ < 1
      rw [sub_self, norm_zero]; exact one_pos
  hloc := by
    intro x _ hsrc
    have hO : IsOpen ({Sum.inl (-pt 2)}ᶜ : Set twoSpheres.S) := isClosed_singleton.isOpen_compl
    have hxO : x ∈ ({Sum.inl (-pt 2)}ᶜ : Set twoSpheres.S) := by
      rintro rfl
      rw [p1nf3_pre] at hsrc
      change p1nf3Ex (-pt 2) ∈ (φp).source at hsrc
      rw [p1nf3_ex_low (by rw [p1nsHt_neg_two]; norm_num), p1ng_source] at hsrc
      exact hsrc rfl
    refine p1nz_sobInvHloc_of_smooth hO hxO fun z hz => ?_
    rcases z with y | y
    · refine (contMDiffAt_inl_iff (M := S2) (M' := S2)
        (f := fun z => φp (p1NPre p1NLoc p1nf3Eta z))).2 ?_
      have hy : y ≠ -pt 2 := fun h => hz (by rw [h]; rfl)
      have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y => (1 - p1nf3Cut y) • φp y) y :=
        (contMDiff_const.sub (contMDiff_p1nsCut _ _)).contMDiffAt.smul
          (contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact p1ns_mem_source hy))
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y' => ?_)
      change φp (p1nf3Ex y') = _
      exact p1nf3_phi_ex y'
    · refine (contMDiffAt_inr_iff (M := S2) (M' := S2)
        (f := fun z => φp (p1NPre p1NLoc p1nf3Eta z))).2 ?_
      refine (contMDiffAt_const (c := φp (pt 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun y' => ?_)
      have e : p1NLoc.ex ⟨pt 2, p1nf3Fld (pt 2)⟩ = pt 2 := by
        rw [p1nf3_fld_pt2]; exact p1NLoc.ex_zero _
      change φp (p1NLoc.ex ⟨pt 2, p1nf3Fld (pt 2)⟩) = φp (pt 2)
      rw [e]

end Ex

/-! ## 3. The collapsing section in `E_{u₀}` and its neck functions -/

section Neck

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)

include hA in
/-- **`P1NGluNeck` for the collapsing section**: for an atlas with `s₀ ≥ 1` on the necks and
blocks representing it, its reading at the node is `p1nfZeta`. -/
theorem p1nf3_gluNeck {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    (hs0 : ∀ j, 1 ≤ A.s0 j) {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) p1nf3Eta v) :
    P1NGluNeck 1 (δ 0) p1nf3Eta (p1nfZeta p1nf3Eta) :=
  p1nf_gluNeck hA hs0 hr p1nf3_neckHyp

/-- **Blocks of the collapsing section**: for `δ₀ < 2π` there is a block tuple representing it. -/
theorem p1nf3_exists_rep (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (hδ0 : δ 0 < 2 * Real.pi) :
    ∃ v : (blocks A δ h0 hmono) 0,
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) p1nf3Eta v := by
  obtain ⟨χ, hχs, hχ⟩ := p1nd_exists_cut hA
  exact ⟨_, p1ncBlk_isRep hA hχs hχ δ h0 hmono p1nf3_fld_sm hδ0⟩

/-- The height of the neck points `χ⁻¹(e^{−2π(s + 1 + it)})`, `s ≥ 0`, is at least `4/5`. -/
lemma p1nf3_ht_neck {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    4 / 5 ≤ p1nsHt (nodeU_chart.symm (expPolar (s + 1, t))) := by
  rw [p1nsHt_symm, norm_expPolar]
  set r := Real.exp (-2 * Real.pi * (s + 1, t).1) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have h1 : r ≤ Real.exp (-1) ^ 2 := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith [Real.pi_gt_three]
  have h2 := Real.exp_neg_one_lt_half
  have he := (Real.exp_pos (-1)).le
  have h3 : r < 1 / 4 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma p1nf3_const_X (k : Fin p1mcN) :
    neckConst (p1NAtlas A hA) (glNodeX A) k p1nf3Eta = 0 := by
  have hnode : (p1NAtlas A hA).node (glNodeX A) = Sum.inl (pt 2) := p1nez_node_X
  simp only [neckConst, hnode]
  change crd k (p1nf3Fld (pt 2)) = 0
  rw [p1nf3_fld_pt2, map_zero]

lemma p1nf3_const_Y (k : Fin p1mcN) :
    neckConst (p1NAtlas A hA) (glNodeY A) k p1nf3Eta = 0 := by
  have hnode : (p1NAtlas A hA).node (glNodeY A) = Sum.inr (pt 2) := p1nez_node_Y
  simp only [neckConst, hnode]
  change crd k (p1nf3Fld (pt 2)) = 0
  rw [p1nf3_fld_pt2, map_zero]

/-- **The neck representative at `inl e₂`** of the collapsing section, `s₀ = 1`:
`−β₀(s) φ(χ⁻¹(e^{−2π(s + 1 + it)}))_k`, everywhere. -/
lemma p1nf3_rep_X (hs0 : A.s0 (glNodeX A) = 1) (k : Fin p1mcN) (s t : ℝ) :
    neckRep (p1NAtlas A hA) (glNodeX A) k p1nf3Eta (s, t) =
      -(Real.smoothTransition s * p1nf2Bg k (s, t)) := by
  have hpol : twoSpheres.polar ((p1NAtlas A hA).hol (glNodeX A))
      (s + (p1NAtlas A hA).s0 (glNodeX A), t) =
        (Sum.inl (nodeU_chart.symm (expPolar (s + 1, t))) : S22) := by
    change twoSpheres.polar (A.hol (glNodeX A)) (s + A.s0 (glNodeX A), t) = _
    rw [p1nez_hol_X hA, hs0]
    exact p1nn_polar_inl _
  have hc := p1nf3_const_X hA k
  have hnode : (p1NAtlas A hA).node (glNodeX A) = Sum.inl (pt 2) := p1nez_node_X
  simp only [neckRep, hc, sub_zero]
  rw [hpol, hnode]
  rcases lt_or_ge s 0 with hs | hs
  · simp only [Real.smoothTransition.zero_of_nonpos hs.le, zero_mul, neg_zero]
  · change Real.smoothTransition s * crd k (tangentCoordChange 𝓘(ℝ, E2)
      (nodeU_chart.symm (expPolar (s + 1, t))) (pt 2 : S2)
      (nodeU_chart.symm (expPolar (s + 1, t))) (p1nf3Fld (nodeU_chart.symm (expPolar (s + 1, t)))))
      = _
    rw [p1nf3_fld_read (nodeSa_chi_symm_ne _), p1nf3_cut_one (p1nf3_ht_neck hs t), one_smul,
      map_neg, p1nf2Bg]
    ring

/-- **The neck representative at `inr e₂`** of the collapsing section vanishes. -/
lemma p1nf3_rep_Y (hs0 : A.s0 (glNodeY A) = 1) (k : Fin p1mcN) (s t : ℝ) :
    neckRep (p1NAtlas A hA) (glNodeY A) k p1nf3Eta (s, t) = 0 := by
  have hpol : twoSpheres.polar ((p1NAtlas A hA).hol (glNodeY A))
      (s + (p1NAtlas A hA).s0 (glNodeY A), t) =
        (Sum.inr (nodeU_chart.symm (expPolar (s + 1, t))) : S22) := by
    change twoSpheres.polar (A.hol (glNodeY A)) (s + A.s0 (glNodeY A), t) = _
    rw [p1nez_hol_Y hA, hs0]
    change holChartInr.symm _ = _
    exact nodeSec_holChartInr_symm _
  have hc := p1nf3_const_Y hA k
  have hnode : (p1NAtlas A hA).node (glNodeY A) = Sum.inr (pt 2) := p1nez_node_Y
  simp only [neckRep, hc, sub_zero]
  rw [hpol, hnode]
  change Real.smoothTransition s * crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2)
    (pt 2 : S2) (p1nf3Fld (pt 2))) = 0
  rw [p1nf3_fld_pt2, map_zero, map_zero, mul_zero]

/-- **The glued neck function of the collapsing section** is minus the glued function of the
main-sphere reading of the centre: `p1nezGl β R ϑ η_c k = −p1nf2BgGl β R k`. -/
lemma p1nf3_gl (hs0X : A.s0 (glNodeX A) = 1) (hs0Y : A.s0 (glNodeY A) = 1) (β : ℝ → ℝ)
    (R ϑ : ℝ) (k : Fin p1mcN) (x : ℝ × ℝ) :
    p1nezGl hA β R ϑ p1nf3Eta k x = -p1nf2BgGl β R k x := by
  obtain ⟨s, t⟩ := x
  simp only [p1nezGl, p1nf2BgGl, p1nf3_const_X hA k, p1nf3_rep_X hA hs0X,
    p1nf3_rep_Y hA hs0Y]
  ring

end Neck

/-! ## 4. The output of Theorem 2.57 for the collapsing section -/

section Out

/-- The real Möbius change of the target for `c′ = c` fixes `0`. -/
lemma p1nf3_G_zero (c : p1Conf3) : p1nexGm (p1MobInv c ∘ p1Mob c) 0 = 0 := by
  have hC : p1nexC (0 : E2) = 0 := funext fun i => map_zero (crd (p1nexCast i))
  have h := p1nexGm_C (p1MobInv c ∘ p1Mob c) (v := 0) (by rw [norm_zero]; norm_num)
  rw [hC] at h
  rw [h, Function.comp_apply, p1MobInv_p1Mob, p1ng_phi_symm, hC]

variable {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β γ : ℝ → ℝ} (hβ : IsCutoff β)
  (hγ : IsCutoff γ)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ D : ℝ} (hW : P1ndtWt δ κ D)
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}

local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The output for the collapsing section is `0`.**  For the source section `η_c`
(`p1nf3Eta`) with blocks `x`, a background pair `b₀` whose glued function is that of the
main-sphere reading of the centre, and `G(0) = 0`, the solution `η_o` of the equations of
Theorem 2.57 for the input `[Ξ(b(p), N(x) + b₀)]_k` is `0`: the glued function of the input is
`0` on `(0, R(b(p)))`. -/
theorem p1nf3_out_zero (hG0 : G 0 = 0) (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) (hs0X : A.s0 (glNodeX A) = 1)
    (hs0Y : A.s0 (glNodeY A) = 1) {x : (blocks A δ h0 hmono) 0}
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) p1nf3Eta x)
    (b₀ : (p1ndtD2 δ h0 hmono) 0)
    (hB : ∀ j, ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (b p)) →
      p1ndtGl β δ h0 hmono (glLength (b p)) (glTwist (b p)) b₀ j y =
        p1nf2BgGl β (glLength (b p)) (p1nexCast j) y)
    (k : Fin 2) {fm : ℝ × ℝ → ℝ × ℝ} {ηo : (scPair δ h0 hmono) 0}
    (hS : tr257_Solves δ h0 hmono hγ hβ (h257_α h p.1) (b p)
      (tr257_cylMap fun z => p1ncLfNp k1 k2 dp p (z + h)) fm
      (p1nexQk δ h0 hmono k 0
        (p1ndtXi hG hβ δ h0 hmono hW (b p, p1nexNB δ h0 hmono 0 x + b₀))) ηo) :
    ηo = 0 := by
  have hR2 := two_le_glLength (p1ney_alpha Hy hp ha).1 (p1ney_alpha Hy hp ha).2
  obtain ⟨Vo, hVo⟩ := p1nex_exists_rep δ h0 hmono
    (Phi δ h0 hmono hγ hR2 (glTwist (h257_α h p.1)) 0 ηo).1
  have hae := p1nez_neck_ae hG hβ hγ δ h0 hmono hW hA Hy hp ha hr b₀
    (B := fun j => p1nf2BgGl β (glLength (b p)) (p1nexCast j))
    (fun j s t => p1nf2_bgGl_per _ _ s t) hB k hS hVo
  have hz : ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (h257_α h p.1)) →
      (vl Vo) y = (vl (0 : H (3 + 0) (δ_nonneg δ h0 hmono 0))) y := by
    have ez : ∀ᵐ y ∂cyl, (vl (0 : H (3 + 0) (δ_nonneg δ h0 hmono 0))) y = 0 := by
      rw [map_zero]; exact Lp.coeFn_zero _ _ _
    filter_upwards [hae, ez] with y e1 e2 hy
    rw [e1 hy, e2]
    simp only [p1nf3_gl hA hs0X hs0Y, neg_add_cancel]
    exact congrFun hG0 k
  obtain ⟨-, h2⟩ := p1ney_neck_comp hG hβ hγ δ h0 hmono hW Hy hp ha
    (p1nexNB δ h0 hmono 0 x + b₀) k hS
  have h1 : (Phi δ h0 hmono hγ hR2 (glTwist (h257_α h p.1)) 0 ηo).1 = 0 := by
    rw [← hVo]
    exact (tr257_mk_eq_of_ae (I := Ioo 0 (glLength (h257_α h p.1))) (hI := measurableSet_Ioo)
      (m := 0) hz).trans (Submodule.Quotient.mk_zero _)
  apply (gluingScIso δ h0 hmono hγ hR2 (glTwist (h257_α h p.1)) 0).injective
  change Phi δ h0 hmono hγ hR2 (glTwist (h257_α h p.1)) 0 ηo =
    Phi δ h0 hmono hγ hR2 (glTwist (h257_α h p.1)) 0 0
  rw [map_zero]
  exact Prod.ext h1 h2

end Out

/-! ## 5. The hypotheses of `p1nf2_neck_chart` together -/

section Witness

lemma p1nf3H0 : 0 ≤ nodeWeights 0 := nodeWeights_spec.1.le

lemma p1nf3Hm : StrictMono nodeWeights := nodeWeights_spec.2.1

local notation "δN" => nodeWeights


/-- **The hypotheses of `GWMemoir.p1nf2_neck_chart` are satisfiable together.**  On an atlas
with standard necks starting at `s₀ = 1` (`GWMemoir.p1n_exists_atlas`), with the data of
`GWMemoir.p1ney_neck_comp_witness` (`c′ = c`, `z₀ = i`, `Z = i`, a point `p = (a′, 0)`,
`a′ ≠ 0`), the nodal weights, the standard cut-offs, `L = p1NLoc`, `ρ = 1`, `S = 1`:

* the source and the target section are the collapsing section `η_c = p1nf3Eta`, with its
  blocks `x` and its reading `ζ = p1nfZeta η_c` at the node;
* the background is `b₀ = −N(x)`, whose glued function is `B_j = p1nf2BgGl β R(b) j`;
* the output `η_o` of Theorem 2.57 is `0` (`p1nf3_out_zero`), with representatives
  `u = v = 0`. -/
theorem p1nf3_neck_chart_witness (c : p1Conf3) (k : Fin 2) :
    ∃ A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)), ∃ hA : IsStdNeck A,
      A.s0 (glNodeX A) = 1 ∧ A.s0 (glNodeY A) = 1 ∧
      IsContSection p1NFold p1nf3Eta ∧ IsMatchingSection twoSpheres p1nf3Eta ∧
      P1NAffine p1NLoc 1 ∧ P1NGluNeck 1 (δN 0) p1nf3Eta (p1nfZeta p1nf3Eta) ∧
      ∃ h : ℂ × ℂ → ℂ, ∃ ρ > 0, p1nexIB Complex.I h ρ ∧ ∃ M h₁ ε : ℝ,
      ∃ Hy : p1ncLfHyp ε (Metric.ball (0 : ℂ) 1) h₁ (p1nexB h (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexK1 h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexK2 h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexSp h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexSm h) (fun _ : ℂ => Complex.I)) M,
      ∃ p : ℂ × ℂ, ∃ hp : p ∈ tr257_dom ε (Metric.ball (0 : ℂ) 1), ∃ ha : p.1 ≠ 0,
      ∃ x : (blocks A δN p1nf3H0 p1nf3Hm) 0,
        IsRep (A := p1NAtlas A hA) (δ := δN) (h0 := p1nf3H0) (hmono := p1nf3Hm) p1nf3Eta x ∧
      ∃ (b₀ : (p1ndtD2 δN p1nf3H0 p1nf3Hm) 0) (B : Fin 2 → ℝ × ℝ → ℝ),
        (∀ j, ContinuousOn (B j)
          (Ioo 0 (glLength (p1nexB h (fun _ : ℂ => Complex.I) p)) ×ˢ univ)) ∧
        (∀ j s t, B j (s, t + 1) = B j (s, t)) ∧
        (∀ j, ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (p1nexB h (fun _ : ℂ => Complex.I) p)) →
          p1ndtGl stdCutoff δN p1nf3H0 p1nf3Hm (glLength (p1nexB h (fun _ : ℂ => Complex.I) p))
            (glTwist (p1nexB h (fun _ : ℂ => Complex.I) p)) b₀ j y = B j y) ∧
        (∀ j (y : ℝ × ℝ), 1 ≤ y.1 →
          y.1 ≤ glLength (p1nexB h (fun _ : ℂ => Complex.I) p) - 1 →
          B j y = stdCutoff (y.1 - glLength (p1nexB h (fun _ : ℂ => Complex.I) p) / 2) *
            p1nf2Bg (p1nexCast j) y) ∧
      ∃ (fm : ℝ × ℝ → ℝ × ℝ) (ηo : (scPair δN p1nf3H0 p1nf3Hm) 0),
        tr257_Solves δN p1nf3H0 p1nf3Hm isCutoff_stdCutoff isCutoff_stdCutoff (h257_α h₁ p.1)
          (p1nexB h (fun _ : ℂ => Complex.I) p)
          (tr257_cylMap fun z => p1ncLfNp
            (p1ncLfKc Complex.I ρ (p1nexK1 h) (fun _ : ℂ => Complex.I))
            (p1ncLfKc Complex.I ρ (p1nexK2 h) (fun _ : ℂ => Complex.I))
            (p1ncLfKc Complex.I ρ (p1nexSp h) (fun _ : ℂ => Complex.I)) p (z + h₁)) fm
          (p1nexQk δN p1nf3H0 p1nf3Hm k 0
            (p1ndtXi (contDiff_p1nexGm (p1nex_mobG_witness c).1 (p1nex_mobG_witness c).2)
              isCutoff_stdCutoff δN p1nf3H0 p1nf3Hm p1ndtWt_nodeWeights
              (p1nexB h (fun _ : ℂ => Complex.I) p, p1nexNB δN p1nf3H0 p1nf3Hm 0 x + b₀))) ηo ∧
      ∃ Vo : H (3 + 0) (δ_nonneg δN p1nf3H0 p1nf3Hm 0),
        qZ δN p1nf3H0 p1nf3Hm (R := glLength (h257_α h₁ p.1)) 0 Vo =
          (Phi δN p1nf3H0 p1nf3Hm isCutoff_stdCutoff
            (two_le_glLength (p1ney_alpha Hy hp ha).1 (p1ney_alpha Hy hp ha).2)
            (glTwist (h257_α h₁ p.1)) 0 ηo).1 ∧
      ∃ u v : H (3 + 0) (δ_nonneg δN p1nf3H0 p1nf3Hm 0),
        qP δN p1nf3H0 p1nf3Hm 0 u = ηo.2.1 ∧ qN δN p1nf3H0 p1nf3Hm 0 v = ηo.2.2 ∧
        neckConst (p1NAtlas A hA) (glNodeX A) (p1nexCast k) p1nf3Eta = ηo.1 ∧
        (∀ᵐ y ∂cyl, 1 < y.1 →
          (valCLM (3 + 0) (δ_nonneg δN p1nf3H0 p1nf3Hm 0) u : ℝ × ℝ → ℝ) y =
            neckRep (p1NAtlas A hA) (glNodeX A) (p1nexCast k) p1nf3Eta (y.1 + h₁, y.2) +
              p1nf2Bg (p1nexCast k) (y.1 + h₁, y.2)) ∧
        ∀ᵐ y ∂cyl, y.1 < -(1 : ℝ) →
          (valCLM (3 + 0) (δ_nonneg δN p1nf3H0 p1nf3Hm 0) v : ℝ × ℝ → ℝ) y =
            neckRep (p1NAtlas A hA) (glNodeY A) (p1nexCast k) p1nf3Eta (h₁ - y.1, -y.2) := by
  obtain ⟨A, hA, hs1, -⟩ := p1n_exists_atlas
  have hX1 : A.s0 (glNodeX A) = 1 := hs1 _
  have hY1 : A.s0 (glNodeY A) = 1 := hs1 _
  obtain ⟨x, hr⟩ := p1nf3_exists_rep hA δN p1nf3H0 p1nf3Hm (nodeWeights_spec.2.2 0)
  set b₀ : (p1ndtD2 δN p1nf3H0 p1nf3Hm) 0 := -p1nexNB δN p1nf3H0 p1nf3Hm 0 x with hb₀
  obtain ⟨h, ρ, hρ, hIB, M, h₁, ε, Hy, p, hp, ha, fm, ηo, hS⟩ :=
    p1ney_neck_comp_witness c (p1nexNB δN p1nf3H0 p1nf3Hm 0 x + b₀) k
  set R := glLength (p1nexB h (fun _ : ℂ => Complex.I) p) with hR
  set ϑ := glTwist (p1nexB h (fun _ : ℂ => Complex.I) p) with hϑ
  have hB : ∀ j, ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 R →
      p1ndtGl stdCutoff δN p1nf3H0 p1nf3Hm R ϑ b₀ j y = p1nf2BgGl stdCutoff R (p1nexCast j) y := by
    intro j
    have e0 : p1nexNB δN p1nf3H0 p1nf3Hm 0 x + b₀ = 0 := add_neg_cancel _
    have hadd := p1nez_gl_add (β := stdCutoff) (δ := δN) (h0 := p1nf3H0) (hmono := p1nf3Hm) R ϑ
      (p1nexNB δN p1nf3H0 p1nf3Hm 0 x) b₀ j
    rw [e0] at hadd
    filter_upwards [hadd, p1nez_gl_ae hA δN p1nf3H0 p1nf3Hm hr (β := stdCutoff) R ϑ j,
      p1nez_gl_zero stdCutoff δN p1nf3H0 p1nf3Hm R ϑ j] with y e1 e2 e3 _
    rw [e3] at e1
    rw [e2, p1nf3_gl hA hX1 hY1] at e1
    simp only [Pi.zero_apply] at e1
    linarith
  have hηo : ηo = 0 := p1nf3_out_zero
    (contDiff_p1nexGm (p1nex_mobG_witness c).1 (p1nex_mobG_witness c).2) isCutoff_stdCutoff
    isCutoff_stdCutoff δN p1nf3H0 p1nf3Hm p1ndtWt_nodeWeights hA (p1nf3_G_zero c) Hy hp ha hX1 hY1
    hr b₀ hB k hS
  subst hηo
  obtain ⟨Vo, hVo⟩ := p1nex_exists_rep δN p1nf3H0 p1nf3Hm
    (Phi δN p1nf3H0 p1nf3Hm isCutoff_stdCutoff
      (two_le_glLength (p1ney_alpha Hy hp ha).1 (p1ney_alpha Hy hp ha).2)
      (glTwist (h257_α h₁ p.1)) 0 0).1
  have ez : ∀ᵐ y ∂cyl,
      (valCLM (3 + 0) (δ_nonneg δN p1nf3H0 p1nf3Hm 0)
        (0 : H (3 + 0) (δ_nonneg δN p1nf3H0 p1nf3Hm 0)) : ℝ × ℝ → ℝ) y = 0 := by
    rw [map_zero]; exact Lp.coeFn_zero _ _ _
  have hh := Hy.h_pos
  refine ⟨A, hA, hX1, hY1, p1ncExt_cont p1nf3_fld_sm, p1ncExt_matching _, p1NLoc_affine,
    p1nf3_gluNeck hA (fun j => (hs1 j).ge) hr, h, ρ, hρ, hIB, M, h₁, ε, Hy, p, hp, ha, x, hr,
    b₀, fun j => p1nf2BgGl stdCutoff R (p1nexCast j),
    fun j => (p1nf2_continuous_bgGl isCutoff_stdCutoff R _).continuousOn,
    fun j s t => p1nf2_bgGl_per R _ s t, hB, fun j y hy _ => p1nf2_bgGl_eq R _ hy,
    fm, 0, hS, Vo, hVo, 0, 0, map_zero _, map_zero _, p1nf3_const_X hA _, ?_, ?_⟩
  · filter_upwards [ez] with y e1 hy
    rw [e1, p1nf3_rep_X hA hX1, Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  · filter_upwards [ez] with y e1 _
    rw [e1, p1nf3_rep_Y hA hY1]

/-- **`p1nf2_neck_chart` for the data of `p1nf3_neck_chart_witness`**: for the collapsing
section on both sides, the neck identity holds on `1 < s < R(α) − 1` (both sides are `0`). -/
theorem p1nf3_neck_chart_collapse (c : p1Conf3) (k : Fin 2) :
    ∃ A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)), IsStdNeck A ∧
      ∃ h : ℂ × ℂ → ℂ, ∃ ρ h₁ : ℝ, ∃ p : ℂ × ℂ, p.1 ≠ 0 ∧
      ∀ s ∈ Ioo 1 (glLength (h257_α h₁ p.1) - 1), ∀ t : ℝ,
        crd (p1nexCast k) (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
            (p1NGl stdCutoff p.1 (p1NPre p1NLoc p1nf3Eta)
              (nodeU_chart.symm (expPolar (s + h₁ + 1, t))))) =
          p1nexGm (p1MobInv c ∘ p1Mob c) (fun j => crd (p1nexCast j)
            (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
            (p1NGl stdCutoff (p1nexB h (fun _ : ℂ => Complex.I) p) (p1NPre p1NLoc p1nf3Eta)
              (nodeU_chart.symm (expPolar
                ((p1neyRe (fun z => p1ncLfNp
                  (p1ncLfKc Complex.I ρ (p1nexK1 h) (fun _ : ℂ => Complex.I))
                  (p1ncLfKc Complex.I ρ (p1nexK2 h) (fun _ : ℂ => Complex.I))
                  (p1ncLfKc Complex.I ρ (p1nexSp h) (fun _ : ℂ => Complex.I)) p (z + h₁))
                  (s, t)).1 + 1,
                 (p1neyRe (fun z => p1ncLfNp
                  (p1ncLfKc Complex.I ρ (p1nexK1 h) (fun _ : ℂ => Complex.I))
                  (p1ncLfKc Complex.I ρ (p1nexK2 h) (fun _ : ℂ => Complex.I))
                  (p1ncLfKc Complex.I ρ (p1nexSp h) (fun _ : ℂ => Complex.I)) p (z + h₁))
                  (s, t)).2)))))) k := by
  obtain ⟨A, hA, hX1, hY1, hη, hm, hL, hN, h, ρ, -, -, M, h₁, ε, Hy, p, hp, ha, x, hr, b₀, B,
    hBc, hBp, hB, hBeq, fm, ηo, hS, Vo, hVo, u, v, hu, hv, hc, hX, hY⟩ :=
    p1nf3_neck_chart_witness c k
  exact ⟨A, hA, h, ρ, h₁, p, ha, fun s hs t =>
    p1nf2_neck_chart (contDiff_p1nexGm (p1nex_mobG_witness c).1 (p1nex_mobG_witness c).2)
      isCutoff_stdCutoff isCutoff_stdCutoff δN p1nf3H0
      p1nf3Hm p1ndtWt_nodeWeights hA Hy hp ha hη hr b₀ hBc hBp hB hBeq k hS hVo
      hη hu hv le_rfl hc hX hY hX1 hY1 hL le_rfl hN hm hN hm hs t⟩

end Witness

end GWMemoir
