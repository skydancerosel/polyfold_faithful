import GWMemoir.NTBundleG4Reg

/-!
# The zeros of the filled section of a chart on `sphTree2`, at the smooth points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and
Propositions 4.7, 4.23 (pp. 102–118), on a chart `C : NTChart sphTree2 ntCentre2` of the tree of
two spheres, local addition `p1NLoc`, necks of length `s₀ = 1`, with `eⱼ = ntcE C`.

`GWMemoir.nt_fillG_zero_iff_glued_sphTree2` identifies the zeros `f′(a, x) = 0` over `a ≠ 0`
with the holomorphic glued maps under `NTZeroHyp` and the regularity `P1NGlReg η_x`.
`P1NGlReg` asks for regularity at the nodal points as well, which a smooth point of `E_c`
need not have (the weights are `δ_m < 2π`; see `GWMemoir/NTBundleG4Reg.lean`).  Here the
same identification is proved under the off-node regularity `P1NGlRegO η_x`, which holds at
every smooth point of small norm (`ntg4_exists_p1NGlRegO`):

* `g4_contDiffAt_g`, `g4_mdiff_H`, `g4_gl_mdifferentiableAt`: under `P1NGlRegO`,
  `g = H ∘ χ⁻¹` is `C^∞` on `0 < |w| < e^{-2π}` and the glued map is differentiable at every
  point of `S²` (for `R(a) > 2`);
* `g4_dbar_neck_iff`, `g4_dbar_gl_of_pieces`, `g4_pieces_of_dbar_gl`: the glued map is
  holomorphic iff its three pieces are;
* `g4_glHolMid_iff`: `NTGlHolMid` (with `s₁ = 1`) is `∂_s F + J₀ ∂_t F = 0` on
  `(1, R - 1) × (0, 1)`;
* **`nt_fillG_zero_iff_glued_sphTree2_reg`**: the identification under `P1NGlRegO`;
* **`nt_fillG_zero_iff_glued_sphTree2_smooth`**: there are `R₀` and `r₀ > 0` such that for
  `(a, x)` in `O` with `x` a smooth point, `‖x‖ < r₀`, `a ≠ 0`, `‖a‖ < 1/2`, `R(a) > R₀` and
  `NTZeroHyp`: `f′(a, x) = 0` iff `∂̄_{jStd}(p1NMapSa p1NLoc c β a η_x) = 0` on `S_a`;
* `nt_fillG_zero_iff_glued_sphTree2_smooth_sat`: its hypotheses hold together at `(a, 0)` on a
  chart of `p1nb_exists_chart`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist isCutoff_stdCutoff)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "NN" => Fin (Module.finrank ℝ E2)

/-! ## 1. The glued map under `P1NGlRegO` -/

section Glued

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {η : Section E2 twoSpheres}

lemma g4_chi_symm_ne_pt2 {w : ℂ} (hw : w ≠ 0) : nodeU_chart.symm w ≠ pt 2 := fun h => by
  have e := nodeSa_chi_chi_symm w
  rw [h, holChart_neg_pt2] at e
  exact hw e.symm

/-- The Möbius map `m_c` sends `y ≠ -e₂` to a point `≠ e₂`. -/
lemma g4_inv_ne_pt2 (a : ℂ) {y : S2} (hy : y ≠ -pt 2) :
    g3Inv (nodeSa_c_ne_zero a) y ≠ pt 2 := by
  by_cases h0 : nodeU_chart y = 0
  · rw [(nodeSa_chi_eq_zero_iff hy).1 h0, g3Inv_pt2]
    exact fun h => pt_ne_neg 2 h.symm
  · rw [g3Inv_of _ hy h0]
    exact g4_chi_symm_ne_pt2 (div_ne_zero (nodeSa_c_ne_zero a) h0)

include hβ in
/-- **`g = H ∘ χ⁻¹` is `C^∞` on `0 < |w| < e^{-2π}`** under `P1NGlRegO`. -/
theorem g4_contDiffAt_g (hη : P1NGlRegO η) (a : ℂ) {w : ℂ} (hw0 : w ≠ 0)
    (hw : ‖w‖ < Real.exp (-2 * Real.pi)) :
    ContDiffAt ℝ ∞ (fun u => nodeSec_G β a (fun x => φp (p1NPre p1NLoc η x))
      (nodeU_chart.symm u)) w := by
  have hw2 : ‖w‖ < 1 / 2 := hw.trans ntg4_exp_lt_half
  set c := nodeSa_c a
  set b : ℂ → ℝ := nodeSec_b β (glLength a)
  have hev : (fun u => nodeSec_G β a (fun x => φp (p1NPre p1NLoc η x)) (nodeU_chart.symm u))
      =ᶠ[𝓝 w] fun u => b u • (φp (nodeU_chart.symm u) + p1ncZeta η (nodeU_chart.symm u)) +
        (1 - b u) • η (Sum.inr (nodeU_chart.symm (c / u))) := by
    filter_upwards [isOpen_ne.mem_nhds hw0, (isOpen_lt continuous_norm continuous_const).mem_nhds
      (show w ∈ {u : ℂ | ‖u‖ < 1 / 2} from hw2)] with u hu0 hu
    rw [nodeSec_G_chi, if_neg hu0]
    have h1 : ‖φp (nodeU_chart.symm u)‖ < 1 := by
      rw [g3_norm_phi_symm]; linarith
    rw [g3_phi_pre_inl (nodeSa_chi_symm_ne u) h1, g3_phi_pre_inr]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hb : ContDiffAt ℝ ∞ b w := nodeSec_contDiffAt_b hβ hw0
  have hτ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (nodeU_chart.symm : ℂ → S2) :=
    contMDiff_holChart_symm (-1) (by norm_num)
  have hs : nodeU_chart.symm w ∈ (φp).source := p1ng_mem_source (nodeSa_chi_symm_ne w)
  have hφ : ContDiffAt ℝ ∞ (fun u => φp (nodeU_chart.symm u)) w := by
    have : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (φp : S2 → E2) (nodeU_chart.symm w) :=
      contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hs)
    exact contMDiffAt_iff_contDiffAt.1 (this.comp w (hτ w))
  have hζ : ContDiffAt ℝ ∞ (fun u => p1ncZeta η (nodeU_chart.symm u)) w := hη.zeta w hw0 hw
  have hdiv : ContDiffAt ℝ ∞ (fun u : ℂ => c / u) w := by
    have : ContDiffAt ℝ ∞ (fun u : ℂ => c * u⁻¹) w :=
      contDiffAt_const.mul (contDiffAt_inv ℝ hw0)
    simpa [div_eq_mul_inv] using this
  have hcw : c / w ≠ 0 := div_ne_zero (nodeSa_c_ne_zero a) hw0
  have hg : ContDiffAt ℝ ∞ (fun u => η (Sum.inr (nodeU_chart.symm (c / u)))) w :=
    contMDiffAt_iff_contDiffAt.1 (((hη.ghost _ (g4_chi_symm_ne_pt2 hcw)).comp (c / w)
      (hτ (c / w))).comp w hdiv.contMDiffAt)
  exact (hb.smul (hφ.add hζ)).add ((contDiffAt_const.sub hb).smul hg)

include hβ in
/-- `H = g ∘ χ` is differentiable on `0 < |χ| < e^{-2π}`. -/
theorem g4_mdiff_H (hη : P1NGlRegO η) (a : ℂ) {y : S2} (hy : y ≠ -pt 2)
    (hw0 : nodeU_chart y ≠ 0) (hw : ‖nodeU_chart y‖ < Real.exp (-2 * Real.pi)) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (nodeSec_G β a (fun x => φp (p1NPre p1NLoc η x))) y := by
  have hg := g4_contDiffAt_g hβ hη a hw0 hw
  have hχ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ nodeU_chart y :=
    contMDiffAt_holChart (-1) (by norm_num) ((nodeSa_mem_chi_source_iff y).2 hy)
  have hc := (hg.contMDiffAt.comp y hχ).mdifferentiableAt (by simp)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne : IsOpen {z : S2 | z ≠ -pt 2}).mem_nhds hy] with z hz
  simp only [Function.comp_apply, nodeSa_chi_symm_chi hz]

lemma g4_mdiff_pre_inr (hη : P1NGlRegO η) {y : S2} (hy : y ≠ pt 2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NPre p1NLoc η ∘ Sum.inr) y := by
  have e : p1NPre p1NLoc η ∘ Sum.inr = (φp).symm ∘ fun y => η (Sum.inr y) :=
    funext fun y => p1nc_pre_inr η y
  rw [e]
  exact (((contMDiff_s2_symm (pt 2 : S2)) _).comp y (hη.ghost y hy)).mdifferentiableAt
    (by simp)

include hβ in
/-- **The glued map is differentiable at every point** under `P1NGlRegO`, for `R(a) > 2`. -/
theorem g4_gl_mdifferentiableAt (hη : P1NGlRegO η) {a : ℂ} (hR : 2 < glLength a) (y : S2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NGl β a (p1NPre p1NLoc η)) y := by
  have hpi := Real.pi_pos
  by_cases hy : y = -pt 2
  · exact ((hη.main y (by rw [hy]; exact fun h => pt_ne_neg 2 h.symm)).congr_of_eventuallyEq
      (g3_gl_far_ev hβ a _ (Or.inl hy)))
  by_cases h0 : nodeU_chart y = 0
  · have hr : ‖φp y‖ < 2 * Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) := by
      rw [p1ng_norm_phi hy, h0, norm_zero, mul_zero]; positivity
    have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
        ((p1NPre p1NLoc η ∘ Sum.inr) ∘ g3Inv (nodeSa_c_ne_zero a)) y :=
      (g4_mdiff_pre_inr hη (g4_inv_ne_pt2 a hy)).comp y
        ((g3Inv (nodeSa_c_ne_zero a)).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    exact hd.congr_of_eventuallyEq (g3_gl_ghost_ev hβ a η hy hr)
  by_cases h1 : ‖φp y‖ < 2 * Real.exp (-2 * Real.pi)
  · have hw : ‖nodeU_chart y‖ < Real.exp (-2 * Real.pi) := by rw [g3_norm_chi hy]; linarith
    have h1' : ‖φp y‖ < 1 := by linarith [ntg4_exp_lt_half]
    have hd := ((contMDiff_s2_symm (pt 2 : S2)) _).mdifferentiableAt (by simp) |>.comp y
      (g4_mdiff_H hβ hη a hy h0 hw)
    exact hd.congr_of_eventuallyEq (g3_gl_mid_ev a η hy h1')
  · have hfar : 2 * Real.exp (-Real.pi * glLength a) < ‖φp y‖ := by
      have : Real.exp (-Real.pi * glLength a) < Real.exp (-2 * Real.pi) :=
        Real.exp_lt_exp.2 (by nlinarith)
      linarith [not_lt.1 h1]
    have hy2 : y ≠ pt 2 := fun h => by
      rw [h, p1ng_phi_pt2, norm_zero] at hfar
      linarith [Real.exp_pos (-Real.pi * glLength a)]
    exact ((hη.main y hy2).congr_of_eventuallyEq (g3_gl_far_ev hβ a _ (Or.inr hfar)))

lemma g4_exp_lt (x : ℝ) (hx : 1 < x) :
    Real.exp (-2 * Real.pi * (x + 1)) < Real.exp (-2 * Real.pi) :=
  Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])

include hβ in
/-- **The glued map is holomorphic on the neck where its reading is** (under `P1NGlRegO`). -/
theorem g4_dbar_neck_iff (hη : P1NGlRegO η) (a : ℂ) {x : ℝ × ℝ} (hx : 1 < x.1) :
    sphere3.dbar jStd (p1NGl β a (p1NPre p1NLoc η))
        (nodeU_chart.symm (expPolar (x.1 + 1, x.2))) = 0 ↔
      fderiv ℝ (g3F β a η) x (1, 0) + p1ncJ0 (fderiv ℝ (g3F β a η) x (0, 1)) = 0 := by
  set w := expPolar (x.1 + 1, x.2)
  have hw0 : w ≠ 0 := expPolar_ne_zero _
  have hwn : ‖w‖ < Real.exp (-2 * Real.pi) := by rw [norm_expPolar]; exact g4_exp_lt x.1 hx
  have hy : nodeU_chart.symm w ≠ -pt 2 := nodeSa_chi_symm_ne w
  have h1 : ‖φp (nodeU_chart.symm w)‖ < 1 := by
    rw [g3_norm_phi_symm]; linarith [ntg4_exp_lt_half]
  have hH := g4_mdiff_H hβ hη a hy (by rwa [nodeSa_chi_chi_symm])
    (by rwa [nodeSa_chi_chi_symm])
  have hg := g4_contDiffAt_g hβ hη a hw0 hwn
  rw [g3_dbar_mid_iff a η hy h1 hH, g3_holo_chart_iff hH]
  exact (g3_cyl_iff (g := fun u => g3H β a η (nodeU_chart.symm u)) p1ncJ0_sq
    (hg.differentiableAt (by simp))).symm

include hβ in
/-- **The glued map is holomorphic when its pieces are** (under `P1NGlRegO`, `R ≥ 6`). -/
theorem g4_dbar_gl_of_pieces (hη : P1NGlRegO η) {a : ℂ} (hR : 6 ≤ glLength a)
    (hi : ∀ y : S2, (y = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp y‖) →
      twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inl y) = 0)
    (hii : ∀ y : S2, (y = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp y‖) →
      twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inr y) = 0)
    (hiii : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 1 (glLength a - 1) → x.2 ∈ Ioo (0 : ℝ) 1 →
      fderiv ℝ (g3F β a η) x (1, 0) + p1ncJ0 (fderiv ℝ (g3F β a η) x (0, 1)) = 0) :
    sphere3.dbar jStd (p1NGl β a (p1NPre p1NLoc η)) = 0 := by
  set R := glLength a with hRdef
  have hpi := Real.pi_pos
  set m := g3Inv (nodeSa_c_ne_zero a)
  refine funext fun y : S2 => ?_
  change sphere3.dbar jStd (p1NGl β a (p1NPre p1NLoc η)) y = (0 : E2 →L[ℝ] E2)
  by_cases hA : y = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp y‖
  · have hfar : y = -pt 2 ∨ 2 * Real.exp (-Real.pi * R) < ‖φp y‖ := by
      refine hA.imp id fun h => lt_of_le_of_lt ?_ h
      have : Real.exp (-Real.pi * R) ≤ Real.exp (-6 * Real.pi) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith
    rw [g3_dbar_congr (g3_gl_far_ev hβ a _ hfar)]
    exact (p1nc_dbar_inl (p1NPre p1NLoc η) y).symm.trans (hi y hA)
  obtain ⟨hy, hA'⟩ := not_or.1 hA
  have hA'' := not_lt.1 hA'
  by_cases hB : ‖φp y‖ < 2 * Real.exp (-2 * Real.pi * (R - 1))
  · have hr : ‖φp y‖ < 2 * Real.exp (-2 * Real.pi * (R / 2 + 2)) := by
      have : Real.exp (-2 * Real.pi * (R - 1)) ≤ Real.exp (-2 * Real.pi * (R / 2 + 2)) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith
    have e := nb_dbar_comp_holo m (g3Inv_holo _) (u := p1NPre p1NLoc η ∘ Sum.inr)
      (w := (p1NPre p1NLoc η ∘ Sum.inr) ∘ m) rfl (y := y)
      (g4_mdiff_pre_inr hη (g4_inv_ne_pt2 a hy))
    rw [g3_dbar_congr (g3_gl_ghost_ev hβ a η hy hr), e]
    have hz : sphere3.dbar jStd (p1NPre p1NLoc η ∘ Sum.inr) (m y) = 0 := by
      refine (p1nc_dbar_inr (p1NPre p1NLoc η) (m y)).symm.trans (hii _ ?_)
      by_cases h0 : nodeU_chart y = 0
      · left
        rw [(nodeSa_chi_eq_zero_iff hy).1 h0]
        exact g3Inv_pt2 _
      · right
        rw [g3Inv_of _ hy h0, g3_norm_phi_symm, norm_div, nodeSa_norm_c, g3_norm_chi hy]
        have hpos : 0 < ‖φp y‖ := by
          rw [p1ng_norm_phi hy]; have := norm_pos_iff.2 h0; linarith
        rw [mul_div_assoc', lt_div_iff₀ (by linarith)]
        have e2 : Real.exp (-2 * Real.pi * (R + 2)) =
            Real.exp (-6 * Real.pi) * Real.exp (-2 * Real.pi * (R - 1)) := by
          rw [← Real.exp_add]; ring_nf
        rw [e2]
        have := Real.exp_pos (-6 * Real.pi)
        nlinarith
    exact (congrArg (fun T : E2 →L[ℝ] E2 => T.comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) m y)) hz).trans
      (ContinuousLinearMap.zero_comp _)
  have hB' := not_lt.1 hB
  have h0 : nodeU_chart y ≠ 0 := by
    intro h
    rw [p1ng_norm_phi hy, h, norm_zero, mul_zero] at hB'
    have := Real.exp_pos (-2 * Real.pi * (R - 1))
    linarith
  obtain ⟨p, hp, hp1⟩ := exists_expPolar_eq h0
  have hn := norm_expPolar p
  rw [hp, g3_norm_chi hy] at hn
  have hp3 : 3 ≤ p.1 := by
    by_contra hc
    have : Real.exp (-6 * Real.pi) < Real.exp (-2 * Real.pi * p.1) :=
      Real.exp_lt_exp.2 (by nlinarith)
    linarith
  have hpR : p.1 ≤ R - 1 := by
    by_contra hc
    have : Real.exp (-2 * Real.pi * p.1) < Real.exp (-2 * Real.pi * (R - 1)) :=
      Real.exp_lt_exp.2 (by nlinarith)
    linarith
  set n : ℤ := ⌊p.2⌋
  set t : ℝ := p.2 - n
  have ht0 : 0 ≤ t := sub_nonneg.2 (Int.floor_le p.2)
  have ht1 : t < 1 := by have := Int.lt_floor_add_one p.2; simp only [t]; linarith
  set x : ℝ × ℝ := (p.1 - 1, t)
  have hx1 : 1 < x.1 := by simp only [x]; linarith
  have hwx : expPolar (x.1 + 1, x.2) = nodeU_chart y := by
    rw [← hp]
    have := expPolar_add_int p.1 t n
    simp only [x, sub_add_cancel, t] at this ⊢
    rw [this]
  have hyx : y = nodeU_chart.symm (expPolar (x.1 + 1, x.2)) := by
    rw [hwx, nodeSa_chi_symm_chi hy]
  rw [hyx, g4_dbar_neck_iff hβ hη a hx1]
  rcases ht0.lt_or_eq with ht | ht
  · exact hiii x ⟨hx1, by simp only [x]; linarith⟩ ⟨ht, ht1⟩
  · have hxeq : x = (p.1 - 1, 0) := by simp only [x, ← ht]
    rw [hxeq]
    have hw0 : expPolar (p.1 - 1 + 1, 0) ≠ 0 := expPolar_ne_zero _
    have hwn : ‖expPolar (p.1 - 1 + 1, 0)‖ < Real.exp (-2 * Real.pi) := by
      rw [norm_expPolar]; exact g4_exp_lt _ (by linarith)
    have hg := g4_contDiffAt_g hβ hη a hw0 hwn
    refine (g3_cyl_iff (g := fun u => g3H β a η (nodeU_chart.symm u)) (x := (p.1 - 1, 0))
      p1ncJ0_sq (hg.differentiableAt (by simp))).2 ?_
    refine g3_holo_of_near hg fun t' ht' v => ?_
    have hwn' : ‖expPolar (p.1 - 1 + 1, t')‖ < Real.exp (-2 * Real.pi) := by
      rw [norm_expPolar]; exact g4_exp_lt _ (by linarith)
    have hg' := g4_contDiffAt_g hβ hη a (expPolar_ne_zero _) hwn'
    exact (g3_cyl_iff (g := fun u => g3H β a η (nodeU_chart.symm u)) (x := (p.1 - 1, t'))
      p1ncJ0_sq (hg'.differentiableAt (by simp))).1
      (hiii (p.1 - 1, t') ⟨by simp only; linarith, by simp only; linarith⟩ ht') v

include hβ in
/-- **The pieces of a holomorphic glued map are holomorphic** (under `P1NGlRegO`). -/
theorem g4_pieces_of_dbar_gl (hη : P1NGlRegO η) {a : ℂ}
    (h0 : sphere3.dbar jStd (p1NGl β a (p1NPre p1NLoc η)) = 0) :
    (∀ y : S2, (y = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp y‖) →
      twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inl y) = 0) ∧
    (∀ y : S2, (y = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp y‖) →
      twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inr y) = 0) ∧
    (∀ x : ℝ × ℝ, x.1 ∈ Ioo 1 (glLength a - 1) →
      fderiv ℝ (g3F β a η) x (1, 0) + p1ncJ0 (fderiv ℝ (g3F β a η) x (0, 1)) = 0) := by
  set R := glLength a with hRdef
  have hpi := Real.pi_pos
  set m := g3Inv (nodeSa_c_ne_zero a)
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun x hx => (g4_dbar_neck_iff hβ hη a hx.1).1
    (congrFun h0 _)⟩
  · exact (p1nc_dbar_inl _ y).trans
      ((g3_dbar_congr (g3_gl_far_ev hβ a _ hy)).symm.trans (congrFun h0 y))
  · have key : m.symm y ≠ -pt 2 ∧
        ‖φp (m.symm y)‖ < 2 * Real.exp (-2 * Real.pi * (R / 2 + 2)) := by
      by_cases hyn : y = -pt 2
      · have e : m.symm y = pt 2 := by
          rw [hyn, ← g3Inv_pt2 (nodeSa_c_ne_zero a)]; exact m.symm_apply_apply _
        rw [e, p1ng_phi_pt2, norm_zero]
        exact ⟨pt_ne_neg 2, by positivity⟩
      · have hy' : 2 * Real.exp (-Real.pi * R) < ‖φp y‖ := hy.resolve_left hyn
        have hχ : Real.exp (-Real.pi * R) < ‖nodeU_chart y‖ := by
          rw [g3_norm_chi hyn]; linarith
        have h0 : nodeU_chart y ≠ 0 := by
          intro h; rw [h, norm_zero] at hχ; linarith [Real.exp_pos (-Real.pi * R)]
        set z := nodeU_chart.symm (nodeSa_c a / nodeU_chart y)
        have hz : z ≠ -pt 2 := nodeSa_chi_symm_ne _
        have hcz : nodeU_chart z = nodeSa_c a / nodeU_chart y := nodeSa_chi_chi_symm _
        have hz0 : nodeU_chart z ≠ 0 := by
          rw [hcz]; exact div_ne_zero (nodeSa_c_ne_zero a) h0
        have hmz : m z = y := by
          rw [g3Inv_of _ hz hz0, hcz, div_div_cancel₀ (nodeSa_c_ne_zero a),
            nodeSa_chi_symm_chi hyn]
        have e : m.symm y = z := by rw [← hmz]; exact m.symm_apply_apply _
        rw [e]
        refine ⟨hz, ?_⟩
        rw [p1ng_norm_phi hz, hcz, norm_div, nodeSa_norm_c]
        have hpos := Real.exp_pos (-Real.pi * R)
        have e2 : Real.exp (-2 * Real.pi * (R + 2)) =
            Real.exp (-2 * Real.pi * (R / 2 + 2)) * Real.exp (-Real.pi * R) := by
          rw [← Real.exp_add]; ring_nf
        have hq : 0 < ‖nodeU_chart y‖ := by linarith
        rw [e2, mul_div_assoc]
        have := Real.exp_pos (-2 * Real.pi * (R / 2 + 2))
        have h3 : Real.exp (-Real.pi * R) / ‖nodeU_chart y‖ < 1 := (div_lt_one hq).2 hχ
        nlinarith
    set y₀ := m.symm y
    have hmy : m y₀ = y := m.apply_symm_apply y
    have hz := congrFun h0 y₀
    have e := nb_dbar_comp_holo m (g3Inv_holo _) (u := p1NPre p1NLoc η ∘ Sum.inr)
      (w := (p1NPre p1NLoc η ∘ Sum.inr) ∘ m) rfl (y := y₀)
      (g4_mdiff_pre_inr hη (g4_inv_ne_pt2 a key.1))
    rw [g3_dbar_congr (g3_gl_ghost_ev hβ a η key.1 key.2), e, hmy] at hz
    refine (p1nc_dbar_inr _ y).trans ?_
    ext1 v
    obtain ⟨u, hu⟩ := g3_mfderiv_surj m y v
    have := congrArg (fun T : E2 →L[ℝ] E2 => T u) hz
    rw [← hu]
    exact this

end Glued

/-! ## 2. `NTGlHolMid` under `P1NGlRegO` -/

variable (C : NTChart sphTree2 ntCentre2)

/-- The reading `F` of `H` in the neck is `C^∞` on `s > 1` (under `P1NGlRegO`). -/
lemma g4_contDiffAt_F {η : Section E2 twoSpheres} (hη : P1NGlRegO η) (a : ℂ) {y : ℝ × ℝ}
    (hy : 1 < y.1) : ContDiffAt ℝ ∞ (g3F Neck.stdCutoff a η) y := by
  have hg := g4_contDiffAt_g isCutoff_stdCutoff hη a (expPolar_ne_zero (y.1 + 1, y.2))
    (by rw [norm_expPolar]; exact g4_exp_lt y.1 hy)
  have hT : ContDiff ℝ ∞ (fun y : ℝ × ℝ => expPolar (y.1 + 1, y.2)) :=
    contDiff_expPolar.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  exact hg.comp y hT.contDiffAt

variable {C} in
/-- **`NTGlHolMid` is the Cauchy–Riemann equation of the reading of `H`** (under
`P1NGlRegO`). -/
theorem g4_glHolMid_iff (hs0 : ∀ o, C.A.s0 o = 1)
    {p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0}
    (ha0 : p.1 p1nbJ ≠ 0) (ha : ‖p.1 p1nbJ‖ < 1 / 2) (hR : 2 < glLength (p.1 p1nbJ))
    (hη : P1NGlRegO (ntKEta C p.2)) :
    NTGlHolMid C (fun _ => ntcE C) p 1 ↔ ∀ y : ℝ × ℝ, y.1 ∈ Ioo 1 (glLength (p.1 p1nbJ) - 1) →
      y.2 ∈ Ioo (0 : ℝ) 1 →
        fderiv ℝ (g3F Neck.stdCutoff (p.1 p1nbJ) (ntKEta C p.2)) y (1, 0) +
          p1ncJ0 (fderiv ℝ (g3F Neck.stdCutoff (p.1 p1nbJ) (ntKEta C p.2)) y (0, 1)) = 0 := by
  have hs : ∀ j, (1 : ℝ) < glLength (p.1 j) - 1 := fun j => by rw [p1nb_fin_eq j]; linarith
  have hF : ∀ j l, ContDiffOn ℝ ∞ (ntcGlRd C (glLength (p.1 j)) (glTwist (p.1 j))
      (ntNodeX C.A j) (ntNodeY C.A j) (ntcZeta C j p.2) l)
        {x | x.1 ∈ Ioo 1 (glLength (p.1 j) - 1)} := by
    intro j l
    rw [p1nb_fin_eq j]
    intro y hy
    have h := ((contDiff_const (c := crd l (ntcZeta C p1nbJ p.2 (Sum.inl (pt 2))))).contDiffAt
      |> ((crdL l).contDiff.contDiffAt.comp y (g4_contDiffAt_F hη (p.1 p1nbJ) hy.1)).sub)
    exact (h.congr_of_eventuallyEq (g3t_glRd_ev hs0 ha0 ha l hy)).contDiffWithinAt
  rw [ntc_glHolMid_iff_cr C hs hF, ← p1ncs_J0]
  have hcr : ∀ y : ℝ × ℝ, y.1 ∈ Ioo 1 (glLength (p.1 p1nbJ) - 1) → ∀ k,
      Ds (ntcGlRd C (glLength (p.1 p1nbJ)) (glTwist (p.1 p1nbJ)) (ntNodeX C.A p1nbJ)
          (ntNodeY C.A p1nbJ) (ntcZeta C p1nbJ p.2) k) y +
        ∑ l, Jm p1ncJ0 k l * Dt (ntcGlRd C (glLength (p.1 p1nbJ)) (glTwist (p.1 p1nbJ))
          (ntNodeX C.A p1nbJ) (ntNodeY C.A p1nbJ) (ntcZeta C p1nbJ p.2) l) y =
      crd k (fderiv ℝ (g3F Neck.stdCutoff (p.1 p1nbJ) (ntKEta C p.2)) y (1, 0) +
          p1ncJ0 (fderiv ℝ (g3F Neck.stdCutoff (p.1 p1nbJ) (ntKEta C p.2)) y (0, 1))) :=
    fun y hy k => g3t_cr_crd p1ncJ0
      ((g4_contDiffAt_F hη (p.1 p1nbJ) hy.1).differentiableAt (by simp))
      (fun l => g3t_glRd_ev hs0 ha0 ha l hy) k
  constructor
  · intro h y h1 h2
    refine (g3t_eq_zero_iff_crd _).2 fun k => ?_
    rw [← hcr y h1 k]
    exact h p1nbJ k y h1 h2
  · intro h j k y h1 h2
    rw [p1nb_fin_eq j] at h1 ⊢
    rw [hcr y h1 k]
    exact (g3t_eq_zero_iff_crd _).1 (h y h1 h2) k

/-! ## 3. The zeros of the filled section -/

variable (hcap : NTNodeDiscs ntCentre2)

/-- **The zeros of the filled section over `a ≠ 0` are the holomorphic glued maps, under the
off-node regularity `P1NGlRegO`**: as `nt_fillG_zero_iff_glued_sphTree2`, with `P1NGlRegO η_x`
in place of `P1NGlReg η_x`. -/
theorem nt_fillG_zero_iff_glued_sphTree2_reg (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1)
    (hb : NTCapBall C (ntPtdRad C hcap)) :
    ∃ R₀ : ℝ, ∀ p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0,
      p ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap} →
      ‖p.1‖ < ntSpA1 C → ntProj C isCutoff_stdCutoff p.1 p.2 = p.2 →
      ∀ (ha0 : p.1 p1nbJ ≠ 0) (ha : ‖p.1 p1nbJ‖ < 1 / 2), R₀ < glLength (p.1 p1nbJ) →
      NTZeroHyp C hcap p.2 → P1NGlRegO (ntKEta C p.2) → ∀ (s : Fin 3) (c : p1Conf3),
      ((p1NDomSa s (p.1 p1nbJ) ha0 ha).dbar jStd
          (p1NMapSa p1NLoc c Neck.stdCutoff (p.1 p1nbJ) (ntKEta C p.2)) = 0 ↔
        ntFillG C hcap (fun _ => ntcE C) p = 0) := by
  obtain ⟨δ, hδ, hdisc⟩ := g3t_disc_bound C
  refine ⟨max 8 (-Real.log (δ / 2) / Real.pi), ?_⟩
  intro p hp hpa hO ha0 ha hR H hη s c
  set a := p.1 p1nbJ with hadef
  set R := glLength a with hRdef
  set η := ntKEta C p.2
  have hpi := Real.pi_pos
  have hR8 : 8 < R := lt_of_le_of_lt (le_max_left _ _) hR
  have hRδ : 2 * Real.exp (-Real.pi * R) < δ := by
    have h1 : -Real.log (δ / 2) / Real.pi < R := lt_of_le_of_lt (le_max_right _ _) hR
    have h2 : -Real.pi * R < Real.log (δ / 2) := by
      rw [div_lt_iff₀ hpi] at h1; linarith
    have h3 := Real.exp_lt_exp.2 h2
    rw [Real.exp_log (by positivity)] at h3
    linarith
  have haj : ∀ j, p.1 j ≠ 0 := fun j => by rw [p1nb_fin_eq j]; exact ha0
  have hRj : ∀ j, (1 : ℝ) + 1 < glLength (p.1 j) / 2 := fun j => by
    rw [p1nb_fin_eq j]; linarith
  have hσ1 : ∀ o, C.A.s0 o + 1 ≤ 3 := fun o => by rw [hs0]; norm_num
  have hσ2 : ∀ j j', (3 : ℝ) + 2 < glLength (p.1 j) / 2 + C.A.s0 j' := fun j j' => by
    rw [p1nb_fin_eq j, hs0]; linarith
  have hDe := ntDeNear_ntcE C (ntCentreUp_two C) 1
  have hexp : ntExp ntCentre2 C.L η = p1NPre p1NLoc η :=
    (ntbg_exp_two C η).trans (by rw [hL])
  have hMid := g4_glHolMid_iff hs0 ha0 ha (by linarith) hη
  have h6 : Real.exp (-Real.pi * R) < Real.exp (-2 * Real.pi * 3) :=
    Real.exp_lt_exp.2 (by nlinarith)
  rw [p1NMapSa_dbar_zero_iff_gl ha0 ha p1NLoc s c _ η
    (g4_gl_mdifferentiableAt isCutoff_stdCutoff hη (by linarith))]
  constructor
  · intro h0
    obtain ⟨hi, hii, hiii⟩ := g4_pieces_of_dbar_gl isCutoff_stdCutoff hη h0
    refine nt_fillG_eq_zero_of_dbar hb _ hp hpa hO haj H le_rfl hRj hσ1 hσ2 hDe ?_ ?_
      (hMid.2 fun y h1 _ => hiii y h1)
    · intro i q hq
      rw [hexp]
      have hd := hdisc i q (show q ∈ closedDisc from hq.le)
      generalize sphTree2.X.discPt (C.A.center i) (C.A.ε i) q = y at hd ⊢
      rcases y with z | z
      · exact hi z (g3t_far_of_dist hd hRδ)
      · exact hii z (g3t_far_of_dist hd hRδ)
    · intro o q hq1 hq3
      rw [hexp]
      rw [hs0] at hq1
      have hb' : 2 * Real.exp (-Real.pi * R) < ‖φp (nodeU_chart.symm (expPolar q))‖ := by
        rw [g3t_norm_phi_polar]
        have : Real.exp (-2 * Real.pi * 3) ≤ Real.exp (-2 * Real.pi * q.1) :=
          Real.exp_le_exp.2 (by nlinarith)
        linarith
      rcases twoSpheres_nodal_cases (g3t_node_nodal C o) with ho | ho
      · rw [g3t_polar_inl C ho]; exact hi _ (Or.inr hb')
      · rw [g3t_polar_inr C ho]; exact hii _ (Or.inr hb')
  · intro h0
    obtain ⟨hd, hn, hM⟩ := nt_fillG_zero_dbar hb _ hp hpa hO haj H le_rfl hRj hσ1 hσ2 hDe h0
    rw [hexp] at hd hn
    have key : ∀ y : sphTree2.X.S, ∀ z : S2, (y = Sum.inl z ∨ y = Sum.inr z) →
        (z = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp z‖) →
        sphTree2.X.dbar jStd (p1NPre p1NLoc η) y = 0 := by
      intro y z hyz hz
      rcases C.A.cover y with ⟨i, q, hq, hy⟩ | ⟨o, hy | ⟨q, hq, hy⟩⟩
      · rw [hy]; exact hd i q hq
      · exfalso
        have hz' : z = pt 2 := by
          rcases twoSpheres_nodal_cases (g3t_node_nodal C o) with ho | ho <;>
            rw [ho] at hy <;> rcases hyz with rfl | rfl <;> first
              | exact Sum.inl.inj hy | exact Sum.inr.inj hy | exact absurd hy Sum.inl_ne_inr
              | exact absurd hy Sum.inr_ne_inl
        rw [hz', p1ng_phi_pt2, norm_zero] at hz
        rcases hz with h | h
        · exact pt_ne_neg 2 h
        · have := Real.exp_pos (-6 * Real.pi); linarith
      · rw [hs0] at hq
        have hzq : z = nodeU_chart.symm (expPolar q) := by
          rcases twoSpheres_nodal_cases (g3t_node_nodal C o) with ho | ho
          · rw [g3t_polar_inl C ho] at hy
            rcases hyz with rfl | rfl
            · exact Sum.inl.inj hy
            · exact absurd hy Sum.inr_ne_inl
          · rw [g3t_polar_inr C ho] at hy
            rcases hyz with rfl | rfl
            · exact absurd hy Sum.inl_ne_inr
            · exact Sum.inr.inj hy
        have hq3 : q.1 < 3 := by
          rcases hz with h | h
          · exact absurd (hzq ▸ h) (nodeSa_chi_symm_ne _)
          · rw [hzq, g3t_norm_phi_polar] at h
            by_contra hc
            have : Real.exp (-2 * Real.pi * q.1) ≤ Real.exp (-6 * Real.pi) :=
              Real.exp_le_exp.2 (by nlinarith)
            linarith
        rw [hy]
        exact hn o q (by rw [hs0]; linarith) hq3
    refine g4_dbar_gl_of_pieces isCutoff_stdCutoff hη (by linarith) (fun z hz => ?_)
      (fun z hz => ?_) (hMid.1 hM)
    · exact key (Sum.inl z) z (Or.inl rfl) hz
    · exact key (Sum.inr z) z (Or.inr rfl) hz

/-- **The zeros of the filled section at the smooth points**: on a chart on `sphTree2` with
local addition `p1NLoc` and necks `s₀ = 1`, under `NTCapBall`, there are `R₀` and `r₀ > 0`
such that for `(a, x)` in `O` with `x` a smooth point of `E_c`, `‖x‖ < r₀`, `a ≠ 0`,
`‖a‖ < 1/2`, `R(a) > R₀` and `NTZeroHyp`: `f′(a, x) = 0` (with `eⱼ = ntcE C`) iff
`∂̄_{jStd}(p1NMapSa p1NLoc c β a η_x) = 0` on `S_a`.  No regularity of `η_x` is assumed. -/
theorem nt_fillG_zero_iff_glued_sphTree2_smooth (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1)
    (hb : NTCapBall C (ntPtdRad C hcap)) :
    ∃ R₀ : ℝ, ∃ r₀ > 0, ∀ p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0,
      p ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap} →
      ‖p.1‖ < ntSpA1 C → ntProj C isCutoff_stdCutoff p.1 p.2 = p.2 →
      p.2 ∈ (ntEuSc C).smooth → ‖p.2‖ < r₀ →
      ∀ (ha0 : p.1 p1nbJ ≠ 0) (ha : ‖p.1 p1nbJ‖ < 1 / 2), R₀ < glLength (p.1 p1nbJ) →
      NTZeroHyp C hcap p.2 → ∀ (s : Fin 3) (c : p1Conf3),
      ((p1NDomSa s (p.1 p1nbJ) ha0 ha).dbar jStd
          (p1NMapSa p1NLoc c Neck.stdCutoff (p.1 p1nbJ) (ntKEta C p.2)) = 0 ↔
        ntFillG C hcap (fun _ => ntcE C) p = 0) := by
  obtain ⟨R₀, hR₀⟩ := nt_fillG_zero_iff_glued_sphTree2_reg C hcap hL hs0 hb
  obtain ⟨r₀, hr₀, hreg⟩ := ntg4_exists_p1NGlRegO C hL hs0
  exact ⟨R₀, r₀, hr₀, fun p hp hpa hO hsm hr ha0 ha hR H =>
    hR₀ p hp hpa hO ha0 ha hR H (hreg p.2 hsm hr)⟩

omit hcap in
/-- **The hypotheses of `nt_fillG_zero_iff_glued_sphTree2_smooth` hold together**: on a chart of
`p1nb_exists_chart`, `NTCapBall` holds, and for every `R₀` and `r₀ > 0` there is a point
`(a, 0)` of `O` (`0` a smooth point, `‖0‖ < r₀`) with `a ≠ 0`, `‖a‖ < 1/2`, `R(a) > R₀` and
`NTZeroHyp`. -/
theorem nt_fillG_zero_iff_glued_sphTree2_smooth_sat :
    ∃ (C : NTChart sphTree2 ntCentre2) (hcap : NTNodeDiscs ntCentre2), C.L = p1NLoc ∧
      (∀ o, C.A.s0 o = 1) ∧ NTCapBall C (ntPtdRad C hcap) ∧ ∀ R₀ : ℝ, ∀ r₀ > 0,
        ∃ p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0,
          p ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap} ∧
          ‖p.1‖ < ntSpA1 C ∧ ntProj C isCutoff_stdCutoff p.1 p.2 = p.2 ∧
          p.2 ∈ (ntEuSc C).smooth ∧ ‖p.2‖ < r₀ ∧ p.1 p1nbJ ≠ 0 ∧
          ‖p.1 p1nbJ‖ < 1 / 2 ∧ R₀ < glLength (p.1 p1nbJ) ∧ NTZeroHyp C hcap p.2 := by
  obtain ⟨C, hs0, -, hL, -⟩ := p1nb_exists_chart sphTree2 {0} _ ntSig2
    (fun l l' _ => Subsingleton.elim l l') (fun l => by simp [ntSig2, NTSph.proj_comp])
    (fun l vb => nt_comp_not_mem_ntCap (by rw [nt_pt_coe2 (by decide), abs_zero]; norm_num) vb)
  have hcap : NTNodeDiscs ntCentre2 := ntNodeDiscs_std (T := sphTree2) {0} _
  refine ⟨C, hcap, hL, hs0, ntCapBall_p1NLoc C hL _, fun R₀ r₀ hr₀ => ?_⟩
  obtain ⟨p, hp, hpa, hO, ha, hR, hx⟩ := ntg1_core_point C hcap (max R₀ 10)
  have hR' := hR p1nbJ
  refine ⟨p, hp, hpa, hO, ?_, ?_, ha p1nbJ, g3t_norm_lt_half (ha p1nbJ)
    (lt_of_le_of_lt (le_max_right _ _) hR'), lt_of_le_of_lt (le_max_left _ _) hR', ?_⟩
  · rw [hx]; exact zero_mem _
  · have e : ‖p.2‖ = 0 := by rw [hx]; exact norm_zero
    exact e ▸ hr₀
  · rw [hx]; exact ntZeroHyp_zero C hcap (ntCapBall_p1NLoc C hL _)

end GWMemoir
