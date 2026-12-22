import GWMemoir.P1BunT23

/-!
# The rows of the filled section at the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and
Theorem 2.49 (pp. 79–80), on the two spheres of the node chart.

Let `x` be a point of level `0` with `NTZeroHypO`, `η_x` its section, `a ≠ 0` with `R = R(a)`,
and `f′` the filled section at `(a, x)`.  The section `η_x` is `C¹` off the nodal points
(`P1BvReg`, `p1bv_reg`), so the reading `F` of the glued map in the neck is `C¹` for `s > 1`
(`p1bv_contDiffOn_F`), and the two equations of (4.18) say for `D_k = ½ e_k*(∂_s F + J₀ ∂_t F)`:

* `p1bv_rows_mid`: on `(1, R - 1) × S¹` the row of `f′` at the first neck, shifted to
  start at `s = 0`, is `F₃(β_a) D_k`, and the reflected row at the second neck is `F₄(β_a) D_k`;
* `p1bv_rows_far`: the shifted row at the first neck vanishes for `s ≥ R/2 + 1`, and the
  reflected row at the second one for `s ≤ R/2 - 1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist isCutoff_stdCutoff stdCutoff Van βa)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "NN" => Fin (Module.finrank ℝ E2)

/-! ## 1. The `C¹` regularity off the nodal points -/

/-- `exp_{u₀}(η)` is `C¹` off `e₂` on both spheres (on the second in the chart at `e₂`). -/
structure P1BvReg (η : Section E2 twoSpheres) : Prop where
  main : ∀ y : S2, y ≠ pt 2 →
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun y => p1NPre p1NLoc η (Sum.inl y)) y
  ghost : ∀ y : S2, y ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun y => η (Sum.inr y)) y

lemma P1BvReg.regD {η : Section E2 twoSpheres} (h : P1BvReg η) : P1NGlRegD η where
  main y hy := (h.main y hy).mdifferentiableAt (by simp)
  ghost y hy := (h.ghost y hy).mdifferentiableAt (by simp)

/-- **`P1BvReg η_x` at the points of `NTZeroHypO`.** -/
theorem p1bv_reg (C : NTChart sphTree2 ntCentre2) (hcap : NTNodeDiscs ntCentre2)
    (hL : C.L = p1NLoc) {x : (ntEuSc C) 0} (H : NTZeroHypO C hcap x) : P1BvReg (ntKEta C x) := by
  have e2 : ∀ w, ntExp ntCentre2 C.L (ntKEta C x) w = p1NPre p1NLoc (ntKEta C x) w :=
    fun w => congrFun ((ntbg_exp_two C (ntKEta C x)).trans (by rw [hL])) w
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have h := H.c1 (Sum.inl y) (ntg4_inl_not_nodal hy)
    have h' := (contMDiffAt_inl_iff (M := S2) (M' := NTSph 0)
      (f := fun y => ntExp ntCentre2 C.L (ntKEta C x) y)).1 h
    exact h'.congr_of_eventuallyEq (Eventually.of_forall fun z => (e2 _).symm)
  · have h := H.c1 (Sum.inr y) (p1bz6_inr_not_nodal hy)
    have h' := (contMDiffAt_inr_iff (M := S2) (M' := NTSph 0)
      (f := fun y => ntExp ntCentre2 C.L (ntKEta C x) y)).1 h
    have hW : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1
        (fun z => p1NPre p1NLoc (ntKEta C x) (Sum.inr z)) y :=
      h'.congr_of_eventuallyEq (Eventually.of_forall fun z => (e2 _).symm)
    have hsW := g3_pre_inr_mem (ntKEta C x) y
    have hφ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (extChartAt 𝓘(ℝ, E2) (pt 2 : S2))
        (p1NPre p1NLoc (ntKEta C x) (Sum.inr y)) :=
      contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hsW)
    refine (hφ.comp y hW).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    exact (g3_phi_pre_inr (ntKEta C x) z).symm

variable {η : Section E2 twoSpheres}

/-- `ζ` read in the chart `χ` is `C¹` on `0 < |w| < 1/2`. -/
theorem p1bv_zeta_contDiffAt (hη : P1BvReg η) {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 1 / 2) :
    ContDiffAt ℝ 1 (fun u => p1ncZeta η (nodeU_chart.symm u)) w := by
  have hτ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) 1 (nodeU_chart.symm : ℂ → S2) :=
    (contMDiff_holChart_symm (-1) (by norm_num)).of_le (by simp)
  have hev : (fun u => p1ncZeta η (nodeU_chart.symm u)) =ᶠ[𝓝 w]
      fun u => φp (p1NPre p1NLoc η (Sum.inl (nodeU_chart.symm u))) - φp (nodeU_chart.symm u) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show w ∈ {u : ℂ | ‖u‖ < 1 / 2} from hw)] with u hu
    have h1 : ‖φp (nodeU_chart.symm u)‖ < 1 := by
      rw [g3_norm_phi_symm]; change ‖u‖ < 1 / 2 at hu; linarith
    rw [g3_phi_pre_inl (nodeSa_chi_symm_ne u) h1, add_sub_cancel_left]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hs : nodeU_chart.symm w ∈ (φp).source := p1ng_mem_source (nodeSa_chi_symm_ne w)
  have hφ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) 1 (fun u => φp (nodeU_chart.symm u)) w := by
    have : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (φp : S2 → E2) (nodeU_chart.symm w) :=
      contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hs)
    exact this.comp w (hτ w)
  have hW : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) 1
      (fun u => p1NPre p1NLoc η (Sum.inl (nodeU_chart.symm u))) w :=
    (hη.main _ (g4_chi_symm_ne_pt2 hw0)).comp w (hτ w)
  have hsW : p1NPre p1NLoc η (Sum.inl (nodeU_chart.symm w)) ∈ (φp).source := by
    have h1 : ‖φp (nodeU_chart.symm w)‖ < 1 := by rw [g3_norm_phi_symm]; linarith
    rw [p1nc_main_chart η hs h1]
    exact p1ng_mem_source (p1ng_symm_ne _)
  have hφW : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) 1
      (fun u => φp (p1NPre p1NLoc η (Sum.inl (nodeU_chart.symm u)))) w := by
    have : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (φp : S2 → E2)
        (p1NPre p1NLoc η (Sum.inl (nodeU_chart.symm w))) :=
      contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hsW)
    exact this.comp w hW
  exact (contMDiffAt_iff_contDiffAt.1 hφW).sub (contMDiffAt_iff_contDiffAt.1 hφ)

/-- `g = H ∘ χ⁻¹` is `C¹` on `0 < |w| < 1/2`. -/
theorem p1bv_contDiffAt_g (hη : P1BvReg η) (a : ℂ) {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 1 / 2) :
    ContDiffAt ℝ 1 (fun u => nodeSec_G stdCutoff a (fun x => φp (p1NPre p1NLoc η x))
      (nodeU_chart.symm u)) w := by
  set c := nodeSa_c a
  set b : ℂ → ℝ := nodeSec_b stdCutoff (glLength a)
  have hev : (fun u => nodeSec_G stdCutoff a (fun x => φp (p1NPre p1NLoc η x))
      (nodeU_chart.symm u))
      =ᶠ[𝓝 w] fun u => b u • (φp (nodeU_chart.symm u) + p1ncZeta η (nodeU_chart.symm u)) +
        (1 - b u) • η (Sum.inr (nodeU_chart.symm (c / u))) := by
    filter_upwards [isOpen_ne.mem_nhds hw0, (isOpen_lt continuous_norm continuous_const).mem_nhds
      (show w ∈ {u : ℂ | ‖u‖ < 1 / 2} from hw)] with u hu0 hu
    rw [nodeSec_G_chi, if_neg hu0]
    have h1 : ‖φp (nodeU_chart.symm u)‖ < 1 := by
      rw [g3_norm_phi_symm]; change ‖u‖ < 1 / 2 at hu; linarith
    rw [g3_phi_pre_inl (nodeSa_chi_symm_ne u) h1, g3_phi_pre_inr]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hb : ContDiffAt ℝ 1 b w :=
    (nodeSec_contDiffAt_b isCutoff_stdCutoff hw0).of_le (by simp)
  have hτ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) 1 (nodeU_chart.symm : ℂ → S2) :=
    (contMDiff_holChart_symm (-1) (by norm_num)).of_le (by simp)
  have hs : nodeU_chart.symm w ∈ (φp).source := p1ng_mem_source (nodeSa_chi_symm_ne w)
  have hφ : ContDiffAt ℝ 1 (fun u => φp (nodeU_chart.symm u)) w := by
    have : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (φp : S2 → E2) (nodeU_chart.symm w) :=
      contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hs)
    exact contMDiffAt_iff_contDiffAt.1 (this.comp w (hτ w))
  have hdiv : ContDiffAt ℝ 1 (fun u : ℂ => c / u) w := by
    have : ContDiffAt ℝ 1 (fun u : ℂ => c * u⁻¹) w :=
      contDiffAt_const.mul (contDiffAt_inv ℝ hw0)
    simpa [div_eq_mul_inv] using this
  have hcw : c / w ≠ 0 := div_ne_zero (nodeSa_c_ne_zero a) hw0
  have hg : ContDiffAt ℝ 1 (fun u => η (Sum.inr (nodeU_chart.symm (c / u)))) w :=
    contMDiffAt_iff_contDiffAt.1 (((hη.ghost _ (g4_chi_symm_ne_pt2 hcw)).comp (c / w)
      (hτ (c / w))).comp w hdiv.contMDiffAt)
  exact (hb.smul (hφ.add (p1bv_zeta_contDiffAt hη hw0 hw))).add
    ((contDiffAt_const.sub hb).smul hg)

/-- **The reading of the glued map in the neck is `C¹` for `s > 1`.** -/
theorem p1bv_contDiffAt_F (hη : P1BvReg η) (a : ℂ) {x : ℝ × ℝ} (hx : 1 < x.1) :
    ContDiffAt ℝ 1 (g3F stdCutoff a η) x := by
  have hg := p1bv_contDiffAt_g hη a (expPolar_ne_zero (x.1 + 1, x.2))
    (by rw [norm_expPolar]; exact g3_exp_lt x.1 hx)
  have hT : ContDiff ℝ 1 (fun y : ℝ × ℝ => expPolar (y.1 + 1, y.2)) := by
    have hc : ContDiff ℝ ∞ expPolar := by simpa using contDiff_expPolar_sh 0 0
    exact (hc.of_le (by simp)).comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  exact hg.comp x hT.contDiffAt

/-! ## 2. The rows of the filled section -/

section Rows

variable (C : NTChart sphTree2 ntCentre2) (hcap : NTNodeDiscs ntCentre2)

local notation "vl" => valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)

/-- The neck rows of `Q₂ⱼ w` at the necks of `j` are those of `w`. -/
lemma p1bv_Q₂_neck {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (j : Fin T.k)
    (w : (ntFib C) 0) (k : NN) :
    ((ntRegQ₂ C j 0 w).1).2 (ntNodeX C.A j, k) = (w.1).2 (ntNodeX C.A j, k) ∧
      ((ntRegQ₂ C j 0 w).1).2 (ntNodeY C.A j, k) = (w.1).2 (ntNodeY C.A j, k) := by
  have hd : ∀ (z : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) (o), (ntThDownF C (ntNChi4_for C j) 0 z).2 o =
      if ntNeckOf C j o.1 then z.2 o else 0 := fun z o => by
    change (ntNeckSelF _ C.δ C.h0 C.hmono 0 (p1ncgMul C.δ C.h0 C.hmono
      (contDiff_ntCoefDown (ntNChi4_for C j))
      (tsupport_ntCoefDown (C := C) (χ := ntNChi4 T j)) 0 z)).2 o = _
    rw [ntNeckSelF_snd, p1ncgMul_snd]
  have e : (ntRegQ₂ C j 0 w).1 = ntThDownF C (ntNChi4_for C j) 0 w.1 := by
    rw [ntRegQ₂_coe, ntQ₂B, ntDnFB_zero]
  rw [e]
  exact ⟨(hd w.1 (ntNodeX C.A j, k)).trans (if_pos (ntPtd_neckOf_X C j)),
    (hd w.1 (ntNodeY C.A j, k)).trans (if_pos (ntPtd_neckOf_Y C j))⟩

/-- The shifted row of `w` at the first neck. -/
abbrev p1bvP (w : (ntFib C) 0) (k : NN) : H (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) :=
  ntGP C.δ C.h0 C.hmono (ntNodeX C.A p1nbJ) 0 k w.1

/-- The reflected row of `w` at the second neck, with the sign of `∂_s`. -/
abbrev p1bvN (a : ℂ) (w : (ntFib C) 0) (k : NN) :
    H (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) :=
  ntGN C.δ C.h0 C.hmono (glLength a) (glTwist a) (ntNodeY C.A p1nbJ) 0 k w.1

lemma p1bv_GP_Q₂ (w : (ntFib C) 0) (k : NN) :
    ntGP C.δ C.h0 C.hmono (ntNodeX C.A p1nbJ) 0 k (ntRegQ₂ C p1nbJ 0 w).1 = p1bvP C w k :=
  congrArg (Neck.shH _ 0) (p1bv_Q₂_neck C p1nbJ w k).1

lemma p1bv_GN_Q₂ (a : ℂ) (w : (ntFib C) 0) (k : NN) :
    ntGN C.δ C.h0 C.hmono (glLength a) (glTwist a) (ntNodeY C.A p1nbJ) 0 k
      (ntRegQ₂ C p1nbJ 0 w).1 = p1bvN C a w k :=
  congrArg (fun u => -(Neck.reflH _ _ u)) (p1bv_Q₂_neck C p1nbJ w k).2

variable {C hcap} {p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0}
  (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1) (hb : NTCapBall C (ntPtdRad C hcap))
  (hp : p ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap})
  (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
  (ha0 : p.1 p1nbJ ≠ 0) (H : NTZeroHypO C hcap p.2)

include hpa ha0 in
/-- `R(a) > 8` on the retract. -/
lemma p1bv_len : 8 < glLength (p.1 p1nbJ) := by
  have hR := p1bz_len C ha0 ((norm_le_pi_norm p.1 p1nbJ).trans_lt hpa)
  linarith [ntSpSig_one C]

set_option quotPrecheck false in
local notation "TT" j => (ntFiMod C j).M.T
set_option quotPrecheck false in
local notation "Fl" => ntFillG C hcap (fun _ => ntcE C) p
set_option quotPrecheck false in
local notation "RR" => glLength (p.1 p1nbJ)

include hpa ha0 in
/-- The hat gluing of `K₂ x + D e` vanishes on `(1, R - 1)`, its anti-gluing everywhere. -/
lemma p1bv_K_rows (k : NN) :
    Van (Ioo 1 (RR - 1)) (vl (ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff RR
        (glTwist (p.1 p1nbJ)) (ntNodeX C.A p1nbJ) (ntNodeY C.A p1nbJ) 0 k
        ((ntPtdK₂j C p1nbJ).toScOperator 0 p.2 + (TT p1nbJ) 0 0 (ntcE C)).1)) ∧
      Van univ (vl (ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff RR
        (glTwist (p.1 p1nbJ)) (ntNodeX C.A p1nbJ) (ntNodeY C.A p1nbJ) 0 k
        ((ntPtdK₂j C p1nbJ).toScOperator 0 p.2 + (TT p1nbJ) 0 0 (ntcE C)).1)) := by
  have hR8 := p1bv_len hpa ha0
  have hDe := ntDeNear_ntcE C (ntCentreUp_two C) 1
  refine ntg1_hat_anti_of_near C.δ C.h0 C.hmono _ _ _ _ (by linarith) _ k ?_ ?_
  · rw [ntg1_K_neck C (fun _ => ntcE C)]; exact (hDe p1nbJ k).1
  · rw [ntg1_K_neck C (fun _ => ntcE C)]; exact (hDe p1nbJ k).2

include hb hp hpa hO ha0 in
/-- **The anti-glued equation**: `(β_a - 1) ξ⁺ + β_a τξ⁻ = 0` on the whole line. -/
lemma p1bv_anti (k : NN) :
    ∀ᵐ x ∂cyl, (βa stdCutoff RR x.1 - 1) * vl (p1bvP C Fl k) x +
        βa stdCutoff RR x.1 * vl (p1bvN C (p.1 p1nbJ) Fl k) x = 0 := by
  have hR8 := p1bv_len hpa ha0
  have h1 := ntg1_van_sub (nt_fillG_anti_core_univ C hcap hb (fun _ => ntcE C) p1nbJ hp hpa hO
    ha0 (by linarith) k) (p1bv_K_rows hpa ha0 k).2
  rw [← map_sub, add_sub_cancel_right] at h1
  have h2 := Neck.val_mulHL_add (Neck.m5 isCutoff_stdCutoff RR (2 + 0))
    (Neck.m1 isCutoff_stdCutoff RR (2 + 0))
    (ntGP C.δ C.h0 C.hmono (ntNodeX C.A p1nbJ) 0 k (ntRegQ₂ C p1nbJ 0 Fl).1)
    (ntGN C.δ C.h0 C.hmono RR (glTwist (p.1 p1nbJ)) (ntNodeY C.A p1nbJ) 0 k
      (ntRegQ₂ C p1nbJ 0 Fl).1)
  filter_upwards [h1, h2] with x e1 e2
  rw [← p1bv_GP_Q₂, ← p1bv_GN_Q₂]
  exact e2.symm.trans (e1 (mem_univ _))

/-- `½ e_k*(∂_s F + J₀ ∂_t F)` for the reading `F` of the glued map in the neck. -/
def p1bvDk (a : ℂ) (η : Section E2 twoSpheres) (k : NN) (x : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * crd k (fderiv ℝ (g3F stdCutoff a η) x (1, 0) +
    p1ncJ0 (fderiv ℝ (g3F stdCutoff a η) x (0, 1)))

include hL hs0 hb hp hpa ha0 H in
/-- **The glued equation**: `β_a ξ⁺ + (1 - β_a) τξ⁻ = D_k` on `(1, R - 1) × S¹`. -/
lemma p1bv_hat (ha : ‖p.1 p1nbJ‖ < 1 / 2) (k : NN) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (RR - 1) →
      βa stdCutoff RR x.1 * vl (p1bvP C Fl k) x +
        (1 - βa stdCutoff RR x.1) * vl (p1bvN C (p.1 p1nbJ) Fl k) x =
      p1bvDk (p.1 p1nbJ) (ntKEta C p.2) k x := by
  have hR8 := p1bv_len hpa ha0
  have hη := p1bv_reg C hcap hL H
  have hev : ∀ (y : ℝ × ℝ), y.1 ∈ Ioo 1 (RR - 1) → ∀ l, _ := fun y hy l =>
    g3t_glRd_ev (C := C) (x := p.2) hs0 ha0 ha l hy
  have hF : ∀ l, ContDiffOn ℝ 1 (ntcGlRd C RR (glTwist (p.1 p1nbJ))
      (ntNodeX C.A p1nbJ) (ntNodeY C.A p1nbJ) (ntcZeta C p1nbJ p.2) l)
        {x | x.1 ∈ Ioo 1 (RR - 1)} := by
    intro l y hy
    have h := (((crdL l).contDiff (n := 1)).contDiffAt.comp y (p1bv_contDiffAt_F hη
      (p.1 p1nbJ) hy.1)).sub (contDiff_const
        (c := crd l (ntcZeta C p1nbJ p.2 (Sum.inl (pt 2))))).contDiffAt
    exact (h.congr_of_eventuallyEq (hev y hy l)).contDiffWithinAt
  have h0 := nt_fillG_hat C hcap hb (fun _ => ntcE C) p1nbJ hp ha0 k
  have h1 := (p1bv_K_rows (C := C) hpa ha0 k).1
  have h2 := Neck.val_mulHL_add (Neck.m1 isCutoff_stdCutoff RR (2 + 0))
    (Neck.m2 isCutoff_stdCutoff RR (2 + 0))
    (ntGP C.δ C.h0 C.hmono (ntNodeX C.A p1nbJ) 0 k (ntRegQ₂ C p1nbJ 0 Fl).1)
    (ntGN C.δ C.h0 C.hmono RR (glTwist (p.1 p1nbJ)) (ntNodeY C.A p1nbJ) 0 k
      (ntRegQ₂ C p1nbJ 0 Fl).1)
  have h3 := p1bv_val_glDbar C (jStd.J (pt 2 : S2)) (a := 1) (b := RR - 1) (by linarith) RR
    (glTwist (p.1 p1nbJ)) (ntNodeX C.A p1nbJ) (ntNodeY C.A p1nbJ)
    (ntcE C + ntFiDn C p1nbJ 0 p.2).1 _ hF (fun l => ntcGlRd_periodic C _ _ _ _ _ l)
    (fun l => (ntc_glueW_val C _ _ _ _ l (ntc_isRep_node C p1nbJ p.2)).mono fun x hx _ => hx) k
  set Hq := ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff RR
    (glTwist (p.1 p1nbJ)) (ntNodeX C.A p1nbJ) (ntNodeY C.A p1nbJ) 0 k (ntRegQ₂ C p1nbJ 0 Fl).1
    with hHq
  set Hk := ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff RR (glTwist (p.1 p1nbJ))
    (ntNodeX C.A p1nbJ) (ntNodeY C.A p1nbJ) 0 k
    ((ntPtdK₂j C p1nbJ).toScOperator 0 p.2 + (TT p1nbJ) 0 0 (ntcE C)).1
  set Gl := ntSmGlDbar C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2))
    (ntSmGlGlueW C.δ C.h0 C.hmono isCutoff_stdCutoff RR (glTwist (p.1 p1nbJ))
      (ntNodeX C.A p1nbJ) (ntNodeY C.A p1nbJ) 0) k (ntcE C + ntFiDn C p1nbJ 0 p.2).1
  have h4 : Van (Ioo 1 (RR - 1)) (vl (Hq - (1 / 2 : ℝ) • Gl)) := by
    have e : Hq - (1 / 2 : ℝ) • Gl = (Hq + Hk - (1 / 2 : ℝ) • Gl) - Hk := by abel
    rw [e, map_sub]
    exact ntg1_van_sub h0 h1
  rw [map_sub, map_smul] at h4
  filter_upwards [h2, h3, h4, Lp.coeFn_sub (vl Hq) ((1 / 2 : ℝ) • vl Gl),
    Lp.coeFn_smul (1 / 2 : ℝ) (vl Gl)] with x e2 e3 e4 e5 e6 hx
  have e7 := e4 hx
  rw [e5, Pi.sub_apply, e6, Pi.smul_apply, e3 hx, smul_eq_mul, sub_eq_zero] at e7
  rw [← p1bv_GP_Q₂, ← p1bv_GN_Q₂]
  refine e2.symm.trans (e7.trans ?_)
  change _ = (1 / 2 : ℝ) * crd k _
  rw [← p1ncs_J0]
  refine congrArg (fun r : ℝ => (1 / 2 : ℝ) * r) ?_
  exact g3t_cr_crd p1ncJ0 ((p1bv_contDiffAt_F hη _ hx.1).differentiableAt (by simp))
    (fun l => hev x hx l) k

include hL hs0 hb hp hpa hO ha0 H in
/-- **The rows of `f′` in the middle of the neck**: `ξ⁺ = F₃(β_a) D_k`, `τξ⁻ = F₄(β_a) D_k` on
`(1, R - 1) × S¹`. -/
theorem p1bv_rows_mid (ha : ‖p.1 p1nbJ‖ < 1 / 2) (k : NN) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (RR - 1) →
      vl (p1bvP C Fl k) x =
          Neck.F3 (βa stdCutoff RR x.1) * p1bvDk (p.1 p1nbJ) (ntKEta C p.2) k x ∧
        vl (p1bvN C (p.1 p1nbJ) Fl k) x =
          Neck.F4 (βa stdCutoff RR x.1) * p1bvDk (p.1 p1nbJ) (ntKEta C p.2) k x := by
  filter_upwards [p1bv_anti hb hp hpa hO ha0 k, p1bv_hat hL hs0 hb hp hpa ha0 H ha k]
    with x h1 h2 hx
  have h2 := h2 hx
  set b := βa stdCutoff RR x.1
  have hg := Neck.gam_ne b
  rw [← h2, Neck.F3, Neck.F4]
  constructor
  · field_simp
    linear_combination (b - 1) * h1
  · field_simp
    linear_combination b * h1

include hb hp hpa hO ha0 in
/-- **The rows of `f′` beyond the overlap**: `ξ⁺ = 0` for `s ≥ R/2 + 1`, `τξ⁻ = 0` for
`s ≤ R/2 - 1`. -/
theorem p1bv_rows_far (k : NN) :
    ∀ᵐ x ∂cyl, (RR / 2 + 1 ≤ x.1 → vl (p1bvP C Fl k) x = 0) ∧
      (x.1 ≤ RR / 2 - 1 → vl (p1bvN C (p.1 p1nbJ) Fl k) x = 0) := by
  filter_upwards [p1bv_anti hb hp hpa hO ha0 k] with x h1
  constructor
  · intro hx
    rw [Neck.βa_zero isCutoff_stdCutoff hx] at h1
    linarith
  · intro hx
    rw [Neck.βa_one isCutoff_stdCutoff hx] at h1
    linarith

end Rows

end GWMemoir
