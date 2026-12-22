import GWMemoir.P1BunT24

/-!
# The section of the node chart represents the filled section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.49 (pp. 79–80)
and (4.18) (p. 116).

`F_{a,η} = B (∂̄ G)` (`p1bvF`) is compared with the filled section `f′(a, x)`, `η = η_x`:

* `p1bvF_inl_far`, `p1bvF_inr_far`: off the glued region `F_{a,η}` is the section of the nodal
  chart, `Γ⁻¹ ∂̄(exp_{u₀} η)` (`ntSecF`);
* `p1bv_D_read`: the reading of `½ (d + J₀ d j)(φ ∘ G)` along `∂_s` in the neck is
  `½ (∂_s F + J₀ ∂_t F)`;
* `p1bv_neckRep_X`, `p1bv_neckRep_Y`: the representatives of `F_{a,η}` at the two necks;

`GWMemoir.P1BunT26` compares these with the rows of `f′(a, x)`.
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

variable {a : ℂ} (ha : a ∈ t4kΛ) {η : Section E2 twoSpheres}
  (hU : ∀ z : S2, IsUnit (p1bu1M η z))

/-! ## 1. Off the glued region -/

/-- `b_a = 1` on `‖φ‖ > 2 e^{-πR}` and at `-e₂`. -/
lemma p1bv_b_far {z : S2} (h : z = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp z‖) :
    zyB a z = 1 := by
  by_cases h2 : z = -pt 2
  · rw [h2]; exact t4kG_neg _
  have h' := h.resolve_left h2
  rw [p1ng_norm_phi h2] at h'
  rw [zyB, t4kG_of h2]
  have := Real.exp_pos (-Real.pi * glLength a)
  exact nodeSec_b_eq_one isCutoff_stdCutoff (norm_pos_iff.1 (by linarith)) (by linarith)

lemma p1bv_exp_two (η : Section E2 twoSpheres) : ntExp ntCentre2 p1NLoc η = p1NPre p1NLoc η := by
  funext y
  change p1NLoc.ex ⟨ntCentre2.fold y, η y⟩ = p1NLoc.ex ⟨p1NFold y, η y⟩
  rw [ntCentre2_fold]

/-- The section of the nodal chart on the first sphere. -/
lemma p1bv_secF_inl (η : Section E2 twoSpheres) (z : S2) :
    ntSecF ntCentre2 p1NLoc η (Sum.inl z) =
      (Ring.inverse (p1bu1M η z)).comp (sphere3.dbar jStd (p1bu1W η) z) := by
  have hf : ntCentre2.fold (Sum.inl z) = z := congrFun ntCentre2_fold (Sum.inl z)
  have h1 : twoSpheres.dbar jStd (ntExp ntCentre2 p1NLoc η) (Sum.inl z) =
      sphere3.dbar jStd (p1bu1W η) z := by
    rw [p1bv_exp_two]; exact p1nc_dbar_inl (p1NPre p1NLoc η) z
  change (Ring.inverse (p1NLoc.transport jStd (ntCentre2.fold (Sum.inl z))
    (η (Sum.inl z)))).comp (twoSpheres.dbar jStd (ntExp ntCentre2 p1NLoc η) (Sum.inl z)) = _
  rw [h1, hf]

/-- The section of the nodal chart on the second sphere. -/
lemma p1bv_secF_inr (η : Section E2 twoSpheres) (w : S2) :
    ntSecF ntCentre2 p1NLoc η (Sum.inr w) =
      (Ring.inverse (p1NLoc.transport jStd (pt 2 : S2) (η (Sum.inr w)))).comp
        (sphere3.dbar jStd (fun z => p1NPre p1NLoc η (Sum.inr z)) w) := by
  have hf : ntCentre2.fold (Sum.inr w) = pt 2 := congrFun ntCentre2_fold (Sum.inr w)
  have h1 : twoSpheres.dbar jStd (ntExp ntCentre2 p1NLoc η) (Sum.inr w) =
      sphere3.dbar jStd (fun z => p1NPre p1NLoc η (Sum.inr z)) w := by
    rw [p1bv_exp_two]; exact p1nc_dbar_inr (p1NPre p1NLoc η) w
  change (Ring.inverse (p1NLoc.transport jStd (ntCentre2.fold (Sum.inr w))
    (η (Sum.inr w)))).comp (twoSpheres.dbar jStd (ntExp ntCentre2 p1NLoc η) (Sum.inr w)) = _
  rw [h1, hf]

/-- **On the first sphere off the glued region** `F_{a,η}` is the section of the nodal chart. -/
theorem p1bvF_inl_far {z : S2} (h : z = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp z‖) :
    p1bvF ha η hU (Sum.inl z) = ntSecF ntCentre2 p1NLoc η (Sum.inl z) := by
  rw [p1bv_secF_inl]
  by_cases hc : p1bu1Chi z = 1
  · have hz : 1 / 2 < p1nsHt z := by
      linarith [p1bu1Chi_ht (y := z) (by rw [hc]; exact one_ne_zero)]
    have hev : p1bu1G a η =ᶠ[𝓝 z] p1bu1W η := g3_gl_far_ev isCutoff_stdCutoff a _ h
    have hGz : p1bu1G a η z = p1bu1W η z := hev.self_of_nhds
    rw [p1bvF, (p1bu1TrN ha η hU).B_inl_of_eq hc, p1bv_b_far h, P1Bu1Tr.F3_one, one_smul,
      g3_dbar_congr hev]
    change (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z).comp
      ((tangentCoordChange 𝓘(ℝ, E2) (p1bu1G a η z) (pt 2 : S2) (p1bu1G a η z)).comp
        (sphere3.dbar jStd (p1bu1W η) z)) = _
    rw [hGz, nt_transport_inv (L := p1NLoc) (x := z) (v := η (Sum.inl z))
      (Eventually.of_forall fun v => ⟨p1bu1_source hz.le,
        p1NLoc_chart (p1bu1_source hz.le) (p1ns_cen_eq hz.le) v⟩)]
    rfl
  · exact p1bvF_inl_of_ne ha η hU hc

include ha in
/-- `m_{c(a)} (I_a w) = w`. -/
lemma p1bv_Inv_I (w : S2) : g3Inv (nodeSa_c_ne_zero a) (t4kI a w) = w := by
  have e : ∀ y : S2, g3Inv (nodeSa_c_ne_zero a) y = t4kI a y := fun y => by
    rw [t4kN_apply (t4kI_ok ha), t4kIP, t4kIQ, t4kIR, t4kIT, t4kc_eq ha.1]
    rfl
  rw [e, t4kI_invol ha]

include ha in
/-- `I_a` maps the far part of the second sphere into the disc where `b_a = 0`. -/
lemma p1bv_I_far {w : S2} (hw2 : w ≠ pt 2)
    (h : w = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp w‖) :
    t4kI a w ≠ -pt 2 ∧ ‖φp (t4kI a w)‖ <
      2 * Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) := by
  by_cases h2 : w = -pt 2
  · rw [h2, t4kI_neg ha, p1ng_norm_phi nodeSa_pt2_ne_neg,
      (nodeSa_chi_eq_zero_iff nodeSa_pt2_ne_neg).2 rfl, norm_zero, mul_zero]
    exact ⟨nodeSa_pt2_ne_neg, by positivity⟩
  · have h0 : nodeU_chart w ≠ 0 := fun h0 => hw2 ((nodeSa_chi_eq_zero_iff h2).1 h0)
    have h' := h.resolve_left h2
    rw [p1ng_norm_phi h2] at h'
    rw [t4kI_of ha h2 h0]
    refine ⟨nodeSa_chi_symm_ne _, ?_⟩
    rw [g3_norm_phi_symm, norm_div, nodeSa_norm_c]
    have hp : 0 < ‖nodeU_chart w‖ := norm_pos_iff.2 h0
    have e : Real.exp (-2 * Real.pi * (glLength a + 2)) =
        Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) * Real.exp (-Real.pi * glLength a) := by
      rw [← Real.exp_add]; ring_nf
    have : Real.exp (-2 * Real.pi * (glLength a + 2)) / ‖nodeU_chart w‖ <
        Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) := by
      rw [div_lt_iff₀ hp, e]
      exact mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)
    linarith

/-- **On the second sphere off the glued region** `F_{a,η}` is the section of the nodal
chart. -/
theorem p1bvF_inr_far (hG : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G a η) z)
    {w : S2} (h : w = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp w‖)
    (hη : P1BvReg η) (hw2 : w ≠ pt 2) :
    p1bvF ha η hU (Sum.inr w) = ntSecF ntCentre2 p1NLoc η (Sum.inr w) := by
  obtain ⟨hy2, hyn⟩ := p1bv_I_far ha hw2 h
  set y : S2 := t4kI a w with hy
  have hb : zyB a y = 0 := by
    rw [p1ng_norm_phi hy2] at hyn
    rw [zyB, t4kG_of hy2]
    exact nodeSec_b_eq_zero isCutoff_stdCutoff (by linarith)
  set u : S2 → E2 := (φp : S2 → E2) ∘ p1bu1G a η with hu
  have hη' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z => η (Sum.inr z)) w :=
    (hη.ghost w hw2).mdifferentiableAt (by simp)
  have hIm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w :=
    (t4kI a).contMDiff.mdifferentiableAt (by simp)
  -- `φ ∘ G ∘ I_a = η` on the second sphere near `w`
  have hev : u ∘ t4kI a =ᶠ[𝓝 w] fun z => η (Sum.inr z) := by
    have hg := g3_gl_ghost_ev isCutoff_stdCutoff a η hy2 hyn
    have hc : Tendsto (t4kI a) (𝓝 w) (𝓝 y) := (t4kI a).contMDiff.continuous.continuousAt
    filter_upwards [hc.eventually hg] with z hz
    change φp (p1NGl stdCutoff a (p1NPre p1NLoc η) (t4kI a z)) = _
    rw [hz]
    change φp (p1NPre p1NLoc η (Sum.inr (g3Inv (nodeSa_c_ne_zero a) (t4kI a z)))) = _
    rw [p1bv_Inv_I ha, g3_phi_pre_inr]
  have hGs : p1bu1G a η y ∈ (φp).source := by
    have hg := (g3_gl_ghost_ev isCutoff_stdCutoff a η hy2 hyn).self_of_nhds
    change p1NGl stdCutoff a (p1NPre p1NLoc η) y ∈ _
    rw [hg]
    exact g3_pre_inr_mem _ _
  have hud : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y :=
    (s2_mdifferentiableAt_chart _ _ hGs).comp y (hG y)
  have hd : ∀ v : E2, dForm (X := sphere3) u y (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w v) =
      dForm (X := sphere3) (fun z => η (Sum.inr z)) w v := fun v => by
    have h1 := mfderiv_comp w hud hIm
    have h2 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (u ∘ t4kI a) w =
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z => η (Sum.inr z)) w := hev.mfderiv_eq
    exact (congrArg (fun T : E2 →L[ℝ] E2 => T v) (h2.symm.trans h1)).symm
  have hJ : ∀ v : E2, jStdMap y (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w v) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w (jStdMap w v) := fun v =>
    (congrArg (fun T : E2 →L[ℝ] E2 => T v)
      (zr_t4kN_holo t4kIP t4kIQ t4kIR t4kIT a w)).symm
  -- the section of the nodal chart at `w`
  have hR : ∀ v : E2, ntSecF ntCentre2 p1NLoc η (Sum.inr w) v = (1 / 2 : ℝ) •
      (dForm (X := sphere3) (fun z => η (Sum.inr z)) w v +
        p1ncJ0 (dForm (X := sphere3) (fun z => η (Sum.inr z)) w (jStdMap w v))) := fun v => by
    have hs : (pt 2 : S2) ∈ (φp).source := mem_extChartAt_source _
    have h2 := nt_transport_inv (L := p1NLoc) (x := (pt 2 : S2)) (v := η (Sum.inr w))
      (Eventually.of_forall fun v => ⟨hs, p1NLoc_chart hs (p1ns_cen_eq (y := pt 2)
        (by rw [p1nsHt_eq]; simp [pt]; try norm_num)) v⟩)
    have h3 := nt_dbar_chart (X := sphere3) (h := fun z => p1NPre p1NLoc η (Sum.inr z))
      (F := fun z => η (Sum.inr z)) (x := w)
      (Eventually.of_forall fun z => p1nc_pre_inr η z) hη' v
    rw [p1bv_secF_inr, h2]
    refine Eq.trans ?_ h3
    exact tangentCoordChange_self (I := 𝓘(ℝ, E2)) (mem_extChartAt_source _)
  rw [p1bvF_inr ha η hU hG]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [hR]
  change Neck.F4 (zyB a y) • p1bvD a η y (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w v) = _
  have h4 : Neck.F4 0 = 1 := by simp [Neck.F4]
  rw [hb, h4, one_smul]
  refine (p1bvD_apply η y _).trans ?_
  change (1 / 2 : ℝ) • (dForm (X := sphere3) u y (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w v) +
    p1ncJ0 (dForm (X := sphere3) u y
      (jStdMap y (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w v)))) = _
  rw [hJ, hd, hd]

/-! ## 2. The reading in the neck -/

/-- `∂_t σ = j ∂_s σ`. -/
lemma p1bv_DS_j (q : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS q (0, 1) =
    jStdMap (zyPS q) (zyDS q) := by
  obtain ⟨L, hL, hLI⟩ := hasFDerivAt_expPolar q
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) nodeU_chart.symm (expPolar q) :=
    mdifferentiable_holChart_symm (-1) _ _
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) expPolar q :=
    hL.differentiableAt.mdifferentiableAt
  have hc : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS q = _ := mfderiv_comp q h1 h2
  rw [mfderiv_eq_fderiv, hL.fderiv] at hc
  have hv : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS q : ℝ × ℝ →L[ℝ] E2) v =
      DtauS (-1) (by norm_num) (expPolar q) (L v) := fun v =>
    congrArg (fun T : ℝ × ℝ →L[ℝ] E2 => T v) hc
  refine (hv (0, 1)).trans ?_
  rw [hLI, DtauS_I]
  exact congrArg (jStdMap (zyPS q)) (hv (1, 0)).symm

/-- **`½ (d + J₀ d j)(φ ∘ G)` along `∂_s` at `σ(s + 1, t)`** is `½ (∂_s F + J₀ ∂_t F)`. -/
theorem p1bv_D_read (hη : P1BvReg η) {x : ℝ × ℝ} (hx : 1 < x.1) (k : NN) :
    crd k (p1bvD a η (zyPS (x.1 + 1, x.2)) (zyDS (x.1 + 1, x.2))) = p1bvDk a η k x := by
  set q : ℝ × ℝ := (x.1 + 1, x.2) with hq
  set H : S2 → E2 := g3H stdCutoff a η with hH
  have hy2 : zyPS q ≠ -pt 2 := zyPS_ne_neg q
  have hn : ‖nodeU_chart (zyPS q)‖ < Real.exp (-2 * Real.pi) := by
    rw [zyPS_chi, norm_expPolar]; exact g4_exp_lt x.1 hx
  have h1 : ‖φp (zyPS q)‖ < 1 := by
    rw [p1ng_norm_phi hy2]; linarith [ntg4_exp_lt_half]
  have hHd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) H (zyPS q) :=
    p1bz5_mdiff_H isCutoff_stdCutoff hη.regD a hy2
      (by rw [zyPS_chi]; exact expPolar_ne_zero q) hn
  have hev : (φp : S2 → E2) ∘ p1bu1G a η =ᶠ[𝓝 (zyPS q)] H :=
    (g3_gl_mid_ev a η hy2 h1).mono fun y hy => by
      change φp (p1NGl stdCutoff a (p1NPre p1NLoc η) y) = _
      rw [hy]
      exact p1ng_phi_symm _
  have hT : HasFDerivAt (fun y : ℝ × ℝ => ((y.1 + 1, y.2) : ℝ × ℝ))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x := by
    have hA : HasFDerivAt (fun y : ℝ × ℝ => y + (1, 0)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
      (hasFDerivAt_id x).add_const _
    refine hA.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    exact Prod.ext rfl (add_zero _).symm
  have hd : ∀ v : ℝ × ℝ, fderiv ℝ (g3F stdCutoff a η) x v =
      dForm (X := sphere3) ((φp : S2 → E2) ∘ p1bu1G a η) (zyPS q)
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS q : ℝ × ℝ →L[ℝ] E2) v) := fun v => by
    have e0 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ((φp : S2 → E2) ∘ p1bu1G a η) (zyPS q) =
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) H (zyPS q) := hev.mfderiv_eq
    have h2 := mfderiv_comp q hHd (zy_mdiff_PS q)
    have h3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (H ∘ zyPS) q := hHd.comp q (zy_mdiff_PS q)
    have h4 : HasFDerivAt (H ∘ zyPS) (fderiv ℝ (H ∘ zyPS) q) q :=
      (mdifferentiableAt_iff_differentiableAt.1 h3).hasFDerivAt
    have h5 := HasFDerivAt.comp x (f := fun y : ℝ × ℝ => ((y.1 + 1, y.2) : ℝ × ℝ))
      (g := H ∘ zyPS) h4 hT
    change fderiv ℝ ((H ∘ zyPS) ∘ fun y : ℝ × ℝ => ((y.1 + 1, y.2) : ℝ × ℝ)) x v = _
    rw [h5.fderiv, ContinuousLinearMap.comp_id]
    rw [mfderiv_eq_fderiv] at h2
    refine (congrArg (fun T : ℝ × ℝ →L[ℝ] E2 => T v) h2).trans ?_
    exact (congrArg (fun T : E2 →L[ℝ] E2 =>
      T ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS q : ℝ × ℝ →L[ℝ] E2) v)) e0).symm
  have hj := p1bv_DS_j q
  rw [p1bvD_apply, map_smul, smul_eq_mul]
  change _ = (1 / 2 : ℝ) * crd k _
  rw [hd, hd]
  refine congrArg (fun r => (1 / 2 : ℝ) * crd k r) ?_
  exact congrArg (fun r => dForm (X := sphere3) ((φp : S2 → E2) ∘ p1bu1G a η) (zyPS q)
    (zyDS q) + p1ncJ0 (dForm (X := sphere3) ((φp : S2 → E2) ∘ p1bu1G a η) (zyPS q) r)) hj.symm

/-- `D_k` is `1`-periodic in `t`. -/
lemma p1bv_Dk_per (hη : P1BvReg η) {s : ℝ} (hs : 1 < s) (t : ℝ) (m : ℤ) (k : NN) :
    p1bvDk a η k (s, t + m) = p1bvDk a η k (s, t) := by
  have hc : ∀ x : ℝ × ℝ, 1 < x.1 → HasFDerivAt (g3F stdCutoff a η)
      (fderiv ℝ (g3F stdCutoff a η) x) x := fun x hx =>
    ((p1bv_contDiffAt_F hη a hx).differentiableAt (by simp)).hasFDerivAt
  have hp : ∀ x : ℝ × ℝ, g3F stdCutoff a η (x + (0, (m : ℝ))) = g3F stdCutoff a η x := fun x => by
    have e : expPolar (x.1 + 0 + 1, x.2 + m) = expPolar (x.1 + 1, x.2) := by
      rw [add_zero]
      exact expPolar_add_int _ _ _
    change g3H stdCutoff a η (nodeU_chart.symm (expPolar (x.1 + 0 + 1, x.2 + m))) = _
    rw [e]
  have h1 : HasFDerivAt (g3F stdCutoff a η) (fderiv ℝ (g3F stdCutoff a η) (s, t + m)) (s, t) := by
    have hA : HasFDerivAt (fun y : ℝ × ℝ => y + (0, (m : ℝ)))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (s, t) := (hasFDerivAt_id _).add_const _
    have e0 : ((s, t) : ℝ × ℝ) + (0, (m : ℝ)) = (s, t + m) := Prod.ext (add_zero _) rfl
    have h2 := HasFDerivAt.comp (s, t) (f := fun y : ℝ × ℝ => y + (0, (m : ℝ)))
      (g := g3F stdCutoff a η) (by rw [e0]; exact hc _ hs) hA
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun y => (hp y).symm)
  change (1 / 2 : ℝ) * crd k _ = (1 / 2 : ℝ) * crd k _
  rw [h1.fderiv]

/-! ## 3. The representatives of a form at the two necks -/

variable (C : NTChart sphTree2 ntCentre2)

/-- The representatives at the neck of the first sphere. -/
lemma p1bv_neckRep_inl {o : Fin C.A.nn} (ho : C.A.node o = Sum.inl (pt 2))
    (ξ : Form E2 twoSpheres) (k : NN) (q : ℝ × ℝ) :
    formNeckRep C.ntAtlas o k ξ q = Real.smoothTransition (q.1 - C.A.s0 o) *
      crd k (tangentCoordChange 𝓘(ℝ, E2) (zyPS q) (pt 2 : S2) (zyPS q)
        (ξ (Sum.inl (zyPS q) : S2 ⊕ S2) (zyDS q))) := by
  have hh : C.A.hol o = nodeChart (Sum.inl (pt 2)) := by
    rw [C.hA o, sphTree2_nodeChart _ (g3t_node_nodal C o), ho]; rfl
  change Real.smoothTransition (q.1 - C.A.s0 o) * crd k (tangentCoordChange 𝓘(ℝ, E2)
    (ntCentre2.fold (twoSpheres.polar (C.A.hol o) q)) (ntCentre2.fold (C.A.node o))
    (ntCentre2.fold (twoSpheres.polar (C.A.hol o) q)) (ξ (twoSpheres.polar (C.A.hol o) q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (C.A.hol o)) q (1, 0)))) = _
  rw [hh, ho, zy_polar_inl, ntCentre2_fold, zy_mfderiv_polar_inl]
  rfl

/-- The representatives at the neck of the second sphere. -/
lemma p1bv_neckRep_inr {o : Fin C.A.nn} (ho : C.A.node o = Sum.inr (pt 2))
    (ξ : Form E2 twoSpheres) (k : NN) (q : ℝ × ℝ) :
    formNeckRep C.ntAtlas o k ξ q = Real.smoothTransition (q.1 - C.A.s0 o) *
      crd k (ξ (Sum.inr (zyPS q) : S2 ⊕ S2) (zyDS q)) := by
  have hh : C.A.hol o = nodeChart (Sum.inr (pt 2)) := by
    rw [C.hA o, sphTree2_nodeChart _ (g3t_node_nodal C o), ho]
  change Real.smoothTransition (q.1 - C.A.s0 o) * crd k (tangentCoordChange 𝓘(ℝ, E2)
    (ntCentre2.fold (twoSpheres.polar (C.A.hol o) q)) (ntCentre2.fold (C.A.node o))
    (ntCentre2.fold (twoSpheres.polar (C.A.hol o) q)) (ξ (twoSpheres.polar (C.A.hol o) q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (C.A.hol o)) q (1, 0)))) = _
  rw [hh, ho, zy_polar_inr, ntCentre2_fold, zy_mfderiv_polar_inr]
  exact congrArg (fun r => Real.smoothTransition (q.1 - C.A.s0 o) * crd k r)
    (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := (pt 2 : S2)) (z := (pt 2 : S2))
      (mem_extChartAt_source _))

/-- At `σ(s, t)`, `s ≥ 2`, `χ = 1`. -/
lemma p1bv_chi_PS {q : ℝ × ℝ} (hq : 1 ≤ q.1) : p1bu1Chi (zyPS q) = 1 := by
  by_contra hc
  have h := p1bu1_chi_ge (zyPS_ne_neg q) (p1bu1Chi_ht' hc).le
  rw [zyPS_chi, norm_expPolar] at h
  have h1 : Real.exp (-2 * Real.pi * q.1) ≤ Real.exp (-2 * Real.pi) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  linarith [p1ns_exp_lt]

/-- **`F_{a,η}` at the first neck**, for `s > 2`: `F₃(β_a(s - 1)) D_k(s - 1, t)`. -/
theorem p1bv_neckRep_X (hs0 : ∀ o, C.A.s0 o = 1)
    (hG : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G a η) z) (hη : P1BvReg η)
    {o : Fin C.A.nn} (ho : C.A.node o = Sum.inl (pt 2)) (k : NN) {q : ℝ × ℝ} (hq : 2 < q.1) :
    formNeckRep C.ntAtlas o k (p1bvF ha η hU) q =
      Neck.F3 (βa stdCutoff (glLength a) (q.1 - 1)) * p1bvDk a η k (q.1 - 1, q.2) := by
  have hc := p1bv_chi_PS (q := q) (by linarith)
  have hq' : ((q.1 - 1 + 1, q.2) : ℝ × ℝ) = q := Prod.ext (sub_add_cancel _ _) rfl
  have hz : zyPS q ∈ (φp).source := p1bu1_source (by
    linarith [p1bu1Chi_ht (y := zyPS q) (by rw [hc]; exact one_ne_zero)])
  have hb : zyB a (zyPS q) = βa stdCutoff (glLength a) (q.1 - 1) := by
    rw [← zyB_PS a (q.1 - 1) q.2, hq']
  have hD := p1bv_D_read (a := a) hη (x := (q.1 - 1, q.2)) (by simp; linarith) k
  simp only [hq'] at hD
  refine (p1bv_neckRep_inl C ho _ k q).trans ?_
  rw [hs0, Real.smoothTransition.one_of_one_le (by linarith), one_mul,
    p1bvF_inl_of_chi ha η hU hG hc, hb, ← hD]
  change crd k (tangentCoordChange 𝓘(ℝ, E2) (zyPS q) (pt 2 : S2) (zyPS q)
    (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (zyPS q) (zyPS q)
      (Neck.F3 _ • p1bvD a η (zyPS q) (zyDS q)))) = _
  rw [s2_tcc_inv' _ _ hz, map_smul, smul_eq_mul]

/-- **`F_{a,η}` at the second neck**, for `2 < s < R`:
`-F₄(β_a(R + 1 - s)) D_k(R + 1 - s, ϑ - t)`. -/
theorem p1bv_neckRep_Y (hs0 : ∀ o, C.A.s0 o = 1)
    (hG : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G a η) z) (hη : P1BvReg η)
    {o : Fin C.A.nn} (ho : C.A.node o = Sum.inr (pt 2)) (k : NN) {q : ℝ × ℝ} (hq : 2 < q.1)
    (hq2 : q.1 < glLength a) :
    formNeckRep C.ntAtlas o k (p1bvF ha η hU) q =
      -(Neck.F4 (βa stdCutoff (glLength a) (glLength a + 1 - q.1)) *
        p1bvDk a η k (glLength a + 1 - q.1, glTwist a - q.2)) := by
  set r : ℝ × ℝ := (glLength a + 2 - q.1, glTwist a - q.2) with hr
  have hq' : ((glLength a + 1 - q.1 + 1, glTwist a - q.2) : ℝ × ℝ) = r :=
    Prod.ext (by simp only [hr]; ring) rfl
  have hb : zyB a (zyPS r) = βa stdCutoff (glLength a) (glLength a + 1 - q.1) := by
    rw [← zyB_PS a (glLength a + 1 - q.1) (glTwist a - q.2), hq']
  have hD := p1bv_D_read (a := a) hη (x := (glLength a + 1 - q.1, glTwist a - q.2))
    (by simp; linarith) k
  simp only [hq'] at hD
  have e1 := zyDI_PS ha q
  have e2 := zyI_PS ha q
  refine (p1bv_neckRep_inr C ho _ k q).trans ?_
  rw [hs0, Real.smoothTransition.one_of_one_le (by linarith), one_mul,
    p1bvF_inr ha η hU hG, ← hD]
  change crd k (Neck.F4 (zyB a (t4kI a (zyPS q))) • p1bvD a η (t4kI a (zyPS q))
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) (zyPS q) (zyDS q))) = _
  rw [e1, e2, hb]
  erw [map_neg]
  rw [smul_neg, map_neg, map_smul, smul_eq_mul]

/-- `F_{a,η}` vanishes at the second neck where `β_a(R + 1 - s) = 1`. -/
theorem p1bv_neckRep_Y_zero
    (hG : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G a η) z)
    {o : Fin C.A.nn} (ho : C.A.node o = Sum.inr (pt 2)) (k : NN) {q : ℝ × ℝ}
    (hq : glLength a / 2 + 2 ≤ q.1) :
    formNeckRep C.ntAtlas o k (p1bvF ha η hU) q = 0 := by
  have hq' : ((glLength a + 1 - q.1 + 1, glTwist a - q.2) : ℝ × ℝ) =
    (glLength a + 2 - q.1, glTwist a - q.2) := Prod.ext (by ring) rfl
  have hb : zyB a (t4kI a (zyPS q)) = 1 := by
    rw [zyI_PS ha q, ← hq', zyB_PS]
    exact Neck.βa_one isCutoff_stdCutoff (by linarith)
  refine (p1bv_neckRep_inr C ho _ k q).trans ?_
  rw [p1bvF_inr ha η hU hG]
  change _ * crd k (Neck.F4 (zyB a (t4kI a (zyPS q))) • p1bvD a η (t4kI a (zyPS q))
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) (zyPS q) (zyDS q))) = _
  rw [hb, P1Bu1Tr.F4_one, zero_smul, map_zero, mul_zero]

end GWMemoir
