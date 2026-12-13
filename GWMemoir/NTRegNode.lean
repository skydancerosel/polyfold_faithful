import GWMemoir.NTRegCmp
import GWMemoir.NTRegEx
import GWMemoir.P1NCQNode

/-!
# The remainders of the models at the nodes raise the level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118), for the operator `D' = ntD C` along the centre `c` of a nodal chart on a tree of
spheres and the model at a node `j` (`GWMemoir.NTReg`): `T₂ = D` the Cauchy–Riemann operator
along the constant map `e₂` from the tree, `R₂ⱼ = Q₂ⱼ = χ₄ⱼ Γ⁻¹`.

For `η` along `c.fold` the form `Δ = ½ (d + J₀ d j)(χ₄ⱼ Γ⁻¹ η) − χ₄ⱼ Γ⁻¹ ntForm η`
(`ntRegDel`) vanishes where `χ₄ⱼ` is locally constant, in particular on the necks
(`nt_reg_del_one`, `nt_reg_del_zero`).  Read in the chart `ψ_z` of a disc of `C.A` with
`g = χ₄ⱼ ∘ ψ_z⁻¹`:

  `Δ(Γ_{z → y} e_d) = ½ (Dg(e_d) c + Dg(j̃ e_d) J₀ c)`,  `c = χ₃ⱼ Γ⁻¹ η`

(`nt_reg_del_disc`): an operator of order zero in the blocks of `χ₃ⱼ Γ⁻¹ η`, with smooth
coefficients supported in `KP`.  Where `χ₄ⱼ ≠ 0`, `ntForm η = Γ ∘ ½ (d + J₀ d j)(Γ⁻¹ η)`
(`GWMemoir.ntForm_up`).

## Main results

* `ntRegDel`, `nt_reg_del_one`, `nt_reg_del_zero`, **`nt_reg_del_disc`**;
* **`nt_raise₂`**: the remainder `D R₂ⱼ − Q₂ⱼ D'` raises the level;
* **`nt_isRegularizing_of_inputs'`**: `D'` is regularizing as soon as the operators of the
  inputs `NTMainInput` on the components are regularizing; **`nt_isRegularizing_of_main`**:
  `D'` is regularizing when the centre is `ncMU` on the main components;
* witnesses **`nt_isRegularizing_sphTree2`**, **`nt_isRegularizing_chain3`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The form `Δ` -/

section Del

variable {m : ℕ} {T : SphTree m} (c : NTCentre T) (j : Fin T.k)

/-- **The form `Δ = ½ (d + J₀ d j)(χ₄ⱼ Γ⁻¹ η) − χ₄ⱼ Γ⁻¹ ntForm η`** along the constant map. -/
def ntRegDel (η : Section E2 T.X) : Form E2 T.X :=
  projF p1ncJ0 (dForm (ntDown c (ntNChi4 T j) η)) - ntDownF c (ntNChi4 T j) (ntForm c η)

/-- `Γ⁻¹ Γ = 1` where `c(y)` lies in the chart at `e₂`. -/
lemma nt_reg_tcc_gam {y : T.X.S} (h2 : c.fold y ∈ (φp).source) (w : E2) :
    tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (pt 2 : S2) (c.fold y) (ntGam c y w) = w := by
  change tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (pt 2 : S2) (c.fold y)
    (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (c.fold y) (c.fold y) w) = w
  rw [tangentCoordChange_comp ⟨⟨h2, mem_extChartAt_source _⟩, h2⟩, tangentCoordChange_self h2]

/-- **`Δ` vanishes where `χ₄ⱼ = 1` near the point.** -/
lemma nt_reg_del_one (η : Section E2 T.X) {y : T.X.S}
    (h1 : ∀ᶠ y' in 𝓝 y, ntNChi4 T j y' = 1) (h2 : c.fold y ∈ (φp).source) :
    ntRegDel c j η y = 0 := by
  have hu := ntForm_up c η h1 h2
  have hχ : ntNChi4 T j y = 1 := h1.self_of_nhds
  ext1 w
  simp only [ntRegDel, Pi.sub_apply, ntDownF, hu, ntUpF, hχ, one_smul,
    sub_apply, ContinuousLinearMap.comp_apply, nt_reg_tcc_gam c h2,
    zero_apply]
  exact sub_self _

/-- **`Δ` vanishes where `χ₄ⱼ = 0` near the point.** -/
lemma nt_reg_del_zero (η : Section E2 T.X) {y : T.X.S}
    (h0 : ∀ᶠ y' in 𝓝 y, ntNChi4 T j y' = 0) : ntRegDel c j η y = 0 := by
  have hz : ntDown c (ntNChi4 T j) η =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [h0] with y' hy'
    simp [ntDown, hy']
  have hd : dForm (ntDown c (ntNChi4 T j) η) y = 0 := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ntDown c (ntNChi4 T j) η) y = 0
    rw [hz.mfderiv_eq]
    exact mfderiv_const
  have hχ : ntNChi4 T j y = 0 := h0.self_of_nhds
  ext1 w
  simp [ntRegDel, projF, twist, ntDownF, hd, hχ]

end Del

/-! ## 2. `Δ` on the discs -/

section Disc

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (j : Fin T.k)

/-- `j` read in the chart at `z`, as a function on the chart. -/
lemma nt_reg_contDiff_jMat (z : T.X.S) :
    ContDiff ℝ ∞ fun x : E2 => jMat z ((extChartAt 𝓘(ℝ, E2) z).symm x) :=
  contMDiff_iff_contDiff.1 fun x =>
    (contMDiffAt_jMat (nt_symm_mem_source T.chartsOnto z x)).comp x
      (contMDiff_extChartAt_symm T.chartsOnto z x)

/-- A smooth function on the tree read in a chart is smooth. -/
lemma nt_reg_contDiff_read {ρ : T.X.S → ℝ} (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ ρ) (z : T.X.S) :
    ContDiff ℝ ∞ (ρ ∘ (extChartAt 𝓘(ℝ, E2) z).symm) :=
  contMDiff_iff_contDiff.1 (hρ.comp (contMDiff_extChartAt_symm T.chartsOnto z))

/-- On the support of `χ₄ⱼ`, `χ₃ⱼ = 1`. -/
lemma nt_reg_chi3_one {y : T.X.S} (hy : y ∈ tsupport (ntNChi4 T j)) : ntNChi3 T j y = 1 :=
  closure_minimal (s := Function.support (ntNChi4 T j)) (t := {x | ntNChi3 T j x = 1})
    (fun _ hx => ntNChi3_eq_one j hx)
    (isClosed_eq (contMDiff_ntNodeCut _ _ j).continuous continuous_const) hy

/-- A section read near `y` in the chart at `z` and the chart at `e₂`. -/
lemma nt_reg_down_ev (χ : T.X.S → ℝ) (η : Section E2 T.X) {z y : T.X.S}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    ntDown c χ η =ᶠ[𝓝 y] (fun x => (χ ∘ (extChartAt 𝓘(ℝ, E2) z).symm) x •
      ntRd c.fold (pt 2 : S2) z η x) ∘ extChartAt 𝓘(ℝ, E2) z := by
  filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) z).mem_nhds hy] with y' hy'
  simp only [Function.comp_apply, ntRd, (extChartAt 𝓘(ℝ, E2) z).left_inv hy', ntDown]

/-- **`Δ` on a disc of `C.A`**: at `y = ψ_z⁻¹(P p)` with `p` in the closed disc, where the
reading of `η` is differentiable, `Δ(Γ_{z → y} e_d) = p1ncqM g P j̃ J₀ d p (χ₃ⱼ Γ⁻¹ η)(y)`,
`g = χ₄ⱼ ∘ ψ_z⁻¹`. -/
theorem nt_reg_del_disc (η : Section E2 T.X) (i : Fin C.A.nd) {p : ℝ × ℝ}
    (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 3 / 16)
    (hb : DifferentiableAt ℝ (ntRd c.fold (c.fold (C.A.center i)) (C.A.center i) η)
      (T.X.place (C.A.center i) (C.A.ε i) p)) (d : Fin 2) :
    formAt (fun _ => (pt 2 : S2)) (C.A.center i) (ntRegDel c j η)
        (T.X.discPt (C.A.center i) (C.A.ε i) p) (EuclideanSpace.single d 1) =
      p1ncqM (ntNChi4 T j ∘ (extChartAt 𝓘(ℝ, E2) (C.A.center i)).symm)
        (T.X.place (C.A.center i) (C.A.ε i))
        (fun x => jMat (C.A.center i) ((extChartAt 𝓘(ℝ, E2) (C.A.center i)).symm x))
        (fun _ => p1ncJ0) d p
        (ntDown c (ntNChi3 T j) η (T.X.discPt (C.A.center i) (C.A.ε i) p)) := by
  set z := C.A.center i
  set y := T.X.discPt z (C.A.ε i) p with hydef
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set g := ntNChi4 T j ∘ ψ.symm with hg
  set Rz := ntRd c.fold (pt 2 : S2) z η with hRz
  have hy : y ∈ ψ.source := discPt_mem_source T.chartsOnto z (C.A.ε i) p
  have hx : ψ y = T.X.place z (C.A.ε i) p := nt_chart_discPt C i p
  have hsy : ψ.symm (T.X.place z (C.A.ε i) p) = y := by rw [← hx]; exact ψ.left_inv hy
  have hp2 : (pt 2 : S2) ∈ (φp).source := mem_extChartAt_source _
  have hfa : ∀ w : E2, formAt (fun _ => (pt 2 : S2)) z (ntRegDel c j η) y w =
      ntRegDel c j η y (tangentCoordChange 𝓘(ℝ, E2) z y y w) := fun w => by
    change tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) _ = _
    rw [tangentCoordChange_self hp2]
    rfl
  rw [hfa, p1ncqM_apply, hsy]
  have hgd : DifferentiableAt ℝ g (T.X.place z (C.A.ε i) p) :=
    ((nt_reg_contDiff_read (ntNChi4_for C j).smooth z).differentiable (by simp)) _
  by_cases hs : y ∈ tsupport (ntNChi4 T j)
  · have hq' : c.fold y ∈ (φp).source := (ntNChi4_for C j).supp y hs
    have hq : c.fold y ∈ (extChartAt 𝓘(ℝ, E2) (c.fold z)).source := C.hdisc i p hp
    have hRd : DifferentiableAt ℝ Rz (ψ y) := by
      refine nt_rd_diff T.chartsOnto c.contMDiff_fold η hy hy hq hq' ?_
      rw [hx]; exact hb
    rw [hx] at hRd
    have hd4 : dForm (ntDown c (ntNChi4 T j) η) y =
        (fderiv ℝ (fun x => g x • Rz x) (T.X.place z (C.A.ε i) p)).comp
          (tangentCoordChange 𝓘(ℝ, E2) y z y) := by
      have := nt_mfderiv_chart T.chartsOnto hy (nt_reg_down_ev (c := c) (ntNChi4 T j) η hy)
      rw [hx] at this
      exact this
    have hd1 : dForm (ntDown c (fun _ => (1 : ℝ)) η) y =
        (fderiv ℝ Rz (T.X.place z (C.A.ε i) p)).comp (tangentCoordChange 𝓘(ℝ, E2) y z y) := by
      have hev : ntDown c (fun _ => (1 : ℝ)) η =ᶠ[𝓝 y] Rz ∘ ψ := by
        filter_upwards [nt_reg_down_ev (c := c) (fun _ => (1 : ℝ)) η hy] with y' hy'
        rw [hy']
        simp only [Function.comp_apply, one_smul]
        rfl
      have := nt_mfderiv_chart T.chartsOnto hy hev
      rw [hx] at this
      exact this
    have hL : fderiv ℝ (fun x => g x • Rz x) (T.X.place z (C.A.ε i) p) =
        g (T.X.place z (C.A.ε i) p) • fderiv ℝ Rz (T.X.place z (C.A.ε i) p) +
          (fderiv ℝ g (T.X.place z (C.A.ε i) p)).smulRight (Rz (T.X.place z (C.A.ε i) p)) :=
      fderiv_smul hgd hRd
    have hgy : g (T.X.place z (C.A.ε i) p) = ntNChi4 T j y := by
      rw [hg, Function.comp_apply, hsy]
    have hc3 : Rz (T.X.place z (C.A.ε i) p) = ntDown c (ntNChi3 T j) η y := by
      have hsy' : (extChartAt 𝓘(ℝ, E2) z).symm (T.X.place z (C.A.ε i) p) = y := hsy
      rw [hRz]
      simp only [ntRd, ntDown, nt_reg_chi3_one j hs, one_smul]
      rw [hsy']
    have hu := ntForm_up c η (χ := fun _ => (1 : ℝ)) (Eventually.of_forall fun _ => rfl) hq'
    have hinv : ∀ w, tangentCoordChange 𝓘(ℝ, E2) y z y (tangentCoordChange 𝓘(ℝ, E2) z y y w) =
        w := fun w => by
      rw [tangentCoordChange_comp ⟨⟨hy, mem_extChartAt_source y⟩, hy⟩,
        tangentCoordChange_self hy]
    have hjt : ∀ w, T.X.j.J y (tangentCoordChange 𝓘(ℝ, E2) z y y w) =
        tangentCoordChange 𝓘(ℝ, E2) z y y (jMat z y w) := fun w =>
      (nt_tcc_jMat hy w).symm
    simp only [ntRegDel, Pi.sub_apply, sub_apply, projF, twist,
      Pi.smul_apply, Pi.add_apply, smul_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ntDownF, hu, ntUpF, one_smul, nt_reg_tcc_gam c hq', hd4,
      hd1, hjt, hinv, hL, hgy, hc3, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      smul_add]
    module
  · have h0 : ∀ᶠ y' in 𝓝 y, ntNChi4 T j y' = 0 := by
      have := notMem_tsupport_iff_eventuallyEq.1 hs
      filter_upwards [this] with y' hy'
      exact hy'
    rw [nt_reg_del_zero c j η h0]
    have hg0 : g =ᶠ[𝓝 (T.X.place z (C.A.ε i) p)] fun _ => 0 := by
      have hcont : ContinuousAt ψ.symm (T.X.place z (C.A.ε i) p) :=
        ((contMDiff_extChartAt_symm T.chartsOnto z).continuous).continuousAt
      have := hcont.preimage_mem_nhds (by rw [hsy]; exact h0)
      filter_upwards [this] with x hx'
      exact hx'
    rw [hg0.fderiv_eq]
    simp

end Disc

/-! ## 3. The remainder at a node -/

section Raise

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- `χ₄ⱼ` near a point of a neck of `C.A`: `1` on the necks of `j`, `0` on the others. -/
lemma nt_reg_chi4_neck (j : Fin T.k) (j' : Fin C.A.nn) {p : ℝ × ℝ} (hp : C.A.s0 j' ≤ p.1) :
    ∀ᶠ y in 𝓝 (T.X.polar (C.A.hol j') p),
      ntNChi4 T j y = if ntNeckOf C j j' then 1 else 0 := by
  obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j'
  obtain ⟨z, hz, hh⟩ := nt_neck_ht C.hA C.hs0 j' hvb p hp
  have hU : IsOpen (NTSph.comp T.k vb.1 '' {z | 43 / 50 < ntHt vb.2 z}) :=
    (NTSph.isOpenEmbedding_comp T.k vb.1).isOpenMap _
      (isOpen_lt continuous_const (contMDiff_ntHt vb.2).continuous)
  rw [hz]
  filter_upwards [hU.mem_nhds ⟨z, (by norm_num : (43 / 50 : ℝ) < 9 / 10).trans_le hh, rfl⟩]
  rintro _ ⟨z', hz', rfl⟩
  rw [ntNChi4, ntNodeCut_of_cap (by norm_num) le_rfl (by norm_num) j
    (mem_ntCap_comp.2 ⟨rfl, le_of_lt hz'⟩)]
  simp only [ntNeckOf, hvb, ntEndOf_endPt]

/-- **The remainder of the model at the node `j` raises the level**:
`D(χ₄ⱼ Γ⁻¹ η) − χ₄ⱼ Γ⁻¹ D' η` maps level `m` to level `m + 1`. -/
theorem nt_raise₂ (j : Fin T.k) : NTRegRaise₂ C j := by
  rintro m' _ ⟨x', rfl⟩
  set x := (ntEuSc C).toBase m' x' with hx
  obtain ⟨η, hc, -, hr, -⟩ := (mem_ntEu_iff C).1 x.2
  have h4 := ntNChi4_for C j
  have h3 := ntNChi3_for C j
  have hR4 := ntDown_isRep C h4 hr
  have hcont : IsContSection (fun _ : T.X.S => (pt 2 : S2)) (ntDown c (ntNChi4 T j) η) :=
    isContSection_of_const (q := (pt 2 : S2)) (fun _ => rfl)
      (ntDown_cont h4.supp h4.smooth.continuous hc)
  have hV1 := isFormRep_linOpN T.chartsOnto (T.neckSmooth_of_isStdNeck C.hA) C.G hcont hR4
    p1ncJ0
  have hV2 : IsFormRep (ntDownF c (ntNChi4 T j) (ntForm c η))
      (ntThDownF C h4 0 (ntD C 0 x).1) :=
    ntDownF_isFormRep C h4 (ntDN_rep C (ntLD C) x hc hr)
  refine (mem_range_toBase_ofSubspace _ _ (m' + 1) _).2 ?_
  have ev : (p1ncrSub ((ntRegNode C).comp (ntR₂Sc C j (nt_isScSubspace_Eu C) (ntEu_le C)))
      ((ntRegQ₂ C j).comp (ntD C)) 0 x).1 =
      linOpN T.chartsOnto C.G C.δ C.h0 C.hmono p1ncJ0 (ntThDown C h4 0 x.1) -
        ntThDownF C h4 0 (ntD C 0 x).1 := by
    change linOpNL T.chartsOnto C.G C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2)) (ntR₂B C j 0 x.1) -
      ntQ₂B C j 0 (ntD C 0 x).1 = _
    have a1 : ntR₂B C j 0 x.1 = ntThDown C h4 0 x.1 := by rw [ntR₂B, ntDnB_zero]
    have a2 : ntQ₂B C j 0 (ntD C 0 x).1 = ntThDownF C h4 0 (ntD C 0 x).1 := by
      rw [ntQ₂B, ntDnFB_zero]
    rw [a1, a2, ← p1ncs_J0]
    exact congrArg (· - ntThDownF C h4 0 (ntD C 0 x).1)
      (toBase_linOpNL T.chartsOnto C.G C.δ C.h0 C.hmono 0 _ _)
  rw [ev]
  set V1 := linOpN T.chartsOnto C.G C.δ C.h0 C.hmono p1ncJ0 (ntThDown C h4 0 x.1) with hV1def
  set V2 := ntThDownF C h4 0 (ntD C 0 x).1 with hV2def
  refine p1ncq_fibre_raise' m' _ (fun jk => ?_) fun o => ?_
  · obtain ⟨j', k⟩ := jk
    have hz : formNeckRep C.A j' k (ntRegDel c j η) = 0 :=
      p1ncq_formNeckRep_zero j' k fun p hp => by
        have hev := nt_reg_chi4_neck C j j' hp.le
        by_cases hS : ntNeckOf C j j'
        · simp only [hS, if_true] at hev
          exact nt_reg_del_one c j η hev (C.fold_polar j' p hp.le)
        · simp only [hS, if_false] at hev
          exact nt_reg_del_zero c j η hev
    have hpt : ∀ p, formNeckRep C.A j' k (projF p1ncJ0 (dForm (ntDown c (ntNChi4 T j) η))) p -
        formNeckRep C.A j' k (ntDownF c (ntNChi4 T j) (ntForm c η)) p = 0 := fun p => by
      refine (p1ncq_formNeckRep_sub j' k _ _ p).symm.trans ?_
      change formNeckRep C.A j' k (ntRegDel c j η) p = 0
      rw [hz]
      rfl
    change (H.val (V1.2 (j', k) - V2.2 (j', k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0
    set_option maxRecDepth 8000 in
    exact p1ncq_ae_zero _ _ _ _ (hV1.2 j' k) (hV2.2 j' k) hpt
  · obtain ⟨i, d, k⟩ := o
    change ∃ y : H (2 + (m' + 1)) (Neck.δ_nonneg C.δ C.h0 C.hmono (m' + 1)),
      (H.val y : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val (V1.1 (i, d, k) - V2.1 (i, d, k))
    have hw : ∀ l, (H.val ((ntThDown C h3 m' x'.1).1 (i, l)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        discRep C.A i l (ntDown c (ntNChi3 T j) η) := fun l => by
      have e : H.val ((ntThDown C h3 m' x'.1).1 (i, l)) =
          H.val ((ntThDown C h3 0 x.1).1 (i, l)) := by
        rw [← val_blocks_toBase, toBase_ntThDown, hx]
        erw [ScBanach.ofSubspace_toBase_coe]
      rw [e]
      exact (ntDown_isRep C h3 hr).1 i l
    have hP : ∀ᵐ p ∂cyl,
        formDiscRep C.A i d k (projF p1ncJ0 (dForm (ntDown c (ntNChi4 T j) η))) p -
          formDiscRep C.A i d k (ntDownF c (ntNChi4 T j) (ntForm c η)) p =
        ∑ l, p1ncqCoef (ntNChi4 T j ∘ (extChartAt 𝓘(ℝ, E2) (C.A.center i)).symm)
            (T.X.place (C.A.center i) (C.A.ε i))
            (fun x => jMat (C.A.center i) ((extChartAt 𝓘(ℝ, E2) (C.A.center i)).symm x))
            (fun _ => p1ncJ0) d k l p * discRep C.A i l (ntDown c (ntNChi3 T j) η) p := by
      filter_upwards [ae_disc_or_ext] with p hp
      rw [← p1ncq_formDiscRep_sub]
      change formDiscRep C.A i d k (ntRegDel c j η) p = _
      rcases hp.2 with hpD | hpE
      · have hb := (nt_rd_hasFDerivAt C i η fun k =>
          ((exists_discC1U T.chartsOnto c.contMDiff_fold (nt_discsInCharts C) C.δ C.h0 C.hmono
            hc hr i k).some.cU_deriv hpD).1).1
        have key := nt_reg_del_disc C j η i (closedDisc_sub_KP (discD_sub_closedDisc hpD)) hb d
        have hR : ∀ l, discRep C.A i l (ntDown c (ntNChi3 T j) η) p =
            discCut p * crd l (ntDown c (ntNChi3 T j) η (T.X.discPt (C.A.center i) (C.A.ε i) p)) :=
          fun l => by
            change discCut p * crd l (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2)
              (pt 2 : S2) _) = _
            rw [tangentCoordChange_self (mem_extChartAt_source _)]
        simp only [hR]
        rw [p1ncq_coef_sum, ← key]
        simp only [formDiscRep]
      · have h0' := discCut_eq_zero (not_mem_closedDisc_of_extD hpE)
        simp [formDiscRep, discRep, h0']
    set_option maxRecDepth 8000 in
    exact p1ncq_sub_lift2 (h0 := C.h0) (hmono := C.hmono) m' _
      (fun l => contDiff_p1ncqCoef (nt_reg_contDiff_read h4.smooth _)
        (contDiff_place (X := T.X) _ _) (nt_reg_contDiff_jMat _) contDiff_const d k l)
      (fun l => tsupport_p1ncqCoef d k l) _ _ _ _ _ _ (hV1.1 i d k) (hV2.1 i d k) hw hP

end Raise

/-! ## 4. `D'` is regularizing -/

section Reg

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "CA" v => ntCompAtlas (ntPart_hA C) (ntPart_hs0 C) hcap v
local notation "HD" v => ntCompAtlas_discsInCharts (ntPart_hA C) (ntPart_hs0 C) hcap v
  (ntPart_discsInCharts C)

/-- **`D'` is regularizing** (Memoir Prop 4.23 (1), p. 118) on a tree chart, for inputs
`NTMainInput` on all components whose operators are regularizing. -/
theorem nt_isRegularizing_of_inputs' (L : LocalAddition E2 S2) (ι : Fin (T.k + 1) → ℕ)
    (G₁ : ∀ v, GlueData (CA v))
    (I : ∀ v, NTMainInput L (c.contMDiff_u v) (HD v) (G₁ v) C.δ C.h0 C.hmono (ι v))
    (hI : ∀ v, (I v).D.IsRegularizing) : (ntD C).IsRegularizing :=
  nt_isRegularizing_of_inputs C hcap L ι G₁ I hI (nt_raise₁ C hcap L ι G₁ I)
    (nt_raise₂ C)

include hcap in
/-- **`D'` is regularizing** on a tree chart whose centre is the identity `ncMU` on every main
component (the ghost components carry constant maps), with the inputs `ntMainId`,
`ntMainConst`. -/
theorem nt_isRegularizing_of_main (L : LocalAddition E2 S2)
    (hmain : ∀ v ∈ c.main, c.u v = ncMU) : (ntD C).IsRegularizing := by
  choose ι G I hI using nt_reg_inputs C hcap L hmain
  exact nt_isRegularizing_of_inputs' C hcap L ι G I hI

end Reg

/-! ## 5. Witnesses -/

/-- **Witness on the tree of two spheres**: a chart at `ntCentre2` on which `D'` is
regularizing. -/
theorem nt_isRegularizing_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, NeckSmooth C.A ∧ C.L = p1NLoc ∧ (ntD C).IsRegularizing := by
  obtain ⟨C, hN, hL, -⟩ := nt_exists_chart_sphTree2
  exact ⟨C, hN, hL, nt_isRegularizing_of_main C ntNodeDiscs_centre2 C.L nt_std_main_id⟩

/-- **Witness on the chain of three spheres**: a chart at `ntCentre3` on which `D'` is
regularizing. -/
theorem nt_isRegularizing_chain3 :
    ∃ C : NTChart chain3 ntCentre3, NeckSmooth C.A ∧ C.L = p1NLoc ∧ (ntD C).IsRegularizing := by
  obtain ⟨C, hN, hL, -⟩ := nt_exists_chart_chain3
  exact ⟨C, hN, hL, nt_isRegularizing_of_main C ntNodeDiscs_centre3 C.L nt_std_main_id⟩

end GWMemoir
