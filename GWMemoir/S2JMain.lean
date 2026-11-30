import GWMemoir.S2JEq
import GWMemoir.NodeKTFreeze
import GWMemoir.NodeDef212

/-!
# Propositions 4.7 and 4.25 for `f_u` at a smooth centre `u`, for a general `J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102)
and Proposition 4.25 (p. 121), in memoir form (`GWMemoir.FilledSection`, `A = 0`, `H` the section
space) for `f_u` (`GWMemoir.S2DegLin.s2F`, (4.2), p. 102) at a smooth `u : S² → S²` and a smooth
almost complex structure `J` on the target `S²`, on the ball of radius `s2RegRad`.

The regularity of Proposition 4.7 is the difference-quotient argument `GWMemoir.ncFR_core`
applied in each disc to the frame-changed frozen equation
`GWMemoir.S2DegLin.S2J.s2Reg_blockEq`, with the constant complex matrix `J₀ = b K_c`
(`K_c` the chart reading of `J` at the image of the centre of the disc): every disc block of `x`
is of class `H^{4+m,0}`, and since the blocks carry the cut-off they are of class
`(4+m, δ_{m+1})`.  Proposition 4.7 needs no condition on `u` or `J` beyond smoothness.

* `s2Reg_disc_up`, **`s2Reg_regularizing`**, **`prop_4_7_s2F_reg`**, `isScSmooth_s2F_reg`,
  **`prop_4_25_s2F_reg`**;
* `s2F_zero`: a `J`-holomorphic centre is a zero of `f_u`;
* `s2_dbar_pullJ`: for a diffeomorphism `Ψ` of `S²` the centre `Ψ⁻¹` is holomorphic for
  `J = Ψ^* j`; **`prop_4_7_s2F_pullJ_witness`**: for every such `Ψ` an atlas with discs in the
  charts and glue data exist, and with `δ_n = n + 1` Propositions 4.7 and 4.25 hold together
  for `f_{Ψ⁻¹}` on a ball of positive radius, with `f_{Ψ⁻¹}(0) = 0`;
* `nodeKT_jFrozen_ne_jStd`: the structures `Ψ_κ^* j` of `GWMemoir.NodeKTFreeze` are not `j`
  for `κ ≠ κ₀`; **`prop_4_7_s2F_J_witness`**: there are a smooth `J ≠ j` and a `J`-holomorphic
  centre `u` for which these statements hold together.

Proposition 4.23 (with the index) and Proposition 4.8 at a general `J` are not formalized here;
at `J = jStd` they are `GWMemoir.S2DegLin.prop_4_23_s2F_reg` and
`GWMemoir.S2DegLin.prop_4_8_s2F_reg`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin

namespace S2J

section Reg

variable (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-! ## 1. The regularizing clause -/

/-- **Each disc block is of class `H^{4+m,0}`** when `f_u(x)` is on level `m + 1`. -/
theorem s2Reg_disc_up (m : ℕ) (x : (s2SecSc hu hA δ h0 hmono) m)
    (hxU : ‖(s2SecSc hu hA δ h0 hmono).toBase m x‖ < s2RegRad J hu hA)
    (hfx : s2F J hu hA G δ h0 hmono ((s2SecSc hu hA δ h0 hmono).toBase m x) ∈
      range ((s2FibSc J hu hA δ h0 hmono).toBase (m + 1)))
    (i : Fin A.nd) (l : Fin (Module.finrank ℝ E2)) :
    ∃ w : H (2 + m + 2) (le_refl (0 : ℝ)), H.val w = H.val (x.1.1 (i, l)) := by
  obtain ⟨F, hF⟩ := s2Reg_blockEq J hu hA G δ h0 hmono m x hxU hfx i
  obtain ⟨w, hw⟩ := ncFR_core (k := 2 + m) (by omega) (ncFR_hasMul m)
    (fun a j => s2ChSgn (A.center i) * Jc (s2Kc J u (A.center i) (A.ε i)) a j)
    (isCxMat_s2Kc (J := J) (u := u) (z := A.center i) (ε := A.ε i))
    (s2RegGJ J hu hA G δ h0 hmono m x.1 i)
    (s2RegGJI J hu hA G δ h0 hmono m x.1 i) (s2RegGJ_inv J hu hA G δ h0 hmono m x.1 i)
    (s2RegGJ_inv' J hu hA G δ h0 hmono m x.1 i) (fun l => incT δ h0 hmono m (x.1.1 (i, l))) F
    hF l
  exact ⟨w, hw⟩

/-- **The regularizing clause of Proposition 4.7 for `f_u` on the ball**: if `‖x‖ < s2RegRad`
and `f_u(x)` is of class `(3+m, δ_{m+1})` for `x` of class `(3+m, δ_m)`, then `x` is of class
`(4+m, δ_{m+1})`. -/
theorem s2Reg_regularizing (m : ℕ) (x : (s2SecSc hu hA δ h0 hmono) m)
    (hxU : ‖(s2SecSc hu hA δ h0 hmono).toBase m x‖ < s2RegRad J hu hA)
    (hfx : s2F J hu hA G δ h0 hmono ((s2SecSc hu hA δ h0 hmono).toBase m x) ∈
      range ((s2FibSc J hu hA δ h0 hmono).toBase (m + 1))) :
    (s2SecSc hu hA δ h0 hmono).toBase m x ∈
      range ((s2SecSc hu hA δ h0 hmono).toBase (m + 1)) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  choose w hw using fun il : Fin A.nd × Fin (Module.finrank ℝ E2) =>
    s2Reg_disc_up J hu hA G δ h0 hmono m x hxU hfx il.1 il.2
  set hd := Neck.δ_nonneg δ h0 hmono (m + 1)
  set chiT : H (2 + m + 2) (le_refl (0 : ℝ)) →L[ℝ] H (3 + (m + 1)) hd :=
    (inclH hd hd (by omega : 3 + (m + 1) ≤ 2 + m + 2) le_rfl).comp
      (idCC.op (2 + m + 2) (le_refl 0) contDiff_chiP tsupport_chiP hd) with hchiT
  let z : (blocks A δ h0 hmono) (m + 1) :=
    ⟨fun il => chiT (w il), fun jk => hnn.elim jk.1⟩
  have hξ0 : (blocks A δ h0 hmono).toBase m x.1 ∈ sectionSpace A δ h0 hmono := x.2
  have hz : (blocks A δ h0 hmono).toBase (m + 1) z = (blocks A δ h0 hmono).toBase m x.1 := by
    refine Prod.ext (funext fun il => ?_) (funext fun jk => hnn.elim jk.1)
    apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    change H.val (((blocks A δ h0 hmono).toBase (m + 1) z).1 il) =
      H.val (((blocks A δ h0 hmono).toBase m x.1).1 il)
    obtain ⟨i, l⟩ := il
    have hc := s2_chiP_mul_of_mem hu hξ0 (i, l)
    rw [val_blocks_toBase] at hc
    rw [val_blocks_toBase, val_blocks_toBase, ← hc]
    change H.val (idCC.op (2 + m + 2) (le_refl 0) contDiff_chiP tsupport_chiP hd (w (i, l))) = _
    rw [ChartChange.val_op contDiff_chiP tsupport_chiP hd _, hw (i, l)]
  refine (mem_range_toBase_ofSubspace (blocks A δ h0 hmono)
    (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto hu A hA δ h0 hmono) (m + 1) _).2
      ⟨z, ?_⟩
  rw [hz, s2Sec_coe_toBase]

/-- **Memoir Proposition 4.7, p. 102, in memoir form, on the ball of radius `s2RegRad`**: the
section `f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))` at a smooth centre `u` on `S²`, for a smooth
almost complex structure `J`, is sc-smooth and regularizing. -/
theorem prop_4_7_s2F_reg :
    Prop_4_7 (ball 0 (s2RegRad J hu hA)) (s2F J hu hA G δ h0 hmono) :=
  ⟨ncLoc_isScSmooth (mapsTo_level_s2F J hu hA G δ h0 hmono)
      (contDiff_levelMap_s2F J hu hA G δ h0 hmono) isOpen_ball,
    fun m x hx hfx => s2Reg_regularizing J hu hA G δ h0 hmono m x
      (by simpa [ScBanach.mem_lvlSet, Metric.mem_ball, dist_zero_right] using hx) hfx⟩

/-! ## 2. Proposition 4.25 on the same ball -/

/-- `s2F` is sc-smooth on the ball of radius `s2RegRad`. -/
theorem isScSmooth_s2F_reg :
    IsScSmooth (ball 0 (s2RegRad J hu hA)) (s2F J hu hA G δ h0 hmono) :=
  ncLoc_isScSmooth (mapsTo_level_s2F J hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F J hu hA G δ h0 hmono) isOpen_ball

/-- **Memoir Proposition 4.25, p. 121, on the ball of radius `s2RegRad`.** -/
theorem prop_4_25_s2F_reg :
    Prop_4_25 (ball 0 (s2RegRad J hu hA)) (s2F J hu hA G δ h0 hmono) ⊥ ⊤ :=
  ncLoc_prop_4_25 (mapsTo_level_s2F J hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F J hu hA G δ h0 hmono) isOpen_ball
    (prop_4_25_s2F J hu hA G δ h0 hmono)

/-- **A holomorphic centre is a zero**: if `∂̄_J u = 0`, then `s2F 0 = 0`. -/
theorem s2F_zero (hz : sphere3.dbar J u = 0) : s2F J hu hA G δ h0 hmono 0 = 0 := by
  have h0b : (0 : (s2SecSc hu hA δ h0 hmono) 0) ∈ ball 0 (s2Rad hu hA J) :=
    mem_ball_self (s2Rad_pos hu hA J)
  have h := s2F_rep_ball J hu hA G δ h0 hmono (η := 0) isContSection_zero h0b isRep_zero
  rw [s2Fu_zero, hz] at h
  apply Subtype.ext
  exact h.unique (isFormRep_zero (A := A))

end Reg

/-! ## 3. Structures conjugate to `j`, and the witness -/

/-- **`Ψ⁻¹` is holomorphic for `Ψ^* j`**: for a diffeomorphism `Ψ` of `S²`, the map
`Ψ⁻¹ : (S², j) → (S², Ψ^* j)` has `∂̄ = 0`. -/
theorem s2_dbar_pullJ (Ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) :
    sphere3.dbar (nodeKT_pullJ Ψ jStd) (Ψ.symm : S2 → S2) = 0 := by
  funext x
  rw [Pi.zero_apply]
  refine (NodalSurface.dbar_eq_zero_iff (nodeKT_pullJ Ψ jStd) sphere3
    (Ψ.symm : sphere3.S → S2) x).2 ?_
  obtain ⟨y, rfl⟩ : ∃ y, x = Ψ y := ⟨Ψ.symm x, (Ψ.apply_symm_apply x).symm⟩
  change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Ψ.symm (Ψ y)).comp (jStd.J (Ψ y)) =
    ((nodeKT_pullJ Ψ jStd).J (Ψ.symm (Ψ y))).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Ψ.symm (Ψ y))
  rw [Ψ.symm_apply_apply, nodeKT_pullJ_apply]
  refine ContinuousLinearMap.ext fun v => ?_
  change nodeKT_dinv Ψ y (jStd.J (Ψ y) v) =
    nodeKT_dinv Ψ y (jStd.J (Ψ y) (nodeKT_d Ψ y (nodeKT_dinv Ψ y v)))
  rw [nodeKT_d_dinv]

/-- **The statements hold together for every structure conjugate to `j`**: for a diffeomorphism
`Ψ` of `S²`, `J = Ψ^* j` and the centre `u = Ψ⁻¹`, an atlas with discs in the charts and glue
data exist, and with `δ_n = n + 1`, on a ball of positive radius, `f_u` satisfies Proposition
4.7 and Proposition 4.25; the centre `0` lies in the ball and `f_u(0) = 0`. -/
theorem prop_4_7_s2F_pullJ_witness (Ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) :
    ∃ (A : SectionAtlas (E := E2) sphere3 (Ψ.symm : S2 → S2)) (hA : DiscsInCharts A)
      (G : GlueData A),
      0 < s2RegRad (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA ∧
      s2F (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA G s2EtaW8 s2EtaW8_nonneg
        s2EtaW8_mono 0 = 0 ∧
      Prop_4_7 (ball 0 (s2RegRad (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA))
        (s2F (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA G s2EtaW8 s2EtaW8_nonneg
          s2EtaW8_mono) ∧
      Prop_4_25 (ball 0 (s2RegRad (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA))
        (s2F (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA G s2EtaW8 s2EtaW8_nonneg
          s2EtaW8_mono) ⊥ ⊤ := by
  obtain ⟨A, hA, -⟩ := exists_atlas_two (u := (Ψ.symm : S2 → S2))
    (u' := (Ψ.symm : S2 → S2)) Ψ.symm.continuous Ψ.symm.continuous
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  exact ⟨A, hA, G, s2RegRad_pos _ _ hA,
    s2F_zero _ _ hA G _ _ _ (s2_dbar_pullJ Ψ),
    prop_4_7_s2F_reg _ _ hA G _ _ _, prop_4_25_s2F_reg _ _ hA G _ _ _⟩

section Frozen

variable {κ₀ : ℂ} {h0 : κ₀ ≠ 0} {h1 : κ₀ ≠ 1} {κ : ℂ} (hκ : ‖κ - κ₀‖ < nodeKT_eps h0 h1)

/-- **The frozen structures are not `j`**: `Ψ_κ^* j ≠ j` for `κ ≠ κ₀`, since otherwise `Ψ_κ`
would be an isomorphism `S(κ₀) ≅ S(κ)` of the normal forms. -/
theorem nodeKT_jFrozen_ne_jStd (hne : κ ≠ κ₀) : nodeKT_jFrozen hκ ≠ jStd := by
  intro h
  have f := nodeKT_freezeIso hκ
  rw [h] at f
  exact hne (nodeDef212_sph_iso_eq (h0 := h0) (h1 := h1) f).symm

end Frozen

/-- **The statements hold together for a structure that is not `j`**: there are a smooth almost
complex structure `J ≠ j` on `S²` and a smooth `J`-holomorphic centre `u`, an atlas with discs
in the charts and glue data such that, with `δ_n = n + 1`, on a ball of positive radius, `f_u`
satisfies Proposition 4.7 and Proposition 4.25, and `f_u(0) = 0`. -/
theorem prop_4_7_s2F_J_witness :
    ∃ (J : AlmostComplexStructure E2 S2) (u : sphere3.S → S2)
      (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (A : SectionAtlas (E := E2) sphere3 u)
      (hA : DiscsInCharts A) (G : GlueData A),
      J ≠ jStd ∧ sphere3.dbar J u = 0 ∧ 0 < s2RegRad J hu hA ∧
      s2F J hu hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono 0 = 0 ∧
      Prop_4_7 (ball 0 (s2RegRad J hu hA))
        (s2F J hu hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) ∧
      Prop_4_25 (ball 0 (s2RegRad J hu hA))
        (s2F J hu hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) ⊥ ⊤ := by
  have h0 : (2 : ℂ) ≠ 0 := two_ne_zero
  have h1 : (2 : ℂ) ≠ 1 := by norm_num
  have he := nodeKT_eps_pos h0 h1
  set κ : ℂ := 2 + ((nodeKT_eps h0 h1 / 2 : ℝ) : ℂ) with hκdef
  have hκ : ‖κ - 2‖ < nodeKT_eps h0 h1 := by
    rw [hκdef, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos he)]
    linarith
  have hne : κ ≠ 2 := by
    intro h
    have h2 : ((nodeKT_eps h0 h1 / 2 : ℝ) : ℂ) = 0 := by
      rw [hκdef] at h; linear_combination h
    have := (Complex.ofReal_eq_zero.1 h2)
    linarith
  obtain ⟨A, hA, G, hr, hz, h47, h425⟩ := prop_4_7_s2F_pullJ_witness (nodeKT_PsiD hκ)
  exact ⟨nodeKT_jFrozen hκ, _, _, A, hA, G, nodeKT_jFrozen_ne_jStd hκ hne,
    s2_dbar_pullJ _, hr, hz, h47, h425⟩

end S2J

end S2DegLin

end GWMemoir
