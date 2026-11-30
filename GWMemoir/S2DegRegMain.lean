import GWMemoir.S2DegRegEq

/-!
# Proposition 4.7 for `f_u` at a smooth centre `u`, with Propositions 4.8, 4.23 and 4.25

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102),
Proposition 4.8 (p. 104), Proposition 4.23 (p. 118) and Proposition 4.25 (p. 121), in memoir
form (`GWMemoir.FilledSection`, `A = 0`, `H` the section space) for `f_u`
(`GWMemoir.S2DegLin.s2F`, (4.2), p. 102) at a smooth `u : S² → S²`, `J = jStd`, on the ball
of radius `s2RegRad`.

The regularity of Proposition 4.7 is the difference-quotient argument `GWMemoir.ncFR_core`
applied in each disc to the frozen equation `GWMemoir.S2DegLin.s2Reg_blockEq`, with the constant
complex matrix `J₀ = σ R` (`σ = ±1` the sign of the two charts): every disc block of `x` is of
class `H^{4+m,0}`, and since the blocks carry the cut-off they are of class `(4+m, δ_{m+1})`.
Proposition 4.7 needs no condition on `u` beyond smoothness; Propositions 4.23 and 4.8 use
`P_k = P₂ ∘ u` for the index `2 + 2k`.

* `s2_chiP_mul_of_mem`, `s2Reg_disc_up`, **`s2Reg_regularizing`**;
* **`prop_4_7_s2F_reg`**: Proposition 4.7 on the ball;
* `isScSmooth_s2F_reg`, `s2_derivOpAt_reg` (index `2 + 2k`), **`prop_4_23_s2F_reg`**,
  `prop_4_25_s2F_reg`, **`prop_4_8_s2F_reg`**: the other propositions on the same ball;
* `_powS` versions at `u_d` (index `2 + 4d`), and **`prop_4_7_s2F_reg_powS_witness`**: for
  every `d ≥ 1` an atlas of `u_d` with discs in the charts and glue data exist, and with
  `δ_n = n + 1` Propositions 4.7, 4.8, 4.23 and 4.25 hold together for `f_{u_d}` on a ball of
  positive radius, with `f_{u_d}(0) = 0`.

At `u = id` this is `GWMemoir.S2RegMain`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin

section Reg

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-! ## 1. The regularizing clause -/

include hu in
variable {δ h0 hmono} in
/-- On `sphere3` at a smooth centre `u` every section has `v = χ v` on its disc blocks. -/
lemma s2_chiP_mul_of_mem {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono)
    (jk : Fin A.nd × Fin (Module.finrank ℝ E2)) :
    idCC.compMul chiP (H.val (v.1 jk)) = H.val (v.1 jk) := by
  rw [s2_sectionSpace_eq hu A δ h0 hmono] at hv
  obtain ⟨η, -, -, hr⟩ := hv
  obtain ⟨i, k⟩ := jk
  refine Lp.ext ?_
  filter_upwards [idCC.coeFn_compMul contDiff_chiP.continuous tsupport_chiP (H.val (v.1 (i, k))),
    hr.1 i k] with x h1 h2
  rw [h1]
  change chiP x * H.val (discBlock v i k) x = H.val (discBlock v i k) x
  rw [h2, discRep, ← mul_assoc, mul_comm (chiP x), discCut_mul_chiP]

/-- **Each disc block is of class `H^{4+m,0}`** when `f_u(x)` is on level `m + 1`. -/
theorem s2Reg_disc_up (m : ℕ) (x : (s2SecSc hu hA δ h0 hmono) m)
    (hxU : ‖(s2SecSc hu hA δ h0 hmono).toBase m x‖ < s2RegRad hu hA)
    (hfx : s2F jStd hu hA G δ h0 hmono ((s2SecSc hu hA δ h0 hmono).toBase m x) ∈
      range ((s2FibSc jStd hu hA δ h0 hmono).toBase (m + 1)))
    (i : Fin A.nd) (l : Fin (Module.finrank ℝ E2)) :
    ∃ w : H (2 + m + 2) (le_refl (0 : ℝ)), H.val w = H.val (x.1.1 (i, l)) := by
  obtain ⟨F, hF⟩ := s2Reg_blockEq hu hA G δ h0 hmono m x hxU hfx i
  obtain ⟨w, hw⟩ := ncFR_core (k := 2 + m) (by omega) (ncFR_hasMul m)
    (fun a j => s2Sgn u (A.center i) * Jc s2Rot a j)
    (isCxMat_sgnRot u (A.center i)) (s2RegG hu hA G δ h0 hmono m x.1 i)
    (s2RegGI hu hA G δ h0 hmono m x.1 i) (s2RegG_inv hu hA G δ h0 hmono m x.1 i)
    (s2RegG_inv' hu hA G δ h0 hmono m x.1 i) (fun l => incT δ h0 hmono m (x.1.1 (i, l))) F hF l
  exact ⟨w, hw⟩

/-- **The regularizing clause of Proposition 4.7 for `f_u` on the ball**: if `‖x‖ < s2RegRad`
and `f_u(x)` is of class `(3+m, δ_{m+1})` for `x` of class `(3+m, δ_m)`, then `x` is of class
`(4+m, δ_{m+1})`. -/
theorem s2Reg_regularizing (m : ℕ) (x : (s2SecSc hu hA δ h0 hmono) m)
    (hxU : ‖(s2SecSc hu hA δ h0 hmono).toBase m x‖ < s2RegRad hu hA)
    (hfx : s2F jStd hu hA G δ h0 hmono ((s2SecSc hu hA δ h0 hmono).toBase m x) ∈
      range ((s2FibSc jStd hu hA δ h0 hmono).toBase (m + 1))) :
    (s2SecSc hu hA δ h0 hmono).toBase m x ∈ range ((s2SecSc hu hA δ h0 hmono).toBase (m + 1)) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  choose w hw using fun il : Fin A.nd × Fin (Module.finrank ℝ E2) =>
    s2Reg_disc_up hu hA G δ h0 hmono m x hxU hfx il.1 il.2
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
    (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto hu A hA δ h0 hmono) (m + 1) _).2 ⟨z, ?_⟩
  rw [hz, s2Sec_coe_toBase]

/-- **Memoir Proposition 4.7, p. 102, in memoir form, on the ball of radius `s2RegRad`**: the
section `f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))` at a smooth centre `u` on `S²`, `J = jStd`, is
sc-smooth
and regularizing. -/
theorem prop_4_7_s2F_reg : Prop_4_7 (ball 0 (s2RegRad hu hA)) (s2F jStd hu hA G δ h0 hmono) :=
  ⟨ncLoc_isScSmooth (mapsTo_level_s2F jStd hu hA G δ h0 hmono)
      (contDiff_levelMap_s2F jStd hu hA G δ h0 hmono) isOpen_ball,
    fun m x hx hfx => s2Reg_regularizing hu hA G δ h0 hmono m x
      (by simpa [ScBanach.mem_lvlSet, Metric.mem_ball, dist_zero_right] using hx) hfx⟩

/-! ## 2. Propositions 4.23, 4.25 and 4.8 on the same ball -/

/-- `s2F` is sc-smooth on the ball of radius `s2RegRad`. -/
theorem isScSmooth_s2F_reg :
    IsScSmooth (ball 0 (s2RegRad hu hA)) (s2F jStd hu hA G δ h0 hmono) :=
  ncLoc_isScSmooth (mapsTo_level_s2F jStd hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F jStd hu hA G δ h0 hmono) isOpen_ball

variable {k : ℕ} (hk : ∀ y : sphere3.S, projK k y = P2 (u y))

include hk in
/-- **Proposition 4.23 (1) on the ball of radius `s2RegRad`**: index `2 + 2k`. -/
theorem s2_derivOpAt_reg (hδ : 0 < δ 0) {x : (s2SecSc hu hA δ h0 hmono) 1}
    (hx : x ∈ (s2SecSc hu hA δ h0 hmono).lvlSet (ball 0 (s2RegRad hu hA)) 1)
    (hsm : x ∈ (s2SecSc hu hA δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (isScSmooth_s2F_reg hu hA G δ h0 hmono) hx hsm) ∧
      scIndex (derivOpAt (isScSmooth_s2F_reg hu hA G δ h0 hmono) hx hsm) = 2 + 2 * k := by
  have hx' : x ∈ (s2SecSc hu hA δ h0 hmono).lvlSet (ball 0 (s2EtaRad jStd hu hA)) 1 := by
    have hx1 := hx
    rw [ScBanach.mem_lvlSet] at hx1 ⊢
    exact ball_subset_ball (s2RegRad_le_eta hu hA) hx1
  have hxu : x ∈ (s2SecSc hu hA δ h0 hmono).lvlSet univ 1 := mem_univ _
  have e1 := ncLoc_derivOpAt (mapsTo_level_s2F jStd hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F jStd hu hA G δ h0 hmono) isOpen_ball
    (isScSmooth_s2F_reg hu hA G δ h0 hmono) (isScSmooth_s2F jStd hu hA G δ h0 hmono) hx hxu hsm
  have e2 := ncLoc_derivOpAt (mapsTo_level_s2F jStd hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F jStd hu hA G δ h0 hmono) isOpen_ball
    (isScSmooth_s2F_eta hu hA G δ h0 hmono) (isScSmooth_s2F jStd hu hA G δ h0 hmono) hx' hxu hsm
  rw [e1, ← e2]
  exact s2_derivOpAt_eta hu hA G δ h0 hmono hk hδ hx' hsm

include hk in
/-- **Memoir Proposition 4.23, p. 118, on the ball of radius `s2RegRad`**, with index `2 + 2k`
in bullet (1). -/
theorem prop_4_23_s2F_reg (hδ : 0 < δ 0) :
    Prop_4_23 (ball 0 (s2RegRad hu hA)) (s2F jStd hu hA G δ h0 hmono) ⊥ ⊤
      (isScSmooth_s2F_reg hu hA G δ h0 hmono) := by
  refine ⟨⟨fun x hx hs => (s2_derivOpAt_reg hu hA G δ h0 hmono hk hδ hx hs).1,
    fun x hx hs x' hx' hs' => ?_⟩,
    ncLoc_prop_4_23_2 (contDiff_levelMap_s2F jStd hu hA G δ h0 hmono),
    ncLoc_prop_4_23_3_of (mapsTo_level_s2F jStd hu hA G δ h0 hmono)
      (contDiff_levelMap_s2F jStd hu hA G δ h0 hmono) isOpen_ball
      (fun m p₀ hp hsm => s2_fderiv_isFredholm_eta hu hA G δ h0 hmono hk hδ m p₀
        (ball_subset_ball (s2RegRad_le_eta hu hA) hp) hsm)⟩
  rw [(s2_derivOpAt_reg hu hA G δ h0 hmono hk hδ hx hs).2,
    (s2_derivOpAt_reg hu hA G δ h0 hmono hk hδ hx' hs').2]

/-- **Memoir Proposition 4.25, p. 121, on the ball of radius `s2RegRad`.** -/
theorem prop_4_25_s2F_reg :
    Prop_4_25 (ball 0 (s2RegRad hu hA)) (s2F jStd hu hA G δ h0 hmono) ⊥ ⊤ :=
  ncLoc_prop_4_25 (mapsTo_level_s2F jStd hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F jStd hu hA G δ h0 hmono) isOpen_ball
    (prop_4_25_s2F jStd hu hA G δ h0 hmono)

include hk in
/-- **Memoir Proposition 4.8, p. 104, on the ball of radius `s2RegRad`**, through memoir
Proposition 4.26. -/
theorem prop_4_8_s2F_reg (hδ : 0 < δ 0) :
    Prop_4_8 (ball 0 (s2RegRad hu hA)) (s2F jStd hu hA G δ h0 hmono) :=
  ncLoc_prop_4_8 isOpen_ball (mem_ball_self (s2RegRad_pos hu hA))
    (isScSmooth_s2F_reg hu hA G δ h0 hmono) (prop_4_23_s2F_reg hu hA G δ h0 hmono hk hδ)
    (prop_4_25_s2F_reg hu hA G δ h0 hmono)

end Reg

/-! ## 3. At `u_d`, and the witness -/

section Pow

variable {d : ℕ} (hd : d ≠ 0) {A : SectionAtlas (E := E2) sphere3 (S2Deg.powS d)}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Memoir Proposition 4.7, p. 102, at `u_d`, on the ball of radius `s2RegRad`.** -/
theorem prop_4_7_s2F_reg_powS :
    Prop_4_7 (ball 0 (s2RegRad (S2Deg.contMDiff_powS d hd) hA))
      (s2F jStd (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono) :=
  prop_4_7_s2F_reg _ hA G δ h0 hmono

/-- **Proposition 4.23 (1) at `u_d` on the ball of radius `s2RegRad`**: index `2 + 4d`. -/
theorem s2_derivOpAt_reg_powS (hδ : 0 < δ 0)
    {x : (s2SecSc (S2Deg.contMDiff_powS d hd) hA δ h0 hmono) 1}
    (hx : x ∈ (s2SecSc (S2Deg.contMDiff_powS d hd) hA δ h0 hmono).lvlSet
      (ball 0 (s2RegRad (S2Deg.contMDiff_powS d hd) hA)) 1)
    (hsm : x ∈ (s2SecSc (S2Deg.contMDiff_powS d hd) hA δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (isScSmooth_s2F_reg (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono)
        hx hsm) ∧
      scIndex (derivOpAt (isScSmooth_s2F_reg (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono)
        hx hsm) = 2 + 4 * d := by
  obtain ⟨h1, h2⟩ := s2_derivOpAt_reg (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono
    (S2Deg.projK_powS d hd) hδ hx hsm
  refine ⟨h1, h2.trans ?_⟩
  push_cast
  ring

/-- **The statements hold together and are not vacuous**: for every `d ≥ 1` an atlas of `u_d`
with discs in the charts and glue data exist, and with `δ_n = n + 1`, on a ball of positive
radius, `f_{u_d}` (`J = jStd`) satisfies Proposition 4.7, Proposition 4.23 (index `2 + 4d` at
every smooth point of the ball), Proposition 4.25 and Proposition 4.8; the centre `0` lies in the
ball and `f_{u_d}(0) = 0`. -/
theorem prop_4_7_s2F_reg_powS_witness (d : ℕ) (hd : d ≠ 0) :
    ∃ (A : SectionAtlas (E := E2) sphere3 (S2Deg.powS d)) (hA : DiscsInCharts A)
      (G : GlueData A),
      0 < s2RegRad (S2Deg.contMDiff_powS d hd) hA ∧
      s2F jStd (S2Deg.contMDiff_powS d hd) hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono 0 = 0 ∧
      Prop_4_7 (ball 0 (s2RegRad (S2Deg.contMDiff_powS d hd) hA))
        (s2F jStd (S2Deg.contMDiff_powS d hd) hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) ∧
      Prop_4_23 (ball 0 (s2RegRad (S2Deg.contMDiff_powS d hd) hA))
        (s2F jStd (S2Deg.contMDiff_powS d hd) hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) ⊥ ⊤
        (isScSmooth_s2F_reg (S2Deg.contMDiff_powS d hd) hA G _ _ _) ∧
      (∀ (x : (s2SecSc (S2Deg.contMDiff_powS d hd) hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 1)
        (hx : x ∈ (s2SecSc (S2Deg.contMDiff_powS d hd) hA s2EtaW8 s2EtaW8_nonneg
          s2EtaW8_mono).lvlSet (ball 0 (s2RegRad (S2Deg.contMDiff_powS d hd) hA)) 1)
        (hs : x ∈ (s2SecSc (S2Deg.contMDiff_powS d hd) hA s2EtaW8 s2EtaW8_nonneg
          s2EtaW8_mono).smoothLvl 1),
        scIndex (derivOpAt (isScSmooth_s2F_reg (S2Deg.contMDiff_powS d hd) hA G _ _ _) hx hs)
          = 2 + 4 * d) ∧
      Prop_4_25 (ball 0 (s2RegRad (S2Deg.contMDiff_powS d hd) hA))
        (s2F jStd (S2Deg.contMDiff_powS d hd) hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) ⊥ ⊤ ∧
      Prop_4_8 (ball 0 (s2RegRad (S2Deg.contMDiff_powS d hd) hA))
        (s2F jStd (S2Deg.contMDiff_powS d hd) hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) := by
  obtain ⟨A, hA⟩ := S2Deg.exists_powAtlas hd
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  have hδ : 0 < s2EtaW8 0 := by norm_num [s2EtaW8]
  exact ⟨A, hA, G, s2RegRad_pos _ hA, s2F_powS_zero hd hA G _ _ _,
    prop_4_7_s2F_reg_powS hd hA G _ _ _,
    prop_4_23_s2F_reg _ hA G _ _ _ (S2Deg.projK_powS d hd) hδ,
    fun x hx hs => (s2_derivOpAt_reg_powS hd hA G _ _ _ hδ hx hs).2,
    prop_4_25_s2F_reg _ hA G _ _ _,
    prop_4_8_s2F_reg _ hA G _ _ _ (S2Deg.projK_powS d hd) hδ⟩

end Pow

end S2DegLin

end GWMemoir
