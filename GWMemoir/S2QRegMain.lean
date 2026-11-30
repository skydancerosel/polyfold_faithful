import GWMemoir.S2QRegEq
import GWMemoir.S2QProd

/-!
# Propositions 4.7 and 4.25 for `f_u` at a smooth centre `u : S² → Q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102)
and Proposition 4.25 (p. 121), in memoir form (`GWMemoir.FilledSection`, `A = 0`, `H` the section
space) for `f_u` (`GWMemoir.S2Q.qF`, (4.2), p. 102) at a smooth `u : S² → Q`, for a
finite-dimensional target `Q` with a smooth almost complex structure `J` and a local addition `L`,
on the ball of radius `qRegRad`.

The regularity of Proposition 4.7 is the difference-quotient argument `GWMemoir.ncFR_core`
applied in each disc to the frame-changed frozen equation `GWMemoir.S2Q.q_reg_blockEq`, with the
constant complex matrix `J₀ = b K_c` (`K_c` the chart reading of `J` at the image of the centre of
the disc).  The frame `Ψ = ½ (1 − K_c K)` is invertible on the discs of an atlas with
`QFrameGood`, and such an atlas exists for every smooth `u`, `J`, `L`
(`GWMemoir.S2Q.exists_sectionAtlas_frameGood`).

* `q_chiP_mul_of_mem`, `q_reg_disc_up`, **`q_regularizing`**;
* **`prop_4_7_qF_reg`**, `isScSmooth_qF_reg`, **`prop_4_25_qF_reg`**: on the ball, for an atlas
  with `QFrameGood`;
* **`q_reg_memoir`**, `q_reg_memoir_zero`: for every smooth `u`, `J`, `L` an atlas with discs in
  the charts, `QFrameGood` and glue data exist, and for every weight sequence Propositions 4.7
  and 4.25 hold together for `f_u` on a ball of positive radius (with `f_u(0) = 0` when
  `∂̄_J u = 0`);
* **`q_reg_memoir_Q4`**: the same at the centre `u = (id, c) : S² → S² × S²`, `J = j ⊕ j`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

open S2DegLin (s2ChSgn)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

section Reg

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) {u : sphere3.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
  {A : SectionAtlas (E := E) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hF : QFrameGood J u A)

include hu in
variable {δ h0 hmono} in
/-- On `sphere3` at a smooth centre `u` every section has `v = χ v` on its disc blocks. -/
lemma q_chiP_mul_of_mem {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono)
    (jk : Fin A.nd × Fin (Module.finrank ℝ E)) :
    idCC.compMul chiP (H.val (v.1 jk)) = H.val (v.1 jk) := by
  rw [q_sectionSpace_eq hu A δ h0 hmono] at hv
  obtain ⟨η, -, -, hr⟩ := hv
  obtain ⟨i, k⟩ := jk
  refine Lp.ext ?_
  filter_upwards [idCC.coeFn_compMul contDiff_chiP.continuous tsupport_chiP (H.val (v.1 (i, k))),
    hr.1 i k] with x h1 h2
  rw [h1]
  change chiP x * H.val (discBlock v i k) x = H.val (discBlock v i k) x
  rw [h2, discRep, ← mul_assoc, mul_comm (chiP x), discCut_mul_chiP]

/-! ## 1. The regularizing clause -/

include hF in
/-- **Each disc block is of class `H^{4+m,0}`** when `f_u(x)` is on level `m + 1`. -/
theorem q_reg_disc_up (m : ℕ) (x : (qSecSc hu hA δ h0 hmono) m)
    (hxU : ‖(qSecSc hu hA δ h0 hmono).toBase m x‖ < qRegRad J L hu hA)
    (hfx : qF J L hu hA G δ h0 hmono ((qSecSc hu hA δ h0 hmono).toBase m x) ∈
      range ((qFibSc J hu hA δ h0 hmono).toBase (m + 1)))
    (i : Fin A.nd) (l : Fin (Module.finrank ℝ E)) :
    ∃ w : H (2 + m + 2) (le_refl (0 : ℝ)), H.val w = H.val (x.1.1 (i, l)) := by
  obtain ⟨F, hF'⟩ := q_reg_blockEq J L hu hA G δ h0 hmono m x hxU hfx i
  obtain ⟨w, hw⟩ := ncFR_core (k := 2 + m) (by omega) (ncFR_hasMul m)
    (fun a j => s2ChSgn (A.center i) * Jc (qKc J u (A.center i) (A.ε i)) a j)
    (isCxMat_qKc (qRegEps_pos J L hu hA) (qRegEps_spec J L hu hA i))
    (qRegGJ J L hu hA G δ h0 hmono m x.1 i)
    (qRegGJI J L hu hA G δ h0 hmono hF m x.1 i)
    (qRegGJ_inv J L hu hA G δ h0 hmono hF m x.1 i)
    (qRegGJ_inv' J L hu hA G δ h0 hmono hF m x.1 i)
    (fun l => incT δ h0 hmono m (x.1.1 (i, l))) F hF' l
  exact ⟨w, hw⟩

include hF in
/-- **The regularizing clause of Proposition 4.7 for `f_u` on the ball**: if `‖x‖ < qRegRad`
and `f_u(x)` is of class `(3+m, δ_{m+1})` for `x` of class `(3+m, δ_m)`, then `x` is of class
`(4+m, δ_{m+1})`. -/
theorem q_regularizing (m : ℕ) (x : (qSecSc hu hA δ h0 hmono) m)
    (hxU : ‖(qSecSc hu hA δ h0 hmono).toBase m x‖ < qRegRad J L hu hA)
    (hfx : qF J L hu hA G δ h0 hmono ((qSecSc hu hA δ h0 hmono).toBase m x) ∈
      range ((qFibSc J hu hA δ h0 hmono).toBase (m + 1))) :
    (qSecSc hu hA δ h0 hmono).toBase m x ∈
      range ((qSecSc hu hA δ h0 hmono).toBase (m + 1)) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  choose w hw using fun il : Fin A.nd × Fin (Module.finrank ℝ E) =>
    q_reg_disc_up J L hu hA G δ h0 hmono hF m x hxU hfx il.1 il.2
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
    have hc := q_chiP_mul_of_mem hu hξ0 (i, l)
    rw [val_blocks_toBase] at hc
    rw [val_blocks_toBase, val_blocks_toBase, ← hc]
    change H.val (idCC.op (2 + m + 2) (le_refl 0) contDiff_chiP tsupport_chiP hd (w (i, l))) = _
    rw [ChartChange.val_op contDiff_chiP tsupport_chiP hd _, hw (i, l)]
  refine (mem_range_toBase_ofSubspace (blocks A δ h0 hmono)
    (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto hu A hA δ h0 hmono) (m + 1) _).2
      ⟨z, ?_⟩
  rw [hz, qSec_coe_toBase]

include hF in
/-- **Memoir Proposition 4.7, p. 102, in memoir form, on the ball of radius `qRegRad`**: the
section `f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))` at a smooth centre `u : S² → Q`, for an atlas
with `QFrameGood`, is sc-smooth and regularizing. -/
theorem prop_4_7_qF_reg :
    Prop_4_7 (ball 0 (qRegRad J L hu hA)) (qF J L hu hA G δ h0 hmono) :=
  ⟨ncLoc_isScSmooth (mapsTo_level_qF J L hu hA G δ h0 hmono)
      (contDiff_levelMap_qF J L hu hA G δ h0 hmono) isOpen_ball,
    fun m x hx hfx => q_regularizing J L hu hA G δ h0 hmono hF m x
      (by simpa [ScBanach.mem_lvlSet, Metric.mem_ball, dist_zero_right] using hx) hfx⟩

/-! ## 2. Proposition 4.25 on the same ball -/

/-- `qF` is sc-smooth on the ball of radius `qRegRad`. -/
theorem isScSmooth_qF_reg :
    IsScSmooth (ball 0 (qRegRad J L hu hA)) (qF J L hu hA G δ h0 hmono) :=
  ncLoc_isScSmooth (mapsTo_level_qF J L hu hA G δ h0 hmono)
    (contDiff_levelMap_qF J L hu hA G δ h0 hmono) isOpen_ball

/-- **Memoir Proposition 4.25, p. 121, on the ball of radius `qRegRad`.** -/
theorem prop_4_25_qF_reg :
    Prop_4_25 (ball 0 (qRegRad J L hu hA)) (qF J L hu hA G δ h0 hmono) ⊥ ⊤ :=
  ncLoc_prop_4_25 (mapsTo_level_qF J L hu hA G δ h0 hmono)
    (contDiff_levelMap_qF J L hu hA G δ h0 hmono) isOpen_ball
    (prop_4_25_qF J L hu hA G δ h0 hmono)

end Reg

/-! ## 3. The statements in memoir form -/

section Memoir

variable {u : sphere3.S → Q} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-- **Propositions 4.7 and 4.25 for `f_u` at a smooth centre `u : S² → Q`**: for every almost
complex structure `J` and every local addition `L` of `Q` there are an atlas at `u` with discs in
the charts of `Q`, on whose discs `K + K_c` is invertible (`QFrameGood`), and glue data such that,
for every weight sequence, on a ball of positive radius of `H^{3,δ₀}_c(S², u*TQ)`: every point
represents a continuous section `η` and the map takes it to the representative of
`f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))`; the map satisfies Proposition 4.7 and
Proposition 4.25 there. -/
theorem q_reg_memoir (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) :
    ∃ (A : SectionAtlas (E := E) sphere3 u) (hA : DiscsInCharts A) (_ : GlueData A),
      QFrameGood J u A ∧
      ∃ r > 0, ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ),
        ∃ F : (qSecSc hu hA δ h0 hmono) 0 → (qFibSc J hu hA δ h0 hmono) 0,
          (∀ x ∈ ball (0 : (qSecSc hu hA δ h0 hmono) 0) r, ∃ η : Section E sphere3,
            IsContSection u η ∧ IsRep η x.1 ∧ IsFormRep (qFu J L u η) (F x).1) ∧
          Prop_4_7 (ball 0 r) F ∧ Prop_4_25 (ball 0 r) F ⊥ ⊤ := by
  obtain ⟨A, hA, hF⟩ := exists_sectionAtlas_frameGood (E := E) (J := J) hu
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  refine ⟨A, hA, G, hF, qRegRad J L hu hA, qRegRad_pos J L hu hA, fun δ h0 hmono =>
    ⟨qF J L hu hA G δ h0 hmono, fun x hx => qF_exists_rep_ball J L hu hA G δ h0 hmono
      (ball_subset_ball (qRegRad_le_rad J L hu hA) hx),
      prop_4_7_qF_reg J L hu hA G δ h0 hmono hF, prop_4_25_qF_reg J L hu hA G δ h0 hmono⟩⟩

/-- **The same at a `J`-holomorphic centre**, with `f_u(0) = 0`. -/
theorem q_reg_memoir_zero (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)
    (hz : sphere3.dbar J u = 0) :
    ∃ (A : SectionAtlas (E := E) sphere3 u) (hA : DiscsInCharts A) (_ : GlueData A),
      QFrameGood J u A ∧
      ∃ r > 0, ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ),
        ∃ F : (qSecSc hu hA δ h0 hmono) 0 → (qFibSc J hu hA δ h0 hmono) 0,
          F 0 = 0 ∧
          (∀ x ∈ ball (0 : (qSecSc hu hA δ h0 hmono) 0) r, ∃ η : Section E sphere3,
            IsContSection u η ∧ IsRep η x.1 ∧ IsFormRep (qFu J L u η) (F x).1) ∧
          Prop_4_7 (ball 0 r) F ∧ Prop_4_25 (ball 0 r) F ⊥ ⊤ := by
  obtain ⟨A, hA, hF⟩ := exists_sectionAtlas_frameGood (E := E) (J := J) hu
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  refine ⟨A, hA, G, hF, qRegRad J L hu hA, qRegRad_pos J L hu hA, fun δ h0 hmono =>
    ⟨qF J L hu hA G δ h0 hmono, qF_zero J L hu hA G δ h0 hmono hz,
      fun x hx => qF_exists_rep_ball J L hu hA G δ h0 hmono
        (ball_subset_ball (qRegRad_le_rad J L hu hA) hx),
      prop_4_7_qF_reg J L hu hA G δ h0 hmono hF, prop_4_25_qF_reg J L hu hA G δ h0 hmono⟩⟩

end Memoir

/-! ## 4. The witness on `S² × S²` -/

/-- **Propositions 4.7 and 4.25 at `u = (id, c) : S² → S² × S²`**, `J = j ⊕ j`: the image of `u`
lies in no single chart of `S² × S²`; an atlas at `u` with discs in the charts, `QFrameGood` and
glue data exist such that, for every weight sequence, on a ball of positive radius the map
represents `f_u`, vanishes at `0`, and satisfies Propositions 4.7 and 4.25. -/
theorem q_reg_memoir_Q4 (c : S2) :
    (∀ x : Q4, ¬ range (u4 c) ⊆ (chartAt E4 x).source) ∧
    ∃ (A : SectionAtlas (E := E4) sphere3 (u4 c)) (hA : DiscsInCharts A) (_ : GlueData A),
      QFrameGood q4J (u4 c) A ∧
      ∃ r > 0, ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ),
        ∃ F : (qSecSc (contMDiff_u4 c) hA δ h0 hmono) 0 →
            (qFibSc q4J (contMDiff_u4 c) hA δ h0 hmono) 0,
          F 0 = 0 ∧
          (∀ x ∈ ball (0 : (qSecSc (contMDiff_u4 c) hA δ h0 hmono) 0) r,
            ∃ η : Section E4 sphere3, IsContSection (u4 c) η ∧ IsRep η x.1 ∧
              IsFormRep (qFu q4J q4LocalAddition (u4 c) η) (F x).1) ∧
          Prop_4_7 (ball 0 r) F ∧ Prop_4_25 (ball 0 r) F ⊥ ⊤ :=
  ⟨u4_range_not_chart c,
    q_reg_memoir_zero (contMDiff_u4 c) q4J q4LocalAddition (dbar_u4 c)⟩

end S2Q

end GWMemoir
