import GWMemoir.NcNeckSecFilled

/-!
# The filled section at `a = 0` for every section of class `(3, δ₀)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2–§4.3: (4.2) (p. 102)
and (4.18) (p. 116), for the data of `GWMemoir.NcNeckSecBase` (the centre `u = u_c + u_n`, with
`u_n` nonconstant near the node).

`NcNeckSecData.fS_zero_rep` reads `f̃(0, η)` as the section `G(η)` at every continuous `η` with a
representative which is differentiable at every point.  A section of class `(3, δ₀)` need not be
differentiable at the nodal points (in the coordinate `z` of a nodal disc, `η - η(0)` is of order
`|z|^{δ₀/2π}` only, with `δ₀ < 2π`).  It is differentiable at every point where the
representatives look at it: on the discs `r² < 1/8` of the atlas (`H³ ⊂ C¹`, `exists_discC1`)
and on the necks `s > s₀` (`neck_C1`).  The forms are read through these representatives only,
so two forms which agree at the points where `η` is differentiable have the same representatives.

* `ncNeckZero_mdiff_disc`, `ncNeckZero_mdiff_neck`: a continuous section with a representative
  is differentiable at the points of the discs `r² < 1/8` and of the necks `s > s₀`, `t ∈ (0, 1)`.
* **`ncNeckZero_isFormRep_congr`**: if `ξ` and `ξ'` agree at every point where `η` is
  differentiable, a representative of `ξ` is one of `ξ'`.
* **`ncNeckZero_isFormRep_lin`**: the linearization `D(v + M_c v) + K_{−Z_c} v` represents
  `½ (C dη + J₀ C dη j)`, `C = 1 + c`, at every continuous `η` with representative `v`
  (`ncNeck_isFormRep_lin` without the differentiability at every point).
* **`NcNeckSecData.fS_zero_rep_cont`**: **at `a = 0`, `f̃(0, η)` represents `G(η)` at every
  continuous section `η` with a representative**, that is at every `η ∈ H^{3,δ₀}_c` (class
  `(3, δ₀)` at the nodal points, `H³_loc` elsewhere).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open NcNodeData (ncDerdC ncDerZC ncDerZC_apply ncDer_dForm_mul ncDer_projF_apply)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. Differentiability where the representatives look -/

section Good

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) 0}

/-- A continuous section with a representative is differentiable on the discs `r² < 1/8`. -/
theorem ncNeckZero_mdiff_disc (hc : IsContSection (fun _ => q) η) (hr : IsRep η v)
    (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ discD) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η (twoSpheres.discPt (A.center i) (A.ε i) p) := by
  have hu : ∀ x, (fun _ : twoSpheres.S => q) x = q := fun _ => rfl
  have hηc := continuous_of_isContSection hu hc
  exact (formDiscRep_dForm twoSpheres_chartsOnto hu
    (fun k => (exists_discC1 twoSpheres_chartsOnto hu hηc hr i k).some) hp).1

/-- A continuous section with a representative is differentiable on the necks `s > s₀`,
`t ∈ (0, 1)`. -/
theorem ncNeckZero_mdiff_neck (hc : IsContSection (fun _ => q) η) (hr : IsRep η v)
    (j : Fin A.nn) {x : ℝ × ℝ} (hx : x ∈ neckU A j 0) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η (twoSpheres.polar (A.hol j) x) := by
  obtain ⟨Vs, Vt, -, -, hV⟩ := neck_C1 hc hr j 0
  exact (mdifferentiableAt_of_polar (A.isHol j) (A.neck_chart j x hx.1.le).1
    (hV x hx).differentiableAt).1

/-- **The representatives of a form see it only where `η` is differentiable**: for a continuous
section `η` with a representative, if `ξ` and `ξ'` agree at every point where `η` is
differentiable, a representative of `ξ` is one of `ξ'`. -/
theorem ncNeckZero_isFormRep_congr (hc : IsContSection (fun _ => q) η) (hr : IsRep η v)
    {ξ ξ' : Form E twoSpheres}
    (h : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η y → ξ y = ξ' y)
    {w : (fibreBlocks A δ h0 hmono) 0} (hw : IsFormRep ξ w) : IsFormRep ξ' w := by
  refine ⟨fun i d k => (hw.1 i d k).trans ?_, fun j k => (hw.2 j k).trans ?_⟩
  · filter_upwards [ae_disc_or_ext] with p hp
    rcases hp with ⟨-, hpD | hpE⟩
    · simp only [formDiscRep, formAt, h _ (ncNeckZero_mdiff_disc hc hr i hpD)]
    · simp only [formDiscRep, discCut_eq_zero (not_mem_closedDisc_of_extD hpE), zero_mul]
  · filter_upwards [ae_fst_ne (A.s0 j), ae_openStrip] with x hx1 hxS
    have hx2 : x.2 ∈ Ioo (0 : ℝ) 1 := hxS.2
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · simp only [formNeckRep, Real.smoothTransition.zero_of_nonpos (by linarith :
        x.1 - A.s0 j ≤ 0), zero_mul]
    · have hxU : x ∈ neckU A j 0 := ⟨hgt, by simpa using hx2.1, by simpa using hx2.2⟩
      simp only [formNeckRep, NodalSurface.formInPolar, h _ (ncNeckZero_mdiff_neck hc hr j hxU)]

end Good

/-! ## 2. The linearization at every section of class `(3, δ₀)` -/

section Lin

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (J : AlmostComplexStructure E Q) (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hA : IsStdNeck A)
  (hδ : ∀ m, δ m < 2 * Real.pi) {c : twoSpheres.S → E →L[ℝ] E} (hc : NcNeckMat c)

include hc in
/-- `ξ ↦ ½ (C dξ + J₀ C dξ j)` splits as `D((1 + c)ξ) − Z_c ξ` at every point where the
section is differentiable. -/
lemma ncNeckZero_projF_frame_at {η : Section E twoSpheres} {y : twoSpheres.S}
    (hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η y) :
    (projF (J.J q) (dForm (η + fun y => c y (η y))) +
        ncFrZerForm (-ncDerZC (J.J q) c) η) y =
      projF (J.J q) (fun y => (ContinuousLinearMap.id ℝ E + c y).comp (dForm η y)) y := by
  have hcd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => c y (η y)) y :=
    ((hc.1.mdifferentiable (by simp)) y).clm_apply hd
  have hadd : dForm (X := twoSpheres) (η + fun y => c y (η y)) y =
      dForm (X := twoSpheres) η y + dForm (X := twoSpheres) (fun y => c y (η y)) y :=
    mfderiv_add hd hcd
  have hpr := ncDer_dForm_mul hc.1 hd
  ext w
  simp only [Pi.add_apply, ncDer_projF_apply, hadd, hpr, ncFrZerForm, Pi.neg_apply,
    _root_.neg_apply, ncDerZC_apply, ContinuousLinearMap.comp_apply, _root_.add_apply,
    _root_.smul_apply, map_add, ContinuousLinearMap.id_apply]
  module

include hsm hA in
/-- **The linearization on representatives, for every section of class `(3, δ₀)`**: for a
continuous section `η` with representative `v`, `D(v + M_c v) + K_{−Z_c} v` represents
`½ (C dη + J₀ C dη j)`, `C = 1 + c`. -/
theorem ncNeckZero_isFormRep_lin {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) 0}
    (hη : IsContSection (fun _ => q) η) (hr : IsRep η v) :
    IsFormRep (projF (J.J q) (fun y => (ContinuousLinearMap.id ℝ E + c y).comp (dForm η y)))
      (linOpN twoSpheres_chartsOnto G δ h0 hmono (J.J q)
          (v + ncNeckMulL A δ h0 hmono hδ hc 0 v) +
        ncNeckZerB A δ h0 hmono hδ (ncNeckZ_neg (ncNeck_ZC_ncNeckZ hA hsm (J.J q) hc.1)) v) :=
  ncNeckZero_isFormRep_congr hη hr (fun _ hy => ncNeckZero_projF_frame_at J hc hy)
    ((ncNeck_isFormRep_linOp_mul (J := J) (G := G) (δ := δ) (h0 := h0) (hmono := hmono)
      (hδ := hδ) (hc := hc) hsm hA hη hr).add (ncNeck_isFormRep_zer hr))

end Lin

/-! ## 3. The filled section at `a = 0` -/

namespace NcNeckSecData

variable {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (S : NcNeckSecData E A)
  (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG

/-- At a point where `η` is differentiable, `G(η)` is
`½ (C dη + J₀ C dη j) + Ñ_c(η) + ½ (C du_n + J₀ C du_n j)`. -/
lemma Gs_eq_at {η : Section E twoSpheres} {y : twoSpheres.S}
    (hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η y) :
    (projF S.J0 (fun y => (ContinuousLinearMap.id ℝ E + S.c y).comp (dForm η y)) +
        (S.N.Nform η + projF S.J0 (fun y => (ContinuousLinearMap.id ℝ E + S.c y).comp
          (dForm S.un y)))) y = S.Gs η y := by
  have hun : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) S.un y :=
    (S.un_smooth y).mdifferentiableAt (by simp)
  have hdf : dForm (η + S.un) y = dForm η y + dForm S.un y := mfderiv_add hd hun
  have e : projF S.J0 (fun y => (ContinuousLinearMap.id ℝ E + S.c y).comp (dForm η y)) +
      (S.N.Nform η + projF S.J0 (fun y => (ContinuousLinearMap.id ℝ E + S.c y).comp
        (dForm S.un y))) = S.N.G η + projF S.J0 (fun y => (ContinuousLinearMap.id ℝ E +
          S.c y).comp (dForm η y + dForm S.un y)) - projF S.J0 (dForm η) := by
    rw [S.projF_frame_add, NcNodeData.Nform]
    abel
  rw [e, S.Gs_eq]
  simp only [Pi.add_apply, Pi.sub_apply, ncDer_projF_apply, hdf]

/-- **At `a = 0`, `f̃(0, η)` represents the section `G(η)`** of `GWMemoir.NcNeckSecBase` for
every continuous section `η` with representative `x`, that is for every `η` of class `(3, δ₀)`
at the nodal points and `H³_loc` elsewhere. -/
theorem fS_zero_rep_cont {η : Section E twoSpheres}
    (hc : IsContSection (fun _ : twoSpheres.S => (0 : E)) η) (x : SE 0) (hr : IsRep η x.1) :
    IsFormRep (S.Gs η) (S.fS hsm G δ h0 hmono hA hδ hδ0 hG ((0 : ℂ), x)).1 := by
  have h1 : IsFormRep (projF S.J0 (fun y => (ContinuousLinearMap.id ℝ E + S.c y).comp
      (dForm η y))) (S.fam hsm G δ h0 hmono hA hδ hδ0 hG 0 0 x).1 := by
    rw [fam, ncSecFam_zero_val]
    exact ncNeckZero_isFormRep_lin S.N.D.acs hsm G δ h0 hmono hA hδ S.c_mat hc hr
  have h2 := S.N.nS_rep hsm G δ h0 hmono hA hδ hδ0 hG hc x hr
  have h3 := S.gN_rep hsm G δ h0 hmono hA hδ hδ0 hG
  exact ncNeckZero_isFormRep_congr hc hr (fun _ hy => S.Gs_eq_at hy) (h1.add (h2.add h3))

end NcNeckSecData

end GWMemoir
