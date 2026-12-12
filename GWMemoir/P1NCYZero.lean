import GWMemoir.P1NCYForm

/-!
# The identities of the patching of the filled section on `a = 0`, and the first identity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.23 (p. 118) and 4.25 (p. 121), for genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`,
for the filled section `f̃ = p1ncbFill e` of the chart of a stratum `D_{ij}` and the patching data
of `GWMemoir.P1NCTFill`.

The sc⁺-operators of the two identities are the remainders of the operator `D' = p1ncoD N`
along `u₀` (`GWMemoir.P1NCRgOp`), for the data `N = p1ncyN` of `GWMemoir.p1ncl_nonempty_data`:

* `K₁ = T₁ R₁ − Q₁ D'` with `T₁ = D f_{id}(0)` (`p1ncyK1`), sc⁺ by `GWMemoir.p1ncq_raise1`;
* `K₂ = D R₂ − Q₂ D'` (`p1ncyK2`), sc⁺ by `GWMemoir.p1ncq_raise2`.

## The identities on `a = 0`

* **`p1ncy_I1_zero`**: `qF(R₁ x) = Q₁ f̃(0, x) + K₁ x` on the ball of radius `p1ncbRad`.  In the
  representatives this is the identity of forms `GWMemoir.p1ncy_main_form`: where `χ₄ ≠ 0`
  nearby, `f_{u₀}` and `qFu` are linear and equal to their linearizations, so the remainder of
  the cut-off is the Leibniz term `T₁ R₁ − Q₁ D'` exactly;
* **`p1ncy_I2_zero`**: `T₀(R₂ x) = Q₂ f̃(0, x) + K₂ x` on the ball: `Q₂ f̃(0, x) = Q₂ D' x`,
  by `GWMemoir.p1ncy_node_form`.

## The first identity

* **`p1ncy_glue1`**: `P1NCTGlue1 e` for every `e`: the part of the gluing parameter has no disc
  blocks (`GWMemoir.p1ncd_glue_isFar`), and `Q₁` only reads the disc blocks;
* **`p1ncy_I1`**: `P1NCTI1 e` for every `e`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The linearization at the identity of `S²` in the representatives -/

section T1

variable {B : SectionAtlas (E := E2) sphere3 ncMU} (hB : DiscsInCharts B) (G : GlueData B)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `formAt` of the form `y ↦ ½ p1ncoTwS ξ y y` in the chart `ψ_z` is `½ p1ncoTwS ξ z`. -/
lemma p1ncy_twS_formAt (ξ : Section E2 sphere3) {z y : S2}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    formAt ncMU z (fun y' => (1 / 2 : ℝ) • p1ncoTwS ξ y' y') y =
      (1 / 2 : ℝ) • p1ncoTwS ξ z y := by
  have hch := p1ncoTwS_change ξ (mem_extChartAt_source (I := 𝓘(ℝ, E2)) y) hy
  ext1 w
  change tangentCoordChange 𝓘(ℝ, E2) y z y (((1 / 2 : ℝ) • p1ncoTwS ξ y y)
    (tangentCoordChange 𝓘(ℝ, E2) z y y w)) = _
  have h2 := congrArg (fun S : E2 →L[ℝ] E2 => S (tangentCoordChange 𝓘(ℝ, E2) z y y w)) hch
  simp only [ContinuousLinearMap.comp_apply] at h2
  rw [smul_apply, map_smul, ← h2, s2_tcc_inv' z y hy]
  rfl

/-- **`D f_{id}(0)` on the representatives**: for a continuous section `ξ` with blocks `v`, the
disc blocks of `D f_{id}(0) v` represent the form `y ↦ ½ p1ncoTwS ξ y y`. -/
theorem p1ncy_s2DF_disc {ξ : Section E2 sphere3} (hc : IsContSection ncMU ξ)
    {v : (s2SecSc hB δ h0 hmono) 0} (hr : IsRep ξ v.1) (i : Fin B.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) :
    (H.val ((s2DF jStd hB G δ h0 hmono v).1.1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      formDiscRep B i d k (fun y' => (1 / 2 : ℝ) • p1ncoTwS ξ y' y') := by
  refine (p1ncq_s2DF_disc hB G δ h0 hmono hc hr i d k).trans (EventuallyEq.of_eq ?_)
  funext p
  unfold formDiscRep
  rw [p1ncy_twS_formAt ξ (discPt_mem_source sphere3_chartsOnto _ _ p)]

end T1

section Zero

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (G : GlueDataN A) (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0)
  (hs0 : ∀ j, 1 ≤ A.s0 j)

local notation "BB" => p1ncbAtlas hA hs0
local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "SE" => secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "FU" => p1ncgFib hA δ h0 hmono hG hδ hδ0
local notation "FB" => fibreBlocks (p1NAtlas A hA) δ h0 hmono
local notation "FBB" => fibreBlocks BB δ h0 hmono
local notation "SB" => S2Q.qSecSc contMDiff_ncMU (p1ncb_discsInCharts hA hs0) δ h0 hmono
local notation "FS" => S2Q.qFibSc jStd contMDiff_ncMU (p1ncb_discsInCharts hA hs0) δ h0 hmono
local notation "QF" => S2Q.qF jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0)
  (p1ncbGlue hA hs0) δ h0 hmono
local notation "RS" => p1ncbRS hA δ h0 hmono hD hs0
local notation "R2" => p1ncrR2 hA δ h0 hmono hD G hG hδ hδ0 hs0
local notation "Q1" => p1nctQ1 hA δ h0 hmono hG hδ hδ0 hs0
local notation "Q2" => p1ncrQ2 hA δ h0 hmono G hG hδ hδ0 hs0
local notation "FILL" => p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0
local notation "NN" => p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0
local notation "T1" => s2LinOp (p1ncb_discsInCharts hA hs0) (p1ncbGlue hA hs0) δ h0 hmono

/-! ## 2. The data of the operator along `u₀` and the two remainders -/

/-- The data of the operator `D' = p1ncoD` along `u₀` (`GWMemoir.p1ncl_nonempty_data`). -/
def p1ncyN : P1NCLData A := (p1ncl_nonempty_data hA ⟨G⟩).some

local notation "DU" => p1ncoD (p1ncyN hA G) hA δ h0 hmono hD hG hδ hδ0

/-- `T₁ R₁ − Q₁ D'`, with values in the fibre over the identity of `S²`. -/
def p1ncyK1op : ScOperator EU FS :=
  p1ncrSub ((T1).comp RS) ((Q1).comp (DU))

lemma p1ncyK1op_coe (x : EU 0) :
    ((p1ncyK1op hA δ h0 hmono hD G hG hδ hδ0 hs0 0 x).1 : FBB 0) =
      p1ncrSub ((p1ncrT1 hA δ h0 hmono hs0).comp RS)
        ((p1ncrQ1 hA δ h0 hmono hG hδ hδ0 hs0).comp (DU)) 0 x := rfl

include hδ0 in
/-- `T₁ R₁ − Q₁ D'` raises the level (`GWMemoir.p1ncq_raise1`). -/
lemma p1ncyK1op_raise : P1NCRRaise (p1ncyK1op hA δ h0 hmono hD G hG hδ hδ0 hs0) := by
  intro m x hx
  refine (mem_range_toBase_ofSubspace _ _ (m + 1) _).2 ?_
  rw [p1ncyK1op_coe]
  exact p1ncq_raise1 (p1ncyN hA G) hA δ h0 hmono hD hG hδ hδ0 hs0 m x hx

/-- **`K₁ = T₁ R₁ − Q₁ D'`** as an sc⁺-operator. -/
def p1ncyK1 : ScPlus EU FS :=
  p1ncrPlus _ (p1ncyK1op_raise hA δ h0 hmono hD G hG hδ hδ0 hs0)

/-- **`K₂ = D R₂ − Q₂ D'`** as an sc⁺-operator (`GWMemoir.p1ncq_raise2`). -/
def p1ncyK2 : ScPlus EU SF :=
  p1ncrPlus _ (p1ncq_raise2 (p1ncyN hA G) hA δ h0 hmono hD G hG hδ hδ0 hs0)

/-! ## 3. The identities on `a = 0` -/

/-- On `a = 0` the filled section is `p1ncsG N x`. -/
lemma p1ncy_fill_zero (e : SE 0) (x : EU 0) :
    FILL e ((0 : ℂ), x) = p1ncsG hA δ h0 hmono hD G hG hδ hδ0 hs0 NN x := by
  change p1ncsG hA δ h0 hmono hD G hG hδ hδ0 hs0 NN x +
    p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e ((0 : ℂ), x) = _
  rw [p1ncgGlue_zero, add_zero]

/-- **The first identity on `a = 0`**: `qF(R₁ x) = Q₁ f̃(0, x) + K₁ x` for
`‖x‖ < p1ncbRad`. -/
theorem p1ncy_I1_zero (e : SE 0) {x : EU 0} (hx : ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0) :
    QF (RS 0 x) = Q1 0 (FILL e ((0 : ℂ), x)) +
      (p1ncyK1 hA δ h0 hmono hD G hG hδ hδ0 hs0).toScOperator 0 x := by
  obtain ⟨hc, -, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  set η := p1NEta hA δ h0 hmono hD x with hη
  have hr' : IsRep (A := BB) (δ := δ) (h0 := h0) (hmono := hmono)
      (p1ncsDiscSec η) (RS 0 x).1 := p1ncbRSB_rep hA hs0 δ h0 hmono hr
  have hball : RS 0 x ∈
      ball (0 : SB 0) (S2Q.qRad contMDiff_ncMU (p1ncb_discsInCharts hA hs0) jStd p1NLoc) := by
    rw [mem_ball, dist_zero_right]; exact p1ncbRS_norm_lt hA δ h0 hmono hD hs0 hx
  have h1 := S2Q.qF_rep_ball jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0)
    (p1ncbGlue hA hs0) δ h0 hmono (p1ncb_cont hc) hball hr'
  have h2 := p1ncsG_rep hA δ h0 hmono hD G hG hδ hδ0 hs0
    (p1ncb_discPart hA δ h0 hmono hD hG hδ hδ0 hs0) hx
  have h3 := p1ncoForm_isFormRep (p1ncyN hA G) hA δ h0 hmono hc hr
  have h4 := p1nctQ1B_rep hA δ h0 hmono hs0 (h2.sub h3)
  have h5 : IsFormRep (A := BB) (δ := δ) (h0 := h0) (hmono := hmono)
      (fun y' => (1 / 2 : ℝ) • p1ncoTwS (p1ncsDiscSec η) y' y') (T1 0 (RS 0 x)).1 := by
    have e5 : ((T1 0 (RS 0 x)).1 : FBB 0) = p1ncrT1 hA δ h0 hmono hs0 0 (RS 0 x) := rfl
    rw [e5, p1ncq_T1_eq]
    exact ⟨fun i d k => p1ncy_s2DF_disc (p1ncb_discsInCharts hA hs0) (p1ncbGlue hA hs0) δ h0
      hmono (p1ncb_cont hc) hr' i d k, fun j _ => j.elim0⟩
  have h6 := h5.add h4
  rw [← p1ncy_main_form] at h6
  refine Subtype.ext (h1.unique ?_)
  convert h6 using 1
  have hK : (p1ncyK1 hA δ h0 hmono hD G hG hδ hδ0 hs0).toScOperator 0 x =
      p1ncyK1op hA δ h0 hmono hD G hG hδ hδ0 hs0 0 x := p1ncrPlus_toScOperator _ _ 0 x
  rw [p1ncy_fill_zero, hK]
  change (Q1 0 _).1 + (p1ncyK1op hA δ h0 hmono hD G hG hδ hδ0 hs0 0 x).1 = _
  rw [p1ncyK1op_coe, p1ncrSub_apply, ScOperator.comp_apply, ScOperator.comp_apply]
  change p1nctQ1B hA δ h0 hmono hs0 0 (p1ncsG hA δ h0 hmono hD G hG hδ hδ0 hs0 NN x).1 +
    (p1ncrT1 hA δ h0 hmono hs0 0 (RS 0 x) - p1nctQ1B hA δ h0 hmono hs0 0 (DU 0 x).1) =
    p1ncrT1 hA δ h0 hmono hs0 0 (RS 0 x) +
      p1nctQ1B hA δ h0 hmono hs0 0 ((p1ncsG hA δ h0 hmono hD G hG hδ hδ0 hs0 NN x).1 -
        (DU 0 x).1)
  rw [map_sub]
  abel

/-- **The second identity on `a = 0`**: `T₀(R₂ x) = Q₂ f̃(0, x) + K₂ x` for
`‖x‖ < p1ncbRad`. -/
theorem p1ncy_I2_zero (e : SE 0) {x : EU 0} (hx : ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0) :
    DD 0 (R2 0 x) = Q2 0 (FILL e ((0 : ℂ), x)) +
      (p1ncyK2 hA δ h0 hmono hD G hG hδ hδ0 hs0).toScOperator 0 x := by
  obtain ⟨hc, -, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  set η := p1NEta hA δ h0 hmono hD x with hη
  have h4c := p1ncrChi4_cut hA hs0
  have h2 := p1ncgDown_isFormRep h4c hA δ h0 hmono p1ncsChi4_smooth
    (p1ncsG_rep hA δ h0 hmono hD G hG hδ hδ0 hs0
      (p1ncb_discPart hA δ h0 hmono hD hG hδ hδ0 hs0) hx)
  have h3 := p1ncgDown_isFormRep h4c hA δ h0 hmono p1ncsChi4_smooth
    (p1ncoForm_isFormRep (p1ncyN hA G) hA δ h0 hmono hc hr)
  rw [p1ncy_node_form (p1ncyN hA G)] at h2
  have hQ : Q2 0 (FILL e ((0 : ℂ), x)) = Q2 0 (DU 0 x) := by
    rw [p1ncy_fill_zero]
    refine Subtype.ext ?_
    rw [p1ncrQ2, p1ncsDnF_coe, p1ncsDnF_coe]
    exact h2.unique h3
  rw [hQ]
  change _ = _ + (p1ncrPlus _ _).toScOperator 0 x
  rw [p1ncrPlus_toScOperator, p1ncrSub_apply, ScOperator.comp_apply, ScOperator.comp_apply,
    add_sub_cancel]

/-! ## 4. The first identity -/

/-- `Q₁` vanishes on the elements of the fibre at `u₀` with no disc blocks. -/
lemma p1ncy_Q1_of_disc_zero {w : FU 0} (hw : (w.1 : FB 0).1 = 0) : Q1 0 w = 0 := by
  refine Subtype.ext ?_
  rw [p1nctQ1_coe]
  refine Prod.ext (funext fun o => ?_) (funext fun jk => jk.1.elim0)
  obtain ⟨i', d, k⟩ := o
  induction i' using Fin.lastCases with
  | last => exact p1ncq_Q1_last hA δ h0 hmono hG hδ hδ0 hs0 w d k
  | cast i =>
    rw [p1ncq_Q1_cast]
    refine H_ext_ae ((coeFn_p1ncbMulF δ h0 hmono
      (fun i => contDiff_p1ncbC (A := p1NAtlas A hA) twoSpheres_target p1ncb_one_sub_smooth i)
      (fun i => tsupport_p1ncbC (A := p1NAtlas A hA) _ i) w.1 i d k).trans ?_)
    filter_upwards [val_zero_ae (k := 2 + 0) (hd := Neck.δ_nonneg δ h0 hmono 0)] with y hy
    rw [hw]
    change _ * H.val (0 : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)) y = _
    rw [hy]
    change _ = H.val (0 : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)) y
    rw [hy]; simp

/-- **`Q₁` kills the part of the gluing parameter**, for every `e`. -/
theorem p1ncy_glue1 (e : SE 0) : P1NCTGlue1 hA δ h0 hmono hD G hG hδ hδ0 hs0 e := by
  rintro ⟨a, x⟩ hp
  have ha0 : ‖a‖ < glA0 hG := hp.1
  have hfar := p1ncd_glue_isFar hA δ h0 hmono hD G hG hδ hδ0 e ha0
    (σ := Neck.glLength a / 2 - ∑ j, |A.s0 j| - 3) (fun _ j => by
      have hj : |A.s0 j| ≤ ∑ j, |A.s0 j| :=
        Finset.single_le_sum (f := fun j => |A.s0 j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)
      linarith [neg_abs_le (A.s0 j)]) x
  exact p1ncy_Q1_of_disc_zero hA δ h0 hmono hG hδ hδ0 hs0 hfar.1

/-- **`P1NCTI1 e`**: `qF(R₁ x) = Q₁ f̃(a, x) + K₁ x` on the domain, with `K₁ = T₁ R₁ − Q₁ D'`,
for every `e`. -/
theorem p1ncy_I1 (e : SE 0) : P1NCTI1 hA δ h0 hmono hD G hG hδ hδ0 hs0 e :=
  p1nct_I1_of hA δ h0 hmono hD G hG hδ hδ0 hs0
    ⟨p1ncyK1 hA δ h0 hmono hD G hG hδ hδ0 hs0, fun _ hx =>
      p1ncy_I1_zero hA δ h0 hmono hD G hG hδ hδ0 hs0 e
        (p1nct_sub_ball hA δ h0 hmono hD hs0 hx)⟩
    (p1ncy_glue1 hA δ h0 hmono hD G hG hδ hδ0 hs0 e)

end Zero

end GWMemoir
