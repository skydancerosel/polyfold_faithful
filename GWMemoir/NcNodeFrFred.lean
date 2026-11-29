import GWMemoir.NcNodeFrMul
import GWMemoir.VarCoeffCRFredholm

/-!
# Cauchy–Riemann operators with variable coefficients near the nodal constant map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118), on two spheres joined at a node, at a constant map `u ≡ q`, for operators of the form
taken by the linearizations of the filled section at smooth points:
`ξ ↦ T_a ξ + D(cξ) + Zξ`, where `T_a` is the family of the nodal constant map (`glueFam`), `D` the
Cauchy–Riemann operator with constant coefficients, `1 + c : S → GL(E)` and `Z` smooth and carried
by the cores (`NcFrCoreMat`, `NcFrCoreZ`).

## The argument

With `M = 1 + M_c` (an sc-isomorphism, `ncFrMulSc`) and `K_Z` (an sc⁺-operator, `ncFrZerSc`):

* for `a = 0` (and outside `0 < |a| < a₀`) the operator is `D ∘ M + K_Z`;
* for `0 < |a| < a₀` it is `Θ̂_a ((D + K_a) ∘ M + K_Z − K_a ∘ (M − 1))`: the term `D(cξ) + Zξ`
  vanishes on the neck blocks, where `Θ̂_a` is the identity (`ncFr_hatScale_of_snd`).

In both cases it is an sc-isomorphism, composed with an sc-Fredholm operator of index `dim E`,
composed with an sc-isomorphism, plus an sc⁺-operator; so it is sc-Fredholm of index `dim E`
(Proposition 1.1.11 of the book), uniformly in `a`.

## Main results

* **`ncFrFam_isScFredholm`**: for every `a`, `ncFrFam a` is sc-Fredholm of index `dim E`.
* **`ncFrFam_zero_val`**: on level `0`, `ncFrFam a ξ = T_a ξ + D(M_c ξ) + K_Z ξ`.
* `ncFrVarCR_isScFredholm`: `D ∘ M + K_Z` alone.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff glLength glTwist)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. Two constructions on sc-operators -/

section Gen

variable {X Y : ScBanach}

/-- `S − 1` for an sc-isomorphism `S` of `X`. -/
def ncFrSubId (S : ScIso X X) : ScOperator X X where
  lvl m := (S m : X m →L[ℝ] X m) - ContinuousLinearMap.id ℝ _
  incl_comm m x := by
    simp only [_root_.sub_apply, ContinuousLinearMap.id_apply, map_sub]
    congr 1
    exact S.incl_comm m x

/-- `−K` for an sc⁺-operator `K`. -/
def ncFrPlusNeg (K : ScPlus X Y) : ScPlus X Y where
  lvl m := -K m
  incl_comm m x := by simp only [_root_.neg_apply, map_neg, K.incl_comm]

end Gen

/-! ## 2. Neck blocks -/

section Neck

variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- A form which vanishes on the polar regions has neck representatives `0`. -/
lemma ncFr_formNeckRep_eq_zero {ξ : Form E twoSpheres} (j : Fin A.nn)
    (k : Fin (Module.finrank ℝ E))
    (h : ∀ p : ℝ × ℝ, A.s0 j ≤ p.1 → ξ (twoSpheres.polar (A.hol j) p) = 0) :
    formNeckRep A j k ξ = 0 := by
  funext p
  by_cases hp : A.s0 j ≤ p.1
  · simp only [formNeckRep, NodalSurface.formInPolar, h p hp, Pi.zero_apply]
    refine mul_eq_zero_of_right _ ?_
    erw [_root_.zero_apply, map_zero]
    exact map_zero (crd k)
  · have h' : Real.smoothTransition (p.1 - A.s0 j) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 hp])
    simp [formNeckRep, h']

/-- A block tuple representing a form which vanishes on the polar regions has neck blocks `0`. -/
lemma ncFr_snd_eq_zero_of_rep {ξ : Form E twoSpheres} {w : (fibreBlocks A δ h0 hmono) 0}
    (hw : IsFormRep ξ w)
    (h : ∀ j (p : ℝ × ℝ), A.s0 j ≤ p.1 → ξ (twoSpheres.polar (A.hol j) p) = 0) : w.2 = 0 := by
  funext jk
  refine H_ext_ae ((hw.2 jk.1 jk.2).trans ?_)
  rw [ncFr_formNeckRep_eq_zero jk.1 jk.2 (h jk.1)]
  filter_upwards [val_zero_ae (k := 2) (hd := Neck.δ_nonneg δ h0 hmono 0)] with x hx
  exact hx.symm

variable (hsm : NeckSmooth A) (G : GlueDataN A)

include hsm in
/-- **`D(M_c ξ)` has neck blocks `0`** on the section space, for `c` on the cores. -/
theorem ncFr_linOp_mul_snd {c : twoSpheres.S → E →L[ℝ] E} (hc : NcFrCoreMat A c)
    (J₀ : E →L[ℝ] E) {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    (linOpN twoSpheres_chartsOnto G δ h0 hmono J₀ (ncFrMulL A δ h0 hmono hc.1 0 v)).2 = 0 := by
  have hcont : Continuous fun w : (blocks A δ h0 hmono) 0 =>
      (linOpN twoSpheres_chartsOnto G δ h0 hmono J₀ (ncFrMulL A δ h0 hmono hc.1 0 w)).2 :=
    continuous_snd.comp ((linOpN twoSpheres_chartsOnto G δ h0 hmono J₀).continuous.comp
      (ncFrMulL A δ h0 hmono hc.1 0).continuous)
  refine ncFr_closure_mapsTo A δ h0 hmono hcont isClosed_singleton (fun w hw => ?_) hv
  obtain ⟨η, hη, -, hr⟩ := hw
  have h1 := isFormRep_linOpN twoSpheres_chartsOnto hsm G (ncFr_isContSection_mul hc.1 hη)
    (ncFr_isRep_mul hc hr) J₀
  refine ncFr_snd_eq_zero_of_rep δ h0 hmono h1 fun j p hp => ?_
  have hz : (fun y => c y (η y)) =ᶠ[𝓝 (twoSpheres.polar (A.hol j) p)] fun _ => (0 : E) := by
    filter_upwards [hc.2 _ (polar_mem_ncFrPol A j hp)] with y hy
    rw [hy]; rfl
  have hd : dForm (X := twoSpheres) (fun y => c y (η y)) (twoSpheres.polar (A.hol j) p) = 0 := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => c y (η y)) _ = 0
    rw [hz.mfderiv_eq]
    exact mfderiv_const
  simp only [projF, twist, Pi.smul_apply, Pi.add_apply, hd, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero, add_zero, smul_zero]

/-- **`Θ_a` vanishes on the fibre tuples with neck blocks `0`.** -/
lemma ncFr_glTheta_of_snd {a : ℂ} {w : (fibreBlocks A δ h0 hmono) 0} (hw : w.2 = 0) :
    glTheta δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 w =
      0 := by
  have hF : ∀ jk', glFibNeck δ h0 hmono 0 jk' w = 0 := fun jk' => by
    change w.2 jk' = 0
    rw [hw]
    rfl
  have hP : ∀ k, glP δ h0 hmono (glNodeX A) 0 k w = 0 := fun k => by
    rw [glP, ContinuousLinearMap.comp_apply, hF, map_zero]
  have hN : ∀ k, glN δ h0 hmono (glLength a) (glTwist a) (glNodeY A) 0 k w = 0 := fun k => by
    rw [glN, _root_.neg_apply, ContinuousLinearMap.comp_apply, hF, map_zero, neg_zero]
  have hTP : ∀ k, glTP δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A)
      (glNodeY A) 0 k w = 0 := fun k => by
    rw [glTP, _root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hP, hN, map_zero, map_zero]
    exact add_zero _
  have hTN : ∀ k, glTN δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A)
      (glNodeY A) 0 k w = 0 := fun k => by
    rw [glTN, _root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hP, hN, map_zero, map_zero]
    exact add_zero _
  refine Prod.ext rfl (funext fun jk => ?_)
  change glThetaBlk δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A)
    0 jk w = 0
  unfold glThetaBlk
  split_ifs
  · rw [ContinuousLinearMap.comp_apply, hTP, map_zero]
  · rw [_root_.neg_apply, ContinuousLinearMap.comp_apply, hTN, map_zero, neg_zero]
  · rfl

end Neck

/-! ## 3. The operators -/

section Fam

variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "hDS" => sectionsDense_twoSpheres J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "hFS" => formsDense_twoSpheres J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **`Θ̂_a` is the identity on the fibre tuples with neck blocks `0`**, and is additive. -/
lemma ncFr_hatScale_of_snd {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG) (y w : SF 0)
    (hw : w.1.2 = 0) :
    (hatScale J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 (y + w)).1 =
      (hatScale J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 y).1 + w.1 := by
  change (y + w).1 + (1 : ℝ) • glTheta δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a)
      (glNodeX A) (glNodeY A) 0 (y + w).1 =
    (y.1 + (1 : ℝ) • glTheta δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a)
      (glNodeX A) (glNodeY A) 0 y.1) + w.1
  rw [show (y + w).1 = y.1 + w.1 from rfl, map_add, ncFr_glTheta_of_snd δ h0 hmono hw]
  abel

variable {c c' : twoSpheres.S → E →L[ℝ] E} (hc : NcFrCoreMat A c) (hc' : NcFrCoreMat A c')
  (hcc : ∀ y, (ContinuousLinearMap.id ℝ E + c' y).comp (ContinuousLinearMap.id ℝ E + c y) =
    ContinuousLinearMap.id ℝ E)
  (hcc' : ∀ y, (ContinuousLinearMap.id ℝ E + c y).comp (ContinuousLinearMap.id ℝ E + c' y) =
    ContinuousLinearMap.id ℝ E)
  {Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E} (hZ : NcFrCoreZ A Z) (hZa : NcFrAntiZ (J.J q) Z)

/-- `M = 1 + M_c` on `H^{3,δ₀}_c`. -/
abbrev ncFrM : ScIso SE SE := ncFrMulSc A δ h0 hmono hDS hc hc' hcc hcc'

/-- `K_Z`. -/
abbrev ncFrK : ScPlus SE SF := ncFrZerSc J A δ h0 hmono hDS hFS hZ hZa

/-- **The Cauchy–Riemann operator with variable coefficients at the nodal constant map**,
`D ∘ (1 + M_c) + K_Z`. -/
def ncFrVarCR : ScOperator SE SF :=
  (DD).comp (ncFrM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc').toScOperator +
    (ncFrK J hsm G δ h0 hmono hA hδ hδ0 hG hZ hZa).toScOperator

/-- **`D ∘ (1 + M_c) + K_Z` is sc-Fredholm of index `dim E`.** -/
theorem ncFrVarCR_isScFredholm :
    IsScFredholm (ncFrVarCR J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa) ∧
      scIndex (ncFrVarCR J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa) =
        Module.finrank ℝ E := by
  obtain ⟨h1, h2⟩ := isScFredholm_comp_scIso (crScN_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG)
    (ncFrM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc')
  refine ⟨proposition_1_1_11_preprint h1 _, ?_⟩
  rw [ncFrVarCR, proposition_1_1_11_index h1, h2, scIndex_crScN J hsm G δ h0 hmono hA hδ hδ0 hG]

/-- The sc⁺ part `K_Z − K_a ∘ (M − 1)`. -/
def ncFrPlus (a : ℂ) : ScPlus SE SF :=
  ncFrK J hsm G δ h0 hmono hA hδ hδ0 hG hZ hZa +
    ncFrPlusNeg ((glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG a).comp
      (ncFrSubId (ncFrM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc')))

/-- `S_a = (D + K_a) ∘ M + K_Z − K_a ∘ (M − 1)`. -/
def ncFrS (a : ℂ) : ScOperator SE SF :=
  (gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a).comp
      (ncFrM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc').toScOperator +
    (ncFrPlus J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a).toScOperator

open scoped Classical in
/-- **The family**: `Θ̂_a ∘ S_a` for `0 < |a| < a₀`, `S_a` otherwise. -/
def ncFrFam (a : ℂ) : ScOperator SE SF :=
  if h : GlueSmall hG a then
    (hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2).toScOperator.comp
      (ncFrS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a)
  else ncFrS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a

/-- `D + K_a` is sc-Fredholm of index `dim E`. -/
lemma ncFr_gluePOp_isScFredholm (a : ℂ) :
    IsScFredholm (gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a) ∧
      scIndex (gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a) = Module.finrank ℝ E :=
  ⟨proposition_1_1_11_preprint (crScN_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG) _,
    (proposition_1_1_11_index (crScN_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG) _).trans
      (scIndex_crScN J hsm G δ h0 hmono hA hδ hδ0 hG)⟩

lemma ncFrS_isScFredholm (a : ℂ) :
    IsScFredholm (ncFrS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a) ∧
      scIndex (ncFrS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a) =
        Module.finrank ℝ E := by
  obtain ⟨hP, hPi⟩ := ncFr_gluePOp_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG a
  obtain ⟨h1, h2⟩ := isScFredholm_comp_scIso hP (ncFrM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc')
  refine ⟨proposition_1_1_11_preprint h1 _, ?_⟩
  rw [ncFrS, proposition_1_1_11_index h1, h2, hPi]

/-- **Every operator of the family is sc-Fredholm of index `dim E`**, uniformly in `a`. -/
theorem ncFrFam_isScFredholm (a : ℂ) :
    IsScFredholm (ncFrFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a) ∧
      scIndex (ncFrFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a) =
        Module.finrank ℝ E := by
  obtain ⟨h1, h2⟩ := ncFrS_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a
  unfold ncFrFam
  split_ifs with h
  · obtain ⟨h3, h4⟩ := isScFredholm_scIso_comp h1 (hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2)
    exact ⟨h3, h4.trans h2⟩
  · exact ⟨h1, h2⟩

/-- On level `0`, `S_a ξ = (D + K_a) ξ + D(M_c ξ) + K_Z ξ`. -/
lemma ncFrS_zero_val (a : ℂ) (x : SE 0) :
    (ncFrS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a 0 x).1 =
      (gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a 0 x).1 +
        (linOpN twoSpheres_chartsOnto G δ h0 hmono (J.J q) (ncFrMulL A δ h0 hmono hc.1 0 x.1) +
          ncFrZerB A δ h0 hmono hZ.1 x.1) := by
  set M := ncFrM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc'
  set P := gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a
  set Ka := glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG a
  set K := ncFrK J hsm G δ h0 hmono hA hδ hδ0 hG hZ hZa
  have e1 : ncFrS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a 0 x =
      P 0 (M 0 x) + (K.toScOperator 0 x + -(Ka.toScOperator 0 (M 0 x - x))) := by
    change P 0 (M 0 x) + (SF).incl 0 (K 0 x + -(Ka 0 (M 0 x - x))) = _
    rw [map_add, map_neg]
    rfl
  have e2 : P 0 (M 0 x) = P 0 x + P 0 (M 0 x - x) := by
    rw [← map_add]
    congr 1
    abel
  have e3 : ∀ z, P 0 z = DD 0 z + Ka.toScOperator 0 z := fun z => rfl
  have e4 : ncFrS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a 0 x =
      P 0 x + DD 0 (M 0 x - x) + K.toScOperator 0 x := by
    rw [e1, e2, e3 (M 0 x - x)]
    abel
  have hD : (DD 0 (M 0 x - x)).1 =
      linOpN twoSpheres_chartsOnto G δ h0 hmono (J.J q) (ncFrMulL A δ h0 hmono hc.1 0 x.1) := by
    change linOpNL twoSpheres_chartsOnto G δ h0 hmono 0 (J.J q) (M 0 x - x).1 = _
    rw [linOpNL_zero]
    congr 1
    change (x.1 + ncFrMulL A δ h0 hmono hc.1 0 x.1) - x.1 = _
    abel
  rw [congrArg Subtype.val e4]
  change (P 0 x).1 + (DD 0 (M 0 x - x)).1 + (K.toScOperator 0 x).1 = _
  rw [hD, add_assoc]
  rfl

/-- **On level `0`, the family is `T_a ξ + D(M_c ξ) + K_Z ξ`.** -/
theorem ncFrFam_zero_val (a : ℂ) (x : SE 0) :
    (ncFrFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a 0 x).1 =
      (glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a 0 x).1 +
        (linOpN twoSpheres_chartsOnto G δ h0 hmono (J.J q) (ncFrMulL A δ h0 hmono hc.1 0 x.1) +
          ncFrZerB A δ h0 hmono hZ.1 x.1) := by
  have hw : (linOpN twoSpheres_chartsOnto G δ h0 hmono (J.J q) (ncFrMulL A δ h0 hmono hc.1 0 x.1) +
      ncFrZerB A δ h0 hmono hZ.1 x.1).2 = 0 := by
    change (linOpN twoSpheres_chartsOnto G δ h0 hmono (J.J q)
      (ncFrMulL A δ h0 hmono hc.1 0 x.1)).2 + (ncFrZerB A δ h0 hmono hZ.1 x.1).2 = 0
    rw [ncFr_linOp_mul_snd δ h0 hmono hsm G hc (J.J q) x.2, ncFrZerB_snd, add_zero]
  have hmem : linOpN twoSpheres_chartsOnto G δ h0 hmono (J.J q) (ncFrMulL A δ h0 hmono hc.1 0 x.1) +
      ncFrZerB A δ h0 hmono hZ.1 x.1 ∈ fibreSpace J A δ h0 hmono :=
    Submodule.add_mem _ (linOpN_mem twoSpheres_chartsOnto hsm G J (ncFr_mul_mem A δ h0 hmono hc x.2))
      (ncFr_zer_mem A δ h0 hmono J hZ hZa x.2)
  set w : SF 0 := ⟨_, hmem⟩
  have hS := ncFrS_zero_val J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a x
  have hS' : ncFrS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a 0 x =
      gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a 0 x + w := Subtype.ext hS
  unfold ncFrFam
  split_ifs with h
  · rw [ScOperator.comp_apply, ScIso.toScOperator_apply, hS',
      ncFr_hatScale_of_snd J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2 _ w hw,
      glueFam_eq_hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h]
  · rw [hS, glueFam_eq_of_not J hsm G δ h0 hmono hA hδ hδ0 hG h]

end Fam

end GWMemoir
