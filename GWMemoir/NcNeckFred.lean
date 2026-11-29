import GWMemoir.NcNeckZer
import GWMemoir.NcNodeFrFred

/-!
# Cauchy–Riemann operators with coefficients on the necks: the Fredholm property

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.8 (p. 104)
and Proposition 4.23 (1) (p. 118), on two spheres joined at a node with the standard neck
charts, for the operators taken by the linearizations of the section at a map which is
nonconstant near the node: `ξ ↦ D((1 + c)ξ) + Zξ`, with `1 + c : S → GL(E)` smooth and
`c = 0` at the nodal points (`NcNeckMat`), and `Z` with decay on the necks (`NcNeckZ`).  Near the
node the linearization at `u` is `ξ ↦ ½ (C dξ + J₀ C dξ j)` with `C = Γ(u, 0)⁻¹`, which is of this
form with `c = C − 1` and `Z = −½ (dc + J₀ dc j)`; `c` vanishes at the node when `u` does, but in
general not near it.

The argument is the one of `GWMemoir.NcNodeFrFred`, with the multiplication and the zeroth-order
term of `GWMemoir.NcNeckMul` and `GWMemoir.NcNeckZer`, which act on the neck blocks.

* **`ncNeckMulSc`**: `1 + M_c` is an sc-isomorphism of `H^{3,δ₀}_c`; **`ncNeckZerSc`**: `K_Z` is
  an sc⁺-operator `H^{3,δ₀}_c → H^{2,δ₀}`.
* **`ncNeckVarCR_isScFredholm`**: `D ∘ (1 + M_c) + K_Z` is sc-Fredholm of index `dim E`.
* **`ncNeckFam_isScFredholm`**: for every `a`, the operator `ncNeckFam a`, which on level `0` is
  `Θ̂_a ((D + K_a) ξ + D(cξ) + Zξ)` for `0 < |a| < a₀` and `(D + K_a) ξ + D(cξ) + Zξ` otherwise
  (`ncNeckFam_zero_val`), is sc-Fredholm of index `dim E`.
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

/-! ## 1. The sc-isomorphism `1 + M_c` and the sc⁺-operator `K_Z` -/

section Sc

variable (J : AlmostComplexStructure E Q) {q : Q}
  (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (hD : SectionsDense A δ h0 hmono) (hF : FormsDense J A δ h0 hmono)

local notation "SS" => sectionSc A δ h0 hmono hD
local notation "FS" => fibreSc J A δ h0 hmono hF

variable (hδ : ∀ m, δ m < 2 * Real.pi) (hA : IsStdNeck A)
  {c c' : twoSpheres.S → E →L[ℝ] E} (hc : NcNeckMat c) (hc' : NcNeckMat c')

/-- `1 + M_c` on the blocks of level `m`. -/
def ncNeckOneMul (m : ℕ) : (blocks A δ h0 hmono) m →L[ℝ] (blocks A δ h0 hmono) m :=
  ContinuousLinearMap.id ℝ _ + ncNeckMulL A δ h0 hmono hδ hc m

lemma toBase_ncNeckOneMul (m : ℕ) (v : (blocks A δ h0 hmono) m) :
    (blocks A δ h0 hmono).toBase m (ncNeckOneMul A δ h0 hmono hδ hc m v) =
      ncNeckOneMul A δ h0 hmono hδ hc 0 ((blocks A δ h0 hmono).toBase m v) := by
  simp only [ncNeckOneMul, _root_.add_apply, ContinuousLinearMap.id_apply, map_add,
    toBase_ncNeckMulL]

/-- `1 + M_c` on level `m` of the section space. -/
def ncNeckMulLvl (m : ℕ) : SS m →L[ℝ] SS m :=
  ((ncNeckOneMul A δ h0 hmono hδ hc m).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (blocks A δ h0 hmono).toBase m (ncNeckOneMul A δ h0 hmono hδ hc m x.1) ∈
        sectionSpace A δ h0 hmono
      rw [toBase_ncNeckOneMul]
      exact Submodule.add_mem _ x.2 (ncNeck_mul_mem (hc := hc) (hδ := hδ) hA x.2)

lemma ncNeckMulLvl_val (m : ℕ) (x : SS m) :
    (ncNeckMulLvl A δ h0 hmono hD hδ hA hc m x).1 = ncNeckOneMul A δ h0 hmono hδ hc m x.1 := rfl

include hA hc hc' in
lemma ncNeckMulLvl_inv
    (h : ∀ y, (ContinuousLinearMap.id ℝ E + c' y).comp (ContinuousLinearMap.id ℝ E + c y) =
      ContinuousLinearMap.id ℝ E) (m : ℕ) (x : SS m) :
    ncNeckMulLvl A δ h0 hmono hD hδ hA hc' m (ncNeckMulLvl A δ h0 hmono hD hδ hA hc m x) = x :=
  ncFr_secSc_ext A δ h0 hmono hD (by
    rw [ncNeckMulLvl_val, toBase_ncNeckOneMul, ncNeckMulLvl_val, toBase_ncNeckOneMul]
    exact ncNeck_mul_inv (hc := hc) (hδ := hδ) hA hc' h x.2)

/-- **`1 + M_c` is an sc-isomorphism of `H^{3,δ₀}_c`**, with inverse `1 + M_{c'}`, for
`(1 + c')(1 + c) = (1 + c)(1 + c') = 1`. -/
def ncNeckMulSc
    (h : ∀ y, (ContinuousLinearMap.id ℝ E + c' y).comp (ContinuousLinearMap.id ℝ E + c y) =
      ContinuousLinearMap.id ℝ E)
    (h' : ∀ y, (ContinuousLinearMap.id ℝ E + c y).comp (ContinuousLinearMap.id ℝ E + c' y) =
      ContinuousLinearMap.id ℝ E) : ScIso SS SS where
  lvl m := ContinuousLinearEquiv.equivOfInverse (ncNeckMulLvl A δ h0 hmono hD hδ hA hc m)
    (ncNeckMulLvl A δ h0 hmono hD hδ hA hc' m) (ncNeckMulLvl_inv A δ h0 hmono hD hδ hA hc hc' h m)
    (ncNeckMulLvl_inv A δ h0 hmono hD hδ hA hc' hc h' m)
  incl_comm m x := ncFr_secSc_ext A δ h0 hmono hD (by
    change (blocks A δ h0 hmono).toBase m ((blocks A δ h0 hmono).incl m
      (ncNeckMulLvl A δ h0 hmono hD hδ hA hc (m + 1) x).1) =
        (blocks A δ h0 hmono).toBase m (ncNeckMulLvl A δ h0 hmono hD hδ hA hc m ((SS).incl m x)).1
    rw [show (blocks A δ h0 hmono).toBase m ((blocks A δ h0 hmono).incl m
      (ncNeckMulLvl A δ h0 hmono hD hδ hA hc (m + 1) x).1) = (blocks A δ h0 hmono).toBase (m + 1)
        (ncNeckMulLvl A δ h0 hmono hD hδ hA hc (m + 1) x).1 from rfl, ncNeckMulLvl_val,
      ncNeckMulLvl_val,
      toBase_ncNeckOneMul, toBase_ncNeckOneMul]
    rfl)

lemma ncNeckMulSc_zero_val
    (h : ∀ y, (ContinuousLinearMap.id ℝ E + c' y).comp (ContinuousLinearMap.id ℝ E + c y) =
      ContinuousLinearMap.id ℝ E)
    (h' : ∀ y, (ContinuousLinearMap.id ℝ E + c y).comp (ContinuousLinearMap.id ℝ E + c' y) =
      ContinuousLinearMap.id ℝ E) (x : SS 0) :
    (ncNeckMulSc A δ h0 hmono hD hδ hA hc hc' h h' 0 x).1 =
      x.1 + ncNeckMulL A δ h0 hmono hδ hc 0 x.1 := rfl

variable {Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E} (hZ : NcNeckZ A Z) (hZa : NcFrAntiZ (J.J q) Z)

include hZa in
/-- `K_Z` on level `m`, into level `m + 1` of the fibre. -/
def ncNeckZerLvl (m : ℕ) : SS m →L[ℝ] FS (m + 1) :=
  ((ncNeckZerL A δ h0 hmono hδ hZ m).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase (m + 1) (ncNeckZerL A δ h0 hmono hδ hZ m x.1) ∈
        fibreSpace J A δ h0 hmono
      rw [toBase_ncNeckZerL]
      exact ncNeck_zer_mem J hZa x.2

lemma toBase_ncNeckZerLvl (m : ℕ) (x : SS m) :
    (fibreBlocks A δ h0 hmono).toBase (m + 1) (ncNeckZerLvl J A δ h0 hmono hD hF hδ hZ hZa m x).1 =
      ncNeckZerB A δ h0 hmono hδ hZ ((blocks A δ h0 hmono).toBase m x.1) :=
  toBase_ncNeckZerL A δ h0 hmono hδ hZ m x.1

/-- **`K_Z` is an sc⁺-operator** `H^{3,δ₀}_c → H^{2,δ₀}`. -/
def ncNeckZerSc : ScPlus SS FS where
  lvl m := ncNeckZerLvl J A δ h0 hmono hD hF hδ hZ hZa m
  incl_comm m x := ncFr_fibSc_ext J A δ h0 hmono hF (m := m + 1) (by
    change (fibreBlocks A δ h0 hmono).toBase (m + 1) ((fibreBlocks A δ h0 hmono).incl (m + 1)
      (ncNeckZerLvl J A δ h0 hmono hD hF hδ hZ hZa (m + 1) x).1) =
        (fibreBlocks A δ h0 hmono).toBase (m + 1)
          (ncNeckZerLvl J A δ h0 hmono hD hF hδ hZ hZa m ((SS).incl m x)).1
    rw [show (fibreBlocks A δ h0 hmono).toBase (m + 1) ((fibreBlocks A δ h0 hmono).incl (m + 1)
      (ncNeckZerLvl J A δ h0 hmono hD hF hδ hZ hZa (m + 1) x).1) =
        (fibreBlocks A δ h0 hmono).toBase (m + 1 + 1)
          (ncNeckZerLvl J A δ h0 hmono hD hF hδ hZ hZa (m + 1) x).1 from rfl,
      toBase_ncNeckZerLvl, toBase_ncNeckZerLvl]
    rfl)

lemma ncNeckZerSc_zero_val (x : SS 0) :
    ((ncNeckZerSc J A δ h0 hmono hD hF hδ hZ hZa).toScOperator 0 x).1 =
      ncNeckZerB A δ h0 hmono hδ hZ x.1 := rfl

end Sc

/-! ## 2. The operators -/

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

variable {c c' : twoSpheres.S → E →L[ℝ] E} (hc : NcNeckMat c) (hc' : NcNeckMat c')
  (hcc : ∀ y, (ContinuousLinearMap.id ℝ E + c' y).comp (ContinuousLinearMap.id ℝ E + c y) =
    ContinuousLinearMap.id ℝ E)
  (hcc' : ∀ y, (ContinuousLinearMap.id ℝ E + c y).comp (ContinuousLinearMap.id ℝ E + c' y) =
    ContinuousLinearMap.id ℝ E)
  {Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E} (hZ : NcNeckZ A Z) (hZa : NcFrAntiZ (J.J q) Z)

/-- `M = 1 + M_c` on `H^{3,δ₀}_c`. -/
abbrev ncNeckM : ScIso SE SE := ncNeckMulSc A δ h0 hmono hDS hδ hA hc hc' hcc hcc'

/-- `K_Z`. -/
abbrev ncNeckK : ScPlus SE SF := ncNeckZerSc J A δ h0 hmono hDS hFS hδ hZ hZa

/-- **The Cauchy–Riemann operator with coefficients on the necks**,
`D ∘ (1 + M_c) + K_Z`. -/
def ncNeckVarCR : ScOperator SE SF :=
  (DD).comp (ncNeckM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc').toScOperator +
    (ncNeckK J hsm G δ h0 hmono hA hδ hδ0 hG hZ hZa).toScOperator

/-- **`D ∘ (1 + M_c) + K_Z` is sc-Fredholm of index `dim E`.** -/
theorem ncNeckVarCR_isScFredholm :
    IsScFredholm (ncNeckVarCR J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa) ∧
      scIndex (ncNeckVarCR J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa) =
        Module.finrank ℝ E := by
  obtain ⟨h1, h2⟩ := isScFredholm_comp_scIso (crScN_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG)
    (ncNeckM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc')
  refine ⟨proposition_1_1_11_preprint h1 _, ?_⟩
  rw [ncNeckVarCR, proposition_1_1_11_index h1, h2, scIndex_crScN J hsm G δ h0 hmono hA hδ hδ0 hG]

/-- The sc⁺ part `K_Z − K_a ∘ (M − 1)`. -/
def ncNeckPlus (a : ℂ) : ScPlus SE SF :=
  ncNeckK J hsm G δ h0 hmono hA hδ hδ0 hG hZ hZa +
    ncFrPlusNeg ((glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG a).comp
      (ncFrSubId (ncNeckM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc')))

/-- `S_a = (D + K_a) ∘ M + K_Z − K_a ∘ (M − 1)`. -/
def ncNeckS (a : ℂ) : ScOperator SE SF :=
  (gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a).comp
      (ncNeckM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc').toScOperator +
    (ncNeckPlus J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a).toScOperator

open scoped Classical in
/-- **The family**: `Θ̂_a ∘ S_a` for `0 < |a| < a₀`, `S_a` otherwise. -/
def ncNeckFam (a : ℂ) : ScOperator SE SF :=
  if h : GlueSmall hG a then
    (hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2).toScOperator.comp
      (ncNeckS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a)
  else ncNeckS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a

lemma ncNeckS_isScFredholm (a : ℂ) :
    IsScFredholm (ncNeckS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a) ∧
      scIndex (ncNeckS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a) =
        Module.finrank ℝ E := by
  obtain ⟨hP, hPi⟩ := ncFr_gluePOp_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG a
  obtain ⟨h1, h2⟩ := isScFredholm_comp_scIso hP
    (ncNeckM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc')
  refine ⟨proposition_1_1_11_preprint h1 _, ?_⟩
  rw [ncNeckS, proposition_1_1_11_index h1, h2, hPi]

/-- **Every operator of the family is sc-Fredholm of index `dim E`**, uniformly in `a`. -/
theorem ncNeckFam_isScFredholm (a : ℂ) :
    IsScFredholm (ncNeckFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a) ∧
      scIndex (ncNeckFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a) =
        Module.finrank ℝ E := by
  obtain ⟨h1, h2⟩ := ncNeckS_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a
  unfold ncNeckFam
  split_ifs with h
  · obtain ⟨h3, h4⟩ := isScFredholm_scIso_comp h1 (hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2)
    exact ⟨h3, h4.trans h2⟩
  · exact ⟨h1, h2⟩

/-- On level `0`, `S_a ξ = (D + K_a) ξ + D(M_c ξ) + K_Z ξ`. -/
lemma ncNeckS_zero_val (a : ℂ) (x : SE 0) :
    (ncNeckS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a 0 x).1 =
      (gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a 0 x).1 +
        (linOpN twoSpheres_chartsOnto G δ h0 hmono (J.J q) (ncNeckMulL A δ h0 hmono hδ hc 0 x.1) +
          ncNeckZerB A δ h0 hmono hδ hZ x.1) := by
  set M := ncNeckM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc'
  set P := gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a
  set Ka := glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG a
  set K := ncNeckK J hsm G δ h0 hmono hA hδ hδ0 hG hZ hZa
  have e1 : ncNeckS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a 0 x =
      P 0 (M 0 x) + (K.toScOperator 0 x + -(Ka.toScOperator 0 (M 0 x - x))) := by
    change P 0 (M 0 x) + (SF).incl 0 (K 0 x + -(Ka 0 (M 0 x - x))) = _
    rw [map_add, map_neg]
    rfl
  have e2 : P 0 (M 0 x) = P 0 x + P 0 (M 0 x - x) := by
    rw [← map_add]
    congr 1
    abel
  have e3 : ∀ z, P 0 z = DD 0 z + Ka.toScOperator 0 z := fun z => rfl
  have e4 : ncNeckS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a 0 x =
      P 0 x + DD 0 (M 0 x - x) + K.toScOperator 0 x := by
    rw [e1, e2, e3 (M 0 x - x)]
    abel
  have hD : (DD 0 (M 0 x - x)).1 =
      linOpN twoSpheres_chartsOnto G δ h0 hmono (J.J q) (ncNeckMulL A δ h0 hmono hδ hc 0 x.1) := by
    change linOpNL twoSpheres_chartsOnto G δ h0 hmono 0 (J.J q) (M 0 x - x).1 = _
    rw [linOpNL_zero]
    congr 1
    change (x.1 + ncNeckMulL A δ h0 hmono hδ hc 0 x.1) - x.1 = _
    abel
  rw [congrArg Subtype.val e4]
  change (P 0 x).1 + (DD 0 (M 0 x - x)).1 + (K.toScOperator 0 x).1 = _
  rw [hD, add_assoc]
  rfl

/-- **`D ∘ (1 + M_c)` is `ξ ↦ ½ (d((1 + c)ξ) + J₀ d((1 + c)ξ) j)` on representatives** of
continuous sections. -/
theorem ncNeck_isFormRep_linOp_mul (hsm : NeckSmooth A) (hA : IsStdNeck A)
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) 0}
    (hη : IsContSection (fun _ => q) η) (hr : IsRep η v) :
    IsFormRep (projF (J.J q) (dForm (η + fun y => c y (η y))))
      (linOpN twoSpheres_chartsOnto G δ h0 hmono (J.J q)
        (v + ncNeckMulL A δ h0 hmono hδ hc 0 v)) :=
  isFormRep_linOpN twoSpheres_chartsOnto hsm G (hη.add (ncFr_isContSection_mul hc.1 hη))
    (hr.add (ncNeck_isRep_mul (hc := hc) (hδ := hδ) hA hr)) (J.J q)

include hZa in
lemma ncNeckW_mem (x : SE 0) :
    linOpN twoSpheres_chartsOnto G δ h0 hmono (J.J q) (ncNeckMulL A δ h0 hmono hδ hc 0 x.1) +
      ncNeckZerB A δ h0 hmono hδ hZ x.1 ∈ fibreSpace J A δ h0 hmono :=
  Submodule.add_mem _ (linOpN_mem twoSpheres_chartsOnto hsm G J
    (ncNeck_mul_mem (hc := hc) (hδ := hδ) hA x.2)) (ncNeck_zer_mem J hZa x.2)

/-- `D(cξ) + Zξ` as an element of the fibre. -/
def ncNeckW (x : SE 0) : SF 0 :=
  ⟨_, ncNeckW_mem J hsm G δ h0 hmono hA hδ hδ0 hG hc hZ hZa x⟩

/-- **On level `0`, for `0 < |a| < a₀`, the family is `Θ̂_a ((D + K_a) ξ + D(cξ) + Zξ)`.** -/
theorem ncNeckFam_zero_val_small {a : ℂ} (h : GlueSmall hG a) (x : SE 0) :
    ncNeckFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a 0 x =
      hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2 0
        (gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a 0 x +
          ncNeckW J hsm G δ h0 hmono hA hδ hδ0 hG hc hZ hZa x) := by
  have hS' : ncNeckS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a 0 x =
      gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a 0 x +
        ncNeckW J hsm G δ h0 hmono hA hδ hδ0 hG hc hZ hZa x :=
    Subtype.ext (ncNeckS_zero_val J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a x)
  unfold ncNeckFam
  rw [dif_pos h, ScOperator.comp_apply, ScIso.toScOperator_apply, hS']

/-- **On level `0`, outside `0 < |a| < a₀` (in particular at `a = 0`), the family is
`T_a ξ + D(cξ) + Zξ`.** -/
theorem ncNeckFam_zero_val_not {a : ℂ} (h : ¬ GlueSmall hG a) (x : SE 0) :
    (ncNeckFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a 0 x).1 =
      (glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a 0 x).1 +
        (linOpN twoSpheres_chartsOnto G δ h0 hmono (J.J q) (ncNeckMulL A δ h0 hmono hδ hc 0 x.1) +
          ncNeckZerB A δ h0 hmono hδ hZ x.1) := by
  unfold ncNeckFam
  rw [dif_neg h, ncNeckS_zero_val, glueFam_eq_of_not J hsm G δ h0 hmono hA hδ hδ0 hG h]

end Fam

end GWMemoir
