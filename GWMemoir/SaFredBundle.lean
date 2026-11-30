import GWMemoir.SaFibInFill
import GWMemoir.FredholmGerm
import Polyfold.Chapter4.LocalStrongBundle

/-!
# The strong bundle `K → O` over the splicing core

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 2.6.4–2.6.6, and HWZ,
*Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2.  The strong bundle retract
`K = R(U ◁ fibScN)` over `O = r(U)` of `GWMemoir.SaFibBundle` is a strong bundle over the
M-polyfold `O` (the retract with its one chart, `retractPolyfold`):

* `saP : K → O`, `(x, ξ) ↦ x`; the fibre over `x = (a, v)` is `{ξ | ρ_a ξ = ξ}`, a closed
  subspace of `fibScN` (`saFibEquiv`), so it is Banachable;
* **`saBundle`**: the strong bundle `K → O` with the one strong bundle chart `saChart`, the
  inclusion `K → (ℂ ⊕ H^{3,δ₀}_c) ⊕ fibScN` over the retraction `R` on `U = {|a| < a₂}`;
* `saSec`: the Cauchy–Riemann section `x ↦ saDbar x` as a section of `K → O`;
  **`saSec_isScSmoothSection`** (Definition 2.6.6) and **`saSec_regularizing`** (from
  Proposition 4.7 for `fGlue`, since `saDbar x = (x, fGlue x)` on `O`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "FG" => fGlue J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "RHO" => saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PI" => saProj J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "OO" => saO J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "KK" => saK J hsm G δ h0 hmono hA hδ hδ0 hG

/-! ## 1. The projection and the fibres -/

lemma fst_mem_saO {p : (linFamDom SE) 0 × SF 0} (hp : p ∈ KK) : p.1 ∈ OO := by
  obtain ⟨h1, h2, -⟩ := (mem_saK_iff J hsm G δ h0 hmono hA hδ hδ0 hG p).1 hp
  exact (mem_saO_iff J hsm G δ h0 hmono hA hδ hδ0 hG _).2 ⟨h1, h2⟩

lemma mk_mem_saK {x : (linFamDom SE) 0} (hx : x ∈ OO) {ξ : SF 0} (hξ : RHO 0 x.1 ξ = ξ) :
    (x, ξ) ∈ KK := by
  obtain ⟨h1, h2⟩ := (mem_saO_iff J hsm G δ h0 hmono hA hδ hδ0 hG x).1 hx
  exact (mem_saK_iff J hsm G δ h0 hmono hA hδ hδ0 hG _).2 ⟨h1, h2, hξ⟩

lemma rho_of_mem_saK {p : (linFamDom SE) 0 × SF 0} (hp : p ∈ KK) : RHO 0 p.1.1 p.2 = p.2 :=
  ((mem_saK_iff J hsm G δ h0 hmono hA hδ hδ0 hG p).1 hp).2.2

lemma zero_mem_saO : (0 : (linFamDom SE) 0) ∈ OO :=
  (mem_saO_iff J hsm G δ h0 hmono hA hδ hδ0 hG _).2 ⟨by
    change ‖(0 : ℂ)‖ < saA2 hG
    rw [norm_zero]; exact saA2_pos hG, map_zero _⟩

/-- The projection `K → O`. -/
def saP (y : KK) : OO := ⟨y.1.1, fst_mem_saO J hsm G δ h0 hmono hA hδ hδ0 hG y.2⟩

lemma continuous_saP : Continuous (saP J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

/-- The fibre of `K` over `x = (a, v)`: `{ξ | ρ_a ξ = ξ}`, the kernel of `1 - ρ_a`. -/
def saFib (x : OO) : Submodule ℝ (SF 0) :=
  LinearMap.ker ((ContinuousLinearMap.id ℝ (SF 0) - RHO 0 (x : (linFamDom SE) 0).1 :
    SF 0 →L[ℝ] SF 0) : SF 0 →ₗ[ℝ] SF 0)

lemma mem_saFib {x : OO} {ξ : SF 0} :
    ξ ∈ saFib J hsm G δ h0 hmono hA hδ hδ0 hG x ↔ RHO 0 (x : (linFamDom SE) 0).1 ξ = ξ := by
  change ξ - RHO 0 _ ξ = 0 ↔ _
  rw [sub_eq_zero, eq_comm]

lemma isClosed_saFib (x : OO) :
    IsClosed (saFib J hsm G δ h0 hmono hA hδ hδ0 hG x : Set (SF 0)) :=
  ContinuousLinearMap.isClosed_ker _

/-- The fibre `P⁻¹(x) ≃ {ξ | ρ_a ξ = ξ}`. -/
def saFibEquiv (x : OO) :
    (saP J hsm G δ h0 hmono hA hδ hδ0 hG ⁻¹' {x}) ≃ saFib J hsm G δ h0 hmono hA hδ hδ0 hG x where
  toFun y := ⟨y.1.1.2, by
    rw [mem_saFib]
    have h := rho_of_mem_saK J hsm G δ h0 hmono hA hδ hδ0 hG y.1.2
    have hx : (y.1.1.1 : (linFamDom SE) 0) = x := congrArg Subtype.val y.2
    rwa [hx] at h⟩
  invFun ξ := ⟨⟨((x : (linFamDom SE) 0), ξ.1),
    mk_mem_saK J hsm G δ h0 hmono hA hδ hδ0 hG x.2 ((mem_saFib J hsm G δ h0 hmono hA hδ hδ0 hG).1
      ξ.2)⟩, Subtype.ext rfl⟩
  left_inv y := by
    have hx : (y.1.1.1 : (linFamDom SE) 0) = x := congrArg Subtype.val y.2
    exact Subtype.ext (Subtype.ext (Prod.ext hx.symm rfl))
  right_inv _ := rfl

instance (x : OO) : AddCommGroup (saP J hsm G δ h0 hmono hA hδ hδ0 hG ⁻¹' {x}) :=
  (saFibEquiv J hsm G δ h0 hmono hA hδ hδ0 hG x).addCommGroup

instance (x : OO) : Module ℝ (saP J hsm G δ h0 hmono hA hδ hδ0 hG ⁻¹' {x}) :=
  (saFibEquiv J hsm G δ h0 hmono hA hδ hδ0 hG x).module ℝ

lemma isLinearMap_saFib (x : OO) :
    IsLinearMap ℝ fun v : saP J hsm G δ h0 hmono hA hδ hδ0 hG ⁻¹' {x} =>
      (v.1 : (linFamDom SE) 0 × SF 0).2 :=
  ((saFib J hsm G δ h0 hmono hA hδ hδ0 hG x).subtype.comp
    ((saFibEquiv J hsm G δ h0 hmono hA hδ hδ0 hG x).linearEquiv ℝ).toLinearMap).isLinear

/-! ## 2. The strong bundle chart and the strong bundle -/

/-- The base point `0 ∈ O`. -/
def saO0 : OO := ⟨0, zero_mem_saO J hsm G δ h0 hmono hA hδ hδ0 hG⟩

/-- The base point `(0, 0) ∈ K`. -/
def saK0 : KK := ⟨(0, 0), mk_mem_saK J hsm G δ h0 hmono hA hδ hδ0 hG
  (zero_mem_saO J hsm G δ h0 hmono hA hδ hδ0 hG) (map_zero _)⟩

/-- The M-polyfold `O` (the retract with its one chart). -/
abbrev saBase : MPolyfold OO :=
  retractPolyfold (saO_isScRetract J hsm G δ h0 hmono hA hδ hδ0 hG)
    (saO0 J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- The one chart of `O`. -/
abbrev saBaseChart : MChart OO :=
  retractChart (saO_isScRetract J hsm G δ h0 hmono hA hδ hδ0 hG)
    (saO0 J hsm G δ h0 hmono hA hδ hδ0 hG)

open scoped Classical in
/-- The bundle chart `K → (ℂ ⊕ H^{3,δ₀}_c) ⊕ fibScN`, the inclusion. -/
def saChartPE : PartialEquiv KK ((linFamDom SE) 0 × SF 0) where
  toFun y := y.1
  invFun p := if h : p ∈ KK then ⟨p, h⟩ else saK0 J hsm G δ h0 hmono hA hδ hδ0 hG
  source := univ
  target := KK
  map_source' y _ := y.2
  map_target' _ _ := mem_univ _
  left_inv' y _ := by simp [y.2]
  right_inv' p hp := by simp [hp]

/-- **The strong bundle chart of `K → O`**: over the chart `O → O`, the strong bundle retraction
`R` on `U ◁ fibScN` and the inclusion `K → U ◁ fibScN`. -/
def saChart : StrongBundleChart (saBase J hsm G δ h0 hmono hA hδ hδ0 hG)
    (saP J hsm G δ h0 hmono hA hδ hδ0 hG) where
  φ := saBaseChart J hsm G δ h0 hmono hA hδ hδ0 hG
  isChart := isChart_retractChart _ _
  F := SF
  U := saBU J hsm G δ h0 hmono hA hδ hδ0 hG
  R := saR J hsm G δ h0 hmono hA hδ hδ0 hG
  relOpen := saBU_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG
  isRetraction := saR_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG
  base_retract := rfl
  toPartialEquiv := saChartPE J hsm G δ h0 hmono hA hδ hδ0 hG
  source_eq := preimage_univ.symm
  target_eq := rfl
  continuousOn_toFun :=
    (continuous_subtype_val : Continuous fun y : KK => (y : (linFamDom SE) 0 × SF 0)).continuousOn
  continuousOn_invFun := by
    classical
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (KK).domRestrict (saChartPE J hsm G δ h0 hmono hA hδ hδ0 hG).symm = fun y => y := by
      funext y
      change (if h : (y : (linFamDom SE) 0 × SF 0) ∈ KK then (⟨y, h⟩ : KK) else _) = y
      rw [dif_pos y.2]
    change Continuous ((KK).domRestrict (saChartPE J hsm G δ h0 hmono hA hδ hδ0 hG).symm)
    rw [e]; exact continuous_id
  covers _ _ := rfl
  fiber_linear x _ := isLinearMap_saFib J hsm G δ h0 hmono hA hδ hδ0 hG x

/-- **The strong bundle `K → O`** (Definition 2.6.5), with its one chart `saChart`. -/
def saBundle : StrongBundle (saBase J hsm G δ h0 hmono hA hδ hδ0 hG)
    (saP J hsm G δ h0 hmono hA hδ hδ0 hG) where
  continuous := continuous_saP J hsm G δ h0 hmono hA hδ hδ0 hG
  surjective x := ⟨⟨((x : (linFamDom SE) 0), 0),
    mk_mem_saK J hsm G δ h0 hmono hA hδ hδ0 hG x.2 (map_zero _)⟩, rfl⟩
  banachable x := by
    have : CompleteSpace (saFib J hsm G δ h0 hmono hA hδ hδ0 hG x) :=
      (isClosed_saFib J hsm G δ h0 hmono hA hδ hδ0 hG x).completeSpace_coe
    exact ⟨saFib J hsm G δ h0 hmono hA hδ hδ0 hG x, inferInstance, inferInstance, inferInstance,
      ⟨{ toLinearEquiv := (saFibEquiv J hsm G δ h0 hmono hA hδ hδ0 hG x).linearEquiv ℝ
         continuous_toFun := ((continuous_snd.comp continuous_subtype_val).comp
            continuous_subtype_val).subtype_mk _
         continuous_invFun := ((continuous_const.prodMk continuous_subtype_val).subtype_mk
            _).subtype_mk _ }⟩⟩
  atlas :=
    { charts := {saChart J hsm G δ h0 hmono hA hδ hδ0 hG}
      compatible := by
        rintro c hc c' hc'
        rw [mem_singleton_iff.1 hc, mem_singleton_iff.1 hc']
        exact StrongBundleChart.compatible_self _
      cover := fun _ => ⟨saChart J hsm G δ h0 hmono hA hδ hδ0 hG, mem_singleton _, mem_univ _⟩ }

lemma isChart_saChart :
    (saBundle J hsm G δ h0 hmono hA hδ hδ0 hG).IsChart (saChart J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  StrongBundle.isChart_of_mem (B := saBundle J hsm G δ h0 hmono hA hδ hδ0 hG) (mem_singleton _)

/-! ## 3. The Cauchy–Riemann section -/

/-- **The Cauchy–Riemann section of `K → O`**: `x ↦ saDbar x = (x, fGlue x)`. -/
def saSec (x : OO) : KK :=
  ⟨saDbar J hsm G δ h0 hmono hA hδ hδ0 hG x.1, saDbar_mapsTo J hsm G δ h0 hmono hA hδ hδ0 hG x.2⟩

lemma saSec_val (x : OO) :
    (saSec J hsm G δ h0 hmono hA hδ hδ0 hG x : (linFamDom SE) 0 × SF 0) =
      ((x : (linFamDom SE) 0), FG x) :=
  saDbar_eq_of_mem_saO J hsm G δ h0 hmono hA hδ hδ0 hG _ x.2

lemma saO_subset_saBU : OO ⊆ saBU J hsm G δ h0 hmono hA hδ hδ0 hG := fun x hx =>
  ((mem_saO_iff J hsm G δ h0 hmono hA hδ hδ0 hG x).1 hx).1

lemma continuous_saSec : Continuous (saSec J hsm G δ h0 hmono hA hδ hδ0 hG) := by
  have hf := (isScSmooth_fGlue_std J hsm G δ h0 hmono hA hδ hδ0 hG).isSc1.isSc0.continuousOn_base
  have hc : Continuous fun x : OO => FG x :=
    (hf.mono ((saO_subset_saBU J hsm G δ h0 hmono hA hδ hδ0 hG).trans
      (saBU_subset_glueU J hsm G δ h0 hmono hA hδ hδ0 hG))).comp_continuous
      continuous_subtype_val fun x => x.2
  have e : saSec J hsm G δ h0 hmono hA hδ hδ0 hG = fun x =>
      ⟨((x : (linFamDom SE) 0), FG x), by
        rw [← saSec_val]; exact (saSec J hsm G δ h0 hmono hA hδ hδ0 hG x).2⟩ :=
    funext fun x => Subtype.ext (saSec_val J hsm G δ h0 hmono hA hδ hδ0 hG x)
  rw [e]
  exact (continuous_subtype_val.prodMk hc).subtype_mk _

/-- **The Cauchy–Riemann section is an sc-smooth section of the strong bundle `K → O`**
(Definition 2.6.6), from `saDbar_isScSmoothSection_std` in the one chart. -/
theorem saSec_isScSmoothSection :
    (saBundle J hsm G δ h0 hmono hA hδ hδ0 hG).IsScSmoothSection
      (saSec J hsm G δ h0 hmono hA hδ hδ0 hG) := by
  classical
  refine ⟨fun x => Subtype.ext rfl, MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ
    (continuous_saSec J hsm G δ h0 hmono hA hδ hδ0 hG).continuousOn fun x _ => ?_⟩
  refine ⟨saBaseChart J hsm G δ h0 hmono hA hδ hδ0 hG,
    (saChart J hsm G δ h0 hmono hA hδ hδ0 hG).toMChart
      (saBundle J hsm G δ h0 hmono hA hδ hδ0 hG).continuous, univ,
    isChart_retractChart _ _,
    (saBundle J hsm G δ h0 hmono hA hδ hδ0 hG).isChart_toMChart (mem_singleton _), isOpen_univ,
    mem_univ x, fun _ _ => ⟨mem_univ _, mem_univ _⟩, fun _ _ => mem_univ _, ?_⟩
  have himg : (saBaseChart J hsm G δ h0 hmono hA hδ hδ0 hG) '' univ = OO := by
    ext v
    constructor
    · rintro ⟨y, -, rfl⟩; exact y.2
    · intro hv; exact ⟨⟨v, hv⟩, mem_univ _, rfl⟩
  rw [himg]
  refine (saDbar_isScSmoothSection_std J hsm G δ h0 hmono hA hδ hδ0 hG).isScSmooth.congr
    fun v hv => ?_
  have h1 : ((saBaseChart J hsm G δ h0 hmono hA hδ hδ0 hG).toPartialEquiv.symm v :
      (linFamDom SE) 0) = v :=
    (saBaseChart J hsm G δ h0 hmono hA hδ hδ0 hG).toPartialEquiv.right_inv hv
  change saDbar J hsm G δ h0 hmono hA hδ hδ0 hG v = saDbar J hsm G δ h0 hmono hA hδ hδ0 hG
    ((saBaseChart J hsm G δ h0 hmono hA hδ hδ0 hG).toPartialEquiv.symm v : (linFamDom SE) 0)
  rw [h1]

/-- **The Cauchy–Riemann section is regularizing** (Definition 3.1.16): Proposition 4.7 for
`fGlue`, since its principal part on `O` is `fGlue`. -/
theorem saSec_regularizing (m : ℕ) (x : OO)
    (hx : x ∈ (saBase J hsm G δ h0 hmono hA hδ hδ0 hG).levelSet m)
    (hfx : saSec J hsm G δ h0 hmono hA hδ hδ0 hG x ∈
      (saBundle J hsm G δ h0 hmono hA hδ hδ0 hG).doubleLevel m (m + 1)) :
    x ∈ (saBase J hsm G δ h0 hmono hA hδ hδ0 hG).levelSet (m + 1) := by
  rw [(saBase J hsm G δ h0 hmono hA hδ hδ0 hG).mem_levelSet_iff (isChart_retractChart _ _)
    (mem_univ x)] at hx ⊢
  obtain ⟨z0, hz0⟩ := hx
  let z : (linFamDom SE) m := z0
  have hz : (linFamDom SE).toBase m z = (x : (linFamDom SE) 0) := hz0
  have h2 := (hfx (saChart J hsm G δ h0 hmono hA hδ hδ0 hG) (mem_singleton _) (mem_univ _)).2
  change (saSec J hsm G δ h0 hmono hA hδ hδ0 hG x : (linFamDom SE) 0 × SF 0).2 ∈ _ at h2
  rw [saSec_val] at h2
  have hzU : z ∈ (linFamDom SE).lvlSet (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) m := by
    rw [ScBanach.mem_lvlSet, hz]
    exact saBU_subset_glueU J hsm G δ h0 hmono hA hδ hδ0 hG
      (saO_subset_saBU J hsm G δ h0 hmono hA hδ hδ0 hG x.2)
  have h3 := (memoir_proposition_4_7_glue_std J hsm G δ h0 hmono hA hδ hδ0 hG).2 m z hzU
    (by rw [hz]; exact h2)
  rw [hz] at h3
  exact h3

end GWMemoir
