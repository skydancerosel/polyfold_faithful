import GWMemoir.SaFredBundle
import GWMemoir.GlueNodalProps

/-!
# The sc-Fredholm germ of the Cauchy–Riemann section at the nodal point

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.11 and 3.1.16 (pp. 96–97),
and HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.8
(p. 104), at the nodal constant map, on the strong bundle `K → O` of `GWMemoir.SaFredBundle`.

* **`memoir_proposition_4_8_saBU_std`**: Proposition 4.8 (sc-smooth, and `fGlue - fGlue(0)`
  conjugated near `0` to a basic germ) on `U = {|a| < a₂}`.
* **`saSec_isScFredholmGerm2021_zero`**: the Cauchy–Riemann section is an sc-Fredholm germ
  (Definition 3.1.11, 2021 filling) at the nodal point `0 ∈ O`, in the one chart of `K → O`,
  with the filling `fGlue` (`memoir_proposition_4_8_filled_std`) and `s = fGlue(0) = 0`
  (`isScFredholmGerm2021_of_prop_4_8`).
* **`saSec_index_zero`**: at `0` the linearization `Dg(0)` of the filling is sc-Fredholm of index
  `dim E + 2`, with `Dr(0) = 1` and `ρ(0) = 1`, so the linearization `Tf(0)` of the section
  (`Dg(0)` on `T₀O = range Dr(0)` into `range ρ(0)`) is `Dg(0)` itself: the index of `D` on the
  slice `a = 0` (`dim E`) plus the dimension `2` of the gluing parameter.
* **`saSec_isScFredholmSection2021_iff`**: the section is sc-Fredholm (Definition 3.1.16) exactly
  when it is an sc-Fredholm germ at the smooth points of `O` other than `0`; the sc-smoothness,
  the regularity and the germ at `0` are proved.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev Polyfold.StrongRetr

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
local notation "OO" => saO J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "UU" => saBU J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "BB" => saBundle J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "CC" => saChart J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SS" => saSec J hsm G δ h0 hmono hA hδ hδ0 hG

/-! ## 1. Proposition 4.8 on `U` -/

/-- **Memoir Proposition 4.8, p. 104, on `U = {|a| < a₂}`**: `fGlue` is sc-smooth on `U` and
`fGlue - fGlue(0)` is conjugated near `0` to a basic germ. -/
theorem memoir_proposition_4_8_saBU_std : Prop_4_8 UU (FG) := by
  obtain ⟨hs, V, hV, h0V, hconj⟩ := memoir_proposition_4_8_glue_std J hsm G δ h0 hmono hA hδ hδ0 hG
  have hsub := saBU_subset_glueU J hsm G δ h0 hmono hA hδ hδ0 hG
  have h0U := zero_mem_saBU J hsm G δ h0 hmono hA hδ hδ0 hG
  refine ⟨hs.of_subset isScDomain_linFamU hsub, V, hV, h0V, ?_⟩
  exact hconj.of_subset (relOpen_of_isOpen (isOpen_linFamU.inter hV)) ⟨hsub h0U, h0V⟩
    (relOpen_of_isOpen (isOpen_linFamU.inter hV)) (fun x hx => ⟨hsub hx.1, hx.2⟩) ⟨h0U, h0V⟩

/-! ## 2. The sc-Fredholm germ at `0` -/

lemma saO0_mem_smoothSet :
    saO0 J hsm G δ h0 hmono hA hδ hδ0 hG ∈ (saBase J hsm G δ h0 hmono hA hδ hδ0 hG).smoothSet :=
  (MPolyfold.mem_smoothSet_iff (isChart_retractChart _ _) (mem_univ _)).2
    (linFamDom SE).smooth.zero_mem

/-- The principal part of the section in the chart is `fGlue` on `O`. -/
lemma saChart_principal {x : (linFamDom SE) 0} (hx : x ∈ OO) :
    (CC).principal (SS) x = FG x := by
  have h1 : ((saBaseChart J hsm G δ h0 hmono hA hδ hδ0 hG).toPartialEquiv.symm x :
      (linFamDom SE) 0) = x :=
    (saBaseChart J hsm G δ h0 hmono hA hδ hδ0 hG).toPartialEquiv.right_inv hx
  change ((SS) ((saBaseChart J hsm G δ h0 hmono hA hδ hδ0 hG).toPartialEquiv.symm x) :
    (linFamDom SE) 0 × SF 0).2 = _
  rw [saSec_val, h1]

/-- **`fGlue` is a filled version of the principal part of the section in the chart.** -/
theorem saChart_isFilledVersion :
    IsFilledVersion (CC).relOpen (CC).isRetraction (zero_mem_saBU J hsm G δ h0 hmono hA hδ hδ0 hG)
      ((CC).principal (SS)) (FG) := by
  have h := memoir_proposition_4_8_filled_std J hsm G δ h0 hmono hA hδ hδ0 hG
  exact ⟨h.isScSmooth, ⟨Eventually.of_forall fun x hx =>
      saChart_principal J hsm G δ h0 hmono hA hδ hδ0 hG hx,
    h.filler.mem_of_fixed, h.filler.isSc1, h.filler.linearization⟩⟩

/-- **The Cauchy–Riemann section is an sc-Fredholm germ at the nodal point** (Definition 3.1.11
with the 2021 filling): in the chart of `K → O`, `fGlue` fills the section and, with the
constant `s = fGlue(0)`, `fGlue - s` is conjugated near `0` to a basic germ. -/
theorem saSec_isScFredholmGerm2021_zero :
    (BB).IsScFredholmGerm2021 (SS) (saO0 J hsm G δ h0 hmono hA hδ hδ0 hG) := by
  have h0O : (0 : (linFamDom SE) 0) ∈ r (CC).R '' (CC).U :=
    zero_mem_saO J hsm G δ h0 hmono hA hδ hδ0 hG
  exact isScFredholmGerm2021_of_prop_4_8 (isChart_saChart J hsm G δ h0 hmono hA hδ hδ0 hG)
    (saO0_mem_smoothSet J hsm G δ h0 hmono hA hδ hδ0 hG) (mem_univ _) rfl
    (zero_mem_saBU J hsm G δ h0 hmono hA hδ hδ0 hG)
    ((saChart_isFilledVersion J hsm G δ h0 hmono hA hδ hδ0 hG).isFilling2021 h0O)
    (memoir_proposition_4_8_saBU_std J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- The section vanishes at the nodal point: `fGlue(0, 0) = D 0 = 0`. -/
lemma saSec_zero :
    ((SS) (saO0 J hsm G δ h0 hmono hA hδ hδ0 hG) : (linFamDom SE) 0 × SF 0) = 0 := by
  rw [saSec_val]
  refine Prod.ext rfl ?_
  change FG (0, 0) = 0
  rw [fGlue_zero, map_zero]

/-! ## 3. The index at `0` -/

lemma zero_mem_lvlSet_saBU : (0 : (linFamDom SE) 1) ∈ (linFamDom SE).lvlSet UU 1 := by
  rw [ScBanach.mem_lvlSet, map_zero]
  exact zero_mem_saBU J hsm G δ h0 hmono hA hδ hδ0 hG

lemma zero_mem_smoothLvl : (0 : (linFamDom SE) 1) ∈ (linFamDom SE).smoothLvl 1 := by
  change (linFamDom SE).toBase 1 0 ∈ ((linFamDom SE).smooth : Set _)
  rw [map_zero]
  exact (linFamDom SE).smooth.zero_mem

lemma saR_ρCLM_zero :
    ρCLM (CC).isRetraction (zero_mem_saBU J hsm G δ h0 hmono hA hδ hδ0 hG) =
      ContinuousLinearMap.id ℝ (SF 0) :=
  ContinuousLinearMap.ext fun v => saFLvl_zero J hsm G δ h0 hmono hA hδ hδ0 hG 0 v

/-- **The index at the nodal point**: the linearization `Dg(0)` of the filling `fGlue` on `U` is
sc-Fredholm of index `dim E + 2`, and `Dr(0) = 1`, `ρ(0) = 1`, so `Dg(0)` is the linearization
`Tf(0) : T₀O → K₀` of the section. -/
theorem saSec_index_zero :
    ∃ hf : IsScSmooth UU (FG),
      IsScFredholm (derivOpAt hf (zero_mem_lvlSet_saBU J hsm G δ h0 hmono hA hδ hδ0 hG)
        (zero_mem_smoothLvl J hsm G δ h0 hmono hA hδ hδ0 hG)) ∧
      scIndex (derivOpAt hf (zero_mem_lvlSet_saBU J hsm G δ h0 hmono hA hδ hδ0 hG)
        (zero_mem_smoothLvl J hsm G δ h0 hmono hA hδ hδ0 hG)) = Module.finrank ℝ E + 2 ∧
      scDeriv UU (r (CC).R) 0 = ContinuousLinearMap.id ℝ _ ∧
      ρCLM (CC).isRetraction (zero_mem_saBU J hsm G δ h0 hmono hA hδ hδ0 hG) =
        ContinuousLinearMap.id ℝ (SF 0) := by
  have hf := isScSmooth_fGlue_std J hsm G δ h0 hmono hA hδ hδ0 hG
  have hsub := saBU_subset_glueU J hsm G δ h0 hmono hA hδ hδ0 hG
  refine ⟨hf.of_subset isScDomain_linFamU hsub, ?_⟩
  rw [derivOpAt_eq_of_subset isScDomain_linFamU hsub hf]
  obtain ⟨h1, h2⟩ := memoir_proposition_4_23_glue_one J hsm G δ h0 hmono hA hδ hδ0 hG hf
    ((linFamDom SE).lvlSet_mono hsub 1 (zero_mem_lvlSet_saBU J hsm G δ h0 hmono hA hδ hδ0 hG))
    (zero_mem_smoothLvl J hsm G δ h0 hmono hA hδ hδ0 hG)
  exact ⟨h1, h2, saBU_scDeriv_r J hsm G δ h0 hmono hA hδ hδ0 hG,
    saR_ρCLM_zero J hsm G δ h0 hmono hA hδ hδ0 hG⟩

/-! ## 4. The sc-Fredholm property -/

/-- **The sc-Fredholm property of the section, reduced to the smooth points `x ≠ 0`**
(Definition 3.1.16): the section is sc-smooth, regularizing and an sc-Fredholm germ at `0`, so it
is sc-Fredholm exactly when it is an sc-Fredholm germ at every other smooth point of `O`. -/
theorem saSec_isScFredholmSection2021_iff :
    (BB).IsScFredholmSection2021 (SS) ↔
      ∀ x ∈ (saBase J hsm G δ h0 hmono hA hδ hδ0 hG).smoothSet,
        x ≠ saO0 J hsm G δ h0 hmono hA hδ hδ0 hG → (BB).IsScFredholmGerm2021 (SS) x := by
  refine ⟨fun h x hx _ => h.germ x hx, fun h => ⟨saSec_isScSmoothSection J hsm G δ h0 hmono hA
    hδ hδ0 hG, fun m x hx hfx => saSec_regularizing J hsm G δ h0 hmono hA hδ hδ0 hG m x hx hfx,
    fun x hx => ?_⟩⟩
  by_cases hx0 : x = saO0 J hsm G δ h0 hmono hA hδ hδ0 hG
  · subst hx0
    exact saSec_isScFredholmGerm2021_zero J hsm G δ h0 hmono hA hδ hδ0 hG
  · exact h x hx hx0

end GWMemoir
