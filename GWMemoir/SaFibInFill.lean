import GWMemoir.SaFibIn
import Polyfold.Chapter3.FillerLinearization
import Polyfold.Chapter3.NonVacuity

/-!
# The filled version over `O`: Proposition 4.8

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.8 (p. 104),
with Definition 3.1.4 of the book (fillers).  On the strong bundle retraction
`R((a, v), ξ) = ((a, π_a v), ρ_a ξ)` over `U = {|a| < a₂}` (`GWMemoir.SaFibBundle`), the filled
section `fGlue` is a filled version of the Cauchy–Riemann section `saDbar` of `K → O`:

* (1) `fGlue = saDbar` on `O` (`saFLvl_fGlue_of_mem_saO`);
* (2) a point `y ∈ U` with `ρ_a(fGlue y) = fGlue y` lies in `O` (**`mem_saO_of_rho`**): by
  (4.18) on the whole cylinder `⊖̂_a(fGlue y) = ∂̄₀ ⊖_a(η)`, and Proposition 4.15 centred at
  `R/2` (`glKE_anti_filled`) bounds `(c', ⊖_a(η))` by it, so `⊖_a(η) = 0`: the node pairs of `η`
  lie in the core of Theorem 2.49;
* (3) `y ↦ [1 - ρ_a](fGlue y)` is sc-smooth on `U`; `Dr(0) = 1` (**`saBU_scDeriv_r`**: `r` is
  the identity on the lines `(b, 0)` and `(0, w)`, `π_a 0 = 0` and `π_0 = 1`) and `ρ_0 = 1`, so
  both kernels of condition (3) are `0`.

**`memoir_proposition_4_8_filled_std`** puts them together with the sc-smoothness of `fGlue` on `U`
(`glueKScSmooth_std`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff shH glLength glTwist isCutoff_stdCutoff)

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
local notation "RR" => saR J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "UU" => saBU J hsm G δ h0 hmono hA hδ hδ0 hG

/-! ## 1. Condition (2): where `ρ` is the identity on `fGlue`, the point lies in `O` -/

lemma shH_eq_zero {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {c θ : ℝ} {u : H k hd} (h : shH c θ u = 0) :
    u = 0 := by
  have e := congrArg (shH (-c) (-θ)) h
  rwa [Neck.shH_comp_shH, neg_add_cancel, neg_add_cancel, Neck.shH_zero_zero, map_zero] at e

/-- **A point of `U` at which `ρ_a` is the identity on the filled section lies in `O`.**  For
`a ≠ 0`: `⊖̂_a(fGlue y) = 0`, hence `∂̄₀ ⊖_a(η) = 0` (`glKE_antiGlue_univ`), hence `c' = 0` and
`-(1 - β_a) r⁺ + β_a τr⁻ = 0` (`glKE_anti_filled`), i.e. the anti-gluing part of `Φ_a` vanishes
on every node pair of `η`, and `π_a η = η`. -/
theorem mem_saO_of_rho (y : (linFamDom SE) 0) (hy : y ∈ UU) (hρ : RHO 0 y.1 (FG y) = FG y) :
    y ∈ saO J hsm G δ h0 hmono hA hδ hδ0 hG := by
  obtain ⟨a, η⟩ := y
  rw [mem_saO_iff]
  refine ⟨hy, ?_⟩
  change ‖a‖ < saA2 hG at hy
  change PI a η = η
  by_cases ha : a = 0
  · subst ha
    exact saProj_zero J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff η
  have h1 : ‖a‖ < saA1 hG := hy.trans_le (saA2_le_a1 hG)
  have h2 : ‖a‖ < glA0 hG := hy.trans_le (saA2_le_a0 hG)
  have hR : 4 ≤ glLength a := by
    have := saA1_len hG ha h1
    have := saSig_one hG
    linarith
  change RHO 0 a (FG (a, η)) = FG (a, η) at hρ
  rw [fGlue_of_ne J hsm G δ h0 hmono hA hδ hδ0 hG ha h2 η] at hρ
  have hanti := (saFLvl_eq_self_iff_anti J hsm G δ h0 hmono hA hδ hδ0 hG ⟨ha, h2⟩ _).1 hρ
  obtain ⟨C, -, hest⟩ := glKE_anti_filled J hsm G δ h0 hmono hA hδ hδ0 hG
  have hz := hest a ha h2 hR η
  have e0 : (fun k => shH (-(glLength a / 2)) 0 (glAnti δ h0 hmono isCutoff_stdCutoff (glLength a)
      (glTwist a) (glNodeX A) (glNodeY A) 0 k
        (filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha h2 0 η).1)) = 0 :=
    funext fun k => by rw [hanti k, map_zero]; rfl
  rw [e0, norm_zero, mul_zero] at hz
  have hX := norm_le_zero_iff.1 hz
  refine (saProj_eq_self_iff J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff ha h1 η).2
    fun k => ?_
  have hC : glC δ h0 hmono (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k η.1 = 0 :=
    congrFun (congrArg Prod.fst hX) k
  have hW : glAntiW δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A)
      (glNodeY A) 0 k η.1 = 0 := by
    have e := congrFun (congrArg Prod.snd hX) k
    refine shH_eq_zero (inclH_injective _ _ _ _ (e.trans (map_zero _).symm))
  change (Neck.Phi δ h0 hmono isCutoff_stdCutoff (Neck.two_le_glLength ha (saA1_half hG h1))
    (glTwist a) 0 (nodePairE δ h0 hmono 0 k η.1)).2 = 0
  refine Prod.ext ?_ ?_
  · rw [← glC_eq_phi δ h0 hmono isCutoff_stdCutoff, hC]; rfl
  · rw [← glAntiW_eq_phi δ h0 hmono isCutoff_stdCutoff, hW]; rfl

/-! ## 2. `Dr(0) = 1` -/

/-- `(b, w) ↦ (b, 0)` on `ℂ ⊕ H^{3,δ₀}_c`. -/
def saLinA : ScOperator (linFamDom SE) (linFamDom SE) where
  lvl _ := (ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  incl_comm m _ := Prod.ext rfl (map_zero ((SE).incl m))

/-- `(b, w) ↦ (0, w)` on `ℂ ⊕ H^{3,δ₀}_c`. -/
def saLinV : ScOperator (linFamDom SE) (linFamDom SE) where
  lvl _ := (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  incl_comm m _ := Prod.ext (map_zero ((ScBanach.const ℂ).incl m)) rfl

lemma zero_mem_saBU : (0 : (linFamDom SE) 0) ∈ UU := by
  change ‖(0 : ℂ)‖ < saA2 hG
  rw [norm_zero]
  exact saA2_pos hG

/-- `r` is the identity on the points `(b, 0)`: `π_b 0 = 0`. -/
lemma r_comp_saLinA :
    StrongRetr.r RR ∘ saLinA J hsm G δ h0 hmono hA hδ hδ0 hG 0 =
      saLinA J hsm G δ h0 hmono hA hδ hδ0 hG 0 :=
  funext fun _ => Prod.ext rfl (map_zero _)

/-- `r` is the identity on the points `(0, w)`: `π_0 = 1`. -/
lemma r_comp_saLinV :
    StrongRetr.r RR ∘ saLinV J hsm G δ h0 hmono hA hδ hδ0 hG 0 =
      saLinV J hsm G δ h0 hmono hA hδ hδ0 hG 0 :=
  funext fun p => Prod.ext rfl (saProj_zero J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff p.2)

/-- `Dr(0) T = T` for an sc-operator `T` mapping `U` into `U` with `r ∘ T = T`. -/
lemma scDeriv_r_of_comp (T : ScOperator (linFamDom SE) (linFamDom SE)) (hT : MapsTo (T 0) UU UU)
    (hrT : StrongRetr.r RR ∘ T 0 = T 0) (h : (linFamDom SE) 0) :
    scDeriv UU (StrongRetr.r RR) 0 (T 0 h) = T 0 h := by
  have hU := saBU_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG
  have hD : IsScDomain (linFamDom SE) UU := isScDomain_linFamU
  have hR := saR_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG
  have hx : (0 : (linFamDom SE) 1) ∈ (linFamDom SE).lvlSet UU 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]
    exact zero_mem_saBU J hsm G δ h0 hmono hA hδ hδ0 hG
  have key := scDeriv_comp_apply' hU hU (T.isScSmooth hD).isSc1
    (StrongRetr.r_isScSmooth hU hR).isSc1 hT hx h
  rw [ScOperator.levelMap_eq, map_zero, T.scDeriv_eq hD hx, hrT, T.scDeriv_eq hD hx] at key
  exact key

/-- **`Dr(0) = 1`** for the base retraction `r(a, v) = (a, π_a v)` of `R`. -/
theorem saBU_scDeriv_r :
    scDeriv UU (StrongRetr.r RR) 0 = ContinuousLinearMap.id ℝ ((linFamDom SE) 0) := by
  refine ContinuousLinearMap.ext fun h => ?_
  have e : h = saLinA J hsm G δ h0 hmono hA hδ hδ0 hG 0 h +
      saLinV J hsm G δ h0 hmono hA hδ hδ0 hG 0 h :=
    Prod.ext (add_zero h.1).symm (zero_add h.2).symm
  rw [ContinuousLinearMap.id_apply, e, map_add,
    scDeriv_r_of_comp J hsm G δ h0 hmono hA hδ hδ0 hG _ (fun p hp => hp)
      (r_comp_saLinA J hsm G δ h0 hmono hA hδ hδ0 hG),
    scDeriv_r_of_comp J hsm G δ h0 hmono hA hδ hδ0 hG _
      (fun _ _ => zero_mem_saBU J hsm G δ h0 hmono hA hδ hδ0 hG)
      (r_comp_saLinV J hsm G δ h0 hmono hA hδ hδ0 hG)]

/-! ## 3. The filled version -/

lemma saR_r_image : StrongRetr.r RR '' UU = saO J hsm G δ h0 hmono hA hδ hδ0 hG := rfl

/-- `y ↦ [1 - ρ_a](fGlue y)` is sc-smooth on `U`. -/
theorem isScSmooth_fGlue_sub_saFLvl :
    IsScSmooth UU fun y : (linFamDom SE) 0 => FG y - RHO 0 y.1 (FG y) := by
  have hD : IsScDomain (linFamDom SE) UU := isScDomain_linFamU
  have hX : IsScDomain (linFamDom SF) (linFamU SF (glA0 hG)) := isScDomain_linFamU
  have hf : IsScSmooth UU (FG) :=
    (isScSmooth_fGlue_K J hsm G δ h0 hmono hA hδ hδ0 hG
      (glueKScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG)).of_subset hD
      (saBU_subset_glueU J hsm G δ h0 hmono hA hδ hδ0 hG)
  have hfst : IsScSmooth UU fun p : (linFamDom SE) 0 => p.1 :=
    ((ScBanach.const ℂ).prodFstOp SE).isScSmooth hD
  have hrho := IsScSmooth.comp hD hX (saFProj_isScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hfst.scPair hD hf) fun p hp => show ‖p.1‖ < glA0 hG from lt_of_lt_of_le hp (saA2_le_a0 hG)
  exact (hf.sub hD hrho).congr hD fun _ _ => rfl

/-- **`fGlue` fills the Cauchy–Riemann section of `K → O`** (Definition 3.1.4 of the book, on
all of `U`): (1) `fGlue = saDbar` on `O`; (2) `ρ_a(fGlue y) = fGlue y` puts `y ∈ U` in `O`;
(3) `y ↦ [1 - ρ_a](fGlue y)` is sc-smooth, and `ker Dr(0) = 0 = ker ρ_0`. -/
theorem saDbar_isFillerOf_std :
    IsFillerOf (saBU_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG)
      (saR_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG)
      (zero_mem_saBU J hsm G δ h0 hmono hA hδ hδ0 hG)
      (fun x => (saDbar J hsm G δ h0 hmono hA hδ hδ0 hG x).2) (FG) where
  eq_on := Eventually.of_forall fun x hx =>
    saFLvl_fGlue_of_mem_saO J hsm G δ h0 hmono hA hδ hδ0 hG x hx
  mem_of_fixed := Eventually.of_forall fun y hy hρ =>
    mem_saO_of_rho J hsm G δ h0 hmono hA hδ hδ0 hG y hy hρ.symm
  isSc1 := (isScSmooth_fGlue_sub_saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG).isSc1
  linearization := TrivialBundle.exists_kerEquiv_of_injective _ _ _
    (fun v hv => by rwa [saBU_scDeriv_r, ContinuousLinearMap.id_apply] at hv)
    fun v hv => by
      change RHO 0 0 v = 0 at hv
      rwa [saFLvl_zero] at hv

/-- **Proposition 4.8, the filled version** (p. 104), at the nodal constant map with the
standard neck charts: `fGlue` is sc-smooth on `U = {|a| < a₂}` and fills the Cauchy–Riemann
section `saDbar` of the strong bundle retract `K → O`. -/
theorem memoir_proposition_4_8_filled_std :
    IsFilledVersion (saBU_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG)
      (saR_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG)
      (zero_mem_saBU J hsm G δ h0 hmono hA hδ hδ0 hG)
      (fun x => (saDbar J hsm G δ h0 hmono hA hδ hδ0 hG x).2) (FG) where
  isScSmooth := (isScSmooth_fGlue_K J hsm G δ h0 hmono hA hδ hδ0 hG
      (glueKScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG)).of_subset isScDomain_linFamU
      (saBU_subset_glueU J hsm G δ h0 hmono hA hδ hδ0 hG)
  filler := saDbar_isFillerOf_std J hsm G δ h0 hmono hA hδ hδ0 hG

end GWMemoir
