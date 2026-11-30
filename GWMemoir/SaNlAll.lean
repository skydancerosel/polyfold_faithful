import GWMemoir.SaNlAllProp
import GWMemoir.SaFredNeIndex

/-!
# The nonlinear Cauchy–Riemann section of `K → O` is an sc-Fredholm section

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.4, 3.1.11 and 3.1.16, and HWZ,
*Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.8 (p. 104), for
the nonlinear section `x ↦ (x, f̃(x))` of `GWMemoir.SaNl` (`Q = E`, `J` any smooth almost complex
structure with `Γ` invertible, read through `J^χ`).

## The filling at a smooth point `e = (a₀, η₀)` of `O`

In the chart of `K → O` re-centred at `e`, the principal part of the section is
`v ↦ f̃(v + e)` on `O − e` (`saNlPe_apply`).  Since `[1 − ρ_a] f̃ = [1 − ρ_a] T_a`
(`fN_sub_saFLvl`), the map `y ↦ [1 − ρ_e(r_e y)] f̃(y + e)` is the one of the linear filling
`v ↦ fGlue(v + e)` (`saCentred_isFilledVersion` at `a₀ = 0`, `saCentred_isFilledVersion_ne` at
`a₀ ≠ 0`); so condition (3), with the isomorphism `ker Dr_e(0) ≅ ker ρ_e(0)`, is the one of
`fGlue`, and condition (2) is `mem_saO_of_rho_fN` (**`saNlCentred_isFilledVersion`**).

## Main results

* **`saNlSec_isScFredholmGerm2021`**: the nonlinear section is an sc-Fredholm germ at every smooth
  point of `O`: the sc⁺-section is the constant `f̃(e)`, and `f̃(· + e) − f̃(e)` is conjugated
  near `0` to a basic germ by `memoir_proposition_4_8_saNlT`.
* **`saNlSec_isScFredholmSection2021`**: the nonlinear Cauchy–Riemann section is an sc-Fredholm
  section of `K → O` (Definition 3.1.16).
* **`saNlCentred_index`**: at every smooth point `e` of `O`, in particular at every zero of the
  section, the linearization `Dg(0) = Df̃(e)` of the filling is sc-Fredholm of index `dim E + 2`;
  `ker Dr_e(0) = 0 ⊕ ker π_{a₀}` and `ρ_e(0) = ρ_{a₀}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev Polyfold.StrongRetr

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff glLength glTwist)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)
  (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "JJ" => N.D.acs
local notation "SE" => secScN JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "FG" => fGlue JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "FN" => N.fN hsm G δ h0 hmono hA hδ hδ0 hG
local notation "RHO" => saFLvl JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PI" => saProj JJ hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "OO" => saO JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "UU" => saBU JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "GU" => glueU JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "BB" => saBundle JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "CC" => saChart JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SN" => saNlSec N hsm G δ h0 hmono hA hδ hδ0 hG

/-! ## 1. The filling in the re-centred chart -/

section Centred

variable {n : ℕ} {W : ScBanach}
  {T : ScIso (saChart N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG).φ.model.E
    ((ScBanach.const (Fin n → ℝ)).prod W)}
  (hT : (saChart N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG).φ.model.C = T 0 ⁻¹' quadrant n W 0)
  {e : (linFamDom (secScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG)) 0}
  (he : e ∈ (linFamDom (secScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG)).smooth)

set_option hygiene false in
/-- `U_e`, in the binders `hT`, `he` of the lemmas below. -/
local notation "UE" => saUe JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he
set_option hygiene false in
/-- `R_e`, in the binders `hT`, `he` of the lemmas below. -/
local notation "RE" => saRe JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he

/-- The principal part of the nonlinear section in the chart re-centred at `e`. -/
def saNlPe : (linFamDom SE) 0 → SF 0 :=
  (saCentred JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he).principal (SN)

/-- The principal part in the re-centred chart is `v ↦ f̃(v + e)` on `O − e`. -/
lemma saNlPe_apply {v : (linFamDom SE) 0} (hv : v + e ∈ OO) :
    saNlPe N hsm G δ h0 hmono hA hδ hδ0 hG hT he v = FN (v + e) :=
  saNl_principal N hsm G δ h0 hmono hA hδ hδ0 hG hv

/-- **The linear filling at every smooth point of `O`**: `v ↦ fGlue(v + e)` fills the principal
part of the linear section in the chart re-centred at `e`. -/
theorem saCentred_isFilledVersion_all (heO : e ∈ OO) :
    IsFilledVersion (saUe_relOpen JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he)
      (saRe_isStrongBundleRetraction JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he)
      (zero_mem_saUe_of JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he heO)
      (saPe JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he) (fun v => FG (v + e)) := by
  by_cases h1 : e.1 = 0
  · exact saCentred_isFilledVersion JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he h1
  · exact saCentred_isFilledVersion_ne JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he heO h1

/-- **The nonlinear filling at every smooth point `e = (a₀, η₀)` of `O`** (Definition 3.1.4 of the
book): `v ↦ f̃(v + e)` is sc-smooth on `U_e` and fills the principal part of the nonlinear section
in the chart re-centred at `e`: (1) by `saNlPe_apply`; (2) by `mem_saO_of_rho_fN`; (3) since
`[1 − ρ_e(r_e y)] f̃(y + e) = [1 − ρ_e(r_e y)] fGlue(y + e)`, condition (3) of the linear filling,
at `a₀ = 0` and at `a₀ ≠ 0`. -/
theorem saNlCentred_isFilledVersion (heO : e ∈ OO) :
    IsFilledVersion (saUe_relOpen JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he)
      (saRe_isStrongBundleRetraction JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he)
      (zero_mem_saUe_of JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he heO)
      (saNlPe N hsm G δ h0 hmono hA hδ hδ0 hG hT he) (fun v => FN (v + e)) := by
  have hU := saUe_relOpen JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he
  have hD : IsScDomain (linFamDom SE) UE := hU.isScDomain
  have hRR := saR_isStrongBundleRetraction JJ hsm G δ h0 hmono hA hδ hδ0 hG
  have hmaps : MapsTo (fun v : (linFamDom SE) 0 => v + e) UE UU := fun v hv =>
    add_mem_of_mem_saUe JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he hv
  have hfill := (saCentred_isFilledVersion_all N hsm G δ h0 hmono hA hδ hδ0 hG hT he heO).filler
  have hfun : (fun y => FN (y + e) - ρ RE (r RE y) (FN (y + e))) =
      fun y => FG (y + e) - ρ RE (r RE y) (FG (y + e)) := funext fun y => by
    rw [saRe_ρ_r, saRe_ρ_r]
    exact fN_sub_saFLvl N hsm G δ h0 hmono hA hδ hδ0 hG (y + e)
  refine ⟨IsScSmooth.comp hD isScDomain_linFamU (N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG)
    (isScSmooth_add_const he hD)
    (fun v hv => saBU_subset_glueU JJ hsm G δ h0 hmono hA hδ hδ0 hG (hmaps hv)),
    ⟨?_, ?_, ?_, ?_⟩⟩
  · -- (1)
    refine Eventually.of_forall fun x hx => ?_
    obtain ⟨u, hu, rfl⟩ := hx
    have hO : r RE u + e ∈ OO := by
      rw [saRe_r_add]
      exact ⟨u + e, hmaps hu, rfl⟩
    exact saNlPe_apply N hsm G δ h0 hmono hA hδ hδ0 hG hT he hO
  · -- (2)
    refine Eventually.of_forall fun y hy hρ => ?_
    rw [saRe_ρ_r] at hρ
    have hO := mem_saO_of_rho_fN N hsm G δ h0 hmono hA hδ hδ0 hG (y + e) (hmaps hy) hρ.symm
    refine ⟨y, hy, ?_⟩
    have h2 := saRe_r_add JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he y
    rw [r_eq_self hRR hO] at h2
    exact add_right_cancel h2
  · -- (3), sc¹
    exact hfill.isSc1.congr fun y _ => (congrFun hfun y).symm
  · -- (3), the kernels
    obtain ⟨Φ, hΦ⟩ := hfill.linearization
    refine ⟨Φ, fun v => ?_⟩
    rw [hΦ v]
    change _ = scDeriv UE (fun y => FN (y + e) - ρ RE (r RE y) (FN (y + e))) 0 v
    rw [hfun]

variable (hχc : ∀ y ∈ closure (ncFrPol A), ∀ᶠ y' in 𝓝 y, N.chi y' = 0)

include hχc in
/-- **The linearization at a smooth point `e = (a₀, η₀)` of `O`**, in particular at a zero of the
nonlinear section: in the chart re-centred at `e`, the filling `g(v) = f̃(v + e)` has
`Dg(0) = Df̃(e)`, whose sc-operator is sc-Fredholm of index `dim E + 2`;
`ker Dr_e(0) = 0 ⊕ ker π_{a₀}` and `ρ_e(0) = ρ_{a₀}`. -/
theorem saNlCentred_index (heO : e ∈ OO) {e₁ : (linFamDom SE) 1}
    (he₁ : (linFamDom SE).toBase 1 e₁ = e) :
    ∃ (hf : IsScSmooth GU (FN)) (hx : e₁ ∈ (linFamDom SE).lvlSet GU 1)
      (hs : e₁ ∈ (linFamDom SE).smoothLvl 1),
      IsScFredholm (derivOpAt hf hx hs) ∧
      scIndex (derivOpAt hf hx hs) = Module.finrank ℝ E + 2 ∧
      scDeriv UE (fun v => FN (v + e)) 0 = scDeriv GU (FN) e₁ ∧
      (∀ h, scDeriv UE (r RE) 0 h = 0 ↔ h.1 = 0 ∧ PI e.1 h.2 = 0) ∧
      ∀ k, ρCLM (saRe_isStrongBundleRetraction JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he)
          (zero_mem_saUe_of JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he heO) k = RHO 0 e.1 k := by
  have hχ : ∀ y ∈ ncFrPol A, ∀ᶠ y' in 𝓝 y, N.chi y' = 0 := fun y hy => hχc y (subset_closure hy)
  have hf := N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG
  have hsub := saBU_subset_glueU JJ hsm G δ h0 hmono hA hδ hδ0 hG
  have heU := mem_saBU_of_mem_saO JJ hsm G δ h0 hmono hA hδ hδ0 hG heO
  have hx : e₁ ∈ (linFamDom SE).lvlSet GU 1 := by
    rw [ScBanach.mem_lvlSet, he₁]; exact hsub heU
  have hs : e₁ ∈ (linFamDom SE).smoothLvl 1 := by
    change (linFamDom SE).toBase 1 e₁ ∈ ((linFamDom SE).smooth : Set _)
    rw [he₁]; exact he
  have hmaps : MapsTo (fun v : (linFamDom SE) 0 => v + e) UE GU := fun v hv =>
    hsub (add_mem_of_mem_saUe JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he hv)
  have hx0 := zero_mem_lvlSet_saUe JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he heO
  have hD : scDeriv UE (fun v => FN (v + e)) 0 = scDeriv GU (FN) e₁ := by
    rw [scDeriv_comp_add_const (isOpen_saUe JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he)
      isOpen_linFamU hf.isSc1 he hmaps hx0 he₁, zero_add]
  obtain ⟨h1, h2⟩ := N.memoir_proposition_4_23_1_ncNode hsm G δ h0 hmono hA hδ hδ0 hG hχ hx hs
  exact ⟨hf, hx, hs, h1, h2, hD,
    saRe_scDeriv_r_eq_zero_iff JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he heO,
    saRe_ρCLM_apply JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he heO⟩

end Centred

/-! ## 2. The sc-Fredholm germs and the section -/

variable (hχc : ∀ y ∈ closure (ncFrPol A), ∀ᶠ y' in 𝓝 y, N.chi y' = 0)

include hχc in
/-- **The nonlinear Cauchy–Riemann section is an sc-Fredholm germ at every smooth point of `O`**
(Definition 3.1.11 of the book, with the 2021 filling): in the chart re-centred at
`e = (a₀, η₀)`, `v ↦ f̃(v + e)` fills the section (`saNlCentred_isFilledVersion`), the
sc⁺-section is the constant `f̃(e)`, and `f̃(· + e) − f̃(e)` is conjugated near `0` to a basic
germ (`memoir_proposition_4_8_saNlT`). -/
theorem saNlSec_isScFredholmGerm2021 (x : OO)
    (hxs : x ∈ (saBase JJ hsm G δ h0 hmono hA hδ hδ0 hG).smoothSet) :
    (BB).IsScFredholmGerm2021 (SN) x := by
  set e : (linFamDom SE) 0 := (x : (linFamDom SE) 0) with hedef
  have he : e ∈ (linFamDom SE).smooth :=
    (MPolyfold.mem_smoothSet_iff (isChart_retractChart _ _) (mem_univ _)).1 hxs
  have heO : e ∈ OO := x.2
  have heU := mem_saBU_of_mem_saO JJ hsm G δ h0 hmono hA hδ hδ0 hG heO
  have heG : e ∈ GU := saBU_subset_glueU JJ hsm G δ h0 hmono hA hδ hδ0 hG heU
  have ha0 : ‖e.1‖ < glA0 hG := (heU : ‖e.1‖ < saA2 hG).trans_le (saA2_le_a0 hG)
  have hf := N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG
  obtain ⟨n, W, T, hT⟩ := (CC).relOpen.isPartialQuadrant
  have h0c := zero_mem_saUe_of JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he heO
  have hcUo := isOpen_saUe JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he
  have hfill := (saNlCentred_isFilledVersion N hsm G δ h0 hmono hA hδ hδ0 hG hT he
    heO).isFilling2021 (zero_mem_saUe_O_of JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he heO)
  -- the constant sc⁺-section `f̃(e)`
  have hFe : FN e ∈ (SF).smooth := (SF).mem_smooth_iff.2 fun m => by
    obtain ⟨em, hem⟩ := (linFamDom SE).mem_smooth_iff.1 he m
    refine ⟨levelMap (FN) m em, ?_⟩
    rw [hf.isSc1.isSc0.toBase_levelMap (by rw [ScBanach.mem_lvlSet, hem]; exact heG), hem]
  obtain ⟨f₁, hf₁⟩ := (SF).mem_smooth_iff.1 hFe 1
  have hs : IsScSmooth (E := linFamDom SE) (F := (SF).shift)
      (saUe JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he) fun _ => f₁ :=
    isScSmooth_const_of_mem_smooth (saUe_relOpen JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he).isScDomain
      (mem_shift_smooth (by rw [hf₁]; exact hFe))
  have hs0 : (SF).toBase 1 ((fun _ => f₁) (0 : (linFamDom SE) 0)) = FN (0 + e) := by
    rw [hf₁, zero_add]
  -- Proposition 4.8 for `f̃(· + e)`
  obtain ⟨-, V, hVo, h0V, hconjG⟩ :=
    memoir_proposition_4_8_saNlT N hsm G δ h0 hmono hA hδ hδ0 hG he ha0 hχc
  have hr0 : (0 : (linFamDom SE) 0) ∈ linFamU SE (glA0 hG - ‖e.1‖) := by
    change ‖(0 : ℂ)‖ < glA0 hG - ‖e.1‖
    rw [norm_zero]; linarith
  have hV'o : IsOpen (V ∩ linFamU SE (glA0 hG - ‖e.1‖)) := hVo.inter isOpen_linFamU
  have hconj : IsConjugateToBasicGerm (saUe JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he ∩
      (V ∩ linFamU SE (glA0 hG - ‖e.1‖))) fun u =>
      FN (u + e) - (SF).toBase 1 ((fun _ => f₁) u) := by
    refine (hconjG.of_subset (relOpen_of_isOpen (isOpen_linFamU.inter hVo)) ⟨hr0, h0V⟩
      (relOpen_of_isOpen (hcUo.inter hV'o)) (fun u hu => ⟨hu.2.2, hu.2.1⟩)
      ⟨h0c, h0V, hr0⟩).congr fun u _ => ?_
    simp only [hf₁, zero_add]
  exact isScFredholmGerm2021_of_conj (c := saCentred JJ hsm G δ h0 hmono hA hδ hδ0 hG hT he)
    ((isChart_saChart JJ hsm G δ h0 hmono hA hδ hδ0 hG).recentre T hT e he) hxs
    ((CC).φ.mem_recentre_source T hT e he (mem_univ x) rfl)
    ((CC).φ.recentre_apply_self T hT e he rfl) h0c hfill hs hs0 hV'o ⟨h0V, hr0⟩ hconj

include hχc in
/-- **The nonlinear Cauchy–Riemann section of `K → O` is an sc-Fredholm section** (Definition
3.1.16 of the book, with the 2021 filling): it is sc-smooth, regularizing, and an sc-Fredholm germ
at every smooth point. -/
theorem saNlSec_isScFredholmSection2021 : (BB).IsScFredholmSection2021 (SN) :=
  (saNlSec_isScFredholmSection2021_iff N hsm G δ h0 hmono hA hδ hδ0 hG hχc).2 fun x hx _ =>
    saNlSec_isScFredholmGerm2021 N hsm G δ h0 hmono hA hδ hδ0 hG hχc x hx

end GWMemoir
