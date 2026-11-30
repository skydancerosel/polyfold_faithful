import GWMemoir.SaFredNeGerm

/-!
# The linearization at the points `(a₀, η₀)`, `a₀ ≠ 0`

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.4 and Proposition 3.1.5, and
HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118),
at a smooth point `x₀ = e = (a₀, η₀)` of the strong bundle `K → O` of
`GWMemoir.SaFredBundle`, in the chart re-centred at `e`.

* **`saCentred_scDeriv_filling_of`**: `Dg(0) = DfGlue(e)` for the filling `g(v) = fGlue(v + e)`.
* **`saCentred_index_of`**: `Dg(0)` is sc-Fredholm of index `dim E + 2`
  (`memoir_proposition_4_23_glue_one`) at every smooth point of `O`; moreover
  `ker Dr_e(0) = 0 ⊕ ker π_{a₀}` and `ρ_e(0) = ρ_{a₀}`, and for `a₀ ≠ 0` the linearization of
  `[1 - ρ_e(r_e)] g` is an isomorphism `ker Dr_e(0) → ker ρ_e(0)` (`saCentred_kerEquiv`).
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
local notation "PI" => saProj J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "OO" => saO J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "UU" => saBU J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "CC" => saChart J hsm G δ h0 hmono hA hδ hδ0 hG

set_option hygiene false in
/-- `U_e`, in the binders `hT`, `he` of the lemmas below. -/
local notation "UE" => saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he
set_option hygiene false in
/-- `R_e`, in the binders `hT`, `he` of the lemmas below. -/
local notation "RE" => saRe J hsm G δ h0 hmono hA hδ hδ0 hG hT he

/-- **`Dg(0) = DfGlue(e)`** for the filling `g(v) = fGlue(v + e)` of the chart re-centred at a
smooth `e ∈ O`, `e₁` a lift of `e` to level `1`. -/
theorem saCentred_scDeriv_filling_of {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (heO : e ∈ OO) {e₁ : (linFamDom SE) 1}
    (he₁ : (linFamDom SE).toBase 1 e₁ = e) :
    scDeriv UE (fun v => FG (v + e)) 0 = scDeriv UU (FG) e₁ := by
  have hU := saUe_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG hT he
  have hD : IsScDomain (linFamDom SE) UE := hU.isScDomain
  have hx := zero_mem_lvlSet_saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO
  have hmaps : MapsTo (fun v : (linFamDom SE) 0 => v + e) UE UU := fun v hv =>
    add_mem_of_mem_saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he hv
  have hFG : IsScSmooth UU (FG) :=
    (memoir_proposition_4_8_saBU_std J hsm G δ h0 hmono hA hδ hδ0 hG).1
  have hlev : levelMap (fun v : (linFamDom SE) 0 => v + e) 1 0 = e₁ :=
    levelMap_eq_of_toBase_eq (by rw [map_zero, zero_add, he₁])
  refine ContinuousLinearMap.ext fun h => ?_
  have key := scDeriv_comp_apply' hU (saBU_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG)
    (isScSmooth_add_const he hD).isSc1 hFG.isSc1 hmaps hx h
  rw [hlev, scDeriv_add_const_eq hD he hx, ContinuousLinearMap.id_apply] at key
  exact key.symm

/-- **The linearization at a smooth point `e = (a₀, η₀)` of `O`**: in the chart re-centred at `e`,
the filling `g(v) = fGlue(v + e)` has `Dg(0) = DfGlue(e)`, whose sc-operator is sc-Fredholm of
index `dim E + 2`; `ker Dr_e(0) = 0 ⊕ ker π_{a₀}` and `ρ_e(0) = ρ_{a₀}`. -/
theorem saCentred_index_of {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (heO : e ∈ OO) {e₁ : (linFamDom SE) 1}
    (he₁ : (linFamDom SE).toBase 1 e₁ = e) :
    ∃ (hf : IsScSmooth UU (FG)) (hx : e₁ ∈ (linFamDom SE).lvlSet UU 1)
      (hs : e₁ ∈ (linFamDom SE).smoothLvl 1),
      IsScFredholm (derivOpAt hf hx hs) ∧
      scIndex (derivOpAt hf hx hs) = Module.finrank ℝ E + 2 ∧
      scDeriv UE (fun v => FG (v + e)) 0 = scDeriv UU (FG) e₁ ∧
      (∀ h, scDeriv UE (r RE) 0 h = 0 ↔ h.1 = 0 ∧ PI e.1 h.2 = 0) ∧
      ∀ k, ρCLM (saRe_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG hT he)
          (zero_mem_saUe_of J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO) k = RHO 0 e.1 k := by
  have hf := isScSmooth_fGlue_std J hsm G δ h0 hmono hA hδ hδ0 hG
  have hsub := saBU_subset_glueU J hsm G δ h0 hmono hA hδ hδ0 hG
  have heU := mem_saBU_of_mem_saO J hsm G δ h0 hmono hA hδ hδ0 hG heO
  have hx : e₁ ∈ (linFamDom SE).lvlSet UU 1 := by
    rw [ScBanach.mem_lvlSet, he₁]; exact heU
  have hs : e₁ ∈ (linFamDom SE).smoothLvl 1 := by
    change (linFamDom SE).toBase 1 e₁ ∈ ((linFamDom SE).smooth : Set _)
    rw [he₁]; exact he
  refine ⟨hf.of_subset isScDomain_linFamU hsub, hx, hs, ?_⟩
  rw [derivOpAt_eq_of_subset isScDomain_linFamU hsub hf]
  obtain ⟨h1, h2⟩ := memoir_proposition_4_23_glue_one J hsm G δ h0 hmono hA hδ hδ0 hG hf
    ((linFamDom SE).lvlSet_mono hsub 1 hx) hs
  exact ⟨h1, h2, saCentred_scDeriv_filling_of J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO he₁,
    saRe_scDeriv_r_eq_zero_iff J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO,
    saRe_ρCLM_apply J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO⟩

end GWMemoir
