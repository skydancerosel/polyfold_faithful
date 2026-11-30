import GWMemoir.SaFredAll

/-!
# The index of the Cauchy–Riemann section at the points `(0, η₀)`

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Proposition 3.1.5 (the linearization
`Tf(x₀)` of a section with a filling `g` is `Dg(0)` on `T_{x₀}O = range Dr(0)`, into
`range ρ(0)`), at the smooth points `x₀ = (0, η₀)` of the strong bundle `K → O` of
`GWMemoir.SaFredBundle`, in the chart re-centred at `e = (0, η₀)` (`GWMemoir.SaFredAll`).

* `scDeriv_add_const_eq`: the translation `v ↦ v + e` by a smooth vector has derivative `1`.
* **`saRe_scDeriv_r_eq_id`**: `Dr_e(0) = 1` (`Dr_e(0)` is idempotent and injective), and
  **`saRe_ρCLM_eq_id`**: `ρ_e(0) = ρ_0 = 1`; so `Tf(x₀) = Dg(0)` on all of `ℂ ⊕ H^{3,δ₀}_c`.
* **`saCentred_scDeriv_filling`**: `Dg(0) = DfGlue(e)` for the filling `g(v) = fGlue(v + e)`.
* **`saCentred_index`**: the linearization of `fGlue` at `e` is sc-Fredholm of index `dim E + 2`
  (`memoir_proposition_4_23_glue_one`), the same index as at the nodal point
  (`saSec_index_zero`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev Polyfold.StrongRetr

noncomputable section

namespace GWMemoir

/-- The translation `v ↦ v + e` by a smooth vector `e` has derivative `1` at every point. -/
theorem scDeriv_add_const_eq {Z : ScBanach} {U : Set (Z 0)} (hU : IsScDomain Z U) {e : Z 0}
    (he : e ∈ Z.smooth) {x : Z 1} (hx : x ∈ Z.lvlSet U 1) :
    scDeriv U (fun v => v + e) x = ContinuousLinearMap.id ℝ (Z 0) := by
  have h1 := ((isScSmooth_add_const he hU).isSc1.isSc1With_scDeriv).hasFDerivWithinAt x hx
  have h2 : HasFDerivWithinAt ((fun v : Z 0 => v + e) ∘ Z.toBase 1) (Z.toBase 1)
      (Z.lvlSet U 1) x :=
    (Z.toBase 1).hasFDerivWithinAt.add_const e
  have h := (hU.uniqueDiffWithinAt_one x hx).eq h1 h2
  have hd : Dense (Submodule.span ℝ (range (Z.toBase 1)) : Set (Z 0)) :=
    Dense.mono Submodule.subset_span (Z.denseRange_inclK 0 1)
  refine ContinuousLinearMap.ext_on hd ?_
  rintro _ ⟨y, rfl⟩
  exact congrArg (fun L' : Z 1 →L[ℝ] Z 0 => L' y) h

section Cauchy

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
local notation "UU" => saBU J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "CC" => saChart J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **`Dr_e(0) = 1`** at `e = (0, η₀)`: `Dr_e(0)` is idempotent (`r_e ∘ r_e = r_e`, `r_e(0) = 0`)
and injective (`saRe_scDeriv_r_injective`). -/
theorem saRe_scDeriv_r_eq_id {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (he1 : e.1 = 0) :
    scDeriv (saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he)
        (r (saRe J hsm G δ h0 hmono hA hδ hδ0 hG hT he)) 0 =
      ContinuousLinearMap.id ℝ ((linFamDom SE) 0) := by
  refine ContinuousLinearMap.ext fun h => ?_
  have hid := scDeriv_r_idem (saUe_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG hT he)
    (saRe_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG hT he)
    (zero_mem_saUe_O J hsm G δ h0 hmono hA hδ hδ0 hG hT he he1) h
  have hz := saRe_scDeriv_r_injective J hsm G δ h0 hmono hA hδ hδ0 hG hT he he1
    (scDeriv (saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he)
      (r (saRe J hsm G δ h0 hmono hA hδ hδ0 hG hT he)) 0 h - h)
    (by rw [map_sub, hid, sub_self])
  rw [ContinuousLinearMap.id_apply]
  exact sub_eq_zero.1 hz

/-- **`ρ_e(0) = 1`** at `e = (0, η₀)`: it is `ρ_0 = 1`. -/
theorem saRe_ρCLM_eq_id {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (he1 : e.1 = 0) :
    ρCLM (saRe_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG hT he)
        (zero_mem_saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he he1) =
      ContinuousLinearMap.id ℝ (SF 0) := by
  refine ContinuousLinearMap.ext fun v => ?_
  change RHO 0 ((0 : (linFamDom SE) 0) + e).1 v = v
  rw [zero_add, he1, saFLvl_zero]

/-- **`Dg(0) = DfGlue(e)`** for the filling `g(v) = fGlue(v + e)` of the re-centred chart, `e₁` a
lift of `e` to level `1`. -/
theorem saCentred_scDeriv_filling {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (he1 : e.1 = 0) {e₁ : (linFamDom SE) 1}
    (he₁ : (linFamDom SE).toBase 1 e₁ = e) :
    scDeriv (saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he) (fun v => FG (v + e)) 0 =
      scDeriv UU (FG) e₁ := by
  have hU := saUe_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG hT he
  have hD : IsScDomain (linFamDom SE) (saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he) :=
    hU.isScDomain
  have hx : (0 : (linFamDom SE) 1) ∈
      (linFamDom SE).lvlSet (saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he) 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]
    exact zero_mem_saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he he1
  have hmaps : MapsTo (fun v : (linFamDom SE) 0 => v + e)
      (saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he) UU := fun v hv =>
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

/-- **The index at `(0, η₀)`**: in the chart re-centred at a smooth `e = (0, η₀)` the filling
`g(v) = fGlue(v + e)` has `Dg(0) = DfGlue(e)`, whose sc-operator is sc-Fredholm of index
`dim E + 2`; with `Dr_e(0) = 1` and `ρ_e(0) = 1` this is the linearization `Tf(x₀)` of the
section (Proposition 3.1.5 of the book). -/
theorem saCentred_index {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (he1 : e.1 = 0) {e₁ : (linFamDom SE) 1}
    (he₁ : (linFamDom SE).toBase 1 e₁ = e) :
    ∃ (hf : IsScSmooth UU (FG)) (hx : e₁ ∈ (linFamDom SE).lvlSet UU 1)
      (hs : e₁ ∈ (linFamDom SE).smoothLvl 1),
      IsScFredholm (derivOpAt hf hx hs) ∧
      scIndex (derivOpAt hf hx hs) = Module.finrank ℝ E + 2 ∧
      scDeriv (saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he) (fun v => FG (v + e)) 0 =
        scDeriv UU (FG) e₁ ∧
      scDeriv (saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he)
          (r (saRe J hsm G δ h0 hmono hA hδ hδ0 hG hT he)) 0 =
        ContinuousLinearMap.id ℝ ((linFamDom SE) 0) ∧
      ρCLM (saRe_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG hT he)
          (zero_mem_saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he he1) =
        ContinuousLinearMap.id ℝ (SF 0) := by
  have hf := isScSmooth_fGlue_std J hsm G δ h0 hmono hA hδ hδ0 hG
  have hsub := saBU_subset_glueU J hsm G δ h0 hmono hA hδ hδ0 hG
  have heU : e ∈ UU := by
    change ‖e.1‖ < saA2 hG
    rw [he1, norm_zero]
    exact saA2_pos hG
  have hx : e₁ ∈ (linFamDom SE).lvlSet UU 1 := by
    rw [ScBanach.mem_lvlSet, he₁]; exact heU
  have hs : e₁ ∈ (linFamDom SE).smoothLvl 1 := by
    change (linFamDom SE).toBase 1 e₁ ∈ ((linFamDom SE).smooth : Set _)
    rw [he₁]; exact he
  refine ⟨hf.of_subset isScDomain_linFamU hsub, hx, hs, ?_⟩
  rw [derivOpAt_eq_of_subset isScDomain_linFamU hsub hf]
  obtain ⟨h1, h2⟩ := memoir_proposition_4_23_glue_one J hsm G δ h0 hmono hA hδ hδ0 hG hf
    ((linFamDom SE).lvlSet_mono hsub 1 hx) hs
  exact ⟨h1, h2, saCentred_scDeriv_filling J hsm G δ h0 hmono hA hδ hδ0 hG hT he he1 he₁,
    saRe_scDeriv_r_eq_id J hsm G δ h0 hmono hA hδ hδ0 hG hT he he1,
    saRe_ρCLM_eq_id J hsm G δ h0 hmono hA hδ hδ0 hG hT he he1⟩

end Cauchy

end GWMemoir
