import GWMemoir.SaFibStd
import GWMemoir.GlueKEstimateAnti

/-!
# The filled section lies in the bundle over the core

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and
Proposition 4.8.  On the strong bundle retract `K → O` of `GWMemoir.SaFibBundle`, the section is
`saDbar x = (x, ρ_a(fGlue x))`.  Here `ρ_a(fGlue x) = fGlue x` for every `x ∈ O`, so
`saDbar x = (x, fGlue x)` on `O`.

* **`glC_eq_phi`**, **`glAntiW_eq_phi`**: the constant `c'` and the remainder of `⊖_a(h)` are the
  two components of the anti-gluing part of `Φ_a` on the node pair of `h`.
* **`glDbarAnti_eq_zero_of_core`**: on the core, `∂̄₀ ⊖_a(h) = 0`.
* **`saFLvl_eq_self_iff_anti`**: `ρ_a ξ = ξ` exactly when `⊖̂_a ξ = 0` in every coordinate.
* **`saFLvl_fGlue_of_mem_saO`**: `ρ_a(fGlue x) = fGlue x` for `x ∈ O`;
  **`saDbar_eq_of_mem_saO`**: `saDbar x = (x, fGlue x)` on `O`.

The anti-glued equation (4.18) is used on the whole cylinder (`glKE_antiGlue_univ`, for
`R = glLength a ≥ 4`; here `R ≥ 2σ + 6 ≥ 8`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff shH reflH mulHL trH glLength glTwist isCutoff_stdCutoff)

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

/-! ## 1. The anti-gluing part of `Φ_a` on the node pair of a section -/

section NodeE

variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
variable {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ)

/-- **`c'` is the constant of `Φ_a`**: on the node pair `(c, r⁺, r⁻)` of a section,
`c' = ½([r⁺]_{R/2} + [τr⁻]_{R/2}) = ½([r⁺]_{R/2} + [r⁻]_{-R/2})`. -/
theorem glC_eq_phi (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) 0) :
    glC δ h0 hmono R ϑ (glNodeX A) (glNodeY A) 0 k v =
      (Neck.Phi δ h0 hmono hβ hR2 ϑ 0 (nodePairE δ h0 hmono 0 k v)).2.1 := by
  change _ = (1 / 2 : ℝ) • trH (Neck.hm3 0) (R / 2) (neckWL δ h0 hmono 0 (glNodeX A, k) v) +
    (1 / 2 : ℝ) • trH (Neck.hm3 0) (-(R / 2))
      (reflH 0 0 (neckWL δ h0 hmono 0 (glNodeY A, k) v))
  have e : reflH R ϑ (neckWL δ h0 hmono 0 (glNodeY A, k) v) =
      shH R ϑ (reflH 0 0 (neckWL δ h0 hmono 0 (glNodeY A, k) v)) := by
    rw [Neck.shH_comp_reflH, zero_add, zero_add]
  change (1 / 2 : ℝ) • (trH (Neck.hm3 0) (R / 2) (neckWL δ h0 hmono 0 (glNodeX A, k) v) +
    trH (Neck.hm3 0) (R / 2) (reflH R ϑ (neckWL δ h0 hmono 0 (glNodeY A, k) v))) = _
  rw [e, Neck.trH_shH, smul_add, show R / 2 - R = -(R / 2) by ring]

/-- **The remainder of `⊖_a(h)` is the cylinder part of `Φ_a`**: on the node pair of a section,
`-(1 - β_a) r⁺ + β_a τr⁻ = (β_a - 1) r⁺ + β_a τ r⁻`. -/
theorem glAntiW_eq_phi (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) 0) :
    glAntiW δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 k v =
      (Neck.Phi δ h0 hmono hβ hR2 ϑ 0 (nodePairE δ h0 hmono 0 k v)).2.2 := by
  change _ = mulHL _ (Neck.m5 hβ R (3 + 0)) (neckWL δ h0 hmono 0 (glNodeX A, k) v) +
    mulHL _ (Neck.m1 hβ R (3 + 0)) (shH R ϑ (reflH 0 0 (neckWL δ h0 hmono 0 (glNodeY A, k) v)))
  rw [Neck.shH_comp_reflH, zero_add, zero_add]
  rfl

/-- **On the core, `∂̄₀ ⊖_a(h) = 0`**: if the anti-gluing part of `Φ_a` vanishes on every node
pair of `h`, then `c' = 0` and `-(1 - β_a) r⁺ + β_a τr⁻ = 0` in every coordinate, so
`∂̄₀ ⊖_a(h) = ∂̄₀(-(1 - β_a) r⁺ + β_a τr⁻) - 2 β_a' c' = 0`. -/
theorem glDbarAnti_eq_zero_of_core (v : (blocks A δ h0 hmono) 0)
    (hv : ∀ k, (Neck.Phi δ h0 hmono hβ hR2 ϑ 0 (nodePairE δ h0 hmono 0 k v)).2 = 0)
    (J₀ : E →L[ℝ] E) (k : Fin (Module.finrank ℝ E)) :
    glDbarAnti δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 J₀ k v = 0 := by
  have hW : ∀ l, glAntiW δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) 0 l v = 0 := fun l => by
    rw [glAntiW_eq_phi δ h0 hmono hβ hR2, hv l]; rfl
  have hC : glC δ h0 hmono R ϑ (glNodeX A) (glNodeY A) 0 k v = 0 := by
    rw [glC_eq_phi δ h0 hmono hβ hR2, hv k]; rfl
  simp only [glDbarAnti, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    glDbar_apply, hW, hC, map_zero, smul_zero, Finset.sum_const_zero, zero_smul, add_zero,
    sub_zero]

end NodeE

/-! ## 2. `ρ_a` is the identity on the filled section over `O` -/

/-- **Where `ρ_a` is the identity**: for `0 < |a| < a₀`, `ρ_a ξ = ξ` exactly when the anti-gluing
`⊖̂_a` of the node pair of `ξ` vanishes in every coordinate. -/
theorem saFLvl_eq_self_iff_anti {a : ℂ} (h : GlueSmall hG a) (ξ : SF 0) :
    RHO 0 a ξ = ξ ↔ ∀ k, glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a)
      (glNodeX A) (glNodeY A) 0 k ξ.1 = 0 := by
  rw [saFLvl_eq_self_iff J hsm G δ h0 hmono hA hδ hδ0 hG h]
  have ha2 : ‖a‖ < 1 / 2 := lt_of_lt_of_le h.2 (glA0_le_half hG)
  refine forall_congr' fun k => ?_
  rw [piHatSc_of_ne δ h0 hmono isCutoff_stdCutoff h.1 ha2, glPairOp_apply,
    Neck.piHatLvl_eq_self_iff, phiHat_nodePairF]
  rfl

/-- **The filled section lies in the bundle over the core**: `ρ_a(fGlue x) = fGlue x` for every
`x = (a, η) ∈ O`.  At `a = 0`, `ρ_0 = id`.  For `a ≠ 0`, `⊖̂_a(fGlue x) = ∂̄₀ ⊖_a(η)` on all of
`ℝ × S¹` (`glKE_antiGlue_univ`, `R ≥ 2σ + 6 ≥ 8`), and `∂̄₀ ⊖_a(η) = 0` since
`η` lies in the core (`glDbarAnti_eq_zero_of_core`). -/
theorem saFLvl_fGlue_of_mem_saO (x : (linFamDom SE) 0)
    (hx : x ∈ saO J hsm G δ h0 hmono hA hδ hδ0 hG) : RHO 0 x.1 (FG x) = FG x := by
  obtain ⟨hlt, hP⟩ := (mem_saO_iff J hsm G δ h0 hmono hA hδ hδ0 hG x).1 hx
  obtain ⟨a, η⟩ := x
  by_cases ha : a = 0
  · subst ha
    exact saFLvl_zero J hsm G δ h0 hmono hA hδ hδ0 hG 0 _
  have h1 : ‖a‖ < saA1 hG := hlt.trans_le (saA2_le_a1 hG)
  have h2 : ‖a‖ < glA0 hG := hlt.trans_le (saA2_le_a0 hG)
  have hR : 4 ≤ glLength a := by
    have := saA1_len hG ha h1
    have := saSig_one hG
    linarith
  have hcore := (saProj_eq_self_iff J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff ha h1
    η).1 hP
  change RHO 0 a (FG (a, η)) = FG (a, η)
  rw [fGlue_of_ne J hsm G δ h0 hmono hA hδ hδ0 hG ha h2 η]
  refine (saFLvl_eq_self_iff_anti J hsm G δ h0 hmono hA hδ hδ0 hG ⟨ha, h2⟩ _).2 fun k => ?_
  rw [glKE_antiGlue_univ J hsm G δ h0 hmono hA hδ hδ0 hG ha h2 hR]
  exact glDbarAnti_eq_zero_of_core δ h0 hmono isCutoff_stdCutoff
    (Neck.two_le_glLength ha (saA1_half hG h1)) _ η.1 (fun k => hcore k) _ k

/-- **`saDbar x = (x, fGlue x)` on `O`**: over the core the section is the filled section
itself. -/
theorem saDbar_eq_of_mem_saO (x : (linFamDom SE) 0)
    (hx : x ∈ saO J hsm G δ h0 hmono hA hδ hδ0 hG) :
    saDbar J hsm G δ h0 hmono hA hδ hδ0 hG x = (x, FG x) :=
  saDbar_eq_of_rho J hsm G δ h0 hmono hA hδ hδ0 hG
    (saFLvl_fGlue_of_mem_saO J hsm G δ h0 hmono hA hδ hδ0 hG x hx)

end GWMemoir
