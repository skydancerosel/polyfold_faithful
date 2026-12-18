import GWMemoir.NTBundleP1
import GWMemoir.Torus4ZR1

/-!
# The zeros of the map of the chart over `a ≠ 0`, read on the glued map

For `0 < ‖a‖ < 1/2` the map of the chart of `Z_{0,3}(ℙ¹)` over `a` is
`M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹` on `S_a`, with `Ψ_a = M_{c(a)}` a holomorphic diffeomorphism of
`S²`.  Its zeros are those of `∂̄_{jStd}(⊕_a exp_{u₀}(η))` on `S²`: the centre `M_c` is removed
by `p1nc_dbar_mapSa_zero_iff`, and `Ψ_a⁻¹` is removed in both directions here.

* `p1ng2_mobInv_holo`: `Ψ_a⁻¹` is holomorphic;
* `p1ng2_dbar_mob_iff`: for `w` differentiable, `∂̄(w ∘ Ψ_a⁻¹) = 0 ↔ ∂̄ w = 0`;
* **`p1NMapSa_dbar_zero_iff_gl`**: `∂̄_{jStd}(p1NMapSa L c β a η) = 0` on `S_a` iff
  `∂̄_{jStd}(p1NGl β a (p1NPre L η)) = 0` on `S²`, when the glued map is differentiable;
* `p1NGl_mdifferentiable_zero`: the differentiability holds at `η = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

section Mob

variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

include ha0 ha in
/-- **`Ψ_a⁻¹` is holomorphic.** -/
theorem p1ng2_mobInv_holo (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ngMobInv ha0 ha) y).comp (jStdMap y) =
      (jStdMap (p1ngMobInv ha0 ha y)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ngMobInv ha0 ha) y) :=
  zr_holo_symm (X := sphere3)
    (N := nodeSaMfd_mobC (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha))
    (nodeSaMfd_mobC_holo _ _) y

include ha0 ha in
/-- **Holomorphy is unchanged by `Ψ_a⁻¹` on the domain**, in both directions: for `w`
differentiable on `S²`, `∂̄(w ∘ Ψ_a⁻¹) = 0 ↔ ∂̄ w = 0`. -/
theorem p1ng2_dbar_mob_iff {w : S2 → S2} (hw : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y) :
    sphere3.dbar jStd (w ∘ nodeSa_mobInv (nodeSa_c a)) = 0 ↔ sphere3.dbar jStd w = 0 := by
  refine ⟨nbGlC_dbar_of_mob ha0 ha hw, fun h => ?_⟩
  set M := p1ngMobInv ha0 ha
  have e : w ∘ nodeSa_mobInv (nodeSa_c a) = w ∘ M := funext fun y => by
    simp only [Function.comp_apply, M, p1ngMobInv_apply]
  funext y
  have h1 := nb_dbar_comp_holo M (p1ng2_mobInv_holo ha0 ha) e (hw (M y))
  have h2 : sphere3.dbar jStd w (M y) = 0 := congrFun h (M y)
  refine h1.trans ?_
  rw [h2]
  rfl

/-- **The zeros of the map of the chart over `a ≠ 0` are those of the glued map**:
`∂̄_{jStd}(M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹) = 0` on `S_a` iff `∂̄_{jStd}(⊕_a exp_{u₀}(η)) = 0` on
`S²`, when `⊕_a exp_{u₀}(η)` is differentiable. -/
theorem p1NMapSa_dbar_zero_iff_gl (L : LocalAddition E2 S2) (s : Fin 3) (c : p1Conf3)
    (β : ℝ → ℝ) (η : Section E2 twoSpheres)
    (hw : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NGl β a (p1NPre L η)) y) :
    (p1NDomSa s a ha0 ha).dbar jStd (p1NMapSa L c β a η) = 0 ↔
      sphere3.dbar jStd (p1NGl β a (p1NPre L η)) = 0 := by
  rw [p1nc_dbar_mapSa_zero_iff]
  exact p1ng2_dbar_mob_iff ha0 ha hw

/-- The differentiability hypothesis of `p1NMapSa_dbar_zero_iff_gl` holds at `η = 0`. -/
theorem p1NGl_mdifferentiable_zero (L : LocalAddition E2 S2) {β : ℝ → ℝ} (hβ : IsCutoff β)
    (a : ℂ) (y : S2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NGl β a (p1NPre L 0)) y := by
  rw [nbGlC_pre]
  exact nbGlC_mdifferentiableAt a hβ y

end Mob

end GWMemoir
