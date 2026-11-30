import GWMemoir.SaQFredJ
import GWMemoir.NodeQHStokes
import GWMemoir.NcNodeBase

/-!
# The Cauchy–Riemann operator of the maps into `Q`, read in the chart at `q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.3 (p. 8), (4.2) (p. 102)
and (4.28) (p. 124), for a target manifold `Q` with a smooth almost complex structure `J` and
the maps `w = exp_q ∘ η = φ_q⁻¹(φ_q(q) + η)` (`nodeQ_glued0`) of a section `η` whose values stay
in the chart at `q`.

## Main results

* **`saQ_Tu_glued0`**: `Tw(y) = Γ_{q→w(y)} ∘ dη(y)`: the derivative of `φ_q⁻¹` is the tangent
  coordinate change (`nodeQH_mfderiv_symm`); where `η` is not differentiable, neither is `w`.
* **`saQ_dbar_glued0`**: `∂̄_J(w)(y)`, read in the chart at `q`, is
  `½ (dη + J^q(η) dη j)`, the Cauchy–Riemann operator of `η` for `J^q` (`saQJq`).
* **`saQ_G_eq`**: for data `N` with `N.D = J̃` (`saQExt`) and `u = 0`, and `‖η‖ < ρ`, the section
  of `GWMemoir.NcNodeBase` is `G(η)(y) = Γ̃(χη, 0)⁻¹ ½ (dη + J^q(χη) dη j)`: the operator of
  `J^χ`, with `J̃ = J^q` at the values `χ(y) η(y)`.
* **`saQ_G_eq_dbar`**: on the core `χ = 1`,
  `G(η)(y) = Γ(w(y), q)⁻¹ Γ_{w(y)→q} ∂̄_J(w)(y)`, with `Γ(w, q) = ½ (1 − J(w) J(q))` read in the
  chart at `q`: the memoir's section `Γ(w, u)⁻¹ ∂̄_J(w)` at the constant map `u = q`, read in the
  chart at `q`, of the map `w` into `Q`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The derivative and the Cauchy–Riemann operator in the chart -/

section Chart

variable {q : Q} {η : twoSpheres.S → E}

/-- The derivative of `exp_q` is the tangent coordinate change. -/
lemma saQ_mfderiv_exp {v : E} (hv : ‖v‖ < nodeQ_r E q) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (nodeQ_exp q) v =
      tangentCoordChange 𝓘(ℝ, E) q (nodeQ_exp q v) (nodeQ_exp q v) := by
  have hw := nodeQ_add_mem hv
  have hs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm (nodeQ_c q + v) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hw)).mdifferentiableAt (by simp)
  have ha : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : E => nodeQ_c q + x) v :=
    (differentiableAt_const_add_iff _).2 differentiableAt_id |>.mdifferentiableAt
  have hc : nodeQ_exp q = (extChartAt 𝓘(ℝ, E) q).symm ∘ fun x : E => nodeQ_c q + x := rfl
  rw [hc, mfderiv_comp v hs ha, nodeQH_mfderiv_symm q hw, mfderiv_eq_fderiv,
    fderiv_const_add, fderiv_fun_id]
  ext x
  rfl

/-- **The derivative of `w = exp_q ∘ η`**: `Tw(y) = Γ_{q→w(y)} ∘ dη(y)`. -/
theorem saQ_Tu_glued0 (hs : NodeQSmall q η) (y : twoSpheres.S) :
    twoSpheres.Tu (nodeQ_glued0 q η) y =
      tangentCoordChange 𝓘(ℝ, E) q (nodeQ_glued0 q η y) (nodeQ_glued0 q η y) ∘L dForm η y := by
  have hexp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (nodeQ_exp q) (η y) :=
    (nodeQ_contMDiffAt_exp (hs y)).mdifferentiableAt (by simp)
  have hw : nodeQ_glued0 q η = nodeQ_exp q ∘ η := rfl
  by_cases hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η y
  · rw [NodalSurface.Tu, hw, mfderiv_comp y hexp hd, saQ_mfderiv_exp (hs y)]
    rfl
  · have hnd : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (nodeQ_glued0 q η) y := by
      intro h
      apply hd
      have hsrc : nodeQ_glued0 q η y ∈ (chartAt E q).source := by
        rw [← extChartAt_source 𝓘(ℝ, E)]; exact nodeQ_exp_mem_source (hs y)
      have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E)
          (fun z => extChartAt 𝓘(ℝ, E) q (nodeQ_glued0 q η z) - nodeQ_c q) y :=
        (((mdifferentiableAt_extChartAt hsrc).comp y h).sub mdifferentiableAt_const)
      have e : (fun z => extChartAt 𝓘(ℝ, E) q (nodeQ_glued0 q η z) - nodeQ_c q) = η := by
        funext z
        change extChartAt 𝓘(ℝ, E) q (nodeQ_exp q (η z)) - nodeQ_c q = η z
        rw [nodeQ_chart_exp (hs z), add_sub_cancel_left]
      rwa [e] at h1
    rw [NodalSurface.Tu, mfderiv_zero_of_not_mdifferentiableAt hnd, dForm,
      mfderiv_zero_of_not_mdifferentiableAt hd]
    ext x
    change (0 : E) =
      tangentCoordChange 𝓘(ℝ, E) q (nodeQ_glued0 q η y) (nodeQ_glued0 q η y) (0 : E)
    rw [map_zero]

variable (J : AlmostComplexStructure E Q)

/-- **`∂̄_J` of `w = exp_q ∘ η`, read in the chart at `q`**, is the Cauchy–Riemann operator of
`η` for `J^q`: `Γ_{w(y)→q} ∂̄_J(w)(y) = ½ (dη + J^q(η) dη j)`. -/
theorem saQ_dbar_glued0 (hs : NodeQSmall q η) (y : twoSpheres.S) :
    tangentCoordChange 𝓘(ℝ, E) (nodeQ_glued0 q η y) q (nodeQ_glued0 q η y) ∘L
        twoSpheres.dbar J (nodeQ_glued0 q η) y =
      (1 / 2 : ℝ) • (dForm η y + saQJq J q (η y) ∘L (dForm η y ∘L twoSpheres.j.J y)) := by
  have hp : nodeQ_glued0 q η y ∈ (extChartAt 𝓘(ℝ, E) q).source := nodeQ_exp_mem_source (hs y)
  have hpp : nodeQ_glued0 q η y ∈ (extChartAt 𝓘(ℝ, E) (nodeQ_glued0 q η y)).source :=
    mem_extChartAt_source _
  have h2 : ∀ x : E, tangentCoordChange 𝓘(ℝ, E) (nodeQ_glued0 q η y) q (nodeQ_glued0 q η y)
      (tangentCoordChange 𝓘(ℝ, E) q (nodeQ_glued0 q η y) (nodeQ_glued0 q η y) x) = x :=
    fun x => by rw [tangentCoordChange_comp ⟨⟨hp, hpp⟩, hp⟩, tangentCoordChange_self hp]
  ext v : 1
  simp only [NodalSurface.dbar, saQ_Tu_glued0 hs, ContinuousLinearMap.comp_apply,
    smul_apply, add_apply, map_smul, map_add]
  erw [h2]
  rfl

end Chart

/-! ## 2. The section of the data `N` with `J̃` and `u = 0` -/

section Section

variable {J : AlmostComplexStructure E Q} {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} {N : NcNodeData E A}

/-- **The section with `J̃` and `u = 0`, for `‖η‖ < ρ`**:
`G(η)(y) = Γ̃(χη, 0)⁻¹ ½ (dη + J^q(χη) dη j)`, the operator of `J^χ` read in the chart. -/
theorem saQ_G_eq (hND : N.D = saQExt J q) (hu : N.u = 0) {η : Section E twoSpheres}
    (hη : ∀ y, ‖η y‖ < saQExtRad J q) (y : twoSpheres.S) :
    N.G η y = N.D.C (N.chiEta η y) 0 ∘L ((1 / 2 : ℝ) • (dForm η y +
      saQJq J q (N.chiEta η y) ∘L (dForm η y ∘L twoSpheres.j.J y))) := by
  have hwv : N.wv η = η := by rw [NcNodeData.wv, hu, add_zero]
  have hc : ‖N.chiEta η y‖ < saQExtRad J q := (N.norm_chiEta_le η y).trans_lt (hη y)
  have hJ : N.D.acs.J (N.chiEta η y) = saQJq J q (N.chiEta η y) := by
    rw [hND]; exact saQExt_J J q hc
  simp only [NcNodeData.G, hwv, hu, Pi.zero_apply, zero_add, hJ, NcNodeData.frm, N.D.C_self,
    ContinuousLinearMap.id_comp]

/-- `Γ̃(v, 0) = ½ (1 − J(exp_q v) J(q))`, read in the chart at `q`, for `‖v‖ < ρ`. -/
lemma saQ_gammaFlat_eq {v : E} (hv : ‖v‖ < saQExtRad J q) :
    gammaFlat (saQExt J q).acs v 0 =
      complexPart (qJMat J q q) (qJMat J q (nodeQ_exp q v)) (ContinuousLinearMap.id ℝ E) := by
  have h0 : ‖(0 : E)‖ < saQExtRad J q := by rw [norm_zero]; exact saQExtRad_pos J q
  rw [gammaFlat, saQExt_J J q hv, saQExt_J J q h0, saQJq, saQJq, nodeQ_exp_zero]

/-- **On the core `χ = 1`, the section is the memoir's section at the constant map `q`, read in
the chart at `q`**: `G(η)(y) = Γ(w(y), q)⁻¹ Γ_{w(y)→q} ∂̄_J(w)(y)` for `w = exp_q ∘ η`, with
`Γ(w, q) = ½ (1 − J(w) J(q))` read in the chart at `q`. -/
theorem saQ_G_eq_dbar (hND : N.D = saQExt J q) (hu : N.u = 0) {η : Section E twoSpheres}
    (hη : ∀ y, ‖η y‖ < saQExtRad J q) {y : twoSpheres.S} (hy : N.chi y = 1) :
    N.G η y = Ring.inverse (complexPart (qJMat J q q) (qJMat J q (nodeQ_glued0 q η y))
        (ContinuousLinearMap.id ℝ E)) ∘L
      (tangentCoordChange 𝓘(ℝ, E) (nodeQ_glued0 q η y) q (nodeQ_glued0 q η y) ∘L
        twoSpheres.dbar J (nodeQ_glued0 q η) y) := by
  have hs : NodeQSmall q η := fun z => (hη z).trans (saQExtRad_lt J q)
  have hc : N.chiEta η y = η y := N.chiEta_of_one hy
  rw [saQ_G_eq hND hu hη y, saQ_dbar_glued0 J hs y, hc, NcAnyData.C, hND,
    saQ_gammaFlat_eq (hη y)]
  rfl

end Section

end GWMemoir
