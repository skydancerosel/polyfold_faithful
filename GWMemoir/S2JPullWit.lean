import GWMemoir.S2JPullIdx

/-!
# Propositions 4.7, 4.8, 4.23 and 4.25 at the `Ψ^* j`-holomorphic centre `Ψ⁻¹`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102),
Proposition 4.8 (p. 104), Proposition 4.23 (p. 118) and Proposition 4.25 (p. 121), in memoir form
(`A = 0`, `H` the section space), for `f_u` (`GWMemoir.S2DegLin.s2F`, (4.2), p. 102) with
`Q = S²` carrying `J = Ψ^* j` for a diffeomorphism `Ψ` of `S²`, at the centre `u = Ψ⁻¹`, which
is `J`-holomorphic (`GWMemoir.S2DegLin.S2J.s2_dbar_pullJ`), so `f_u(0) = 0`.  The second centre
is `Ψ ∘ Ψ⁻¹ = id`, with `P₂ = P₂ ∘ id`, and the index is `2 + 2 · 2 = 6`, the index for `j` at
`id`.

* **`prop_4_23_s2F_pullJ_inv`**: for every diffeomorphism `Ψ`, an atlas of `Ψ⁻¹` with discs in
  the charts for `Ψ⁻¹` and for `id` and glue data exist, and with `δ_n = n + 1`: `f_u(0) = 0`,
  Propositions 4.23 (index `6` at every smooth point of the ball), 4.25 and 4.8 on the ball of
  radius `s2EtaRad`, and Proposition 4.7 on the ball of radius `s2RegRad`;
* **`prop_4_23_s2F_pullJ_witness`**: the same for the frozen structure `Ψ_κ^* j ≠ j`
  (`GWMemoir.nodeKT_jFrozen`), at its holomorphic centre `Ψ_κ⁻¹`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin

namespace S2J

/-- **At the `Ψ^* j`-holomorphic centre `Ψ⁻¹`**: for every diffeomorphism `Ψ` of `S²` there are
an atlas of `Ψ⁻¹` with discs in the charts and glue data such that, with `δ_n = n + 1`,
`f_u(0) = 0`; on the ball of radius `s2EtaRad` (positive), `f_u` satisfies Proposition 4.23 with
index `6` at every smooth point, Proposition 4.25 and Proposition 4.8; and on the ball of radius
`s2RegRad` (positive) it satisfies Proposition 4.7. -/
theorem prop_4_23_s2F_pullJ_inv (Ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) :
    ∃ (A : SectionAtlas (E := E2) sphere3 (Ψ.symm : S2 → S2)) (hA : DiscsInCharts A)
      (G : GlueData A),
      s2F (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA G s2EtaW8 s2EtaW8_nonneg
        s2EtaW8_mono 0 = 0 ∧
      0 < s2EtaRad (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA ∧
      Prop_4_23 (ball 0 (s2EtaRad (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA))
        (s2F (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono)
        ⊥ ⊤ (isScSmooth_s2F_etaJ (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA G _ _ _) ∧
      (∀ (x : (s2SecSc Ψ.symm.contMDiff hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 1)
        (hx : x ∈ (s2SecSc Ψ.symm.contMDiff hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono).lvlSet
          (ball 0 (s2EtaRad (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA)) 1)
        (hs : x ∈ (s2SecSc Ψ.symm.contMDiff hA s2EtaW8 s2EtaW8_nonneg
          s2EtaW8_mono).smoothLvl 1),
        scIndex (derivOpAt (isScSmooth_s2F_etaJ (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA G
          _ _ _) hx hs) = 6) ∧
      Prop_4_25 (ball 0 (s2EtaRad (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA))
        (s2F (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono)
        ⊥ ⊤ ∧
      Prop_4_8 (ball 0 (s2EtaRad (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA))
        (s2F (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) ∧
      0 < s2RegRad (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA ∧
      Prop_4_7 (ball 0 (s2RegRad (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA))
        (s2F (nodeKT_pullJ Ψ jStd) Ψ.symm.contMDiff hA G s2EtaW8 s2EtaW8_nonneg
          s2EtaW8_mono) := by
  have hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (Ψ.symm : S2 → S2) := Ψ.symm.contMDiff
  obtain ⟨A, hA, hD⟩ := exists_atlas_two (u := (Ψ.symm : S2 → S2))
    (u' := s2Pv Ψ (Ψ.symm : S2 → S2)) Ψ.symm.continuous (contMDiff_s2Pv hu).continuous
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  obtain ⟨G'⟩ := exists_glueData sphere3_chartsOnto (reAtlasD _ A hD) rfl
  have hk : ∀ y : sphere3.S, projK 2 y = P2 (s2Pv Ψ (Ψ.symm : S2 → S2) y) := fun y =>
    (congrArg (projK 2) (Ψ.apply_symm_apply (show S2 from y))).symm
  have hδ : 0 < s2EtaW8 0 := by norm_num [s2EtaW8]
  refine ⟨A, hA, G, s2F_zero _ _ hA G _ _ _ (s2_dbar_pullJ Ψ), s2EtaRad_pos _ _ hA,
    prop_4_23_s2F_etaP Ψ hu hA G hD G' _ _ _ hk hδ, fun x hx hs => ?_,
    prop_4_25_s2F_etaJ _ hu hA G _ _ _, prop_4_8_s2F_etaP Ψ hu hA G hD G' _ _ _ hk hδ,
    s2RegRad_pos _ _ hA, prop_4_7_s2F_reg _ _ hA G _ _ _⟩
  rw [(s2_derivOpAt_etaP Ψ hu hA G hD G' _ _ _ hk hδ hx hs).2]
  norm_num

/-- **The statements hold together at a holomorphic centre for a structure that is not `j`**:
there are a smooth almost complex structure `J ≠ j` on `S²` (the frozen `Ψ_κ^* j`), a smooth
`J`-holomorphic centre `u` (`Ψ_κ⁻¹`), an atlas with discs in the charts and glue data such that,
with `δ_n = n + 1`, `f_u(0) = 0`; on a ball of positive radius `f_u` satisfies Proposition 4.23
with index `6` at every smooth point (the index for `j` at `id`), Proposition 4.25 and
Proposition 4.8; and on a ball of positive radius it satisfies Proposition 4.7. -/
theorem prop_4_23_s2F_pullJ_witness :
    ∃ (J : AlmostComplexStructure E2 S2) (u : sphere3.S → S2)
      (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (A : SectionAtlas (E := E2) sphere3 u)
      (hA : DiscsInCharts A) (G : GlueData A),
      J ≠ jStd ∧ sphere3.dbar J u = 0 ∧
      s2F J hu hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono 0 = 0 ∧
      0 < s2EtaRad J hu hA ∧
      Prop_4_23 (ball 0 (s2EtaRad J hu hA))
        (s2F J hu hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) ⊥ ⊤
        (isScSmooth_s2F_etaJ J hu hA G _ _ _) ∧
      (∀ (x : (s2SecSc hu hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 1)
        (hx : x ∈ (s2SecSc hu hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono).lvlSet
          (ball 0 (s2EtaRad J hu hA)) 1)
        (hs : x ∈ (s2SecSc hu hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono).smoothLvl 1),
        scIndex (derivOpAt (isScSmooth_s2F_etaJ J hu hA G _ _ _) hx hs) = 6) ∧
      Prop_4_25 (ball 0 (s2EtaRad J hu hA))
        (s2F J hu hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) ⊥ ⊤ ∧
      Prop_4_8 (ball 0 (s2EtaRad J hu hA))
        (s2F J hu hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) ∧
      0 < s2RegRad J hu hA ∧
      Prop_4_7 (ball 0 (s2RegRad J hu hA))
        (s2F J hu hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) := by
  have h0 : (2 : ℂ) ≠ 0 := two_ne_zero
  have h1 : (2 : ℂ) ≠ 1 := by norm_num
  have he := nodeKT_eps_pos h0 h1
  set κ : ℂ := 2 + ((nodeKT_eps h0 h1 / 2 : ℝ) : ℂ) with hκdef
  have hκ : ‖κ - 2‖ < nodeKT_eps h0 h1 := by
    rw [hκdef, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos he)]
    linarith
  have hne : κ ≠ 2 := by
    intro h
    have h2 : ((nodeKT_eps h0 h1 / 2 : ℝ) : ℂ) = 0 := by
      rw [hκdef] at h; linear_combination h
    have := (Complex.ofReal_eq_zero.1 h2)
    linarith
  obtain ⟨A, hA, G, hz, hr, h423, hidx, h425, h48, hr', h47⟩ :=
    prop_4_23_s2F_pullJ_inv (nodeKT_PsiD hκ)
  exact ⟨nodeKT_jFrozen hκ, _, _, A, hA, G, nodeKT_jFrozen_ne_jStd hκ hne,
    s2_dbar_pullJ _, hz, hr, h423, hidx, h425, h48, hr', h47⟩

end S2J

end S2DegLin

end GWMemoir
