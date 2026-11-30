import GWMemoir.SaQFredJVISec
import GWMemoir.SaQFredJVHEq
import GWMemoir.SaQFredJVCSec

/-!
# A witness atlas with a disc chart for Prop 4.12 on the whole surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (1)
(pp. 107, 165–168) for `Â(a, u, η)` on the whole surface (`saQJVI_full_one`,
`saQJVI_fullSec_one`).

The core factor `F^{discs}` of the domain of `Â` is a product over the disc charts
`Fin A.nd`; it is the zero space when `A.nd = 0`. Here:

* **`saQJVI_nd_pos_of_glueCharts`**: every section atlas of `twoSpheres` whose neck charts satisfy
  `GlueCharts` (onto `ℂ`, pairwise disjoint sources) has a disc chart, `0 < A.nd`. If there were
  none, the neck chart sources would cover the compact surface; being open and pairwise disjoint,
  each would be closed, hence compact, and its image `ℂ` would be compact.
* **`saQJVI_wit_atlas`**: the atlas of `saQJVC_sectionsDense_witness` (at the constant map `0`
  into `ℝ²` with `ncJ_hyp.acs`, weights `nodeWeights`) has `0 < A.nd`.
* **`saQJVI_full_one_witness`**: one atlas `A` with `0 < A.nd`, its density proof, and
  `a = 1/4` with `‖a‖ < 1/2` and `a ∈ omgA`: all hypotheses of `saQJVI_full_one`,
  `saQJVI_full_three`, `saQJVI_fullSec_one` and `saQJVI_fullDSec_three` (with `0 < a`).
* **`saQJVI_full_one_wit`**: the conclusion of `saQJVI_full_one` at that atlas and `a = 1/4`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

section NdPos

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}

/-- **An atlas of `twoSpheres` with `GlueCharts` has a disc chart**: `0 < A.nd`. -/
theorem saQJVI_nd_pos_of_glueCharts (A : SectionAtlas (E := E) twoSpheres (fun _ => q))
    (hG : GlueCharts A) : 0 < A.nd := by
  by_contra hnd
  have hnd0 : A.nd = 0 := by omega
  -- every point lies in some neck chart source
  have hcov : ∀ y : twoSpheres.S, ∃ j, y ∈ (A.hol j).source := by
    intro y
    rcases A.cover y with ⟨i, -⟩ | ⟨j, hj⟩
    · exact absurd i.isLt (by omega)
    · refine ⟨j, ?_⟩
      rcases hj with rfl | ⟨p, hp, rfl⟩
      · exact (A.isHol j).1
      · exact A.polar_mem_source j (by linarith)
  obtain ⟨j, -⟩ := hcov (Sum.inl (pt 2))
  have hcl : IsClosed (A.hol j).source := by
    rw [← isOpen_compl_iff]
    have heq : ((A.hol j).source)ᶜ = ⋃ j' ∈ {j' | j' ≠ j}, (A.hol j').source := by
      ext y
      simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · intro hy
        obtain ⟨j', hj'⟩ := hcov y
        exact ⟨j', fun h => hy (h ▸ hj'), hj'⟩
      · rintro ⟨j', hne, hj'⟩ hy
        exact Set.disjoint_left.1 (hG.disjoint j' j hne) hj' hy
    rw [heq]
    exact isOpen_biUnion fun j' _ => (A.hol j').open_source
  have hK : IsCompact ((A.hol j) '' (A.hol j).source) :=
    hcl.isCompact.image_of_continuousOn (A.hol j).continuousOn
  rw [(A.hol j).image_source_eq_target, hG.target j] at hK
  exact noncompact_univ ℂ hK

end NdPos

/-- **The density witness atlas has a disc chart**: the atlas of
`saQJVC_sectionsDense_witness` satisfies `0 < A.nd`, so the core factor `F^{discs}` of `Â` is a
product over a nonempty index set. -/
theorem saQJVI_wit_atlas :
    ∃ A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2)),
      0 < A.nd ∧ SectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 := by
  obtain ⟨A, hsm, G, hA, hG, -⟩ := twoSpheres_levels_nodeWeights ncJ_hyp.acs (0 : NcJR2)
  exact ⟨A, saQJVI_nd_pos_of_glueCharts A hG,
    sectionsDense_twoSpheres ncJ_hyp.acs hsm G nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG⟩

/-- **The hypotheses of Prop 4.12 (1), (3) on the whole surface are met non-degenerately**: one
atlas with a disc chart, its density proof, and `a = 1/4` with `‖a‖ < 1/2`, `a ≠ 0` and
`a ∈ omgA` (the hypotheses of `saQJVI_full_one`, `saQJVI_full_three`, `saQJVI_fullSec_one`,
`saQJVI_fullDSec_three`, with the core factor `F^{discs}` nonzero). -/
theorem saQJVI_full_one_witness :
    ∃ A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2)),
      0 < A.nd ∧ SectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 ∧
      ‖((1 / 4 : ℝ) : ℂ)‖ < 1 / 2 ∧ ((1 / 4 : ℝ) : ℂ) ≠ 0 ∧ ((1 / 4 : ℝ) : ℂ) ∈ omgA := by
  obtain ⟨A, hnd, hS⟩ := saQJVI_wit_atlas
  refine ⟨A, hnd, hS, ?_, by norm_num, saQJVH_eq561_witness⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  norm_num

section Inst

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace NcJR2 Q] [IsManifold 𝓘(ℝ, NcJR2) ∞ Q]
  (J : AlmostComplexStructure NcJR2 Q) (q : Q) (m : ℕ)

/-- **Prop 4.12 (1) for `Â` at the witness**: for the atlas of `saQJVI_wit_atlas` (with a disc
chart) and `a = 1/4`, the estimate of `saQJVI_full_one` holds, `i = 0, 1`, and on the section
scale (`saQJVI_fullSec_one`). -/
theorem saQJVI_full_one_wit (ρ₀ ε : ℝ) (hε : 0 < ε) :
    ∃ A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2)),
      ∃ hS : SectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1,
      0 < A.nd ∧ ∃ ρ > 0,
      (∀ u₀ u : (blocks A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1) m,
        ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
        ∀ η : (saQJVI_FF nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 A) m,
          ‖levelMap (saQJVI_full J q nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 A) m
                ((((1 / 4 : ℝ) : ℂ), (u, η)) : ((ScBanach.const ℂ).prod
                  (saQJVI_FB nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 A)) m) -
              levelMap (saQJVI_full J q nodeWeights nodeWeights_spec.1.le
                  nodeWeights_spec.2.1 A) m
                ((((1 / 4 : ℝ) : ℂ), (u₀, η)) : ((ScBanach.const ℂ).prod
                  (saQJVI_FB nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 A)) m)‖ ≤
            ε * ‖η‖) ∧
      (∀ u₀ u : (sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hS) m,
        ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
        ∀ η : (saQJVI_FF nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 A) m,
          ‖levelMap (saQJVI_fullSec J q nodeWeights nodeWeights_spec.1.le
                  nodeWeights_spec.2.1 A hS) m
                ((((1 / 4 : ℝ) : ℂ), (u, η)) : ((ScBanach.const ℂ).prod
                  (saQJVI_FS nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hS)) m) -
              levelMap (saQJVI_fullSec J q nodeWeights nodeWeights_spec.1.le
                  nodeWeights_spec.2.1 A hS) m
                ((((1 / 4 : ℝ) : ℂ), (u₀, η)) : ((ScBanach.const ℂ).prod
                  (saQJVI_FS nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hS)) m)‖ ≤
            ε * ‖η‖) := by
  obtain ⟨A, hnd, hS, ha, -, -⟩ := saQJVI_full_one_witness
  obtain ⟨ρ₁, hρ₁, h₁⟩ := saQJVI_full_one J q nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 m ρ₀ ε hε
  obtain ⟨ρ₂, hρ₂, h₂⟩ := saQJVI_fullSec_one J q nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 m ρ₀ ε hε
  refine ⟨A, hS, hnd, min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun u₀ u hu₀ hu η => ?_,
    fun u₀ u hu₀ hu η => ?_⟩
  · exact (h₁ A _ ha u₀ u hu₀ (hu.trans_le (min_le_left _ _))).1 η
  · exact (h₂ A hS _ ha u₀ u hu₀ (hu.trans_le (min_le_right _ _))).1 η

end Inst

end GWMemoir
