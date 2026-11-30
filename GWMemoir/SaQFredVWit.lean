import GWMemoir.SaQFredV
import GWMemoir.CokernelNodes
import GWMemoir.SphereStability
import GWMemoir.NodeWeightBound

/-!
# A smooth section with a nonconstant glued function on the neck

A witness for the hypotheses of the classical readings `saQW_dHL_glGlueW` and `saQV_dHL_glAntiW`
with a nonzero section: on two spheres joined at a node, with `E = ℝ²`, the section
`η(y) = y₀ e₀` (the first coordinate of `y ∈ S² ⊆ ℝ³` on each sphere) is smooth on `S² ⊔ S²`,
has matching values at the node, is smooth on the punctured discs of the neck charts, and has its
blocks in `H^{3,δ₀}_c` (`smoothBlocks2`, `smoothNeckRep_mem`).  For every `a ≠ 0` with
`|a| < 1/2` its glued function `⊕_a η` on `Z_a` takes two different values on the circle `s = 0`.

## Main results

* **`saQV_witness_smooth`**: the witness above, for the atlas with the standard neck charts and
  all `s₀ⱼ = 1`, and the weights `δ_m = π - 1/(m + 2)`.

## What this file leaves open

* The blocks of `η` are not in the core of the splicing at `a`, so `(a, v)` is not a point of
  `O_q`; the witnesses at points of `O_q` (`saQW_witness_nonconst`, `saQW_witness_const`) use
  `η = 0`.  A nonzero section at a point of `O_q` would need a section whose anti-glued blocks
  vanish.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

/-- The vector `e₀` of `ℝ²`. -/
def saQV_e0 : NcJR2 := EuclideanSpace.single 0 1

/-- The section `η(y) = y₀ e₀` on each of the two spheres. -/
def saQV_sec : Section NcJR2 twoSpheres :=
  Sum.elim (fun y : S2 => (y : E3) 0 • saQV_e0) fun y : S2 => (y : E3) 0 • saQV_e0

lemma saQV_contDiff_coord : ContDiff ℝ ∞ fun v : E3 => v 0 • saQV_e0 :=
  (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.smul contDiff_const

lemma saQV_contMDiff_sec : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, NcJR2) ∞ saQV_sec := by
  have hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, NcJR2) ∞ fun y : S2 => (y : E3) 0 • saQV_e0 :=
    saQV_contDiff_coord.comp_contMDiff contMDiff_coe_sphere
  exact ContMDiff.sumElim hf hf

lemma saQV_sec_polar_inl (p : ℝ × ℝ) :
    saQV_sec (PX p) = stereoCInv (-1) (expPolar p) 0 • saQV_e0 := rfl

lemma saQV_sec_polar_inr (p : ℝ × ℝ) :
    saQV_sec (PY p) = stereoCInv (-1) (expPolar p) 0 • saQV_e0 := rfl

lemma saQV_contDiff_polar :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => stereoCInv (-1) (expPolar p) 0 • saQV_e0 :=
  saQV_contDiff_coord.comp ((contDiff_stereoCInv (-1)).comp contDiff_expPolar)

lemma saQV_re_expPolar (t : ℝ) :
    (expPolar (1, t)).re = Real.exp (-2 * Real.pi) * Real.cos (2 * Real.pi * t) := by
  simp only [expPolar, Complex.exp_re]
  congr 1
  · simp
  · have : (-2 * Real.pi * ((1 : ℝ) + (t : ℂ) * Complex.I) : ℂ).im = -(2 * Real.pi * t) := by
      simp
    rw [this, Real.cos_neg]

lemma saQV_sec_polar_zero (t : ℝ) :
    (stereoCInv (-1) (expPolar (1, t)) 0) =
      2 * (Real.exp (-2 * Real.pi) * Real.cos (2 * Real.pi * t)) /
        (Complex.normSq (expPolar (1, t)) + 1) := by
  rw [(stereoCInv_apply (-1) _).1, saQV_re_expPolar]

/-- **A nonzero smooth section with a nonconstant glued function on the neck**: for the atlas
with the standard neck charts and all `s₀ⱼ = 1`, there is a nonzero section `η` of
`u*TQ = ℝ²` over two spheres joined at a node, smooth on `S² ⊔ S²`, with matching values,
smooth on the punctured discs of the neck charts, represented by blocks in `H^{3,δ₀}_c`, whose
glued function `⊕_a η` on `Z_a` is not constant for every `0 < |a| < 1/2`. -/
theorem saQV_witness_smooth :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (_ : IsStdNeck A)
      (_ : ∀ j, A.s0 j = 1) (η : Section NcJR2 twoSpheres)
      (v : (blocks A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1) 0),
      η ≠ 0 ∧ ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, NcJR2) ∞ η ∧ IsMatchingSection twoSpheres η ∧
      ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} ∧
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} ∧
      v ∈ sectionSpace A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 ∧ IsRep η v ∧
      ∀ a : ℂ, a ≠ 0 → ‖a‖ < 1 / 2 → ∃ z z' : Zcyl (glLength a),
        glue stdCutoff (glLength a) (glTwist a) (nodeU_pair nodeU_stdDisks η) z ≠
          glue stdCutoff (glLength a) (glTwist a) (nodeU_pair nodeU_stdDisks η) z' := by
  obtain ⟨A, hA, h1, -, -, -, -⟩ := saU_exists_glueAtlas_one (E := NcJR2) (0 : NcJR2)
  have hξ := saQV_contMDiff_sec
  have hδ : nodeWeights 0 < 2 * Real.pi := nodeWeights_spec.2.2 0
  have hm0 : saQV_sec (Sum.inl (pt 2)) = saQV_sec (Sum.inr (pt 2)) := rfl
  refine ⟨A, hA, h1, saQV_sec,
    smoothBlocks2 nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hξ hA hδ, ?_, hξ,
    isMatchingSection_twoSpheres hm0, ?_, ?_,
    smoothNeckRep_mem nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hξ hA hδ hm0,
    isRep_smoothBlocks2 nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hξ hA hδ, ?_⟩
  · intro h
    have e : saQV_sec (Sum.inl (pt 0)) = 0 := by rw [h]; rfl
    have e0 := congrArg (fun u : NcJR2 => u 0) e
    simp [saQV_sec, saQV_e0, pt] at e0
  · exact saQV_contDiff_polar.contDiffOn
  · exact saQV_contDiff_polar.contDiffOn
  · intro a ha ha2
    have hR := four_lt_glLength ha ha2
    have hmem : (0 : ℝ) ∈ Icc (0 : ℝ) (glLength a) := ⟨le_rfl, by linarith⟩
    refine ⟨(⟨0, hmem⟩, ((0 : ℝ) : S1)), (⟨0, hmem⟩, ((1 / 2 : ℝ) : S1)), fun h => ?_⟩
    rw [saQW_glue_eq, saQW_glue_eq] at h
    have hb : βa stdCutoff (glLength a) 0 = 1 := βa_one isCutoff_stdCutoff (by linarith)
    simp only [saQW_gv, hb, sub_self, zero_smul, add_zero, one_smul, zero_add] at h
    rw [saQV_sec_polar_inl, saQV_sec_polar_inl] at h
    have e0 : stereoCInv (-1) (expPolar (0 + 1, 0)) 0 =
        stereoCInv (-1) (expPolar (0 + 1, 1 / 2)) 0 := by
      have := congrArg (fun u : NcJR2 => u 0) h
      simpa [saQV_e0] using this
    simp only [zero_add] at e0
    rw [saQV_sec_polar_zero, saQV_sec_polar_zero] at e0
    have hp1 : 0 < Complex.normSq (expPolar (1, 0)) + 1 :=
      add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) one_pos
    have hp2 : 0 < Complex.normSq (expPolar (1, 1 / 2)) + 1 :=
      add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) one_pos
    have hc0 : Real.cos (2 * Real.pi * 0) = 1 := by simp
    have hc1 : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
    rw [hc0, hc1] at e0
    have hx := Real.exp_pos (-2 * Real.pi)
    have l1 : 0 < 2 * (Real.exp (-2 * Real.pi) * 1) / (Complex.normSq (expPolar (1, 0)) + 1) :=
      div_pos (by linarith) hp1
    have l2 : 2 * (Real.exp (-2 * Real.pi) * -1) / (Complex.normSq (expPolar (1, 1 / 2)) + 1) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hp2
    linarith

end GWMemoir
