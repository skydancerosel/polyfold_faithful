import GWMemoir.P1NCTFill

/-!
# The section of a ghost-bubble chart near the node is its linearization: the pointwise forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.23 (p. 118), for genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`, at the
centre `u₀ = p1NFold` of the chart of a stratum `D_{ij}`, with the local addition `p1NLoc`.

On the disc `‖φ‖ < 1` of the chart `φ` of `S²` at `e₂` the local addition `p1NLoc` is the
addition of `φ` and `jStd` is constant in `φ`, so the section `f_{u₀}` is linear there and equals
the form of the operator along `u₀`:

* **`p1ncy_fu_form`**: `f_{u₀}(η)(y) = p1ncoForm η (y)` at every point `y` of the main sphere in
  the disc `‖φ‖ < 1` (no differentiability of `η` is needed);
* **`p1ncy_qFu_formAt`**: there the section `qFu` of the identity of `S²`, read in the chart
  `ψ_z`, is `½ p1ncoTwS`;
* `p1ncy_qFu_congr`, `p1ncy_twS_congr`: both depend on the germ of the section only.

## The two identities of forms

* **`p1ncy_main_form`**: with `ρ = 1 − χ₄` and `s = η` on the main sphere,
  `qFu(ρ s) = ½ p1ncoTwS(ρ s) + ρ (f_{u₀}(η) − p1ncoForm η)` at every point of the main sphere:
  where `ρ ≠ 1` nearby both sides are their linear parts, and elsewhere `ρ = 1` near the point;
* **`p1ncy_node_form`**: `χ₄ Γ⁻¹ f_{u₀}(η) = χ₄ Γ⁻¹ p1ncoForm η` on `twoSpheres` (on the ghost
  sphere by `GWMemoir.p1ncf2_fu_ghost`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The section in the disc `‖φ‖ < 1` -/

/-- **On the disc `‖φ‖ < 1` of the main sphere `f_{u₀}(η)` is the form of the operator.** -/
theorem p1ncy_fu_form (η : Section E2 twoSpheres) {y : S2} (hsrc : y ∈ (φp).source)
    (h1 : ‖φp y‖ < 1) : p1ncFu p1NLoc η (Sum.inl y) = p1ncoForm η (Sum.inl y) := by
  rw [p1ncs_fu_main η hsrc h1]
  set ξ := p1ncMain η with hξ
  set L := fderiv ℝ (s2C (pt 2) ξ) (φp y) with hL
  have hev : p1ncZeta η =ᶠ[𝓝 y] s2C (pt 2) ξ ∘ φp := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds hsrc]
      with y' h2
    change tangentCoordChange 𝓘(ℝ, E2) y' (pt 2 : S2) y' (η (Sum.inl y')) =
      s2C (pt 2) (p1ncMain η) (φp y')
    simp only [s2C]
    rw [(φp).left_inv h2]
    rfl
  have hM : p1ncD (p1ncZeta η) y = L.comp (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y) :=
    p1nco_mfderiv_chart hsrc hev
  have hch := p1ncoTwS_change ξ hsrc (mem_extChartAt_source (I := 𝓘(ℝ, E2)) y)
  ext1 w
  have h2 : p1ncoTwS ξ y y w = tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y
      (p1ncoTwS ξ (pt 2) y (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w)) := by
    have h := congrArg (fun S : E2 →L[ℝ] E2 =>
      S (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w)) hch
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [s2_tcc_inv (pt 2) y hsrc] at h
    exact h
  have h3 : p1ncoTwS ξ (pt 2) y (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w) =
      L (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w) +
        p1ncJ0 (L (p1ncJ0 (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w))) := by
    unfold p1ncoTwS
    rw [p1ncJ0_eq]
    rfl
  rw [p1ncoForm_inl, smul_apply, h2, h3]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply, hM]
  rw [p1k_tcc_j hsrc, p1ncJ0_eq, map_smul]

/-- The extension by `0` to the ghost sphere of a vector field on the main sphere. -/
def p1ncyExt (s : Section E2 sphere3) : Section E2 twoSpheres :=
  fun w => Sum.elim s (fun _ => (0 : E2)) w

lemma p1ncyExt_main (s : Section E2 sphere3) : p1ncMain (p1ncyExt s) = s := rfl

/-- **`qFu` depends on the germ of the section.** -/
lemma p1ncy_qFu_congr {s s' : Section E2 sphere3} {y : S2} (h : s =ᶠ[𝓝 y] s') :
    S2Q.qFu jStd p1NLoc ncMU s y = S2Q.qFu jStd p1NLoc ncMU s' y :=
  (p1ncs_fu_inl (p1ncyExt s') (η' := s) h).symm.trans
    (p1ncs_fu_inl (p1ncyExt s') (η' := s') (Eventually.of_forall fun _ => rfl))

/-- **`p1ncoTwS` depends on the germ of the section.** -/
lemma p1ncy_twS_congr {s s' : Section E2 sphere3} {z y : S2}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) (h : s =ᶠ[𝓝 y] s') :
    p1ncoTwS s z y = p1ncoTwS s' z y := by
  set ψ := extChartAt 𝓘(ℝ, E2) z with hψ
  have hc : ContinuousAt ψ.symm (ψ y) := (s2_mdifferentiableAt_symm z (ψ y)).continuousAt
  have h1 : ∀ᶠ x in 𝓝 (ψ y), s (ψ.symm x) = s' (ψ.symm x) :=
    hc.tendsto.eventually (by rw [ψ.left_inv hy]; exact h)
  have hev : s2C z s =ᶠ[𝓝 (ψ y)] s2C z s' := by
    filter_upwards [h1] with x hx
    simp only [s2C]
    rw [hx]
  unfold p1ncoTwS
  rw [hev.fderiv_eq]

/-- **On the disc `‖φ‖ < 1` the section of the identity of `S²`, read in the chart `ψ_z`, is
`½ p1ncoTwS`**, at every point. -/
theorem p1ncy_qFu_formAt (s : Section E2 sphere3) {z y : S2}
    (hys : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) (hsrc : y ∈ (φp).source) (h1 : ‖φp y‖ < 1) :
    formAt ncMU z (S2Q.qFu jStd p1NLoc ncMU s) y = (1 / 2 : ℝ) • p1ncoTwS s z y := by
  rw [← p1ncyExt_main s, ← p1ncf2_formAt_inl, ← p1ncoForm_formAt_inl _ hys]
  unfold formAt
  rw [p1ncy_fu_form _ hsrc h1]

/-! ## 2. The identity on the main sphere -/

/-- **The section of the identity of `S²` at the cut-off section**: with `ρ = 1 − χ₄`,
`s = η` on the main sphere, read in a chart `ψ_z` at `y`,
`qFu(ρ s) = ½ p1ncoTwS(ρ s) + ρ(y) (qFu(s) − ½ p1ncoTwS(s))`. -/
theorem p1ncy_main_pt (η : Section E2 twoSpheres) {z y : S2}
    (hys : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    formAt ncMU z (S2Q.qFu jStd p1NLoc ncMU (p1ncsDiscSec η)) y =
      (1 / 2 : ℝ) • p1ncoTwS (p1ncsDiscSec η) z y +
        p1ncqRho y • (formAt ncMU z (S2Q.qFu jStd p1NLoc ncMU (p1ncMain η)) y -
          (1 / 2 : ℝ) • p1ncoTwS (p1ncMain η) z y) := by
  by_cases hh : 3 / 4 < p1ndHt (Sum.inl y : S22)
  · obtain ⟨hsrc, h1⟩ := p1ncs_phi_lt hh
    rw [p1ncy_qFu_formAt _ hys hsrc h1, p1ncy_qFu_formAt _ hys hsrc h1, sub_self, smul_zero,
      add_zero]
  · have ho : IsOpen {y' : S2 | p1ndHt (Sum.inl y' : S22) < 21 / 25} :=
      isOpen_lt (contMDiff_p1ndHt.continuous.comp continuous_inl) continuous_const
    have hev : p1ncsDiscSec η =ᶠ[𝓝 y] p1ncMain η := by
      filter_upwards [ho.mem_nhds (show p1ndHt (Sum.inl y : S22) < 21 / 25 by
        linarith [not_lt.1 hh])] with y' hy'
      have hz : p1ncsChi4 (Sum.inl y' : twoSpheres.S) = 0 :=
        p1ncsCut_zero (by norm_num) (le_of_lt hy')
      change (1 - p1ncsChi4 (Sum.inl y')) • η (Sum.inl y') = η (Sum.inl y')
      rw [hz, sub_zero, one_smul]
    have hρ : p1ncqRho y = 1 := by
      have hz : p1ncsChi4 (Sum.inl y : twoSpheres.S) = 0 :=
        p1ncsCut_zero (by norm_num) (by linarith [not_lt.1 hh])
      change 1 - p1ncsChi4 (Sum.inl y) = 1
      rw [hz, sub_zero]
    have hq : S2Q.qFu jStd p1NLoc ncMU (p1ncsDiscSec η) y =
        S2Q.qFu jStd p1NLoc ncMU (p1ncMain η) y := p1ncy_qFu_congr hev
    have hF : formAt ncMU z (S2Q.qFu jStd p1NLoc ncMU (p1ncsDiscSec η)) y =
        formAt ncMU z (S2Q.qFu jStd p1NLoc ncMU (p1ncMain η)) y := by
      unfold formAt; rw [hq]
    rw [hF, p1ncy_twS_congr hys hev, hρ, one_smul, add_sub_cancel]

/-- **The identity of forms on the main sphere**: with `ρ = 1 − χ₄`,
`qFu((1 − χ₄) η) = ½ p1ncoTwS((1 − χ₄) η) + (1 − χ₄)(f_{u₀}(η) − p1ncoForm η)`, the first term
read at `y` in the chart `ψ_y`. -/
theorem p1ncy_main_form (η : Section E2 twoSpheres) :
    S2Q.qFu jStd p1NLoc ncMU (p1ncsDiscSec η) =
      ((fun y => (1 / 2 : ℝ) • p1ncoTwS (p1ncsDiscSec η) y y : Form E2 sphere3)) +
        p1nctCut (p1ncFu p1NLoc η - p1ncoForm η) := by
  refine funext fun (y : S2) => ?_
  have hy : y ∈ (extChartAt 𝓘(ℝ, E2) y).source := mem_extChartAt_source y
  have hself : ∀ ξ : Form E2 sphere3, formAt ncMU y ξ y = ξ y := fun ξ => by
    unfold formAt
    refine ContinuousLinearMap.ext fun v => ?_
    change tangentCoordChange 𝓘(ℝ, E2) y y y (ξ y (tangentCoordChange 𝓘(ℝ, E2) y y y v)) = _
    rw [tangentCoordChange_self hy, tangentCoordChange_self hy]
  have key := p1ncy_main_pt η hy
  rw [hself, hself] at key
  rw [key]
  change _ = _ + (1 - p1ncsChi4 (Sum.inl y)) • (p1ncFu p1NLoc η (Sum.inl y) -
    p1ncoForm η (Sum.inl y))
  rw [p1ncoForm_inl, p1ncs_fu_inl η (η' := p1ncMain η) (Eventually.of_forall fun _ => rfl)]
  rfl

/-! ## 3. The identity at the node -/

/-- **`f_{u₀}(η) = p1ncoForm η` where `χ₄ ≠ 0`.** -/
theorem p1ncy_fu_chi4 {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (N : P1NCLData A) (η : Section E2 twoSpheres) {y : twoSpheres.S} (hy : p1ncsChi4 y ≠ 0) :
    p1ncFu p1NLoc η y = p1ncoForm η y := by
  rcases y with y | y
  · have h1 : (21 / 25 : ℝ) < p1ndHt (Sum.inl y : S22) := p1ncsCut_pos (by norm_num) hy
    obtain ⟨hsrc, h2⟩ := p1ncs_phi_lt (x := y) (by linarith)
    exact p1ncy_fu_form η hsrc h2
  · exact p1ncf2_fu_ghost N η y

/-- **The identity of forms at the node**: `χ₄ Γ⁻¹ f_{u₀}(η) = χ₄ Γ⁻¹ p1ncoForm η`. -/
theorem p1ncy_node_form {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (N : P1NCLData A) (η : Section E2 twoSpheres) :
    p1ncgDown p1ncsChi4 (p1ncFu p1NLoc η) = p1ncgDown p1ncsChi4 (p1ncoForm η) := by
  funext y
  unfold p1ncgDown
  by_cases hy : p1ncsChi4 y = 0
  · rw [hy, zero_smul, zero_smul]
  · rw [p1ncy_fu_chi4 N η hy]

end GWMemoir
