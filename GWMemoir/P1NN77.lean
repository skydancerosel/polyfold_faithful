import GWMemoir.P1NN76
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The glued map of a ghost-bubble chart in the neck, read through the glued neck function

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the glued map
`⊕_a(c, u, v) = c + β_a u + (1 − β_a) v(· − R, · − ϑ)`), §3.1 (Definition 3.9) and
Lemmas 3.14–3.17 (transitions between ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`).

`GWMemoir.p1nez_neck_pt` states the neck part of the transition through the glued neck function
`p1nezGl` of a section (built from its neck representatives).  Here this function is related to
the glued map `⊕_a exp_{u₀}(η) = p1NGl β a (p1NPre L η)` of the chart: at the point
`y = χ⁻¹(e^{−2π(s + 1 + it)})` of the neck, `1 ≤ s ≤ R(a) − 1`, read in the chart `φ` of `S²` at
`e₂`,

  `φ(⊕_a exp_{u₀}(η)(y))_k = β(s − R/2) φ(y)_k + p1nezGl β R ϑ η k (s, t)`

(**`p1nez_gl_chart`**), for an atlas with the standard necks starting at `s₀ = 1`, a local
addition affine in the chart at `e₂` (`P1NAffine`), the reading `ζ` of `η` at the node
(`P1NGluNeck`), and `η` with matching values at the node.

* `p1nez_ep_eq`: `e^{−2π(s + 1 + it)} = E₊(s + it)` in the notation of the neck maps;
* `p1nez_c_div`: `c(a) / e^{−2π(s + 1 + it)} = e^{−2π(R − s + 1 + i(ϑ − t))}`;
* `p1nez_norm_phi_lt`: the point `y` lies in the disc `‖φ‖ < 1`;
* `p1nez_rep_X`, `p1nez_rep_Y`: the neck representatives at `inl e₂` and `inr e₂` are the
  readings of `ζ` minus the nodal value;
* Witness: `p1nez_gl_chart_witness` (`η = ζ = 0`, `L = p1NLoc`, `ρ = 1`).
-/

open Set Filter Topology MeasureTheory Polyfold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist)

/-! ## 1. The points of the neck -/

section Pts

/-- `expPolar (s + 1, t) = E₊(s + it)`. -/
lemma p1nez_ep_eq (s t : ℝ) :
    expPolar (s + 1, t) = p1ncLfEp ((s : ℂ) + (t : ℂ) * Complex.I) := by
  unfold expPolar p1ncLfEp
  congr 1
  push_cast
  ring

/-- **The ghost coordinate of a point of the neck**: `c(a) / e^{−2π(s + 1 + it)}` is
`e^{−2π(R − s + 1 + i(ϑ − t))}`, `R = R(a)`, `ϑ = ϑ(a)`. -/
lemma p1nez_c_div (a : ℂ) (s t : ℝ) :
    nodeSa_c a / expPolar (s + 1, t) = expPolar (glLength a - s + 1, glTwist a - t) := by
  rw [nodeSa_c, saU_ep]
  unfold expPolar
  rw [← Complex.exp_sub]
  congr 1
  push_cast
  ring

/-- **The points `χ⁻¹(e^{−2π(s + 1 + it)})`, `s ≥ 0`, lie in the disc `‖φ‖ < 1`** of the chart
`φ` of `S²` at `e₂`. -/
lemma p1nez_norm_phi_lt {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm (expPolar (s + 1, t)))‖ < 1 := by
  rw [p1ng_norm_phi (nodeSa_chi_symm_ne _), nodeSa_chi_chi_symm, norm_expPolar]
  have h1 : Real.exp (-2 * Real.pi * (s + 1)) ≤ Real.exp (-1) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  have h2 := Real.exp_neg_one_lt_half
  simp only at h1 ⊢
  linarith

end Pts

/-! ## 2. The neck representatives as readings of `ζ` -/

section Reps

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)

lemma p1nez_node_X : A.node (glNodeX A) = Sum.inl (pt 2) := A.exists_node_inl.choose_spec

lemma p1nez_node_Y : A.node (glNodeY A) = Sum.inr (pt 2) :=
  (SectionAtlas.exists_node_inr A).choose_spec

include hA in
lemma p1nez_hol_X : A.hol (glNodeX A) = holChartInl := by
  rw [hA, p1nez_node_X]; rfl

include hA in
lemma p1nez_hol_Y : A.hol (glNodeY A) = holChartInr := by
  rw [hA, p1nez_node_Y]; rfl

/-- **The neck representative at `inl e₂`**, `s ≥ 1`, `s₀ = 1`: the reading of `η` in the
chart at `e₂` at `χ⁻¹(e^{−2π(s + 1 + it)})`, minus the nodal value. -/
lemma p1nez_rep_X (hs0 : A.s0 (glNodeX A) = 1) (η : Section E2 twoSpheres) (k : Fin p1mcN)
    {s : ℝ} (hs : 1 ≤ s) (t : ℝ) :
    neckRep (p1NAtlas A hA) (glNodeX A) k η (s, t) =
      crd k (tangentCoordChange 𝓘(ℝ, E2) (nodeU_chart.symm (expPolar (s + 1, t))) (pt 2 : S2)
        (nodeU_chart.symm (expPolar (s + 1, t)))
        (η (Sum.inl (nodeU_chart.symm (expPolar (s + 1, t)))))) -
      neckConst (p1NAtlas A hA) (glNodeX A) k η := by
  have hpol : twoSpheres.polar ((p1NAtlas A hA).hol (glNodeX A))
      (s + (p1NAtlas A hA).s0 (glNodeX A), t) =
        (Sum.inl (nodeU_chart.symm (expPolar (s + 1, t))) : S22) := by
    change twoSpheres.polar (A.hol (glNodeX A)) (s + A.s0 (glNodeX A), t) = _
    rw [p1nez_hol_X hA, hs0]
    exact p1nn_polar_inl _
  have hnode : (p1NAtlas A hA).node (glNodeX A) = Sum.inl (pt 2) := p1nez_node_X
  simp only [neckRep, Real.smoothTransition.one_of_one_le hs, one_mul]
  rw [hpol, hnode]
  rfl

/-- **The neck representative at `inr e₂`**, `s ≥ 1`, `s₀ = 1`: `η` at
`inr χ⁻¹(e^{−2π(s + 1 + it)})`, minus the nodal value. -/
lemma p1nez_rep_Y (hs0 : A.s0 (glNodeY A) = 1) (η : Section E2 twoSpheres) (k : Fin p1mcN)
    {s : ℝ} (hs : 1 ≤ s) (t : ℝ) :
    neckRep (p1NAtlas A hA) (glNodeY A) k η (s, t) =
      crd k (η (Sum.inr (nodeU_chart.symm (expPolar (s + 1, t))))) -
      neckConst (p1NAtlas A hA) (glNodeY A) k η := by
  have hpol : twoSpheres.polar ((p1NAtlas A hA).hol (glNodeY A))
      (s + (p1NAtlas A hA).s0 (glNodeY A), t) =
        (Sum.inr (nodeU_chart.symm (expPolar (s + 1, t))) : S22) := by
    change twoSpheres.polar (A.hol (glNodeY A)) (s + A.s0 (glNodeY A), t) = _
    rw [p1nez_hol_Y hA, hs0]
    change holChartInr.symm _ = _
    exact nodeSec_holChartInr_symm _
  have hnode : (p1NAtlas A hA).node (glNodeY A) = Sum.inr (pt 2) := p1nez_node_Y
  simp only [neckRep, Real.smoothTransition.one_of_one_le hs, one_mul]
  rw [hpol, hnode]
  change crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) _) - _ = _
  rw [tangentCoordChange_self (mem_extChartAt_source _)]

/-- **Matching values give one nodal value**: `c_y = c_x`. -/
lemma p1nez_const_Y {η : Section E2 twoSpheres} (hm : IsMatchingSection twoSpheres η)
    (k : Fin p1mcN) :
    neckConst (p1NAtlas A hA) (glNodeY A) k η = neckConst (p1NAtlas A hA) (glNodeX A) k η := by
  have hX : (p1NAtlas A hA).node (glNodeX A) = Sum.inl (pt 2) := p1nez_node_X
  have hY : (p1NAtlas A hA).node (glNodeY A) = Sum.inr (pt 2) := p1nez_node_Y
  have e : (η (Sum.inl (pt 2)) : E2) = η (Sum.inr (pt 2)) := hm _ _ rfl
  simp only [neckConst, hX, hY, e]

end Reps

/-! ## 3. The glued map in the neck -/

section Chart

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {L : LocalAddition E2 S2} {ρ d : ℝ} {η : Section E2 twoSpheres} {ζ : twoSpheres.S → E2}

/-- **The glued map of the chart in the neck, read in the chart at `e₂`**: for `a ≠ 0`,
`1 ≤ s ≤ R(a) − 1` and `y = χ⁻¹(e^{−2π(s + 1 + it)})`,
`φ(⊕_a exp_{u₀}(η)(y))_k = β(s − R/2) φ(y)_k + p1nezGl β R ϑ η k (s, t)`, `R = R(a)`,
`ϑ = ϑ(a)`, for an atlas with standard necks starting at `s₀ = 1`, `L` affine in the chart at
`e₂` on `‖φ‖ < ρ`, `ρ ≥ 1`, `ζ` the reading of `η` at the node, and `η` with matching values. -/
theorem p1nez_gl_chart (hs0X : A.s0 (glNodeX A) = 1) (hs0Y : A.s0 (glNodeY A) = 1)
    (hL : P1NAffine L ρ) (hρ : 1 ≤ ρ) (hN : P1NGluNeck ρ d η ζ)
    (hm : IsMatchingSection twoSpheres η) (β : ℝ → ℝ) {a : ℂ} {s t : ℝ} (hs : 1 ≤ s)
    (hsR : s ≤ glLength a - 1) (k : Fin p1mcN) :
    crd k (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
        (p1NGl β a (p1NPre L η) (nodeU_chart.symm (expPolar (s + 1, t))))) =
      β (s - glLength a / 2) *
          crd k (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm (expPolar (s + 1, t)))) +
        p1nezGl hA β (glLength a) (glTwist a) η k (s, t) := by
  set w := expPolar (s + 1, t) with hwdef
  set y := nodeU_chart.symm w with hydef
  have hy : y ≠ -pt 2 := nodeSa_chi_symm_ne _
  have hρy : ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ < ρ :=
    (p1nez_norm_phi_lt (by linarith) t).trans_le hρ
  have hw0 : w ≠ 0 := by rw [hwdef]; exact Complex.exp_ne_zero _
  have hb : nodeSec_b β (glLength a) (nodeU_chart y) = β (s - glLength a / 2) := by
    rw [hydef, nodeSa_chi_chi_symm, hwdef, ← saU_ep, nodeSec_b_ep]
    rfl
  rw [p1NGl_eq_neck hL hN β a hy hρy, p1ng_phi_symm, hydef, nodeSec_G_chi, if_neg hw0,
    ← hydef, hb, p1nez_c_div]
  -- the readings of `ζ`
  have hX := p1nez_rep_X hA hs0X η k hs t
  have hY := p1nez_rep_Y hA hs0Y η k (s := glLength a - s) (by linarith) (glTwist a - t)
  rw [← hN.main y hy hρy] at hX
  rw [← hN.ghost] at hY
  have hcY := p1nez_const_Y hA hm (η := η) k
  simp only [map_add, map_smul, smul_eq_mul, p1nezGl]
  have hbw : nodeSec_b β (glLength a) w = β (s - glLength a / 2) := by
    rw [hydef, nodeSa_chi_chi_symm] at hb; exact hb
  rw [hX, hY, hcY, hbw]
  ring

end Chart

/-! ## 4. Witness -/

/-- **The hypotheses of `p1nez_gl_chart` are satisfiable**: an atlas with standard necks starting
at `s₀ = 1` (`GWMemoir.p1n_exists_atlas`), `L = p1NLoc` (affine on `‖φ‖ < 1`), `ρ = 1`,
`η = ζ = 0`, `s = 1` and `a` with `R(a) ≥ 2`. -/
theorem p1nez_gl_chart_witness :
    ∃ A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)), IsStdNeck A ∧
      A.s0 (glNodeX A) = 1 ∧ A.s0 (glNodeY A) = 1 ∧ P1NAffine p1NLoc 1 ∧ (1 : ℝ) ≤ 1 ∧
      P1NGluNeck 1 (nodeWeights 0) (0 : Section E2 twoSpheres) 0 ∧
      IsMatchingSection twoSpheres (0 : Section E2 twoSpheres) ∧
      ∃ a : ℂ, (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ glLength a - 1 := by
  obtain ⟨A, hA, h1, -⟩ := p1n_exists_atlas
  have ha0 : ((1 / 4 : ℝ) : ℂ) ≠ 0 := by norm_num
  have ha1 : ‖((1 / 4 : ℝ) : ℂ)‖ < 1 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
  refine ⟨A, hA, h1 _, h1 _, p1NLoc_affine, le_rfl,
    p1NGluNeck_zero one_pos (nodeWeights_spec.2.2 0), fun _ _ _ => rfl, (1 / 4 : ℝ), le_rfl, ?_⟩
  have := Neck.two_le_glLength ha0 ha1
  linarith

end GWMemoir
