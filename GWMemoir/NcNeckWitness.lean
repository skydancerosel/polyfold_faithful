import GWMemoir.NcNeckFred
import GWMemoir.NcNodeFrWitness

/-!
# The frame coefficient at a map nonconstant near the node, and a witness

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.8 (p. 104),
on two spheres joined at a node, `Q = E`.

## The frame coefficient

For a smooth almost complex structure `J` with `Γ` invertible (`NcAnyData`) and a smooth map
`u : S → E` with `u = 0` at the nodal points, the frame `C(y) = Γ(u(y), 0)⁻¹` of
`GWMemoir.NcNodeBase` gives the coefficient `c = C − 1`, with inverse `1 + c' = Γ(u, 0)`
(`ncNeckFrame`, `ncNeckFrameInv`).  Near the node, where the cut-off of the core vanishes, the
section at `u` read in this frame is `½ (C d(u + η) + J₀ C d(u + η) j)`, so its linearization in
`η` is `ξ ↦ ½ (C dξ + J₀ C dξ j)`, whose leading part is `D((1 + c)ξ)`.

* **`ncNeckFrame_mat`**, **`ncNeckFrameInv_mat`**: `c` and `c'` are smooth and vanish at the nodal
  points (`NcNeckMat`), and `(1 + c')(1 + c) = (1 + c)(1 + c') = 1`.
* `ncNeckFrame_ne_zero`: `c(y) ≠ 0` wherever `J(u(y)) ≠ J(0)`.

## The witness

**`ncNeck_witness`**: on `E = ℝ²`, with the atlas, the gluing data and the weights of
`ncNode_witness`, the almost complex structure `J(w) = Φ(‖w‖²) J₀ Φ(‖w‖²)⁻¹` (which differs from
`J₀` at every `w ≠ 0`) and the map `u(y) = y₀ e₀` (the first coordinate of `y ∈ S² ⊂ ℝ³` on both
spheres, `0` at the nodal points), the coefficient `c = Γ(u, 0)⁻¹ − 1` is nonzero at points of
every neck arbitrarily close to the node, and for every `a` the operator `ncNeckFam a` with this
`c` (and `Z = 0`) is sc-Fredholm of index `2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The frame coefficient -/

section Frame

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma ncNeck_gammaFlat_zero (J : AlmostComplexStructure E E) :
    gammaFlat J 0 0 = ContinuousLinearMap.id ℝ E := by
  have h := J.sq 0
  ext1 x
  have hx := congrArg (fun L : E →L[ℝ] E => L x) h
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply] at hx
  simp only [gammaFlat, complexPart, _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hx]
  module

lemma ncNeck_C_zero (D : NcAnyData E) : D.C 0 0 = ContinuousLinearMap.id ℝ E := by
  rw [NcAnyData.C, ncNeck_gammaFlat_zero]
  exact Ring.inverse_one _

/-- The coefficient `c(y) = Γ(u(y), 0)⁻¹ − 1` of the frame. -/
def ncNeckFrame (D : NcAnyData E) (u : Section E twoSpheres) (y : twoSpheres.S) : E →L[ℝ] E :=
  D.C (u y) 0 - ContinuousLinearMap.id ℝ E

/-- The coefficient `c'(y) = Γ(u(y), 0) − 1` of the inverse frame. -/
def ncNeckFrameInv (D : NcAnyData E) (u : Section E twoSpheres) (y : twoSpheres.S) :
    E →L[ℝ] E :=
  gammaFlat D.acs (u y) 0 - ContinuousLinearMap.id ℝ E

variable (D : NcAnyData E) {u : Section E twoSpheres} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
  (hu0 : ∀ x ∈ twoSpheres.nodalPts, u x = 0)

include hu hu0 in
theorem ncNeckFrame_mat : NcNeckMat (ncNeckFrame D u) := by
  refine ⟨?_, fun x hx => ?_⟩
  · have h1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ fun y => Function.uncurry D.C (u y, 0) :=
      D.contDiff_C.comp_contMDiff (hu.prodMk_space contMDiff_const)
    exact h1.sub contMDiff_const
  · simp only [ncNeckFrame, hu0 x hx, ncNeck_C_zero, sub_self]

include hu hu0 in
theorem ncNeckFrameInv_mat : NcNeckMat (ncNeckFrameInv D u) := by
  refine ⟨?_, fun x hx => ?_⟩
  · have h1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ fun y => gammaFlat D.acs (u y) 0 :=
      (contDiff_gammaFlat D.acs).comp_contMDiff (hu.prodMk_space contMDiff_const)
    exact h1.sub contMDiff_const
  · simp only [ncNeckFrameInv, hu0 x hx, ncNeck_gammaFlat_zero, sub_self]

lemma ncNeckFrame_inv (y : twoSpheres.S) :
    (ContinuousLinearMap.id ℝ E + ncNeckFrameInv D u y).comp
      (ContinuousLinearMap.id ℝ E + ncNeckFrame D u y) = ContinuousLinearMap.id ℝ E := by
  simp only [ncNeckFrame, ncNeckFrameInv, add_sub_cancel]
  exact D.gam_C (u y) 0

lemma ncNeckFrame_inv' (y : twoSpheres.S) :
    (ContinuousLinearMap.id ℝ E + ncNeckFrame D u y).comp
      (ContinuousLinearMap.id ℝ E + ncNeckFrameInv D u y) = ContinuousLinearMap.id ℝ E := by
  simp only [ncNeckFrame, ncNeckFrameInv, add_sub_cancel]
  exact D.C_gam (u y) 0

/-- **The frame coefficient is nonzero wherever `J(u(y)) ≠ J(0)`.** -/
theorem ncNeckFrame_ne_zero {y : twoSpheres.S} (hy : D.acs.J (u y) ≠ D.acs.J 0) :
    ncNeckFrame D u y ≠ 0 := by
  intro h
  have hC : D.C (u y) 0 = ContinuousLinearMap.id ℝ E := sub_eq_zero.1 h
  have hG : gammaFlat D.acs (u y) 0 = ContinuousLinearMap.id ℝ E := by
    have := D.gam_C (u y) 0
    rwa [hC, ContinuousLinearMap.comp_id] at this
  apply hy
  have h0 := D.acs.sq 0
  ext1 x
  have e1 := congrArg (fun L : E →L[ℝ] E => L (D.acs.J 0 x)) hG
  have e2 := congrArg (fun L : E →L[ℝ] E => L x) h0
  simp only [gammaFlat, complexPart, _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    _root_.neg_apply] at e1 e2
  rw [e2, map_neg] at e1
  have e3 : D.acs.J (u y) x = D.acs.J 0 x := by
    have := congrArg (fun v => (2 : ℝ) • v) e1
    simp only [smul_sub, smul_smul, smul_neg] at this
    norm_num at this
    linear_combination (norm := module) this
  exact e3

end Frame

/-! ## 2. The witness on `ℝ²` -/

section Witness

lemma contDiff_ncNeckRho : ContDiff ℝ ∞ fun w : NcJR2 => ‖w‖ ^ 2 := contDiff_norm_sq ℝ

/-- **The almost complex structure of the witness**: `J(w) = Φ(‖w‖²) J₀ Φ(‖w‖²)⁻¹`, with `Γ`
invertible. -/
def ncNeckJ : NcAnyData NcJR2 := ncJ_hyp.ncAnyOf contDiff_ncNeckRho

lemma ncNeckJ_J (w : NcJR2) : ncNeckJ.acs.J w = ncJ_hyp.Jt (‖w‖ ^ 2) := rfl

/-- **`J(w) ≠ J(0)` for every `w ≠ 0`.** -/
theorem ncNeckJ_ne {w : NcJR2} (hw : w ≠ 0) : ncNeckJ.acs.J w ≠ ncNeckJ.acs.J 0 := by
  rw [ncNeckJ_J, ncNeckJ_J, norm_zero]
  exact ncJ_hyp_Jt_ne (by simpa using hw)

/-- The first coordinate of `y ∈ S² ⊂ ℝ³`, on both spheres. -/
def ncNeckCoord : twoSpheres.S → ℝ :=
  Sum.elim (fun x : S2 => (x : E3) 0) fun x : S2 => (x : E3) 0

/-- **The map of the witness**: `u(y) = y₀ e₀`. -/
def ncNeckU (y : twoSpheres.S) : NcJR2 := ncNeckCoord y • EuclideanSpace.single 0 1

lemma contMDiff_ncNeckU : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, NcJR2) ∞ ncNeckU := by
  have h : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ fun x : S2 => (x : E3) 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).contDiff.contMDiff.comp (contMDiff_coe_sphere (n := 2))
  exact (h.sumElim h).smul contMDiff_const

lemma ncNeckU_nodal : ∀ x ∈ twoSpheres.nodalPts, ncNeckU x = 0 := by
  intro x hx
  rcases twoSpheres_nodal_cases hx with rfl | rfl <;> simp [ncNeckU, ncNeckCoord, pt]

lemma ncNeckCoord_side (x : twoSpheres.S) (z : S2) :
    ncNeckCoord (ncNeckSide x z) = (z : E3) 0 := by
  rcases x with x | x <;> rfl

/-- **`u` is nonconstant on every neck, arbitrarily close to the node**, and so is the frame
coefficient. -/
theorem ncNeckFrame_neck_ne {A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))}
    (hA : IsStdNeck A) (j : Fin A.nn) (S : ℝ) :
    ∃ p : ℝ × ℝ, S ≤ p.1 ∧ ncNeckU (twoSpheres.polar (A.hol j) p) ≠ 0 ∧
      ncNeckFrame ncNeckJ ncNeckU (twoSpheres.polar (A.hol j) p) ≠ 0 := by
  have hre : 0 < (expPolar (S, 0)).re := by
    simp only [expPolar, Complex.exp_re]
    simp [Real.exp_pos]
  have hco : ncNeckCoord (twoSpheres.polar (A.hol j) (S, 0)) ≠ 0 := by
    rw [ncNeck_polar hA, ncNeckCoord_side]
    change stereoCInv (-1) (expPolar (S, 0)) 0 ≠ 0
    rw [(stereoCInv_apply (-1) _).1]
    exact div_ne_zero (by linarith) (by nlinarith [Complex.normSq_nonneg (expPolar (S, 0))])
  have hu : ncNeckU (twoSpheres.polar (A.hol j) (S, 0)) ≠ 0 := by
    simp only [ncNeckU, ne_eq, smul_eq_zero, hco, false_or]
    simp
  exact ⟨(S, 0), le_rfl, hu, ncNeckFrame_ne_zero ncNeckJ (ncNeckJ_ne hu)⟩

/-- **Witness**: on `E = ℝ²`, with the atlas, the gluing data and the weights of
`ncNode_witness`, the almost complex structure `ncNeckJ` and the map `u(y) = y₀ e₀` (smooth,
`0` at the nodal points), the frame coefficient `c = Γ(u, 0)⁻¹ − 1` and its inverse satisfy
`NcNeckMat`, `c` is nonzero at points of every neck arbitrarily close to the node, and for
every `a` the operator `ncNeckFam a` (with `Z = 0`) is sc-Fredholm of index `2`; at `a = 0` it is
`ξ ↦ D ξ + D(cξ)`. -/
theorem ncNeck_witness :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A)
      (hc : NcNeckMat (ncNeckFrame ncNeckJ ncNeckU))
      (hc' : NcNeckMat (ncNeckFrameInv ncNeckJ ncNeckU)),
      (∀ j (S : ℝ), ∃ p : ℝ × ℝ, S ≤ p.1 ∧ ncNeckU (twoSpheres.polar (A.hol j) p) ≠ 0 ∧
        ncNeckFrame ncNeckJ ncNeckU (twoSpheres.polar (A.hol j) p) ≠ 0) ∧
      ∀ a : ℂ,
        IsScFredholm (ncNeckFam ncNeckJ.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG hc hc'
          (ncNeckFrame_inv ncNeckJ) (ncNeckFrame_inv' ncNeckJ) ncFr_coreZ_zero.ncNeckZ
          (ncFr_antiZ_zero _) a) ∧
        scIndex (ncNeckFam ncNeckJ.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG hc hc'
          (ncNeckFrame_inv ncNeckJ) (ncNeckFrame_inv' ncNeckJ) ncFr_coreZ_zero.ncNeckZ
          (ncFr_antiZ_zero _) a) = 2 := by
  obtain ⟨A, hsm, G, hA, hG, -⟩ := ncNode_witness
  have hc := ncNeckFrame_mat ncNeckJ contMDiff_ncNeckU ncNeckU_nodal
  have hc' := ncNeckFrameInv_mat ncNeckJ contMDiff_ncNeckU ncNeckU_nodal
  refine ⟨A, hsm, G, hA, hG, hc, hc', fun j S => ncNeckFrame_neck_ne hA j S, fun a => ?_⟩
  obtain ⟨h1, h2⟩ := ncNeckFam_isScFredholm ncNeckJ.acs hsm G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG hc hc'
    (ncNeckFrame_inv ncNeckJ) (ncNeckFrame_inv' ncNeckJ) ncFr_coreZ_zero.ncNeckZ
    (ncFr_antiZ_zero _) a
  exact ⟨h1, h2.trans (by simp)⟩

end Witness

end GWMemoir
