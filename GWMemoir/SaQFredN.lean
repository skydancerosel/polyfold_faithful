import GWMemoir.SaQFredA
import GWMemoir.GlueEquations

/-!
# The neck blocks of the nonlinear section over `O_q` at `a ≠ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.4)–(4.6) (pp. 103–104)
and (4.18) (p. 116), at a constant map `u ≡ q` into a manifold `Q` with a smooth almost complex
structure `J`, for `a ≠ 0`, `R = φ(|a|)`, on the neck `Z_a = [0, R] × S¹` of the glued domain with
its standard complex structure in `(s, t)`.

## The neck blocks

By `fN_of_ne`, `f̃(a, η) = Θ̂_a (D η + K_a η) + Ñ(η)`, and the neck blocks of `Ñ(η)` vanish
(`NcNodeData.NL_snd`): the core `χ = 1` avoids the polar regions of the necks.  So `⊕̂_a` and
`⊖̂_a` of `f̃(a, η)` are those of the linear filled operator (**`saQN_glHat_fN`**,
**`saQN_glAnti_fN`**), and the equations (4.18) of `GWMemoir.GlueEquations` carry over.

## The chart reading at `q`

The structure on `E` is `J̃` (`saQExt`), so `J₀ = J̃(0) = J^q(0)` is `J(q)` read in the chart
at `q`, `qJMat J q q` (**`saQN_J0`**).  On `Z_a` the glued map into `Q` is
`w_a = ⊕_a exp_q(η) = exp_q(⊕_a η)` (`nodeQ_glued_neck`).

## Main results

* **`saQN_glue`**: `⊕̂_a f̃(a, η) = ½ (∂_s + J(q) ∂_t) ⊕_a(h)` almost everywhere on
  `(1, R − 1) × S¹`, in every coordinate `k`, with `J(q)` read in the chart at `q`.
* **`saQN_antiGlue`**: `⊖̂_a f̃(a, η) = (∂_s + J(q) ∂_t) ⊖_a(h)` there, with the same `J(q)`.
* **`saQN_section_neck`**: for a point `(a, η)` of `O_q` with `a ≠ 0`, the section `η`, its values
  in the chart, the glued map `w_a = exp_q(⊕_a η)` on `Z_a`, and both equations.
* **`saQN_witness_nonconst`**: on `Q = ℝ²` with `J = ncAnyWit` at `q = 0`, a point of `O_q` with
  `a ≠ 0` at which both equations hold, and `J` takes two different values inside the ball on
  which `J̃ = J`.

## Reading

On the necks `χ = 0`, so the section is the operator of `J^χ = J(q)`, the structure frozen at
`q` (`NcNodeData.M_zero_of`): `½ (∂_s + J(q) ∂_t)` of the glued map read in the chart.  It is
`Γ_{w_a→q} ∂̄_J(w_a)` where `J^q = J^q(0)` at the values of `⊕_a η`, for instance when `J` is
constant near `q` in the chart (the case `IsConstNear` of `NcNodeData.G_eq_secU`).

## What these files leave open

* The equations hold for the elements `⊕_a(h)` (`glGlueW`) and `⊖_a(h)` (`glAntiW`) of the
  Sobolev spaces built from the neck blocks.  Matching them almost everywhere with the
  coordinates of `⊕_a η` as a function on `Z_a`, through the neck charts of the atlas and the
  disc coordinates `σ_x, σ_y` of `nodeU_stdDisks`, is not part of these files.
* On `[0, 1] × S¹` and `[R − 1, R] × S¹` the neck blocks also see the chart changes of the
  neck rows; the equations above are stated on `(1, R − 1) × S¹`, as in `GWMemoir.GlueEquations`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff glLength glTwist Van Zcyl glue)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

section Neck

variable {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)
  (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (J : AlmostComplexStructure E Q) (q : Q)

local notation "SE" => secScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OO" => saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OQ" => saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG (saQRadJ J q)
local notation "FN" => N.fN hsm G δ h0 hmono hA hδ hδ0 hG

/-- `J₀ = J̃(0)` is `J(q)` read in the chart at `q`. -/
lemma saQN_J0 (hND : N.D = saQExt J q) : N.D.acs.J 0 = qJMat J q q := by
  have h0 : ‖(0 : E)‖ < saQExtRad J q := by rw [norm_zero]; exact saQExtRad_pos J q
  rw [hND, saQExt_J J q h0, saQJq, nodeQ_exp_zero]

/-- `f̃(a, η) = T_a η + Ñ(η)` at `a ≠ 0`, on the fibre blocks. -/
lemma saQN_fN_eq {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG) (x : SE 0) :
    (FN (a, x)).1 = (filledOp N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 x).1 +
      N.NL G δ h0 hmono hA hδ 0 x.1 := by
  change (fGlue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG (a, x)).1 +
    (N.nS hsm G δ h0 hmono hA hδ hδ0 hG x).1 = _
  rw [fGlue_of_ne N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG ha ha0]
  rfl

include hsm in
/-- **`Ñ` is invisible on the node pair**: `glP` and `glN` of `Ñ(η)` vanish. -/
lemma saQN_glPN_NL {a : ℂ} (v : (blocks A δ h0 hmono) 0) (k : Fin (Module.finrank ℝ E)) :
    glP δ h0 hmono (glNodeX A) 0 k (N.NL G δ h0 hmono hA hδ 0 v) = 0 ∧
      glN δ h0 hmono (glLength a) (glTwist a) (glNodeY A) 0 k (N.NL G δ h0 hmono hA hδ 0 v) =
        0 := by
  set w := N.NL G δ h0 hmono hA hδ 0 v
  have hF : ∀ jk', glFibNeck δ h0 hmono 0 jk' w = 0 := fun jk' => by
    change w.2 jk' = 0
    rw [N.NL_snd hsm G δ h0 hmono hA hδ v]
    rfl
  exact ⟨by rw [glP, ContinuousLinearMap.comp_apply, hF, map_zero],
    by rw [glN, _root_.neg_apply, ContinuousLinearMap.comp_apply, hF, map_zero, neg_zero]⟩

/-- **`⊕̂_a f̃(a, η)` is `⊕̂_a` of the linear filled operator.** -/
lemma saQN_glHat_fN {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG) (x : SE 0)
    (k : Fin (Module.finrank ℝ E)) :
    glHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k
        (FN (a, x)).1 =
      glHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k
        (filledOp N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 x).1 := by
  obtain ⟨hP, hN⟩ := saQN_glPN_NL N hsm G δ h0 hmono hA hδ (a := a) x.1 k
  rw [saQN_fN_eq N hsm G δ h0 hmono hA hδ hδ0 hG ha ha0, map_add, add_eq_left, glHat,
    _root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hP, hN,
    map_zero, map_zero]
  exact add_zero _

/-- **`⊖̂_a f̃(a, η)` is `⊖̂_a` of the linear filled operator.** -/
lemma saQN_glAnti_fN {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG) (x : SE 0)
    (k : Fin (Module.finrank ℝ E)) :
    glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k
        (FN (a, x)).1 =
      glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k
        (filledOp N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 x).1 := by
  obtain ⟨hP, hN⟩ := saQN_glPN_NL N hsm G δ h0 hmono hA hδ (a := a) x.1 k
  rw [saQN_fN_eq N hsm G δ h0 hmono hA hδ hδ0 hG ha ha0, map_add, add_eq_left, glAnti,
    _root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hP, hN,
    map_zero, map_zero]
  exact add_zero _

/-- **The glued equation for the nonlinear section, read in the chart at `q`**:
`⊕̂_a f̃(a, η) = ½ (∂_s + J(q) ∂_t) ⊕_a(h)` almost everywhere on `(1, R − 1) × S¹`, in every
coordinate `k`, with `J(q)` read in the chart at `q` (`qJMat J q q`). -/
theorem saQN_glue (hND : N.D = saQExt J q) {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG)
    (x : SE 0) (k : Fin (Module.finrank ℝ E)) :
    Van (Ioo 1 (glLength a - 1)) (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (glHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k
          (FN (a, x)).1 -
        (1 / 2 : ℝ) • glDbar δ h0 hmono 0 (qJMat J q q) (glGlueW δ h0 hmono isCutoff_stdCutoff
          (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0) k x.1)) := by
  rw [saQN_glHat_fN N hsm G δ h0 hmono hA hδ hδ0 hG ha ha0, ← saQN_J0 N J q hND]
  exact memoir_equation_4_18_glue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 x k

/-- **The anti-glued equation for the nonlinear section, read in the chart at `q`**:
`⊖̂_a f̃(a, η) = (∂_s + J(q) ∂_t) ⊖_a(h)` almost everywhere on `(1, R − 1) × S¹`, in every
coordinate `k`. -/
theorem saQN_antiGlue (hND : N.D = saQExt J q) {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG)
    (x : SE 0) (k : Fin (Module.finrank ℝ E)) :
    Van (Ioo 1 (glLength a - 1)) (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k
          (FN (a, x)).1 -
        glDbarAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A)
          0 (qJMat J q q) k x.1)) := by
  rw [saQN_glAnti_fN N hsm G δ h0 hmono hA hδ hδ0 hG ha ha0, ← saQN_J0 N J q hND]
  exact memoir_equation_4_18_antiGlue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 x k

/-- **The nonlinear section over `O_q` on the neck of `Z_a`**: for a point `x = (a, η)` of `O_q`
with `a ≠ 0` (so `|a| < a₂ ≤ a₀`), `η` is represented by `x` with values in the chart at `q`;
on `Z_a` the glued map into `Q` is `exp_q(⊕_a η)`; and `⊕̂_a`, `⊖̂_a` of `f̃(a, η)` satisfy the
two equations (4.18) with `J(q)` read in the chart at `q`. -/
theorem saQN_section_neck (hND : N.D = saQExt J q) (x : OQ)
    (ha : ((x.1 : OO) : (linFamDom SE) 0).1 ≠ 0) (D : nodeU_Disks) (β : ℝ → ℝ) :
    ∃ η : Section E twoSpheres, IsRep η ((x.1 : OO) : (linFamDom SE) 0).2.1 ∧
      NodeQSmall q η ∧
      (∀ z : Zcyl (glLength ((x.1 : OO) : (linFamDom SE) 0).1),
        nodeQ_glued q D β ((x.1 : OO) : (linFamDom SE) 0).1 η (Sum.inr z) =
          nodeQ_exp q (glue β (glLength ((x.1 : OO) : (linFamDom SE) 0).1)
            (glTwist ((x.1 : OO) : (linFamDom SE) 0).1) (nodeU_pair D η) z)) ∧
      ∀ k : Fin (Module.finrank ℝ E),
        Van (Ioo 1 (glLength ((x.1 : OO) : (linFamDom SE) 0).1 - 1))
          (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
            (glHat δ h0 hmono isCutoff_stdCutoff (glLength ((x.1 : OO) : (linFamDom SE) 0).1)
                (glTwist ((x.1 : OO) : (linFamDom SE) 0).1) (glNodeX A) (glNodeY A) 0 k
                (FN ((x.1 : OO) : (linFamDom SE) 0)).1 -
              (1 / 2 : ℝ) • glDbar δ h0 hmono 0 (qJMat J q q) (glGlueW δ h0 hmono
                isCutoff_stdCutoff (glLength ((x.1 : OO) : (linFamDom SE) 0).1)
                (glTwist ((x.1 : OO) : (linFamDom SE) 0).1) (glNodeX A) (glNodeY A) 0) k
                ((x.1 : OO) : (linFamDom SE) 0).2.1)) ∧
        Van (Ioo 1 (glLength ((x.1 : OO) : (linFamDom SE) 0).1 - 1))
          (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
            (glAnti δ h0 hmono isCutoff_stdCutoff (glLength ((x.1 : OO) : (linFamDom SE) 0).1)
                (glTwist ((x.1 : OO) : (linFamDom SE) 0).1) (glNodeX A) (glNodeY A) 0 k
                (FN ((x.1 : OO) : (linFamDom SE) 0)).1 -
              glDbarAnti δ h0 hmono isCutoff_stdCutoff
                (glLength ((x.1 : OO) : (linFamDom SE) 0).1)
                (glTwist ((x.1 : OO) : (linFamDom SE) 0).1) (glNodeX A) (glNodeY A) 0
                (qJMat J q q) k ((x.1 : OO) : (linFamDom SE) 0).2.1)) := by
  obtain ⟨η, -, hr, hη⟩ := saQ_exists_eta N hsm G δ h0 hmono hA hδ hδ0 hG J q x
  have ha0 := (mem_saBU_of_mem_saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG x.1.2).trans_le
    (saA2_le_a0 hG)
  refine ⟨η, hr, fun y => (hη y).trans (saQExtRad_lt J q), fun z => nodeQ_glued_neck q D β _ _ z,
    fun k => ⟨?_, ?_⟩⟩
  · exact saQN_glue N hsm G δ h0 hmono hA hδ hδ0 hG J q hND ha ha0 _ k
  · exact saQN_antiGlue N hsm G δ h0 hmono hA hδ hδ0 hG J q hND ha ha0 _ k

end Neck

/-! ## The witness -/

/-- **Witness at `a ≠ 0` with `J` nonconstant in the chart**: on `Q = ℝ²` with `J = ncAnyWit` at
`q = 0`, there are data `N` with `N.D = J̃` and `u = 0` and a point of `O_q` with `a ≠ 0` and
`|a| < a₀`, at which both equations (4.18) of the nonlinear section hold in every coordinate;
`J` takes two different values inside the ball on which `J̃ = J`. -/
theorem saQN_witness_nonconst :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (N : NcNodeData NcJR2 A)
      (x : saNlOr N hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
        nodeWeights_spec.2.2 nodeWeights_spec.1 hG (saQRadJ ncAnyWit.acs (0 : NcJR2))),
      N.D = saQExt ncAnyWit.acs (0 : NcJR2) ∧ N.u = 0 ∧
      (((x.1 : saO N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).1 ≠ 0) ∧
      ‖((x.1 : saO N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).1‖ < glA0 hG ∧
      (∀ k, Van (Ioo 1 (glLength ((x.1 : saO N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).1 - 1))
        (valCLM (2 + 0) (Neck.δ_nonneg nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 0)
          (glHat nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 isCutoff_stdCutoff
              (glLength ((x.1 : saO N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
                nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG) :
                (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
                nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).1)
              (glTwist ((x.1 : saO N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
                nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG) :
                (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
                nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).1)
              (glNodeX A) (glNodeY A) 0 k
              (N.fN hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
                nodeWeights_spec.2.2 nodeWeights_spec.1 hG
                ((x.1 : saO N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
                nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG) :
                (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
                nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0)).1 -
            (1 / 2 : ℝ) • glDbar nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 0
              (qJMat ncAnyWit.acs (0 : NcJR2) (0 : NcJR2))
              (glGlueW nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 isCutoff_stdCutoff
                (glLength ((x.1 : saO N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
                  nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG) :
                  (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
                  nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).1)
                (glTwist ((x.1 : saO N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
                  nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG) :
                  (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
                  nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).1)
                (glNodeX A) (glNodeY A) 0) k
              ((x.1 : saO N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
                nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG) :
                (linFamDom (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le
                nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) 0).2.1))) ∧
      ∃ v : NcJR2, ‖v‖ < saQExtRad ncAnyWit.acs (0 : NcJR2) ∧
        ncAnyWit.acs.J v ≠ ncAnyWit.acs.J 0 ∧ N.D.acs.J v ≠ N.D.acs.J 0 := by
  obtain ⟨A, hsm, G, hA, hG, N, x, -, hND, hu, ha, -, hv⟩ := saQA_witness_nonconst
  have ha0 := (mem_saBU_of_mem_saO N.D.acs hsm G _ _ _ hA _ _ hG x.1.2).trans_le (saA2_le_a0 hG)
  exact ⟨A, hsm, G, hA, hG, N, x, hND, hu, ha, ha0, fun k =>
    saQN_glue N hsm G _ _ _ hA _ _ hG ncAnyWit.acs (0 : NcJR2) hND ha ha0 _ k, hv⟩

end GWMemoir
