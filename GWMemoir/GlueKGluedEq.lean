import GWMemoir.GlueKEstimateAntiLvl
import GWMemoir.GlueEquations
import GWMemoir.GlueKEstimateCut

/-!
# The glued equation on every level, cut off to the middle of the neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the first equation (4.18)
(p. 116), and the proof of Proposition 5.5 (pp. 152–160).

* `glKG_valEqF_glHat`, `glKG_valEqB_glGlueW`, `glKG_valEqB_glDbar`: `⊕̂_a`, `⊕_a` and
  `∂̄₀ ⊕_a` on level `m` agree with level `0` along the inclusions.
* `glKG_glue_eq`: for `R = φ(|a|) ≥ 4` and `x` on level `m`,
  `χ ∂̄₀ ⊕_a(x) = 2 χ ⊕̂_a((D + K_a) x)` with the cut-off `χ = glCutZ R`, which vanishes off
  `[2, R - 3]` (the first equation (4.18) holds on `(1, R - 1)`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (βa IsCutoff shH mulHL reflH glLength glTwist isCutoff_stdCutoff glCutZ mult_glCutZ)

section Transfer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {R ϑ : ℝ} {jx jy : Fin A.nn} {n : ℕ} {J₀ : E →L[ℝ] E}

lemma glKG_valEqF_glHat (k : Fin (Module.finrank ℝ E)) :
    ValEqF n (glHat δ h0 hmono hβ R ϑ jx jy n k) (glHat δ h0 hmono hβ R ϑ jx jy 0 k) :=
  ((valEq_mulHL _ _).compF ((valEq_shH _ _).compF (valEqF_glFibNeck _))).add
    ((valEq_mulHL _ _).compF (valEqF_neg ((valEq_reflH _ _).compF (valEqF_glFibNeck _))))

lemma glKG_valEqB_glGlueW (k : Fin (Module.finrank ℝ E)) :
    ValEqB n (glGlueW δ h0 hmono hβ R ϑ jx jy n k) (glGlueW δ h0 hmono hβ R ϑ jx jy 0 k) :=
  ((valEq_mulHL _ _).compB (valEqB_glWP k)).add ((valEq_mulHL _ _).compB (valEqB_glWN k))

lemma glKG_valEqB_glDbar (k : Fin (Module.finrank ℝ E)) :
    ValEqB n (glDbar δ h0 hmono n J₀ (glGlueW δ h0 hmono hβ R ϑ jx jy n) k)
      (glDbar δ h0 hmono 0 J₀ (glGlueW δ h0 hmono hβ R ϑ jx jy 0) k) :=
  ((valEq_dHL0 0).compB (glKG_valEqB_glGlueW k)).add
    (ValEqB.sum _ fun l => ((valEq_dHL0 1).compB (glKG_valEqB_glGlueW l)).smul _)

end Transfer

section Level

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **Memoir (4.18), first equation, on every level, cut off** (p. 116): for `x` on level `m`,
`χ ∂̄₀ ⊕_a(x) = 2 χ ⊕̂_a((D + K_a) x)` with `χ = glCutZ R`, `R = φ(|a|)`. -/
theorem glKG_glue_eq {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG) (m : ℕ) (x : SE m)
    (k : Fin (Module.finrank ℝ E)) :
    mulHL (glCutZ (glLength a)) (mult_glCutZ (glLength a) (2 + m))
        (glDbar δ h0 hmono m (J.J q) (glGlueW δ h0 hmono isCutoff_stdCutoff (glLength a)
          (glTwist a) (glNodeX A) (glNodeY A) m) k x.1) =
      (2 : ℝ) • mulHL (glCutZ (glLength a)) (mult_glCutZ (glLength a) (2 + m))
        (glHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) m k
          ((DD + (glueK J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0).toScOperator) m x).1) := by
  set P := DD + (glueK J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0).toScOperator
  set x0 := (SE).toBase m x
  set R := glLength a
  have hx0 : x0.1 = (blocks A δ h0 hmono).toBase m x.1 :=
    ScBanach.ofSubspaceScale_coe_toBase _ (isClosed_sectionSpace A δ h0 hmono) _ _
  have hP0 : (fibreBlocks A δ h0 hmono).toBase m (P m x).1 = (P 0 x0).1 := by
    rw [← ScBanach.ofSubspaceScale_coe_toBase _ (isClosed_fibreSpace J A δ h0 hmono) m (P m x)]
    exact congrArg Subtype.val (ScOperator.toBase_comm P m x)
  have hF : (filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 x0).1 =
      (P 0 x0).1 + (1 : ℝ) • glTheta δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a)
        (glNodeX A) (glNodeY A) 0 (P 0 x0).1 := filledOp_val J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 x0
  have hV := memoir_equation_4_18_glue J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 x0 k
  rw [hF, one_smul, glHat_add_theta (glNodeX_ne_glNodeY A)] at hV
  -- the level-`0` identity, cut off
  have h00 : mulHL (glCutZ R) (mult_glCutZ R (2 + 0))
        (glDbar δ h0 hmono 0 (J.J q) (glGlueW δ h0 hmono isCutoff_stdCutoff R
          (glTwist a) (glNodeX A) (glNodeY A) 0) k x0.1) =
      (2 : ℝ) • mulHL (glCutZ R) (mult_glCutZ R (2 + 0))
        (glHat δ h0 hmono isCutoff_stdCutoff R (glTwist a) (glNodeX A) (glNodeY A) 0 k
          (P 0 x0).1) := by
    have hZ := Neck.eq_zero_of_van_univ (Neck.van_mulHL hV (mult_glCutZ R (2 + 0))
      (J := univ) fun s _ hs => by
        simp only [mem_Ioo, not_and_or, not_lt] at hs
        rcases hs with hs | hs
        · exact Neck.glCutZ_lo (by linarith)
        · exact Neck.glCutZ_hi (by linarith))
    rw [map_sub, map_smul, sub_eq_zero] at hZ
    rw [hZ, smul_smul]
    norm_num
    rfl
  apply valCLM_injective
  have e1 := (valEq_mulHL (hd := Neck.δ_nonneg δ h0 hmono m) (he := Neck.δ_nonneg δ h0 hmono 0)
    (mult_glCutZ R (2 + m)) (mult_glCutZ R (2 + 0))) _ _
    (glKG_valEqB_glDbar (n := m) (J₀ := J.J q) (hβ := isCutoff_stdCutoff) (R := R)
      (ϑ := glTwist a) (jx := glNodeX A) (jy := glNodeY A) k x.1)
  have e2 := (valEq_mulHL (hd := Neck.δ_nonneg δ h0 hmono m) (he := Neck.δ_nonneg δ h0 hmono 0)
    (mult_glCutZ R (2 + m)) (mult_glCutZ R (2 + 0))) _ _
    (glKG_valEqF_glHat (n := m) (hβ := isCutoff_stdCutoff) (R := R)
      (ϑ := glTwist a) (jx := glNodeX A) (jy := glNodeY A) k (P m x).1)
  rw [map_smul, e1, e2, hP0, ← hx0, h00, map_smul]

end Level

end GWMemoir
