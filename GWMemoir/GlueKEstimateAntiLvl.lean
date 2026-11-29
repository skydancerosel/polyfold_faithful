import GWMemoir.GlueKEstimateAntiW
import GWMemoir.GlueCompactZero

/-!
# The anti-glued part on every level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.14, 4.15
(pp. 107–108), the second equation (4.18) (p. 116), and the proof of Proposition 5.5
(pp. 152–160).

* `valEqF_glAnti`, `valEqB_glDbarAnti`: `⊖̂_a` and `∂̄₀ ⊖_a` on level `m` agree with level `0`
  along the inclusions.
* `glKE_antiGlue_lvl`: for `R = φ(|a|) ≥ 4` and `x` on level `m`,
  `2 ⊖̂_a((D + K_a) x) = ∂̄₀ ⊖_a(x)` on the whole cylinder (the second equation (4.18), carried
  to level `m` through level `0`).
* `glKE_anti_bound`: **the anti-glued part is `O(e^{-δ_m R/2})`**: on level `m` there is `C`,
  independent of `a`, with
  `|c'| + ‖⊖_a(x)(· + R/2) - (1 - 2β)c'‖_{3+m,δ_m} ≤ C e^{-δ_m R/2} ‖(D + K_a) x‖`
  for `R ≥ 4`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (βa IsCutoff shH mulHL reflH glLength glTwist isCutoff_stdCutoff)

section Transfer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {R ϑ : ℝ} {jx jy : Fin A.nn} {n : ℕ} {J₀ : E →L[ℝ] E}

lemma valEq_dHL0 (d : Fin 2) : ValEq (dHL δ h0 hmono n d) (dHL δ h0 hmono 0 d) :=
  fun w w' h => (val_dHL δ h0 hmono n d w w' h).trans (val_dHL δ h0 hmono 0 d w' w' rfl).symm

lemma valEqF_glAnti (k : Fin (Module.finrank ℝ E)) :
    ValEqF n (glAnti δ h0 hmono hβ R ϑ jx jy n k) (glAnti δ h0 hmono hβ R ϑ jx jy 0 k) :=
  ((valEq_mulHL _ _).compF ((valEq_shH _ _).compF (valEqF_glFibNeck _))).add
    ((valEq_mulHL _ _).compF (valEqF_neg ((valEq_reflH _ _).compF (valEqF_glFibNeck _))))

lemma valEqB_glAntiW (k : Fin (Module.finrank ℝ E)) :
    ValEqB n (glAntiW δ h0 hmono hβ R ϑ jx jy n k) (glAntiW δ h0 hmono hβ R ϑ jx jy 0 k) :=
  ((valEq_mulHL _ _).compB (valEqB_glWP k)).add ((valEq_mulHL _ _).compB (valEqB_glWN k))

lemma valEqB_glDbarAnti (k : Fin (Module.finrank ℝ E)) :
    ValEqB n (glDbarAnti δ h0 hmono hβ R ϑ jx jy n J₀ k)
      (glDbarAnti δ h0 hmono hβ R ϑ jx jy 0 J₀ k) :=
  (((valEq_dHL0 0).compB (valEqB_glAntiW k)).add
    (ValEqB.sum _ fun l => ((valEq_dHL0 1).compB (valEqB_glAntiW l)).smul _)).sub
    ((valEqB_smulRight (glC_toBase k) (val_toH_eq _)).smul _)

end Transfer

section Level

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **Memoir (4.18), second equation, on every level** (p. 116): for `R = φ(|a|) ≥ 4` and `x`
on level `m`, `2 ⊖̂_a((D + K_a) x) = ∂̄₀ ⊖_a(x)` on the whole cylinder. -/
theorem glKE_antiGlue_lvl {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG) (hR : 4 ≤ glLength a)
    (m : ℕ) (x : SE m) (k : Fin (Module.finrank ℝ E)) :
    (2 : ℝ) • glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A)
        (glNodeY A) m k ((DD + (glueK J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0).toScOperator) m x).1 =
      glDbarAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A)
        m (J.J q) k x.1 := by
  set P := DD + (glueK J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0).toScOperator
  set x0 := (SE).toBase m x
  have hx0 : x0.1 = (blocks A δ h0 hmono).toBase m x.1 :=
    ScBanach.ofSubspaceScale_coe_toBase _ (isClosed_sectionSpace A δ h0 hmono) _ _
  have hP0 : (fibreBlocks A δ h0 hmono).toBase m (P m x).1 = (P 0 x0).1 := by
    rw [← ScBanach.ofSubspaceScale_coe_toBase _ (isClosed_fibreSpace J A δ h0 hmono) m (P m x)]
    exact congrArg Subtype.val (ScOperator.toBase_comm P m x)
  have hF : (filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 x0).1 =
      (P 0 x0).1 + (1 : ℝ) • glTheta δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a)
        (glNodeX A) (glNodeY A) 0 (P 0 x0).1 := filledOp_val J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 x0
  have h00 := glKE_antiGlue_univ J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 hR x0 k
  rw [hF, one_smul, glAnti_add_theta (glNodeX_ne_glNodeY A)] at h00
  apply valCLM_injective
  rw [map_smul, valEqF_glAnti k (P m x).1, hP0, valEqB_glDbarAnti k x.1, ← hx0, ← map_smul, h00]

/-- **The anti-glued part is `O(e^{-δ_m R/2})`** (Memoir Propositions 4.14, 4.15 and (4.18),
pp. 107–116): on level `m` there is `C`, independent of `a`, with
`‖(c', ⊖_a(x)(· + R/2) - (1 - 2β)c')‖ ≤ C e^{-δ_m R/2} ‖(D + K_a) x‖` for `R = φ(|a|) ≥ 4`. -/
theorem glKE_anti_bound (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℂ) (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG),
    4 ≤ glLength a → ∀ x : SE m,
      ‖glKEAntiX δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) m
          x.1‖ ≤
        C * Real.exp (-(δ m * glLength a / 2)) *
          ‖(DD + (glueK J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0).toScOperator) m x‖ := by
  have hJ : IsCxMat (Jm (J.J q)) := by
    have := isCxMat_Jc (J.sq q) (b := 1) (by norm_num)
    simp only [one_mul] at this
    exact this
  obtain ⟨C1, hC1, hest⟩ := glKE_anti_centre (A := A) δ h0 hmono isCutoff_stdCutoff m (J.J q) hJ
    (lt_of_lt_of_le hδ0 (hmono.monotone (Nat.zero_le m))) (hδ m)
  obtain ⟨C2, hC2, hW⟩ := glKE_glAnti_shift δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) m
  refine ⟨C1 * (2 * C2), by positivity, fun a ha ha0 hR x => ?_⟩
  set P := DD + (glueK J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0).toScOperator
  have h1 := hest (glLength a) (glTwist a) (glNodeX A) (glNodeY A) x.1
  have e : (fun k => shH (-(glLength a / 2)) 0 (glDbarAnti δ h0 hmono isCutoff_stdCutoff
      (glLength a) (glTwist a) (glNodeX A) (glNodeY A) m (J.J q) k x.1)) =
      fun k => (2 : ℝ) • shH (-(glLength a / 2)) 0 (glAnti δ h0 hmono isCutoff_stdCutoff
        (glLength a) (glTwist a) (glNodeX A) (glNodeY A) m k (P m x).1) := by
    funext k
    rw [← glKE_antiGlue_lvl J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 hR m x k, map_smul]
  rw [e] at h1
  have hE := (Real.exp_pos (-(δ m * glLength a / 2))).le
  have h2 : ‖fun k => (2 : ℝ) • shH (-(glLength a / 2)) 0 (glAnti δ h0 hmono isCutoff_stdCutoff
      (glLength a) (glTwist a) (glNodeX A) (glNodeY A) m k (P m x).1)‖ ≤
        2 * C2 * Real.exp (-(δ m * glLength a / 2)) * ‖P m x‖ := by
    refine pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun k => ?_
    rw [norm_smul, Real.norm_two]
    have := hW (glLength a) (by linarith) (glTwist a) k (P m x).1
    have hn : ‖(P m x).1‖ = ‖P m x‖ := rfl
    rw [hn] at this
    nlinarith
  calc _ ≤ C1 * _ := h1
    _ ≤ C1 * (2 * C2 * Real.exp (-(δ m * glLength a / 2)) * ‖P m x‖) := by gcongr
    _ = C1 * (2 * C2) * Real.exp (-(δ m * glLength a / 2)) * ‖P m x‖ := by ring

end Level

end GWMemoir
