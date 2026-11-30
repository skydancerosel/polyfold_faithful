import GWMemoir.GwIsoFormCmpThm
import GWMemoir.GwIsoFormDense
import GWMemoir.GwIsoQOutRep

/-!
# Every vector of the fibre is represented by a form built from continuous block readings

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (the fibre of `W`,
pp. 6–7), §2.4 (p. 51) and §3.1 (the fibre `H^{2,δ₀}(S, Λ^{0,1} ⊗ u*TQ)` of p. 66), at the
self-node of `sphereNode` along `u ≡ 0` into `Q = E`, on an atlas with stereographic neck charts
(`gwIso2_IsStd`) and `gwIsoKI_Far`.

* `gwIsoCmpA_reset ξ`: the form `ξ` set to `0` at `±e₂`.  It has the same representatives as
  `ξ` (`gwIsoCmpA_isFormRep_reset`: the discs and the polar coordinates avoid the nodal points)
  and the same reading on `∂_s` (`gwIsoCmpA_read_reset`).
* **`gwIsoCmpA_exists_forms`**: every vector `v` of the fibre `X₀` is represented by a form of
  `gwIsoCmp_forms` (anti-linear off `±e₂`, `0` at `±e₂`).
* `gwIsoCmpA_phi v`, `gwIsoCmpA_gam v`: the continuous, `1`-periodic representatives
  (`gwIsoQ_repH`) of the disc and neck blocks of `v`.
* `gwIsoCmpA_glue F v`: the form `½ (G + J(0) G j)` (`projF`), `G = ∑ ρ_i ξs_i + ∑ χ_j ξN_j`
  the glued form (`glueForm`) of the test forms of the disc readings (`testForm`) and the neck
  forms of the neck readings (`gwIsoFD_neckForm`), set to `0` at `±e₂`.
* **`gwIsoCmpA_isFormRep_glue`**: for `v` in the fibre, `gwIsoCmpA_glue F v` represents `v`.
  The operator `Φ` of `GWMemoir.GwIsoFormDenseCoef` represents the anti-linear part of the glued
  form (`gwIsoFD_isFormRep_phi`) and is the identity on the fibre
  (`gwIsoFD_phi_eq_self_fibre`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Setting a form to `0` at the nodal points -/

section Reset

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)

/-- The form `ξ` set to `0` at `±e₂`. -/
def gwIsoCmpA_reset (ξ : Form E sphereNode) : Form E sphereNode := fun y : S2 =>
  if gwIsoCmp_nd y then 0 else ξ y

lemma gwIsoCmpA_reset_of {ξ : Form E sphereNode} {y : S2} (hy : ¬ gwIsoCmp_nd y) :
    gwIsoCmpA_reset ξ y = ξ y := if_neg hy

/-- A form anti-linear off the nodal points, set to `0` at them, lies in `gwIsoCmp_forms`. -/
lemma gwIsoCmpA_reset_mem {ξ : Form E sphereNode}
    (h : IsAntiOff J sphereNode (fun _ => (0 : E)) ξ) : gwIsoCmpA_reset ξ ∈ gwIsoCmp_forms J := by
  refine ⟨fun x hx => ?_, if_pos (Or.inl rfl), if_pos (Or.inr rfl)⟩
  rw [gwIsoCmpA_reset_of (gwIsoCmp_offNode hx)]
  exact h x hx

/-- The reading on `∂_s` does not see the values at `±e₂`. -/
lemma gwIsoCmpA_read_reset (ξ : Form E sphereNode) :
    gwIsoCmp_read (gwIsoCmpA_reset ξ) = gwIsoCmp_read ξ := by
  funext y
  by_cases hy : gwIsoCmp_nd y
  · simp [gwIsoCmp_read, hy]
  · rw [gwIsoCmp_read_of hy, gwIsoCmp_read_of hy, gwIsoCmpA_reset_of hy]

variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **Setting a form to `0` at `±e₂` keeps its representatives**: the discs avoid the nodal
points (`disc_avoid`) and so do the polar coordinates (`gwIsoFD_polar_offNode`). -/
lemma gwIsoCmpA_isFormRep_reset (hF : gwIsoKI_Far A) {ξ : Form E sphereNode}
    {v : (fibreBlocks A δ h0 hmono) 0} (hr : IsFormRep ξ v) :
    IsFormRep (gwIsoCmpA_reset ξ) v := by
  refine isFormRep_congr (fun i d k p => ?_) (fun j k x => ?_) hr
  · by_cases hp : discCut p = 0
    · simp [formDiscRep, hp]
    have hoff := gwIsoCmp_offNode (A.disc_avoid i p (discD_of_discCut_ne hp))
    simp only [formDiscRep, formAt, gwIsoCmpA_reset_of hoff]
  · have hoff := gwIsoCmp_offNode (gwIsoFD_polar_offNode hF j x)
    simp only [formNeckRep, NodalSurface.formInPolar, gwIsoCmpA_reset_of hoff]

/-- **A representing form vanishing at the nodal points**: every vector of the fibre `X₀` is
represented by a form anti-linear off `±e₂` and `0` at `±e₂` (`gwIsoCmp_forms`). -/
theorem gwIsoCmpA_exists_forms (hF : gwIsoKI_Far A) {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ fibreSpace J A δ h0 hmono) : ∃ ξ ∈ gwIsoCmp_forms J, IsFormRep ξ v := by
  rw [fibreSpace_eq_formsSub] at hv
  obtain ⟨ξ, ha, hr⟩ := hv
  exact ⟨_, gwIsoCmpA_reset_mem J ha, gwIsoCmpA_isFormRep_reset hF hr⟩

end Reset

/-! ## 2. The form glued from continuous readings of the blocks -/

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The continuous, `1`-periodic representatives of the disc blocks of `v`. -/
def gwIsoCmpA_phi (v : (fibreBlocks A δ h0 hmono) 0) : Ix A → ℝ × ℝ → ℝ :=
  fun o => gwIsoQ_repH (v.1 o)

/-- The continuous, `1`-periodic representatives of the neck blocks of `v`. -/
def gwIsoCmpA_gam (v : (fibreBlocks A δ h0 hmono) 0) :
    Fin A.nn × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ :=
  fun jk => gwIsoQ_repH (v.2 jk)

lemma gwIsoCmpA_gam_per (v : (fibreBlocks A δ h0 hmono) 0)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) (s t : ℝ) :
    gwIsoCmpA_gam v jk (s, t + 1) = gwIsoCmpA_gam v jk (s, t) :=
  gwIsoQ_repH_per _ s t

variable (hC : gwIsoKD_Charts A)

include hC in
/-- **The blocks of `v` read the test forms of their continuous representatives** in the discs
and the neck forms of their periodic representatives on the necks. -/
theorem gwIsoCmpA_isGlueRep (v : (fibreBlocks A δ h0 hmono) 0) :
    IsGlueRep J v (testForm A (gwIsoCmpA_phi v))
      (gwIsoFD_neckForm A (J.J 0) (gwIsoCmpA_gam v)) := by
  have hT : ChartsOnto sphereNode := S2_target
  refine ⟨fun i d k => ⟨gwIsoCmpA_phi v (i, d, k), gwIsoQ_repH_ae _,
      fun p hp => (formDiscRep_testForm hT (fun _ => rfl) A (gwIsoCmpA_phi v) i d k hp).symm⟩,
    fun j k => ⟨gwIsoCmpA_gam v (j, k), gwIsoQ_repH_ae _, fun x hx => ?_⟩,
    fun j x _ => neckFormN_mem J (A.isHol j) _ _⟩
  have hFp : ∀ s t, neckVal E (A.s0 j) (fun k => gwIsoCmpA_gam v (j, k)) (s, t + 1) =
      neckVal E (A.s0 j) (fun k => gwIsoCmpA_gam v (j, k)) (s, t) :=
    neckVal_periodic _ fun k => gwIsoCmpA_gam_per v (j, k)
  symm
  simp only [formNeckRep, gwIsoFD_neckForm]
  rw [formInPolar_neckFormN (A.isHol j) (hC.target j) (hC.smooth_symm j),
    cmulL_neckCoef (acs_sq J 0) hFp x]
  change Real.smoothTransition (x.1 - A.s0 j) *
      crd k (neckVal E (A.s0 j) (fun k => gwIsoCmpA_gam v (j, k)) x) = gwIsoCmpA_gam v (j, k) x
  rw [crd_neckVal, ← mul_assoc, smoothTransition_mul_neckWt hx, one_mul]

variable (F : FormGlueN A)

/-- The glued form `½ (G + J(0) G j)`, `G = ∑ ρ_i ξs_i + ∑ χ_j ξN_j`, of the continuous
readings of the blocks of `v`, set to `0` at `±e₂`. -/
def gwIsoCmpA_glue (v : (fibreBlocks A δ h0 hmono) 0) : Form E sphereNode :=
  gwIsoCmpA_reset (projF (J.J 0) (glueForm F (testForm A (gwIsoCmpA_phi v))
    (gwIsoFD_neckForm A (J.J 0) (gwIsoCmpA_gam v))))

lemma gwIsoCmpA_glue_mem (v : (fibreBlocks A δ h0 hmono) 0) :
    gwIsoCmpA_glue J F v ∈ gwIsoCmp_forms J :=
  gwIsoCmpA_reset_mem J fun y _ => projF_mem J 0 _ y

include hC in
/-- **The glued form represents the vector**: every vector `v` of the fibre is represented
by the glued form of the continuous readings of its blocks. -/
theorem gwIsoCmpA_isFormRep_glue (hF : gwIsoKI_Far A) {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ fibreSpace J A δ h0 hmono) : IsFormRep (gwIsoCmpA_glue J F v) v := by
  have hT : ChartsOnto sphereNode := S2_target
  have h := gwIsoFD_isFormRep_phi hT hC F J (gwIsoCmpA_isGlueRep J hC v)
  rw [gwIsoFD_phi_eq_self_fibre hT hC F J (gwIsoFD_polar_offNode hF) hv] at h
  exact gwIsoCmpA_isFormRep_reset hF h

end Glue

end GWMemoir
