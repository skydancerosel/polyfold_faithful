import GWMemoir.S2IdxRed

/-!
# `D_Z` on representatives

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101) and
Proposition 4.23 (1) (p. 118) at `u = id` on `sphere3`, `J = jStd`.  For a continuous section
`η` of `TS²` represented by `v`, with `ξ = Ψ η` (a section of `ker P₂ ⊂ S² × ℂ²`), the real
Cauchy–Riemann operator `D_Z = Ψ⁻¹ (1 − P₂)(∂̄ + Z) Ψ` of `GWMemoir.s2CR` maps `v` to the
representative of

  `Ψ⁻¹ (½ (dξ + i dξ j) + Z ξ)`

(**`s2CR_isFormRep`**; the projection `1 − P₂` drops out since `Ψ⁻¹ P₂ = 0`).  This removes the
hypothesis of `GWMemoir.s2CR_rep`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {Z : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z) (hZa : IsAntiZ (jC2.J 0) Z)

/-- The form `½ (dξ + i dξ j) + Z ξ` of a section `ξ` of `S² × ℂ²`. -/
def s2CRForm (Z : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2) (ξ : Section C2 sphere3) : Form C2 sphere3 :=
  projF J0C (dForm ξ) + zerForm Z ξ

/-- `ζ ↦ P₂ ∘ ζ` on forms. -/
def s2PF (ζ : Form C2 sphere3) : Form C2 sphere3 := fun y => (projK 2 y).comp (ζ y)

/-- **`D_Z` on representatives**: for `η` continuous, represented by `v`, `D_Z v` represents
`Ψ⁻¹ (½ (dξ + i dξ j) + Z ξ)`, `ξ = Ψ η`. -/
theorem s2CR_isFormRep {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    {v : (s2SecSc hA δ h0 hmono) 0} (hr : IsRep η v.1) :
    IsFormRep (fun y => (s2PsiInv y).comp (s2CRForm Z (fun y => s2Psi y (η y)) y))
      (s2CR hA G δ h0 hmono hZ hZa 0 v).1 := by
  set ξ : Section C2 sphere3 := fun y => s2Psi y (η y)
  set x := s2SecIso hA δ h0 hmono 0 v
  have hr' : IsRep (A := s2AtlasC A) ξ x.1.1 := s2SecIso_isRep hA δ h0 hmono hr
  have hc' := s2_isCont_T hc
  have hP := (isHoloProj_projK 2).smooth
  have h1 : IsFormRep (projF J0C (dForm ξ))
      (crSc jC2 (s2GlueC G) δ h0 hmono 0 x.1).1 := by
    rw [crSc_zero, crBase_apply]
    exact isFormRep_linOp rfl sphere3_chartsOnto (fun _ => rfl) (s2GlueC G) hc' hr' J0C
  have h2 : IsFormRep (zerForm Z ξ)
      ((zerSc jC2 (s2AtlasC A) δ h0 hmono hZ hZa).toScOperator 0 x.1).1 := by
    rw [zerSc_zero_val]
    exact isFormRep_zerOp (s2AtlasC A) δ h0 hmono hZ hr'
  have h1' := h1.sub (ncGen_isFormRep_mulF δ h0 hmono hP h1)
  have h2' := h2.sub (ncGen_isFormRep_mulF δ h0 hmono hP h2)
  have h3 := h1'.add h2'
  have hv : ((okOp 2 (s2AtlasC A) (s2GlueC G) δ h0 hmono +
      (iokPert jC2 (s2AtlasC A) δ h0 hmono (isHoloProj_projK 2) hZ hZa).toScOperator) 0 x).1.1 =
      ((crSc jC2 (s2GlueC G) δ h0 hmono 0 x.1).1 -
        ncGen_mulF δ h0 hmono hP 0 (crSc jC2 (s2GlueC G) δ h0 hmono 0 x.1).1) +
      (((zerSc jC2 (s2AtlasC A) δ h0 hmono hZ hZa).toScOperator 0 x.1).1 -
        ncGen_mulF δ h0 hmono hP 0
          ((zerSc jC2 (s2AtlasC A) δ h0 hmono hZ hZa).toScOperator 0 x.1).1) := by
    change ((okOp 2 (s2AtlasC A) (s2GlueC G) δ h0 hmono 0 x).1 +
      ((iokPert jC2 (s2AtlasC A) δ h0 hmono (isHoloProj_projK 2) hZ hZa).toScOperator 0
        x).1).1 = _
    have a1 := congrArg Subtype.val
      (iokOp_val jC2 (s2AtlasC A) (s2GlueC G) δ h0 hmono (isHoloProj_projK 2) 0 x)
    have a2 := congrArg Subtype.val (iokPert_zero_val _ _ _ _ _ _ hZ hZa x)
    exact congrArg₂ (· + ·) a1 a2
  rw [← hv] at h3
  convert (s2CR_rep hA G δ h0 hmono hZ hZa hr).2 _ h3 using 1
  funext y
  refine ContinuousLinearMap.ext fun w => ?_
  change s2PsiInv y ((projF J0C (dForm ξ) y + zerForm Z ξ y) w) =
    s2PsiInv y (((projF J0C (dForm ξ) y - (projK 2 y).comp (projF J0C (dForm ξ) y)) +
      (zerForm Z ξ y - (projK 2 y).comp (zerForm Z ξ y))) w)
  have hP0 : ∀ c : C2, s2PsiInv y (projK 2 y c) = 0 := fun c => s2PsiInv_P2 y c
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.sub_apply, map_add,
    map_sub, hP0, sub_zero]

end GWMemoir
