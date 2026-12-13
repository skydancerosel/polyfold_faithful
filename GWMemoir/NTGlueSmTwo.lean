import GWMemoir.NTGlueSmKEst

/-!
# The node-pair gluing family on any nodal surface, specialized to two spheres

For two spheres joined at a node, the data `ntSmTwoNode` (the nodes `glNodeX A`, `glNodeY A`,
`twoSpheres_chartsOnto`, the far bound `glSigma hG`, `sectionsDense_twoSpheres`,
`formsDense_twoSpheres`) gives back the family of `GWMemoir.GlueProp423`, definitionally:

* `ntSmA0_two`, `ntSmGlueFam_two`, `ntSmGlueKBase_two`, `ntSmGlueThetaMap_two` (`rfl`);
* `ntSmGlueKScSmooth_two`, `ntSmGlueThetaScSmooth_two`, `ntSmGlueKEstimate_two`,
  `ntSmGlueCompactZero_two` (`Iff.rfl`);
* `ntSmGlobal_two`: the inputs on `D` of the whole surface hold (`crScN_isScFredholm`,
  `scIndex_crScN`, `crScN_isFredholm_lvl`, `linOpN_eq_zero_iff`).

So `ntSmGlueKScSmooth_std`, `ntSmGlueThetaScSmooth_std`, `ntSmGlueKEstimate_std` and
`ntSmGlueCompactZero_std` give `GlueKScSmooth`, `GlueThetaScSmooth`, `GlueKEstimate` and
`GlueCompactZero` (`ntSmTwo_glueKScSmooth`, …).

On a tree of spheres `T` with a node, `SphTree.ntSmGlueCompact` gives the compactness of the
family at every `|a₀| < a₀` for any node data `P` on the standard atlas.
-/

set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold

section Two

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

/-- **The node data of two spheres joined at a node.** -/
def ntSmTwoNode : NTSmNode J A δ h0 hmono where
  jx := glNodeX A
  jy := glNodeY A
  hxy := glNodeX_ne_glNodeY A
  hX := twoSpheres_chartsOnto
  hsm := hsm
  G := G
  hdS := sectionsDense_twoSpheres J hsm G δ h0 hmono hA hδ hδ0 hG
  hdF := formsDense_twoSpheres J hsm G δ h0 hmono hA hδ hδ0 hG
  σ := glSigma hG
  hσ := (glSigma_spec hG).1
  far := fun _ hy => mem_fibreSpace_of_isFar J hG (glSigma_spec hG) hy
  hδ0 := hδ0
  hδ := hδ

local notation "PP" => ntSmTwoNode J hsm G δ h0 hmono hA hδ hδ0 hG

theorem ntSmA0_two : ntSmA0 PP = glA0 hG := rfl

theorem ntSmGlueFam_two :
    ntSmGlueFam J δ h0 hmono PP = glueFam J hsm G δ h0 hmono hA hδ hδ0 hG := rfl

theorem ntSmGlueKBase_two :
    ntSmGlueKBase J δ h0 hmono PP = glueKBase J hsm G δ h0 hmono hA hδ hδ0 hG := rfl

theorem ntSmGlueThetaMap_two :
    ntSmGlueThetaMap J δ h0 hmono PP = glueThetaMap J hsm G δ h0 hmono hA hδ hδ0 hG := rfl

theorem ntSmGlueKScSmooth_two :
    NTSmGlueKScSmooth J δ h0 hmono PP ↔ GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG := Iff.rfl

theorem ntSmGlueThetaScSmooth_two :
    NTSmGlueThetaScSmooth J δ h0 hmono PP ↔ GlueThetaScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG :=
  Iff.rfl

theorem ntSmGlueKEstimate_two :
    NTSmGlueKEstimate J δ h0 hmono PP ↔ GlueKEstimate J hsm G δ h0 hmono hA hδ hδ0 hG := Iff.rfl

theorem ntSmGlueCompactZero_two :
    NTSmGlueCompactZero J δ h0 hmono PP ↔ GlueCompactZero J hsm G δ h0 hmono hA hδ hδ0 hG :=
  Iff.rfl

/-- **The inputs on `D` of the whole surface hold for two spheres joined at a node.** -/
theorem ntSmGlobal_two : NTSmGlobal J δ h0 hmono PP where
  fred := crScN_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG
  index := scIndex_crScN J hsm G δ h0 hmono hA hδ hδ0 hG
  onto n := (crScN_isFredholm_lvl J hsm G δ h0 hmono hA hδ hδ0 hG n).2.1
  ker v hv h0' := by
    obtain ⟨e, he⟩ := (linOpN_eq_zero_iff J hsm G δ h0 hmono hv).1 h0'
    exact ⟨e, he.symm⟩

theorem ntSmTwo_glueKScSmooth : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG :=
  ntSmGlueKScSmooth_std J δ h0 hmono PP

theorem ntSmTwo_glueThetaScSmooth : GlueThetaScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG :=
  ntSmGlueThetaScSmooth_std J δ h0 hmono PP

theorem ntSmTwo_glueKEstimate : GlueKEstimate J hsm G δ h0 hmono hA hδ hδ0 hG :=
  ntSmGlueKEstimate_std J δ h0 hmono PP (ntSmGlobal_two J hsm G δ h0 hmono hA hδ hδ0 hG)

theorem ntSmTwo_glueCompactZero : GlueCompactZero J hsm G δ h0 hmono hA hδ hδ0 hG :=
  ntSmGlueCompactZero_std J δ h0 hmono PP (ntSmGlobal_two J hsm G δ h0 hmono hA hδ hδ0 hG)

end Two

section Tree

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m : ℕ} (T : SphTree m) {q : Q}
  {A : SectionAtlas (E := E) T.X (fun _ => q)} (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Compactness of the node-pair gluing family on a tree of spheres** with a node, at every
`|a₀| < a₀`, for an atlas with the standard neck charts and disjoint caps. -/
theorem SphTree.ntSmGlueCompact (P : NTSmNode J A δ h0 hmono) (hA : T.IsStdNeck A)
    (hGc : NTGlueCharts A) (hk : 0 < T.k) :
    LinFamCompact (ntSmGlueFam J δ h0 hmono P) (ntSmA0 P) :=
  ntSmGlueCompact_std J δ h0 hmono P (T.ntSmGlobal J δ h0 hmono P hA hGc hk)

end Tree

end GWMemoir
