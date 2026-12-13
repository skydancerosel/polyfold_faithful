import GWMemoir.NTGlueSmTwo
import GWMemoir.NTGlueFar2

/-!
# The gluing data at a node of a tree of spheres

On a tree of spheres with an atlas whose neck charts are `nodeChart` and whose caps are pairwise
disjoint, and for weights `0 < δ₀ < δ₁ < ⋯ < 2π`, the data `NTSmNode` of the gluing at the two
necks of a node exist (`SphTree.ntSmNodeAt`): the far bound comes from `ntExists_farBound`, the
densities from `SphTree.ntLevelsStd`. Hence the gluing family at every node is sc-smooth in the
parameter and compact (`SphTree.ntSmNodeAt_props`).
-/

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m : ℕ} (T : SphTree m) {q : Q}
  {A : SectionAtlas (E := E) T.X (fun _ => q)} (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The gluing data at the node `j` of a tree of spheres.** -/
def SphTree.ntSmNodeAt (hA : T.IsStdNeck A) (hGc : NTGlueCharts A)
    (hδ0 : 0 < δ 0) (hδ : ∀ n, δ n < 2 * Real.pi) (j : Fin T.k) : NTSmNode J A δ h0 hmono where
  jx := ntNodeX A j
  jy := ntNodeY A j
  hxy := ntNodeX_ne_ntNodeY A j
  hX := T.chartsOnto
  hsm := T.neckSmooth_of_isStdNeck hA
  G := G
  hdS := (T.ntLevelsStd J G δ h0 hmono hA hGc hδ0 hδ).2.fst
  hdF := (T.ntLevelsStd J G δ h0 hmono hA hGc hδ0 hδ).2.snd.fst
  σ := ntFarSigma T.chartsOnto hGc
  hσ := (ntFarSigma_spec T.chartsOnto hGc).1
  far := fun _ hy =>
    ntMem_fibreSpace_of_isFar J T.chartsOnto hGc (ntFarSigma_spec T.chartsOnto hGc) hy
  hδ0 := hδ0
  hδ := hδ

/-- **The gluing family at every node of a tree of spheres** with a node is sc-smooth in the
parameter (the terms `K_a` and `1 - π̂_a`) and compact at every `|a₀| < a₀`. -/
theorem SphTree.ntSmNodeAt_props (hA : T.IsStdNeck A) (hGc : NTGlueCharts A)
    (hδ0 : 0 < δ 0) (hδ : ∀ n, δ n < 2 * Real.pi) (hk : 0 < T.k) (j : Fin T.k) :
    NTSmGlueKScSmooth J δ h0 hmono (T.ntSmNodeAt J G δ h0 hmono hA hGc hδ0 hδ j) ∧
    NTSmGlueThetaScSmooth J δ h0 hmono (T.ntSmNodeAt J G δ h0 hmono hA hGc hδ0 hδ j) ∧
    LinFamCompact (ntSmGlueFam J δ h0 hmono (T.ntSmNodeAt J G δ h0 hmono hA hGc hδ0 hδ j))
      (ntSmA0 (T.ntSmNodeAt J G δ h0 hmono hA hGc hδ0 hδ j)) :=
  ⟨ntSmGlueKScSmooth_std J δ h0 hmono _, ntSmGlueThetaScSmooth_std J δ h0 hmono _,
    T.ntSmGlueCompact J δ h0 hmono _ hA hGc hk⟩

end GWMemoir
