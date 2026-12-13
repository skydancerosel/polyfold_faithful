import GWMemoir.NTTreeKer
import GWMemoir.NTTreeOnto

/-!
# The Cauchy–Riemann operator along a constant map from a tree of spheres

The kernel computed in `NTTreeKer.lean` supplies the kernel input of the level analysis of
`NTTreeOnto.lean` on every tree whose neck charts are the standard ones.

* `SphTree.ntKerConst`: `NTKerConst` on every tree.
* `SphTree.ntOntoHyp'`: the hypotheses of the level analysis on a tree from the smooth sections
  in the blocks (`NTSmoothBlocksLv`) and the density of the smooth forms (`NTFormsDenseLv`).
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

/-- **The kernel of `D` on level `0` is the constants on every tree of spheres**, for an atlas
whose neck charts are `nodeChart`. -/
theorem SphTree.ntKerConst (hA : T.IsStdNeck A) : NTKerConst J T.chartsOnto G δ h0 hmono :=
  fun _ hv h0' => (T.ntLinOpN_eq_zero_iff J hA G hv).1 h0'

/-- **The hypotheses of the level analysis on a tree** with the kernel supplied by
`SphTree.ntKerConst`. -/
theorem SphTree.ntOntoHyp' (hA : T.IsStdNeck A)
    (hb : NTSmoothBlocksLv A δ h0 hmono)
    (hf : NTFormsDenseLv A δ h0 hmono J (NTTreeSmoothForm (J.J q) T))
    (hδ0 : 0 < δ 0) (hδ : ∀ n, δ n < 2 * Real.pi) :
    NTOntoHyp J T.chartsOnto G δ h0 hmono :=
  T.ntOntoHyp J (T.neckSmooth_of_isStdNeck hA) G δ h0 hmono (T.ntKerConst J G δ h0 hmono hA)
    hb hf hδ0 hδ

end GWMemoir
