import GWMemoir.NTTreeSB
import GWMemoir.NTTreeFD
import GWMemoir.NTTreeKer2

/-!
# The Cauchy–Riemann operator along a constant map from a tree of spheres

On every tree of spheres with an atlas whose neck charts are `nodeChart` and whose caps are
pairwise disjoint (`NTGlueCharts`), and for weights `0 < δ₀ < δ₁ < ⋯ < 2π`, the Cauchy–Riemann
operator `D` along a constant map satisfies the hypotheses of the level analysis
(`SphTree.ntOntoHypStd`); hence `D` is onto on every level, regular, the smooth points are dense
in the sections and in the fibre, and `D` is sc-Fredholm of index `dim E` when the tree has a
node (`SphTree.ntLevelsStd`).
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

/-- **The hypotheses of the level analysis hold on every tree of spheres** with the standard
neck charts and disjoint caps, for weights `0 < δ₀`, `δ_m < 2π`. -/
theorem SphTree.ntOntoHypStd (hA : T.IsStdNeck A) (hGc : NTGlueCharts A)
    (hδ0 : 0 < δ 0) (hδ : ∀ n, δ n < 2 * Real.pi) :
    NTOntoHyp J T.chartsOnto G δ h0 hmono :=
  T.ntOntoHypFD J δ h0 hmono hA hGc G (T.ntSmoothBlocksLv (δ := δ) (h0 := h0) (hmono := hmono) hA hδ)
    hδ0 hδ

/-- **The Cauchy–Riemann operator along a constant map from a tree of spheres**: onto on every
level, the smooth points dense in the sections and in the fibre, and sc-Fredholm of index
`dim E` when the tree has a node. -/
theorem SphTree.ntLevelsStd (hA : T.IsStdNeck A) (hGc : NTGlueCharts A)
    (hδ0 : 0 < δ 0) (hδ : ∀ n, δ n < 2 * Real.pi) :
    (∀ n, Surjective (ntCrLv J T.chartsOnto (T.neckSmooth_of_isStdNeck hA) G δ h0 hmono n)) ∧
    ∃ (hdS : SectionsDense A δ h0 hmono) (hdF : FormsDense J A δ h0 hmono), 0 < T.k →
      IsScFredholm (ntCrSc J T.chartsOnto (T.neckSmooth_of_isStdNeck hA) G δ h0 hmono hdS hdF) ∧
        scIndex (ntCrSc J T.chartsOnto (T.neckSmooth_of_isStdNeck hA) G δ h0 hmono hdS hdF) =
          Module.finrank ℝ E := by
  have H := T.ntOntoHypStd J G δ h0 hmono hA hGc hδ0 hδ
  have L := T.ntLevels J (T.neckSmooth_of_isStdNeck hA) G δ h0 hmono H
  obtain ⟨hdS, hdF⟩ := T.ntSectionsDense_formsDense J hA G (δ := δ) (h0 := h0) (hmono := hmono)
    L.1 H.dense
  exact ⟨L.1, hdS, hdF, L.2.2 hdS hdF⟩

end GWMemoir
