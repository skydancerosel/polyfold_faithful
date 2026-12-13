import GWMemoir.NTNodeMod2
import GWMemoir.NTGlueNode
import GWMemoir.NTTreeKer2
import GWMemoir.NTChartEx

/-!
# The node model at every node of every tree of spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.11, 4.23
(bullets (1)–(3), with (3) at `a₀ = 0` from Proposition 5.5) and the filled section (4.4)–(4.6),
(4.18), at the constant map, genus `0`, on a tree of spheres.

* `ntSmFilledOp_isScFredholm_of`, `ntSmGlueFam_isScFredholm`: with the inputs `NTSmGlobal` on
  `D`, every member of the node-pair family `ntSmGlueFam` is sc-Fredholm of index `dim E`.
* **`ntNodeModelOfSm P hg hL`**: the node model `NTNodeModel` at the node pair of any data
  `P : NTSmNode`, from `NTSmGlobal` and `NTHoloConst` (field by field as `ntNodeModelTwo`:
  `ntSmIsScSmooth_fGlue`, `ntSmGlueCompact_std`, `ntSmFilledOp_val`, `ntCrLv_zero_ker`).
* **`SphTree.ntNodeModelAt`**: the node model at the node `j` of every tree of spheres, for every
  atlas with the standard neck charts and `NTGlueCharts`, gluing data `G` and weights
  `0 < δ₀ < δ₁ < ⋯ < 2π` (any `J`, `q`), from `SphTree.ntSmNodeAt`, `SphTree.ntSmGlobal` and
  `SphTree.ntHoloConst`.
* **`ntNodeModelTrees_holds : NTNodeModelTrees`**; `ntNodeModel_chart_sphTree2`,
  `ntNodeModel_chart_chain3`: chart data on `sphTree2` and `chain3` carrying the node model at
  every node; `ntNodeModel_exists_chain3`: the same on `chain3` for any `J`, `q` and weights.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The node model from the data at a node pair -/

section Sm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)

/-- **The filled operator at a node pair is sc-Fredholm of index `dim E`**, given the inputs on
`D`: an sc⁺-perturbation of `D`, then an sc-isomorphism. -/
theorem ntSmFilledOp_isScFredholm_of (hg : NTSmGlobal J δ h0 hmono P) {a : ℂ} (ha : a ≠ 0)
    (ha0 : ‖a‖ < ntSmA0 P) :
    IsScFredholm (ntSmFilledOp J δ h0 hmono P ha ha0) ∧
      scIndex (ntSmFilledOp J δ h0 hmono P ha ha0) = Module.finrank ℝ E := by
  have h1 := proposition_1_1_11_preprint hg.fred (ntSmGlueK J δ h0 hmono P ha ha0)
  have h2 := proposition_1_1_11_index hg.fred (ntSmGlueK J δ h0 hmono P ha ha0)
  obtain ⟨h3, h4⟩ := isScFredholm_scIso_comp h1 (ntSmHatScale J δ h0 hmono P ha ha0)
  exact ⟨h3, by rw [ntSmFilledOp, h4, h2, hg.index]⟩

/-- **Every member of the node-pair family is sc-Fredholm of index `dim E`**, given the inputs
on `D`. -/
theorem ntSmGlueFam_isScFredholm (hg : NTSmGlobal J δ h0 hmono P) (a : ℂ) :
    IsScFredholm (ntSmGlueFam J δ h0 hmono P a) ∧
      scIndex (ntSmGlueFam J δ h0 hmono P a) = Module.finrank ℝ E := by
  by_cases h : ntSmSmall P a
  · rw [ntSmGlueFam_of J δ h0 hmono P h]
    exact ntSmFilledOp_isScFredholm_of J δ h0 hmono P hg h.1 h.2
  · rw [ntSmGlueFam_of_not J δ h0 hmono P h]
    exact ⟨hg.fred, hg.index⟩

/-- **The node model at the node pair of `P`**, given the inputs on `D` and the kernel of the
holomorphic maps (`NTHoloConst`): the family `ntSmGlueFam` on `|a| < ntSmA0 P`. -/
def ntNodeModelOfSm (hg : NTSmGlobal J δ h0 hmono P) (hL : NTHoloConst E Xs) :
    NTNodeModel J P.hX P.hsm P.G δ h0 hmono P.jx P.jy where
  hdS := P.hdS
  hdF := P.hdF
  r := ntSmA0 P
  hr := ntSmA0_pos P
  M :=
    { T := ntSmGlueFam J δ h0 hmono P
      hT := fun a _ => (ntSmGlueFam_isScFredholm J δ h0 hmono P hg a).1
      hTs := ntSmIsScSmooth_fGlue J δ h0 hmono P (ntSmGlueKScSmooth_std J δ h0 hmono P)
        (ntSmGlueThetaScSmooth_std J δ h0 hmono P)
      hTc := ntSmGlueCompact_std J δ h0 hmono P hg }
  zero n x := by
    change ntSmGlueFam J δ h0 hmono P 0 n x = _
    rw [ntSmGlueFam_of_not J δ h0 hmono P fun h => h.1 rfl]
    rfl
  glue a ha ha0 x := by
    change (ntSmGlueFam J δ h0 hmono P a 0 x).1 = _
    rw [ntSmGlueFam_of J δ h0 hmono P ⟨ha, ha0⟩, ntSmFilledOp_val, one_smul]
    rfl
  index a _ := (ntSmGlueFam_isScFredholm J δ h0 hmono P hg a).2
  ker x := by
    change ntSmGlueFam J δ h0 hmono P 0 0 x = 0 ↔ _
    rw [ntSmGlueFam_of_not J δ h0 hmono P fun h => h.1 rfl]
    exact ntCrLv_zero_ker J P.hX P.hsm P.G δ h0 hmono hL x

end Sm

/-! ## 2. Trees of spheres -/

section Tree

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m : ℕ} (T : SphTree m) {q : Q}
  {A : SectionAtlas (E := E) T.X (fun _ => q)} (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The node model at the node `j` of a tree of spheres**: for an atlas of the constant map
`q` with the standard neck charts and `NTGlueCharts`, gluing data `G` and weights `0 < δ₀`,
`δ_n < 2π`, the gluing family at the two necks `ntNodeX A j`, `ntNodeY A j` is a node model. -/
def SphTree.ntNodeModelAt (hA : T.IsStdNeck A) (hGc : NTGlueCharts A)
    (hδ0 : 0 < δ 0) (hδ : ∀ n, δ n < 2 * Real.pi) (j : Fin T.k) :
    NTNodeModel J T.chartsOnto (T.neckSmooth_of_isStdNeck hA) G δ h0 hmono
      (ntNodeX A j) (ntNodeY A j) :=
  ntNodeModelOfSm J δ h0 hmono (T.ntSmNodeAt J G δ h0 hmono hA hGc hδ0 hδ j)
    (T.ntSmGlobal J δ h0 hmono _ hA hGc j.pos) T.ntHoloConst

end Tree

/-- **`NTNodeModelTrees` holds** (its hypotheses `s₀ ≥ 1` and `P1NCZDdNear G` are not used). -/
theorem ntNodeModelTrees_holds : NTNodeModelTrees := by
  intro m T A hA hGc _ G _ δ hδ0 hmono hδ j
  exact ⟨T.ntNodeModelAt jStd G δ hδ0.le hmono hA hGc hδ0 hδ j⟩

/-! ## 3. Witnesses -/

/-- **Chart data on `sphTree2`** at `ntCentre2` with the node model at every node. -/
theorem ntNodeModel_chart_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, ∀ j : Fin sphTree2.k,
      Nonempty (NTNodeModel jStd sphTree2.chartsOnto (sphTree2.neckSmooth_of_isStdNeck C.hA)
        C.G C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j)) := by
  obtain ⟨C, -⟩ := nt_exists_chart_sphTree2
  exact ⟨C, ntNodeModelTrees_holds.chart C⟩

/-- **Chart data on `chain3`** at `ntCentre3` with the node model at both nodes. -/
theorem ntNodeModel_chart_chain3 :
    ∃ C : NTChart chain3 ntCentre3, ∀ j : Fin chain3.k,
      Nonempty (NTNodeModel jStd chain3.chartsOnto (chain3.neckSmooth_of_isStdNeck C.hA)
        C.G C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j)) := by
  obtain ⟨C, -⟩ := nt_exists_chart_chain3
  exact ⟨C, ntNodeModelTrees_holds.chart C⟩

/-- **The node model on `chain3` for any `J` and `q`**: there are an atlas with the standard
neck charts and `NTGlueCharts` and gluing data such that, for all weights
`0 < δ₀ < δ₁ < ⋯ < 2π`, both nodes carry the node model. -/
theorem ntNodeModel_exists_chain3 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]
    [IsManifold 𝓘(ℝ, E) ∞ Q] (J : AlmostComplexStructure E Q) (q : Q) :
    ∃ (A : SectionAtlas (E := E) chain3.X (fun _ => q)) (hA : chain3.IsStdNeck A)
      (_ : NTGlueCharts A) (G : GlueDataN A),
      ∀ (δ : ℕ → ℝ) (hδ0 : 0 < δ 0) (hmono : StrictMono δ), (∀ n, δ n < 2 * Real.pi) →
        ∀ j : Fin chain3.k,
          Nonempty (NTNodeModel J chain3.chartsOnto (chain3.neckSmooth_of_isStdNeck hA) G δ
            hδ0.le hmono (ntNodeX A j) (ntNodeY A j)) := by
  obtain ⟨A, hA, -, hGc, G, -⟩ := ntGlue_chain3 (E := E) q
  exact ⟨A, hA, hGc, G, fun δ hδ0 hmono hδ j =>
    ⟨chain3.ntNodeModelAt J G δ hδ0.le hmono hA hGc hδ0 hδ j⟩⟩

end GWMemoir
