import GWMemoir.G2D10
import GWMemoir.G2B10
import GWMemoir.G1YF3

/-!
# The Cauchy–Riemann section over all charts of the family, and the hypotheses

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 4), Theorem 1.10
(p. 7) and Theorem 1.11 (p. 8), for the null-homotopic stable maps of genus `1` into `E/Λ` with a
constant complex structure `J₀`.

* **`g2dFamCR`**: the section over the charts of `g1yfCharts`: the values `T_a v` of
  `GWMemoir.G2A9` over the node chart and the values with `H(g) = ν̄ · ∂̄_τ f` of `GWMemoir.G2B9`
  over the torus charts.
* **`g2dFamCR_CR`**: over every chart it is read as `∂̄_{J₀}` of the objects.
* **`g2dFamCR_equiv`**: `T_h g_i(s h) = g_{i'}(t h)` for all transitions, also between the node
  chart and the torus charts; **`g2dFamCR_sec`**: it is a `G2cSec`.
* **`g2dFamCR_stmt`**: Propositions 4.7, 4.23, 4.25 and the index `2` over every chart
  (`GWMemoir.G2A10`, `GWMemoir.G2B10`).
* **`g2dFam_exists`**: for every lattice `Λ` in `E ≠ 0` and every skew `J₀` with `J₀² = -1` all the
  data exist, with the input `G2cData` of the construction of the bundle and the section.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT BasicConstruction GroupoidStr

noncomputable section

namespace GWMemoir

open Neck

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi) (G : GlueDataN A) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)
  {ι : Type} {τ₀ : ι → G1ybSh} {D : ι → Set G1ybSh} (hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i))
  (hJ : ∀ x, J.J x = J₀)

local notation "TF" => g1ye_torFam L S j hD hS hF hδ0 isCutoff_stdCutoff hc0 hc1
local notation "CH" =>
  g1yfCharts L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl
local notation "CF" =>
  g2dFam L J hsq hskew S j hD F hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl
local notation "CC" =>
  g2dFamCoc L J hsq hskew S j hD F hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl

/-- **The Cauchy–Riemann section over the charts of the family.** -/
def g2dFamCR : ∀ (i : Option ι) (q : ((CH) i).O), ((CF) i).data.rep.L q
  | none => g2dNodeCR L J hsq hskew S j hD F hS hF hδ0 hδ G g1yfOb_finite
      (g1yf_node_mem L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff)
  | some i =>
    haveI := g1ye_torFam_nonempty L S j hD hS hF hδ0 isCutoff_stdCutoff hc0 hc1
      ⟨τ₀ i, (hsl i).mem⟩
    g2bTor J hsq hskew S j F hS hF isCutoff_stdCutoff hc0 hc1 (TF) g1yfOb_finite (hsl i)
      fun z _ => g1yf_tor_mem L hsq hskew S j hD hS hF hδ0 isCutoff_stdCutoff hc0 hc1 z

local notation "GF" => g2dFamCR L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl

/-- On surfaces without nodes the relation of `GWMemoir.G2B9` is the one of `GWMemoir.G2D9`. -/
theorem g2dCR_of_g2bCR {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
    {om : SymplecticForm E Q} {k : ℕ} {d : ℝ} {Ob : Set (StableMap om 1 k d)}
    {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)} {Ψ : (gwSub Ob hfin).Uniformizer}
    {Φ : GwIsoFormFam} {C : G2dCh Ψ Φ} {Jt : AlmostComplexStructure E Q}
    {g : ∀ q, C.data.rep.L q} (h : G2bCR C Jt g) (hn : ∀ q, (Ψ.obj q).1.dom.nodes = ∅) :
    G2dCR C Jt g :=
  ⟨fun q => (h.val q).trans (g2dForm_of_nodes Jt (hn q)).symm, h.zero⟩

include hJ in
/-- **Over every chart the section is read as `∂̄_{J₀}`** of the objects. -/
theorem g2dFamCR_CR : ∀ i : Option ι, G2dCR ((CF) i) (torusJ L J₀ hsq) ((GF) i)
  | none => g2dNode_CR L J hsq hskew S j hD F hS hF hδ0 hδ G g1yfOb_finite _ hJ
  | some i =>
    haveI := g1ye_torFam_nonempty L S j hD hS hF hδ0 isCutoff_stdCutoff hc0 hc1
      ⟨τ₀ i, (hsl i).mem⟩
    g2dCR_of_g2bCR (g2bTor_CR J hsq hskew S j F hS hF isCutoff_stdCutoff hc0 hc1 (TF)
      g1yfOb_finite (hsl i) _) fun _ => rfl

include hJ in
/-- **The section is compatible with all transitions**: `T_h g_i(s h) = g_{i'}(t h)`. -/
theorem g2dFamCR_equiv (i i' : Option ι) (a : ((CH) i).Trans ((CH) i')) :
    (CC).T i i' a ((GF) i a.src) = (GF) i' a.tgt :=
  g2dFam_equiv L J hsq hskew S j hD F hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl
    (g2dFamCR_CR L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ) i i' a

include hJ in
/-- **The Cauchy–Riemann section on the charts of `Z`.** -/
theorem g2dFamCR_sec : G2cSec (subLabel (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite)
    (torusJ L J₀ hsq) (CC) (GF) :=
  g2dFam_sec L J hsq hskew S j hD F hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl
    (g2dFamCR_CR L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ)

include hJ in
/-- **The chart statements over all charts of the family**: Propositions 4.7, 4.23, 4.25 and the
filling index `2` at every smooth point. -/
theorem g2dFamCR_stmt : ∀ i : Option ι, G2cChartStmt ((CF) i).data.B
    (fun q => ((CF) i).data.lift q ((GF) i q)) 2
  | none => g2dNodeCR_stmt L J hsq hskew S j hD F hS hF hδ0 hδ G g1yfOb_finite _ hJ
  | some i =>
    haveI := g1ye_torFam_nonempty L S j hD hS hF hδ0 isCutoff_stdCutoff hc0 hc1
      ⟨τ₀ i, (hsl i).mem⟩
    g2bTor_stmt J hsq S j F hD hS hF hδ0 isCutoff_stdCutoff hc0 hc1 L hskew g1yfOb_finite
      (hsl i) _

end Fam

/-- **The hypotheses can be met together**: for every lattice `Λ` in `E ≠ 0` and every skew `J₀`
with `J₀² = -1` there are an atlas, weights, gluing data and finitely many slices for which the
bundle data, the input of the construction of the strong bundle and the Cauchy–Riemann section over
the charts of `Z`, with the chart statements over every chart, are defined. -/
theorem g2dFam_exists {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : TorusLattice E) {J₀ : E →L[ℝ] E}
    (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
    (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)) :
    ∃ (J : AlmostComplexStructure E E) (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E)))
      (S : gwIso_Sym A) (j : Fin A.nn) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
      (hD : SectionsDense A δ h0 hmono) (F : FormGlueN A) (hS : gwIso2_IsStd A)
      (hF : gwIsoKI_Far A) (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi) (G : GlueDataN A)
      (c : ℂ) (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF) (ι : Type) (_ : Finite ι)
      (τ₀ : ι → G1ybSh) (D : ι → Set G1ybSh) (hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i)),
      G2cData (g1yfInv L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl)
          (g2dFamCoc L J hsq hskew S j hD F hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl) ∧
        G2cSec (subLabel (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite) (torusJ L J₀ hsq)
          (g2dFamCoc L J hsq hskew S j hD F hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl)
          (g2dFamCR L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl) ∧
        ∀ i, G2cChartStmt
          (g2dFam L J hsq hskew S j hD F hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl i).data.B
          (fun q => (g2dFam L J hsq hskew S j hD F hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl
            i).data.lift q (g2dFamCR L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl i q)) 2 := by
  obtain ⟨J, A, S, j, δ, h0, hmono, hD, hS, hF, G, hδ0, hδ, hJ⟩ := g2a_witness J₀ hsq
  obtain ⟨F⟩ := gwIsoKD_nonempty_glue (gwIsoKD_charts_of_std hF hS) S2_target
  obtain ⟨ι, hι, τ₀, D, hsl, hcov⟩ := g1yf_exists_slices (gwIsoKP_a1_pos hF)
  exact ⟨J, A, S, j, δ, h0, hmono, hD, F, hS, hF, hδ0, hδ, G, _, g1ya_ast_ne hF, g1ya_ast_lt hF,
    ι, hι, τ₀, D, hsl,
    g2dFam_data L J hsq hskew S j hD F hS hF hδ0 (hδ 0) isCutoff_stdCutoff _ _ hsl hcov,
    g2dFamCR_sec L J hsq hskew S j hD F hS hF hδ0 hδ G _ _ hsl hJ,
    g2dFamCR_stmt L J hsq hskew S j hD F hS hF hδ0 hδ G _ _ hsl hJ⟩

end GWMemoir
