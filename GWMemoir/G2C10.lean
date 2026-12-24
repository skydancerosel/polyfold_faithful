import GWMemoir.G2C9
import GWMemoir.G2A5

/-!
# The chart statements on the slices at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6, Propositions 4.7,
4.23, 4.25 (pp. 101–121).

`GWMemoir.G2A5` proves the chart statements with index `2` for the section `(a, v) ↦ T_a v` over the
core of the family at the self-node.

* `g2cW_g`: this section in the bundle data `gwIsoFT_data`; **`g2cW_stmt`**: `G2cChartStmt` with
  index `2`.
* **`g2cW_slices`**: the chart statements with index `2` on every slice, in particular on the three
  slices of `GWMemoir.G2C9`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace

noncomputable section

namespace GWMemoir

open Neck (stdCutoff isCutoff_stdCutoff)
open Polyfold Polyfold.GroupoidalCategory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} (S : gwIso_Sym A) (j : Fin A.nn)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi) (G : GlueDataN A)

/-- **The section `(a, v) ↦ T_a v`** in the bundle data of the forms. -/
def g2cW_g (q : (gwIsoLF_unif om S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff).O) :
    (g2cW_D om J S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff).rep.L q :=
  (g2cW_D om J S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff).fiber q
    ⟨g2aCR J S j δ h0 hmono hD hS hF hδ0 hδ G q, rfl⟩

theorem g2cW_lift (q : (gwIsoLF_unif om S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff).O) :
    (g2cW_D om J S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff).lift q
      (g2cW_g om J S j δ h0 hmono hD hS hF hδ0 hδ G q) =
        g2aCR J S j δ h0 hmono hD hS hF hδ0 hδ G q :=
  congrArg Subtype.val (((g2cW_D om J S j hD hS hF hδ0 (hδ 0)
    isCutoff_stdCutoff).fiber q).symm_apply_apply _)

/-- **The chart statements with index `2`** for `(a, v) ↦ T_a v` over the core of the family at the
self-node. -/
theorem g2cW_stmt : G2cChartStmt (g2cW_D om J S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff).B
    (fun q => (g2cW_D om J S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff).lift q
      (g2cW_g om J S j δ h0 hmono hD hS hF hδ0 hδ G q)) 2 := by
  rw [funext (g2cW_lift om J S j δ h0 hmono hD hS hF hδ0 hδ G)]
  exact ⟨g2aCR_prop_4_7_section J S j δ h0 hmono hD hS hF hδ0 hδ G,
    g2aCR_chartProps J S j δ h0 hmono hD hS hF hδ0 hδ G,
    g2aCR_fillerIndex J S j δ h0 hmono hD hS hF hδ0 hδ G⟩

/-- **The chart statements with index `2` on the slices.** -/
theorem g2cW_slices {κ : Type*}
    (s : κ → G1ycSl (gwIsoLF_unif om S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff)) (i : κ) :
    G2cChartStmt (g2cSlDat (g2cW_D om J S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff) (s i)).B
      (fun v => (g2cSlDat (g2cW_D om J S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff) (s i)).lift v
        (g2cSlG (g2cW_D om J S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff) s
          (g2cW_g om J S j δ h0 hmono hD hS hF hδ0 hδ G) i v)) 2 :=
  g2cSl_stmt _ s _ (g2cW_stmt om J S j δ h0 hmono hD hS hF hδ0 hδ G) i

end GWMemoir
