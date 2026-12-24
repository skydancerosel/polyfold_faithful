import GWMemoir.General.FredholmCRSection
import GWMemoir.General.OrientationOperatorBall
import GWMemoir.General.OrientationThinLocus

/-!
# The orientation of the Cauchy–Riemann section of the lifted families

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Theorem 1.12 and Appendix 5.11; Hofer, Wysocki, Zehnder, *Polyfold and Fredholm Theory* (2021),
Definition 16.6.5.

The section `∂̄_J` of `W → Z` is represented over the disjoint union of the lifted families.  The parameters
`q = (a, v, η)` with `a_x ≠ 0` for all nodal pairs `x` have thin complement.  Hence an orientation of `∂̄_J` is
determined by the complex structures of the linearizations at the maps on surfaces without nodes.

* `liftedSmoothPart`: these objects; **`isThin_liftedSmoothPart`**;
* `isTame_liftedModel`, `admitsBumpFunctions_liftedModel`: the object space of the model;
* **`exists_orientationRep_liftedCR`**: the orientation in the form used by `g2cCR_theorem_1_12`, from
  `ComplexData` over `liftedSmoothPart` with complex linear operators in charts with full fibres.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.StrongPolyfoldBundle
open Polyfold.PolyfoldClass Polyfold.SBLocalization
open Polyfold.GCT Polyfold.GCT.VectorBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A)

/-- The model `W_Ψ̄ → X_Ψ` over the disjoint union of the lifted families. -/
abbrev liftedModel := (ofProposition_3_39 (liftedBundleUniformizers hm A hcov hs)
  (lifted_proposition_3_39 hm A hcov hs)).modelSEP (liftedCover hm A hcov hs).Ψ

/-- **The objects whose surface has no nodes**: all gluing parameters `a_x` are different from `0`. -/
def liftedSmoothPart : Set (liftedModel hm A hcov hs).Obj :=
  {x | (show (A x.1.down).V.Space from x.2) ∈ (A x.1.down).V.smoothPart}

/-- **The noded maps are thin.** -/
theorem isThin_liftedSmoothPart : P1ohThin (liftedSmoothPart hm A hcov hs) :=
  P1ohThin.sigma fun i => (A i.down).V.isThin_smooth

variable (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)
  (hZ : (liftedConstruction hm).IsZhou) (hE : (liftedConstruction hm).IsEffective)

/-- The representative of `∂̄_J` over the lifted families. -/
abbrev liftedCRRep : SectionRep (g2cBundle hZ hE (liftedBundleUniformizers hm A hcov hs)
    (lifted_proposition_3_39 hm A hcov hs) (liftedCover hm A hcov hs)) :=
  g2cRep hZ hE _ _ _ _ _ (lifted_crProps hm A hcov hs hest)

variable (hbump : (g2cBundle hZ hE (liftedBundleUniformizers hm A hcov hs)
    (lifted_proposition_3_39 hm A hcov hs) (liftedCover hm A hcov hs)).polyfold.AdmitsBumpFunctions)
  (hbd : (g2cBundle hZ hE (liftedBundleUniformizers hm A hcov hs)
    (lifted_proposition_3_39 hm A hcov hs) (liftedCover hm A hcov hs)).polyfold.boundary = ∅)

include hbd in
/-- The object M-polyfold of the model is tame when `∂Z = ∅`. -/
theorem isTame_liftedModel : (liftedModel hm A hcov hs).X.PObj.IsTame :=
  (liftedModel hm A hcov hs).X.isTame_of_degIndex_eq_zero
    (degIndex_eq_zero_of_boundary_eq_empty hbd (S := g2cStructure hZ hE _ _ _) rfl)

include hbump in
/-- The object M-polyfold of the model has sc-smooth bump functions when `Z` has. -/
theorem admitsBumpFunctions_liftedModel : (liftedModel hm A hcov hs).X.PObj.AdmitsBumpFunctions :=
  ((g2cBundle hZ hE (liftedBundleUniformizers hm A hcov hs) (lifted_proposition_3_39 hm A hcov hs)
    (liftedCover hm A hcov hs)).polyfold.definition_16_1_5_one).1 hbump
      (g2cStructure hZ hE _ _ _).toPolyfoldStructure (toPolyfoldStructure_mem rfl)

include hbump hbd in
/-- **The orientation of the Cauchy–Riemann section of `W → Z`** (Theorem 1.12, Appendix 5.11).  Suppose complex
structures of the tangent spaces and of the fibres are given at the maps on surfaces without nodes, as in
`ComplexData`, and complex linear operators in charts with full fibres near each of these maps.  Then the
complex orientations extend to an orientation of `∂̄_J` over all of `Z`. -/
theorem exists_orientationRep_liftedCR
    (I : ComplexData (liftedModel hm A hcov hs).E (g2cDbar (liftedBundleUniformizers hm A hcov hs)
      (lifted_proposition_3_39 hm A hcov hs) (liftedRep hm A hcov hs) (liftedRep_dbarInDom hm A hcov hs)
      (liftedCover hm A hcov hs)) (liftedSmoothPart hm A hcov hs))
    (hI : ∀ x ∈ liftedSmoothPart hm A hcov hs, x ∈ (liftedModel hm A hcov hs).X.PObj.smoothSet →
      I.HasBallAt x) :
    ∃ O : OrientationRep (liftedCRSection hm A hcov hs hest hZ hE),
      O.a = liftedCRRep hm A hcov hs hest hZ hE :=
  I.exists_orientationRep_of_ball (liftedCRRep hm A hcov hs hest hZ hE) rfl
    (isTame_liftedModel hm A hcov hs hZ hE hbd) (admitsBumpFunctions_liftedModel hm A hcov hs hZ hE hbump)
    (lifted_theorem_4_6 hm A hcov hs hest hZ hE).1 (g2cDbar_mem_fredholm (lifted_crProps hm A hcov hs hest))
    (isThin_liftedSmoothPart hm A hcov hs) hI

end GWMemoir.General
