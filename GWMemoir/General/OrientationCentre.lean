import GWMemoir.General.OrientationChartPoint
import GWMemoir.General.OrientationCRSection
import GWMemoir.General.OrientationTangent
import Polyfold.Chapter5.Theorem5315_LocalTangent

/-!
# The complex structures of the linearization at the centre of a lifted family

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), §4.5 and Appendix 5.11.

Let the domain of `α` have no nodes.  Then there are no gluing parameters, the retractions of the lifted family of
`α` are the identity, and its chart has the full fibres `ℂ⁰ ⊕ E ⊕ E_u` and `F`.

* `centreChart`, **`p1olFull_centreChart`**: this chart;
* `principal_centreChart`: the principal part of `∂̄_J` is the filled section `f̂`;
* **`isPointComplex_centre`**: the structures `J_T` of `exists_tangentStructure` and `ξ ↦ J ξ` are adapted to `∂̄_J`
  at the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open Polyfold.GCT Polyfold.GCT.VectorBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open GWMemoir GoodData GoodData.UniformizingDomain

/-- **The sc-derivative depends on the map near the point only.** -/
theorem scDeriv_eq_of_eqOn_subset {E F : ScBanach} {C U U' : Set (E 0)} (hU : IsRelOpenInQuadrant E C U)
    (hsub : U ⊆ U') {f g : E 0 → F 0} (hf : IsSc1 U f) (hg : IsSc1 U' g) (h : EqOn f g U) {z : E 1}
    (hz : E.toBase 1 z ∈ U) : scDeriv U f z = scDeriv U' g z := by
  refine scDeriv_eq_of_hasFDerivWithinAt hU hf hz ?_
  exact ((hg.isSc1With_scDeriv.hasFDerivWithinAt z (hsub hz)).mono fun y hy => hsub hy).congr
    (fun y hy => h hy) (h hz)

section Family

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}
  {α : StableMap om m 3 (δ 0)} {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {hT : SmallDiskStructure.TorusConstituents α.dom} (V : D.UniformizingDomain o hβ hT)

namespace GoodData.UniformizingDomain

variable (J) in
/-- The chart of the bundle `K̂ → O` given by the parameters `(a, v, η)` and `ξ ∈ F`. -/
def centreChart : StrongBundleChart V.polyfold (V.proj J) :=
  p1bgChart V.isScRetract ⟨0, V.zero_mem_dom⟩ (V.bundleBase J)

variable (J) in
theorem isChart_centreChart : (V.bundle J).IsChart (V.centreChart J) := isChart_p1bgChart _ _ _

lemma centreChart_apply (q : V.Space) : (V.centreChart J).φ q = q.down.1 := rfl

lemma centreChart_symm {p : D.ParSp 0} (hp : p ∈ V.dom) : (V.centreChart J).φ.symm p = ULift.up ⟨p, hp⟩ := by
  exact (V.centreChart J).φ.toPartialEquiv.left_inv (x := ULift.up ⟨p, hp⟩) (mem_univ _)

/-- The principal part of the section `q ↦ (q, f̂(q))`. -/
theorem principal_centreChart (hU : D.IsShort J) {p : D.ParSp 0} (hp : p ∈ V.dom) :
    (V.centreChart J).principal (fun q : (uniformizer V).O => (V.bundleData J).lift q (V.crVal hU q)) p =
      fill hβ hU p := by
  rw [lift_crVal]
  change ((p1bgSec (O := V.dom) (Φ := V.formFam J) (g := fill hβ hU)
    (fun _ hx => hatFam_fill hU hx.1) ((V.centreChart J).φ.symm p)).down.1).2 = _
  rw [centreChart_symm V hp]; rfl

variable [hN : IsEmpty α.dom.nodes]

/-- **Without nodes the retractions are the identity.** -/
theorem p1olFull_centreChart : P1olFull (V.centreChart J) := by
  rintro ⟨a, w⟩ hz k
  obtain rfl : a = 0 := Subsingleton.elim (α := α.dom.nodes → ℂ) _ _
  refine Prod.ext (Prod.ext rfl ?_) ((V.formFam J).zero k)
  exact D.parSplicing_proj_zero o hβ w

end GoodData.UniformizingDomain

end Family

/-! ## The charts of the model -/

section Model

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

/-- The representative of `∂̄_J` on the objects of the model. -/
abbrev liftedDbar := g2cDbar (liftedBundleUniformizers hm A hcov hs) (lifted_proposition_3_39 hm A hcov hs)
  (liftedRep hm A hcov hs) (liftedRep_dbarInDom hm A hcov hs) (liftedCover hm A hcov hs)

/-- The object of the model given by a parameter of the family `i`. -/
def modelObj (i : κ) (q : (A i).V.Space) : (liftedModel hm A hcov hs).Obj := ⟨ULift.up i, q⟩

/-- The strong bundle uniformizer of the model given by the family `i`. -/
abbrev modelUnif (i : κ) := ((liftedCover hm A hcov hs).Ψ (ULift.up i)).1

/-- The chart of `K̂ → O` as a chart of the uniformizer. -/
def unifChart (i : κ) : StrongBundleChart (modelUnif hm A hcov hs i).base.P (modelUnif hm A hcov hs i).p :=
  (A i).V.centreChart J

lemma isChart_unifChart (i : κ) : (modelUnif hm A hcov hs i).B.IsChart (unifChart hm A hcov hs i) :=
  (A i).V.isChart_centreChart J

/-- The chart of the model given by the family `i`. -/
def modelChart (i : κ) : StrongBundleChart (liftedModel hm A hcov hs).X.PObj (liftedModel hm A hcov hs).P :=
  StrongBundleChart.sigmaPush (i := ULift.up i)
    (X := fun j : ULift.{1} κ => ((liftedCover hm A hcov hs).Ψ j).1.base.O)
    (PX := fun j : ULift.{1} κ => ((liftedCover hm A hcov hs).Ψ j).1.base.P)
    (Y := fun j : ULift.{1} κ => ((liftedCover hm A hcov hs).Ψ j).1.K)
    (p := fun j : ULift.{1} κ => ((liftedCover hm A hcov hs).Ψ j).1.p)
    (unifChart hm A hcov hs i) (modelUnif hm A hcov hs i).B.continuous

theorem isChart_modelChart (i : κ) :
    (liftedModel hm A hcov hs).B.IsChart (modelChart hm A hcov hs i) :=
  isChart_sigmaPush (B := fun j : ULift.{1} κ => ((liftedCover hm A hcov hs).Ψ j).1.B) (i := ULift.up i)
    (isChart_unifChart hm A hcov hs i)

lemma mem_source_modelChart (i : κ) (q : (A i).V.Space) :
    modelObj hm A hcov hs i q ∈ (modelChart hm A hcov hs i).φ.source := ⟨q, mem_univ _, rfl⟩

lemma modelChart_apply (i : κ) (q : (A i).V.Space) :
    (modelChart hm A hcov hs i).φ (modelObj hm A hcov hs i q) = q.down.1 :=
  MPolyfold.sigmaChart_apply _ _ _

/-- **The principal part of `∂̄_J` is the filled section `f̂`.** -/
theorem principal_modelChart (i : κ) {p : (A i).D.ParSp 0} (hp : p ∈ (A i).V.dom) :
    (modelChart hm A hcov hs i).principal (liftedDbar hm A hcov hs) p = fill (A i).hβ (A i).short p := by
  have h1 := g2cDbar_eq_pieces (Fb := liftedBundleUniformizers hm A hcov hs)
    (h339 := lifted_proposition_3_39 hm A hcov hs) (ιV := liftedRep hm A hcov hs)
    (hd := liftedRep_dbarInDom hm A hcov hs) (c := liftedCover hm A hcov hs)
  have h2 := g2cPiece_eq (lifted_cov hm A hcov) (liftedT hm A) (liftedConstruction hm) (liftedLU_mem hm A)
    (lifted_trans hm A hs) (liftedSecLU hm A) 2 (δ 0) (ULift.up i)
  have h3 := congrFun (principal_sigmaPush
    (X := fun j : ULift.{1} κ => ((liftedCover hm A hcov hs).Ψ j).1.base.O)
    (PX := fun j : ULift.{1} κ => ((liftedCover hm A hcov hs).Ψ j).1.base.P)
    (Y := fun j : ULift.{1} κ => ((liftedCover hm A hcov hs).Ψ j).1.K)
    (p := fun j : ULift.{1} κ => ((liftedCover hm A hcov hs).Ψ j).1.p)
    (g2cPiece (liftedBundleUniformizers hm A hcov hs) (lifted_proposition_3_39 hm A hcov hs)
      (liftedRep hm A hcov hs) (liftedRep_dbarInDom hm A hcov hs) (liftedCover hm A hcov hs))
    (unifChart hm A hcov hs i) (modelUnif hm A hcov hs i).B.continuous) p
  refine (congrArg (fun f => (modelChart hm A hcov hs i).principal f p) h1).trans (h3.trans ?_)
  exact (congrArg (fun f => (unifChart hm A hcov hs i).principal f p) h2).trans
    ((A i).V.principal_centreChart (A i).short hp)

variable (i : κ) [hN : IsEmpty (A i).α.dom.nodes]

theorem p1olFull_modelChart : P1olFull (modelChart hm A hcov hs i) := (A i).V.p1olFull_centreChart

/-- The domain of the chart is `O`. -/
lemma modelChart_U_subset : (modelChart hm A hcov hs i).U ⊆ (A i).V.dom := fun p hp => by
  have h : p ∈ (modelChart hm A hcov hs i).φ.model.O := by
    rw [p1ol_full_O (p1olFull_modelChart hm A hcov hs i)]; exact hp
  rwa [← (modelChart hm A hcov hs i).φ.target_eq] at h

/-- **The derivative of the section in the chart** is that of the filled section. -/
theorem scDeriv_modelChart (hF : (liftedModel hm A hcov hs).B.IsScSmoothSection (liftedDbar hm A hcov hs))
    {p : (A i).D.ParSp 1} (hp : (A i).D.ParSp.toBase 1 p ∈ (modelChart hm A hcov hs i).U) :
    scDeriv (modelChart hm A hcov hs i).U
      ((modelChart hm A hcov hs i).principal (liftedDbar hm A hcov hs) ∘ r (modelChart hm A hcov hs i).R) p =
        scDeriv (A i).D.fillDom (fill (A i).hβ (A i).short) p := by
  have hU := modelChart_U_subset hm A hcov hs i
  refine scDeriv_eq_of_eqOn_subset (modelChart hm A hcov hs i).relOpen
    (hU.trans fun _ h => ((A i).D.mem_params_iff_fillDom (A i).o (A i).hβ).1 h.1 |>.1)
    (hF.isSc1_principal_comp_r (isChart_modelChart hm A hcov hs i)) (isScSmooth_fill _ _).isSc1 (fun u hu => ?_) hp
  rw [comp_apply, p1ol_full_r (p1olFull_modelChart hm A hcov hs i) hu]
  exact principal_modelChart hm A hcov hs i (hU hu)

omit hN in
lemma modelObj_centre_smooth :
    modelObj hm A hcov hs i (centrePt (A i).V) ∈ (liftedModel hm A hcov hs).X.PObj.smoothSet :=
  (MPolyfold.mem_smoothSet_iff (modelChart hm A hcov hs i).isChart
    (mem_source_modelChart hm A hcov hs i (centrePt (A i).V))).2 (by
      rw [modelChart_apply]; exact Submodule.zero_mem _)

/-- The chart point at the centre of the family `i`. -/
def centrePoint : ChartPoint (liftedModel hm A hcov hs).B (modelObj hm A hcov hs i (centrePt (A i).V)) where
  c := modelChart hm A hcov hs i
  isChart := isChart_modelChart hm A hcov hs i
  mem_source := mem_source_modelChart hm A hcov hs i (centrePt (A i).V)
  z := (0 : (A i).D.ParSp 1)
  toBase_z := ((A i).D.ParSp.toBase 1).map_zero.trans (modelChart_apply hm A hcov hs i (centrePt (A i).V)).symm

set_option maxHeartbeats 1600000 in -- the model is unfolded several times
/-- **The complex structures at the centre are adapted to `∂̄_J`**: `J_T` of `exists_tangentStructure` on
`ℂ⁰ ⊕ E ⊕ E_u` and `ξ ↦ J ξ` on `F`. -/
theorem isPointComplex_centre
    (hf : (liftedModel hm A hcov hs).B.IsScFredholmSection (liftedDbar hm A hcov hs))
    (hsec : (liftedModel hm A hcov hs).B.HasScPlusSectionsThrough)
    {JT : (A i).D.ParSp 0 →L[ℝ] (A i).D.ParSp 0} (h1 : IsScOperator JT) (h2 : ∀ v, JT (JT v) = -v)
    (h3 : ∀ w : (A i).D.Eu 0, (A i).D.VanishesOnStab ((A i).D.sec w) →
      ∃ w' : (A i).D.Eu 0, JT ((A i).D.etaInc w) = (A i).D.etaInc w' ∧
        (A i).D.incE w' = (A i).D.centre.jSec ((A i).D.isMatched_JJ J) 0 ((A i).D.incE w)) :
    IsPointComplex (liftedDbar hm A hcov hs) (centrePoint hm A hcov hs i)
      (p1okRT (centrePoint hm A hcov hs i) (p1ol_full_pT _ (p1olFull_modelChart hm A hcov hs i)) JT)
      (p1okRK (centrePoint hm A hcov hs i) (p1ol_full_pK _ (p1olFull_modelChart hm A hcov hs i))
        ((A i).D.centre.jForm ((A i).D.isMatched_JJ J) 0)) := by
  obtain ⟨S, hS⟩ := (A i).D.exists_scPlus_fillLin (A i).hβ (A i).short h1 h3
  refine isPointComplex_of_full hf hsec (modelObj_centre_smooth hm A hcov hs i) _
    (p1olFull_modelChart hm A hcov hs i) h1 h2
    ((A i).D.centre.jForm_sq _) (M := (A i).D.fillLin (A i).hβ (A i).short 0) (fun v => ?_) S hS
  rw [(A i).D.fillLin_zero]
  exact (congrArg (fun L : (A i).D.ParSp 0 →L[ℝ] (A i).D.Fu J 0 => L v)
    (scDeriv_modelChart hm A hcov hs i hf.isScSmooth (p := 0) (centrePoint hm A hcov hs i).mem_U)).symm

end Model

end GWMemoir.General
