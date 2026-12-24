import GWMemoir.General.OrientationAtlas
import GWMemoir.General.OrientationCentre
import GWMemoir.General.OrientationTangentSlices
import GWMemoir.General.Theorem112Orientation

/-!
# The complex structures of the linearizations over `Z_{g,m,A}`

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), §4.5, Theorem 1.12 and Appendix 5.11.

Let `i` be a lifted family of type `(g, A)` which is centred at a map on a surface without nodes.  Its parameters
`p = (v, η)` form an open set of `E ⊕ E_u`, and the representative of `∂̄_J` in the chart is the filled section.

* `typeModelChart`: the chart of the model of `W → Z_{g,m,A}` given by `i`; **`principal_typeModelChart`**: the principal part of
  `∂̄_J` in it is `f̂`; **`scDeriv_typeModelChart`**: its derivative;
* `typeOrientedSet`: the open set of the parameters at which the constraints are transversal and compatible with the orientations;
* **`typeComplexField`**: over it the structures `J_p` of the tangent spaces and `ξ ↦ J ξ` of the fibres form a field of complex
  structures adapted to `∂̄_J`; **`typeComplexField_smooth`**: at the smooth points they preserve the smooth vectors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A)

/-! ## 1. The parameters of a family without nodes -/

/-- **Without nodes the set `O` of parameters is open** in `E ⊕ E_u`. -/
theorem GoodData.UniformizingDomain.isOpen_dom {α : StableMap om m 3 (δ 0)} {D : GoodData α} {o : NodeOrder α.dom}
    {β : ℝ → ℝ} {hβ : IsCutoff β} {hT : SmallDiskStructure.TorusConstituents α.dom} (V : D.UniformizingDomain o hβ hT)
    [IsEmpty α.dom.nodes] : IsOpen V.dom := by
  have h : V.dom = D.fillDom ∩ V.W := by
    ext p
    refine ⟨fun h => ⟨((D.mem_params_iff_fillDom o hβ).1 h.1).1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    refine (D.mem_params_iff_fillDom o hβ).2 ⟨h.1, ?_⟩
    exact funext fun z => HolAtlas.projSec_of_not fun x => isEmptyElim (nodeOf x)
  rw [h]
  exact D.isOpen_fillDom.inter V.isOpen

/-! ## 2. The charts of the model -/

/-- The object of the model given by a parameter of the family `i`. -/
def typeModelObj (i : TypeIndex h0 h1 g c hm A) (q : (A i.1).V.Space) :
    (typeModel h0 h1 g c hm A hcov hs).Obj := ⟨ULift.up i, q⟩

/-- The strong bundle uniformizer of the model given by the family `i`. -/
abbrev typeModelUnif (i : TypeIndex h0 h1 g c hm A) := ((typeCover h0 h1 g c hm A hcov hs).Ψ (ULift.up i)).1

/-- The chart of `K̂ → O` as a chart of the uniformizer. -/
def typeUnifChart (i : TypeIndex h0 h1 g c hm A) :
    StrongBundleChart (typeModelUnif h0 h1 g c hm A hcov hs i).base.P (typeModelUnif h0 h1 g c hm A hcov hs i).p :=
  (A i.1).V.centreChart J

lemma isChart_typeUnifChart (i : TypeIndex h0 h1 g c hm A) :
    (typeModelUnif h0 h1 g c hm A hcov hs i).B.IsChart (typeUnifChart h0 h1 g c hm A hcov hs i) :=
  (A i.1).V.isChart_centreChart J

/-- The chart of the model given by the family `i`. -/
def typeModelChart (i : TypeIndex h0 h1 g c hm A) :
    StrongBundleChart (typeModel h0 h1 g c hm A hcov hs).X.PObj (typeModel h0 h1 g c hm A hcov hs).P :=
  StrongBundleChart.sigmaPush (i := ULift.up i)
    (X := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) => ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.base.O)
    (PX := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) => ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.base.P)
    (Y := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) => ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.K)
    (p := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) => ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.p)
    (typeUnifChart h0 h1 g c hm A hcov hs i) (typeModelUnif h0 h1 g c hm A hcov hs i).B.continuous

theorem isChart_typeModelChart (i : TypeIndex h0 h1 g c hm A) :
    (typeModel h0 h1 g c hm A hcov hs).B.IsChart (typeModelChart h0 h1 g c hm A hcov hs i) :=
  isChart_sigmaPush (B := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) =>
    ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.B) (i := ULift.up i) (isChart_typeUnifChart h0 h1 g c hm A hcov hs i)

lemma mem_source_typeModelChart (i : TypeIndex h0 h1 g c hm A) (q : (A i.1).V.Space) :
    typeModelObj h0 h1 g c hm A hcov hs i q ∈ (typeModelChart h0 h1 g c hm A hcov hs i).φ.source :=
  ⟨q, mem_univ _, rfl⟩

/-- The objects in the domain of the chart are the parameters of the family `i`. -/
lemma exists_of_mem_source_typeModelChart {i : TypeIndex h0 h1 g c hm A} {x : (typeModel h0 h1 g c hm A hcov hs).Obj}
    (hx : x ∈ (typeModelChart h0 h1 g c hm A hcov hs i).φ.source) :
    ∃ q : (A i.1).V.Space, x = typeModelObj h0 h1 g c hm A hcov hs i q := by
  obtain ⟨q, -, rfl⟩ := hx
  exact ⟨q, rfl⟩

lemma typeModelChart_apply (i : TypeIndex h0 h1 g c hm A) (q : (A i.1).V.Space) :
    (typeModelChart h0 h1 g c hm A hcov hs i).φ (typeModelObj h0 h1 g c hm A hcov hs i q) = q.down.1 :=
  MPolyfold.sigmaChart_apply _ _ _

set_option maxHeartbeats 1600000 in -- the model is unfolded several times
/-- **The principal part of `∂̄_J` is the filled section `f̂`.** -/
theorem principal_typeModelChart (i : TypeIndex h0 h1 g c hm A) {p : (A i.1).D.ParSp 0} (hp : p ∈ (A i.1).V.dom) :
    (typeModelChart h0 h1 g c hm A hcov hs i).principal (typeDbar h0 h1 g c hm A hcov hs) p =
      fill (A i.1).hβ (A i.1).short p := by
  have e1 := g2cDbar_eq_pieces (Fb := typeBundleUniformizers h0 h1 g c hm A hcov hs)
    (h339 := type_proposition_3_39 h0 h1 g c hm A hcov hs) (ιV := typeRep h0 h1 g c hm A hcov hs)
    (hd := typeRep_dbarInDom h0 h1 g c hm A hcov hs) (c := typeCover h0 h1 g c hm A hcov hs)
  have e2 := g2cPiece_eq (type_cov hm A hcov) (typeT hm A) (typeConstruction hm h0 h1 g c) (typeLU_mem hm A)
    (type_trans hm A hs) (typeSec hm A) 2 (δ 0) (ULift.up i)
  have e3 := congrFun (principal_sigmaPush
    (X := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) => ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.base.O)
    (PX := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) => ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.base.P)
    (Y := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) => ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.K)
    (p := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) => ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.p)
    (g2cPiece (typeBundleUniformizers h0 h1 g c hm A hcov hs) (type_proposition_3_39 h0 h1 g c hm A hcov hs)
      (typeRep h0 h1 g c hm A hcov hs) (typeRep_dbarInDom h0 h1 g c hm A hcov hs) (typeCover h0 h1 g c hm A hcov hs))
    (typeUnifChart h0 h1 g c hm A hcov hs i) (typeModelUnif h0 h1 g c hm A hcov hs i).B.continuous) p
  refine (congrArg (fun f => (typeModelChart h0 h1 g c hm A hcov hs i).principal f p) e1).trans (e3.trans ?_)
  exact (congrArg (fun f => (typeUnifChart h0 h1 g c hm A hcov hs i).principal f p) e2).trans
    ((A i.1).V.principal_centreChart (A i.1).short hp)

section Full

variable (i : TypeIndex h0 h1 g c hm A) [hN : IsEmpty (A i.1).α.dom.nodes]

theorem p1olFull_typeModelChart : P1olFull (typeModelChart h0 h1 g c hm A hcov hs i) :=
  (A i.1).V.p1olFull_centreChart

/-- The domain of the chart is `O`. -/
lemma typeModelChart_U : (typeModelChart h0 h1 g c hm A hcov hs i).U = (A i.1).V.dom := by
  rw [← p1ol_full_O (p1olFull_typeModelChart h0 h1 g c hm A hcov hs i)]
  exact ((typeModelChart h0 h1 g c hm A hcov hs i).φ.target_eq).symm

lemma typeModelChart_U_subset_fillDom :
    (typeModelChart h0 h1 g c hm A hcov hs i).U ⊆ (A i.1).D.fillDom := fun p hp => by
  rw [typeModelChart_U h0 h1 g c hm A hcov hs i] at hp
  exact (((A i.1).D.mem_params_iff_fillDom (A i.1).o (A i.1).hβ).1 hp.1).1

/-- **The derivative of the section in the chart** is that of the filled section. -/
theorem scDeriv_typeModelChart
    (hF : (typeModel h0 h1 g c hm A hcov hs).B.IsScSmoothSection (typeDbar h0 h1 g c hm A hcov hs))
    {p : (A i.1).D.ParSp 1}
    (hp : (A i.1).D.ParSp.toBase 1 p ∈ (typeModelChart h0 h1 g c hm A hcov hs i).U) :
    scDeriv (typeModelChart h0 h1 g c hm A hcov hs i).U
      ((typeModelChart h0 h1 g c hm A hcov hs i).principal (typeDbar h0 h1 g c hm A hcov hs) ∘
        r (typeModelChart h0 h1 g c hm A hcov hs i).R) p =
        scDeriv (A i.1).D.fillDom (fill (A i.1).hβ (A i.1).short) p := by
  refine scDeriv_eq_of_eqOn_subset (typeModelChart h0 h1 g c hm A hcov hs i).relOpen
    (typeModelChart_U_subset_fillDom h0 h1 g c hm A hcov hs i)
    (hF.isSc1_principal_comp_r (isChart_typeModelChart h0 h1 g c hm A hcov hs i)) (isScSmooth_fill _ _).isSc1
    (fun u hu => ?_) hp
  rw [comp_apply, p1ol_full_r (p1olFull_typeModelChart h0 h1 g c hm A hcov hs i) hu]
  exact principal_typeModelChart h0 h1 g c hm A hcov hs i
    ((typeModelChart_U h0 h1 g c hm A hcov hs i).le hu)

/-! ## 3. The field of complex structures -/

variable (hJ : IsTame om J)

/-- The parameters of the family `i` at which the constraints are transversal and the isomorphisms with the values of the
constraints preserve the orientations. -/
def typeOrientedSet : Set ((A i.1).D.ParSp 0) := (A i.1).V.dom ∩ (A i.1).D.orientedSet hJ

set_option maxHeartbeats 1600000 in -- the model is unfolded several times
/-- **The complex structures `J_p` of the tangent spaces and `ξ ↦ J ξ` of the fibres** in the chart of the family `i`. -/
def typeComplexField
    (hF : (typeModel h0 h1 g c hm A hcov hs).B.IsScSmoothSection (typeDbar h0 h1 g c hm A hcov hs)) :
    ComplexField (typeModelChart h0 h1 g c hm A hcov hs i) (typeDbar h0 h1 g c hm A hcov hs)
      (typeOrientedSet h0 h1 g c hm A i hJ) where
  full := p1olFull_typeModelChart h0 h1 g c hm A hcov hs i
  isOpen := (A i.1).V.isOpen_dom.inter ((A i.1).D.isOpen_orientedSet hJ)
  subset := fun _ hp => (typeModelChart_U h0 h1 g c hm A hcov hs i).ge hp.1
  deriv_cont := by
    refine (((A i.1).D.continuousOn_scDeriv_fill (A i.1).hβ (A i.1).short).mono fun z hz =>
      (A i.1).D.orientedSet_subset hJ hz.2).congr fun z hz => ?_
    exact scDeriv_typeModelChart h0 h1 g c hm A hcov hs i hF ((typeModelChart_U h0 h1 g c hm A hcov hs i).ge hz.1)
  J := fun z => (A i.1).D.tangentJ hJ ((A i.1).D.ParSp.toBase 1 z)
  J_cont := ((A i.1).D.continuousOn_tangentField (A i.1).short _ (A i.1).within).comp
    ((A i.1).D.ParSp.toBase 1).continuous.continuousOn fun _ hz => (A i.1).D.orientedSet_subset hJ hz.2
  J_sq := fun _ hz v => (A i.1).D.tangentField_sq (A i.1).short _ (A i.1).within
    ((A i.1).D.partJ_sq ((A i.1).D.constrJ_sq hJ)) ((A i.1).D.orientedSet_subset hJ hz.2) v
  I := fun _ => (A i.1).D.centre.jForm ((A i.1).D.isMatched_JJ J) 0
  I_cont := continuousOn_const
  I_sq := fun _ _ v => (A i.1).D.centre.jForm_sq _ v
  plus := fun z hz hzs => by
    obtain ⟨S, hS⟩ := (A i.1).D.exists_scPlus_tangentField (A i.1).hβ (A i.1).short
      ((A i.1).D.partJ ((A i.1).D.constrJ hJ)) (A i.1).within ((A i.1).D.orientedSet_subset hJ hz.2) hzs
    have e := scDeriv_typeModelChart h0 h1 g c hm A hcov hs i hF
      ((typeModelChart_U h0 h1 g c hm A hcov hs i).ge hz.1)
    refine ⟨S, fun v => (hS v).trans ?_⟩
    exact (congrArg (fun T : (A i.1).D.ParSp 0 →L[ℝ] (A i.1).D.Fu J 0 => T v +
      (A i.1).D.centre.jForm ((A i.1).D.isMatched_JJ J) 0
        (T ((A i.1).D.tangentJ hJ ((A i.1).D.ParSp.toBase 1 z) v))) e).symm

/-- **At the smooth points `J_p` preserves the smooth vectors.** -/
theorem typeComplexField_smooth
    (hF : (typeModel h0 h1 g c hm A hcov hs).B.IsScSmoothSection (typeDbar h0 h1 g c hm A hcov hs))
    {z : (A i.1).D.ParSp 1} (hz : z ∈ (A i.1).D.ParSp.lvlSet (typeOrientedSet h0 h1 g c hm A i hJ) 1)
    (hzs : (A i.1).D.ParSp.toBase 1 z ∈ (A i.1).D.ParSp.smooth) {v : (A i.1).D.ParSp 0}
    (hv : v ∈ (A i.1).D.ParSp.smooth) :
    (typeComplexField h0 h1 g c hm A hcov hs i hJ hF).J z v ∈ (A i.1).D.ParSp.smooth :=
  mem_smooth_of_isScOperator ((A i.1).D.isScOperator_tangentField (A i.1).short _ (A i.1).within
    ((A i.1).D.orientedSet_subset hJ hz.2) hzs) hv

end Full

end GWMemoir.General
