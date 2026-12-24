import GWMemoir.General.OrientationSmoothPoints
import GWMemoir.General.OrientationTypeField

/-!
# The charts with complex structures meet all stable maps on surfaces without nodes

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), §3.1, Theorem 1.12 and Appendix 5.11.

* `CoversSmoothPart`: a covering in which every smooth point of a lifted family whose surface has no nodes is isomorphic to a
  point of a family which is centred at a map on a surface without nodes, has a complex deformation, and whose parameters lie in the
  open set on which the constraints are compatible with the orientations;
  **`exists_countable_coversSmoothPart`**: such countable coverings exist;
* `mem_typeSmoothPart_of_isEmpty`: the maps in a family centred at a map on a surface without nodes have no nodes;
* **`exists_mor_of_coversSmoothPart`**: in the model over `Z_{g,m,A}` every smooth object without nodes is the target of a morphism
  whose source lies in the domain of the field of complex structures of a chart.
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

noncomputable section

namespace GWMemoir.General

open GWMemoir GoodData GoodData.UniformizingDomain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

/-- **A covering which is adapted to the maps on surfaces without nodes**: every smooth point `x` of a lifted family whose
surface has no nodes is isomorphic to a point of a family `A_i` of the covering, centred at a map on a surface without nodes,
with a complex deformation and with its parameters in the open set of `exists_constraintFamily`. -/
def CoversSmoothPart (hJ : IsTame om J) {κ : Type} (A : κ → LiftedChart om m δ J) : Prop :=
  ∀ (B : LiftedChart om m δ J) (x : B.V.Space), x ∈ B.V.polyfold.smoothSet → x ∈ B.V.smoothPart →
    ∃ (i : κ) (y : (A i).V.Space), Nonempty (StableMap.Iso (fam B.hT (par x)) (fam (A i).hT (par y))) ∧
      IsEmpty (A i).α.dom.nodes ∧ (A i).D.family.𝔡.IsComplex ∧ (A i).V.W ⊆ (A i).D.orientedSet hJ

/-- **Countable coverings with this property exist**, and all their families have the estimates of Chapter 4. -/
theorem exists_countable_coversSmoothPart [CompactSpace Q] (hJ : IsTame om J)
    {CS : CSPred (goodUniformizers om m δ)} (D : PolyfoldData (goodUniformizers om m δ) CS)
    (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) :
    ∃ (κ : Type) (_ : Countable κ) (A : κ → LiftedChart om m δ J),
      (∀ i, (A i).V.CRSectionEstimates (A i).short) ∧
      (∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x)))) ∧ CoversSmoothPart hJ A :=
  exists_countable_family_smoothPart (J := J) D h213 h0 hmono hlt
    (fun D => D.orientedSet hJ) fun D _ _ _ _ => ⟨D.isOpen_orientedSet hJ, D.zero_mem_orientedSet hJ⟩

variable (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A)

/-- **The surfaces of the maps in a chart without nodes have no nodes.** -/
theorem mem_typeSmoothPart_of_isEmpty (i : TypeIndex h0 h1 g c hm A) [IsEmpty (A i.1).α.dom.nodes]
    {x : (typeModel h0 h1 g c hm A hcov hs).Obj} (hx : x ∈ (typeModelChart h0 h1 g c hm A hcov hs i).φ.source) :
    x ∈ typeSmoothPart h0 h1 g c hm A hcov hs := by
  obtain ⟨q, rfl⟩ := exists_of_mem_source_typeModelChart h0 h1 g c hm A hcov hs hx
  exact fun z => isEmptyElim (α := (A i.1).α.dom.nodes) z

/-- **An isomorphism of members of two families is a morphism of the model.** -/
theorem exists_mor_typeModel (i j : TypeIndex h0 h1 g c hm A) (y : (A i.1).V.Space) (x : (A j.1).V.Space)
    (f : StableMap.Iso (fam (A i.1).hT (par y)) (fam (A j.1).hT (par x))) :
    ∃ σ : (typeModel h0 h1 g c hm A hcov hs).Mor,
      (typeModel h0 h1 g c hm A hcov hs).X.src σ = typeModelObj h0 h1 g c hm A hcov hs i y ∧
      (typeModel h0 h1 g c hm A hcov hs).X.tgt σ = typeModelObj h0 h1 g c hm A hcov hs j x := by
  let φ : (stableMaps om m δ).Mor := namedMor le_rfl f ((A i.1).unif.obj y).2 ((A j.1).unif.obj x).2
  exact ⟨⟨(ULift.up i, ULift.up j), ⟨y, ⟨φ, i.2 y, j.2 x⟩, x, Subtype.ext rfl, Subtype.ext rfl⟩⟩, rfl, rfl⟩

/-- **Every smooth object without nodes is the target of a morphism whose source lies in the domain of the field of complex
structures of a chart.** -/
theorem exists_mor_of_coversSmoothPart (hJ : IsTame om J) (hA : CoversSmoothPart hJ A)
    {x : (typeModel h0 h1 g c hm A hcov hs).Obj} (hx : x ∈ typeSmoothPart h0 h1 g c hm A hcov hs)
    (hxs : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet) :
    ∃ (i : TypeIndex h0 h1 g c hm A) (_ : IsEmpty (A i.1).α.dom.nodes) (_ : (A i.1).D.family.𝔡.IsComplex)
      (z : (typeModel h0 h1 g c hm A hcov hs).Obj) (σ : (typeModel h0 h1 g c hm A hcov hs).Mor),
      (typeModel h0 h1 g c hm A hcov hs).X.src σ = z ∧ (typeModel h0 h1 g c hm A hcov hs).X.tgt σ = x ∧
      z ∈ (typeModelChart h0 h1 g c hm A hcov hs i).φ.source ∧
      (typeModelChart h0 h1 g c hm A hcov hs i).φ z ∈ typeOrientedSet h0 h1 g c hm A i hJ := by
  obtain ⟨⟨j⟩, q⟩ := x
  have hq : (show (A j.1).V.Space from q) ∈ (A j.1).V.polyfold.smoothSet := (MPolyfold.mem_smoothSet_sigma_iff
    (fun i => ((typeCover h0 h1 g c hm A hcov hs).Ψ i).1.base.P) q).1 hxs
  obtain ⟨i, y, ⟨f⟩, h2, h3, h4⟩ := hA (A j.1) q hq hx
  have hi : ∀ p : (A i).V.Space, HasInvariants h0 h1 g c (fam (A i).hT (par p)) := fun p =>
    (hasInvariants_of_family (A i).hT (par p)).2 ((hasInvariants_of_iso_family (A i).hT (par y) f).1 (j.2 q))
  let i' : TypeIndex h0 h1 g c hm A := ⟨i, hi⟩
  obtain ⟨σ, h5, h6⟩ := exists_mor_typeModel h0 h1 g c hm A hcov hs i' j y q f.symm
  refine ⟨i', h2, h3, _, σ, h5, h6, mem_source_typeModelChart h0 h1 g c hm A hcov hs i' y, ?_⟩
  rw [typeModelChart_apply]
  exact ⟨y.down.2, h4 y.down.2.2⟩

end GWMemoir.General
