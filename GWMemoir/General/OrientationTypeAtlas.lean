import GWMemoir.General.OrientationTypeMorphism
import GWMemoir.General.OrientationTypeFibres
import GWMemoir.General.OrientationTypeCover

/-!
# The orientation of the Cauchy–Riemann section over `Z_{g,m,A}`

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Theorem 1.12 and Appendix 5.11; HWZ, *Polyfold and Fredholm Theory*, Definition 16.6.5.

At a smooth map on a surface without nodes the linearization of `∂̄_J` differs by an sc⁺-operator from a complex linear
operator, for the complex structures `J_p` of the tangent space and `ξ ↦ J ξ` of the fibre.  The orientation is the one
which is complex at these maps.

* `OrientedIndex`: the families of type `(g, A)` centred at maps on surfaces without nodes, with complex deformations;
* **`typeComplexAtlas`**: the complex structures in the charts of all these families;
* **`typeOrientation`**: the orientation of `∂̄_J`; **`typeOrientation_isComplexAt`**: it is the complex one at every smooth
  point of these charts at which the constraints are oriented;
* **`eq_typeOrientation`**: it is the only orientation with this property;
* **`exists_orientationRep_of_coversSmoothPart`**: the existence, in the form used for Theorem 1.12.

The hypothesis `CoversSmoothPart` says that the covering `A` contains enough of these families; countable coverings with this
property exist (`exists_countable_coversSmoothPart`).  The hypothesis on the maps of the transition data is their regularity
in the sense of Theorem 3.13; it holds for those of `PolyfoldData` (`PolyfoldData.T_germ`).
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
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A)

/-- **The families of type `(g, A)` centred at maps on surfaces without nodes, with complex deformations.** -/
def OrientedIndex : Type :=
  {i : TypeIndex h0 h1 g c hm A // IsEmpty (A i.1).α.dom.nodes ∧ (A i.1).D.family.𝔡.IsComplex}

instance (i : OrientedIndex h0 h1 g c hm A) : IsEmpty (A i.1.1).α.dom.nodes := i.2.1

variable (hJ : IsTame om J)
  (hTD : ∀ (Ψ Ψ' : (goodUniformizers om m δ).Unif) (h : Ψ.1.Trans Ψ'.1),
    ∃ V, TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h V (TD.map Ψ Ψ' h))
  (hA : CoversSmoothPart hJ A)

/-- **The complex structures over the maps on surfaces without nodes**, in the charts of all families `OrientedIndex`. -/
def typeComplexAtlas (hF : (typeModel h0 h1 g c hm A hcov hs).B.IsScSmoothSection (typeDbar h0 h1 g c hm A hcov hs)) :
    ComplexAtlas (typeModel h0 h1 g c hm A hcov hs).E (typeDbar h0 h1 g c hm A hcov hs)
      (typeSmoothPart h0 h1 g c hm A hcov hs) where
  JK := typeJK h0 h1 g c hm A hcov hs
  JK_sq x hx _ k := typeJK_sq h0 h1 g c hm A hcov hs x hx k
  morK σ _ _ hx hx' h2 h3 _ _ k := typeJK_mor h0 h1 g c hm A hcov hs σ hx hx' h2 h3 k
  ι := OrientedIndex h0 h1 g c hm A
  c i := typeModelChart h0 h1 g c hm A hcov hs i.1
  isChart i := isChart_typeModelChart h0 h1 g c hm A hcov hs i.1
  S i := typeOrientedSet h0 h1 g c hm A i.1 hJ
  D i := typeComplexField h0 h1 g c hm A hcov hs i.1 hJ hF
  smooth i _ hz hzs _ hv := typeComplexField_smooth h0 h1 g c hm A hcov hs i.1 hJ hF hz hzs hv
  mem i _ hx _ := mem_typeSmoothPart_of_isEmpty h0 h1 g c hm A hcov hs i.1 hx
  readK i _ hx hx' _ k := typeJK_read h0 h1 g c hm A hcov hs i.1 hJ hF hx hx' k
  cover _ hx hxs := by
    obtain ⟨i, h2, h3, z, σ, h4, h5, h6, h7⟩ := exists_mor_of_coversSmoothPart h0 h1 g c hm A hcov hs hJ hA hx hxs
    exact ⟨⟨i, h2, h3⟩, z, σ, h4, h5, h6, h7⟩
  morT i j σ _ _ hz hz' h2 h3 h h' hS hS' := preservesComplexOrientation_typeModel h0 h1 g c hm A hcov hs hJ hTD hF i.1 j.1
    i.2.2 j.2.2 σ hz hz' h2 h3 h h' hS hS'

variable (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) [Nontrivial E]

/-! ## The orientation -/

lemma isTame_typeModel : (typeModel h0 h1 g c hm A hcov hs).X.PObj.IsTame :=
  (typeModel h0 h1 g c hm A hcov hs).X.isTame_of_degIndex_eq_zero
    (degIndex_eq_zero_of_boundary_eq_empty (type_boundary h0 h1 g c hm A hcov hs)
      (S := g2cStructure (isZhou_type hm) (isEffective_type hm) _ _ _) rfl)

lemma admitsBump_typeModel : (typeModel h0 h1 g c hm A hcov hs).X.PObj.AdmitsBumpFunctions :=
  ((typePolyfoldBundle h0 h1 g c hm A hcov hs).polyfold.definition_16_1_5_one).1 (type_bump h0 h1 g c hm A hcov hs)
    (g2cStructure (isZhou_type hm) (isEffective_type hm) _ _ _).toPolyfoldStructure (toPolyfoldStructure_mem rfl)

include hest in
lemma isFredholmTame_typeDbar :
    (typeModel h0 h1 g c hm A hcov hs).B.IsScFredholmSectionTame (typeDbar h0 h1 g c hm A hcov hs) :=
  (g2cCR_theorem_1_11 (isZhou_type hm) (isEffective_type hm) _ _ _ _ _ (type_crProps h0 h1 g c hm A hcov hs hest)).1

include hest in
lemma isFredholmFunctor_typeDbar :
    (typeModel h0 h1 g c hm A hcov hs).E.IsScFredholmSectionFunctor (typeDbar h0 h1 g c hm A hcov hs) :=
  g2cDbar_mem_fredholm (type_crProps h0 h1 g c hm A hcov hs hest)

/-- The atlas for a covering with the estimates of Chapter 4. -/
abbrev typeAtlas : ComplexAtlas (typeModel h0 h1 g c hm A hcov hs).E (typeDbar h0 h1 g c hm A hcov hs)
    (typeSmoothPart h0 h1 g c hm A hcov hs) :=
  typeComplexAtlas h0 h1 g c hm A hcov hs hJ hTD hA (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2.isScSmooth

/-- **The orientation of the Cauchy–Riemann section over `Z_{g,m,A}`** (Theorem 1.12, Appendix 5.11). -/
def typeOrientation : OrientationRep (typeCRSection h0 h1 g c hm A hcov hs hest) :=
  ComplexAtlas.orientationRep (typeCRRep h0 h1 g c hm A hcov hs hest) rfl (isTame_typeModel h0 h1 g c hm A hcov hs)
    (admitsBump_typeModel h0 h1 g c hm A hcov hs) (isFredholmTame_typeDbar h0 h1 g c hm A hcov hs hest)
    (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest) (isThin_typeSmoothPart h0 h1 g c hm A hcov hs)
    (typeAtlas h0 h1 g c hm A hcov hs hJ hTD hA hest)

theorem typeOrientation_a : (typeOrientation h0 h1 g c hm A hcov hs hJ hTD hA hest).a = typeCRRep h0 h1 g c hm A hcov hs hest :=
  rfl

/-- **The existence of the orientation**, in the form used for Theorem 1.12. -/
theorem exists_orientationRep_of_coversSmoothPart (hJ : IsTame om J)
    (hTD : ∀ (Ψ Ψ' : (goodUniformizers om m δ).Unif) (h : Ψ.1.Trans Ψ'.1),
      ∃ V, TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h V (TD.map Ψ Ψ' h))
    (hA : CoversSmoothPart hJ A) :
    ∃ O : OrientationRep (typeCRSection h0 h1 g c hm A hcov hs hest), O.a = typeCRRep h0 h1 g c hm A hcov hs hest :=
  ⟨typeOrientation h0 h1 g c hm A hcov hs hJ hTD hA hest, rfl⟩

/-- **An orientation is complex at the maps on surfaces without nodes**: at every smooth point of a chart `OrientedIndex`
whose parameter lies in `typeOrientedSet` it is the one given by `J_p` and `ξ ↦ J ξ`. -/
def IsTypeComplex (o : ∀ x (hx : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet),
    Orx (typeDbar h0 h1 g c hm A hcov hs) (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 x hx) : Prop :=
  ∀ (i : OrientedIndex h0 h1 g c hm A) x (hx : x ∈ (typeModelChart h0 h1 g c hm A hcov hs i.1).φ.source)
    (hxs : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet)
    (hS : (typeModelChart h0 h1 g c hm A hcov hs i.1).φ x ∈ typeOrientedSet h0 h1 g c hm A i.1 hJ),
    (typeComplexField h0 h1 g c hm A hcov hs i.1 hJ (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2.isScSmooth).IsComplexAt
      (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2
      (admitsBump_typeModel h0 h1 g c hm A hcov hs).hasScPlusSectionsThrough hS o

lemma isTypeComplex_iff (o : ∀ x (hx : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet),
    Orx (typeDbar h0 h1 g c hm A hcov hs) (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 x hx) :
    IsTypeComplex h0 h1 g c hm A hcov hs hJ hest o ↔ (typeAtlas h0 h1 g c hm A hcov hs hJ hTD hA hest).IsAdapted
      (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest)
      (admitsBump_typeModel h0 h1 g c hm A hcov hs).hasScPlusSectionsThrough o :=
  forall_congr' fun i => forall_congr' fun x => forall_congr' fun hx => forall_congr' fun hxs => forall_congr' fun hS =>
    (typeAtlas h0 h1 g c hm A hcov hs hJ hTD hA hest).isComplexAt_iff _ _ i hx hxs hS o

/-- **The orientation is complex at the maps on surfaces without nodes.** -/
theorem typeOrientation_isComplexAt :
    IsTypeComplex h0 h1 g c hm A hcov hs hJ hest (typeOrientation h0 h1 g c hm A hcov hs hJ hTD hA hest).o :=
  (isTypeComplex_iff h0 h1 g c hm A hcov hs hJ hTD hA hest _).2
    (ComplexAtlas.existsUnique_orientation (typeCRRep h0 h1 g c hm A hcov hs hest) (isTame_typeModel h0 h1 g c hm A hcov hs)
      (admitsBump_typeModel h0 h1 g c hm A hcov hs) (isFredholmTame_typeDbar h0 h1 g c hm A hcov hs hest)
      (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest) (isThin_typeSmoothPart h0 h1 g c hm A hcov hs)
      (typeAtlas h0 h1 g c hm A hcov hs hJ hTD hA hest)).choose_spec.1.2.2

/-- **It is the only continuous orientation, preserved by the morphisms, with this property.** -/
theorem eq_typeOrientation {o : ∀ x (hx : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet),
      Orx (typeDbar h0 h1 g c hm A hcov hs) (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 x hx}
    (ho : haveI := paracompactSpace_rn_prod (typeModel h0 h1 g c hm A hcov hs).X.PObj
      haveI := paracompactSpace_rn_pullback (typeModel h0 h1 g c hm A hcov hs).B
      IsSectionOrientation (typeDbar h0 h1 g c hm A hcov hs) (isFredholmTame_typeDbar h0 h1 g c hm A hcov hs hest).toIsScFredholmSection o)
    (hinv : (typeModel h0 h1 g c hm A hcov hs).E.IsOrInvariant (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest)
      (admitsBump_typeModel h0 h1 g c hm A hcov hs).hasScPlusSectionsThrough o)
    (hc : IsTypeComplex h0 h1 g c hm A hcov hs hJ hest o) :
    o = (typeOrientation h0 h1 g c hm A hcov hs hJ hTD hA hest).o :=
  (ComplexAtlas.existsUnique_orientation (typeCRRep h0 h1 g c hm A hcov hs hest) (isTame_typeModel h0 h1 g c hm A hcov hs)
    (admitsBump_typeModel h0 h1 g c hm A hcov hs) (isFredholmTame_typeDbar h0 h1 g c hm A hcov hs hest)
    (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest) (isThin_typeSmoothPart h0 h1 g c hm A hcov hs)
    (typeAtlas h0 h1 g c hm A hcov hs hJ hTD hA hest)).choose_spec.2 o
      ⟨ho, hinv, (isTypeComplex_iff h0 h1 g c hm A hcov hs hJ hTD hA hest o).1 hc⟩

end GWMemoir.General
