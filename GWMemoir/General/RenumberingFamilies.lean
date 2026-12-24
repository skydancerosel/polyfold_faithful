import GWMemoir.General.RenumberingBundles
import GWMemoir.General.RenumberingModels
import GWMemoir.General.Theorem112Section

/-!
# The numbering of the marked points: the two families of lifted charts

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, Theorems 1.10 and 1.12;
*Polyfold and Fredholm Theory*, §17.1, §19.5.

For a family `(A_i)` of lifted charts and a permutation `σ` of `{1, …, m}` the maps `(q, ξ) ↦ (q, ξ)` and `(q, Φ, q') ↦ (q, Φ^σ, q')`
form an isomorphism between the families `(A_i)` and `(A_i^σ)`.  It restricts to the stable maps of a given type.

## Main definitions and results

* **`FamilyIso.restrict`**: an isomorphism of families of uniformizers restricts to the uniformizers with values in an open part;
* **`renumberingIso`**: the isomorphism between the families `(A_i)` and `(A_i^σ)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.EpStrongBundle Polyfold.GCT Polyfold.GCT.VectorBundle
open GWMemoir.Neck (IsCutoff)
open GroupoidStr (TransitionSet)

noncomputable section

namespace GWMemoir.General

/-! ## 1. Restriction to an open part of the orbit space -/

/-- An sc-smooth map between transition sets of `C` restricts to the subcategory. -/
private theorem isScSmoothMap_restrict {C : GCT.{1}} {A : Set C.Obj} (hA : IsOpen (C.toGroupoidStr.π '' A)) (S : C.PolyfoldConstruction)
    {Ψ Ψ' Ξ Ξ' : GCT.Unif (SubGCT.consF hA S)}
    {t : S.Tr (SubGCT.unif hA S Ψ) (SubGCT.unif hA S Ψ') → S.Tr (SubGCT.unif hA S Ξ) (SubGCT.unif hA S Ξ')}
    (ht : (S.transPolyfold (SubGCT.unif hA S Ψ) (SubGCT.unif hA S Ψ')).IsScSmoothMap
      (S.transPolyfold (SubGCT.unif hA S Ξ) (SubGCT.unif hA S Ξ')) t) :
    (SubGCT.trPoly hA S Ψ Ψ').IsScSmoothMap (SubGCT.trPoly hA S Ξ Ξ')
      fun a => (SubGCT.trHomeo hA S Ξ Ξ').symm (t (SubGCT.trHomeo hA S Ψ Ψ' a)) :=
  (SubGCT.isScSmoothMap_trHomeo_symm hA S Ξ Ξ').comp (ht.comp (SubGCT.isLocalScDiffeo_trHomeo hA S Ψ Ψ').isScSmoothMap)

/-- An sc-smooth map between transition sets for transition data `F` is sc-smooth for the basic construction which `F` represents. -/
private theorem isScSmoothMap_rep {C : GroupoidalCategory.{1}} (B : C.BasicConstruction) {F : B.U.TransitionData}
    (hF : (⟦F⟧ : B.U.TransitionConstruction) = B.𝓕) {Ψ Ψ' Ξ Ξ' : B.U.Unif} {t : Ψ.1.Trans Ψ'.1 → Ξ.1.Trans Ξ'.1}
    (ht : (F.transPolyfold Ψ Ψ').IsScSmoothMap (F.transPolyfold Ξ Ξ') t) :
    (B.rep.transPolyfold Ψ Ψ').IsScSmoothMap (B.rep.transPolyfold Ξ Ξ') t := by
  have e : B.rep.Equiv F := Quotient.exact (B.mk_rep.trans hF.symm)
  have h1 : (B.rep.transPolyfold Ψ Ψ').IsScSmoothMap (F.transPolyfold Ψ Ψ') id :=
    (UniformizerConstruction.TransitionData.isScDiffeoOn_of_equiv e Ψ Ψ').isScSmoothOn
  have h3 : (F.transPolyfold Ξ Ξ').IsScSmoothMap (B.rep.transPolyfold Ξ Ξ') id :=
    (UniformizerConstruction.TransitionData.isScDiffeoOn_of_equiv e Ξ Ξ').isScSmoothOn_inv
  exact h3.comp (ht.comp h1)

namespace FamilyIso

variable {C : GCT.{1}} {κ κ' : Type} {Ψ : κ → C.LocalUniformizer} {Ψ' : κ' → C.LocalUniformizer}
  {F : κ → Type 1} {F' : κ' → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, NormedSpace ℝ (F' i)] [∀ i, CompleteSpace (F' i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)} {D' : ∀ i, GwIsoBunData (Ψ' i).toUniformizer (F' i)}
  {T : G2cCocycle (Φ := fun i => (Ψ i).toUniformizer) D} {T' : G2cCocycle (Φ := fun i => (Ψ' i).toUniformizer) D'}
  {S : C.PolyfoldConstruction} {hmem : ∀ i, ∃ α, Ψ i ∈ S.F α} {hmem' : ∀ i, ∃ α, Ψ' i ∈ S.F α}
  (H : FamilyIso T T' S hmem hmem') {A : Set C.Obj} (hA : IsOpen (C.toGroupoidStr.π '' A))
  (hι : ∀ i, (∀ q, (Ψ i).obj q ∈ A) ↔ ∀ q, (Ψ' (H.e i)).obj q ∈ A)

/-- The map of the indices of the uniformizers with values in `A`. -/
def indexOn (i : SubGCT.IndexOn A Ψ) : SubGCT.IndexOn A Ψ' := ⟨H.e i.1, (hι i.1).1 i.2⟩

/-- The map of the transitions in the subcategory. -/
def transOn (i j : SubGCT.IndexOn A Ψ) (a : (SubGCT.famOn hA i).toUniformizer.Trans (SubGCT.famOn hA j).toUniformizer) :
    (SubGCT.famOn hA (H.indexOn hι i)).toUniformizer.Trans (SubGCT.famOn hA (H.indexOn hι j)).toUniformizer :=
  (SubGCT.trEquiv (SubGCT.famOn hA (H.indexOn hι i)).toUniformizer (SubGCT.famOn hA (H.indexOn hι j)).toUniformizer).symm
    (H.t i.1 j.1 (SubGCT.trOf hA a))

/-- **An isomorphism of families of uniformizers restricts** to the uniformizers with values in `A`, an invariant set of objects over an
open set. -/
def restrict : FamilyIso (SubGCT.cocycleOn hA T) (SubGCT.cocycleOn hA T') (SubGCT.construction hA S) (SubGCT.famOn_mem hA hmem)
    (SubGCT.famOn_mem hA hmem') where
  e := H.indexOn hι
  bijective_e := ⟨fun i j h => Subtype.ext (H.bijective_e.1 (congrArg Subtype.val h)), fun j => by
    obtain ⟨i, hi⟩ := H.bijective_e.2 j.1
    exact ⟨⟨i, (hι i).2 (hi ▸ j.2)⟩, Subtype.ext hi⟩⟩
  b i := H.b i.1
  surjective_b i := H.surjective_b i.1
  isLocalScDiffeo_b i := H.isLocalScDiffeo_b i.1
  t := H.transOn hA hι
  src_t i j a := H.src_t i.1 j.1 (SubGCT.trOf hA a)
  tgt_t i j a := H.tgt_t i.1 j.1 (SubGCT.trOf hA a)
  unit_t i x := (SubGCT.trEquiv _ _).injective (H.unit_t i.1 x)
  comp_t i j k a a' h h' := by
    have h1 : a.src = a'.tgt := (SubGCT.famOn hA j).toUniformizer.injective_obj ((a.src_mor.symm.trans h).trans a'.tgt_mor)
    have h2 : (H.transOn hA hι j k a).src = (H.transOn hA hι i j a').tgt :=
      (H.src_t j.1 k.1 (SubGCT.trOf hA a)).trans ((congrArg (H.b j.1) h1).trans (H.tgt_t i.1 j.1 (SubGCT.trOf hA a')).symm)
    have h3 := TransitionSet.mor_composable_of_src_eq_tgt (a := SubGCT.trOf hA a) (b := SubGCT.trOf hA a') h1
    have h4 := TransitionSet.mor_composable_of_src_eq_tgt (a := H.t j.1 k.1 (SubGCT.trOf hA a)) (b := H.t i.1 j.1 (SubGCT.trOf hA a')) h2
    refine (SubGCT.trEquiv _ _).injective ?_
    refine (congrArg (H.t i.1 k.1) (SubGCT.trEquiv_comp a a' h1)).trans ((H.comp_t i.1 j.1 k.1 _ _ h3 h4).trans ?_)
    exact (SubGCT.trEquiv_comp (H.transOn hA hι j k a) (H.transOn hA hι i j a') h2).symm
  injective_t i j a a' h := by
    refine (SubGCT.trEquiv _ _).injective (H.injective_t i.1 j.1 ?_)
    exact (SubGCT.trEquiv _ _).symm.injective h
  exists_t i j x y c hs ht := by
    obtain ⟨a, h1, h2, h3⟩ := H.exists_t i.1 j.1 x y (SubGCT.trOf hA c) hs ht
    exact ⟨(SubGCT.trEquiv (SubGCT.famOn hA i).toUniformizer (SubGCT.famOn hA j).toUniformizer).symm a, h1, h2,
      (SubGCT.trEquiv _ _).injective h3⟩
  isScSmoothMap_t i j := isScSmoothMap_restrict hA S (Ψ := mbU (SubGCT.construction hA S) (SubGCT.famOn_mem hA hmem) i)
    (Ψ' := mbU (SubGCT.construction hA S) (SubGCT.famOn_mem hA hmem) j)
    (Ξ := mbU (SubGCT.construction hA S) (SubGCT.famOn_mem hA hmem') (H.indexOn hι i))
    (Ξ' := mbU (SubGCT.construction hA S) (SubGCT.famOn_mem hA hmem') (H.indexOn hι j)) (H.isScSmoothMap_t i.1 j.1)
  k i := H.k i.1
  isStrongBundleMap_k i := H.isStrongBundleMap_k i.1
  injective_k i := H.injective_k i.1
  isoOn_k i := H.isoOn_k i.1
  oneSet_k i := H.oneSet_k i.1
  T_k i j a w hw hw' := H.T_k i.1 j.1 (SubGCT.trOf hA a) w hw hw'

end FamilyIso

/-! ## 2. The families `A_i` and `A_i^σ` over the category of stable maps -/

open GoodData GoodData.UniformizingDomain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} (σ : Equiv.Perm (Fin m)) {J : AlmostComplexStructure E Q}
  {TD : (goodUniformizers om m δ).TransitionData} {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om m δ J)
  (hG : ∀ (Ψ Ψ' : (goodUniformizers om m δ).Unif) (h : Ψ.1.Trans Ψ'.1),
    ∃ S, TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h S (TD.map Ψ Ψ' h))

set_option maxHeartbeats 4000000 in -- the polyfold structure of `Z` is unfolded
include hG in
/-- The maps of the transitions are sc-smooth for the polyfold structure of `Z`. -/
theorem isScSmoothMap_permutedTrans_lifted (i j : κ) :
    ((liftedConstruction hm).transPolyfold (mbU (liftedConstruction hm) (liftedLU_mem hm A) i)
        (mbU (liftedConstruction hm) (liftedLU_mem hm A) j)).IsScSmoothMap
      ((liftedConstruction hm).transPolyfold (mbU (liftedConstruction hm) (liftedLU_mem hm fun i => permutedChart σ (A i)) i)
        (mbU (liftedConstruction hm) (liftedLU_mem hm fun i => permutedChart σ (A i)) j)) (permutedTrans σ (A i) (A j)) :=
  isScSmoothMap_rep (basicOf (goodUniformizers om m δ) TD) (F := TD) rfl (Ψ := chartUnif (A i)) (Ψ' := chartUnif (A j))
    (Ξ := chartUnif (permutedChart σ (A i))) (Ξ' := chartUnif (permutedChart σ (A j))) (isScSmoothMap_permutedTrans σ hG (A i) (A j))

theorem renumbering_T (i j : κ) (a : (liftedLU hm A i).toUniformizer.Trans (liftedLU hm A j).toUniformizer) (w : (liftedData hm A i).K)
    (hw : (liftedData hm A i).p w = a.src)
    (hw' : (liftedData hm (fun i => permutedChart σ (A i)) i).p (bundleRenumbering σ J (permutedChart σ (A i)).hT (A i).V w) =
      (permutedTrans σ (A i) (A j) a).src) :
    bundleRenumbering σ J (permutedChart σ (A j)).hT (A j).V ((liftedData hm A j).lift a.tgt
        ((liftedT hm A).T i j a ((liftedData hm A i).fiber _ ⟨w, hw⟩))) =
      (liftedData hm (fun i => permutedChart σ (A i)) j).lift (permutedTrans σ (A i) (A j) a).tgt
        ((liftedT hm fun i => permutedChart σ (A i)).T i j (permutedTrans σ (A i) (A j) a)
          ((liftedData hm (fun i => permutedChart σ (A i)) i).fiber _ ⟨bundleRenumbering σ J (permutedChart σ (A i)).hT (A i).V w, hw'⟩)) :=
  bundleRenumbering_trans σ a w hw hw'

theorem renumbering_injective (B : LiftedChart om m δ J) : Injective (bundleRenumbering σ J (permutedChart σ B).hT B.V) :=
  Function.LeftInverse.injective (g := bundleUnrenumbering σ J (permutedChart σ B).hT B.V)
    (bundleUnrenumbering_bundleRenumbering σ J (permutedChart σ B).hT B.V)

private theorem oneSet_data_iff (B : LiftedChart om m δ J) (w : B.V.Total J) : w ∈ B.data.B.oneSet ↔ w ∈ (B.V.bundle J).oneSet := Iff.rfl

theorem renumbering_oneSet (B : LiftedChart om m δ J) (w : B.V.Total J)
    (h : bundleRenumbering σ J (permutedChart σ B).hT B.V w ∈ (permutedChart σ B).data.B.oneSet) : w ∈ B.data.B.oneSet :=
  (oneSet_data_iff B w).2 (oneSet_bundleRenumbering σ J (permutedChart σ B).hT B.V w
    ((oneSet_data_iff (permutedChart σ B) (bundleRenumbering σ J (permutedChart σ B).hT B.V w)).1 h))

section Data

variable {α α' : StableMap om m 3 (δ 0)} {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom}
  {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'} {hT : SmallDiskStructure.TorusConstituents α.dom}
  {hT' : SmallDiskStructure.TorusConstituents α'.dom} {V : D.UniformizingDomain o hβ hT} {V' : D'.UniformizingDomain o' hβ' hT'}
  {b : V.Space → V'.Space} {k : V.Total J → V'.Total J}

/-- The bundle of the bundle data is `K̂ → O`. -/
private theorem map_of_eq (h : (V.bundle J).IsStrongBundleMap (V'.bundle J) b k) :
    (V.bundleData J).B.IsStrongBundleMap (V'.bundleData J).B b k := h

private theorem isoOn_of_eq {h : (V.bundle J).IsStrongBundleMap (V'.bundle J) b k} {U : Set V.Space} {U' : Set V'.Space}
    (hi : (V.bundle J).IsStrongBundleIsoOn (V'.bundle J) h U U') :
    (V.bundleData J).B.IsStrongBundleIsoOn (V'.bundleData J).B (map_of_eq h) U U' := hi

end Data

theorem renumbering_isStrongBundleMap (B : LiftedChart om m δ J) :
    B.data.B.IsStrongBundleMap (permutedChart σ B).data.B (permutedPoint σ B) (bundleRenumbering σ J (permutedChart σ B).hT B.V) :=
  map_of_eq (V := B.V) (V' := (permutedChart σ B).V) (isStrongBundleMap_bundleRenumbering σ J (permutedChart σ B).hT B.V)

theorem renumbering_isoOn (B : LiftedChart om m δ J) :
    B.data.B.IsStrongBundleIsoOn (permutedChart σ B).data.B (renumbering_isStrongBundleMap σ B) univ univ :=
  isoOn_of_eq (V := B.V) (V' := (permutedChart σ B).V) (isStrongBundleIsoOn_bundleRenumbering σ J (permutedChart σ B).hT B.V)

set_option maxHeartbeats 1000000 in -- the bundle data are unfolded
/-- **The isomorphism between the families `A_i` and `A_i^σ`**: `(q, ξ) ↦ (q, ξ)`, `(q, Φ, q') ↦ (q, Φ^σ, q')`. -/
def renumberingIso : FamilyIso (liftedT hm A) (liftedT hm fun i => permutedChart σ (A i)) (liftedConstruction hm) (liftedLU_mem hm A)
    (liftedLU_mem hm fun i => permutedChart σ (A i)) where
  e := id
  bijective_e := bijective_id
  b i := permutedPoint σ (A i)
  surjective_b i := (bijective_permutedPoint σ (A i)).2
  isLocalScDiffeo_b i := isLocalScDiffeo_permutedPoint σ (A i)
  t i j := permutedTrans σ (A i) (A j)
  src_t _ _ _ := rfl
  tgt_t _ _ _ := rfl
  unit_t i x := domainTrans_unit σ (permutedChart σ (A i)).hT (A i).V x
  comp_t i j k a a' h h' := domainTrans_comp σ (permutedChart σ (A i)).hT (permutedChart σ (A j)).hT (permutedChart σ (A k)).hT
    (A i).V (A j).V (A k).V a a' h h'
  injective_t i j := injective_domainTrans σ (permutedChart σ (A i)).hT (permutedChart σ (A j)).hT (A i).V (A j).V
  exists_t i j x y c hs ht := exists_domainTrans σ (permutedChart σ (A i)).hT (permutedChart σ (A j)).hT (A i).V (A j).V x y c hs ht
  isScSmoothMap_t i j := isScSmoothMap_permutedTrans_lifted σ hm A hG i j
  k i := bundleRenumbering σ J (permutedChart σ (A i)).hT (A i).V
  isStrongBundleMap_k i := renumbering_isStrongBundleMap σ (A i)
  injective_k i := renumbering_injective σ (A i)
  isoOn_k i _ := ⟨univ, univ, mem_univ _, renumbering_isoOn σ (A i)⟩
  oneSet_k i := renumbering_oneSet σ (A i)
  T_k := renumbering_T σ hm A

end GWMemoir.General
