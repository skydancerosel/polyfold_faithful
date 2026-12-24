import GWMemoir.General.IndependenceEquivalence
import GWMemoir.General.IndependenceCharts
import GWMemoir.General.JFamilyCoverModels
import GWMemoir.General.OrientationTypeAtlas
import GWMemoir.General.InvariantControlPairs

/-!
# Independence of the covering family

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §3.6,
Theorems 1.10 and 1.12; HWZ, *Polyfold and Fredholm Theory*, Theorem 16.6.6.

The bundle `W → Z_{g,m,A}`, the section `∂̄_J` and its orientation are constructed from a covering family of lifted uniformizing
families.  The model of a covering subfamily is included in the model of the whole family.  The inclusion is a strong bundle
equivalence under which the sections `∂̄_J`, the evaluation maps and the orientations correspond.  The integrals over the
solution sets of admissible perturbations agree.  Two covering families are compared through their union.

## Main results

* **`isMapOver_equivalenceHomeo`**: maps with corresponding generalized maps correspond;
* `typeModelMap`: the inclusion of the models; **`typeModelMap_typeDbar`**, **`isMapOver_typeEv`**: the sections `∂̄_J` and the
  evaluation maps correspond;
* **`typeOrientation_eq_pullOr`**: at the smooth points of the charts of the subfamily the orientations correspond;
* **`subfamilyEquivalence`**: the equivalence of the data of a covering subfamily and of the whole family;
* **`integral_typeEv_eq_of_subfamily`**, **`count_typeEv_eq_of_subfamily`**: the integrals and the counts agree.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace CategoryTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.EPLocalization Polyfold.EPLocalization.EPLoc
open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization Polyfold.StrongPolyfoldBundleStructure
open Polyfold.GCT Polyfold.GCT.VectorBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GWMemoir GoodData GoodData.UniformizingDomain

/-! ## 1. Maps with corresponding generalized maps -/

section Maps

universe u

variable {Y Z Y' Z' : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace Y'] [TopologicalSpace Z']
  {p : Y → Z} {p' : Y' → Z'} (S : StrongPolyfoldBundleStructure p) (S' : StrongPolyfoldBundleStructure p') (Ψ : S.A ⟶ S'.A)
  (hΨ : SEP.equivalences Ψ) {c : StrongPolyfoldBundle p} {c' : StrongPolyfoldBundle p'} (hS : ⟦S⟧ = c) (hS' : ⟦S'⟧ = c')
  {W : Type u} [TopologicalSpace W] {d : PolyfoldClass W}

/-- **Maps with corresponding generalized maps correspond**: `𝔣 = 𝔣' ∘ [ψ]`. -/
theorem isMapOver_equivalenceHomeo {q : PolyfoldStructure W} (hq : (⟦q⟧ : PolyfoldClass W) = d)
    (φ : PSHom S.toPolyfoldStructure q) (φ' : PSHom S'.toPolyfoldStructure q)
    (hφ : φ.gen = localizationFunctor.map (X := S.A.baseEP) (Y := S'.A.baseEP) (SEP.Hom.ϕ Ψ) ≫ φ'.gen) :
    BundleHomeo.IsMapOver (bundleMap_equivalenceHomeo S S' Ψ hΨ hS hS')
      (ScMap.mk _ (toPolyfoldStructure_mem hS) q hq φ) (ScMap.mk _ (toPolyfoldStructure_mem hS') q hq φ') := by
  have hg : IsGeneralizedIso (localizationFunctor.map (X := S.A.baseEP) (Y := S'.A.baseEP) (SEP.Hom.ϕ Ψ)) :=
    (theorem_10_3_14.2.2 (X := S.A.baseEP) (Y := S'.A.baseEP) (SEP.Hom.ϕ Ψ) (sbe hΨ).isEquivalence_base).1
  let H : PSHom ((equivalenceHomeo S S' Ψ hΨ).structureMap S).toPolyfoldStructure S'.toPolyfoldStructure :=
    PSHom.ofGen (localizationFunctor.map (X := S.A.baseEP) (Y := S'.A.baseEP) (SEP.Hom.ϕ Ψ)) (by
      funext z
      obtain ⟨x, rfl⟩ := S.A.X.surjective_π z
      refine (equivalenceHomeo_base S S' Ψ hΨ _).trans (congrArg S'.γ ?_)
      exact (GWMemoir.orbitMap_localizationFunctor_map_π (A := S.A.baseEP) (B := S'.A.baseEP) (SEP.Hom.ϕ Ψ) x).symm)
  refine ⟨S, hS, q, hq, φ, H.comp φ', hφ.symm, rfl, ?_⟩
  exact Quotient.sound (PSHom.Equiv.symm (PSHom.equiv_comp_left ⟨rfl, hg⟩ φ'))

/-- **Maps to a manifold**: if `f' ∘ ψ = f` on the objects, the generalized maps given by `f` and `f'` correspond. -/
theorem toTrivialPSHom_gen_eq {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
    {r : PolyfoldStructure Z} {r' : PolyfoldStructure Z'} (ψ : r.X ⟶ r'.X) {f : r.X.Obj → X} {f' : r'.X.Obj → X}
    (hf : r.X.X.PObj.IsScSmoothMap P f) (hinv : ∀ φ : r.X.Mor, f (r.X.X.src φ) = f (r.X.X.tgt φ)) {F : Z → X}
    (hF : ∀ x, F (r.β (r.X.X.π x)) = f x) (hf' : r'.X.X.PObj.IsScSmoothMap P f')
    (hinv' : ∀ φ : r'.X.Mor, f' (r'.X.X.src φ) = f' (r'.X.X.tgt φ)) {F' : Z' → X}
    (hF' : ∀ x, F' (r'.β (r'.X.X.π x)) = f' x) (h : ∀ x, f' (EpFunctor.toGroupoidFunctor ψ |>.obj x) = f x) :
    (toTrivialPSHom r P hf hinv hF).gen = localizationFunctor.map ψ ≫ (toTrivialPSHom r' P hf' hinv' hF').gen := by
  refine Eq.trans ?_ (localizationFunctor.map_comp ψ
    (show r'.X ⟶ EP.mk X X (EpGroupoid.trivial P) from toTrivialFunctor r' P hf' hinv'))
  refine congrArg localizationFunctor.map (EpFunctor.ext (funext fun x => (h x).symm) (funext fun φ => ?_))
  exact (h _).symm.trans (congrArg f' ((EpFunctor.toGroupoidFunctor ψ).src_mor φ).symm)

end Maps

/-! ## 2. The model of a subfamily -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ κ' : Type} (A : κ → LiftedChart om m δ J) (f : κ' → κ)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hcov' : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ') (x : (A (f i)).V.Space),
    Nonempty (StableMap.Iso γ (fam (A (f i)).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A)

/-- The families of type `(g, A)` of a subfamily. -/
def typeIndexMap (i : TypeIndex h0 h1 g c hm fun i => A (f i)) : TypeIndex h0 h1 g c hm A := ⟨f i.1, i.2⟩

/-- **The inclusion of the model of a covering subfamily.** -/
def typeModelMap : typeModel h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) ⟶ typeModel h0 h1 g c hm A hcov hs :=
  coverModelMap (typeIndexMap h0 h1 g c hm A f) (type_cov hm A hcov) (type_cov hm (fun i => A (f i)) hcov') (typeT hm A)
    (typeConstruction hm h0 h1 g c) (typeLU_mem hm A) (type_trans hm A hs)
    (type_trans hm (fun i => A (f i)) fun i j => hs (f i) (f j))

theorem equivalences_typeModelMap : SEP.equivalences (typeModelMap h0 h1 g c hm A f hcov hcov' hs) :=
  equivalences_coverModelMap (typeIndexMap h0 h1 g c hm A f) (type_cov hm A hcov) (type_cov hm (fun i => A (f i)) hcov') (typeT hm A)
    (typeConstruction hm h0 h1 g c) (typeLU_mem hm A) (type_trans hm A hs)
    (type_trans hm (fun i => A (f i)) fun i j => hs (f i) (f j))

/-- **The sections `∂̄_J` correspond.** -/
theorem typeModelMap_typeDbar (x : (typeModel h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j)).Obj) :
    (SEP.Hom.Φ (typeModelMap h0 h1 g c hm A f hcov hcov' hs)).obj
        (typeDbar h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) x) =
      typeDbar h0 h1 g c hm A hcov hs ((SEP.Hom.ϕ (typeModelMap h0 h1 g c hm A f hcov hcov' hs)).obj x) := by
  obtain ⟨⟨i⟩, q⟩ := x
  have e1 := g2cDbar_eq_pieces (Fb := typeBundleUniformizers h0 h1 g c hm A hcov hs)
    (h339 := type_proposition_3_39 h0 h1 g c hm A hcov hs) (ιV := typeRep h0 h1 g c hm A hcov hs)
    (hd := typeRep_dbarInDom h0 h1 g c hm A hcov hs) (c := typeCover h0 h1 g c hm A hcov hs)
  have e2 := g2cPiece_eq (type_cov hm A hcov) (typeT hm A) (typeConstruction hm h0 h1 g c) (typeLU_mem hm A)
    (type_trans hm A hs) (typeSec hm A) 2 (δ 0) (ULift.up (typeIndexMap h0 h1 g c hm A f i))
  have e1' := g2cDbar_eq_pieces (Fb := typeBundleUniformizers h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j))
    (h339 := type_proposition_3_39 h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j))
    (ιV := typeRep h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j))
    (hd := typeRep_dbarInDom h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j))
    (c := typeCover h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j))
  have e2' := g2cPiece_eq (type_cov hm (fun i => A (f i)) hcov') (typeT hm fun i => A (f i)) (typeConstruction hm h0 h1 g c)
    (typeLU_mem hm fun i => A (f i)) (type_trans hm (fun i => A (f i)) fun i j => hs (f i) (f j))
    (typeSec hm fun i => A (f i)) 2 (δ 0) (ULift.up i)
  have e3 := (congrFun e1 ⟨ULift.up (typeIndexMap h0 h1 g c hm A f i), q⟩).trans
    (congrArg (Sigma.mk (ULift.up (typeIndexMap h0 h1 g c hm A f i))) (congrFun e2 q))
  have e3' := (congrFun e1' ⟨ULift.up i, q⟩).trans (congrArg (Sigma.mk (ULift.up i)) (congrFun e2' q))
  refine (congrArg (SEP.Hom.Φ (typeModelMap h0 h1 g c hm A f hcov hcov' hs)).obj e3').trans (Eq.trans ?_ e3.symm)
  rfl

section Ev

variable [Nontrivial E] [CompactSpace Q]

/-- **The evaluation maps correspond.** -/
theorem isMapOver_typeEv :
    BundleHomeo.IsMapOver (bundleMap_equivalenceHomeo (Ψ := typeModelMap h0 h1 g c hm A f hcov hcov' hs)
        (hΨ := equivalences_typeModelMap h0 h1 g c hm A f hcov hcov' hs)
        (S := g2cStructure (isZhou_type hm) (isEffective_type hm) _ _ (typeCover h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j)))
        (S' := g2cStructure (isZhou_type hm) (isEffective_type hm) _ _ (typeCover h0 h1 g c hm A hcov hs)) rfl rfl)
      (typeEv h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j)) (typeEv h0 h1 g c hm A hcov hs) := by
  exact isMapOver_equivalenceHomeo _ _ _ _ rfl rfl rfl (toTrivialPSHom _ _ _ _ _) (toTrivialPSHom _ _ _ _ _)
    (toTrivialPSHom_gen_eq _ _ _ _ _ _ _ fun _ => rfl)

end Ev

/-- The chart of the model on the points of `K̂_i`. -/
theorem typeModelChart_total (i : TypeIndex h0 h1 g c hm A) (w : (typeModelUnif h0 h1 g c hm A hcov hs i).K) :
    (typeModelChart h0 h1 g c hm A hcov hs i).toPartialEquiv
        (show (typeModel h0 h1 g c hm A hcov hs).W from ⟨ULift.up i, w⟩) =
      (typeUnifChart h0 h1 g c hm A hcov hs i).toPartialEquiv w :=
  StrongBundleChart.sigmaPush_apply (i := ULift.up i)
    (X := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) => ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.base.O)
    (PX := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) => ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.base.P)
    (Y := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) => ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.K)
    (p := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) => ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.p)
    (typeUnifChart h0 h1 g c hm A hcov hs i) (typeModelUnif h0 h1 g c hm A hcov hs i).B.continuous w

/-- In the charts the map of the fibres is the identity. -/
theorem typeModelMap_fibre (i : TypeIndex h0 h1 g c hm fun i => A (f i)) (q : (A (f i.1)).V.Space)
    (w : (typeModel h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j)).P ⁻¹'
      {typeModelObj h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) i q}) :
    ((typeModelChart h0 h1 g c hm A hcov hs (typeIndexMap h0 h1 g c hm A f i)).toPartialEquiv
        ((SEP.Hom.Φ (typeModelMap h0 h1 g c hm A f hcov hcov' hs)).obj w)).2 =
      ((typeModelChart h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) i).toPartialEquiv w).2 := by
  obtain ⟨⟨k, w⟩, hw⟩ := w
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 hw
  exact congrArg Prod.snd ((typeModelChart_total h0 h1 g c hm A hcov hs (typeIndexMap h0 h1 g c hm A f i) w).trans
    (typeModelChart_total h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) i w).symm)

/-! ## 3. The orientations correspond -/

section Orientation

variable (hJ : IsTame om J)
  (hTD : ∀ (Ψ Ψ' : (goodUniformizers om m δ).Unif) (h : Ψ.1.Trans Ψ'.1),
    ∃ V, TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h V (TD.map Ψ Ψ' h))
  (hA : CoversSmoothPart hJ A) (hA' : CoversSmoothPart hJ fun i => A (f i))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) [Nontrivial E]

local notation "O'" => typeOrientation h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) hJ hTD hA' fun i => hest (f i)
local notation "OO" => typeOrientation h0 h1 g c hm A hcov hs hJ hTD hA hest
local notation "ΨΨ" => typeModelMap h0 h1 g c hm A f hcov hcov' hs
local notation "hΨΨ" => equivalences_typeModelMap h0 h1 g c hm A f hcov hcov' hs

set_option maxHeartbeats 1600000 in -- the two models are unfolded several times
/-- **The orientations correspond at the points at which they are the complex ones.** -/
theorem typeOrientation_eq_pullOr (i : OrientedIndex h0 h1 g c hm fun i => A (f i))
    {x : (typeModel h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j)).Obj}
    (hx : x ∈ (typeModelChart h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) i.1).φ.source)
    (hS : (typeModelChart h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) i.1).φ x ∈
      typeOrientedSet h0 h1 g c hm (fun i => A (f i)) i.1 hJ)
    (hxs : x ∈ (typeModel h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j)).X.PObj.smoothSet) :
    (O').o x hxs = (sbe hΨΨ).pullOr (O').hF (OO).hF
      (eq_pullback_of_comm hΨΨ (O').hF.1.1.1 (OO).hF.1.1.1 (typeModelMap_typeDbar h0 h1 g c hm A f hcov hcov' hs))
      (O').hsec (OO).hsec (OO).o x hxs := by
  obtain ⟨q, rfl⟩ := exists_of_mem_source_typeModelChart h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) hx
  let i' : OrientedIndex h0 h1 g c hm A := ⟨typeIndexMap h0 h1 g c hm A f i.1, i.2⟩
  have hx' := mem_source_typeModelChart h0 h1 g c hm A hcov hs i'.1 q
  have hxs' := (sbe hΨΨ).smooth_obj hxs
  have e := typeModelChart_apply h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) i.1 q
  have e' := typeModelChart_apply h0 h1 g c hm A hcov hs i'.1 q
  have hS' : (typeModelChart h0 h1 g c hm A hcov hs i'.1).φ (typeModelObj h0 h1 g c hm A hcov hs i'.1 q) ∈
      typeOrientedSet h0 h1 g c hm A i'.1 hJ := by rw [e']; rw [e] at hS; exact hS
  have c1 := typeOrientation_isComplexAt h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) hJ hTD hA'
    (fun i => hest (f i)) i _ hx hxs hS
  have c2 := typeOrientation_isComplexAt h0 h1 g c hm A hcov hs hJ hTD hA hest i' _ hx' hxs' hS'
  have ez : p1okZ (typeModelChart h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) i.1) hx hxs =
      p1okZ (typeModelChart h0 h1 g c hm A hcov hs i'.1) hx' hxs' :=
    (A (f i.1.1)).D.ParSp.toBase_injective 1 ((p1okZ_spec _ hx hxs).trans ((e.trans e'.symm).trans (p1okZ_spec _ hx' hxs').symm))
  have m1 : (A (f i.1.1)).D.ParSp.toBase 1 (p1okZ (typeModelChart h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) i.1)
      hx hxs) ∈ (A (f i.1.1)).D.ParSp.smooth := by
    have h := (MPolyfold.mem_smoothSet_iff (typeModelChart h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) i.1).isChart
      hx).1 hxs
    rw [← p1okZ_spec _ hx hxs] at h
    exact h
  have m2 := m1
  rw [ez] at m2
  have n1 : IsEmpty (A (f i.1.1)).α.dom.nodes := i.2.1
  have j1 : ∀ v ∈ (A (f i.1.1)).D.ParSp.smooth, (typeComplexField h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j))
      i.1 hJ (O').hF.2.isScSmooth).J (p1okZ _ hx hxs) v ∈ (A (f i.1.1)).D.ParSp.smooth := fun v hv =>
    typeComplexField_smooth h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) i.1 hJ _
      (ComplexField.z_mem hx hxs hS) m1 hv
  have j2 : ∀ v ∈ (A (f i.1.1)).D.ParSp.smooth, (typeComplexField h0 h1 g c hm A hcov hs
      i'.1 hJ (OO).hF.2.isScSmooth).J (p1okZ _ hx' hxs') v ∈ (A (f i.1.1)).D.ParSp.smooth := fun v hv =>
    typeComplexField_smooth h0 h1 g c hm A hcov hs i'.1 hJ _ (ComplexField.z_mem hx' hxs' hS') m2 hv
  have a1 : IsSc1 univ (ContinuousLinearEquiv.refl ℝ ((A (f i.1.1)).D.ParSp 0)) := ⟨_, isSc1With_id univ⟩
  have a2 : ∀ z v, scDeriv univ (ContinuousLinearEquiv.refl ℝ ((A (f i.1.1)).D.ParSp 0)) z v = v := fun z v =>
    congrArg (fun T : (A (f i.1.1)).D.ParSp 0 →L[ℝ] (A (f i.1.1)).D.ParSp 0 => T v)
      (scDeriv_scOperator (ScOperator.id (A (f i.1.1)).D.ParSp) isOpen_univ (z := z) trivial)
  have a3 : ∀ y ∈ (typeModelChart h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) i.1).φ.source,
      (typeModelChart h0 h1 g c hm A hcov hs i'.1).φ ((SEP.Hom.ϕ ΨΨ).obj y) =
        (typeModelChart h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) i.1).φ y := by
    intro y hy
    obtain ⟨q, rfl⟩ := exists_of_mem_source_typeModelChart h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) hy
    exact (typeModelChart_apply h0 h1 g c hm A hcov hs i'.1 q).trans
      (typeModelChart_apply h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) i.1 q).symm
  have a5 : ∀ v, (typeComplexField h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j))
      i.1 hJ (O').hF.2.isScSmooth).J (p1okZ _ hx hxs) v = (typeComplexField h0 h1 g c hm A hcov hs
      i'.1 hJ (OO).hF.2.isScSmooth).J (p1okZ _ hx' hxs') v := fun v =>
    congrArg (fun z => (A (f i.1.1)).D.tangentJ hJ ((A (f i.1.1)).D.ParSp.toBase 1 z) v) ez
  exact eq_pullOr_of_isComplexAt_of_linear (sbe hΨΨ) (O').hF (OO).hF _ (O').hsec (OO).hsec hxs hxs' _ _ hx hx' _ _ hS hS'
    j1 j2 (A := ContinuousLinearEquiv.refl ℝ _) a1 a2 a3 (G := ContinuousLinearEquiv.refl ℝ _)
    (typeModelMap_fibre h0 h1 g c hm A f hcov hcov' hs i.1 q) (fun _ => rfl) a5 c1 c2

/-- **The data of a covering subfamily and of the whole family are equivalent**: the inclusion of the models is a strong bundle
equivalence under which the sections `∂̄_J` and their orientations correspond. -/
def subfamilyEquivalence : OrientedEquivalence O' OO where
  Ψ := ΨΨ
  isEquivalence := hΨΨ
  comm := typeModelMap_typeDbar h0 h1 g c hm A f hcov hcov' hs
  R := typeSmoothPart h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j)
  T := {x | ∃ i : OrientedIndex h0 h1 g c hm fun i => A (f i),
    x ∈ (typeModelChart h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) i.1).φ.source ∧
    (typeModelChart h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) i.1).φ x ∈
      typeOrientedSet h0 h1 g c hm (fun i => A (f i)) i.1 hJ}
  thin := isThin_typeSmoothPart h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j)
  meets x hx hxs := by
    obtain ⟨i, h2, h3, z, σ, h4, h5, h6, h7⟩ := exists_mor_of_coversSmoothPart h0 h1 g c hm (fun i => A (f i)) hcov'
      (fun i j => hs (f i) (f j)) hJ hA' hx hxs
    exact ⟨σ, ⟨⟨i, h2, h3⟩, h4 ▸ h6, h4 ▸ h7⟩, h5⟩
  orientation x hx hxs := let ⟨i, h2, h3⟩ := hx
    typeOrientation_eq_pullOr h0 h1 g c hm A f hcov hcov' hs hJ hTD hA hA' hest i h2 h3 hxs

variable [CompactSpace Q]

/-- **The integrals for a covering subfamily and for the whole family agree**, positive index. -/
theorem integral_typeEv_eq_of_subfamily (hcs : (typeCRSection h0 h1 g c hm A hcov hs hest).1.HasCompactSolutionSet) {k : ℕ}
    (hI : CanonicalInput_all OO (k + 1)) {P' : OrientedPerturbation
      (typeCRSection h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) fun i => hest (f i)).1 k}
    {P : OrientedPerturbation (typeCRSection h0 h1 g c hm A hcov hs hest).1 k}
    (hP' : P' ∈ admissiblePerturbations O' k) (hP : P ∈ admissiblePerturbations OO k)
    {τ : ScForm (powClass E Q m) (k + 1)} (hτ : ScForm.d τ = 0) :
    P'.integral ((typeEv h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j)).pullback (k + 1) τ) =
      P.integral ((typeEv h0 h1 g c hm A hcov hs).pullback (k + 1) τ) :=
  (subfamilyEquivalence h0 h1 g c hm A f hcov hcov' hs hJ hTD hA hA' hest).integral_pullback_eq
    (type_bump h0 h1 g c hm A hcov hs) (type_boundary h0 h1 g c hm A hcov hs) hcs hI hP' hP
    (isMapOver_typeEv h0 h1 g c hm A f hcov hcov' hs) hτ

/-- **The counts for a covering subfamily and for the whole family agree**, index `0`. -/
theorem count_typeEv_eq_of_subfamily (hcs : (typeCRSection h0 h1 g c hm A hcov hs hest).1.HasCompactSolutionSet)
    (hI : CanonicalInput_all OO 0) {P' : PointOrientedPerturbation
      (typeCRSection h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) fun i => hest (f i)).1}
    {P : PointOrientedPerturbation (typeCRSection h0 h1 g c hm A hcov hs hest).1}
    (hP' : P' ∈ admissiblePointPerturbations O') (hP : P ∈ admissiblePointPerturbations OO)
    {τ : ScForm (powClass E Q m) 0} (hτ : ScForm.d τ = 0) :
    P'.count ((typeEv h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j)).pullback 0 τ) =
      P.count ((typeEv h0 h1 g c hm A hcov hs).pullback 0 τ) :=
  (subfamilyEquivalence h0 h1 g c hm A f hcov hcov' hs hJ hTD hA hA' hest).count_pullback_eq
    (type_bump h0 h1 g c hm A hcov hs) (type_boundary h0 h1 g c hm A hcov hs) hcs hI hP' hP
    (isMapOver_typeEv h0 h1 g c hm A f hcov hcov' hs) hτ

end Orientation

end GWMemoir.General
