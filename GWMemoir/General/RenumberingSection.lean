import GWMemoir.General.RenumberingFamilies
import GWMemoir.General.OrientationNaturalRenumbering

/-!
# The numbering of the marked points: the Cauchy–Riemann sections correspond

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (the symmetry of the invariants in the
marked points), Theorems 1.10–1.12, §3.6.

A permutation `σ` of `{1, …, m}` maps the space `Z_{g,m,A}` onto itself, `[α] ↦ [α^σ]`.  In the models given by lifted charts `A_i` and
`A_i^σ` it is the strong bundle equivalence `(i, q, ξ) ↦ (i, q, ξ)`, `(q, Φ, q') ↦ (q, Φ^σ, q')`, and it carries the section `∂̄_J` to the
section `∂̄_J`.

## Main definitions and results

* **`hasInvariants_permutedMap`**: genus and class do not depend on the numbering;
* `permutedModelMap`, **`equivalences_permutedModelMap`**: the functor between the models of type `(g, A)`;
* **`permutedModelMap_typeDbar`**: it carries `∂̄_J` to `∂̄_J`;
* `permutedModelMap_obj`, `permutedModelMap_fibre`: it is the identity on the parameters and on the forms;
* **`renumberingFunctor`**: the term of `RenumberingFunctor`.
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

open GoodData GoodData.UniformizingDomain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} (σ : Equiv.Perm (Fin m)) {J : AlmostComplexStructure E Q}

/-! ## 1. The type of the stable maps -/

/-- **Genus and class do not depend on the numbering of the marked points.** -/
theorem hasInvariants_permutedMap {d : ℝ} (h0 : 0 < d) (h1 : d < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
    (α : StableMap om m 3 d) : HasInvariants h0 h1 g c (permutedMap σ α) ↔ HasInvariants h0 h1 g c α := Iff.rfl

variable (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData} {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om m δ J)

theorem mem_typeObj_permuted (B : LiftedChart om m δ J) (x : B.V.Space) :
    (permutedChart σ B).unif.obj (permutedPoint σ B x) ∈ typeObj om m h0 h1 g c ↔ B.unif.obj x ∈ typeObj om m h0 h1 g c := by
  rw [show (permutedChart σ B).unif.obj (permutedPoint σ B x) = permutedObj σ (B.unif.obj x) from
    obj_domainPoint σ (permutedChart σ B).hT B.V x]
  exact hasInvariants_permutedMap σ h0 h1 g c (B.unif.obj x).1

/-- The lifted charts `A_i` and `A_i^σ` have the same type. -/
theorem typeObj_permutedChart (i : κ) :
    (∀ q, (liftedLU hm A i).obj q ∈ typeObj om m h0 h1 g c) ↔
      ∀ q, (liftedLU hm (fun i => permutedChart σ (A i)) i).obj q ∈ typeObj om m h0 h1 g c :=
  ⟨fun h q => by
    obtain ⟨x, rfl⟩ := (bijective_permutedPoint σ (A i)).2 q
    exact (mem_typeObj_permuted σ h0 h1 g c (A i) x).2 (h x),
    fun h x => (mem_typeObj_permuted σ h0 h1 g c (A i) x).1 (h (permutedPoint σ (A i) x))⟩

/-! ## 2. The values of the section -/

section Domain

variable {α : StableMap om m 3 (δ 0)} {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {hT : SmallDiskStructure.TorusConstituents α.dom} (hTσ : SmallDiskStructure.TorusConstituents (permutedMap σ α).dom)
  (V : D.UniformizingDomain o hβ hT) (hU : D.IsShort J)

private theorem total_ext' {V : D.UniformizingDomain o hβ hT} {k k' : V.Total J} (h : V.proj J k = V.proj J k') (h' : k.down.1.2 = k'.down.1.2) :
    k = k' :=
  ULift.ext _ _ (Subtype.ext (Prod.ext (congrArg (fun x : V.Space => x.down.1) h) h'))

private theorem down_point (x : V.Space) :
    (domainPoint σ hTσ V x).down.1 = (show (permutedData σ D).ParSp 0 from x.down.1) := rfl

private theorem fill_point (x : V.Space) :
    fill (D := permutedData σ D) hβ (isShort_permuted σ D J hU) (domainPoint σ hTσ V x).down.1 = permutedForms σ D J 0 (fill hβ hU x.down.1) :=
  Eq.trans (congrArg (fill (D := permutedData σ D) hβ (isShort_permuted σ D J hU)) (down_point σ hTσ V x))
    (fill_permuted σ hU ((D.mem_params_iff_fillDom o hβ).1 x.down.2.1).1)

private theorem lift_snd (x : V.Space) : ((V.bundleData J).lift x (V.crVal hU x)).down.1.2 = fill hβ hU x.down.1 := rfl

private theorem renumbering_snd (k : V.Total J) : (bundleRenumbering σ J hTσ V k).down.1.2 = permutedForms σ D J 0 k.down.1.2 := rfl

theorem bundleRenumbering_lift_crVal (x : V.Space) :
    bundleRenumbering σ J hTσ V ((V.bundleData J).lift x (V.crVal hU x)) =
      ((permutedDomain σ hTσ V).bundleData J).lift (domainPoint σ hTσ V x)
        ((permutedDomain σ hTσ V).crVal (isShort_permuted σ D J hU) (domainPoint σ hTσ V x)) := by
  refine total_ext' (proj_bundleRenumbering σ J hTσ V _) ?_
  refine (renumbering_snd σ hTσ V _).trans ((congrArg _ (lift_snd V hU x)).trans ?_)
  exact (fill_point σ hTσ V hU x).symm.trans (lift_snd (permutedDomain σ hTσ V) (isShort_permuted σ D J hU) (domainPoint σ hTσ V x)).symm

end Domain

/-- **The sections `q ↦ (q, f̂(q))` for `A` and `A^σ` correspond.** -/
theorem bundleRenumbering_crVal (B : LiftedChart om m δ J) (x : B.V.Space) :
    bundleRenumbering σ J (permutedChart σ B).hT B.V (B.data.lift x (B.crVal x)) =
      (permutedChart σ B).data.lift (permutedPoint σ B x) ((permutedChart σ B).crVal (permutedPoint σ B x)) :=
  bundleRenumbering_lift_crVal σ (permutedChart σ B).hT B.V B.short x

/-! ## 3. The functor -/

variable (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hcov' : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (permutedChart σ (A i)).V.Space),
    Nonempty (StableMap.Iso γ (fam (permutedChart σ (A i)).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A) (hs' : LiftedTransitionsSmooth TD fun i => permutedChart σ (A i))
  (hG : ∀ (Ψ Ψ' : (goodUniformizers om m δ).Unif) (h : Ψ.1.Trans Ψ'.1),
    ∃ S, TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h S (TD.map Ψ Ψ' h))

/-- The isomorphism between the families of the charts `A_i` and `A_i^σ` of type `(g, A)`. -/
def permutedTypeIso : FamilyIso (typeT (h0 := h0) (h1 := h1) (g := g) (c := c) hm A) (typeT hm fun i => permutedChart σ (A i))
    (typeConstruction hm h0 h1 g c) (typeLU_mem hm A) (typeLU_mem hm fun i => permutedChart σ (A i)) :=
  (renumberingIso σ hm A hG).restrict (isOpen_typeObj hm) (typeObj_permutedChart σ h0 h1 g c hm A)

/-- **The functor between the models** for the charts `A_i` and `A_i^σ`: `(i, q, ξ) ↦ (i, q, ξ)`, `(q, Φ, q') ↦ (q, Φ^σ, q')`. -/
def permutedModelMap : typeModel h0 h1 g c hm A hcov hs ⟶ typeModel h0 h1 g c hm (fun i => permutedChart σ (A i)) hcov' hs' :=
  (permutedTypeIso σ h0 h1 g c hm A hG).modelMap (type_cov hm A hcov) (type_cov hm (fun i => permutedChart σ (A i)) hcov')
    (type_trans hm A hs) (type_trans hm (fun i => permutedChart σ (A i)) hs')

/-- **It is a strong bundle equivalence.** -/
theorem equivalences_permutedModelMap : SEP.equivalences (permutedModelMap σ h0 h1 g c hm A hcov hcov' hs hs' hG) :=
  (permutedTypeIso σ h0 h1 g c hm A hG).equivalences_modelMap (type_cov hm A hcov) (type_cov hm (fun i => permutedChart σ (A i)) hcov')
    (type_trans hm A hs) (type_trans hm (fun i => permutedChart σ (A i)) hs')

/-- On the points of the family `i` the functor is `q ↦ q`. -/
theorem permutedModelMap_obj (i : TypeIndex h0 h1 g c hm A) (q : (A i.1).V.Space) :
    (SEP.Hom.ϕ (permutedModelMap σ h0 h1 g c hm A hcov hcov' hs hs' hG)).obj (typeModelObj h0 h1 g c hm A hcov hs i q) =
      typeModelObj h0 h1 g c hm (fun i => permutedChart σ (A i)) hcov' hs' ⟨i.1, (typeObj_permutedChart σ h0 h1 g c hm A i.1).1 i.2⟩
        (permutedPoint σ (A i.1) q) := rfl

/-- On the points of `K̂_i` the functor is `(q, ξ) ↦ (q, ξ)`. -/
theorem permutedModelMap_total (i : TypeIndex h0 h1 g c hm A) (w : (A i.1).V.Total J) :
    (SEP.Hom.Φ (permutedModelMap σ h0 h1 g c hm A hcov hcov' hs hs' hG)).obj
        (show (typeModel h0 h1 g c hm A hcov hs).W from ⟨ULift.up i, w⟩) =
      (show (typeModel h0 h1 g c hm (fun i => permutedChart σ (A i)) hcov' hs').W from
        ⟨ULift.up ⟨i.1, (typeObj_permutedChart σ h0 h1 g c hm A i.1).1 i.2⟩,
          bundleRenumbering σ J (permutedChart σ (A i.1)).hT (A i.1).V w⟩) := rfl

/-- The section `∂̄_J` on the points of the family `i`. -/
theorem typeDbar_apply (i : TypeIndex h0 h1 g c hm A) (q : (A i.1).V.Space) :
    typeDbar h0 h1 g c hm A hcov hs (typeModelObj h0 h1 g c hm A hcov hs i q) =
      (show (typeModel h0 h1 g c hm A hcov hs).W from ⟨ULift.up i, (A i.1).data.lift q ((A i.1).crVal q)⟩) := by
  have e1 := g2cDbar_eq_pieces (Fb := typeBundleUniformizers h0 h1 g c hm A hcov hs)
    (h339 := type_proposition_3_39 h0 h1 g c hm A hcov hs) (ιV := typeRep h0 h1 g c hm A hcov hs)
    (hd := typeRep_dbarInDom h0 h1 g c hm A hcov hs) (c := typeCover h0 h1 g c hm A hcov hs)
  have e2 := g2cPiece_eq (type_cov hm A hcov) (typeT hm A) (typeConstruction hm h0 h1 g c) (typeLU_mem hm A)
    (type_trans hm A hs) (typeSec hm A) 2 (δ 0) (ULift.up i)
  exact (congrFun e1 ⟨ULift.up i, q⟩).trans (congrArg (Sigma.mk (ULift.up i)) (congrFun e2 q))

/-- **The sections `∂̄_J` correspond.** -/
theorem permutedModelMap_typeDbar (x : (typeModel h0 h1 g c hm A hcov hs).Obj) :
    (SEP.Hom.Φ (permutedModelMap σ h0 h1 g c hm A hcov hcov' hs hs' hG)).obj (typeDbar h0 h1 g c hm A hcov hs x) =
      typeDbar h0 h1 g c hm (fun i => permutedChart σ (A i)) hcov' hs'
        ((SEP.Hom.ϕ (permutedModelMap σ h0 h1 g c hm A hcov hcov' hs hs' hG)).obj x) := by
  obtain ⟨⟨i⟩, q⟩ := x
  refine (congrArg (SEP.Hom.Φ (permutedModelMap σ h0 h1 g c hm A hcov hcov' hs hs' hG)).obj
    (typeDbar_apply h0 h1 g c hm A hcov hs i q)).trans ?_
  refine Eq.trans ?_ (typeDbar_apply h0 h1 g c hm (fun i => permutedChart σ (A i)) hcov' hs'
    ⟨i.1, (typeObj_permutedChart σ h0 h1 g c hm A i.1).1 i.2⟩ (permutedPoint σ (A i.1) q)).symm
  refine (permutedModelMap_total σ h0 h1 g c hm A hcov hcov' hs hs' hG i _).trans ?_
  exact congrArg (Sigma.mk (β := fun j : ULift.{1} (TypeIndex h0 h1 g c hm fun i => permutedChart σ (A i)) =>
    ((typeCover h0 h1 g c hm (fun i => permutedChart σ (A i)) hcov' hs').Ψ j).1.K)
      (ULift.up ⟨i.1, (typeObj_permutedChart σ h0 h1 g c hm A i.1).1 i.2⟩)) (bundleRenumbering_crVal σ (A i.1) q)

/-- **In the charts the map of the fibres is `ξ ↦ ξ`.** -/
theorem permutedModelMap_fibre (i : TypeIndex h0 h1 g c hm A) (q : (A i.1).V.Space)
    (w : (typeModel h0 h1 g c hm A hcov hs).P ⁻¹' {typeModelObj h0 h1 g c hm A hcov hs i q}) :
    ((typeModelChart h0 h1 g c hm (fun i => permutedChart σ (A i)) hcov' hs'
        ⟨i.1, (typeObj_permutedChart σ h0 h1 g c hm A i.1).1 i.2⟩).toPartialEquiv
          ((SEP.Hom.Φ (permutedModelMap σ h0 h1 g c hm A hcov hcov' hs hs' hG)).obj w)).2 =
      permutedForms σ (A i.1).D J 0 ((typeModelChart h0 h1 g c hm A hcov hs i).toPartialEquiv w).2 := by
  obtain ⟨⟨k, w⟩, hw⟩ := w
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 hw
  have e1 := congrArg Prod.snd (typeModelChart_total h0 h1 g c hm (fun i => permutedChart σ (A i)) hcov' hs'
    ⟨i.1, (typeObj_permutedChart σ h0 h1 g c hm A i.1).1 i.2⟩ (bundleRenumbering σ J (permutedChart σ (A i.1)).hT (A i.1).V w))
  have e2 := congrArg Prod.snd (typeModelChart_total h0 h1 g c hm A hcov hs i w)
  exact e1.trans (congrArg (permutedForms σ (A i.1).D J 0) e2.symm)

/-- **The renumbering `Z_{g,m,A} → Z_{g,m,A}`** as a strong bundle equivalence between the models for the charts `A_i` and `A_i^σ`. -/
def renumberingFunctor : RenumberingFunctor σ h0 h1 g c hm A hcov hcov' hs hs' where
  hι i := (typeObj_permutedChart σ h0 h1 g c hm A i.1).1 i.2
  Ψ := permutedModelMap σ h0 h1 g c hm A hcov hcov' hs hs' hG
  isEquivalence := equivalences_permutedModelMap σ h0 h1 g c hm A hcov hcov' hs hs' hG
  comm := permutedModelMap_typeDbar σ h0 h1 g c hm A hcov hcov' hs hs' hG
  obj := permutedModelMap_obj σ h0 h1 g c hm A hcov hcov' hs hs' hG
  fibre := permutedModelMap_fibre σ h0 h1 g c hm A hcov hcov' hs hs' hG

end GWMemoir.General
