import GWMemoir.General.ModuliRenumberingDomains
import GWMemoir.General.Theorem112Stabilization
import GWMemoir.General.OrientationNaturalRenumbering

/-!
# The map `γ : Z_{g,m,A} → M̄_{g,m}` and the numbering of the marked points

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.8 and 1.12.

A permutation `σ` of `{1, …, m}` acts on `Z_{g,m,A}` and on `M̄_{g,m}` by `R_σ`, the renumbering of the marked points.  Since the
stabilization of a surface does not depend on the numbering, `γ ∘ R_σ = R_σ ∘ γ`.  For the forms this is proved on the models: a good
uniformizing family with data `D` and a chart `(F', μ, E)` for the stabilization has the family of `D^σ` with the chart `(F'^σ, μ, E)`
as its image, with the same parameters, and the functors of the models commute on the objects.

* `permutedStabilizationChart`, `StabilizationFamily.permuted`: the family of `D^σ` with its chart for the stabilization;
* `TypeStabilizationFamily`, `stabilizationDomains`: the covering of `Z_{g,m,A}` by all these families;
* `gammaLift`: the functor of the models over `γ`; `gammaLift_renumbering`: it commutes with `R_σ`;
* **`isPullback_typeGamma`**: the form `γ^*β` on this model;
* **`formOnDomains_typeGamma`**: `γ^*(R_σ^*β) = R_σ^*(γ^*β)` on the model of all good uniformizing families;
* `toStructure_typeBase`: the forms on the models of the lifted families `A_i`;
* **`isFormMap_typeGamma`**: under an equivalence of the models for `A_i` and `A_i^σ` over the identity of the parameters the forms
  `γ^*(R_σ^*β)` and `γ^*β` correspond.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GCT GroupoidStr
open Polyfold.StrongPolyfoldBundle Polyfold.SBLocalization Polyfold.StrongPolyfoldBundleStructure Polyfold.GCT.VectorBundle CategoryTheory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain NodalSurface MarkedSurface

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} (σ : Equiv.Perm (Fin m))

/-- **Corresponding forms under a strong bundle equivalence**: `ω'` corresponds to `ω` if the representative of `ω` is the pull-back of the
representative of `ω'` by the functor of the base. -/
theorem isFormMap_equivalenceHomeo {Y Z Y' Z' : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace Y'] [TopologicalSpace Z']
    {p : Y → Z} {p' : Y' → Z'} (S : StrongPolyfoldBundleStructure p) (S' : StrongPolyfoldBundleStructure p') (Ψ : S.A ⟶ S'.A)
    (hΨ : SEP.equivalences Ψ) {b : StrongPolyfoldBundle p} {b' : StrongPolyfoldBundle p'} (hS : ⟦S⟧ = b) (hS' : ⟦S'⟧ = b')
    (hc : (equivalenceHomeo S S' Ψ hΨ).bundleMap b = b') {k : ℕ} (θ : PolyfoldClass.ScForm b.polyfold k)
    (θ' : PolyfoldClass.ScForm b'.polyfold k)
    (h : EP.epFormsInftyPullback (A := S.toPolyfoldStructure.X) (B := S'.toPolyfoldStructure.X) (SEP.Hom.ϕ Ψ) k
      (PolyfoldClass.ScForm.toStructure S'.toPolyfoldStructure (toPolyfoldStructure_mem hS') θ') =
        PolyfoldClass.ScForm.toStructure S.toPolyfoldStructure (toPolyfoldStructure_mem hS) θ) :
    BundleHomeo.IsFormMap hc S hS θ θ' :=
  (toStructure_eq_pullback (p := ((equivalenceHomeo S S' Ψ hΨ).structureMap S).toPolyfoldStructure) (q := S'.toPolyfoldStructure)
    (BundleHomeo.toPolyfoldStructure_map_mem hc hS) (toPolyfoldStructure_mem hS') (F := SEP.Hom.ϕ Ψ) (sbe hΨ).isEquivalence_base
    (fun _ => equivalenceHomeo_base S S' Ψ hΨ _) θ').trans h

/-! ## 1. The charts for the stabilization -/

private lemma finite_marks_orderedSurf {L : Type} {α : MarkedSurface L} (G : GluingData α) (P : Fin m → α.X.S) (κ : GluingProfile)
    (o : G.family.O) : (orderedSurf G P κ o).marks.Finite :=
  finite_iUnion fun l => (finite_singleton (P l)).image _

section Chart

variable {α : StableMap om m 3 (δ 0)} (D : GoodData α)

set_option maxHeartbeats 1600000 in
/-- **The chart for the stabilization in the other numbering**: the family `F'^σ` with the same maps `μ` and `E`. -/
def permutedStabilizationChart (C : StabilizationChart D.family.toGluingData (α.dom.marked : Fin m → α.dom.S)) :
    StabilizationChart (permutedData σ D).family.toGluingData ((permutedMap σ α).dom.marked : Fin m → (permutedMap σ α).dom.S) where
  γ := C.γ.permuted σ
  F' := C.F'.permuted σ
  universal := C.universal.permuted σ
  μ := C.μ
  E := C.E
  smooth := C.smooth
  stab := C.stab.mono fun o h => h.relabel (finite_marks_orderedSurf _ _ _ o) σ
  cont := C.cont

end Chart

variable [T2Space Q]

namespace StabilizationFamily

/-- The good uniformizing family of a `StabilizationFamily`. -/
def toDomain (B : StabilizationFamily om m δ) : GoodDomain om m δ := ⟨B.α, B.D, B.within, B.o, B.β, B.hβ, B.hT, B.V⟩

set_option maxHeartbeats 1600000 in -- the good data are unfolded
/-- **The good uniformizing family of `D^σ` with its chart for the stabilization.** -/
def permuted (B : StabilizationFamily om m δ) : StabilizationFamily om m δ where
  α := (B.toDomain.permuted σ).α
  D := (B.toDomain.permuted σ).D
  within := (B.toDomain.permuted σ).within
  o := (B.toDomain.permuted σ).o
  β := B.β
  hβ := B.hβ
  hT := (B.toDomain.permuted σ).hT
  V := (B.toDomain.permuted σ).V
  chart := permutedStabilizationChart σ B.D B.chart
  good q hq := (B.good (unpermutedPar σ (D := B.D) (o := B.o) (hβ := B.hβ) q) hq).mono fun o h =>
    ⟨h.1, h.2.1.relabel (finite_marks_orderedSurf _ _ _ o) σ, h.2.2⟩

theorem toDomain_permuted (B : StabilizationFamily om m δ) : (B.permuted σ).toDomain = B.toDomain.permuted σ := rfl

end StabilizationFamily

/-! ## 2. The covering of `Z_{g,m,A}` by all these families -/

variable {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  (hTD : ∀ (Ψ Ψ' : (goodUniformizers om m δ).Unif) (h : Ψ.1.Trans Ψ'.1),
    ∃ V, TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h V (TD.map Ψ Ψ' h))
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))

variable (om m) in
/-- The families of stable maps of type `(g, A)` with a chart for the stabilization of the domains. -/
structure TypeStabilizationFamily : Type 1 extends StabilizationFamily om m δ where
  mem : ∀ q, (uniformizer V).obj q ∈ typeObj om m h0 h1 g c

namespace TypeStabilizationFamily

variable {h0 h1 g c} (B : TypeStabilizationFamily om m h0 h1 g c)

/-- The good uniformizing family. -/
def toTypeDomain : TypeDomain om m h0 h1 g c := ⟨B.toStabilizationFamily.toDomain, B.mem⟩

/-- The family of `D^σ`. -/
def permuted : TypeStabilizationFamily om m h0 h1 g c := ⟨B.toStabilizationFamily.permuted σ, (B.toTypeDomain.permuted σ).mem⟩

theorem toTypeDomain_permuted : (B.permuted σ).toTypeDomain = B.toTypeDomain.permuted σ := rfl

/-- The universal family of the chart. -/
def toTypeFamily : TypeFamily g m :=
  ⟨B.chart.γ, B.chart.F', B.chart.universal, fun o =>
    B.toStabilizationFamily.target_mem h0 h1 g c hm (centrePt B.V) (B.mem (centrePt B.V)) (ULift.up o)⟩

theorem toTypeFamily_permuted : (B.permuted σ).toTypeFamily hm = (B.toTypeFamily hm).permuted σ := rfl

end TypeStabilizationFamily

variable {h0 h1 g c} (S : StabilizationCover om m h0 h1 g c)

/-- The members of a covering `S` are families of type `(g, A)`. -/
def StabilizationCover.toFamily (a : typeObj om m h0 h1 g c) : TypeStabilizationFamily om m h0 h1 g c :=
  ⟨S.fam a, (S.fam a).obj_mem h0 h1 g c hm (S.pt a) (S.pt_mem h0 h1 g c a)⟩

/-- The families as uniformizers of `Z_{g,m,A}`. -/
abbrev stabilizationUnif (B : TypeStabilizationFamily om m h0 h1 g c) : (typeConstruction hm h0 h1 g c).Unif :=
  B.toTypeDomain.unifOn hm

/-- **The covering of `Z_{g,m,A}` by all families with a chart for the stabilization.** -/
def stabilizationDomains : (typeConstruction hm h0 h1 g c).CoveringFamily where
  ι := TypeStabilizationFamily om m h0 h1 g c
  Ψ := stabilizationUnif hm
  cover := PolyfoldConstruction.IsCoveringFamily.of_comp (σ := S.toFamily hm) (S.covering h0 h1 g c hm).cover

/-- The members of `S` as a covering subfamily. -/
def coverSubfamily : (typeConstruction hm h0 h1 g c).CoveringFamily :=
  subFamily (stabilizationDomains hm S) (S.toFamily hm) (S.covering h0 h1 g c hm).cover

theorem coverSubfamily_eq : coverSubfamily hm S = S.covering h0 h1 g c hm := rfl

/-! ## 3. The functor of the models over `γ` -/

/-- The functor of the stabilization on the stable maps of type `(g, A)`. -/
abbrev typeStabilization : Anafunctor.{1, 1} (typeGCT hm h0 h1 g c).toGroupoidStr
    ((stableCurves_orbifoldData (Fin m) .logarithmic).gctOn (typeCurves g m)).toGroupoidStr :=
  (stabilizationFunctor om m δ).restrict (C := liftedGCT hm) (C' := (stableCurves_orbifoldData (Fin m) .logarithmic).gct)
    (stabilizationFunctor_mem h0 h1 g c)

section Constructions

universe u v

variable {C C' : GCT.{u}} {F : Anafunctor.{u, v} C.toGroupoidStr C'.toGroupoidStr} {S : C.PolyfoldConstruction}
  {S' : C'.PolyfoldConstruction} {ι ι' : Type u} {Ψ : ι → S.Unif}

/-- Local lifts on the whole uniformizers of a family which are compatible with the transitions. -/
def familyLiftOf (l : ∀ i, LocalLift F S' (Ψ i)) (hV : ∀ i q, q ∈ (l i).V) (hl : ∀ i j, (l i).IsContinuous (l j)) :
    FamilyLift F Ψ fun i => (l i).target where
  e := id
  f i := (l i).f
  smooth i := (l i).smooth.mono isOpen_univ fun q _ => hV i q
  s i := (l i).s
  base_s i q := (l i).base_s q (hV i q)
  obj_s i q := (l i).obj_s q (hV i q)
  continuous i j := (hl i j).comp (continuous_id.subtype_mk fun _ => ⟨hV _ _, hV _ _⟩)

/-- Lifts into the members of a subfamily are lifts into the members of the family. -/
def FamilyLift.into {Ψ' : ι' → S'.Unif} {κ : Type u} (j : κ → ι') (G : FamilyLift F Ψ (Ψ' ∘ j)) : FamilyLift F Ψ Ψ' where
  e := j ∘ G.e
  f := G.f
  smooth := G.smooth
  s := G.s
  base_s := G.base_s
  obj_s := G.obj_s
  continuous := G.continuous

/-- The lifts on the members of a subfamily. -/
def FamilyLift.comap {Ψ' : ι' → S'.Unif} {κ : Type u} (j : κ → ι) (G : FamilyLift F Ψ Ψ') : FamilyLift F (Ψ ∘ j) Ψ' where
  e := G.e ∘ j
  f i := G.f (j i)
  smooth i := G.smooth (j i)
  s i := G.s (j i)
  base_s i := G.base_s (j i)
  obj_s i := G.obj_s (j i)
  continuous i i' := G.continuous (j i) (j i')

end Constructions

/-- The local lift of `γ` on a family. -/
def TypeStabilizationFamily.lift (B : TypeStabilizationFamily om m h0 h1 g c) :
    LocalLift (typeStabilization hm) (typeCurvesConstruction g m) (stabilizationUnif hm B) :=
  B.toStabilizationFamily.typeLift h0 h1 g c hm (centrePt B.V) (B.mem (centrePt B.V))

include hTD in
theorem TypeStabilizationFamily.isContinuous_lift (B B' : TypeStabilizationFamily om m h0 h1 g c) :
    (B.lift hm).IsContinuous (B'.lift hm) :=
  B.toStabilizationFamily.isContinuous_typeLift h0 h1 g c hm (centrePt B.V) (B.mem (centrePt B.V)) hTD B'.toStabilizationFamily
    (centrePt B'.V) (B'.mem (centrePt B'.V))

set_option maxHeartbeats 3200000 in -- the uniformizers are unfolded
/-- **The functor of the models over `γ`**: `(B, q) ↦ (F'_B, μ(q))`. -/
def gammaLift : FamilyLift (typeStabilization hm) (stabilizationDomains hm S).Ψ (typeFamilies g m).Ψ :=
  FamilyLift.into (Ψ' := (typeFamilies g m).Ψ) (fun B : TypeStabilizationFamily om m h0 h1 g c => B.toTypeFamily hm)
    (familyLiftOf (Ψ := stabilizationUnif hm) (TypeStabilizationFamily.lift hm) (fun _ _ => mem_univ _)
      (TypeStabilizationFamily.isContinuous_lift hm hTD))

/-- **The functor `R_σ` on the model of these families**: `(B, q) ↦ (B^σ, q)`. -/
def stabilizationRenumbering : FamilyLift (typeMapRenumbering σ hm h0 h1 g c) (stabilizationDomains hm S).Ψ (stabilizationDomains hm S).Ψ where
  e B := B.permuted σ
  f B := (domainRenumbering σ hm hTD h0 h1 g c).f B.toTypeDomain
  smooth B := (domainRenumbering σ hm hTD h0 h1 g c).smooth B.toTypeDomain
  s B := (domainRenumbering σ hm hTD h0 h1 g c).s B.toTypeDomain
  base_s B := (domainRenumbering σ hm hTD h0 h1 g c).base_s B.toTypeDomain
  obj_s B := (domainRenumbering σ hm hTD h0 h1 g c).obj_s B.toTypeDomain
  continuous B B' := (domainRenumbering σ hm hTD h0 h1 g c).continuous B.toTypeDomain B'.toTypeDomain

set_option maxHeartbeats 3200000 in -- the uniformizers are unfolded
/-- **`γ ∘ R_σ = R_σ ∘ γ`** on the objects of the models. -/
theorem gammaLift_renumbering (x : ((typeConstruction hm h0 h1 g c).modelEP (stabilizationDomains hm S).Ψ).Obj) :
    (gammaLift hm hTD S).functor.obj ((stabilizationRenumbering σ hm hTD S).functor.obj x) =
      (typeRenumbering g σ).functor.obj ((gammaLift hm hTD S).functor.obj x) := rfl

/-! ## 4. The forms `γ^*β` on the models -/

section Forms

variable {J : AlmostComplexStructure E Q} {κ : Type} (h3 : 3 ≤ 2 * g + m) (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A) [Nontrivial E] [CompactSpace Q] {k : ℕ}

theorem polyfoldClass_type : ((typeConstruction hm h0 h1 g c).polyfoldClass (isZhou_type hm)).alongHomeo (Homeomorph.refl _) =
    (typePolyfoldBundle h0 h1 g c hm A hcov hs).polyfold :=
  (alongHomeo_refl _).trans (polyfold_bundleOf _ _ _ _).symm

set_option maxHeartbeats 3200000 in -- the uniformizers are unfolded
/-- **The form `γ^*β`** on the model of all families with a chart for the stabilization is the pull-back by the functor `gammaLift`. -/
theorem isPullback_typeGamma (β : PolyfoldClass.ScForm (moduliBarClass .logarithmic g m) k) :
    (gammaLift hm hTD S).IsPullback (c := stabilizationDomains hm S) (c' := typeFamilies g m) (isZhou_type hm) (isZhou_typeCurves g)
      (Homeomorph.refl _) (typeCurvesHomeomorph g m) (polyfoldClass_type hm A hcov hs) rfl
      ((typeGamma h0 h1 g c hm h3 A hcov hs hTD S).pullback k β) β := by
  let F₁ : FamilyLift (typeStabilization hm) (coverSubfamily hm S).Ψ (typeFamilies g m).Ψ := (gammaLift hm hTD S).comap (S.toFamily hm)
  have h := F₁.isPullback_scMapTo (c := coverSubfamily hm S) (c' := typeFamilies g m) (isZhou_type hm) (isZhou_typeCurves g)
    (typeCurvesHomeomorph g m) (c₁ := (typePolyfoldBundle h0 h1 g c hm A hcov hs).polyfold) (polyfold_bundleOf _ _ _ _).symm
    ((stableCurves_orbifoldData (Fin m) .logarithmic).covering_on (isOpen_typeCurves (m := m) g)
      (exists_unif_curvesIn (hasUniversalFamilies (Fin m) .logarithmic) (isOpen_typeSet_moduli g fun _ => 1))).some
    (fun _ => mem_univ _) (fun x x' => F₁.isContinuous_localLift x.1 x'.1) (stabilizationClass_base h0 h1 g c hm h3) β
  exact (FamilyLift.isPullback_subFamily_iff (c := stabilizationDomains hm S) (c' := typeFamilies g m) (gammaLift hm hTD S)
    (S.toFamily hm) (S.covering h0 h1 g c hm).cover id (typeFamilies g m).cover F₁ (fun _ => rfl) _ β).1 h

/-- The form on the model of all good uniformizing families of type `(g, A)`. -/
abbrev formOnDomains (θ : PolyfoldClass.ScForm (typePolyfoldBundle h0 h1 g c hm A hcov hs).polyfold k) :
    ((typeConstruction hm h0 h1 g c).modelEP (typeDomains hm h0 h1 g c).Ψ).epFormsInfty k :=
  formOn (isZhou_type hm) (Homeomorph.refl _) (polyfoldClass_type hm A hcov hs) (typeDomains hm h0 h1 g c) θ

/-- The inclusion of the families with a chart for the stabilization. -/
abbrev domainInclusion : EpFunctor ((typeConstruction hm h0 h1 g c).modelEP (stabilizationDomains hm S).Ψ).X
    ((typeConstruction hm h0 h1 g c).modelEP (typeDomains hm h0 h1 g c).Ψ).X :=
  (typeConstruction hm h0 h1 g c).modelMap (typeDomains hm h0 h1 g c).Ψ TypeStabilizationFamily.toTypeDomain

set_option maxHeartbeats 3200000 in -- the uniformizers are unfolded
theorem formOnDomains_inclusion (θ : PolyfoldClass.ScForm (typePolyfoldBundle h0 h1 g c hm A hcov hs).polyfold k) :
    formOn (isZhou_type hm) (Homeomorph.refl _) (polyfoldClass_type hm A hcov hs) (stabilizationDomains hm S) θ =
      EP.epFormsInftyPullback (domainInclusion hm S) k (formOnDomains hm A hcov hs θ) :=
  formOn_subFamily (isZhou_type hm) (Homeomorph.refl _) (polyfoldClass_type hm A hcov hs) (typeDomains hm h0 h1 g c)
    TypeStabilizationFamily.toTypeDomain (stabilizationDomains hm S).cover θ

variable {κ' : Type} (A' : κ' → LiftedChart om m δ J)
  (hcov' : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ') (x : (A' i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A' i).hT (par x))))
  (hs' : LiftedTransitionsSmooth TD A')

set_option maxHeartbeats 3200000 in -- the uniformizers are unfolded
/-- **`γ^*(R_σ^*β) = R_σ^*(γ^*β)`** on the model of all good uniformizing families: the form `γ^*(R_σ^*β)` is the pull-back of the form
`γ^*β` by the functor `(D, q) ↦ (D^σ, q)`. -/
theorem formOnDomains_typeGamma (β : PolyfoldClass.ScForm (moduliBarClass .logarithmic g m) k) :
    formOnDomains hm A hcov hs ((typeGamma h0 h1 g c hm h3 A hcov hs hTD S).pullback k ((moduliRenumbering g σ).pullback k β)) =
      EP.epFormsInftyPullback (domainRenumbering σ hm hTD h0 h1 g c).functor k
        (formOnDomains hm A' hcov' hs' ((typeGamma h0 h1 g c hm h3 A' hcov' hs' hTD S).pullback k β)) := by
  refine epFormsInftyPullback_injective (F := domainInclusion hm S)
    ((typeConstruction hm h0 h1 g c).isEquivalence_modelMap (stabilizationDomains hm S).cover) ?_
  let X := (typeConstruction hm h0 h1 g c).modelEP (stabilizationDomains hm S).Ψ
  let Y := (typeConstruction hm h0 h1 g c).modelEP (typeDomains hm h0 h1 g c).Ψ
  let M := (typeCurvesConstruction g m).modelEP (typeFamilies g m).Ψ
  have l1 := formOnDomains_inclusion hm S A hcov hs
    ((typeGamma h0 h1 g c hm h3 A hcov hs hTD S).pullback k ((moduliRenumbering g σ).pullback k β))
  have l2 := isPullback_typeGamma hm hTD S h3 A hcov hs ((moduliRenumbering g σ).pullback k β)
  have l3 := congrArg (EP.epFormsInftyPullback (gammaLift hm hTD S).functor k) (formOnFamilies_pullback σ β)
  have l4 := epFormsInftyPullback_square (A := X) (B := M) (B' := X) (D := M) (F := (gammaLift hm hTD S).functor)
    (G := (typeRenumbering g σ).functor) (F' := (stabilizationRenumbering σ hm hTD S).functor) (G' := (gammaLift hm hTD S).functor)
    (fun x => (gammaLift_renumbering σ hm hTD S x).symm) (formOnFamilies β)
  have r1 := formOnDomains_inclusion hm S A' hcov' hs' ((typeGamma h0 h1 g c hm h3 A' hcov' hs' hTD S).pullback k β)
  have r2 := isPullback_typeGamma hm hTD S h3 A' hcov' hs' β
  have r3 := congrArg (EP.epFormsInftyPullback (stabilizationRenumbering σ hm hTD S).functor k) (r2.symm.trans r1)
  have r4 := epFormsInftyPullback_square (A := X) (B := X) (B' := Y) (D := Y) (F := (stabilizationRenumbering σ hm hTD S).functor)
    (G := domainInclusion hm S) (F' := domainInclusion hm S) (G' := (domainRenumbering σ hm hTD h0 h1 g c).functor) (fun _ => rfl)
    (formOnDomains hm A' hcov' hs' ((typeGamma h0 h1 g c hm h3 A' hcov' hs' hTD S).pullback k β))
  exact l1.symm.trans (l2.trans (l3.trans (l4.trans (r3.trans r4))))

/-! ## 5. The models of the lifted families -/

variable (h0 h1 g c)

/-- The polyfold structure of `Z_{g,m,A}` which is given by the lifted families `A_i`. -/
abbrev typeBaseStructure : PolyfoldStructure (typeGCT hm h0 h1 g c).toGroupoidStr.OrbitSpace :=
  (g2cStructure (isZhou_type hm) (isEffective_type hm) (typeBundleUniformizers h0 h1 g c hm A hcov hs)
    (type_proposition_3_39 h0 h1 g c hm A hcov hs) (typeCover h0 h1 g c hm A hcov hs)).toPolyfoldStructure

/-- A lifted family of type `(g, A)` as a good uniformizing family. -/
def liftedDomain (i : ULift.{1} (TypeIndex h0 h1 g c hm A)) : TypeDomain om m h0 h1 g c :=
  ⟨⟨(A i.down.1).α, (A i.down.1).D, (A i.down.1).within, (A i.down.1).o, (A i.down.1).β, (A i.down.1).hβ, (A i.down.1).hT, (A i.down.1).V⟩, i.down.2⟩

/-- The inclusion of the model of the lifted families into the model of all good uniformizing families. -/
abbrev liftedInclusion : EpFunctor (typeBaseStructure hm h0 h1 g c A hcov hs).X.X
    ((typeConstruction hm h0 h1 g c).modelEP (typeDomains hm h0 h1 g c).Ψ).X :=
  (typeConstruction hm h0 h1 g c).modelMap (typeDomains hm h0 h1 g c).Ψ (liftedDomain hm h0 h1 g c A)

set_option maxHeartbeats 3200000 in -- the uniformizers are unfolded
/-- **The form on the model of the lifted families** is the restriction of the form on the model of all good uniformizing families. -/
theorem toStructure_typeBase (θ : PolyfoldClass.ScForm (typePolyfoldBundle h0 h1 g c hm A hcov hs).polyfold k)
    (h : (⟦typeBaseStructure hm h0 h1 g c A hcov hs⟧ : PolyfoldClass _) = (typePolyfoldBundle h0 h1 g c hm A hcov hs).polyfold) :
    PolyfoldClass.ScForm.toStructure (typeBaseStructure hm h0 h1 g c A hcov hs) h θ =
      EP.epFormsInftyPullback (liftedInclusion hm h0 h1 g c A hcov hs) k (formOnDomains hm A hcov hs θ) :=
  toStructure_eq_pullback (p := typeBaseStructure hm h0 h1 g c A hcov hs)
    (q := modelStructure (isZhou_type hm) (Homeomorph.refl _) (typeDomains hm h0 h1 g c)) h _ (F := liftedInclusion hm h0 h1 g c A hcov hs)
    ((typeConstruction hm h0 h1 g c).isEquivalence_modelMap (typeCover h0 h1 g c hm A hcov hs).base.cover) (fun _ => rfl) θ

/-! ## 6. `γ` for the families `A_i` and `A_i^σ` -/

/-- The strong bundle structure of `W → Z_{g,m,A}` which is given by the lifted families `A_i`. -/
abbrev typeBundleStructure : StrongPolyfoldBundleStructure (typeBundle h0 h1 g c hm A hcov hs).proj.orbitMap :=
  g2cStructure (isZhou_type hm) (isEffective_type hm) (typeBundleUniformizers h0 h1 g c hm A hcov hs)
    (type_proposition_3_39 h0 h1 g c hm A hcov hs) (typeCover h0 h1 g c hm A hcov hs)

variable {h0 h1 g c A}

variable {hcov hs} {hcovσ : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (permutedChart σ (A i)).V.Space),
    Nonempty (StableMap.Iso γ (fam (permutedChart σ (A i)).hT (par x)))}
  {hsσ : LiftedTransitionsSmooth TD fun i => permutedChart σ (A i)}

/-- The object of the model of all good uniformizing families. -/
abbrev domainObj (B : TypeDomain om m h0 h1 g c) (q : B.V.Space) : ((typeConstruction hm h0 h1 g c).modelEP (typeDomains hm h0 h1 g c).Ψ).Obj :=
  ⟨B, q⟩

/-- The values of the inclusion. -/
theorem liftedInclusion_obj (i : TypeIndex h0 h1 g c hm A) (q : (A i.1).V.Space) :
    (liftedInclusion hm h0 h1 g c A hcov hs).obj (typeModelObj h0 h1 g c hm A hcov hs i q) =
    domainObj hm (liftedDomain hm h0 h1 g c A ⟨i⟩) q := rfl

/-- The values of the functor `R_σ`. -/
theorem domainRenumbering_obj (B : TypeDomain om m h0 h1 g c) (q : B.V.Space) :
    (domainRenumbering σ hm hTD h0 h1 g c).functor.obj (domainObj hm B q) =
      domainObj hm (B.permuted σ) (domainPoint σ (B.permuted σ).hT B.V q) := rfl

private theorem domainObj_permuted (R : RenumberingFunctor σ h0 h1 g c hm A hcov hcovσ hs hsσ) (i : TypeIndex h0 h1 g c hm A) (q : (A i.1).V.Space) :
    domainObj hm (liftedDomain hm h0 h1 g c (fun i => permutedChart σ (A i)) ⟨⟨i.1, R.hι i⟩⟩) (permutedPoint σ (A i.1) q) =
     domainObj hm ((liftedDomain hm h0 h1 g c A ⟨i⟩).permuted σ) (domainPoint σ (permutedChart σ (A i.1)).hT (A i.1).V q) := rfl

private theorem liftedInclusion_renumbering_apply (R : RenumberingFunctor σ h0 h1 g c hm A hcov hcovσ hs hsσ)
    (i : TypeIndex h0 h1 g c hm A) (q : (A i.1).V.Space) :
    (liftedInclusion hm h0 h1 g c (fun i => permutedChart σ (A i)) hcovσ hsσ).obj
        ((SEP.Hom.ϕ R.Ψ).obj (typeModelObj h0 h1 g c hm A hcov hs i q)) =
      (domainRenumbering σ hm hTD h0 h1 g c).functor.obj ((liftedInclusion hm h0 h1 g c A hcov hs).obj (typeModelObj h0 h1 g c hm A hcov hs i q)) := by
  have e1 := congrArg (liftedInclusion hm h0 h1 g c (fun i => permutedChart σ (A i)) hcovσ hsσ).obj (R.obj i q)
  have e2 := liftedInclusion_obj hm (A := fun i => permutedChart σ (A i)) (hcov := hcovσ) (hs := hsσ) ⟨i.1, R.hι i⟩ (permutedPoint σ (A i.1) q)
  have e3 := domainObj_permuted σ hm R i q
  have e4 := domainRenumbering_obj σ hm hTD (liftedDomain hm h0 h1 g c A ⟨i⟩) q
  have e5 := congrArg (domainRenumbering σ hm hTD h0 h1 g c).functor.obj (liftedInclusion_obj hm (hcov := hcov) (hs := hs) i q)
  exact e1.trans (e2.trans (e3.trans (e4.symm.trans e5.symm)))

/-- **The square of the functors on the objects**: `(i, q) ↦ (D_i^σ, q)`. -/
theorem liftedInclusion_renumbering (R : RenumberingFunctor σ h0 h1 g c hm A hcov hcovσ hs hsσ)
    (x : (typeBaseStructure hm h0 h1 g c A hcov hs).X.Obj) :
    (liftedInclusion hm h0 h1 g c (fun i => permutedChart σ (A i)) hcovσ hsσ).obj ((SEP.Hom.ϕ R.Ψ).obj x) =
      (domainRenumbering σ hm hTD h0 h1 g c).functor.obj ((liftedInclusion hm h0 h1 g c A hcov hs).obj x) :=
  liftedInclusion_renumbering_apply σ hm hTD R x.1.down x.2

/-- The square of the functors on the forms. -/
theorem pullback_liftedInclusion (R : RenumberingFunctor σ h0 h1 g c hm A hcov hcovσ hs hsσ)
   (θ : ((typeConstruction hm h0 h1 g c).modelEP (typeDomains hm h0 h1 g c).Ψ).epFormsInfty k) :
   EP.epFormsInftyPullback (A := (typeBaseStructure hm h0 h1 g c A hcov hs).X)
     (B := (typeBaseStructure hm h0 h1 g c (fun i => permutedChart σ (A i)) hcovσ hsσ).X) (SEP.Hom.ϕ R.Ψ) k
      (EP.epFormsInftyPullback (liftedInclusion hm h0 h1 g c (fun i => permutedChart σ (A i)) hcovσ hsσ) k θ) =
   EP.epFormsInftyPullback (liftedInclusion hm h0 h1 g c A hcov hs) k (EP.epFormsInftyPullback (domainRenumbering σ hm hTD h0 h1 g c).functor k θ) :=
  epFormsInftyPullback_square (A := (typeBaseStructure hm h0 h1 g c A hcov hs).X)
    (B := (typeBaseStructure hm h0 h1 g c (fun i => permutedChart σ (A i)) hcovσ hsσ).X)
    (B' := (typeConstruction hm h0 h1 g c).modelEP (typeDomains hm h0 h1 g c).Ψ)
    (D := (typeConstruction hm h0 h1 g c).modelEP (typeDomains hm h0 h1 g c).Ψ)
    (F := SEP.Hom.ϕ R.Ψ) (G := liftedInclusion hm h0 h1 g c (fun i => permutedChart σ (A i)) hcovσ hsσ)
    (F' := liftedInclusion hm h0 h1 g c A hcov hs) (G' := (domainRenumbering σ hm hTD h0 h1 g c).functor)
    (liftedInclusion_renumbering σ hm hTD R) θ

set_option maxHeartbeats 1600000 in -- the uniformizers are unfolded
/-- Forms which correspond on the model of all good uniformizing families correspond under the equivalence. -/
theorem isFormMap_of_formOnDomains (R : RenumberingFunctor σ h0 h1 g c hm A hcov hcovσ hs hsσ)
    (hc : (equivalenceHomeo (typeBundleStructure hm h0 h1 g c A hcov hs)
      (typeBundleStructure hm h0 h1 g c (fun i => permutedChart σ (A i)) hcovσ hsσ) R.Ψ R.isEquivalence).bundleMap
        (typePolyfoldBundle h0 h1 g c hm A hcov hs) = typePolyfoldBundle h0 h1 g c hm (fun i => permutedChart σ (A i)) hcovσ hsσ)
    (θ : PolyfoldClass.ScForm (typePolyfoldBundle h0 h1 g c hm A hcov hs).polyfold k)
    (θ' : PolyfoldClass.ScForm (typePolyfoldBundle h0 h1 g c hm (fun i => permutedChart σ (A i)) hcovσ hsσ).polyfold k)
    (h : formOnDomains hm A hcov hs θ = EP.epFormsInftyPullback (domainRenumbering σ hm hTD h0 h1 g c).functor k
      (formOnDomains hm (fun i => permutedChart σ (A i)) hcovσ hsσ θ')) :
    BundleHomeo.IsFormMap hc (typeBundleStructure hm h0 h1 g c A hcov hs) rfl θ θ' := by
  have a2 := congrArg (EP.epFormsInftyPullback (A := (typeBaseStructure hm h0 h1 g c A hcov hs).X)
    (B := (typeBaseStructure hm h0 h1 g c (fun i => permutedChart σ (A i)) hcovσ hsσ).X) (SEP.Hom.ϕ R.Ψ) k)
    (toStructure_typeBase hm h0 h1 g c (fun i => permutedChart σ (A i)) hcovσ hsσ θ' (toPolyfoldStructure_mem rfl))
  have a3 := pullback_liftedInclusion σ hm hTD R (formOnDomains hm (fun i => permutedChart σ (A i)) hcovσ hsσ θ')
  have a4 := congrArg (EP.epFormsInftyPullback (liftedInclusion hm h0 h1 g c A hcov hs) k) h
  have a5 := toStructure_typeBase hm h0 h1 g c A hcov hs θ (toPolyfoldStructure_mem rfl)
  exact isFormMap_equivalenceHomeo (typeBundleStructure hm h0 h1 g c A hcov hs)
      (typeBundleStructure hm h0 h1 g c (fun i => permutedChart σ (A i)) hcovσ hsσ) R.Ψ R.isEquivalence
      (b := typePolyfoldBundle h0 h1 g c hm A hcov hs) (b' := typePolyfoldBundle h0 h1 g c hm (fun i => permutedChart σ (A i)) hcovσ hsσ)
      rfl rfl hc θ θ' (a2.trans (a3.trans (a4.symm.trans a5.symm)))

set_option maxHeartbeats 1600000 in -- the uniformizers are unfolded
include hTD in
/-- **`γ ∘ R_σ = R_σ ∘ γ` for the forms**: under a strong bundle equivalence of the models for `A_i` and `A_i^σ` which is the identity on the
parameters the form `γ^*(R_σ^*β)` corresponds to the form `γ^*β`. -/
theorem isFormMap_typeGamma (R : RenumberingFunctor σ h0 h1 g c hm A hcov hcovσ hs hsσ)
    (hc : (equivalenceHomeo (typeBundleStructure hm h0 h1 g c A hcov hs)
      (typeBundleStructure hm h0 h1 g c (fun i => permutedChart σ (A i)) hcovσ hsσ) R.Ψ R.isEquivalence).bundleMap
        (typePolyfoldBundle h0 h1 g c hm A hcov hs) = typePolyfoldBundle h0 h1 g c hm (fun i => permutedChart σ (A i)) hcovσ hsσ)
    (β : PolyfoldClass.ScForm (moduliBarClass .logarithmic g m) k) :
    BundleHomeo.IsFormMap hc (typeBundleStructure hm h0 h1 g c A hcov hs) rfl
      ((typeGamma h0 h1 g c hm h3 A hcov hs hTD S).pullback k ((moduliRenumbering g σ).pullback k β))
      ((typeGamma h0 h1 g c hm h3 (fun i => permutedChart σ (A i)) hcovσ hsσ hTD S).pullback k β) :=
  isFormMap_of_formOnDomains σ hm hTD R hc _ _
    (formOnDomains_typeGamma σ hm hTD S h3 A hcov hs (fun i => permutedChart σ (A i)) hcovσ hsσ β)

end Forms

end GWMemoir.General
