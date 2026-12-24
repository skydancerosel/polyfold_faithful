import GWMemoir.General.ModuliRenumbering
import GWMemoir.General.RenumberingCategory
import GWMemoir.General.StabilizationPolyfoldMap

/-!
# The functor `R_σ` on the good uniformizing families of `Z_{g,m,A}`

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2, §3.5, Theorems 1.12 and 3.13.

A permutation `σ` of the numbers of the marked points acts on the stable maps by `α ↦ α^σ`.  Neither the arithmetic genus nor the
class in `H₂(Q)` changes.  The space `Z_{g,m,A}` is covered by the good uniformizing families `q ↦ α_q` of all good data; since
the data `D^σ` have the parameters of `D`, the functor acts on the model of this covering by `(D, q) ↦ (D^σ, q)`.

* **`hasInvariants_permuted`**: the genus and the class of `α^σ`;
* `mapRenumbering`: the functor `R_σ` of the category of stable maps; `renumberingDomainLift`, `isContinuous_renumberingDomainLift`:
  its lifts on the good uniformizing families;
* `TypeDomain`, `typeDomains`: the covering of `Z_{g,m,A}` by all good uniformizing families of type `(g, A)`;
* **`domainRenumbering`**: the functor `(D, q) ↦ (D^σ, q)` on the model of this covering.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GCT GroupoidStr
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} (σ : Equiv.Perm (Fin m))

/-! ## 1. The genus and the class -/

/-- **The genus and the class in `H₂(Q)` do not depend on the numbering of the marked points.** -/
theorem hasInvariants_permuted {δ₀ : ℝ} (h0 : 0 < δ₀) (h1 : δ₀ < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
    (α : StableMap om m 3 δ₀) : HasInvariants h0 h1 g c (permutedMap σ α) ↔ HasInvariants h0 h1 g c α := Iff.rfl

variable [T2Space Q]

/-! ## 2. The functor -/

/-- **The functor `R_σ`** of the category of stable maps. -/
def mapRenumbering : Anafunctor.{1, 1} (stableMaps om m δ).toGroupoidStr (stableMaps om m δ).toGroupoidStr where
  St := (stableMaps om m δ).Obj
  base s := s
  obj s := permutedObj σ s
  mor φ _ _ := permutedMor σ φ
  src_mor φ _ _ hs _ := (src_permutedMor σ φ).trans (congrArg (permutedObj σ) hs.symm)
  tgt_mor φ _ _ _ ht := (tgt_permutedMor σ φ).trans (congrArg (permutedObj σ) ht.symm)
  mor_comp φ ψ _ _ _ h _ _ _ := comp_permutedMor σ φ ψ h
  mor_unit s := unit_permutedMor σ s

variable (om m δ) in
/-- **A good uniformizing family of stable maps**: good data `D` centred at `α` and a set `O` of parameters. -/
structure GoodDomain : Type 1 where
  α : StableMap om m 3 (δ 0)
  D : GoodData α
  within : D.IsWithinExpRadius
  o : NodeOrder α.dom
  β : ℝ → ℝ
  hβ : IsCutoff β
  hT : SmallDiskStructure.TorusConstituents α.dom
  V : D.UniformizingDomain o hβ hT

/-- **The good uniformizing family of `D^σ`.** -/
def GoodDomain.permuted (B : GoodDomain om m δ) : GoodDomain om m δ where
  α := permutedMap σ B.α
  D := permutedData σ B.D
  within := isWithinExpRadius_permuted σ B.D B.within
  o := permutedOrder σ B.o
  β := B.β
  hβ := B.hβ
  hT := torusConstituents_renumbered _ (range_permutedMarked σ B.α.dom) B.hT
  V := permutedDomain σ _ B.V

variable {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  (hTD : ∀ (Ψ Ψ' : (goodUniformizers om m δ).Unif) (h : Ψ.1.Trans Ψ'.1),
    ∃ V, TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h V (TD.map Ψ Ψ' h))

namespace GoodDomain

variable (B B' : GoodDomain om m δ)

lemma uniformizer_mem : uniformizer B.V ∈ (goodUniformizers om m δ).F ((uniformizer B.V).obj (centrePt B.V)) :=
  ⟨uniformizer_isAt _, B.α, B.D, B.within, B.o, B.β, B.hβ, B.hT, B.V, rfl⟩

/-- The family as a uniformizer of the polyfold construction of `Z`. -/
def unif : (liftedConstruction hm).Unif :=
  ⟨BasicConstruction.toLocalUniformizer hm B.uniformizer_mem, _, B.uniformizer_mem⟩

/-- **The lift of `R_σ`** on a good uniformizing family: `q ↦ q`. -/
def renumberingLift : LocalLift (S := liftedConstruction hm) (C' := liftedGCT hm) (mapRenumbering σ) (liftedConstruction hm) (B.unif hm) where
  target := (B.permuted σ).unif hm
  V := univ
  isOpen := isOpen_univ
  f x := domainPoint σ (B.permuted σ).hT B.V x
  smooth := (isLocalScDiffeo_domainPoint σ (B.permuted σ).hT B.V).isScSmoothMap
  s x := (uniformizer B.V).obj x
  base_s _ _ := rfl
  obj_s x _ := (obj_domainPoint σ (B.permuted σ).hT B.V x).symm

private lemma continuousAt_map_src₂ {C : GroupoidalCategory.{1}} (B : C.BasicConstruction) {F : B.U.TransitionData}
    (hF : (⟦F⟧ : B.U.TransitionConstruction) = B.𝓕) (Ψ Ψ' : B.U.Unif) (h : Ψ.1.Trans Ψ'.1) :
    ContinuousAt (Y := B.M Ψ Ψ') (fun q => F.map Ψ Ψ' h q) h.src :=
  (((B.proposition_19_3_4 hF Ψ Ψ').2.1 h).1).continuousAt ((F.isOpen_dom Ψ Ψ' h).mem_nhds (F.mem_dom Ψ Ψ' h))

include hTD in
/-- **The values of `R_σ` on the transitions are continuous.** -/
theorem isContinuous_renumberingLift : (B.renumberingLift σ hm).IsContinuous (B'.renumberingLift σ hm) := by
  refine LocalLift.isContinuous_of_germs _ _ fun a₀ h₁ h₂ => ?_
  let Ψ₁ : (goodUniformizers om m δ).Unif := familyUnif B.within B.V
  let Ψ₂ : (goodUniformizers om m δ).Unif := familyUnif B'.within B'.V
  let Ψ₁' : (goodUniformizers om m δ).Unif := familyUnif (B.permuted σ).within (B.permuted σ).V
  let Ψ₂' : (goodUniformizers om m δ).Unif := familyUnif (B'.permuted σ).within (B'.permuted σ).V
  let a : (uniformizer B.V).Trans (uniformizer B'.V) := a₀
  let b₀ : Ψ₁'.1.Trans Ψ₂'.1 := domainTrans σ (B.permuted σ).hT (B'.permuted σ).hT B.V B'.V a
  obtain ⟨S, hS, haS, hΦ0, hsrc, -, -⟩ := hTD Ψ₁ Ψ₂ a
  have key := domainTrans_map σ (B.permuted σ).hT (B'.permuted σ).hT B.V B'.V B.within B'.within (B.permuted σ).within
    (B'.permuted σ).within hTD a
  refine ⟨fun q => TD.map Ψ₁ Ψ₂ a q, fun q => TD.map Ψ₁' Ψ₂' b₀ q, hΦ0,
    continuousAt_map_src₂ (basicOf (goodUniformizers om m δ) TD) (F := TD) rfl Ψ₁ Ψ₂ a,
    Filter.eventually_of_mem (hS.mem_nhds haS) hsrc,
    continuousAt_map_src₂ (basicOf (goodUniformizers om m δ) TD) (F := TD) rfl Ψ₁' Ψ₂' b₀, ?_⟩
  filter_upwards [key] with q hq _
  exact hq

end GoodDomain

/-! ## 3. The covering of `Z_{g,m,A}` by all good uniformizing families -/

variable (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))

/-- The functor `R_σ` maps the stable maps of type `(g, A)` to stable maps of type `(g, A)`. -/
theorem permutedObj_mem {a : (stableMaps om m δ).Obj} (h : a ∈ typeObj om m h0 h1 g c) : permutedObj σ a ∈ typeObj om m h0 h1 g c :=
  (hasInvariants_permuted σ h0 h1 g c a.1).2 h

variable (om m) in
/-- **The good uniformizing families of stable maps of type `(g, A)`.** -/
structure TypeDomain : Type 1 extends GoodDomain om m δ where
  mem : ∀ q, (uniformizer V).obj q ∈ typeObj om m h0 h1 g c

/-- The functor `R_σ` on the category of stable maps of type `(g, A)`. -/
abbrev typeMapRenumbering : Anafunctor.{1, 1} (typeGCT hm h0 h1 g c).toGroupoidStr (typeGCT hm h0 h1 g c).toGroupoidStr :=
  (mapRenumbering σ).restrict (C := liftedGCT hm) (C' := liftedGCT hm) fun _ h => permutedObj_mem σ h0 h1 g c h

namespace TypeDomain

variable {h0 h1 g c}

/-- The family of `D^σ`. -/
def permuted (B : TypeDomain om m h0 h1 g c) : TypeDomain om m h0 h1 g c where
  toGoodDomain := B.toGoodDomain.permuted σ
  mem q := by
    obtain ⟨x, rfl⟩ := (bijective_domainPoint σ (B.toGoodDomain.permuted σ).hT B.V).2 q
    exact (congrArg (· ∈ typeObj om m h0 h1 g c) (obj_domainPoint σ (B.toGoodDomain.permuted σ).hT B.V x)).mpr
      (permutedObj_mem σ h0 h1 g c (B.mem x))

/-- The family as a uniformizer of `Z_{g,m,A}`. -/
def unifOn (B : TypeDomain om m h0 h1 g c) : (typeConstruction hm h0 h1 g c).Unif :=
  SubGCT.unifOn (isOpen_typeObj hm) (liftedConstruction hm) (B.toGoodDomain.unif hm) B.mem

set_option maxHeartbeats 3200000 in -- the uniformizers are unfolded
/-- The lift of `R_σ` on the family. -/
def lift (B : TypeDomain om m h0 h1 g c) : LocalLift (typeMapRenumbering σ hm h0 h1 g c) (typeConstruction hm h0 h1 g c) (B.unifOn hm) :=
  (B.toGoodDomain.renumberingLift σ hm).restrict (isOpen_typeObj hm) (isOpen_typeObj hm)
    (fun _ h => permutedObj_mem σ h0 h1 g c h) B.mem (B.permuted σ).mem B.mem

include hTD in
theorem isContinuous_lift (B B' : TypeDomain om m h0 h1 g c) : (B.lift σ hm).IsContinuous (B'.lift σ hm) :=
  (B.toGoodDomain.isContinuous_renumberingLift σ hm hTD B'.toGoodDomain).restrict _ _ _ _ _ _

end TypeDomain

/-- **The covering of `Z_{g,m,A}` by all good uniformizing families of type `(g, A)`.** -/
def typeDomains : (typeConstruction hm h0 h1 g c).CoveringFamily where
  ι := TypeDomain om m h0 h1 g c
  Ψ B := B.unifOn hm
  cover := eq_univ_of_forall fun z => by
    obtain ⟨a, rfl⟩ := (typeGCT hm h0 h1 g c).toGroupoidStr.surjective_π z
    obtain ⟨b, Ψ, hΨ, q, hq⟩ := exists_unif_at hB (show typeObj om m h0 h1 g c from a).1
    obtain ⟨-, α, D, hD, o, β, hβ, hT, V, rfl⟩ := hΨ
    have hq' : (uniformizer V).obj q ∈ typeObj om m h0 h1 g c := (mem_typeObj_of_π hq).2 (show typeObj om m h0 h1 g c from a).2
    have hmem : ∀ q', (uniformizer V).obj q' ∈ typeObj om m h0 h1 g c := fun q' =>
      typeObj_unif (GoodDomain.uniformizer_mem ⟨α, D, hD, o, β, hβ, hT, V⟩) q q' hq'
    refine mem_iUnion.2 ⟨⟨⟨α, D, hD, o, β, hβ, hT, V⟩, hmem⟩, (GCT.LocalUniformizer.mem_footprint_iff _).2 ⟨q, ?_⟩⟩
    exact (liftedGCT hm).toGroupoidStr.injective_orbitMap_fullSubInclusion (typeObj om m h0 h1 g c) hq

/-- **The functor `R_σ` of the model** of the covering: `(D, q) ↦ (D^σ, q)`. -/
def domainRenumbering : FamilyLift (typeMapRenumbering σ hm h0 h1 g c) (typeDomains hm h0 h1 g c).Ψ (typeDomains hm h0 h1 g c).Ψ where
  e := TypeDomain.permuted σ
  f B := (TypeDomain.lift σ hm B).f
  smooth B := (TypeDomain.lift σ hm B).smooth
  s B := (TypeDomain.lift σ hm B).s
  base_s B q := (TypeDomain.lift σ hm B).base_s q (mem_univ _)
  obj_s B q := (TypeDomain.lift σ hm B).obj_s q (mem_univ _)
  continuous B B' := (TypeDomain.isContinuous_lift σ hm hTD B B').comp
    (continuous_id.subtype_mk fun _ => ⟨mem_univ _, mem_univ _⟩)

end GWMemoir.General
