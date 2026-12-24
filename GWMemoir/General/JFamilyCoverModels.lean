import GWMemoir.G2C3
import Polyfold.Chapter16.InheritedOrientationGeneralPosition

/-!
# The models of the bundle `W` over a family of uniformizers and over a subfamily

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98), Theorems 1.10 and 1.12.

The bundle `W → Z` of a family `(Ψ_i)`, `i ∈ κ`, of uniformizers with bundle data and a cocycle has the model `W_Ψ → X_Ψ`
over the disjoint union of the uniformizers.  A subfamily `(Ψ_{f(i)})`, `i ∈ κ'`, which still meets every isomorphism class
defines a bundle over the same space.  Its model is included in the model of the whole family, and the inclusion is a
strong bundle equivalence.  Two covering families are compared through their union.

## Main results

* `coverIndex f`: the map of the indices; `coverModelMap`: the functor `W_{Ψ ∘ f} → W_Ψ`, `(i, k) ↦ (f(i), k)`;
* **`equivalences_coverModelMap`**: it is a strong bundle equivalence.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace CategoryTheory

noncomputable section

namespace GWMemoir.General

open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GCT.VectorBundle
  Polyfold.GroupoidalCategory.BanachFunctor Polyfold.EpStrongBundle
open Polyfold.GCT.VectorBundle.StrongPolyfoldBundleConstruction Polyfold.GCT.PolyfoldConstruction

section Bundle

variable {C : GCT.{1}} {κ κ' : Type} {Ψ : κ → C.LocalUniformizer} (f : κ' → κ)
  (hcov : G1ycCov fun i => (Ψ i).toUniformizer) (hcov' : G1ycCov fun i => (Ψ (f i)).toUniformizer)
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)}
  (T : G2cCocycle (Φ := fun i => (Ψ i).toUniformizer) D)
  (S : C.PolyfoldConstruction) (hmemS : ∀ i, ∃ α, Ψ i ∈ S.F α)
  (hB : G2cTrans T S hmemS)
  (hB' : G2cTrans (Ψ := fun i => Ψ (f i)) (T.comap f) S fun i => hmemS (f i))

/-- The model `W_Ψ → X_Ψ` of a family. -/
abbrev coverModel : SEP.{1} :=
  (ofProposition_3_39 (g2cFb hcov T S hmemS hB) (g2c_proposition_3_39 hcov T S hmemS hB)).modelSEP
    (g2cCover hcov T S hmemS hB).Ψ

/-- The base family of a covering family. -/
abbrev coverBase : ULift.{1} κ → S.Unif := fun i => ⟨Ψ i.down, hmemS i.down⟩

/-- The map of the indices. -/
def coverIndex : ULift.{1} κ' → ULift.{1} κ := fun i => ⟨f i.down⟩

local notation "WW" => coverModel hcov T S hmemS hB
local notation "WW'" => coverModel (Ψ := fun i => Ψ (f i)) hcov' (T.comap f) S (fun i => hmemS (f i)) hB'

/-- The functor of the base ep-groupoids. -/
def coverBaseMap : EpFunctor (WW').X (WW).X := S.modelMap (coverBase S hmemS) (coverIndex f)

/-- The map `(i, k) ↦ (f(i), k)` of the total spaces. -/
def coverTotalMap : (WW').W → (WW).W :=
  Sigma.map (β₁ := fun i : ULift.{1} κ' => (D (f i.down)).K) (β₂ := fun i : ULift.{1} κ => (D i.down).K)
    (coverIndex f) fun _ v => v

theorem isStrongBundleMap_coverTotalMap :
    (WW').B.IsStrongBundleMap (WW).B (coverBaseMap f hcov hcov' T S hmemS hB hB').obj
      (coverTotalMap f hcov hcov' T S hmemS hB hB') :=
  StrongBundle.isStrongBundleMap_sigmaMap (fun k : ULift.{1} κ' => (D (f k.down)).B) (fun i : ULift.{1} κ => (D i.down).B)
    fun k => StrongBundle.IsStrongBundleMap.id (D (f k.down)).B

theorem isMap_coverTotalMap : (WW').E.IsMap (WW).E (coverBaseMap f hcov hcov' T S hmemS hB hB')
    (coverTotalMap f hcov hcov' T S hmemS hB hB') where
  isStrongBundleMap := isStrongBundleMap_coverTotalMap f hcov hcov' T S hmemS hB hB'
  map_μ γ w h := by
    obtain ⟨⟨k, k'⟩, a⟩ := γ
    obtain ⟨i, v⟩ := w
    change (⟨i, (D (f i.down)).p v⟩ : S.ModelObj fun i : ULift.{1} κ' => coverBase S hmemS (coverIndex f i)) =
      ⟨k, a.src⟩ at h
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
    have h'' : (D (f i.down)).p v = a.src := eq_of_heq h'
    have e1 := congrFun (g2c_transT_eq hcov T S hmemS hB (f i.down) (f k'.down)
      (g2cΨb hcov T S hmemS hB (f i.down)).2 (g2cΨb hcov T S hmemS hB (f k'.down)).2) ⟨(a, v), h''⟩
    have e2 := congrFun (g2c_transT_eq (Ψ := fun i => Ψ (f i)) hcov' (T.comap f) S (fun i => hmemS (f i)) hB' i.down k'.down
      (g2cΨb (Ψ := fun i => Ψ (f i)) hcov' (T.comap f) S (fun i => hmemS (f i)) hB' i.down).2
      (g2cΨb (Ψ := fun i => Ψ (f i)) hcov' (T.comap f) S (fun i => hmemS (f i)) hB' k'.down).2) ⟨(a, v), h''⟩
    refine (congrArg (Sigma.mk (β := fun i : ULift.{1} κ => (D i.down).K) (coverIndex f k')) (e2.trans ?_)).trans
      (congrArg (Sigma.mk (β := fun i : ULift.{1} κ => (D i.down).K) (coverIndex f k')) e1.symm)
    rfl

/-- **The inclusion `W_{Ψ ∘ f} → W_Ψ`.** -/
def coverModelMap : (WW') ⟶ (WW) :=
  ⟨coverBaseMap f hcov hcov' T S hmemS hB hB', (isMap_coverTotalMap f hcov hcov' T S hmemS hB hB').liftFunctor,
    (isMap_coverTotalMap f hcov hcov' T S hmemS hB hB').isStrongBundleFunctor_liftFunctor⟩

/-- **The inclusion of the model of a covering subfamily is a strong bundle equivalence.** -/
theorem equivalences_coverModelMap : SEP.equivalences (coverModelMap f hcov hcov' T S hmemS hB hB') := by
  refine SEP.equivalences_of_isStrongBundleIsoOn _
    (S.isEquivalence_modelMap (g2cCover (Ψ := fun i => Ψ (f i)) hcov' (T.comap f) S (fun i => hmemS (f i)) hB').cover)
    ?_ ?_ ?_
  · rintro ⟨k, v⟩ ⟨k', v'⟩ hP he
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 hP
    exact Sigma.ext rfl (heq_of_eq (eq_of_heq (Sigma.mk.inj_iff.1 he).2))
  · intro x
    exact StrongBundle.isStrongBundleIsoOn_sigmaMap (fun k : ULift.{1} κ' => (D (f k.down)).B)
      (fun i : ULift.{1} κ => (D i.down).B) (fun k => StrongBundle.IsStrongBundleMap.id (D (f k.down)).B)
      (fun k y => ⟨univ, univ, mem_univ y, (D (f k.down)).B.isStrongBundleIsoOn_id isOpen_univ⟩) x
  · rintro ⟨k, v⟩ hw
    exact (StrongBundle.mem_oneSet_sigma_iff (B := fun k : ULift.{1} κ' => (D (f k.down)).B) v).2
      ((StrongBundle.mem_oneSet_sigma_iff (B := fun i : ULift.{1} κ => (D i.down).B) (i := coverIndex f k) v).1 hw)

end Bundle

end GWMemoir.General
