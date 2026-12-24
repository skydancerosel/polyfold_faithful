import GWMemoir.General.IndependenceCovers

/-!
# The evaluation maps for two almost complex structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 and Theorem 1.12 with the paragraph after
Remark 1.13.

The evaluation map `ev : Z_{g,m,A} → Q^m` does not depend on the almost complex structure.  If a strong bundle equivalence of the
models of `W_J` and `W_{J'}` maps every member of a family for `J` to a stable map with the same values at the marked points, then
the evaluation maps correspond under the induced homeomorphism of the base.

## Main result

* **`isMapOver_typeEv_of_evObj`**.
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

open GWMemoir GoodData GoodData.UniformizingDomain LiftedChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [Nontrivial E] [CompactSpace Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J J' : AlmostComplexStructure E Q}
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ κ' : Type} (A : κ → LiftedChart om m δ J) (A' : κ' → LiftedChart om m δ J')
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hcov' : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ') (x : (A' i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A' i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A) (hs' : LiftedTransitionsSmooth TD A')
  (Ψ : typeModel h0 h1 g c hm A hcov hs ⟶ typeModel h0 h1 g c hm A' hcov' hs') (hΨ : SEP.equivalences Ψ)

/-- The values at the marked points of the stable map which belongs to an object of the model. -/
def typeModelEv (x : (typeModel h0 h1 g c hm A hcov hs).Obj) : Fin m → Q :=
  evObj (typeLabel om m δ hm) ((typeConstruction hm h0 h1 g c).modelObjMap (typeCover h0 h1 g c hm A hcov hs).base.Ψ x)

/-- **The evaluation maps for `J` and `J'` correspond** under an equivalence which preserves the values at the marked points. -/
theorem isMapOver_typeEv_of_evObj
    (h : ∀ x, typeModelEv h0 h1 g c hm A' hcov' hs' ((SEP.Hom.ϕ Ψ).obj x) = typeModelEv h0 h1 g c hm A hcov hs x) :
    BundleHomeo.IsMapOver (bundleMap_equivalenceHomeo (Ψ := Ψ) (hΨ := hΨ)
        (S := g2cStructure (isZhou_type hm) (isEffective_type hm) _ _ (typeCover h0 h1 g c hm A hcov hs))
        (S' := g2cStructure (isZhou_type hm) (isEffective_type hm) _ _ (typeCover h0 h1 g c hm A' hcov' hs')) rfl rfl)
      (typeEv h0 h1 g c hm A hcov hs) (typeEv h0 h1 g c hm A' hcov' hs') := by
  exact isMapOver_equivalenceHomeo _ _ _ _ rfl rfl rfl (toTrivialPSHom _ _ _ _ _) (toTrivialPSHom _ _ _ _ _)
    (toTrivialPSHom_gen_eq _ _ _ _ _ _ _ fun x => congrArg ULift.up (h x))

end GWMemoir.General
