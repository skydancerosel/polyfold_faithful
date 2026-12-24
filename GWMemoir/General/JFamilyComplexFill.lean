import GWMemoir.General.JFamilyComplexOperators
import GWMemoir.General.JFamilyFilledFamily
import GWMemoir.General.JFamilyBundleIso
import GWMemoir.General.OrientationCentre
import Polyfold.Chapter12.LocalBoundaryExtension

/-!
# The principal parts of the Cauchy–Riemann sections along a path of almost complex structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 and Propositions 4.7, 4.23;
HWZ, *Polyfold and Fredholm Theory* (2021), Corollary 15.3.10.

Let `J_t` be a path of almost complex structures compatible with `ω` and `s(t, ·) = (1 + χ(t) S) ∘ ∂̄_{J_t}` the Cauchy–Riemann sections
for the `J_t`, read in the bundle for `J_0`.  In the coordinates of a good uniformizing family the principal part of `s(t, ·)` is
`f̂_{J_0}(p) + χ(t) ĝ_S(p)`.  Its linearization is affine in `χ(t)`, hence continuous in `t` in the operator norm.

## Main results

* `PathChart.pathFill t`: the map `f̂_{J_0} + χ(t) ĝ_S`; `PathChart.isScSmooth_pathFill`;
* **`PathChart.isTransported_pathFill`**: without nodes it is the principal part of `(1 + χ(t) S) ∘ ∂̄_{J_t}`;
* **`PathChart.principal_pathVal`**: it is the principal part of the section `q ↦ s(t, q)` in the chart of the bundle;
* `PathChart.scDeriv_pathFill`, **`PathChart.continuous_scDeriv_pathFill`**: its linearizations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace CategoryTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.EPLocalization Polyfold.EPLocalization.EPLoc
open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization Polyfold.StrongPolyfoldBundleStructure
open Polyfold.GCT Polyfold.GCT.VectorBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GWMemoir GoodData GoodData.UniformizingDomain LiftedChart HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {P : CayleyPath om}

/-! ## 1. The principal part over one family -/

/-- The field `S` of the path, which anticommutes with `J_0`. -/
def CayleyPath.antiS (P : CayleyPath om) : AntiField (P.J 0) := ⟨P.S, P.isSmoothEndo_S, P.S_J⟩

namespace PathChart

variable (A : PathChart m δ P)

/-- **The principal part `f̂_{J_0} + χ(t) ĝ_S`** of the section `s(t, ·)`. -/
def pathFill (t : ℝ) (p : A.D.ParSp 0) : A.D.Fu (P.J 0) 0 :=
  fill (J := P.J 0) A.hβ (A.short 0) p + P.χ t • crossFill A.hβ (A.short 0) P.antiS p

theorem isScSmooth_pathFill (t : ℝ) : IsScSmooth A.D.fillDom (A.pathFill t) :=
  IsScSmooth.add A.D.isScDomain_fillDom (isScSmooth_fill A.hβ (A.short 0))
    (IsScSmooth.const_smul A.D.isScDomain_fillDom (isScSmooth_crossFill A.hβ (A.short 0) P.antiS) (P.χ t))

/-- The principal part is the image of that for `J_t` under the operator `Θ(p)` for `1 + χ(t) S`. -/
theorem fillChange_fill_eq_pathFill (t : ℝ) {p : A.D.ParSp 0} (hp : p ∈ A.D.fillDom) :
    fillChange A.hβ (A.short t) (A.short 0) (P.iso t 0) p (fill (J := P.J t) A.hβ (A.short t) p) = A.pathFill t p :=
  fillChange_fill A.hβ (A.short t) (A.short 0) (P.iso t 0) P.antiS (c := P.χ t) (P.iso_map t) hp

/-- **`f̂_{J_0} + χ(t) ĝ_S` is the principal part of `(1 + χ(t) S) ∘ ∂̄_{J_t}`.** -/
theorem isTransported_pathFill [IsEmpty A.α.dom.nodes] (t : ℝ) :
    A.D.IsTransported A.hβ (A.short t) (P.iso t 0) (A.pathFill t) where
  sc1 := (A.isScSmooth_pathFill t).isSc1
  form p hp y := by
    rw [← A.fillChange_fill_eq_pathFill t hp, formOf_fillChange A.hβ (A.short t) (A.short 0) (P.iso t 0) hp]
    exact isoForm_core (hu := A.D.centre.smooth) _ (fun x _ => (notMem_nodalPts_of_isEmpty x.1 x.2).elim)

/-- **The principal part of `s(t, ·)`** in the chart of the bundle for `J_0`. -/
theorem principal_pathVal (t : ℝ) {p : A.D.ParSp 0} (hp : p ∈ A.V.dom) :
    (A.V.centreChart (P.J 0)).principal
      (fun q : (uniformizer A.V).O => (A.V.bundleData (P.J 0)).lift q (A.pathVal t q)) p = A.pathFill t p := by
  have hp' : p ∈ A.D.fillDom := mem_fillDom ⟨p, hp.1⟩
  have hq : (A.V.centreChart (P.J 0)).φ.symm p = ULift.up ⟨p, hp⟩ := A.V.centreChart_symm hp
  set q : A.V.Space := ULift.up ⟨p, hp⟩ with hqd
  have e1 : (A.V.centreChart (P.J 0)).principal
      (fun q : (uniformizer A.V).O => (A.V.bundleData (P.J 0)).lift q (A.pathVal t q)) p = (A.pathVal t q).1.down := by
    change ((A.V.centreChart (P.J 0)) ((A.V.bundleData (P.J 0)).lift ((A.V.centreChart (P.J 0)).φ.symm p)
      (A.pathVal t ((A.V.centreChart (P.J 0)).φ.symm p)))).2 = _
    rw [hq]; rfl
  rw [e1, ← A.fillChange_fill_eq_pathFill t hp']
  exact (fillChange_eq_fibreChange A.hT (A.short t) (A.short 0) (P.iso t 0) (par q)
    (A.V.fibreRead (P.J t) q ((A.at t).crVal q))).symm

/-- The derivatives of the principal parts are affine in `χ(t)`. -/
theorem scDeriv_pathFill (t : ℝ) {z : A.D.ParSp 1} (hz : A.D.ParSp.toBase 1 z ∈ A.D.fillDom) :
    scDeriv A.D.fillDom (A.pathFill t) z = scDeriv A.D.fillDom (fill (J := P.J 0) A.hβ (A.short 0)) z +
      P.χ t • scDeriv A.D.fillDom (crossFill A.hβ (A.short 0) P.antiS) z :=
  scDeriv_add_smul A.D.isOpen_fillDom (isScSmooth_fill A.hβ (A.short 0)) (isScSmooth_crossFill A.hβ (A.short 0) P.antiS)
    (fun s => IsScSmooth.add A.D.isScDomain_fillDom (isScSmooth_fill A.hβ (A.short 0))
      (IsScSmooth.const_smul A.D.isScDomain_fillDom (isScSmooth_crossFill A.hβ (A.short 0) P.antiS) s)) (P.χ t) hz

/-- **The derivatives are continuous in `t`** in the operator norm. -/
theorem continuous_scDeriv_pathFill {z : A.D.ParSp 1} (hz : A.D.ParSp.toBase 1 z ∈ A.D.fillDom) :
    Continuous fun t => scDeriv A.D.fillDom (A.pathFill t) z := by
  simp only [A.scDeriv_pathFill _ hz]
  exact continuous_const.add (P.smooth_χ.continuous.smul continuous_const)

end PathChart

end GWMemoir.General
