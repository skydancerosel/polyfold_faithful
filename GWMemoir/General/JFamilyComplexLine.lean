import GWMemoir.General.JFamilyComplexFill
import GWMemoir.General.JFamilyGluingType
import GWMemoir.General.JFamilyOrientationComplex
import GWMemoir.General.OrientationTypeAtlas

/-!
# The complex structures along a path of almost complex structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 and the paragraph after Remark 1.13
(pp. 9–10); HWZ, *Polyfold and Fredholm Theory* (2021), Chapter 6 and Corollary 15.3.10.

Let `J_t` be a path of almost complex structures compatible with `ω` and `s(t, ·) = (1 + χ(t) S) ∘ ∂̄_{J_t}` the Cauchy–Riemann sections
for the `J_t`, read in the bundle for `J_0`.  At a smooth map on a surface without nodes the linearizations of the `s(t, ·)` are complex
linear up to sc⁺-operators for the complex structure of the tangent space given by `J_t` and for `J_0 ∘ ·` on the fibre, and all
these operators are continuous in `t` in the operator norms.

## Main results

* **`principal_pathSection`**, `scDeriv_pathSection`: the principal part of the section `s(t, ·)` of the model of the bundle for `J_0`,
  and its derivative;
* **`pathComplexLine`**: the complex structures along the line `t ↦ (t, x)` for the section over `[0, 1] × X`;
* `pathTangentJ`, `pathTangentJ_congr`: the complex structure of the tangent space depends on `J_t` only.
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

open GWMemoir GoodData GoodData.UniformizingDomain LiftedChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {P : CayleyPath om}
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (B : κ → PathChart m δ P)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (B i).V.Space),
    Nonempty (StableMap.Iso γ (fam (B i).hT (par x))))
  (hs : ∀ t, LiftedTransitionsSmooth TD (pathCharts B t))
  (i : TypeIndex h0 h1 g c hm (pathCharts B 0))

/-! ## 1. The principal part of the section -/

/-- The chart of the model for `J_0` given by the family `i`. -/
abbrev pathModelChart := typeModelChart h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i

set_option maxHeartbeats 1600000 in -- the model is unfolded several times
/-- **The principal part of `s(t, ·)` is `f̂_{J_0} + χ(t) ĝ_S`.** -/
theorem principal_pathSection (t : ℝ) {p : (B i.1).D.ParSp 0} (hp : p ∈ (B i.1).V.dom) :
    (pathModelChart h0 h1 g c hm B hcov hs i).principal (pathSection h0 h1 g c hm B hcov hs t) p = (B i.1).pathFill t p := by
  have e3 := congrFun (principal_sigmaPush
    (X := fun j : ULift.{1} (TypeIndex h0 h1 g c hm (pathCharts B 0)) =>
      ((typeCover h0 h1 g c hm (pathCharts B 0) hcov (hs 0)).Ψ j).1.base.O)
    (PX := fun j : ULift.{1} (TypeIndex h0 h1 g c hm (pathCharts B 0)) =>
      ((typeCover h0 h1 g c hm (pathCharts B 0) hcov (hs 0)).Ψ j).1.base.P)
    (Y := fun j : ULift.{1} (TypeIndex h0 h1 g c hm (pathCharts B 0)) =>
      ((typeCover h0 h1 g c hm (pathCharts B 0) hcov (hs 0)).Ψ j).1.K)
    (p := fun j : ULift.{1} (TypeIndex h0 h1 g c hm (pathCharts B 0)) =>
      ((typeCover h0 h1 g c hm (pathCharts B 0) hcov (hs 0)).Ψ j).1.p)
    (fun j q => ((B j.down.1).at 0).data.lift q ((B j.down.1).pathVal t q))
    (typeUnifChart h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i)
    (typeModelUnif h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i).B.continuous) p
  exact e3.trans ((B i.1).principal_pathVal t hp)

variable [hN : IsEmpty (B i.1).α.dom.nodes]

set_option maxHeartbeats 1600000 in -- the model is unfolded several times
/-- **The derivative of the section `s(t, ·)` in the chart.** -/
theorem scDeriv_pathSection (t : ℝ) {z : (B i.1).D.ParSp 1}
    (hz : (B i.1).D.ParSp.toBase 1 z ∈ (pathModelChart h0 h1 g c hm B hcov hs i).U) :
    scDeriv (pathModelChart h0 h1 g c hm B hcov hs i).U
      ((pathModelChart h0 h1 g c hm B hcov hs i).principal (pathSection h0 h1 g c hm B hcov hs t) ∘
        r (pathModelChart h0 h1 g c hm B hcov hs i).R) z = scDeriv (B i.1).D.fillDom ((B i.1).pathFill t) z := by
  have hsub := typeModelChart_U_subset_fillDom h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i
  have hrel := (pathModelChart h0 h1 g c hm B hcov hs i).relOpen
  have h1' : IsSc1 (pathModelChart h0 h1 g c hm B hcov hs i).U ((B i.1).pathFill t) :=
    ((B i.1).isScSmooth_pathFill t).isSc1.of_subset hsub
  have e : EqOn ((B i.1).pathFill t) ((pathModelChart h0 h1 g c hm B hcov hs i).principal
      (pathSection h0 h1 g c hm B hcov hs t) ∘ r (pathModelChart h0 h1 g c hm B hcov hs i).R)
      (pathModelChart h0 h1 g c hm B hcov hs i).U := fun u hu => by
    have e1 := p1ol_full_r (p1olFull_typeModelChart h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i) hu
    exact ((congrArg ((pathModelChart h0 h1 g c hm B hcov hs i).principal (pathSection h0 h1 g c hm B hcov hs t)) e1).trans
      (principal_pathSection h0 h1 g c hm B hcov hs i t
        ((typeModelChart_U h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i).le hu))).symm
  refine (scDeriv_congr hrel.isScDomain h1' e hz).trans ?_
  exact scDeriv_eq_of_eqOn_subset hrel hsub h1' ((B i.1).isScSmooth_pathFill t).isSc1 (fun _ _ => rfl) hz

/-! ## 2. The complex structures along the lines -/

variable (hJ : IsTame om (P.J 0)) {x : (pathModel h0 h1 g c hm B hcov hs 0).Obj}
  (hx : x ∈ (pathModelChart h0 h1 g c hm B hcov hs i).φ.source)
  (hxs : x ∈ (pathModel h0 h1 g c hm B hcov hs 0).X.PObj.smoothSet)

/-- The parameter of `x` on level `1`. -/
abbrev pathPt : (B i.1).D.ParSp 1 := p1okZ (pathModelChart h0 h1 g c hm B hcov hs i) hx hxs

lemma toBase_pathPt : (B i.1).D.ParSp.toBase 1 (pathPt h0 h1 g c hm B hcov hs i hx hxs) =
    (pathModelChart h0 h1 g c hm B hcov hs i).φ x := p1okZ_spec _ hx hxs

lemma pathPt_mem_U : (B i.1).D.ParSp.toBase 1 (pathPt h0 h1 g c hm B hcov hs i hx hxs) ∈
    (pathModelChart h0 h1 g c hm B hcov hs i).U := by
  rw [toBase_pathPt, typeModelChart_U h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i]
  obtain ⟨q, rfl⟩ := exists_of_mem_source_typeModelChart h0 h1 g c hm (pathCharts B 0) hcov (hs 0) hx
  exact (congrArg (· ∈ (B i.1).V.dom) (typeModelChart_apply h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i q)).mpr q.down.2

lemma pathPt_mem : (B i.1).D.ParSp.toBase 1 (pathPt h0 h1 g c hm B hcov hs i hx hxs) ∈ (B i.1).D.fillDom :=
  typeModelChart_U_subset_fillDom h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i (pathPt_mem_U h0 h1 g c hm B hcov hs i hx hxs)

lemma pathPt_smooth : (B i.1).D.ParSp.toBase 1 (pathPt h0 h1 g c hm B hcov hs i hx hxs) ∈ (B i.1).D.ParSp.smooth := by
  have h := (MPolyfold.mem_smoothSet_iff (pathModelChart h0 h1 g c hm B hcov hs i).isChart hx).1 hxs
  rw [← p1okZ_spec _ hx hxs] at h
  exact h

/-- **The complex structure of the tangent space at `p` given by `J_t`** and by the complex structures of the gluing parameters, of the
deformations and of the values of the constraints. -/
def pathTangentJ (t : ℝ) (p : (B i.1).D.ParSp 0) : (B i.1).D.ParSp 0 →L[ℝ] (B i.1).D.ParSp 0 :=
  (B i.1).D.tangentField (P.J t) ((B i.1).D.partJ ((B i.1).D.constrJ hJ)) p

set_option maxHeartbeats 1600000 in -- the model is unfolded several times
/-- **The complex structures along the line `t ↦ (t, x)`** for the section `F(t, x) = (t, s(t, x))` over `[0, 1] × X`. -/
def pathComplexLine :
    ComplexLine (pathModelChart h0 h1 g c hm B hcov hs i) (pathArc h0 h1 g c hm B hcov hs) x where
  full := p1olFull_typeModelChart h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i
  source := hx
  smooth := hxs
  Bf := fun t => scDeriv (B i.1).D.fillDom ((B i.1).pathFill t) (pathPt h0 h1 g c hm B hcov hs i hx hxs)
  deriv := fun q z hz => by
    obtain rfl : z = pathPt h0 h1 g c hm B hcov hs i hx hxs :=
      (B i.1).D.ParSp.toBase_injective 1 (hz.trans (toBase_pathPt h0 h1 g c hm B hcov hs i hx hxs).symm)
    exact scDeriv_pathSection h0 h1 g c hm B hcov hs i (q 0) (pathPt_mem_U h0 h1 g c hm B hcov hs i hx hxs)
  Bf_cont := ((B i.1).continuous_scDeriv_pathFill (pathPt_mem h0 h1 g c hm B hcov hs i hx hxs)).continuousOn
  J := fun t => pathTangentJ h0 h1 g c hm B i hJ t ((B i.1).D.ParSp.toBase 1 (pathPt h0 h1 g c hm B hcov hs i hx hxs))
  J_cont := ((B i.1).D.continuous_tangentField_path P (B i.1).short (B i.1).within
    (pathPt_mem h0 h1 g c hm B hcov hs i hx hxs) _).continuousOn
  J_sq := fun t _ v => (B i.1).D.tangentField_sq ((B i.1).short t) _ (B i.1).within
    ((B i.1).D.partJ_sq ((B i.1).D.constrJ_sq hJ)) (pathPt_mem h0 h1 g c hm B hcov hs i hx hxs) v
  I := fun _ => (B i.1).D.centre.jForm ((B i.1).D.isMatched_JJ (P.J 0)) 0
  I_cont := continuousOn_const
  I_sq := fun _ _ v => (B i.1).D.centre.jForm_sq _ v
  plus := fun t _ => ((B i.1).isTransported_pathFill t).exists_scPlus ((B i.1).short 0) (B i.1).within
    ((B i.1).D.partJ ((B i.1).D.constrJ hJ)) (pathPt_mem h0 h1 g c hm B hcov hs i hx hxs)
    (pathPt_smooth h0 h1 g c hm B hcov hs i hx hxs)

/-- The complex structure of the tangent space depends on `J_t` only. -/
theorem pathTangentJ_congr {t t' : ℝ} (h : P.J t = P.J t') (p : (B i.1).D.ParSp 0) :
    pathTangentJ h0 h1 g c hm B i hJ t p = pathTangentJ h0 h1 g c hm B i hJ t' p := by
  rw [pathTangentJ, pathTangentJ, h]

end GWMemoir.General
