import GWMemoir.General.OrientationFibres
import GWMemoir.General.OrientationTypeField

/-!
# The complex structures of the fibres of `W → Z_{g,m,A}`

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), §3.6, Theorem 1.12 and Appendix 5.11.

* `typeFibreJ`, `typeJK`: the structures `ξ ↦ J ∘ ξ` of the fibres over the objects of the model of `W → Z_{g,m,A}`;
  `typeJK_sq`: their squares are `-1`;
* **`typeJK_mor`**: the morphisms of the model act complex linearly on the fibres;
* **`typeJK_read`**: in the chart of a family centred at a map on a surface without nodes they are the structures of
  `typeComplexField`.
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

/-! ## 1. The structures and the morphisms -/

/-- **The complex structures of the fibres over the objects of the model over `Z_{g,m,A}`.** -/
def typeFibreJ (x : (typeModel h0 h1 g c hm A hcov hs).Obj) :
    ((typeModel h0 h1 g c hm A hcov hs).P ⁻¹' {x}) →L[ℝ] ((typeModel h0 h1 g c hm A hcov hs).P ⁻¹' {x}) :=
  modelFibreOp (type_cov hm A hcov) (typeT hm A) (typeConstruction hm h0 h1 g c) (typeLU_mem hm A)
    (type_trans hm A hs) (fun i q => (A i.1).fibreJ q) x

/-- **The structure `J_K`** of the fibre over `x`, in the chosen chart point. -/
def typeJK (x : (typeModel h0 h1 g c hm A hcov hs).Obj) (hx : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet) :
    ↥(orPt (typeModel h0 h1 g c hm A hcov hs).B x hx).K →L[ℝ] ↥(orPt (typeModel h0 h1 g c hm A hcov hs).B x hx).K :=
  p1ohCj (p1ohFK (orPt (typeModel h0 h1 g c hm A hcov hs).B x hx)) (typeFibreJ h0 h1 g c hm A hcov hs x)

lemma typeJK_apply (x : (typeModel h0 h1 g c hm A hcov hs).Obj) (hx : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet)
    (v : (typeModel h0 h1 g c hm A hcov hs).P ⁻¹' {x}) :
    typeJK h0 h1 g c hm A hcov hs x hx (p1ohFK (orPt (typeModel h0 h1 g c hm A hcov hs).B x hx) v) =
      p1ohFK (orPt (typeModel h0 h1 g c hm A hcov hs).B x hx) (typeFibreJ h0 h1 g c hm A hcov hs x v) := by
  rw [typeJK]
  exact p1ohCj_apply _ _ v

lemma typeFibreJ_sq (x : (typeModel h0 h1 g c hm A hcov hs).Obj) (v : (typeModel h0 h1 g c hm A hcov hs).P ⁻¹' {x}) :
    typeFibreJ h0 h1 g c hm A hcov hs x (typeFibreJ h0 h1 g c hm A hcov hs x v) = -v :=
  modelFibreOp_sq (type_cov hm A hcov) (typeT hm A) (typeConstruction hm h0 h1 g c) (typeLU_mem hm A)
    (type_trans hm A hs) (fun i q => (A i.1).fibreJ q) (fun i q v => (A i.1).fibreJ_sq q v) x v

theorem typeJK_sq (x : (typeModel h0 h1 g c hm A hcov hs).Obj) (hx : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet)
    (k : ↥(orPt (typeModel h0 h1 g c hm A hcov hs).B x hx).K) :
    typeJK h0 h1 g c hm A hcov hs x hx (typeJK h0 h1 g c hm A hcov hs x hx k) = -k := by
  obtain ⟨v, rfl⟩ := (p1ohFK (orPt (typeModel h0 h1 g c hm A hcov hs).B x hx)).surjective k
  rw [typeJK_apply, typeJK_apply, typeFibreJ_sq]
  exact map_neg (p1ohFK (orPt (typeModel h0 h1 g c hm A hcov hs).B x hx)) v

/-- **The morphisms of the model act complex linearly on the fibres.** -/
theorem typeJK_mor (σ : (typeModel h0 h1 g c hm A hcov hs).Mor) {x x' : (typeModel h0 h1 g c hm A hcov hs).Obj}
    (hx : (typeModel h0 h1 g c hm A hcov hs).X.src σ = x) (hx' : (typeModel h0 h1 g c hm A hcov hs).X.tgt σ = x')
    (hx1 : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet) (hx2 : x' ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet)
    (k : ↥(orPt (typeModel h0 h1 g c hm A hcov hs).B x hx1).K) :
    (typeModel h0 h1 g c hm A hcov hs).E.morKx σ hx hx' hx1 hx2 (typeJK h0 h1 g c hm A hcov hs x hx1 k) =
      typeJK h0 h1 g c hm A hcov hs x' hx2 ((typeModel h0 h1 g c hm A hcov hs).E.morKx σ hx hx' hx1 hx2 k) :=
  p1ohJKg_mor (typeModel h0 h1 g c hm A hcov hs).E _ σ hx hx' (fun v v' h => modelFibreOp_mor
    (type_cov hm A hcov) (typeT hm A) (typeConstruction hm h0 h1 g c) (typeLU_mem hm A) (type_trans hm A hs)
      (fun i q => (A i.1).fibreJ q) (fun i j a v => LiftedChart.trans_fibreJ (A := A i.1) (A' := A j.1) (SubGCT.trOf _ a) v)
        σ hx hx' v v' h) hx1 hx2 k

/-! ## 2. The charts of the families without nodes -/

variable (i : TypeIndex h0 h1 g c hm A)

set_option maxHeartbeats 1600000 in -- the model is unfolded several times
/-- The chart reads the vectors `(q, ξ)` of the fibre as `ξ ∈ F`. -/
lemma fibre_typeModelChart (q : (A i.1).V.Space)
    (hq : typeModelObj h0 h1 g c hm A hcov hs i q ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet)
    (v : (typeModel h0 h1 g c hm A hcov hs).P ⁻¹' {typeModelObj h0 h1 g c hm A hcov hs i q}) :
    (p1ohFK (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i) (isChart_typeModelChart h0 h1 g c hm A hcov hs i)
      (mem_source_typeModelChart h0 h1 g c hm A hcov hs i q) hq) v).1 =
      (modelFib (type_cov hm A hcov) (typeT hm A) (typeConstruction hm h0 h1 g c) (typeLU_mem hm A)
        (type_trans hm A hs) (typeModelObj h0 h1 g c hm A hcov hs i q) v).1.down := by
  obtain ⟨⟨j, k⟩, hv⟩ := v
  change (⟨j, ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.p k⟩ :
    Σ j : ULift.{1} (TypeIndex h0 h1 g c hm A), ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.base.O) =
      ⟨ULift.up i, q⟩ at hv
  obtain ⟨rfl, hk⟩ := Sigma.mk.inj_iff.1 hv
  obtain rfl := eq_of_heq hk
  exact congrArg Prod.snd (StrongBundleChart.sigmaPush_apply (i := ULift.up i)
    (X := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) => ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.base.O)
    (PX := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) => ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.base.P)
    (Y := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) => ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.K)
    (p := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) => ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.p)
    (typeUnifChart h0 h1 g c hm A hcov hs i) (typeModelUnif h0 h1 g c hm A hcov hs i).B.continuous k)

variable [hN : IsEmpty (A i.1).α.dom.nodes]

set_option maxHeartbeats 1600000 in -- the model is unfolded several times
/-- **In the chart of a family without nodes the structures of the fibres are those of `typeComplexField`.** -/
theorem typeJK_read (hJ : IsTame om J)
    (hF : (typeModel h0 h1 g c hm A hcov hs).B.IsScSmoothSection (typeDbar h0 h1 g c hm A hcov hs))
    {x : (typeModel h0 h1 g c hm A hcov hs).Obj} (hx : x ∈ (typeModelChart h0 h1 g c hm A hcov hs i).φ.source)
    (hs' : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet)
    (k : ↥(chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i) (isChart_typeModelChart h0 h1 g c hm A hcov hs i)
      hx hs').K) :
    typeJK h0 h1 g c hm A hcov hs x hs' ((chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i)
      (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx hs').transferK
        (orPt (typeModel h0 h1 g c hm A hcov hs).B x hs') k) =
      (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i) (isChart_typeModelChart h0 h1 g c hm A hcov hs i)
        hx hs').transferK (orPt (typeModel h0 h1 g c hm A hcov hs).B x hs')
          ((typeComplexField h0 h1 g c hm A hcov hs i hJ hF).JK (isChart_typeModelChart h0 h1 g c hm A hcov hs i)
            hx hs' k) := by
  obtain ⟨q, rfl⟩ := exists_of_mem_source_typeModelChart h0 h1 g c hm A hcov hs hx
  obtain ⟨v, rfl⟩ := (p1ohFK (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i)
    (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx hs')).surjective k
  rw [p1ohFK_transfer, typeJK_apply, ← p1ohFK_transfer (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i)
    (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx hs') (orPt _ _ hs')]
  refine congrArg _ (Subtype.ext ?_)
  refine (fibre_typeModelChart h0 h1 g c hm A hcov hs i q hs' _).trans ?_
  refine Eq.trans ?_ (congrArg ((A i.1).D.centre.jForm ((A i.1).D.isMatched_JJ J) 0)
    (fibre_typeModelChart h0 h1 g c hm A hcov hs i q hs' v)).symm
  refine (congrArg (fun w => w.1.down) (modelFib_op (type_cov hm A hcov) (typeT hm A)
    (typeConstruction hm h0 h1 g c) (typeLU_mem hm A) (type_trans hm A hs) (fun i q => (A i.1).fibreJ q)
      (typeModelObj h0 h1 g c hm A hcov hs i q) v)).trans ?_
  exact (A i.1).fibreJ_of_isEmpty q _

end GWMemoir.General
