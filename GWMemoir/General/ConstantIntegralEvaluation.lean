import GWMemoir.General.ConstantSolutionsSet
import GWMemoir.General.ConstantIntegralSection
import GWMemoir.General.ConstantIntegralProduct
import GWMemoir.General.ConstantIntegralSymplectic
import GWMemoir.General.JFamilyEvaluation
import GWMemoir.General.GromovWittenTheorem

/-!
# The integral over the space of constant maps

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), Theorem 1.12, for the class `0`,
genus `0` and three marked points.  The solution set of `∂̄_J` is the space of constant maps `[S², e₀, e₁, e₂, q]`, `q ∈ Q`, on which
`ev₁ = ev₂ = ev₃`.  Here the integral of `γ^*1 ∧ ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃` over it, for the multisection `λ = 0`, is computed, given that the
orientation of the solution set corresponds to the orientation of `Q` by `ω` under `ev₁`.

* `isScSmoothMap_modelEvaluation`: the evaluation on the objects of the model;
* `gwGammaProduct_one`: `γ^*1 ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m = ev₁^*α₁ ∧ … ∧ ev_m^*α_m`;
* **`integral_constant_of_orientation`**: `∫_{(S(∂̄_J), ϑ)} γ^*1 ∧ ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃ = ∫_Q α₁ ∧ α₂ ∧ α₃`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module CategoryTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain LiftedChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

section General

variable {m : ℕ} (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  (g : ℤ) (h3 : 3 ≤ 2 * g + m) (c : Module.Dual ℝ (DeRhamH2 E Q)) (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ))
  {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))

/-- **The evaluation `ev = (ev₁, …, ev_m)` on the objects of the model is sc-smooth.** -/
theorem isScSmoothMap_modelEvaluation :
    (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).X.PObj.IsScSmoothMap (powMPolyfold E Q m) fun x =>
      ULift.up (typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) x) := by
  have hsm : ∀ Ψ : (typeConstruction D.metrizable_natTop h0 h1 g c).Unif, Ψ.1.P.IsScSmoothMap (powMPolyfold E Q m) fun x =>
      ULift.up (evObj (typeLabel om m δ D.metrizable_natTop) (Ψ.1.obj x)) := fun Ψ =>
    type_unif (h0 := h0) (h1 := h1) (g := g) (c := c) D.metrizable_natTop
      (p := fun Ψ => Ψ.P.IsScSmoothMap (powMPolyfold E Q m) fun x => ULift.up (evObj (stableMapsLabel om m δ) (Ψ.obj x)))
      (fun V => GoodData.isScSmoothMap_ev V) Ψ
  exact (MPolyfold.isScSmoothMap_sigma_iff _).2 fun _ => hsm _

theorem modelEvaluation_src_eq_tgt (φ : (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).Mor) :
    typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)
        ((typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).X.src φ) =
      typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)
        ((typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).X.tgt φ) :=
  ((congrArg (evObj (typeLabel om m δ D.metrizable_natTop)) (((typeConstruction D.metrizable_natTop h0 h1 g c).modelFunctor
    (typeCover h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).base.Ψ).src_mor φ).symm).trans
      (evObj_src_eq_tgt (typeLabel om m δ D.metrizable_natTop) _)).trans
    (congrArg (evObj (typeLabel om m δ D.metrizable_natTop)) (((typeConstruction D.metrizable_natTop h0 h1 g c).modelFunctor
      (typeCover h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).base.Ψ).tgt_mor φ))

variable (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)

/-- The polyfold structure of `Z_{g,m,A}` given by the model. -/
abbrev evaluationStructure : PolyfoldStructure (typeGCT D.metrizable_natTop h0 h1 g c).toGroupoidStr.OrbitSpace :=
  (typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.toPolyfoldStructure

theorem evaluationStructure_mem : (⟦evaluationStructure h0 h1 g c D A hcov hest⟧ : PolyfoldClass _) = gwBase h0 h1 g c D A hcov :=
  toPolyfoldStructure_mem (typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).hS

/-- **The map `ev : Z_{g,m,A} → Q^m` is given on the model by the evaluation of the objects.** -/
theorem typeEv_eq_toTrivialScMap : typeEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) =
    toTrivialScMap (evaluationStructure h0 h1 g c D A hcov hest) (powMPolyfold E Q m) (isScSmoothMap_modelEvaluation h0 h1 g c D A hcov)
      (fun φ => congrArg ULift.up (modelEvaluation_src_eq_tgt h0 h1 g c D A hcov φ))
      (F := (typeEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).toFun) (fun _ => rfl)
      (evaluationStructure_mem h0 h1 g c D A hcov hest) := rfl

/-- `γ^*1 ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m = ev₁^*α₁ ∧ … ∧ ev_m^*α_m`. -/
theorem gwGammaProduct_one (n : ℕ) {d : Fin m → ℕ} (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) :
    gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov n (closedOne _) α =
      productForm (componentMap Homeomorph.ulift Homeomorph.ulift (typeEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A))) n
        fun i => toScFormₗ Homeomorph.ulift (d i) (α i).1 :=
  mixedForm_scOne _ _ _ _

end General

section Three

variable (hJ : IsCompatible om J) (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  (h3 : 3 ≤ 2 * (0 : ℤ) + (3 : ℕ)) (D : PolyfoldData (goodUniformizers om 3 δ) (goodCS om 3 δ))
  {κ : Type} (A : κ → LiftedChart om 3 δ J)
  (hcov : ∀ γ : StableMap om 3 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A)

/-- `ev₁` on the objects of the model, as a map to the polyfold `Q`. -/
def firstEvaluation (x : (typeModel h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).Obj) : ULift.{1} Q :=
  ULift.up (typeModelEv h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) x 0)

theorem isScSmoothMap_firstEvaluation :
    (typeModel h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).X.PObj.IsScSmoothMap
      (manifoldMPolyfold 𝓘(ℝ, E) Q Homeomorph.ulift.{1}) (firstEvaluation h0 h1 D A hcov) :=
  isScSmoothMap_componentObj (I := 𝓘(ℝ, E)) Homeomorph.ulift.{1} Homeomorph.ulift.{1}
    (isScSmoothMap_modelEvaluation h0 h1 0 0 D A hcov) 0

/-- `ev₁` on the objects of the model is given by `ev₁` on the polyfold. -/
theorem firstEvaluation_eq (y : (evaluationStructure h0 h1 0 0 D A hcov hest).X.Obj) : firstEvaluation h0 h1 D A hcov y =
    ULift.up.{1} (((typeEv h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).toFun
      ((evaluationStructure h0 h1 0 0 D A hcov hest).β ((evaluationStructure h0 h1 0 0 D A hcov hest).X.X.π y))).down 0) := rfl

set_option maxHeartbeats 1600000 in -- the polyfold structure is unfolded
include hJ in
/-- **Every point of `Q` is a value of `ev₁` on the solution set.** -/
theorem exists_solution_firstEvaluation_eq (q : ULift.{1} Q) : ∃ y : (evaluationStructure h0 h1 0 0 D A hcov hest).X.Obj,
    (evaluationStructure h0 h1 0 0 D A hcov hest).β ((evaluationStructure h0 h1 0 0 D A hcov hest).X.X.π y) ∈
      (gwSection h0 h1 0 0 D A hcov hest).1.solutionSet ∧ firstEvaluation h0 h1 D A hcov y = q := by
  have hmem : constantClass (om := om) h0 h1 D q.down ∈ (gwSection h0 h1 0 0 D A hcov hest).1.solutionSet := by
    rw [solutionSet_gwSection_constant hJ h0 h1 D A hcov hest]; exact mem_range_self _
  obtain ⟨x, hx⟩ := (evaluationStructure h0 h1 0 0 D A hcov hest).β.surjective (constantClass (om := om) h0 h1 D q.down)
  obtain ⟨y, rfl⟩ := Quotient.exists_rep x
  have hx' : (evaluationStructure h0 h1 0 0 D A hcov hest).β ((evaluationStructure h0 h1 0 0 D A hcov hest).X.X.π y) =
    constantClass (om := om) h0 h1 D q.down := hx
  refine ⟨y, ?_, ?_⟩
  · rw [hx']; exact hmem
  · rw [firstEvaluation_eq h0 h1 D A hcov hest, hx', typeEv_constantClass]

set_option maxHeartbeats 1600000 in -- the polyfold structure is unfolded
include hJ in
/-- **On the tangent spaces of the solution set `γ^*1 ∧ ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃ = ev₁^*(α₁ ∧ α₂ ∧ α₃)`.** -/
theorem ev_gwGammaProduct_constant {n : ℕ} (hn : 0 < n) {a : Fin 3 → ℕ} (ha : ∑ i, a i = n) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (a i))
    {S : Set (evaluationStructure h0 h1 0 0 D A hcov hest).X.Obj} (hS : (evaluationStructure h0 h1 0 0 D A hcov hest).X.X.PObj.IsSmoothSubmanifold S)
    (hSs : ∀ y ∈ S, (evaluationStructure h0 h1 0 0 D A hcov hest).β ((evaluationStructure h0 h1 0 0 D A hcov hest).X.X.π y) ∈
      (gwSection h0 h1 0 0 D A hcov hest).1.solutionSet) {y : (evaluationStructure h0 h1 0 0 D A hcov hest).X.Obj} (hy : y ∈ S)
    {v : Fin n → (evaluationStructure h0 h1 0 0 D A hcov hest).X.X.PObj.TangentSpace}
    (hv : ∀ j, v j ∈ (evaluationStructure h0 h1 0 0 D A hcov hest).X.X.PObj.submanifoldTangent S y) :
    modelFormValue (evaluationStructure h0 h1 0 0 D A hcov hest) (evaluationStructure_mem h0 h1 0 0 D A hcov hest)
      (gwGammaProduct h0 h1 hmono hlt 0 h3 0 D A hcov n (closedOne _) α) v =
      valueAt (tripleWedge ha fun i => (α i).1).1 (firstEvaluation h0 h1 D A hcov y).down fun j =>
        imageVec Homeomorph.ulift.{1} (isScSmoothMap_firstEvaluation h0 h1 D A hcov) (v j) := by
  have e : gwGammaProduct h0 h1 hmono hlt 0 h3 0 D A hcov n (closedOne _) α = _ := gwGammaProduct_one h0 h1 hmono hlt 0 h3 0 D A hcov n α
  refine (congrArg (fun θ => modelFormValue (evaluationStructure h0 h1 0 0 D A hcov hest) (evaluationStructure_mem h0 h1 0 0 D A hcov hest) θ v)
    e).trans ?_
  exact ev_productForm_of_eqOn (I := 𝓘(ℝ, E)) Homeomorph.ulift.{1} Homeomorph.ulift.{1}
      (evaluationStructure h0 h1 0 0 D A hcov hest) (isScSmoothMap_modelEvaluation h0 h1 0 0 D A hcov) _ _ _ ha hn (fun i => (α i).1) hS
      (fun z hz i => (typeEv_eq_of_mem_solutionSet hJ h0 h1 D A hcov hest (hSs z hz) i 0).1) hy hv

set_option maxHeartbeats 3200000 in -- the section and its orientation are unfolded
/-- **`∫_{(S(∂̄_J), ϑ)} γ^*1 ∧ ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃ = ∫_Q α₁ ∧ α₂ ∧ α₃`** for the solution set with the multisection `λ = 0`, if a frame of a
sheet of the solution set is positive for the canonical orientation exactly if its image under `T ev₁` is positive for the orientation of `Q` by
`ω`. -/
theorem integral_constant_of_orientation {e : ℕ} (hd : 2 * (e + 1) = finrank ℝ E)
    (M : ModelSolutionSet (gwOrientation hJ h0 h1 0 0 D A hcov hest hA).a (2 * e + 1))
    (hΛ : M.Λ = zeroMultisection (gwOrientation hJ h0 h1 0 0 D A hcov hest hA).a.S.A)
    (hc : IsCanonicalFor M.Λ (gwOrientation hJ h0 h1 0 0 D A hcov hest hA).hF.2 (gwOrientation hJ h0 h1 0 0 D A hcov hest hA).hsec
      (gwOrientation hJ h0 h1 0 0 D A hcov hest hA).o (2 * e + 1 + 1) M.T)
    (hor : ∀ (x : (gwOrientation hJ h0 h1 0 0 D A hcov hest hA).a.S.A.Obj)
      (K : KernelBranching (gwOrientation hJ h0 h1 0 0 D A hcov hest hA).a.S.A (gwOrientation hJ h0 h1 0 0 D A hcov hest hA).a.F
        (zeroMultisection (gwOrientation hJ h0 h1 0 0 D A hcov hest hA).a.S.A) x) (i : K.ι) (y : _), y ∈ K.M i →
      ∀ v : Fin (2 * (e + 1)) → (typeModel h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).X.PObj.TangentSpace,
        (∀ j, v j ∈ (typeModel h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).X.PObj.submanifoldTangent (K.M i) y) →
        ((K.orTangent (gwOrientation hJ h0 h1 0 0 D A hcov hest hA).hF.2 (gwOrientation hJ h0 h1 0 0 D A hcov hest hA).hsec
          (gwOrientation hJ h0 h1 0 0 D A hcov hest hA).o i y).IsPos v ↔
            IsPositiveBasis (tangentOrToModel (symplecticOrientation om hd (firstEvaluation h0 h1 D A hcov y).down)) fun j =>
              imageVec Homeomorph.ulift.{1} (isScSmoothMap_firstEvaluation h0 h1 D A hcov) (v j)))
    {a : Fin 3 → ℕ} (ha : ∑ i, a i = 2 * (e + 1)) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (a i)) :
    (M.toOrientedPerturbation (gwOrientation hJ h0 h1 0 0 D A hcov hest hA).ha).integral
        (gwGammaProduct h0 h1 hmono hlt 0 h3 0 D A hcov (2 * e + 1 + 1) (closedOne _) α) =
      symplecticIntegral om hd (tripleWedge ha fun i => (α i).1) := by
  have hA1 := fun {z} hz => typeEv_eq_of_mem_solutionSet hJ h0 h1 D A hcov hest (z := z) hz
  refine integral_eq_orientedIntegral_of_zeroMultisection (gwOrientation hJ h0 h1 0 0 D A hcov hest hA) M hΛ Homeomorph.ulift.{1}
    (gwOrientation hJ h0 h1 0 0 D A hcov hest hA).ha hc (isScSmoothMap_firstEvaluation h0 h1 D A hcov) ?_
    (fun y hy => subsingleton_isotropy_of_mem_solutionSet hJ h0 h1 D A hcov hest y hy) ?_ ?_ (halfBasis hd)
    (orientedByForm_symplecticPower om hd) (tripleWedge ha fun i => (α i).1).2 _ ?_ fun x K i y hy _ v hv => hor x K i y hy v hv
  · exact fun φ => congrArg (fun f : Fin 3 → Q => ULift.up.{1} (f 0)) (modelEvaluation_src_eq_tgt h0 h1 0 0 D A hcov φ)
  · intro y y' hy hy' e
    refine (hA1 hy 0 0).2.symm.trans (Eq.trans ?_ (hA1 hy' 0 0).2)
    exact congrArg (constantClass h0 h1 D) (congrArg ULift.down e)
  · exact fun q => exists_solution_firstEvaluation_eq hJ h0 h1 D A hcov hest q
  · exact fun S hS hSs y hy v hv => ev_gwGammaProduct_constant hJ h0 h1 hmono hlt h3 D A hcov hest (Nat.succ_pos _) ha α hS hSs hy hv

end Three

end GWMemoir.General
