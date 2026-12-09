import GWMemoir.Torus4Final3
import GWMemoir.TorusSheetGraph
import GWMemoir.TorusUnitFormBase

/-!
# The value of a pulled back form from a derivative in charts; the coordinates `ψ₀`

HWZ, *Applications of Polyfold Theory I* (Mem. AMS 248, no. 1179), Theorem 1.12 (p. 9), for
`ev = (ev₁, γ)` on `Z_{0,4}(T^{2n})`; read through the 2021 book, §2.5 (the tangent map,
Theorem 2.3.16), §4.4 (pull-back of forms) and Theorem 16.2.6 (p. 721).

* `t4zl_tangentChartMap_of_hasFDerivAt`: the tangent map of an sc-smooth map in two charts, the
  first with open model, from a Fréchet derivative of the chart representative on level `0`.
* `t4zl_evalFamily_pullback`: `(f^*τ)(α) = τ_{f(y)}(w)` for a form `τ` on a manifold, when the
  vectors `Tf α_j` read `w_j` in the chart of the manifold at `f(y)`.
* `t4zlPsi`: the coordinates `ψ₀ : E × ℂ ≅ ℝ^{2n+2}` of the basis `B = b_E ⊕ (1, i)` through
  `1 × R`, `R : ℂ ≅ ℝ²`; `measurePreserving_t4zlPsi`: `ψ₀` carries `μ_b ⊗ Lebesgue` to Lebesgue.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold MPolyfold

/-! ## 1. The tangent map from a derivative in charts -/

/-- **The tangent map in two charts from a Fréchet derivative on level `0`**: if the model of the
chart `φ` is open and `ψ ∘ f ∘ φ⁻¹` has the derivative `D` at `φ y`, then a tangent vector `α`
at `y` with chart vector `v` is sent by `Tf` to the vector with chart vector `D v`. -/
theorem t4zl_tangentChartMap_of_hasFDerivAt {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : MPolyfold X}
    {Q : MPolyfold Y} {f : X → Y} (hf : P.IsScSmoothMap Q f) {φ : MChart X} (hφ : P.IsChart φ)
    (hO : IsOpen φ.model.O) (hrel : IsRelOpenInQuadrant φ.model.E φ.model.C φ.model.O)
    {ψ : MChart Y} (hψ : Q.IsChart ψ) {α : P.TangentSpace} {y : X}
    (hαb : P.levelVal 1 (P.tangentProj α) = y) (hx : y ∈ φ.source) (hfx : f y ∈ ψ.source)
    {D : φ.model.E 0 →L[ℝ] ψ.model.E 0} (hD : HasFDerivAt (ψ ∘ f ∘ φ.symm) D (φ y)) :
    (tangentChartMap hψ (tangentMap hf α)).2 = D (MPolyfold.chartVec hφ α) := by
  have hα : α ∈ tangentChartSet φ := by
    change P.levelVal 1 (P.tangentProj α) ∈ φ.source
    rw [hαb]; exact hx
  have hfα : f (P.levelVal 1 (P.tangentProj α)) ∈ ψ.source := by rw [hαb]; exact hfx
  rw [tangentChartMap_tangentMap hf hφ hψ hα hfα]
  set s := TangentPre.fdom φ f ψ with hsdef
  have hso : IsOpen s := TangentPre.isOpen_fdom hf φ ψ
  obtain ⟨W, hW, hWs⟩ := φ.exists_isOpen_image_eq (s := s) inter_subset_left hso
  have hUo : IsOpen (φ '' s) := hWs ▸ hO.inter hW
  have hrel' : IsRelOpenInQuadrant φ.model.E φ.model.C (φ '' s) := hWs ▸ hrel.inter_isOpen hW
  have hsm := TangentPre.isScSmoothRetractMap_coord hf hφ hψ subset_rfl hso
  have hbase : φ.model.E.toBase 1 (tangentChartMap hφ α).1 = φ y := by
    rw [tangentChartMap_fst hφ hα, P.toBase_levelLift hφ hα (levelVal_mem _), hαb]
  have hxs : φ y ∈ φ '' s := ⟨_, ⟨hx, hfx⟩, rfl⟩
  have hp : tangentChartMap hφ α ∈ retractTangent φ.model.E φ.model.C (φ '' s) :=
    (TangentPre.mem_retractTangent_image_iff inter_subset_left hso (by rw [hbase]; exact hxs)).2
      (tangentChartMap_mem hφ hα)
  rw [retractTangentMap_apply hsm (ScRetraction.id hrel') (image_id _) hp]
  have hDs : scDeriv (ScRetraction.id hrel').U ((ψ ∘ f ∘ φ.symm) ∘ ScRetraction.id hrel')
      (tangentChartMap hφ α).1 = D := by
    have hx1 : (tangentChartMap hφ α).1 ∈ φ.model.E.lvlSet (φ '' s) 1 := by
      change φ.model.E.toBase 1 (tangentChartMap hφ α).1 ∈ φ '' s
      rw [hbase]; exact hxs
    have hU1 : IsOpen (φ.model.E.lvlSet (φ '' s) 1) :=
      hUo.preimage (φ.model.E.toBase 1).continuous
    refine IsSc1.scDeriv_eq_of_hasFDerivWithinAt
      (hsm.comp_isScSmooth (ScRetraction.id hrel') (image_id _)).isSc1 hx1
      (hU1.uniqueDiffWithinAt hx1) ?_
    have h1 : HasFDerivAt (fun z => (ψ ∘ f ∘ φ.symm) (φ.model.E.toBase 1 z))
        (D.comp (φ.model.E.toBase 1)) (tangentChartMap hφ α).1 :=
      HasFDerivAt.comp _ (by rw [hbase]; exact hD) (φ.model.E.toBase 1).hasFDerivAt
    exact h1.hasFDerivWithinAt
  change scDeriv (ScRetraction.id hrel').U ((ψ ∘ f ∘ φ.symm) ∘ ScRetraction.id hrel')
      (tangentChartMap hφ α).1 (tangentChartMap hφ α).2 = _
  rw [hDs]
  rfl


section Pullback

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ M) {k : ℕ}

/-- **`(f^*τ)(α) = τ_{f(y)}(w)`** for tangent vectors `α_j` over `y` whose images `Tf α_j` read
`w_j` in the chart of the manifold at `f(y)`. -/
theorem t4zl_evalFamily_pullback {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ParacompactSpace Y] {P : MPolyfold Y} {f : Y → X}
    (hf : P.IsScSmoothMap (manifoldMPolyfold I M h) f) (τ : ManifoldForm I M k) (hk : 0 < k)
    {y : Y} {α : Fin k → P.TangentSpace}
    (hαb : ∀ j, P.levelVal 1 (P.tangentProj (α j)) = y) {w : Fin k → F}
    (hw : ∀ j, ∀ y' : (manifoldMPolyfold I M h).Level 1,
      (manifoldMPolyfold I M h).levelVal 1 y' = f y →
      (tangentChartMap (isChart_baseChart h y') (tangentMap hf (α j))).2 = w j) :
    MPolyfold.evalFamily (MPolyfold.formPullback hf (formFamily h τ)) α = τ (h (f y)) w := by
  have hfib : ∀ j, α j ∈ P.tangentFiber (P.tangentProj (α ⟨0, hk⟩)) := fun j =>
    MPolyfold.level_ext ((hαb j).trans (hαb ⟨0, hk⟩).symm)
  rw [MPolyfold.evalFamily, dif_pos hk, dif_pos hfib, MPolyfold.formPullback_apply,
    formFamily_apply, MPolyfold.levelVal_liftLevelOneMap, hαb ⟨0, hk⟩]
  have hK : ∀ j, (tangentChartMap (isChart_baseChart h (MPolyfold.liftLevelOneMap hf
        (P.tangentProj (α ⟨0, hk⟩))))
      (MPolyfold.tangentFiberMap hf (P.tangentProj (α ⟨0, hk⟩)) ⟨α j, hfib j⟩).1).2 = w j := by
    intro j
    rw [show ((MPolyfold.tangentFiberMap hf (P.tangentProj (α ⟨0, hk⟩)) ⟨α j, hfib j⟩).1 :
        (manifoldMPolyfold I M h).TangentSpace) = MPolyfold.tangentMap hf (α j) from
      MPolyfold.coe_tangentFiberMap_apply hf _]
    exact hw j _ (by rw [MPolyfold.levelVal_liftLevelOneMap, hαb ⟨0, hk⟩])
  simp only [hK]

end Pullback

/-! ## 2. The coordinates `ψ₀` -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The identification `R : ℂ ≅ ℝ²` of the chart `χ̂ = R ∘ χ`. -/
abbrev t4zlR : ℂ ≃L[ℝ] E2 := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

variable (E) in
/-- `1 × R : E × ℂ ≅ E × ℝ²`. -/
abbrev t4zlIR : (E × ℂ) ≃L[ℝ] (E × E2) := (ContinuousLinearEquiv.refl ℝ E).prodCongr t4zlR

variable (E) in
/-- **The coordinates `ψ₀ : E × ℂ ≅ ℝ^{2n+2}`** of the basis `B = b_E ⊕ (1, i)` of `E × ℝ²`
(`t4fBasis`), through `1 × R`. -/
def t4zlPsi : (E × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1 + 1)) :=
  (t4zlIR E).trans ((t4fBasis E).equivFunL.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E + 1 + 1)) ℝ).symm)

/-- `(1 × R)(ψ₀⁻¹ e_j) = B_j`. -/
theorem t4zlPsi_symm_single (j : Fin (Module.finrank ℝ E + 1 + 1)) :
    t4zlIR E ((t4zlPsi E).symm (EuclideanSpace.single j 1)) = t4fBasis E j := by
  have h : (t4zlPsi E).symm (EuclideanSpace.single j 1) = (t4zlIR E).symm (t4fBasis E j) := by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    change _ = (EuclideanSpace.equiv (Fin (Module.finrank ℝ E + 1 + 1)) ℝ).symm
      ((t4fBasis E).equivFun (t4zlIR E ((t4zlIR E).symm (t4fBasis E j))))
    rw [ContinuousLinearEquiv.apply_symm_apply]
    ext k
    change _ = (t4fBasis E).equivFun (t4fBasis E j) k
    rw [Module.Basis.equivFun_self]
    simp [eq_comm]
  rw [h, ContinuousLinearEquiv.apply_symm_apply]

/-- **`ψ₀` carries `μ_b ⊗ Lebesgue` to the Lebesgue measure.** -/
theorem measurePreserving_t4zlPsi {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E) :
    MeasurePreserving (t4zlPsi E) ((torusBasis hm₀).addHaar.prod volume) volume := by
  have h1 : MeasurePreserving (t4zlIR E) ((torusBasis hm₀).addHaar.prod (volume : Measure ℂ))
      ((torusBasis hm₀).addHaar.prod (volume : Measure E2)) :=
    (MeasurePreserving.id _).prod Complex.orthonormalBasisOneI.measurePreserving_repr
  have hB : (t4fBasis E).addHaar = (torusBasis hm₀).addHaar.prod (volume : Measure E2) := by
    unfold t4fBasis
    rw [Module.Basis.addHaar_reindex, Module.Basis.prod_addHaar,
      OrthonormalBasis.addHaar_eq_volume]
    congr 1
    exact (Module.Basis.addHaar_reindex _ _).symm
  have h2 : MeasurePreserving ((t4fBasis E).equivFunL.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ E + 1 + 1)) ℝ).symm)
      ((torusBasis hm₀).addHaar.prod (volume : Measure E2)) volume := by
    refine ⟨(ContinuousLinearEquiv.continuous _).measurable, ?_⟩
    rw [← hB, Module.Basis.map_addHaar,
      ← (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E + 1 + 1)) ℝ).addHaar_eq_volume]
    congr 1
    refine Module.Basis.eq_of_apply_eq fun j => ?_
    rw [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    ext k
    simp [Finsupp.single_apply, eq_comm]
  exact h2.comp h1

end GWMemoir
