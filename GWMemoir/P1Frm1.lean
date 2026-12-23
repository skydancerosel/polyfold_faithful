import GWMemoir.P1Fin9

/-!
# The sc-form of a smooth form on a manifold: linearity and the exterior derivative

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 4.4.1, p. 197 (the exterior
derivative), p. 372 (`Ωᵏ_{ep,∞}`), p. 720 (forms on polyfolds); used for Theorem 1.12 (p. 9) of
*Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179.

`GWMemoir.EvaluationForms` attaches to a smooth form `τ` on a manifold `M` the sc-form
`toScForm τ` on the polyfold `M` and treats closed forms.  Here:

* **`p1fm_extD_formFamily`**, **`p1fm_d_toScForm`**: `d (toScForm τ) = toScForm (dτ)` for every
  smooth `τ` (on the constant scale the sc-exterior derivative is the exterior derivative);
* `p1fm_contMDiffForm_extDeriv`: `dτ` is smooth;
* `p1fm_toScForm_add`, `p1fm_toScForm_smul`: `toScForm` is linear;
* `p1fmIntegralₗ`: `τ ↦ ∫_θ̂ τ` is a linear functional; `p1fm_integral_d`: it vanishes on exact
  forms when `∂Z = ∅`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold MPolyfold

universe u

section Forms

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ M) {k : ℕ}

local notation "𝔼[" x "]" => LocalModel.E (MChart.model (manifoldChart I h (chartAt H x)))
local notation "𝕆[" x "]" => LocalModel.O (MChart.model (manifoldChart I h (chartAt H x)))

/-- **The chart formula of `d` for the constant scale** (2021 p. 197): in the chart `chartAt H x₀`,
the local exterior derivative of the chart form of `formFamily τ` is the exterior derivative of the
expression of `τ`. -/
theorem p1fm_chartD_formFamily {τ : ManifoldForm I M k}
    (hτ : ManifoldForm.ContMDiffForm I ∞ τ) (x₀ : M)
    {q : (𝔼[x₀].shift.whitney (k + 1)) 0}
    (hq : q.1 ∈ 𝔼[x₀].shift.lvlSet (𝔼[x₀].lvlSet 𝕆[x₀] 1) 1) :
    chartD (isChart_manifoldChart h (IsManifold.chart_mem_maximalAtlas x₀)) (formFamily h τ) q =
      extDeriv (ManifoldForm.chartForm I (chartAt H x₀) τ) (𝔼[x₀].shift.toBase 1 q.1 : F)
        (fun i => (ScBanach.whitneyVec q i : F)) := by
  have hφ := isChart_manifoldChart h (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x₀)
  have hO := isRelOpen_manifoldChart (I := I) h (chartAt H x₀)
  have hω := (mem_scForms.1 (formFamily_mem_scForms h hτ)).isRetractScForm hφ
  unfold chartD
  rw [retractD_eq_ambientD hO (chartRetraction _) (chartRetraction_retract _) hω
    (ScBanach.mem_whitneySet.2 hq), ambientD_apply]
  have hb1 : ∀ y : 𝔼[x₀] 1, 𝔼[x₀].toBase 1 y = (y : F) := fun y => ScBanach.const_toBase F 1 y
  have ha0 : (𝔼[x₀].shift.toBase 1 q.1 : F) ∈ ((chartAt H x₀).extend I).target := by
    have h1 : 𝔼[x₀].toBase 1 (𝔼[x₀].shift.toBase 1 q.1) ∈ ((chartAt H x₀).extend I).target := hq
    rwa [hb1] at h1
  have hterm : ∀ j : Fin (k + 1),
      scDeriv (F := ScBanach.const ℝ) (𝔼[x₀].whitneySet k 𝕆[x₀])
        (chartForm hφ (formFamily h τ))
        (q.1, 𝔼[x₀].fiberPackL 1 k (j.removeNth (ScBanach.whitneyVec q)))
        (ScBanach.whitneyMk (ScBanach.whitneyVec q j) 0) =
      fderiv ℝ (fun y : F => ManifoldForm.chartForm I (chartAt H x₀) τ y
          (j.removeNth fun i => (ScBanach.whitneyVec q i : F)))
        (𝔼[x₀].shift.toBase 1 q.1 : F) (ScBanach.whitneyVec q j : F) := by
    intro j
    have hz : (𝔼[x₀].whitney k).toBase 1
        (q.1, 𝔼[x₀].fiberPackL 1 k (j.removeNth (ScBanach.whitneyVec q))) =
        ((𝔼[x₀].shift.toBase 1 q.1, (𝔼[x₀].fiberPow k).toBase 1
          (𝔼[x₀].fiberPackL 1 k (j.removeNth (ScBanach.whitneyVec q)))) : (𝔼[x₀].whitney k) 0) :=
      ScBanach.prod_toBase _ _ 1 _
    have hvec : ScBanach.whitneyVec ((𝔼[x₀].whitney k).toBase 1
        (q.1, 𝔼[x₀].fiberPackL 1 k (j.removeNth (ScBanach.whitneyVec q)))) =
        j.removeNth fun i => (ScBanach.whitneyVec q i : F) := by
      funext i
      rw [hz]
      change 𝔼[x₀].fiberVecL 0 k ((𝔼[x₀].fiberPow k).toBase 1
        (𝔼[x₀].fiberPackL 1 k (j.removeNth (ScBanach.whitneyVec q)))) i = _
      rw [ScBanach.fiberVecL_toBase, hb1, ScBanach.fiberVecL_fiberPackL]
    have hp : (𝔼[x₀].whitney k).toBase 1
        (q.1, 𝔼[x₀].fiberPackL 1 k (j.removeNth (ScBanach.whitneyVec q))) ∈
          𝔼[x₀].whitneySet k 𝕆[x₀] := by
      rw [hz]
      exact ScBanach.mem_whitneySet.2 hq
    rw [scDeriv_chartForm_formFamily h hτ x₀ hp (ScBanach.whitneyVec q j), hvec, hz]
  rw [Finset.sum_congr rfl fun j _ => by rw [hterm j]]
  have hdiff : DifferentiableAt ℝ (ManifoldForm.chartForm I (chartAt H x₀) τ)
      (𝔼[x₀].shift.toBase 1 q.1 : F) :=
    ((hτ x₀).differentiableOn (by simp) _ ha0).differentiableAt
      ((chartAt H x₀).isOpen_extend_target.mem_nhds ha0)
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
    (extDeriv_apply hdiff (fun i => (ScBanach.whitneyVec q i : F))).symm
  rw [zsmul_eq_mul]
  push_cast
  rfl

/-- **`d` of `formFamily τ` is `formFamily (dτ)`**, read on `M¹`. -/
theorem p1fm_extD_formFamily {τ : ManifoldForm I M k}
    (hτ : ManifoldForm.ContMDiffForm I ∞ τ) :
    MPolyfold.extD (formFamily h τ) = formLower (formFamily h (ManifoldForm.extDeriv τ)) := by
  have hsc := mem_scForms.1 (formFamily_mem_scForms h hτ)
  funext x
  refine AlternatingMap.ext fun α => ?_
  have hφ := isChart_manifoldChart h (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞)
    (h ((manifoldMPolyfold I M h).levelVal 1 ((manifoldMPolyfold I M h).shift.levelVal 1 x))))
  have hx : (manifoldMPolyfold I M h).shift.levelVal 1 x ∈
      (levelChart hφ ((manifoldMPolyfold I M h).shift.levelVal 1 x)).source :=
    mem_chart_source H _
  rw [extD_apply hφ hsc _ hx α]
  refine (p1fm_chartD_formFamily h hτ _ ?_).trans ?_
  · exact levelLift_mem_lvlSet_one ((manifoldMPolyfold I M h).shift_isChart hφ _) hx
  rw [formLower_apply, formFamily_apply, ManifoldForm.extDeriv_apply, I.range_eq_univ,
    extDerivWithin_univ]
  have h1 := (manifoldMPolyfold I M h).shift.toBase_levelLift
    ((manifoldMPolyfold I M h).shift_isChart hφ ((manifoldMPolyfold I M h).shift.levelVal 1 x)) hx
    (levelVal_mem _)
  have h3 : ∀ i, ((tangentChartMap (isChart_baseChart h ((manifoldMPolyfold I M h).shift.levelVal 1 x))
      (lowerFiberCLM x (α i)).1).2 : F) = (tangentChartMap ((manifoldMPolyfold I M h).shift_isChart hφ
        ((manifoldMPolyfold I M h).shift.levelVal 1 x)) (α i).1).2 := fun i => by
    rw [coe_lowerFiberCLM_apply]
    exact (tangentChartMap_tangentLower_snd hφ (α i) (mem_baseChart_source h _) _).trans
      (ScBanach.const_toBase F 1 _)
  have h4 : ∀ {a b : F} {v w : Fin (k + 1) → F}, a = b → v = w →
      extDeriv (ManifoldForm.chartForm I (chartAt H (h ((manifoldMPolyfold I M h).levelVal 1
        ((manifoldMPolyfold I M h).shift.levelVal 1 x)))) τ) a v =
      extDeriv (ManifoldForm.chartForm I (chartAt H (h ((manifoldMPolyfold I M h).levelVal 1
        ((manifoldMPolyfold I M h).shift.levelVal 1 x)))) τ) b w := by
    rintro a b v w rfl rfl; rfl
  refine h4 ?_ (funext fun i => ?_)
  · have h5 := congrArg (fun z => (z : F)) h1
    refine h5.trans ?_
    rw [levelChart_apply]
    have h6 := (manifoldMPolyfold I M h).toBase_levelLift hφ
      (x := (manifoldMPolyfold I M h).levelVal 1 ((manifoldMPolyfold I M h).shift.levelVal 1 x))
      (mem_chart_source H _) (levelVal_mem _)
    exact (ScBanach.const_toBase F 1 _).symm.trans h6
  · refine Eq.trans ?_ (h3 i).symm
    exact congrFun (ScBanach.whitneyVec_mk _ _) i

/-- **`dτ` is `C^∞`** for a `C^∞` form `τ`. -/
theorem p1fm_contMDiffForm_extDeriv {τ : ManifoldForm I M k}
    (hτ : ManifoldForm.ContMDiffForm I ∞ τ) :
    ManifoldForm.ContMDiffForm I ∞ (ManifoldForm.extDeriv τ) := fun x => by
  have hO : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  have h1 : ContDiffOn ℝ ∞ (fun y => (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ F ℝ)
      (fderiv ℝ (ManifoldForm.chartForm I (chartAt H x) τ) y)) (extChartAt I x).target :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ F ℝ).contDiff.comp_contDiffOn
      ((hτ x).fderiv_of_isOpen hO (by simp))
  refine h1.congr fun y hy => ?_
  have h2 := ManifoldForm.chartForm_extDeriv_of_mem_target
    (IsManifold.chart_mem_maximalAtlas x) (hτ.of_le (by simp)) hy
  rw [h2]
  exact congrArg (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ F ℝ)
    (fderivWithin_of_isOpen hO hy)

variable (I M) in
/-- **`toScForm` commutes with `d`** (2021 p. 720). -/
theorem p1fm_d_toScForm {τ : ManifoldForm I M k} (hτ : ManifoldForm.ContMDiffForm I ∞ τ)
    (hdτ : ManifoldForm.ContMDiffForm I ∞ (ManifoldForm.extDeriv τ)) :
    PolyfoldClass.ScForm.d (toScForm I M h τ hτ) =
      toScForm I M h (ManifoldForm.extDeriv τ) hdτ := by
  refine (PolyfoldClass.ScForm.d_mk (manifoldStructure I M h) rfl _).trans ?_
  rw [EP.epFormsInftyD_of]
  unfold toScForm
  congr 1
  rw [← EP.epFormsInftyOf_epFormsMap (A := (manifoldStructure I M h).X) (k + 1) (Nat.zero_le 1),
    EP.epFormsMap_succ _ _ le_rfl, EP.epFormsMap_self]
  congr 1
  exact Subtype.ext (p1fm_extD_formFamily h hτ)

variable (I M) in
theorem p1fm_toScForm_add {τ σ : ManifoldForm I M k} (hτ : ManifoldForm.ContMDiffForm I ∞ τ)
    (hσ : ManifoldForm.ContMDiffForm I ∞ σ) (hs : ManifoldForm.ContMDiffForm I ∞ (τ + σ)) :
    toScForm I M h (τ + σ) hs = toScForm I M h τ hτ + toScForm I M h σ hσ := by
  refine Eq.trans ?_ (PolyfoldClass.ScForm.mk_add (c := manifoldClass I M h)
    (manifoldStructure I M h) rfl _ _)
  unfold toScForm
  congr 1
  exact map_add ((manifoldStructure I M h).X.epFormsInftyOf k 0)
    ⟨formFamily h τ, formFamily_mem_epForms h hτ⟩ ⟨formFamily h σ, formFamily_mem_epForms h hσ⟩

variable (I M) in
theorem p1fm_toScForm_smul (c : ℝ) {τ : ManifoldForm I M k}
    (hτ : ManifoldForm.ContMDiffForm I ∞ τ) (hs : ManifoldForm.ContMDiffForm I ∞ (c • τ)) :
    toScForm I M h (c • τ) hs = c • toScForm I M h τ hτ := by
  refine Eq.trans ?_ (PolyfoldClass.ScForm.mk_smul (c := manifoldClass I M h)
    (manifoldStructure I M h) rfl _ _)
  unfold toScForm
  congr 1
  exact map_smul ((manifoldStructure I M h).X.epFormsInftyOf k 0) c
    ⟨formFamily h τ, formFamily_mem_epForms h hτ⟩

variable (I M) in
theorem p1fm_toScForm_congr {τ σ : ManifoldForm I M k} (hτ : ManifoldForm.ContMDiffForm I ∞ τ)
    (hσ : ManifoldForm.ContMDiffForm I ∞ σ) (e : τ = σ) :
    toScForm I M h τ hτ = toScForm I M h σ hσ := by
  subst e; rfl

end Forms

section Integral

open PolyfoldClass

variable {Z : Type u} [TopologicalSpace Z] {c : PolyfoldClass Z} {m : ℕ}

/-- **`∫_θ̂` is homogeneous.** -/
theorem p1fm_integral_smul (P : CompactOrientedSuborbifold c m) (r : ℝ) (τ : ScForm c (m + 1)) :
    P.integral (r • τ) = r * P.integral τ := by
  unfold CompactOrientedSuborbifold.integral OrientedSuborbifold.integral OrientedRep.integral
  have e : ∀ (q : PolyfoldStructure Z) (hq : ⟦q⟧ = c),
      ScForm.toStructure q hq (r • τ) = r • ScForm.toStructure q hq τ := fun q hq =>
    map_smul (ScForm.toStructureₗ q hq) r τ
  rw [e]
  simp only [EpGroupoid.FormEval.tameBranchedIntegral, EpGroupoid.FormEval.concreteBranchedIntegral,
    EpGroupoid.branchedIntegral, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- **`∫_θ̂` as a linear functional** on the sc-forms of degree the dimension. -/
def p1fmIntegralₗ (P : CompactOrientedSuborbifold c m) : ScForm c (m + 1) →ₗ[ℝ] ℝ where
  toFun := P.integral
  map_add' τ σ := OrientedSuborbifold.integral_add _ _ _ _ τ σ
  map_smul' r τ := p1fm_integral_smul P r τ

/-- **Exact forms integrate to `0`** when `∂Z = ∅`. -/
theorem p1fm_integral_d (hbd : c.boundary = ∅) (P : CompactOrientedSuborbifold c m)
    (η : ScForm c m) : P.integral (ScForm.d η) = 0 :=
  OrientedSuborbifold.integral_d_eq_zero_all hbd _ _ _ η

end Integral

end GWMemoir
