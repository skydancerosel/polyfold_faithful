import GWMemoir.General.WedgeProductAlgebra
import GWMemoir.P1Jc7

/-!
# De Rham cohomology of a manifold and the wedge product of smooth forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, p. 9: the classes
`α₁, …, α_m ∈ H^*(Q; ℝ)` are de Rham classes of the closed manifold `Q`, and `pr₁^*α₁ ∧ … ∧ pr_m^*α_m` is a form on `Q^m`.

The forms on a manifold `M` are the smooth fields of alternating forms on the tangent spaces (`ManifoldForm`,
`ManifoldForm.ContMDiffForm`), and `d` is `ManifoldForm.extDeriv`; every smooth form defines an sc-differential form on the
polyfold `M` (`toScForm`).

## Main results

* `smoothForms I M k`, `extDerivₗ`, `closedForms`, `exactForms`, **`DeRhamCohomology I M k`** `= Hᵏ(M; ℝ)` in every degree,
  `deRhamClassOf`; `TotalDeRham I M = ⨁ₖ Hᵏ(M; ℝ)`.
* `toScFormₗ`: the passage to sc-forms is linear and commutes with `d` (`d_toScFormₗ`).
* `altWedgeAt`: the wedge product of continuous alternating forms, bilinear and continuous; **`smoothWedge`**: the wedge product
  of smooth forms is smooth; **`toScFormₗ_smoothWedge`**: it is the product of the sc-forms.
* `projectionForm`: the form `pr_i^*τ` on `M^m`; `projScMap`: the projection `M^m → M` as an sc-smooth map;
  **`pullback_projScMap`**: `pr_i^*` of the sc-form of `τ` is the sc-form of `pr_i^*τ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir.General

universe u

/-! ## 1. De Rham cohomology -/

section DeRham

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [I.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma chartForm_smul {k : ℕ} (e : OpenPartialHomeomorph M H) (r : ℝ) (τ : ManifoldForm I M k) :
    ManifoldForm.chartForm I e (r • τ) = r • ManifoldForm.chartForm I e τ := by
  funext y; ext v; rfl

/-- **The smooth `k`-forms on `M`.** -/
def smoothForms (k : ℕ) : Submodule ℝ (ManifoldForm I M k) where
  carrier := {τ | ManifoldForm.ContMDiffForm I ∞ τ}
  zero_mem' := ManifoldForm.contMDiffForm_zero_form ∞
  add_mem' h h' := h.add h'
  smul_mem' r τ h := fun x => by
    rw [chartForm_smul]
    exact (h x).const_smul r

variable {I M} in
private lemma extDeriv_smul' {k : ℕ} (r : ℝ) (τ : ManifoldForm I M k) :
    ManifoldForm.extDeriv (r • τ) = r • ManifoldForm.extDeriv τ := by
  funext x
  rw [Pi.smul_apply, ManifoldForm.extDeriv_apply, ManifoldForm.extDeriv_apply, chartForm_smul]
  exact extDerivWithin_smul r _ (I.uniqueDiffOn _ (mem_range_self _))

/-- **The exterior derivative on smooth forms.** -/
def extDerivₗ (k : ℕ) : smoothForms I M k →ₗ[ℝ] smoothForms I M (k + 1) where
  toFun τ := ⟨ManifoldForm.extDeriv τ.1, p1fm_contMDiffForm_extDeriv τ.2⟩
  map_add' τ σ := Subtype.ext (ManifoldForm.extDeriv_add (τ.2.of_le (by simp)) (σ.2.of_le (by simp)))
  map_smul' r τ := Subtype.ext (extDeriv_smul' r τ.1)

/-- **The closed smooth `k`-forms on `M`.** -/
def closedForms (k : ℕ) : Submodule ℝ (smoothForms I M k) := LinearMap.ker (extDerivₗ I M k)

/-- **The exact `k`-forms on `M`**, as a subspace of the closed ones; `0` for `k = 0`. -/
def exactForms : ∀ k : ℕ, Submodule ℝ (closedForms I M k)
  | 0 => ⊥
  | k + 1 => (LinearMap.range (extDerivₗ I M k)).comap (closedForms I M (k + 1)).subtype

/-- **The de Rham cohomology `Hᵏ(M; ℝ)`**: the closed smooth `k`-forms modulo the exact ones. -/
def DeRhamCohomology (k : ℕ) : Type _ := closedForms I M k ⧸ exactForms I M k

instance (k : ℕ) : AddCommGroup (DeRhamCohomology I M k) :=
  inferInstanceAs (AddCommGroup (closedForms I M k ⧸ exactForms I M k))

instance (k : ℕ) : Module ℝ (DeRhamCohomology I M k) := inferInstanceAs (Module ℝ (closedForms I M k ⧸ exactForms I M k))

/-- The class of a closed form. -/
def deRhamClassOf (k : ℕ) : closedForms I M k →ₗ[ℝ] DeRhamCohomology I M k := (exactForms I M k).mkQ

theorem deRhamClassOf_surjective (k : ℕ) : Surjective (deRhamClassOf I M k) := (exactForms I M k).mkQ_surjective

/-- **`H^*(M; ℝ) = ⨁ₖ Hᵏ(M; ℝ)`.** -/
abbrev TotalDeRham : Type _ := DirectSum ℕ fun k => DeRhamCohomology I M k

/-- The class of a closed form of degree `k` as an element of `H^*(M; ℝ)`. -/
def totalDeRhamClass (k : ℕ) : closedForms I M k →ₗ[ℝ] TotalDeRham I M :=
  (DirectSum.lof ℝ ℕ (fun k => DeRhamCohomology I M k) k).comp (deRhamClassOf I M k)

variable {I M}

/-- Two closed forms of positive degree have the same class if they differ by an exact form. -/
theorem deRhamClassOf_eq_iff {k : ℕ} {τ σ : closedForms I M (k + 1)} :
    deRhamClassOf I M (k + 1) τ = deRhamClassOf I M (k + 1) σ ↔ ∃ η, extDerivₗ I M k η = τ.1 - σ.1 :=
  Submodule.Quotient.eq _

/-- In degree `0` the classes are the closed functions. -/
theorem deRhamClassOf_zero_injective : Injective (deRhamClassOf I M 0) := fun _ _ h =>
  sub_eq_zero.1 ((Submodule.mem_bot ℝ).1 ((Submodule.Quotient.eq _).1 h))

/-! ## 2. The sc-form of a smooth form -/

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ M)

/-- **The sc-differential form of a smooth form on `M`**, linear. -/
def toScFormₗ (k : ℕ) : smoothForms I M k →ₗ[ℝ] ScForm (manifoldClass I M h) k where
  toFun τ := toScForm I M h τ.1 τ.2
  map_add' τ σ := p1fm_toScForm_add I M h τ.2 σ.2 (τ + σ).2
  map_smul' r τ := p1fm_toScForm_smul I M h r τ.2 (r • τ).2

theorem toScFormₗ_apply {k : ℕ} (τ : smoothForms I M k) : toScFormₗ h k τ = toScForm I M h τ.1 τ.2 := rfl

/-- The passage to sc-forms commutes with `d`. -/
theorem d_toScFormₗ {k : ℕ} (τ : smoothForms I M k) :
    ScForm.d (toScFormₗ h k τ) = toScFormₗ h (k + 1) (extDerivₗ I M k τ) :=
  p1fm_d_toScForm I M h τ.2 (extDerivₗ I M k τ).2

end DeRham

/-! ## 3. The wedge product of alternating forms on a normed space -/

section WedgeAt

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {k l : ℕ}

private def wedgeBound (k l : ℕ) : ℝ := wedgeCoeff k l * ((k + l).factorial : ℝ)

private lemma norm_altWedge_le (a : F [⋀^Fin k]→L[ℝ] ℝ) (b : F [⋀^Fin l]→L[ℝ] ℝ) (v : Fin (k + l) → F) :
    ‖altWedge a.toAlternatingMap b.toAlternatingMap v‖ ≤ wedgeBound k l * ‖a‖ * ‖b‖ * ∏ i, ‖v i‖ := by
  have hc : 0 ≤ wedgeCoeff k l := by unfold wedgeCoeff; positivity
  rw [altWedge_apply]
  unfold wedgeFun wedgeFunAux
  rw [norm_mul, Real.norm_of_nonneg hc, wedgeBound]
  have key : ∀ σ : Equiv.Perm (Fin (k + l)), ‖((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (a.toAlternatingMap (fun i => v (σ (Fin.cast rfl (Fin.castAdd l i)))) *
        b.toAlternatingMap (fun j => v (σ (Fin.cast rfl (Fin.natAdd k j)))))‖ ≤ ‖a‖ * ‖b‖ * ∏ i, ‖v i‖ := fun σ => by
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
    rw [norm_mul, hs, one_mul, norm_mul]
    have h1 : ‖a.toAlternatingMap (fun i => v (σ (Fin.cast rfl (Fin.castAdd l i))))‖ ≤
        ‖a‖ * ∏ i : Fin k, ‖v (σ (Fin.castAdd l i))‖ := a.le_opNorm _
    have h2 : ‖b.toAlternatingMap (fun j => v (σ (Fin.cast rfl (Fin.natAdd k j))))‖ ≤
        ‖b‖ * ∏ j : Fin l, ‖v (σ (Fin.natAdd k j))‖ := b.le_opNorm _
    refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← Equiv.prod_comp σ fun i => ‖v i‖, Fin.prod_univ_add]
    ring
  calc wedgeCoeff k l * _ ≤ wedgeCoeff k l * ∑ _σ : Equiv.Perm (Fin (k + l)), ‖a‖ * ‖b‖ * ∏ i, ‖v i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun σ _ => key σ) hc
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The wedge product of two continuous alternating forms. -/
def altWedgeAt (a : F [⋀^Fin k]→L[ℝ] ℝ) (b : F [⋀^Fin l]→L[ℝ] ℝ) : F [⋀^Fin (k + l)]→L[ℝ] ℝ :=
  (altWedge a.toAlternatingMap b.toAlternatingMap).mkContinuous _ (norm_altWedge_le a b)

theorem altWedgeAt_apply (a : F [⋀^Fin k]→L[ℝ] ℝ) (b : F [⋀^Fin l]→L[ℝ] ℝ) (v : Fin (k + l) → F) :
    altWedgeAt a b v = altWedge a.toAlternatingMap b.toAlternatingMap v := rfl

/-- `A^*(a ∧ b) = A^*a ∧ A^*b` for a linear map `A`. -/
theorem altWedgeAt_comp (a : F [⋀^Fin k]→L[ℝ] ℝ) (b : F [⋀^Fin l]→L[ℝ] ℝ) (A : G →L[ℝ] F) :
    (altWedgeAt a b).compContinuousLinearMap A =
      altWedgeAt (a.compContinuousLinearMap A) (b.compContinuousLinearMap A) := by
  ext v
  exact congrArg (fun f => f v) (altWedge_compLinearMap a.toAlternatingMap b.toAlternatingMap A.toLinearMap)

variable (F k l) in
/-- The wedge product as a continuous bilinear map. -/
def altWedgeAtL : (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (F [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] (F [⋀^Fin (k + l)]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ altWedgeAt
    (fun a a' b => by
      ext v; exact congrArg (fun f => f v) (altWedge_add_left a.toAlternatingMap a'.toAlternatingMap b.toAlternatingMap))
    (fun r a b => by
      ext v; exact congrArg (fun f => f v) (altWedge_smul_left r a.toAlternatingMap b.toAlternatingMap))
    (fun a b b' => by
      ext v; exact congrArg (fun f => f v) (altWedge_add_right a.toAlternatingMap b.toAlternatingMap b'.toAlternatingMap))
    (fun r a b => by
      ext v; exact congrArg (fun f => f v) (altWedge_smul_right r a.toAlternatingMap b.toAlternatingMap)))
    (wedgeBound k l) fun a b => ContinuousAlternatingMap.opNorm_le_bound _ (by
      unfold wedgeBound wedgeCoeff; positivity) (norm_altWedge_le a b)

theorem altWedgeAtL_apply (a : F [⋀^Fin k]→L[ℝ] ℝ) (b : F [⋀^Fin l]→L[ℝ] ℝ) : altWedgeAtL F k l a b = altWedgeAt a b := rfl

end WedgeAt

/-! ## 4. The wedge product of smooth forms on a manifold -/

section Wedge

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k l : ℕ}

/-- The wedge product of two forms on `M`, `(τ ∧ σ)(x) = τ(x) ∧ σ(x)`. -/
def manifoldWedge (τ : ManifoldForm I M k) (σ : ManifoldForm I M l) : ManifoldForm I M (k + l) := fun x =>
  (altWedgeAt (show F [⋀^Fin k]→L[ℝ] ℝ from τ x) (show F [⋀^Fin l]→L[ℝ] ℝ from σ x) : F [⋀^Fin (k + l)]→L[ℝ] ℝ)

/-- In a chart the wedge product is the wedge product of the expressions. -/
theorem chartForm_manifoldWedge (e : OpenPartialHomeomorph M H) (τ : ManifoldForm I M k) (σ : ManifoldForm I M l) (y : F) :
    ManifoldForm.chartForm I e (manifoldWedge τ σ) y =
      altWedgeAt (ManifoldForm.chartForm I e τ y) (ManifoldForm.chartForm I e σ y) :=
  altWedgeAt_comp (F := F) (G := F) _ _ _

/-- **The wedge product of smooth forms on `M`.** -/
def smoothWedge (τ : smoothForms I M k) (σ : smoothForms I M l) : smoothForms I M (k + l) :=
  ⟨manifoldWedge τ.1 σ.1, fun x => by
    rw [show ManifoldForm.chartForm I (chartAt H x) (manifoldWedge τ.1 σ.1) = fun y =>
      altWedgeAtL F k l (ManifoldForm.chartForm I (chartAt H x) τ.1 y) (ManifoldForm.chartForm I (chartAt H x) σ.1 y) from
      funext fun y => chartForm_manifoldWedge _ _ _ y]
    exact ((altWedgeAtL F k l).contDiff.comp_contDiffOn (τ.2 x)).clm_apply (σ.2 x)⟩

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ M)

/-- **The sc-form of `τ ∧ σ` is the product of the sc-forms of `τ` and `σ`.** -/
theorem toScFormₗ_smoothWedge (τ : smoothForms I M k) (σ : smoothForms I M l) :
    toScFormₗ h (k + l) (smoothWedge τ σ) = scWedge (manifoldClass I M h) k l (toScFormₗ h k τ) (toScFormₗ h l σ) := by
  refine Eq.symm ((mk_scWedge_mk (manifoldStructure I M h) rfl _ _).trans ?_)
  refine congrArg (ScForm.mk (manifoldStructure I M h) rfl) ((epWedge_of_of 0 _ _).trans ?_)
  refine congrArg ((manifoldStructure I M h).X.epFormsInftyOf (k + l) 0) (Subtype.ext (funext fun x => ?_))
  exact (altWedge_compLinearMap _ _ _).symm

end Wedge

/-! ## 5. The projections `M^m → M` -/

section Projections

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {m k : ℕ}

/-- The model of `M^m`. -/
local notation "I^" => ModelWithCorners.pi fun _ : Fin m => I

private lemma proj_target {x : Fin m → M} {y : Fin m → F} (hy : y ∈ (extChartAt (I^) x).target) (i : Fin m) :
    y i ∈ (extChartAt I (x i)).target := by
  simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.trans_target] at hy
  exact ⟨by rw [ModelWithCorners.target_eq, ModelWithCorners.range_eq_univ]; trivial, hy.2 i (mem_univ i)⟩

private lemma proj_eventuallyEq (w : Fin m → M) (i : Fin m) :
    (extChartAt I (w i) ∘ (fun w : Fin m → M => w i) ∘ (extChartAt (I^) w).symm) =ᶠ[𝓝 (extChartAt (I^) w w)]
      fun y => y i := by
  filter_upwards [(isOpen_extChartAt_target (I := I^) w).mem_nhds (mem_extChartAt_target w)] with y hy
  exact congrFun ((extChartAt (I^) w).right_inv hy) i

/-- The projections `M^m → M` are smooth. -/
theorem contMDiff_projection (i : Fin m) : ContMDiff (I^) I ∞ fun w : Fin m → M => w i := fun w => by
  rw [contMDiffAt_iff]
  refine ⟨(continuous_apply i).continuousAt, ?_⟩
  exact ((contDiff_apply ℝ F i).contDiffAt.congr_of_eventuallyEq (proj_eventuallyEq w i)).contDiffWithinAt

/-- **The form `pr_i^*τ` on `M^m`**: `(pr_i^*τ)(w)(v₁, …, v_k) = τ(w_i)(v₁ᵢ, …, v_kᵢ)`. -/
def projFormFun (i : Fin m) (τ : ManifoldForm I M k) : ManifoldForm (I^) (Fin m → M) k := fun w =>
  ((show F [⋀^Fin k]→L[ℝ] ℝ from τ (w i)).compContinuousLinearMap
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => F) i) : (Fin m → F) [⋀^Fin k]→L[ℝ] ℝ)

/-- The derivative of a chart change of `M^m` has the derivatives of the chart changes of `M` as components. -/
private lemma chartChangeDeriv_pi {x p : Fin m → M} (hp : p ∈ (chartAt (ModelPi fun _ : Fin m => H) x).source) (i : Fin m)
    (v : Fin m → F) : chartChangeDeriv (I^) (chartAt (ModelPi fun _ : Fin m => H) x)
      (chartAt (ModelPi fun _ : Fin m => H) p) p v i = chartChangeDeriv I (chartAt H (x i)) (chartAt H (p i)) (p i) (v i) := by
  have hpi : p i ∈ (chartAt H (x i)).source := by
    rw [piChartedSpace_chartAt] at hp
    exact hp i (mem_univ i)
  have h1 := hasFDerivWithinAt_chartChangeDeriv (I := I^) (n := ∞) (by simp) (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.chart_mem_maximalAtlas p) hp (mem_chart_source _ p)
  have h2 := hasFDerivWithinAt_chartChangeDeriv (I := I) (n := ∞) (by simp) (IsManifold.chart_mem_maximalAtlas (x i))
    (IsManifold.chart_mem_maximalAtlas (p i)) hpi (mem_chart_source _ (p i))
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h1 h2
  have h3 := (hasFDerivAt_pi'.1 h1) i
  have h4 := HasFDerivAt.comp (g := I.extendCoordChange (chartAt H (x i)) (chartAt H (p i)))
    ((chartAt (ModelPi fun _ : Fin m => H) x).extend (I^) p) h2
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => F) i).hasFDerivAt
  exact congrArg (fun A : (Fin m → F) →L[ℝ] F => A v) (h3.unique h4)

private lemma chartForm_projFormFun (i : Fin m) (τ : ManifoldForm I M k) (x : Fin m → M) {y : Fin m → F}
    (hy : y ∈ (extChartAt (I^) x).target) :
    ManifoldForm.chartForm (I^) (chartAt (ModelPi fun _ : Fin m => H) x) (projFormFun i τ) y =
      (ManifoldForm.chartForm I (chartAt H (x i)) τ (y i)).compContinuousLinearMap
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => F) i) := by
  have hp : (extChartAt (I^) x).symm y ∈ (chartAt (ModelPi fun _ : Fin m => H) x).source := by
    rw [← extChartAt_source (I := I^)]
    exact (extChartAt (I^) x).map_target hy
  ext v
  exact congrArg (show F [⋀^Fin k]→L[ℝ] ℝ from τ ((extChartAt (I^) x).symm y i))
    (funext fun j => chartChangeDeriv_pi hp i (v j))

/-- **`pr_i^*τ` is smooth for smooth `τ`.** -/
def projectionForm (i : Fin m) (τ : smoothForms I M k) : smoothForms (I^) (Fin m → M) k :=
  ⟨projFormFun i τ.1, fun x => by
    refine ContDiffOn.congr (f := fun y : Fin m → F =>
      (ManifoldForm.chartForm I (chartAt H (x i)) τ.1 (y i)).compContinuousLinearMap
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => F) i)) ?_
      fun y hy => chartForm_projFormFun i τ.1 x hy
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => F) i)).contDiff.comp_contDiffOn
      ((τ.2 (x i)).comp (contDiff_apply ℝ F i).contDiffOn fun y hy => proj_target hy i)⟩

variable {X : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ (Fin m → M))
  {Y : Type 1} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] (h' : Y ≃ₜ M)

private lemma contMDiff_projection' (i : Fin m) :
    ContMDiff (I^) I ∞ (h' ∘ (fun x : X => h'.symm (h x i)) ∘ h.symm) := by
  refine (contMDiff_projection (I := I) (M := M) i).congr fun w => ?_
  simp

/-- **The projection `pr_i : M^m → M`** as an sc-smooth map of polyfolds. -/
def projScMap (i : Fin m) : ScMap (manifoldClass (I^) (Fin m → M) h) (manifoldClass I M h') :=
  p1jcScMap h h' (contMDiff_projection' h h' i)

theorem projScMap_toFun (i : Fin m) (x : X) : (projScMap (I := I) h h' i).toFun x = h'.symm (h x i) :=
  congrFun (p1jc_scMap_toFun h h' (contMDiff_projection' h h' i)) x

private lemma hasFDerivAt_projection (i : Fin m) (w : Fin m → M) :
    HasFDerivAt (extChartAt I (h' ((fun x : X => h'.symm (h x i)) (h.symm w))) ∘
      (h' ∘ (fun x : X => h'.symm (h x i)) ∘ h.symm) ∘ (extChartAt (I^) w).symm)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => F) i) (extChartAt (I^) w w) := by
  have e : h' ((fun x : X => h'.symm (h x i)) (h.symm w)) = w i := by simp
  have e' : (h' ∘ (fun x : X => h'.symm (h x i)) ∘ h.symm) = fun w : Fin m → M => w i := by funext w; simp
  rw [e, e']
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => F) i).hasFDerivAt.congr_of_eventuallyEq
    (proj_eventuallyEq w i)

private lemma projFormFun_eq (i : Fin m) (τ : ManifoldForm I M k) (w : Fin m → M) (v : Fin k → Fin m → F) :
    projFormFun i τ w v = τ (h' ((fun x : X => h'.symm (h x i)) (h.symm w)))
      fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => F) i (v j) := by
  have key : ∀ p : M, p = w i → (show F [⋀^Fin k]→L[ℝ] ℝ from τ (w i)) (fun j => v j i) =
      (show F [⋀^Fin k]→L[ℝ] ℝ from τ p) fun j => v j i := by rintro _ rfl; rfl
  exact key _ (by simp)

private lemma pullback_projScMap_aux (i : Fin m) (τ : ManifoldForm I M k) (hτ : ManifoldForm.ContMDiffForm I ∞ τ)
    (hσ : ManifoldForm.ContMDiffForm (I^) ∞ (projFormFun i τ)) :
    ScMap.pullback (p1jcScMap h h' (contMDiff_projection' h h' i)) k (toScForm I M h' τ hτ) =
      toScForm (I^) (Fin m → M) h (projFormFun i τ) hσ := by
  refine p1jc_pullback_toScForm (I^) (Fin m → M) h I M h' (contMDiff_projection' h h' i)
    (fun _ => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => F) i) ?_ τ hτ (projFormFun i τ) hσ ?_
  · exact hasFDerivAt_projection h h' i
  · exact projFormFun_eq h h' i τ

/-- **`pr_i^*` of the sc-form of `τ` is the sc-form of `pr_i^*τ`.** -/
theorem pullback_projScMap (i : Fin m) (τ : smoothForms I M k) :
    ScMap.pullback (projScMap (I := I) (M := M) h h' i) k (toScFormₗ (I := I) (M := M) h' k τ) =
      toScFormₗ (I := I^) (M := Fin m → M) h k (projectionForm i τ) := by
  rw [toScFormₗ_apply, toScFormₗ_apply]
  exact pullback_projScMap_aux h h' i τ.1 τ.2 (projectionForm i τ).2

end Projections

end GWMemoir.General
