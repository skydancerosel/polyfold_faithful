import GWMemoir.General.GluedCharts

/-!
# Smooth fields of endomorphisms and smooth vector fields on a surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, pp. 15–16.

Smooth sections of `Hom_ℝ(TS, TS) → S` and of `TS → S`, read in tangent coordinates as in the
definition of an almost complex structure, smooth families of endomorphisms, and holomorphic charts
for an arbitrary almost complex structure `k`.

## Main definitions and results

* `SmoothField A`, `SmoothVectorField ξ`; sums, products, `SmoothField.push`: the field
  `Tg ∘ A ∘ Tg⁻¹` for a diffeomorphism `g`, `SmoothVectorField.push`: the vector field
  `Tg ∘ ξ ∘ g⁻¹`.
* `SmoothFamilyAt A v₀`: `(v, x) ↦ A(v)(x)` is smooth near `{v₀} × S`; `SmoothFamilyAt.deriv`: the
  derivative `DA(v₀)δv` in the parameter is a smooth field.
* `HolChart k φ`: smooth holomorphic charts of `(S, k)`; `exists_holChart`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex

noncomputable section

namespace GWMemoir.General

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
  [TopologicalSpace M'] [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) ∞ M']

/-! ## 1. Fields in tangent coordinates -/

section Coordinates

variable {P : Type*} [TopologicalSpace P] {f : P → M} {g : P → M'}

lemma inTC_add (A B : P → E2 →L[ℝ] E2) (x₀ x : P) :
    inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) f g (fun x => A x + B x) x₀ x =
      inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) f g A x₀ x +
        inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) f g B x₀ x :=
  ContinuousLinearMap.ext fun _ => map_add
    ((trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) (g x₀)).continuousLinearMapAt ℝ (g x)) _ _

lemma inTC_smul (r : ℝ) (A : P → E2 →L[ℝ] E2) (x₀ x : P) :
    inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) f g (fun x => r • A x) x₀ x =
      r • inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) f g A x₀ x :=
  ContinuousLinearMap.ext fun _ => map_smul
    ((trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) (g x₀)).continuousLinearMapAt ℝ (g x)) _ _

end Coordinates

section Composition

variable {F F' F'' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {N N' N'' : Type} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) 1 N]
  [TopologicalSpace N'] [ChartedSpace F' N'] [IsManifold 𝓘(ℝ, F') 1 N']
  [TopologicalSpace N''] [ChartedSpace F'' N''] [IsManifold 𝓘(ℝ, F'') 1 N'']
  {P : Type*} [TopologicalSpace P] {f : P → N} {g : P → N'} {h : P → N''}

/-- The product of two fields of linear maps in tangent coordinates. -/
lemma inTC_clm_comp {x₀ : P} (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀) (hh : ContinuousAt h x₀)
    (B : P → F' →L[ℝ] F'') (A : P → F →L[ℝ] F') :
    ∀ᶠ x in 𝓝 x₀, inTangentCoordinates 𝓘(ℝ, F) 𝓘(ℝ, F'') f h (fun x => (B x).comp (A x)) x₀ x =
      (inTangentCoordinates 𝓘(ℝ, F') 𝓘(ℝ, F'') g h B x₀ x).comp
        (inTangentCoordinates 𝓘(ℝ, F) 𝓘(ℝ, F') f g A x₀ x) := by
  filter_upwards [hf.preimage_mem_nhds (chart_source_mem_nhds F _),
    hg.preimage_mem_nhds (chart_source_mem_nhds F' _),
    hh.preimage_mem_nhds (chart_source_mem_nhds F'' _)] with x h1 h2 h3
  rw [inTangentCoordinates_eq f h _ h1 h3, inTangentCoordinates_eq g h _ h2 h3,
    inTangentCoordinates_eq f g _ h1 h2]
  refine ContinuousLinearMap.ext fun v => ?_
  have h2' : g x ∈ (extChartAt 𝓘(ℝ, F') (g x)).source ∩ (extChartAt 𝓘(ℝ, F') (g x₀)).source ∩
      (extChartAt 𝓘(ℝ, F') (g x)).source := by
    refine ⟨⟨mem_extChartAt_source _, ?_⟩, mem_extChartAt_source _⟩
    rw [extChartAt_source]; exact h2
  have key : ∀ w, tangentCoordChange 𝓘(ℝ, F') (g x₀) (g x) (g x)
      (tangentCoordChange 𝓘(ℝ, F') (g x) (g x₀) (g x) w) = w := fun w => by
    rw [tangentCoordChange_comp h2', tangentCoordChange_self (mem_extChartAt_source _)]
  exact congrArg (fun w => (tangentBundleCore 𝓘(ℝ, F'') N'').coordChange (achart F'' (h x))
    (achart F'' (h x₀)) (h x) (B x w)) (key _).symm

/-- A linear map applied to a vector field, in tangent coordinates. -/
lemma inTC_clm_apply {x₀ : P} (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀) (A : P → F →L[ℝ] F')
    (ξ : P → F) :
    ∀ᶠ x in 𝓝 x₀, tangentCoordChange 𝓘(ℝ, F') (g x) (g x₀) (g x) (A x (ξ x)) =
      inTangentCoordinates 𝓘(ℝ, F) 𝓘(ℝ, F') f g A x₀ x
        (tangentCoordChange 𝓘(ℝ, F) (f x) (f x₀) (f x) (ξ x)) := by
  filter_upwards [hf.preimage_mem_nhds (chart_source_mem_nhds F _),
    hg.preimage_mem_nhds (chart_source_mem_nhds F' _)] with x h1 h2
  rw [inTangentCoordinates_eq f g _ h1 h2]
  have h2' : f x ∈ (extChartAt 𝓘(ℝ, F) (f x)).source ∩ (extChartAt 𝓘(ℝ, F) (f x₀)).source ∩
      (extChartAt 𝓘(ℝ, F) (f x)).source := by
    refine ⟨⟨mem_extChartAt_source _, ?_⟩, mem_extChartAt_source _⟩
    rw [extChartAt_source]; exact h1
  have key : tangentCoordChange 𝓘(ℝ, F) (f x₀) (f x) (f x)
      (tangentCoordChange 𝓘(ℝ, F) (f x) (f x₀) (f x) (ξ x)) = ξ x := by
    rw [tangentCoordChange_comp h2', tangentCoordChange_self (mem_extChartAt_source _)]
  exact congrArg (fun w => (tangentBundleCore 𝓘(ℝ, F') N').coordChange (achart F' (g x))
    (achart F' (g x₀)) (g x) (A x w)) key.symm

end Composition

/-! ## 2. Smooth fields -/

/-- **A smooth section of `Hom_ℝ(TS, TS)`.** -/
def SmoothField (A : M → E2 →L[ℝ] E2) : Prop :=
  ∀ x₀ : M, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞
    (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id A x₀) x₀

lemma smoothField_J (k : AlmostComplexStructure E2 M) : SmoothField k.J := k.smooth

lemma SmoothField.add {A B : M → E2 →L[ℝ] E2} (hA : SmoothField A) (hB : SmoothField B) :
    SmoothField fun x => A x + B x := fun x₀ =>
  ((hA x₀).add (hB x₀)).congr_of_eventuallyEq (Eventually.of_forall fun x => inTC_add A B x₀ x)

lemma SmoothField.smul {A : M → E2 →L[ℝ] E2} (hA : SmoothField A) (r : ℝ) :
    SmoothField fun x => r • A x := fun x₀ => by
  have h : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun _ : M => r) x₀ := contMDiffAt_const
  exact (h.smul (hA x₀)).congr_of_eventuallyEq (Eventually.of_forall fun x => inTC_smul r A x₀ x)

lemma smoothField_zero : SmoothField fun _ : M => (0 : E2 →L[ℝ] E2) := fun x₀ => by
  have : inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (fun _ : M => (0 : E2 →L[ℝ] E2)) x₀ =
      fun _ => 0 := by
    funext x
    exact ContinuousLinearMap.ext fun _ => map_zero
      ((trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x₀).continuousLinearMapAt ℝ x)
  rw [this]; exact contMDiffAt_const

lemma SmoothField.comp {A B : M → E2 →L[ℝ] E2} (hA : SmoothField A) (hB : SmoothField B) :
    SmoothField fun x => (A x).comp (B x) := fun x₀ =>
  ((hA x₀).clm_comp (hB x₀)).congr_of_eventuallyEq
    (inTC_clm_comp continuousAt_id continuousAt_id continuousAt_id A B)

/-- The field `Tg ∘ A ∘ Tg⁻¹` on the target of a diffeomorphism. -/
def pushField (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞) (A : M → E2 →L[ℝ] E2) (y : M') :
    E2 →L[ℝ] E2 :=
  let T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (g.symm y)
  let T' : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm y
  T.comp ((A (g.symm y)).comp T')

lemma SmoothField.push {A : M → E2 →L[ℝ] E2} (hA : SmoothField A)
    (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞) : SmoothField (pushField g A) := by
  intro y₀
  have hs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g.symm y₀ := g.symm.contMDiffAt
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      g.symm (fun y => g (g.symm y)) (fun y => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (g.symm y)) y₀) y₀ := by
    refine ContMDiffAt.mfderiv (n := ∞) (fun _ => g) g.symm ?_ hs (by simp)
    exact ContMDiffAt.comp (y₀, g.symm y₀) (g.contMDiffAt (x := g.symm y₀)) contMDiffAt_snd
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      g.symm g.symm (fun y => A (g.symm y)) y₀) y₀ :=
    ContMDiffAt.comp y₀ (hA (g.symm y₀)) hs
  have h3 := hs.mfderiv_const (m := ∞) (by simp)
  refine (h1.clm_comp (h2.clm_comp h3)).congr_of_eventuallyEq ?_
  have c1 : ContinuousAt (g.symm : M' → M) y₀ := hs.continuousAt
  have c2 : ContinuousAt (fun y => g (g.symm y)) y₀ := by
    simp only [Diffeomorph.apply_symm_apply]; exact continuousAt_id
  have e1 := inTC_clm_comp (f := (id : M' → M')) (g := g.symm) (h := fun y => g (g.symm y))
    continuousAt_id c1 c2 (fun y => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (g.symm y))
    (fun y => (A (g.symm y)).comp (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm y))
  have e2 := inTC_clm_comp (f := (id : M' → M')) (g := g.symm) (h := g.symm)
    continuousAt_id c1 c1 (fun y => A (g.symm y))
    (fun y => (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm y))
  filter_upwards [e1, e2] with y a1 a2
  rw [a2] at a1
  refine Eq.trans ?_ a1
  simp only [Diffeomorph.apply_symm_apply]
  rfl

/-- **A smooth vector field.** -/
def SmoothVectorField (ξ : M → E2) : Prop :=
  ∀ x₀ : M, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun x => tangentCoordChange 𝓘(ℝ, E2) x x₀ x (ξ x)) x₀

lemma SmoothVectorField.add {ξ η : M → E2} (h : SmoothVectorField ξ) (h' : SmoothVectorField η) :
    SmoothVectorField fun x => ξ x + η x := fun x₀ => by
  simp only [map_add]; exact (h x₀).add (h' x₀)

lemma SmoothVectorField.smul {ξ : M → E2} (h : SmoothVectorField ξ) (r : ℝ) :
    SmoothVectorField fun x => r • ξ x := fun x₀ => by
  simp only [map_smul]
  have h' : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun _ : M => r) x₀ := contMDiffAt_const
  exact h'.smul (h x₀)

lemma smoothVectorField_zero : SmoothVectorField fun _ : M => (0 : E2) := fun x₀ => by
  simp only [map_zero]; exact contMDiffAt_const

lemma SmoothField.apply {A : M → E2 →L[ℝ] E2} (hA : SmoothField A) {ξ : M → E2}
    (hξ : SmoothVectorField ξ) : SmoothVectorField fun x => A x (ξ x) := fun x₀ =>
  ((hA x₀).clm_apply (hξ x₀)).congr_of_eventuallyEq
    (inTC_clm_apply (f := id) (g := id) continuousAt_id continuousAt_id A ξ)

/-- The vector field `Tg ∘ ξ ∘ g⁻¹`. -/
def pushVF (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞) (ξ : M → E2) (y : M') : E2 :=
  (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (g.symm y)) (ξ (g.symm y))

lemma SmoothVectorField.push {ξ : M → E2} (hξ : SmoothVectorField ξ)
    (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞) : SmoothVectorField (pushVF g ξ) := by
  intro y₀
  have hs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g.symm y₀ := g.symm.contMDiffAt
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      g.symm (fun y => g (g.symm y)) (fun y => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (g.symm y)) y₀) y₀ := by
    refine ContMDiffAt.mfderiv (n := ∞) (fun _ => g) g.symm ?_ hs (by simp)
    exact ContMDiffAt.comp (y₀, g.symm y₀) (g.contMDiffAt (x := g.symm y₀)) contMDiffAt_snd
  have h2 := ContMDiffAt.comp y₀ (hξ (g.symm y₀)) hs
  refine (h1.clm_apply h2).congr_of_eventuallyEq ?_
  have c2 : ContinuousAt (fun y => g (g.symm y)) y₀ := by
    simp only [Diffeomorph.apply_symm_apply]; exact continuousAt_id
  filter_upwards [inTC_clm_apply (f := g.symm) (g := fun y => g (g.symm y)) hs.continuousAt c2
    (fun y => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (g.symm y)) (fun y => ξ (g.symm y))] with y a1
  refine Eq.trans ?_ a1
  simp only [Diffeomorph.apply_symm_apply]
  rfl

/-! ## 3. Smooth families of fields -/

section Families

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **A smooth family of fields** near `{v₀} × S`. -/
def SmoothFamilyAt (A : W → M → E2 →L[ℝ] E2) (v₀ : W) : Prop :=
  ∀ x₀ : M, ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2 →L[ℝ] E2) ∞
    (fun z : W × M => inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (A z.1) x₀ z.2) (v₀, x₀)

lemma smoothFamilyAt_const {A : M → E2 →L[ℝ] E2} (hA : SmoothField A) (v₀ : W) :
    SmoothFamilyAt (fun _ => A) v₀ := fun x₀ =>
  ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (v₀, x₀) (hA x₀) contMDiffAt_snd

lemma SmoothFamilyAt.smoothField {A : W → M → E2 →L[ℝ] E2} {v₀ : W} (h : SmoothFamilyAt A v₀) :
    SmoothField (A v₀) := fun x₀ =>
  ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) x₀ (f := fun x : M => (v₀, x)) (h x₀)
    (contMDiffAt_const.prodMk contMDiffAt_id)

/-- The coordinate reading of a field at a fixed point `x` is a continuous linear map. -/
def inTCL (x₀ x : M) : (E2 →L[ℝ] E2) →L[ℝ] (E2 →L[ℝ] E2) :=
  ((ContinuousLinearMap.compL ℝ E2 E2 E2
      ((tangentBundleCore 𝓘(ℝ, E2) M).coordChange (achart E2 x) (achart E2 x₀) x))).comp
    ((ContinuousLinearMap.compL ℝ E2 E2 E2).flip
      ((tangentBundleCore 𝓘(ℝ, E2) M).coordChange (achart E2 x₀) (achart E2 x) x))

lemma inTCL_apply {x₀ x : M} (hx : x ∈ (chartAt E2 x₀).source) (A : M → E2 →L[ℝ] E2) :
    inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id A x₀ x = inTCL x₀ x (A x) := by
  rw [inTangentCoordinates_eq (f := id) (g := id) _ hx hx]; rfl

lemma inTCL_injective {x₀ x : M} (hx : x ∈ (chartAt E2 x₀).source) :
    Injective (inTCL x₀ x : (E2 →L[ℝ] E2) → (E2 →L[ℝ] E2)) := by
  have hx' : x ∈ (extChartAt 𝓘(ℝ, E2) x₀).source := by rwa [extChartAt_source]
  have k1 : ∀ w, tangentCoordChange 𝓘(ℝ, E2) x₀ x x (tangentCoordChange 𝓘(ℝ, E2) x x₀ x w) = w :=
    fun w => by
      rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hx'⟩, mem_extChartAt_source _⟩,
        tangentCoordChange_self (mem_extChartAt_source _)]
  intro A B h
  ext1 v
  have h1 := congrArg (fun L : E2 →L[ℝ] E2 => tangentCoordChange 𝓘(ℝ, E2) x₀ x x
    (L (tangentCoordChange 𝓘(ℝ, E2) x x₀ x v))) h
  change tangentCoordChange 𝓘(ℝ, E2) x₀ x x (tangentCoordChange 𝓘(ℝ, E2) x x₀ x
      (A (tangentCoordChange 𝓘(ℝ, E2) x₀ x x (tangentCoordChange 𝓘(ℝ, E2) x x₀ x v)))) =
    tangentCoordChange 𝓘(ℝ, E2) x₀ x x (tangentCoordChange 𝓘(ℝ, E2) x x₀ x
      (B (tangentCoordChange 𝓘(ℝ, E2) x₀ x x (tangentCoordChange 𝓘(ℝ, E2) x x₀ x v)))) at h1
  rwa [k1, k1, k1] at h1

/-- For a fixed point `x` the family `v ↦ A(v)(x)` is smooth. -/
lemma SmoothFamilyAt.contDiffAt {A : W → M → E2 →L[ℝ] E2} {v₀ : W} (h : SmoothFamilyAt A v₀)
    (x : M) : ContDiffAt ℝ ∞ (fun v => A v x) v₀ := by
  have hx : x ∈ (chartAt E2 x).source := mem_chart_source E2 x
  have h1 : ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, E2 →L[ℝ] E2) ∞
      (fun v => inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (A v) x x) v₀ :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) v₀ (f := fun v : W => (v, x)) (h x)
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have h2 := contMDiffAt_iff_contDiffAt.1 h1
  have e : (fun v => inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (A v) x x) = fun v => A v x := by
    funext v
    rw [inTCL_apply hx]
    ext1 w
    change tangentCoordChange 𝓘(ℝ, E2) x x x (A v x (tangentCoordChange 𝓘(ℝ, E2) x x x w)) = _
    rw [tangentCoordChange_self (mem_extChartAt_source _),
      tangentCoordChange_self (mem_extChartAt_source _)]
  rwa [e] at h2

/-- **The derivative of a smooth family in the direction `δ` is a smooth field.** -/
theorem SmoothFamilyAt.deriv {A : W → M → E2 →L[ℝ] E2} {v₀ : W} (h : SmoothFamilyAt A v₀)
    (δ : W) : SmoothField fun x => fderiv ℝ (fun v => A v x) v₀ δ := by
  intro x₀
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, W →L[ℝ] (E2 →L[ℝ] E2)) ∞ (inTangentCoordinates 𝓘(ℝ, W)
      𝓘(ℝ, E2 →L[ℝ] E2) (fun _ : M => v₀)
      (fun x => inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (A v₀) x₀ x)
      (fun x => mfderiv 𝓘(ℝ, W) 𝓘(ℝ, E2 →L[ℝ] E2)
        (fun v => inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (A v) x₀ x) v₀) x₀) x₀ := by
    refine ContMDiffAt.mfderiv (n := ∞)
      (fun (x : M) (v : W) => inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (A v) x₀ x)
      (fun _ => v₀) ?_ contMDiffAt_const (by simp)
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (x₀, v₀)
      (f := fun z : M × W => (z.2, z.1)) (h x₀) (contMDiffAt_snd.prodMk contMDiffAt_fst)
  have e0 := inTangentCoordinates_model_space (I := 𝓘(ℝ, W)) (I' := 𝓘(ℝ, E2 →L[ℝ] E2))
    (fun _ : M => v₀) (fun x => inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (A v₀) x₀ x)
    (fun x => (show W →L[ℝ] (E2 →L[ℝ] E2) from mfderiv 𝓘(ℝ, W) 𝓘(ℝ, E2 →L[ℝ] E2)
        (fun v => inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (A v) x₀ x) v₀)) x₀
  replace h1 := h1.congr_of_eventuallyEq
    (Eventually.of_forall fun x => (congrFun e0 x).symm)
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (fun x => (show W →L[ℝ] (E2 →L[ℝ] E2) from
      mfderiv 𝓘(ℝ, W) 𝓘(ℝ, E2 →L[ℝ] E2)
        (fun v => inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (A v) x₀ x) v₀) δ) x₀ :=
    h1.clm_apply contMDiffAt_const
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [chart_source_mem_nhds E2 x₀] with x hx
  have e : (fun v => inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (A v) x₀ x) =
      fun v => inTCL x₀ x (A v x) := funext fun v => inTCL_apply hx _
  rw [inTCL_apply hx, e, mfderiv_eq_fderiv]
  have d := ((h.contDiffAt x).differentiableAt (by simp)).hasFDerivAt
  exact (congrArg (fun L : W →L[ℝ] (E2 →L[ℝ] E2) => L δ)
    ((inTCL x₀ x).hasFDerivAt.comp v₀ d).fderiv).symm

/-- Change of the parameter. -/
lemma SmoothFamilyAt.comp {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {A : W → M → E2 →L[ℝ] E2} {τ : W' → W} {u₀ : W'} (h : SmoothFamilyAt A (τ u₀))
    (hτ : ContDiffAt ℝ ∞ τ u₀) : SmoothFamilyAt (fun u => A (τ u)) u₀ := fun x₀ =>
  ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (u₀, x₀) (f := fun z : W' × M => (τ z.1, z.2))
    (h x₀) ((ContMDiffAt.comp (I' := 𝓘(ℝ, W')) (u₀, x₀) hτ.contMDiffAt contMDiffAt_fst).prodMk
      contMDiffAt_snd)

end Families

/-! ## 4. Holomorphic charts for an almost complex structure -/

/-- The derivative `T_y S → ℂ` of a complex-valued function. -/
def dC (f : M → ℂ) (y : M) : E2 →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) f y

/-- **A smooth holomorphic chart of `(S, k)`.** -/
structure HolChart (k : AlmostComplexStructure E2 M) (φ : OpenPartialHomeomorph M ℂ) : Prop where
  smooth : ∀ y ∈ φ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ φ y
  smooth_symm : ∀ z ∈ φ.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm z
  holo : ∀ y ∈ φ.source, ∀ v, dC φ y (k.J y v) = I * dC φ y v

/-- Isothermal coordinates: every point of `S` lies in a holomorphic chart of `(S, k)`. -/
theorem exists_holChart {m : ℕ} (X : NodalSurface m) (k : AlmostComplexStructure E2 X.S) (x : X.S) :
    ∃ φ : OpenPartialHomeomorph X.S ℂ, HolChart k φ ∧ x ∈ φ.source := by
  obtain ⟨φ, h, hx, -⟩ := p1so_exists_holChart (withJ X k) x
  exact ⟨φ, ⟨h.smooth, h.smooth_symm, h.holo⟩, hx⟩

/-- The derivative of the inverse of a chart. -/
def dCsymm (φ : OpenPartialHomeomorph M ℂ) (y : M) : ℂ →L[ℝ] E2 :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ y)

namespace HolChart

variable {k : AlmostComplexStructure E2 M} {φ ψ : OpenPartialHomeomorph M ℂ}

lemma dCsymm_dC (h : HolChart k φ) {y : M} (hy : y ∈ φ.source) (v : E2) :
    dCsymm φ y (dC φ y v) = v := by
  have h1 := (h.smooth y hy).mdifferentiableAt (by simp)
  have h2 := (h.smooth_symm _ (φ.map_source hy)).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp y h2 h1
  have h4 : (φ.symm ∘ φ) =ᶠ[𝓝 y] id := φ.eventually_left_inverse hy
  rw [h4.mfderiv_eq, mfderiv_id] at h3
  exact (congrArg (fun L => L v) h3).symm

lemma dC_dCsymm (h : HolChart k φ) {y : M} (hy : y ∈ φ.source) (w : ℂ) :
    dC φ y (dCsymm φ y w) = w := by
  have h1 := (h.smooth y hy).mdifferentiableAt (by simp)
  have h2 := (h.smooth_symm _ (φ.map_source hy)).mdifferentiableAt (by simp)
  have h0 : φ.symm (φ y) = y := φ.left_inv hy
  have h1' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (φ.symm (φ y)) := by rwa [h0]
  have h3 := mfderiv_comp (φ y) h1' h2
  have h4 : (φ ∘ φ.symm) =ᶠ[𝓝 (φ y)] id := φ.eventually_right_inverse (φ.map_source hy)
  rw [h4.mfderiv_eq, mfderiv_id] at h3
  have h5 := congrArg (fun L => L w) h3
  change w = dC φ (φ.symm (φ y)) (dCsymm φ y w) at h5
  rw [h0] at h5
  exact h5.symm

lemma dC_injective (h : HolChart k φ) {y : M} (hy : y ∈ φ.source) : Injective (dC φ y) :=
  LeftInverse.injective (h.dCsymm_dC hy)

end HolChart

end GWMemoir.General
