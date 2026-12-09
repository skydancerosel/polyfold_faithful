import GWMemoir.Torus4Final2

/-!
# The form `τ = vol_Λ ⊗ b` on `T^{2n} × M̄_{0,4}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
invariant `∫ ev^*τ` for a closed form `τ` on the target), for the target
`T^{2n} × M̄_{0,4} = T^{2n} × S²` of `ev = (ev₁, γ)`; the sc-forms of a manifold are those of the
2021 book, p. 720 (`toScForm`).

`b` is the bump `t4γBump` of `GWMemoir.Torus4Gamma5` (supported in `B(−1, ½)`, `∫ b = 1`) read
in the coordinate `κ = χ(w)` of `S²`, `χ = nodeU_chart`, extended by `0` (its support is a
compact subset of the domain `S² \ {−e₂}` of `χ`).  With `χ̂ = R ∘ χ` (`R : ℂ ≃ ℝ²` the
coordinates in the basis `1, i`), a chart of `S²`, and a basis `B` of `E × ℝ²`, the form is

  `τ_(x, w) = b(χ(w)) · det_B ∘ (1 × Dχ̂(w))`

on `T_xT^{2n} × T_wS² = E × ℝ²` (the tangent spaces read in the charts of the torus, whose
changes are translations); for the product basis `B = b_E ⊕ (1, i)` this is `vol_Λ ∧ b(κ) dκ`.
In the chart at `(x₀, w₀)` it reads `b(χ(w)) · det_B ∘ (1 × D(χ̂ ∘ c_{w₀}⁻¹))` (`t4f_chartForm`).

## What is formalized

* `t4fChi`, **`t4fChi_mem`**: `χ̂` is a chart of the maximal atlas of `S²`.
* `t4fBump`, `t4fBump_contMDiffAt`, `t4fBump_tsupport`: the bump on `S²`.
* `t4f_chartChangeDeriv_prod`: the chart changes of a product of charts.
* `t4fFormD` (any constant `D` in place of `det_B`), **`t4fFormD_contMDiff`**,
  **`t4fFormD_extDeriv`** (closed: its degree is the dimension); **`t4fForm`** (`D = det_B`).
* **`t4fTau`**: the sc-form `τ = vol_Λ ⊗ b` on the polyfold `T^{2n} × S²`, closed (`t4fTau_d`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. The chart `χ̂` and the bump on `S²` -/

section Sphere

/-- **The chart `χ̂ = R ∘ χ` of `S²`**, `χ = nodeU_chart` (`S² \ {−e₂} → ℂ`), `R : ℂ ≃ ℝ²`. -/
def t4fChi : OpenPartialHomeomorph S2 E2 :=
  nodeU_chart.transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph

lemma t4fChi_source : t4fChi.source = nodeU_chart.source := rfl

lemma t4fChi_apply (w : S2) : t4fChi w = Complex.orthonormalBasisOneI.repr (nodeU_chart w) := rfl

/-- **`χ̂` is a chart of the maximal atlas of `S²`**: it is smooth with smooth inverse. -/
theorem t4fChi_mem : t4fChi ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2 := by
  refine t4fChi.mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · intro w hw
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ nodeU_chart w :=
      contMDiffAt_holChart (s := -1) (hs := by norm_num) hw
    have h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (Complex.orthonormalBasisOneI.repr : ℂ → E2) :=
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contMDiff
    exact (h2.contMDiffAt.comp w h1).contMDiffWithinAt
  · intro z _
    have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ nodeU_chart.symm :=
      contMDiff_holChart_symm (-1) (by norm_num)
    have h2 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞
        (Complex.orthonormalBasisOneI.repr.symm : E2 → ℂ) :=
      Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contMDiff
    exact (h1.comp h2).contMDiffAt.contMDiffWithinAt

/-- **The bump `b ∘ χ` on `S²`**, extended by `0` off the domain of `χ`. -/
def t4fBump (w : S2) : ℝ := by
  classical
  exact if w ∈ nodeU_chart.source then t4γBump (nodeU_chart w) else 0

lemma t4fBump_of_mem {w : S2} (hw : w ∈ nodeU_chart.source) :
    t4fBump w = t4γBump (nodeU_chart w) := by
  classical
  unfold t4fBump
  exact if_pos hw

lemma t4fBump_of_not_mem {w : S2} (hw : w ∉ nodeU_chart.source) : t4fBump w = 0 := by
  classical
  unfold t4fBump
  exact if_neg hw

/-- The compact set `χ⁻¹(B̄(−1, ½))`. -/
def t4fK : Set S2 := nodeU_chart.symm '' Metric.closedBall (-1 : ℂ) (1 / 2)

lemma isCompact_t4fK : IsCompact t4fK :=
  (isCompact_closedBall _ _).image (contMDiff_holChart_symm (-1) (by norm_num)).continuous

lemma t4fK_subset : t4fK ⊆ nodeU_chart.source := by
  rintro _ ⟨z, -, rfl⟩
  exact nodeU_chart.map_target (by
    change z ∈ (holChart (-1) (by norm_num)).target
    exact mem_univ z)

lemma t4fBump_support : support t4fBump ⊆ t4fK := by
  intro w hw
  by_cases hs : w ∈ nodeU_chart.source
  · refine ⟨nodeU_chart w, ?_, nodeU_chart.left_inv hs⟩
    rw [mem_support, t4fBump_of_mem hs] at hw
    by_contra hb
    exact hw (t4γBump_eq_zero (by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hb
      exact (not_le.1 hb).le))
  · exact absurd (t4fBump_of_not_mem hs) hw

lemma t4fBump_tsupport : tsupport t4fBump ⊆ t4fK :=
  closure_minimal t4fBump_support isCompact_t4fK.isClosed

lemma t4fBump_tsupport_subset : tsupport t4fBump ⊆ nodeU_chart.source :=
  t4fBump_tsupport.trans t4fK_subset

/-- `b ∘ χ` is smooth on the domain of `χ`. -/
theorem t4fBump_contMDiffAt {w : S2} (hw : w ∈ nodeU_chart.source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ) ∞ t4fBump w := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (fun w => t4γBump (nodeU_chart w)) w :=
    t4γBump_contDiff.contMDiff.contMDiffAt.comp w
      (contMDiffAt_holChart (s := -1) (hs := by norm_num) hw)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [nodeU_chart.open_source.mem_nhds hw] with w' hw'
  exact t4fBump_of_mem hw'

end Sphere

/-! ## 2. Chart changes of products -/

section Prod

variable {E₁ E₂ H₁ H₂ M₁ M₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₁] [TopologicalSpace H₂]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂} [I₁.Boundaryless]
  [I₂.Boundaryless] [TopologicalSpace M₁] [TopologicalSpace M₂] [ChartedSpace H₁ M₁]
  [ChartedSpace H₂ M₂] [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂]

omit [I₁.Boundaryless] [IsManifold I₁ ∞ M₁] in
lemma t4f_differentiableAt_extendCoordChange {I : ModelWithCorners ℝ E₁ H₁} [I.Boundaryless]
    [IsManifold I ∞ M₁] {e e' : OpenPartialHomeomorph M₁ H₁}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M₁) (he' : e' ∈ IsManifold.maximalAtlas I ∞ M₁)
    {x : M₁} (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    DifferentiableAt ℝ (I.extendCoordChange e e') (e.extend I x) := by
  have hmem := I.extendCoordChange_source_mem_nhdsWithin' hx hx'
  rw [ModelWithCorners.Boundaryless.range_eq_univ, nhdsWithin_univ] at hmem
  exact ((I.contDiffOn_extendCoordChange he he').contDiffAt hmem).differentiableAt (by simp)

/-- **The chart changes of a product of charts are the products of the chart changes.** -/
theorem t4f_chartChangeDeriv_prod {e₁ e₁' : OpenPartialHomeomorph M₁ H₁}
    {e₂ e₂' : OpenPartialHomeomorph M₂ H₂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I₁ ∞ M₁) (he₁' : e₁' ∈ IsManifold.maximalAtlas I₁ ∞ M₁)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I₂ ∞ M₂) (he₂' : e₂' ∈ IsManifold.maximalAtlas I₂ ∞ M₂)
    {x : M₁ × M₂} (h1 : x.1 ∈ e₁.source) (h1' : x.1 ∈ e₁'.source) (h2 : x.2 ∈ e₂.source)
    (h2' : x.2 ∈ e₂'.source) :
    chartChangeDeriv (I₁.prod I₂) (e₁.prod e₂) (e₁'.prod e₂') x =
      (chartChangeDeriv I₁ e₁ e₁' x.1).prodMap (chartChangeDeriv I₂ e₂ e₂' x.2) := by
  unfold chartChangeDeriv
  rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ,
    ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ,
    ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
  have hfun : ⇑((I₁.prod I₂).extendCoordChange (e₁.prod e₂) (e₁'.prod e₂')) =
      Prod.map (I₁.extendCoordChange e₁ e₁') (I₂.extendCoordChange e₂ e₂') := by
    funext y
    simp only [ModelWithCorners.extendCoordChange, OpenPartialHomeomorph.extend,
      PartialEquiv.coe_trans, PartialEquiv.coe_trans_symm, Function.comp_apply]
    rfl
  have hpt : (e₁.prod e₂).extend (I₁.prod I₂) x = (e₁.extend I₁ x.1, e₂.extend I₂ x.2) := by
    simp
  rw [hfun, hpt]
  exact ((t4f_differentiableAt_extendCoordChange he₁ he₁' h1 h1').hasFDerivAt.prodMap
    (e₁.extend I₁ x.1, e₂.extend I₂ x.2)
    (t4f_differentiableAt_extendCoordChange he₂ he₂' h2 h2').hasFDerivAt).fderiv

end Prod

/-! ## 3. The form `τ` -/

section Form

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : TorusLattice E}

/-- The model of `T^{2n} × S²`. -/
abbrev t4fI (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ModelWithCorners ℝ (E × E2) (ModelProd E E2) :=
  𝓘(ℝ, E).prod 𝓘(ℝ, E2)

/-- The degree `2n + 2` of `τ`. -/
abbrev t4fDeg (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℕ :=
  Module.finrank ℝ E + 2

/-- **The basis `B = b_E ⊕ (1, i)` of `E × ℝ²`**: the standard basis of `E` followed by that of
`ℝ² ≅ ℂ`. -/
def t4fBasis (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Module.Basis (Fin (t4fDeg E)) ℝ (E × E2) :=
  ((Module.finBasis ℝ E).prod (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).reindex finSumFinEquiv

/-- `det_B` as a continuous alternating map. -/
def t4fDet {k : ℕ} (b : Module.Basis (Fin k) ℝ (E × E2)) : (E × E2) [⋀^Fin k]→L[ℝ] ℝ :=
  { b.det with
    cont := by
      have h : (fun v => b.det v) = fun v => (b.toMatrix v).det := funext fun v => b.det_apply v
      change Continuous fun v => b.det v
      rw [h]
      refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
      simp only [Module.Basis.toMatrix_apply]
      exact ((LinearMap.continuous_of_finiteDimensional (b.coord i)).comp (continuous_apply j)) }

@[simp] lemma t4fDet_apply {k : ℕ} (b : Module.Basis (Fin k) ℝ (E × E2)) (v : Fin k → E × E2) :
    t4fDet b v = b.det v := rfl

variable {k : ℕ}

/-- The linear map `1 × Dχ̂(w)` (the derivative of `χ̂` read in the chart at `w`). -/
abbrev t4fA (w : S2) : (E × E2) →L[ℝ] (E × E2) :=
  (ContinuousLinearMap.id ℝ E).prodMap (chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 w) t4fChi w)

variable (L) in
/-- **The form `D ⊗ b` on `T^{2n} × S²`**: `(x, w) ↦ b(χ(w)) · D ∘ (1 × Dχ̂(w))`; for
`D = det_B` this is `vol_Λ ⊗ b`. -/
def t4fFormD (D : (E × E2) [⋀^Fin k]→L[ℝ] ℝ) : ManifoldForm (t4fI E) (TorusQ L × S2) k :=
  fun p => t4fBump p.2 • D.compContinuousLinearMap (t4fA p.2)

/-- The torus part of the chart changes is the identity. -/
lemma t4f_torus_ccd {x y z : TorusQ L} (hx : z ∈ (chartAt E x).source)
    (hy : z ∈ (chartAt E y).source) :
    chartChangeDeriv 𝓘(ℝ, E) (chartAt E x) (chartAt E y) z = ContinuousLinearMap.id ℝ E := by
  rw [← tangentCoordChange_eq_chartChangeDeriv]
  exact torus_tcc L hx hy

/-- **The expression of `D ⊗ b` in the chart at `(x₀, w₀)`**:
`y ↦ b(χ(w)) · D ∘ (1 × D(χ̂ ∘ c_{w₀}⁻¹)(y₂))`, `w = c_{w₀}⁻¹(y₂)`. -/
theorem t4f_chartForm (D : (E × E2) [⋀^Fin k]→L[ℝ] ℝ) (x₀ : TorusQ L × S2)
    {y : E × E2} (hy : y ∈ (extChartAt (t4fI E) x₀).target) :
    ManifoldForm.chartForm (t4fI E) (chartAt (ModelProd E E2) x₀) (t4fFormD L D) y =
      t4fBump ((extChartAt 𝓘(ℝ, E2) x₀.2).symm y.2) •
        D.compContinuousLinearMap ((ContinuousLinearMap.id ℝ E).prodMap
          (chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 x₀.2) t4fChi
            ((extChartAt 𝓘(ℝ, E2) x₀.2).symm y.2))) := by
  set p := (extChartAt (t4fI E) x₀).symm y with hp
  have hps : p ∈ (chartAt (ModelProd E E2) x₀).source := by
    rw [← extChartAt_source (I := t4fI E)]
    exact (extChartAt (t4fI E) x₀).map_target hy
  have hp2 : p.2 = (extChartAt 𝓘(ℝ, E2) x₀.2).symm y.2 := by
    rw [hp, extChartAt_prod]; rfl
  have h1 : p.1 ∈ (chartAt E x₀.1).source := hps.1
  have h2 : p.2 ∈ (chartAt E2 x₀.2).source := hps.2
  have hcc : chartChangeDeriv (t4fI E) (chartAt (ModelProd E E2) x₀)
      (chartAt (ModelProd E E2) p) p =
      (ContinuousLinearMap.id ℝ E).prodMap
        (chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 x₀.2) (chartAt E2 p.2) p.2) := by
    rw [show chartAt (ModelProd E E2) x₀ = (chartAt E x₀.1).prod (chartAt E2 x₀.2) from rfl,
      show chartAt (ModelProd E E2) p = (chartAt E p.1).prod (chartAt E2 p.2) from rfl,
      t4f_chartChangeDeriv_prod (IsManifold.chart_mem_maximalAtlas _)
        (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
        (IsManifold.chart_mem_maximalAtlas _) h1 (mem_chart_source E p.1) h2
        (mem_chart_source E2 p.2), t4f_torus_ccd h1 (mem_chart_source E p.1)]
  rw [← hp2]
  ext v
  rw [ManifoldForm.chartForm_apply]
  change t4fFormD L D p (chartChangeDeriv (t4fI E) (chartAt (ModelProd E E2) x₀)
    (chartAt (ModelProd E E2) p) p ∘ v) = _
  rw [hcc]
  by_cases hχ : p.2 ∈ t4fChi.source
  · have key : ∀ u : E × E2, t4fA p.2 ((ContinuousLinearMap.id ℝ E).prodMap
        (chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 x₀.2) (chartAt E2 p.2) p.2) u) =
        (ContinuousLinearMap.id ℝ E).prodMap
          (chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 x₀.2) t4fChi p.2) u := fun u => by
      have hc := chartChangeDeriv_comp_apply (n := ∞) (by simp)
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) x₀.2)
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) p.2) t4fChi_mem h2
        (mem_chart_source E2 p.2) hχ u.2
      simp only [t4fA, ContinuousLinearMap.coe_prodMap', Prod.map, ContinuousLinearMap.coe_id',
        id, hc]
    change (t4fBump p.2 • D.compContinuousLinearMap (t4fA p.2) : (E × E2) [⋀^Fin k]→L[ℝ] ℝ)
      (((ContinuousLinearMap.id ℝ E).prodMap
        (chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 x₀.2) (chartAt E2 p.2) p.2)) ∘ v) = _
    simp only [ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, key]
  · have h0 : t4fBump p.2 = 0 := t4fBump_of_not_mem hχ
    simp only [t4fFormD, h0, zero_smul]
    rfl

/-- The derivative of `χ̂` read in the chart at `w₀`, as a function on the chart target, is
smooth where `χ̂` is defined. -/
theorem t4f_ccd_contDiffOn (w₀ : S2) :
    ContDiffOn ℝ ∞ (fun z => chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 w₀) t4fChi
        ((extChartAt 𝓘(ℝ, E2) w₀).symm z))
      ((extChartAt 𝓘(ℝ, E2) w₀).target ∩
        (extChartAt 𝓘(ℝ, E2) w₀).symm ⁻¹' t4fChi.source) := by
  set e2 := extChartAt 𝓘(ℝ, E2) w₀
  have hSo : IsOpen (e2.target ∩ e2.symm ⁻¹' t4fChi.source) :=
    (continuousOn_extChartAt_symm w₀).isOpen_inter_preimage (isOpen_extChartAt_target w₀)
      t4fChi.open_source
  have hsrc : (𝓘(ℝ, E2).extendCoordChange (chartAt E2 w₀) t4fChi).source =
      e2.target ∩ e2.symm ⁻¹' t4fChi.source := by
    simp [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source, e2, extChartAt]
  have h := (𝓘(ℝ, E2).contDiffOn_extendCoordChange
    (IsManifold.chart_mem_maximalAtlas (n := ∞) w₀) t4fChi_mem).fderiv_of_isOpen (m := ∞)
    (hsrc ▸ hSo) (by simp)
  rw [hsrc] at h
  refine h.congr fun z hz => ?_
  unfold chartChangeDeriv
  rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
  congr 1
  exact e2.right_inv hz.1

/-- **`D ⊗ b` is `C^∞`.** -/
theorem t4fFormD_contMDiff (D : (E × E2) [⋀^Fin k]→L[ℝ] ℝ) :
    ManifoldForm.ContMDiffForm (t4fI E) ∞ (t4fFormD L D) := fun x₀ => by
  set e2 := extChartAt 𝓘(ℝ, E2) x₀.2
  have hT : (extChartAt (t4fI E) x₀).target ⊆ Prod.snd ⁻¹' e2.target := by
    intro y hy
    rw [extChartAt_prod, PartialEquiv.prod_target] at hy
    exact hy.2
  refine ContDiffOn.congr ?_ (fun y hy => t4f_chartForm D x₀ hy)
  apply contDiffOn_of_locally_contDiffOn
  intro y hy
  have hy2 : y.2 ∈ e2.target := hT hy
  by_cases hq : e2.symm y.2 ∈ t4fChi.source
  · set S := e2.target ∩ e2.symm ⁻¹' t4fChi.source
    have hSo : IsOpen S :=
      (continuousOn_extChartAt_symm x₀.2).isOpen_inter_preimage (isOpen_extChartAt_target x₀.2)
        t4fChi.open_source
    refine ⟨Prod.snd ⁻¹' S, hSo.preimage continuous_snd, ⟨hy2, hq⟩, ?_⟩
    have hb : ContDiffOn ℝ ∞ (fun z => t4fBump (e2.symm z)) S := by
      rw [← contMDiffOn_iff_contDiffOn]
      intro z hz
      exact (t4fBump_contMDiffAt hz.2).comp_contMDiffWithinAt z
        (((contMDiffOn_extChartAt_symm (n := ∞) x₀.2) z hz.1).mono inter_subset_left)
    have hF := t4f_ccd_contDiffOn x₀.2
    have hb' : ContDiffOn ℝ ∞ (fun y : E × E2 => t4fBump (e2.symm y.2)) (Prod.snd ⁻¹' S) :=
      hb.comp contDiff_snd.contDiffOn fun _ h => h
    have hF' : ContDiffOn ℝ ∞ (fun y : E × E2 => (ContinuousLinearMap.id ℝ E).prodMap
        (chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 x₀.2) t4fChi (e2.symm y.2)))
        (Prod.snd ⁻¹' S) := by
      have h1 := hF.comp (contDiff_snd (E := E) (F := E2)).contDiffOn
        (s := Prod.snd ⁻¹' S) (fun _ h => h)
      exact (ContinuousLinearMap.prodMapL ℝ E E E2 E2).contDiff.comp_contDiffOn
        (contDiffOn_const.prodMk h1)
    exact (hb'.smul (contDiffOn_const.compContinuousLinearMap' hF')).mono inter_subset_right
  · have hq' : e2.symm y.2 ∉ tsupport t4fBump := fun h => hq (t4fBump_tsupport_subset h)
    set V := e2.target ∩ e2.symm ⁻¹' (tsupport t4fBump)ᶜ
    have hVo : IsOpen V :=
      (continuousOn_extChartAt_symm x₀.2).isOpen_inter_preimage (isOpen_extChartAt_target x₀.2)
        (isClosed_tsupport _).isOpen_compl
    refine ⟨Prod.snd ⁻¹' V, hVo.preimage continuous_snd, ⟨hy2, hq'⟩, ?_⟩
    refine (contDiffOn_const (c := (0 : (E × E2) [⋀^Fin k]→L[ℝ] ℝ))).congr fun y' hy' => ?_
    rw [image_eq_zero_of_notMem_tsupport hy'.2.2, zero_smul]

omit [InnerProductSpace ℝ E] in
/-- An alternating map of degree `dim + 1` vanishes. -/
lemma t4f_alt_eq_zero [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : (E × E2) [⋀^Fin (Module.finrank ℝ E + 2 + 1)]→L[ℝ] ℝ) : f = 0 := by
  ext v
  refine f.toAlternatingMap.map_linearDependent v fun hli => ?_
  have h := hli.fintype_card_le_finrank
  rw [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin, Fintype.card_fin] at h
  omega

/-- **`D ⊗ b` is closed** (its degree is the dimension `2n + 2`). -/
theorem t4fFormD_extDeriv (D : (E × E2) [⋀^Fin (t4fDeg E)]→L[ℝ] ℝ) :
    ManifoldForm.extDeriv (t4fFormD L D) = 0 :=
  funext fun _ => t4f_alt_eq_zero _

variable (L) in
/-- **The form `vol_Λ ⊗ b`** on `T^{2n} × S²`: `D = det_B`, `B = b_E ⊕ (1, i)`. -/
abbrev t4fForm : ManifoldForm (t4fI E) (TorusQ L × S2) (t4fDeg E) :=
  t4fFormD L (t4fDet (t4fBasis E))

/-- **The target polyfold class `T^{2n} × M̄_{0,4} = T^{2n} × S²`** (on `ULift`). -/
abbrev t4fTarget (L : TorusLattice E) [Fact L.Cocompact] :
    PolyfoldClass (ULift.{1} (TorusQ L × S2)) :=
  manifoldClass (t4fI E) (TorusQ L × S2) Homeomorph.ulift

variable (L) in
/-- **The sc-form `τ = vol_Λ ⊗ b`** on the polyfold `T^{2n} × S²` (2021 p. 720). -/
abbrev t4fTau [Fact L.Cocompact] : PolyfoldClass.ScForm (t4fTarget L) (t4fDeg E) :=
  toScForm (t4fI E) (TorusQ L × S2) Homeomorph.ulift (t4fForm L)
    (t4fFormD_contMDiff (t4fDet (t4fBasis E)))

/-- **`τ` is closed.** -/
theorem t4fTau_d [Fact L.Cocompact] : PolyfoldClass.ScForm.d (t4fTau L) = 0 :=
  d_toScForm_eq_zero Homeomorph.ulift (t4fFormD_contMDiff (t4fDet (t4fBasis E)))
    (extD_formFamily_eq_zero Homeomorph.ulift (t4fFormD_contMDiff (t4fDet (t4fBasis E)))
      (t4fFormD_extDeriv _))

/-- In the chart `c_{x₀} × χ̂` (`χ̂` on the second factor) the form `τ` reads
`b(κ) · det_B`, `κ = χ̂⁻¹`-coordinate: at `(x, w)` with `w` in the domain of `χ̂`,
`τ_(x,w) ∘ (1 × Dχ̂(w))⁻¹ = b(χ(w)) · det_B`. -/
theorem t4fForm_apply (p : TorusQ L × S2) :
    t4fForm L p = t4fBump p.2 • (t4fDet (t4fBasis E)).compContinuousLinearMap (t4fA p.2) :=
  rfl

end Form

end GWMemoir
