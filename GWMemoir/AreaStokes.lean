import GWMemoir.AreaChart

/-!
# Stokes' theorem for `∫ u*ω` with `ω` constant on a model space

For a compact surface `S` (any `NodalSurface`), a `C²` map `v : S → E` into a normed space and a
constant antisymmetric bilinear form `ω₀` on `E`, the integral of the pull-back
`v*ω₀ = ω₀(dv ·, dv ·)` over `S` vanishes: `ω₀ = d λ` with `λ_p(w) = ω₀(p, w)/2`, so
`v*ω₀ = d(v*λ)` is exact.  The integral is the memoir's (`NodalSurface.surfaceIntegral`, through
the partition of unity chosen there).

* `area_integral_fderiv_eq_zero`: `∫_{ℝ²} ∂_w G = 0` for `G` of class `C¹` with compact support.
* `chartIntegral_smul_pull`: in the chart at `i`, for `ρ` supported in the chart,
  `∫_i ρ · v*ω₀ = -∫_i dρ ∧ v*λ` (the divergence form of `ρ · d(v*λ)`).
* `sum_chartIntegral_pull_eq_zero`: for every smooth partition of unity subordinate to the
  chart sources, `∑ᵢ ∫_i ρᵢ · v*ω₀ = 0`: the terms `dρᵢ ∧ v*λ` are moved between charts
  (`chartIntegral_change`) and `∑ᵢ dρᵢ = 0`.
* **`surfaceIntegral_pull_eq_zero`**: `∫_S v*ω₀ = 0`.
-/

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory

noncomputable section

namespace GWMemoir

/-! ## The Euclidean step -/

lemma area_integrable_fderiv {G : E2 → ℝ} (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G)
    (w : E2) : Integrable (fun y => fderiv ℝ G y w) :=
  ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hc.fderiv_apply (𝕜 := ℝ) w)

/-- **`∫ ∂_w G = 0` for `G` of class `C¹` with compact support on `ℝ²`.** -/
lemma area_integral_fderiv_eq_zero {G : E2 → ℝ} (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G)
    (w : E2) : ∫ y, fderiv ℝ G y w = 0 := by
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume)
    (f := fun _ : E2 => (1 : ℝ)) (g := G) (v := w) (B := ContinuousLinearMap.mul ℝ ℝ)
    (by simp) (by simpa using area_integrable_fderiv hG hc w)
    (by simpa using hG.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun y _ => hG.differentiable one_ne_zero y)
  simpa using h

namespace NodalSurface

variable {m : ℕ} {X : NodalSurface m}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (X) in
/-- The pull-back `v*ω₀ = ω₀(dv ·, dv ·)`. -/
def areaPull (ω₀ : E →L[ℝ] E →L[ℝ] ℝ) (v : X.S → E) (x : X.S) : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  ω₀.bilinearComp (X.areaMD v x) (X.areaMD v x)

variable (X) in
/-- The primitive `v*λ`, `λ_p(w) = ω₀(p, w)/2`. -/
def areaLam (ω₀ : E →L[ℝ] E →L[ℝ] ℝ) (v : X.S → E) (x : X.S) : E2 →L[ℝ] ℝ :=
  (2⁻¹ : ℝ) • (ω₀ (v x)).comp (X.areaMD v x)

variable (X) in
/-- The `2`-form `dρ ∧ v*λ`. -/
def areaWedge (ω₀ : E →L[ℝ] E →L[ℝ] ℝ) (ρ : X.S → ℝ) (v : X.S → E) (x : X.S) :
    E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  (X.areaMD ρ x).smulRight (X.areaLam ω₀ v x) - ((X.areaMD ρ x).smulRight (X.areaLam ω₀ v x)).flip

lemma areaWedge_apply (ω₀ : E →L[ℝ] E →L[ℝ] ℝ) (ρ : X.S → ℝ) (v : X.S → E) (x : X.S) (a b : E2) :
    X.areaWedge ω₀ ρ v x a b = X.areaMD ρ x a * (2⁻¹ * ω₀ (v x) (X.areaMD v x b)) -
      X.areaMD ρ x b * (2⁻¹ * ω₀ (v x) (X.areaMD v x a)) := by
  simp [areaWedge, areaLam]

lemma areaWedge_self (ω₀ : E →L[ℝ] E →L[ℝ] ℝ) (ρ : X.S → ℝ) (v : X.S → E) (x : X.S) (a : E2) :
    X.areaWedge ω₀ ρ v x a a = 0 := by
  rw [areaWedge_apply]; ring

lemma areaMD_eq_zero_of_notMem {ρ : X.S → ℝ} {x : X.S} (hx : x ∉ tsupport ρ) :
    X.areaMD ρ x = 0 := by
  have h := notMem_tsupport_iff_eventuallyEq.1 hx
  unfold areaMD
  rw [h.mfderiv_eq]
  exact mfderiv_const

lemma areaWedge_eq_zero_of_notMem (ω₀ : E →L[ℝ] E →L[ℝ] ℝ) {ρ : X.S → ℝ} (v : X.S → E) {x : X.S}
    (hx : x ∉ tsupport ρ) : X.areaWedge ω₀ ρ v x = 0 := by
  ext a b
  simp [areaWedge_apply, areaMD_eq_zero_of_notMem hx]

/-! ## Densities in a chart -/

lemma areaDens_smul_wedge (ω₀ : E →L[ℝ] E →L[ℝ] ℝ) {k : X.S} {ρ' ρ : X.S → ℝ} {v : X.S → E}
    {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) k).target)
    (hρ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ρ (X.areaPt k y))
    (hv : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v (X.areaPt k y)) :
    X.areaDens k (fun x => ρ' x • X.areaWedge ω₀ ρ v x) y = X.areaSgn k y *
      (ρ' (X.areaPt k y) * (fderiv ℝ (ρ ∘ X.areaPt k) y (areaE 0) *
          (2⁻¹ * ω₀ (v (X.areaPt k y)) (fderiv ℝ (v ∘ X.areaPt k) y (areaE 1))) -
        fderiv ℝ (ρ ∘ X.areaPt k) y (areaE 1) *
          (2⁻¹ * ω₀ (v (X.areaPt k y)) (fderiv ℝ (v ∘ X.areaPt k) y (areaE 0))))) := by
  simp only [areaDens, ContinuousLinearMap.smul_apply, areaWedge_apply, smul_eq_mul]
  rw [fderiv_comp_areaPt hy hρ, fderiv_comp_areaPt hy hρ, fderiv_comp_areaPt hy hv,
    fderiv_comp_areaPt hy hv]

lemma areaDens_smul_pull (ω₀ : E →L[ℝ] E →L[ℝ] ℝ) {k : X.S} {ρ : X.S → ℝ} {v : X.S → E}
    {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) k).target)
    (hv : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v (X.areaPt k y)) :
    X.areaDens k (fun x => ρ x • X.areaPull ω₀ v x) y = X.areaSgn k y *
      (ρ (X.areaPt k y) * ω₀ (fderiv ℝ (v ∘ X.areaPt k) y (areaE 0))
        (fderiv ℝ (v ∘ X.areaPt k) y (areaE 1))) := by
  simp only [areaDens, ContinuousLinearMap.smul_apply, areaPull,
    ContinuousLinearMap.bilinearComp_apply, smul_eq_mul]
  rw [fderiv_comp_areaPt hy hv, fderiv_comp_areaPt hy hv]

lemma continuousOn_wedgeExpr (ω₀ : E →L[ℝ] E →L[ℝ] ℝ) (k : X.S) {ρ' ρ : X.S → ℝ} {v : X.S → E}
    (hρ' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ') (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 2 v) :
    ContinuousOn (fun y => X.areaSgn k y *
      (ρ' (X.areaPt k y) * (fderiv ℝ (ρ ∘ X.areaPt k) y (areaE 0) *
          (2⁻¹ * ω₀ (v (X.areaPt k y)) (fderiv ℝ (v ∘ X.areaPt k) y (areaE 1))) -
        fderiv ℝ (ρ ∘ X.areaPt k) y (areaE 1) *
          (2⁻¹ * ω₀ (v (X.areaPt k y)) (fderiv ℝ (v ∘ X.areaPt k) y (areaE 0))))))
      (extChartAt 𝓘(ℝ, E2) k).target := by
  have hU := isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) k
  have h1 : ContinuousOn (ρ' ∘ X.areaPt k) (extChartAt 𝓘(ℝ, E2) k).target :=
    (contDiffOn_comp_areaPt le_rfl hρ' k).continuousOn
  have h2 : ContinuousOn (fderiv ℝ (ρ ∘ X.areaPt k)) (extChartAt 𝓘(ℝ, E2) k).target :=
    (contDiffOn_comp_areaPt le_rfl hρ k).continuousOn_fderiv_of_isOpen hU (by simp)
  have hF := contDiffOn_comp_areaPt (WithTop.coe_le_coe.2 le_top) hv k
  have h3 : ContinuousOn (v ∘ X.areaPt k) (extChartAt 𝓘(ℝ, E2) k).target := hF.continuousOn
  have h4 : ContinuousOn (fderiv ℝ (v ∘ X.areaPt k)) (extChartAt 𝓘(ℝ, E2) k).target :=
    hF.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hω : ∀ a : Fin 2, ContinuousOn (fun y => ω₀ (v (X.areaPt k y))
      (fderiv ℝ (v ∘ X.areaPt k) y (areaE a))) (extChartAt 𝓘(ℝ, E2) k).target := fun a =>
    (ω₀.continuous.comp_continuousOn h3).clm_apply (h4.clm_apply continuousOn_const)
  have hd : ∀ a : Fin 2, ContinuousOn (fun y => fderiv ℝ (ρ ∘ X.areaPt k) y (areaE a))
      (extChartAt 𝓘(ℝ, E2) k).target := fun a => h2.clm_apply continuousOn_const
  exact (continuousOn_areaSgn k).mul (h1.mul (((hd 0).mul (continuousOn_const.mul (hω 1))).sub
    ((hd 1).mul (continuousOn_const.mul (hω 0)))))

lemma integrableOn_smul_wedge (ω₀ : E →L[ℝ] E →L[ℝ] ℝ) (k : X.S) {ρ' ρ : X.S → ℝ} {v : X.S → E}
    (hρ' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ') (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 2 v) {K : Set X.S} (hK : IsCompact K)
    (hKs : K ⊆ (extChartAt 𝓘(ℝ, E2) k).source)
    (h0 : ∀ x ∉ K, ρ' x • X.areaWedge ω₀ ρ v x = 0) :
    IntegrableOn (X.areaDens k (fun x => ρ' x • X.areaWedge ω₀ ρ v x))
      (extChartAt 𝓘(ℝ, E2) k).target := by
  refine integrableOn_target ?_ hK hKs fun y _ hyK => by simp [areaDens, h0 _ hyK]
  refine (continuousOn_wedgeExpr ω₀ k hρ' hρ hv).congr fun y hy => ?_
  exact areaDens_smul_wedge ω₀ hy (hρ.mdifferentiableAt (by simp))
    (hv.mdifferentiableAt (by norm_num))

/-! ## The chart step -/

/-- **Stokes in one chart**: for `ρ` smooth with support in the chart at `i`,
`∫_i ρ · v*ω₀ = -∫_i dρ ∧ v*λ`. -/
theorem chartIntegral_smul_pull {i : X.S} {ρ : X.S → ℝ}
    (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ) (hsupp : tsupport ρ ⊆ (extChartAt 𝓘(ℝ, E2) i).source)
    {v : X.S → E} (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 2 v) {ω₀ : E →L[ℝ] E →L[ℝ] ℝ}
    (hω : ∀ a b, ω₀ a b = -ω₀ b a) :
    X.chartIntegral i (fun x => ρ x • X.areaPull ω₀ v x) =
      -X.chartIntegral i (X.areaWedge ω₀ ρ v) := by
  set U := (extChartAt 𝓘(ℝ, E2) i).target with hU
  have hUo : IsOpen U := isOpen_extChartAt_target i
  set R := ρ ∘ X.areaPt i with hR
  set F := v ∘ X.areaPt i with hF
  have hRs : ContDiffOn ℝ ∞ R U := contDiffOn_comp_areaPt le_rfl hρ i
  have hFs : ContDiffOn ℝ 2 F U := contDiffOn_comp_areaPt (WithTop.coe_le_coe.2 le_top) hv i
  set K := extChartAt 𝓘(ℝ, E2) i '' tsupport ρ with hK
  have hKc : IsCompact K := ((isClosed_tsupport ρ).isCompact).image_of_continuousOn
    ((continuousOn_extChartAt i).mono hsupp)
  have hKU : K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩; exact (extChartAt 𝓘(ℝ, E2) i).map_source (hsupp hx)
  have hR0 : ∀ y ∈ U, y ∉ K → R y = 0 := fun y hy hyK => by
    change ρ (X.areaPt i y) = 0
    exact image_eq_zero_of_notMem_tsupport (fun h => hyK ⟨_, h, extChartAt_areaPt hy⟩)
  -- the field `G_a = sgn · R · ω₀(F, ∂_a F)`, extended by zero
  set L : Fin 2 → E2 → ℝ := fun a y => R y * ω₀ (F y) (fderiv ℝ F y (areaE a)) with hL
  set G : Fin 2 → E2 → ℝ := fun a => U.indicator (fun y => X.areaSgn i y * L a y) with hG
  have hGz : ∀ a, ∀ y ∉ K, G a =ᶠ[𝓝 y] 0 := by
    intro a y hy
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hy] with y' hy'
    by_cases hU' : y' ∈ U
    · simp [hG, indicator_of_mem hU', hL, hR0 y' hU' hy']
    · simp [hG, indicator_of_notMem hU']
  have hGl : ∀ a, ∀ y ∈ U, G a =ᶠ[𝓝 y] fun y' => X.areaSgn i y * L a y' := by
    intro a y hy
    filter_upwards [hUo.mem_nhds hy, areaSgn_eventually hy] with y' hy' hs
    simp [hG, indicator_of_mem hy', hs]
  have hLd : ∀ a, ∀ y ∈ U, ContDiffAt ℝ 1 (L a) y := by
    intro a y hy
    have hRd : ContDiffAt ℝ 1 R y := (hRs.contDiffAt (hUo.mem_nhds hy)).of_le (by simp)
    have hFd2 : ContDiffAt ℝ 2 F y := hFs.contDiffAt (hUo.mem_nhds hy)
    have hFd1 : ContDiffAt ℝ 1 F y := hFd2.of_le (by norm_num)
    have hDF : ContDiffAt ℝ 1 (fderiv ℝ F) y := hFd2.fderiv_right (by norm_num)
    have hDFa : ContDiffAt ℝ 1 (fun y' => fderiv ℝ F y' (areaE a)) y :=
      hDF.clm_apply contDiffAt_const
    have hω' : ContDiffAt ℝ 1 (fun y' => ω₀ (F y') (fderiv ℝ F y' (areaE a))) y :=
      (ω₀.contDiff.contDiffAt.comp y hFd1).clm_apply hDFa
    exact hRd.mul hω'
  have hGc : ∀ a, ContDiff ℝ 1 (G a) := fun a => contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ K
    · exact (contDiffAt_const.mul (hLd a y (hKU hy))).congr_of_eventuallyEq (hGl a y (hKU hy))
    · exact contDiffAt_const.congr_of_eventuallyEq (hGz a y hy)
  have hGs : ∀ a, HasCompactSupport (G a) := fun a =>
    HasCompactSupport.intro hKc fun y hy => (hGz a y hy).eq_of_nhds
  have hGd : ∀ a b, ∀ y ∈ U, fderiv ℝ (G a) y (areaE b) = X.areaSgn i y *
      (fderiv ℝ R y (areaE b) * ω₀ (F y) (fderiv ℝ F y (areaE a)) +
        R y * (ω₀ (fderiv ℝ F y (areaE b)) (fderiv ℝ F y (areaE a)) +
          ω₀ (F y) (fderiv ℝ (fderiv ℝ F) y (areaE b) (areaE a)))) := by
    intro a b y hy
    have hRd : HasFDerivAt R (fderiv ℝ R y) y :=
      ((hRs.contDiffAt (hUo.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have hFd2 : ContDiffAt ℝ 2 F y := hFs.contDiffAt (hUo.mem_nhds hy)
    have hFd : HasFDerivAt F (fderiv ℝ F y) y := (hFd2.differentiableAt (by norm_num)).hasFDerivAt
    have hDF : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) y) y :=
      ((hFd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have hDFa := hDF.clm_apply (hasFDerivAt_const (areaE a) y)
    have hωd := ω₀.hasFDerivAt_of_bilinear hFd hDFa
    have hLL := (hRd.mul hωd).const_mul (X.areaSgn i y)
    rw [(hGl a y hy).fderiv_eq,
      show fderiv ℝ (fun y' => X.areaSgn i y * L a y') y = _ from hLL.fderiv]
    simp
    ring
  have hGd0 : ∀ a, ∀ y ∉ U, fderiv ℝ (G a) y = 0 := fun a y hy => by
    rw [(hGz a y fun h => hy (hKU h)).fderiv_eq]
    exact fderiv_const_apply _
  -- the divergence integrates to zero
  have hdiv : ∫ y, (fderiv ℝ (G 1) y (areaE 0) - fderiv ℝ (G 0) y (areaE 1)) = 0 := by
    rw [integral_sub (area_integrable_fderiv (hGc 1) (hGs 1) _)
      (area_integrable_fderiv (hGc 0) (hGs 0) _), area_integral_fderiv_eq_zero (hGc 1) (hGs 1),
      area_integral_fderiv_eq_zero (hGc 0) (hGs 0), sub_zero]
  set d1 := X.areaDens i (fun x => ρ x • X.areaPull ω₀ v x) with hd1
  set d2 := X.areaDens i (X.areaWedge ω₀ ρ v) with hd2
  have hd2' : d2 = X.areaDens i (fun x => (fun _ => (1 : ℝ)) x • X.areaWedge ω₀ ρ v x) := by
    simp [hd2]
  have hpt : (fun y => fderiv ℝ (G 1) y (areaE 0) - fderiv ℝ (G 0) y (areaE 1)) =
      U.indicator (fun y => 2 * (d1 y + d2 y)) := by
    funext y
    by_cases hy : y ∈ U
    · have hx := areaPt_mem hy
      have hρd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ρ (X.areaPt i y) :=
        hρ.mdifferentiableAt (by simp)
      have hvd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v (X.areaPt i y) :=
        hv.mdifferentiableAt (by norm_num)
      have hsym : fderiv ℝ (fderiv ℝ F) y (areaE 0) (areaE 1) =
          fderiv ℝ (fderiv ℝ F) y (areaE 1) (areaE 0) :=
        ((hFs.contDiffAt (hUo.mem_nhds hy)).isSymmSndFDerivAt (by simp)) _ _
      rw [indicator_of_mem hy, hGd 1 0 y hy, hGd 0 1 y hy, hd1, areaDens_smul_pull ω₀ hy hvd,
        hd2', areaDens_smul_wedge ω₀ hy hρd hvd, hsym,
        hω (fderiv ℝ F y (areaE 1)) (fderiv ℝ F y (areaE 0))]
      simp only [hR, hF, Function.comp_apply]
      ring
    · rw [indicator_of_notMem hy, hGd0 1 y hy, hGd0 0 y hy]
      simp
  have hint1 : IntegrableOn d1 U := by
    refine integrableOn_target ?_ (isClosed_tsupport ρ).isCompact hsupp fun y _ hyK => by
      simp [hd1, areaDens, image_eq_zero_of_notMem_tsupport hyK]
    have hF4 : ContinuousOn (fderiv ℝ F) U := hFs.continuousOn_fderiv_of_isOpen hUo (by norm_num)
    have hFa : ∀ a : Fin 2, ContinuousOn (fun y => fderiv ℝ F y (areaE a)) U := fun a =>
      hF4.clm_apply continuousOn_const
    refine ((continuousOn_areaSgn i).mul (hRs.continuousOn.mul
      ((ω₀.continuous.comp_continuousOn (hFa 0)).clm_apply (hFa 1)))).congr fun y hy => ?_
    exact areaDens_smul_pull ω₀ hy (hv.mdifferentiableAt (by norm_num))
  have hint2 : IntegrableOn d2 U := by
    rw [hd2']
    exact integrableOn_smul_wedge ω₀ i contMDiff_const hρ hv (isClosed_tsupport ρ).isCompact
      hsupp fun x hx => by simp [areaWedge_eq_zero_of_notMem ω₀ v hx]
  have htot : ∫ y in U, 2 * (d1 y + d2 y) = 0 := by
    rw [← integral_indicator hUo.measurableSet, ← hpt, hdiv]
  rw [integral_const_mul, integral_add hint1 hint2] at htot
  rw [chartIntegral_eq_areaDens, chartIntegral_eq_areaDens]
  change ∫ y in U, d1 y = -∫ y in U, d2 y
  linarith

/-! ## The sum over the charts -/

lemma sum_areaMD_eq_zero {ι : Type} (s : Finset ι) (f : ι → X.S → ℝ)
    (hf : ∀ i ∈ s, MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (f i)) (h1 : ∀ x, ∑ i ∈ s, f i x = 1)
    (x : X.S) : ∑ i ∈ s, X.areaMD (f i) x = 0 := by
  have h := HasMFDerivAt.sum (t := s) (f := f) (z := x)
    (f' := fun i => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (f i) x) (fun i hi => (hf i hi x).hasMFDerivAt)
  have he : (∑ i ∈ s, f i) = fun _ => (1 : ℝ) := by
    funext y; simp [Finset.sum_apply, h1 y]
  rw [he] at h
  have := h.mfderiv
  rw [mfderiv_const] at this
  exact this.symm

variable (X) in
/-- **The sum over the charts vanishes**: for a smooth partition of unity `ρ` subordinate to the
chart sources, a `C²` map `v : S → E` and an antisymmetric `ω₀`,
`∑ᵢ ∫_i ρᵢ · v*ω₀ = 0`. -/
theorem sum_chartIntegral_pull_eq_zero
    (P : SmoothPartitionOfUnity X.S 𝓘(ℝ, E2) X.S univ)
    (hP : P.IsSubordinate fun x => (chartAt E2 x).source)
    {v : X.S → E} (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 2 v) {ω₀ : E →L[ℝ] E →L[ℝ] ℝ}
    (hω : ∀ a b, ω₀ a b = -ω₀ b a) :
    ∑ᶠ i, X.chartIntegral i (fun y => P i y • X.areaPull ω₀ v y) = 0 := by
  classical
  have hfin := P.locallyFinite.finite_nonempty_of_compact
  set s := hfin.toFinset with hs
  have hz : ∀ i ∉ s, ∀ x, P i x = 0 := by
    intro i hi x
    by_contra h
    exact hi (hfin.mem_toFinset.2 ⟨x, h⟩)
  have hsum1 : ∀ x, ∑ i ∈ s, P i x = 1 := by
    intro x
    rw [← P.sum_eq_one (mem_univ x)]
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    intro i hi
    exact hfin.mem_toFinset.2 ⟨x, hi⟩
  have hsupp : ∀ i, tsupport (P i) ⊆ (extChartAt 𝓘(ℝ, E2) i).source := fun i => by
    rw [extChartAt_source]; exact hP i
  have hcpt : ∀ i, IsCompact (tsupport (P i)) := fun i => (isClosed_tsupport _).isCompact
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (P i) := fun i => (P i).contMDiff
  set W : X.S → X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ := fun i => X.areaWedge ω₀ (P i) v with hW
  -- `∑ᵢ dρᵢ ∧ v*λ = 0`
  have hWsum : ∀ x, ∑ i ∈ s, W i x = 0 := by
    intro x
    have hD := sum_areaMD_eq_zero s (fun i => (P i : X.S → ℝ))
      (fun i _ => (hsm i).mdifferentiable (by simp)) hsum1 x
    ext a b
    have hDa : ∑ i ∈ s, X.areaMD (P i) x a = 0 := by
      rw [← ContinuousLinearMap.sum_apply, hD]; rfl
    have hDb : ∑ i ∈ s, X.areaMD (P i) x b = 0 := by
      rw [← ContinuousLinearMap.sum_apply, hD]; rfl
    simp only [ContinuousLinearMap.sum_apply, hW, areaWedge_apply, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hDa, hDb, zero_mul, sub_zero, ContinuousLinearMap.zero_apply]
  -- reduce the `finsum` to `s`
  rw [finsum_eq_sum_of_support_subset _ (s := s) (by
    intro i hi
    by_contra h
    apply hi
    have : (fun y => P i y • X.areaPull ω₀ v y) = fun _ => 0 := by
      funext y; simp [hz i h y]
    simp only [this, chartIntegral_zero])]
  -- the chart step
  rw [Finset.sum_congr rfl fun i _ => chartIntegral_smul_pull (hsm i) (hsupp i) hv hω,
    Finset.sum_neg_distrib, neg_eq_zero]
  -- insert the partition of unity and change charts
  have hstep : ∀ i ∈ s, X.chartIntegral i (W i) =
      ∑ j ∈ s, X.chartIntegral j (fun x => P j x • W i x) := by
    intro i _
    have e : W i = fun x => ∑ j ∈ s, P j x • W i x := by
      funext x; rw [← Finset.sum_smul, hsum1, one_smul]
    conv_lhs => rw [e]
    rw [chartIntegral_finsetSum s i _ fun j _ => integrableOn_smul_wedge ω₀ i (hsm j) (hsm i) hv
      (hcpt i) (hsupp i) fun x hx => by simp [hW, areaWedge_eq_zero_of_notMem ω₀ v hx]]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine chartIntegral_change (K := tsupport (P j) ∩ tsupport (P i))
      (fun x a => by simp [hW, areaWedge_self]) ?_ ?_
    · intro x hx; exact ⟨hsupp i hx.2, hsupp j hx.1⟩
    · intro x hx
      rcases not_and_or.1 hx with h | h
      · simp [image_eq_zero_of_notMem_tsupport h]
      · simp [hW, areaWedge_eq_zero_of_notMem ω₀ v h]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← chartIntegral_finsetSum s j _ fun i _ => integrableOn_smul_wedge ω₀ j (hsm j) (hsm i) hv
    (hcpt j) (hsupp j) fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]]
  have : (fun x => ∑ i ∈ s, P j x • W i x) = fun _ => 0 := by
    funext x; rw [← Finset.smul_sum, hWsum, smul_zero]
  rw [this, chartIntegral_zero]

/-- **`∫_S v*ω₀ = 0`** for a `C²` map `v` from a compact surface into a normed space and a
constant antisymmetric bilinear form `ω₀` (the integral of `NodalSurface.surfaceIntegral`). -/
theorem surfaceIntegral_pull_eq_zero {v : X.S → E} (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 2 v)
    {ω₀ : E →L[ℝ] E →L[ℝ] ℝ} (hω : ∀ a b, ω₀ a b = -ω₀ b a) :
    X.surfaceIntegral (X.areaPull ω₀ v) = 0 :=
  sum_chartIntegral_pull_eq_zero X _
    (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ, E2) X.S).choose_spec hv hω

end NodalSurface

end GWMemoir
