import GWMemoir.AreaHEuclid

/-!
# Stokes' theorem for `∫ u*ω` with `ω = dλ` and maps of class `C¹`

For a compact surface `S` (any `NodalSurface`), a map `v : S → E` of class `C¹` into a finite
dimensional space and a field of bilinear forms `ω` on `E` with a `C¹` primitive `λ`
(`AreaPrim`), the integral of `v*ω = ω(v)(dv ·, dv ·)` over `S` vanishes.  The integral is the
memoir's (`NodalSurface.surfaceIntegral`, through the partition of unity chosen there).

* `chartIntegral_smul_hpull`: in the chart at `i`, for `ρ` supported in the chart,
  `∫_i ρ · v*ω = -∫_i dρ ∧ v*λ`; from `AreaPrim.areaH_weak` for a cut-off of the chart
  expression of `v`.
* `sum_chartIntegral_hpull_eq_zero`: `∑ᵢ ∫_i ρᵢ · v*ω = 0` for every smooth partition of unity
  subordinate to the chart sources.
* **`surfaceIntegral_hpull_eq_zero`**: `∫_S v*ω = 0`.
* **`area_eq_zero_of_prim`**: for a symplectic form on `E` whose coefficients have a `C¹`
  primitive, the area `∫_C u*ω` of a `C¹` map vanishes on every component.
-/

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory

noncomputable section

namespace GWMemoir

namespace NodalSurface

variable {m : ℕ} {X : NodalSurface m}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

variable (X) in
/-- The pull-back `v*ω = ω(v)(dv ·, dv ·)`. -/
def areaHPull (P : AreaPrim E) (v : X.S → E) (x : X.S) : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  (P.om (v x)).bilinearComp (X.areaMD v x) (X.areaMD v x)

variable (X) in
/-- The primitive `v*λ = λ(v)(dv ·)`. -/
def areaHLam (P : AreaPrim E) (v : X.S → E) (x : X.S) : E2 →L[ℝ] ℝ :=
  (P.lam (v x)).comp (X.areaMD v x)

variable (X) in
/-- The `2`-form `dρ ∧ v*λ`. -/
def areaHWedge (P : AreaPrim E) (ρ : X.S → ℝ) (v : X.S → E) (x : X.S) :
    E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  (X.areaMD ρ x).smulRight (X.areaHLam P v x) - ((X.areaMD ρ x).smulRight (X.areaHLam P v x)).flip

lemma areaHWedge_apply (P : AreaPrim E) (ρ : X.S → ℝ) (v : X.S → E) (x : X.S) (a b : E2) :
    X.areaHWedge P ρ v x a b = X.areaMD ρ x a * P.lam (v x) (X.areaMD v x b) -
      X.areaMD ρ x b * P.lam (v x) (X.areaMD v x a) := by
  simp [areaHWedge, areaHLam]

lemma areaHWedge_self (P : AreaPrim E) (ρ : X.S → ℝ) (v : X.S → E) (x : X.S) (a : E2) :
    X.areaHWedge P ρ v x a a = 0 := by
  rw [areaHWedge_apply]; ring

lemma areaHWedge_eq_zero_of_notMem (P : AreaPrim E) {ρ : X.S → ℝ} (v : X.S → E) {x : X.S}
    (hx : x ∉ tsupport ρ) : X.areaHWedge P ρ v x = 0 := by
  ext a b
  simp [areaHWedge_apply, areaMD_eq_zero_of_notMem hx]

/-! ## Densities in a chart -/

lemma areaDens_smul_hwedge (P : AreaPrim E) {k : X.S} {ρ' ρ : X.S → ℝ} {v : X.S → E}
    {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) k).target)
    (hρ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ρ (X.areaPt k y))
    (hv : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v (X.areaPt k y)) :
    X.areaDens k (fun x => ρ' x • X.areaHWedge P ρ v x) y = X.areaSgn k y *
      (ρ' (X.areaPt k y) * (fderiv ℝ (ρ ∘ X.areaPt k) y (areaE 0) *
          P.lam (v (X.areaPt k y)) (fderiv ℝ (v ∘ X.areaPt k) y (areaE 1)) -
        fderiv ℝ (ρ ∘ X.areaPt k) y (areaE 1) *
          P.lam (v (X.areaPt k y)) (fderiv ℝ (v ∘ X.areaPt k) y (areaE 0)))) := by
  simp only [areaDens, ContinuousLinearMap.smul_apply, areaHWedge_apply, smul_eq_mul]
  rw [fderiv_comp_areaPt hy hρ, fderiv_comp_areaPt hy hρ, fderiv_comp_areaPt hy hv,
    fderiv_comp_areaPt hy hv]

lemma areaDens_smul_hpull (P : AreaPrim E) {k : X.S} {ρ : X.S → ℝ} {v : X.S → E}
    {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) k).target)
    (hv : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v (X.areaPt k y)) :
    X.areaDens k (fun x => ρ x • X.areaHPull P v x) y = X.areaSgn k y *
      (ρ (X.areaPt k y) * P.om (v (X.areaPt k y)) (fderiv ℝ (v ∘ X.areaPt k) y (areaE 0))
        (fderiv ℝ (v ∘ X.areaPt k) y (areaE 1))) := by
  simp only [areaDens, ContinuousLinearMap.smul_apply, areaHPull,
    ContinuousLinearMap.bilinearComp_apply, smul_eq_mul]
  rw [fderiv_comp_areaPt hy hv, fderiv_comp_areaPt hy hv]

lemma continuousOn_hwedgeExpr (P : AreaPrim E) (k : X.S) {ρ' ρ : X.S → ℝ} {v : X.S → E}
    (hρ' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ') (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 v) :
    ContinuousOn (fun y => X.areaSgn k y *
      (ρ' (X.areaPt k y) * (fderiv ℝ (ρ ∘ X.areaPt k) y (areaE 0) *
          P.lam (v (X.areaPt k y)) (fderiv ℝ (v ∘ X.areaPt k) y (areaE 1)) -
        fderiv ℝ (ρ ∘ X.areaPt k) y (areaE 1) *
          P.lam (v (X.areaPt k y)) (fderiv ℝ (v ∘ X.areaPt k) y (areaE 0)))))
      (extChartAt 𝓘(ℝ, E2) k).target := by
  have hU := isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) k
  have h1 : ContinuousOn (ρ' ∘ X.areaPt k) (extChartAt 𝓘(ℝ, E2) k).target :=
    (contDiffOn_comp_areaPt le_rfl hρ' k).continuousOn
  have h2 : ContinuousOn (fderiv ℝ (ρ ∘ X.areaPt k)) (extChartAt 𝓘(ℝ, E2) k).target :=
    (contDiffOn_comp_areaPt le_rfl hρ k).continuousOn_fderiv_of_isOpen hU (by simp)
  have hF := contDiffOn_comp_areaPt (WithTop.coe_le_coe.2 le_top) hv k
  have h3 : ContinuousOn (v ∘ X.areaPt k) (extChartAt 𝓘(ℝ, E2) k).target := hF.continuousOn
  have h4 : ContinuousOn (fderiv ℝ (v ∘ X.areaPt k)) (extChartAt 𝓘(ℝ, E2) k).target :=
    hF.continuousOn_fderiv_of_isOpen hU le_rfl
  have hω : ∀ a : Fin 2, ContinuousOn (fun y => P.lam (v (X.areaPt k y))
      (fderiv ℝ (v ∘ X.areaPt k) y (areaE a))) (extChartAt 𝓘(ℝ, E2) k).target := fun a =>
    (P.continuous_lam.comp_continuousOn h3).clm_apply (h4.clm_apply continuousOn_const)
  have hd : ∀ a : Fin 2, ContinuousOn (fun y => fderiv ℝ (ρ ∘ X.areaPt k) y (areaE a))
      (extChartAt 𝓘(ℝ, E2) k).target := fun a => h2.clm_apply continuousOn_const
  exact (continuousOn_areaSgn k).mul (h1.mul (((hd 0).mul (hω 1)).sub ((hd 1).mul (hω 0))))

lemma integrableOn_smul_hwedge (P : AreaPrim E) (k : X.S) {ρ' ρ : X.S → ℝ} {v : X.S → E}
    (hρ' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ') (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 v) {K : Set X.S} (hK : IsCompact K)
    (hKs : K ⊆ (extChartAt 𝓘(ℝ, E2) k).source)
    (h0 : ∀ x ∉ K, ρ' x • X.areaHWedge P ρ v x = 0) :
    IntegrableOn (X.areaDens k (fun x => ρ' x • X.areaHWedge P ρ v x))
      (extChartAt 𝓘(ℝ, E2) k).target := by
  refine integrableOn_target ?_ hK hKs fun y _ hyK => by simp [areaDens, h0 _ hyK]
  refine (continuousOn_hwedgeExpr P k hρ' hρ hv).congr fun y hy => ?_
  exact areaDens_smul_hwedge P hy (hρ.mdifferentiableAt (by simp))
    (hv.mdifferentiableAt one_ne_zero)

/-! ## The chart step -/

/-- **Stokes in one chart for `C¹` maps**: for `ρ` smooth with support in the chart at `i`,
`∫_i ρ · v*ω = -∫_i dρ ∧ v*λ`. -/
theorem chartIntegral_smul_hpull (P : AreaPrim E) {i : X.S} {ρ : X.S → ℝ}
    (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ) (hsupp : tsupport ρ ⊆ (extChartAt 𝓘(ℝ, E2) i).source)
    {v : X.S → E} (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 v) :
    X.chartIntegral i (fun x => ρ x • X.areaHPull P v x) =
      -X.chartIntegral i (X.areaHWedge P ρ v) := by
  set U := (extChartAt 𝓘(ℝ, E2) i).target with hU
  have hUo : IsOpen U := isOpen_extChartAt_target i
  set R := ρ ∘ X.areaPt i with hR
  set F := v ∘ X.areaPt i with hF
  have hRs : ContDiffOn ℝ ∞ R U := contDiffOn_comp_areaPt le_rfl hρ i
  have hFs : ContDiffOn ℝ 1 F U := contDiffOn_comp_areaPt (WithTop.coe_le_coe.2 le_top) hv i
  set K := extChartAt 𝓘(ℝ, E2) i '' tsupport ρ with hK
  have hKc : IsCompact K := ((isClosed_tsupport ρ).isCompact).image_of_continuousOn
    ((continuousOn_extChartAt i).mono hsupp)
  have hKU : K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩; exact (extChartAt 𝓘(ℝ, E2) i).map_source (hsupp hx)
  have hnK : ∀ y ∈ U, y ∉ K → X.areaPt i y ∉ tsupport ρ := fun y hy hyK h =>
    hyK ⟨_, h, extChartAt_areaPt hy⟩
  have hR0 : ∀ y ∈ U, y ∉ K → R y = 0 := fun y hy hyK =>
    show ρ (X.areaPt i y) = 0 from image_eq_zero_of_notMem_tsupport (hnK y hy hyK)
  -- the test function `φ = sgn · R`, extended by zero
  set φ : E2 → ℝ := U.indicator (fun y => X.areaSgn i y * R y) with hφdef
  have hφz : ∀ y ∉ K, φ =ᶠ[𝓝 y] 0 := by
    intro y hy
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hy] with y' hy'
    by_cases hU' : y' ∈ U
    · simp [hφdef, indicator_of_mem hU', hR0 y' hU' hy']
    · simp [hφdef, indicator_of_notMem hU']
  have hφl : ∀ y ∈ U, φ =ᶠ[𝓝 y] fun y' => X.areaSgn i y * R y' := by
    intro y hy
    filter_upwards [hUo.mem_nhds hy, areaSgn_eventually hy] with y' hy' hs
    simp [hφdef, indicator_of_mem hy', hs]
  have hφc : ContDiff ℝ 1 φ := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ K
    · exact (contDiffAt_const.mul ((hRs.contDiffAt (hUo.mem_nhds (hKU hy))).of_le
        (by simp))).congr_of_eventuallyEq (hφl y (hKU hy))
    · exact contDiffAt_const.congr_of_eventuallyEq (hφz y hy)
  have hφs : HasCompactSupport φ := HasCompactSupport.intro hKc fun y hy => (hφz y hy).eq_of_nhds
  have hφK : tsupport φ ⊆ K := closure_minimal (fun y hy => by
    by_contra h; exact hy (hφz y h).eq_of_nhds) hKc.isClosed
  have hφd : ∀ y ∈ U, ∀ e, fderiv ℝ φ y e = X.areaSgn i y * fderiv ℝ R y e := by
    intro y hy e
    have hRd : HasFDerivAt R (fderiv ℝ R y) y :=
      ((hRs.contDiffAt (hUo.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    rw [(hφl y hy).fderiv_eq, (hRd.const_mul (X.areaSgn i y)).fderiv]
    simp
  -- a cut-off of `F`
  obtain ⟨V, hVo, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hKc hUo hKU
  obtain ⟨V₁, hV₁o, hKV₁, hV₁V, -⟩ := exists_open_between_and_isCompact_closure hKc hVo hKV
  obtain ⟨χ, hχs, -, hχsupp, hχ1⟩ := exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, E2)
    (n := 1) hVo isClosed_closure hV₁V
  have hχc : ContDiff ℝ 1 χ := contMDiff_iff_contDiff.1 hχs
  have hχ0 : ∀ y ∉ V, χ y = 0 := fun y hy => by
    by_contra h; exact hy (hχsupp ▸ h)
  set w : E2 → E := U.indicator (fun y => χ y • F y) with hwdef
  have hwz : ∀ y ∉ closure V, w =ᶠ[𝓝 y] 0 := by
    intro y hy
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with y' hy'
    by_cases hU' : y' ∈ U
    · simp [hwdef, indicator_of_mem hU', hχ0 y' fun h => hy' (subset_closure h)]
    · simp [hwdef, indicator_of_notMem hU']
  have hwc : ContDiff ℝ 1 w := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ U
    · have hl : w =ᶠ[𝓝 y] fun y' => χ y' • F y' := by
        filter_upwards [hUo.mem_nhds hy] with y' hy'
        simp [hwdef, indicator_of_mem hy']
      exact (hχc.contDiffAt.smul (hFs.contDiffAt (hUo.mem_nhds hy)))
        |>.congr_of_eventuallyEq hl
    · exact contDiffAt_const.congr_of_eventuallyEq (hwz y fun h => hy (hVU h))
  have hws : HasCompactSupport w := HasCompactSupport.intro hVc fun y hy => (hwz y hy).eq_of_nhds
  have hwF : ∀ y ∈ K, w =ᶠ[𝓝 y] F := by
    intro y hy
    filter_upwards [hV₁o.mem_nhds (hKV₁ hy)] with y' hy'
    have hy'U : y' ∈ U := hVU (subset_closure (hV₁V (subset_closure hy')))
    simp [hwdef, indicator_of_mem hy'U, (hχ1 y').1 (subset_closure hy')]
  -- the weak identity
  have hweak := P.areaH_weak hφc hφs hwc hws
  set d1 := X.areaDens i (fun x => ρ x • X.areaHPull P v x) with hd1
  set d2 := X.areaDens i (X.areaHWedge P ρ v) with hd2
  have hd2' : d2 = X.areaDens i (fun x => (fun _ => (1 : ℝ)) x • X.areaHWedge P ρ v x) := by
    simp [hd2]
  have hpt : P.integrand φ w = U.indicator (fun y => d1 y + d2 y) := by
    funext y
    by_cases hyK : y ∈ K
    · have hy := hKU hyK
      have hvd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v (X.areaPt i y) :=
        hv.mdifferentiableAt one_ne_zero
      have hρd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ρ (X.areaPt i y) :=
        hρ.mdifferentiableAt (by simp)
      have hwy : w y = F y := (hwF y hyK).eq_of_nhds
      have hDw : fderiv ℝ w y = fderiv ℝ F y := (hwF y hyK).fderiv_eq
      rw [indicator_of_mem hy, hd1, areaDens_smul_hpull P hy hvd, hd2',
        areaDens_smul_hwedge P hy hρd hvd, AreaPrim.integrand, hwy, hDw, hφd y hy, hφd y hy,
        (hφl y hy).eq_of_nhds]
      simp only [hR, hF, Function.comp_apply]
      ring
    · rw [P.integrand_eq_zero_of_notMem _ fun h => hyK (hφK h)]
      by_cases hy : y ∈ U
      · rw [indicator_of_mem hy, hd1, hd2]
        have hx := hnK y hy hyK
        simp [areaDens, image_eq_zero_of_notMem_tsupport hx, areaHWedge_eq_zero_of_notMem P v hx]
      · rw [indicator_of_notMem hy]
  have hint1 : IntegrableOn d1 U := by
    refine integrableOn_target ?_ (isClosed_tsupport ρ).isCompact hsupp fun y _ hyK => by
      simp [hd1, areaDens, image_eq_zero_of_notMem_tsupport hyK]
    have hF4 : ContinuousOn (fderiv ℝ F) U := hFs.continuousOn_fderiv_of_isOpen hUo le_rfl
    have hFa : ∀ a : Fin 2, ContinuousOn (fun y => fderiv ℝ F y (areaE a)) U := fun a =>
      hF4.clm_apply continuousOn_const
    refine ((continuousOn_areaSgn i).mul (hRs.continuousOn.mul
      (((P.cont_om.comp_continuousOn hFs.continuousOn).clm_apply (hFa 0)).clm_apply
        (hFa 1)))).congr fun y hy => ?_
    exact areaDens_smul_hpull P hy (hv.mdifferentiableAt one_ne_zero)
  have hint2 : IntegrableOn d2 U := by
    rw [hd2']
    exact integrableOn_smul_hwedge P i contMDiff_const hρ hv (isClosed_tsupport ρ).isCompact
      hsupp fun x hx => by simp [areaHWedge_eq_zero_of_notMem P v hx]
  have htot : ∫ y in U, (d1 y + d2 y) = 0 := by
    rw [← integral_indicator hUo.measurableSet, ← hpt, hweak]
  rw [integral_add hint1 hint2] at htot
  rw [chartIntegral_eq_areaDens, chartIntegral_eq_areaDens]
  change ∫ y in U, d1 y = -∫ y in U, d2 y
  linarith

/-! ## The sum over the charts -/

variable (X) in
/-- **The sum over the charts vanishes**: for a smooth partition of unity `ρ` subordinate to the
chart sources and a `C¹` map `v : S → E`, `∑ᵢ ∫_i ρᵢ · v*ω = 0`. -/
theorem sum_chartIntegral_hpull_eq_zero (P : AreaPrim E)
    (Q : SmoothPartitionOfUnity X.S 𝓘(ℝ, E2) X.S univ)
    (hQ : Q.IsSubordinate fun x => (chartAt E2 x).source)
    {v : X.S → E} (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 v) :
    ∑ᶠ i, X.chartIntegral i (fun y => Q i y • X.areaHPull P v y) = 0 := by
  classical
  have hfin := Q.locallyFinite.finite_nonempty_of_compact
  set s := hfin.toFinset with hs
  have hz : ∀ i ∉ s, ∀ x, Q i x = 0 := by
    intro i hi x
    by_contra h
    exact hi (hfin.mem_toFinset.2 ⟨x, h⟩)
  have hsum1 : ∀ x, ∑ i ∈ s, Q i x = 1 := by
    intro x
    rw [← Q.sum_eq_one (mem_univ x)]
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    intro i hi
    exact hfin.mem_toFinset.2 ⟨x, hi⟩
  have hsupp : ∀ i, tsupport (Q i) ⊆ (extChartAt 𝓘(ℝ, E2) i).source := fun i => by
    rw [extChartAt_source]; exact hQ i
  have hcpt : ∀ i, IsCompact (tsupport (Q i)) := fun i => (isClosed_tsupport _).isCompact
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (Q i) := fun i => (Q i).contMDiff
  set W : X.S → X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ := fun i => X.areaHWedge P (Q i) v with hW
  have hWsum : ∀ x, ∑ i ∈ s, W i x = 0 := by
    intro x
    have hD := sum_areaMD_eq_zero s (fun i => (Q i : X.S → ℝ))
      (fun i _ => (hsm i).mdifferentiable (by simp)) hsum1 x
    ext a b
    have hDa : ∑ i ∈ s, X.areaMD (Q i) x a = 0 := by
      rw [← ContinuousLinearMap.sum_apply, hD]; rfl
    have hDb : ∑ i ∈ s, X.areaMD (Q i) x b = 0 := by
      rw [← ContinuousLinearMap.sum_apply, hD]; rfl
    simp only [ContinuousLinearMap.sum_apply, hW, areaHWedge_apply, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hDa, hDb, zero_mul, sub_zero, ContinuousLinearMap.zero_apply]
  rw [finsum_eq_sum_of_support_subset _ (s := s) (by
    intro i hi
    by_contra h
    apply hi
    have : (fun y => Q i y • X.areaHPull P v y) = fun _ => 0 := by
      funext y; simp [hz i h y]
    simp only [this, chartIntegral_zero])]
  rw [Finset.sum_congr rfl fun i _ => chartIntegral_smul_hpull P (hsm i) (hsupp i) hv,
    Finset.sum_neg_distrib, neg_eq_zero]
  have hstep : ∀ i ∈ s, X.chartIntegral i (W i) =
      ∑ j ∈ s, X.chartIntegral j (fun x => Q j x • W i x) := by
    intro i _
    have e : W i = fun x => ∑ j ∈ s, Q j x • W i x := by
      funext x; rw [← Finset.sum_smul, hsum1, one_smul]
    conv_lhs => rw [e]
    rw [chartIntegral_finsetSum s i _ fun j _ => integrableOn_smul_hwedge P i (hsm j) (hsm i) hv
      (hcpt i) (hsupp i) fun x hx => by simp [hW, areaHWedge_eq_zero_of_notMem P v hx]]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine chartIntegral_change (K := tsupport (Q j) ∩ tsupport (Q i))
      (fun x a => by simp [hW, areaHWedge_self]) ?_ ?_
    · intro x hx; exact ⟨hsupp i hx.2, hsupp j hx.1⟩
    · intro x hx
      rcases not_and_or.1 hx with h | h
      · simp [image_eq_zero_of_notMem_tsupport h]
      · simp [hW, areaHWedge_eq_zero_of_notMem P v h]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← chartIntegral_finsetSum s j _ fun i _ => integrableOn_smul_hwedge P j (hsm j) (hsm i) hv
    (hcpt j) (hsupp j) fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]]
  have : (fun x => ∑ i ∈ s, Q j x • W i x) = fun _ => 0 := by
    funext x; rw [← Finset.smul_sum, hWsum, smul_zero]
  rw [this, chartIntegral_zero]

/-- **`∫_S v*ω = 0`** for a `C¹` map `v` from a compact surface into a finite dimensional space
and a field `ω` with a `C¹` primitive (the integral of `NodalSurface.surfaceIntegral`). -/
theorem surfaceIntegral_hpull_eq_zero (P : AreaPrim E) {v : X.S → E}
    (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 v) : X.surfaceIntegral (X.areaHPull P v) = 0 :=
  sum_chartIntegral_hpull_eq_zero X P _
    (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ, E2) X.S).choose_spec hv

end NodalSurface

/-! ## The area -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The area of a `C¹` map into `(E, ω)` vanishes on every component** when the coefficients of
`ω` have a `C¹` primitive (`P.om = ω`): `∫_C u*ω = 0`. -/
theorem NodalSurface.area_eq_zero_of_prim {m : ℕ} (X : NodalSurface m) {om : SymplecticForm E E}
    (P : AreaPrim E) (hP : P.om = om.form) {u : X.S → E}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u) (x : X.S) : X.area om u x = 0 := by
  classical
  haveI : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  set C := connectedComponent x with hC
  have hCo : IsOpen C := isOpen_connectedComponent
  have hCc : IsClosed C := isClosed_connectedComponent
  set uC : X.S → E := C.indicator u with huCdef
  have huC_C : ∀ y ∈ C, uC =ᶠ[𝓝 y] u := fun y hy => by
    filter_upwards [hCo.mem_nhds hy] with z hz
    simp [huCdef, indicator_of_mem hz]
  have huC_N : ∀ y ∉ C, uC =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    filter_upwards [hCc.isOpen_compl.mem_nhds hy] with z hz
    simp [huCdef, indicator_of_notMem hz]
  have huC : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 uC := fun y => by
    by_cases hy : y ∈ C
    · exact (hu y).congr_of_eventuallyEq (huC_C y hy)
    · exact contMDiffAt_const.congr_of_eventuallyEq (huC_N y hy)
  have key := NodalSurface.surfaceIntegral_hpull_eq_zero (X := X) P huC
  unfold NodalSurface.area
  convert key using 2
  funext y
  by_cases hy : y ∈ C
  · rw [indicator_of_mem hy]
    simp only [NodalSurface.areaHPull, NodalSurface.areaMD, hP]
    rw [(huC_C y hy).mfderiv_eq, (huC_C y hy).eq_of_nhds]
  · rw [indicator_of_notMem hy]
    simp only [NodalSurface.areaHPull, NodalSurface.areaMD]
    rw [(huC_N y hy).mfderiv_eq, mfderiv_const]
    ext a b
    change (0 : ℝ) = P.om (uC y) ((0 : E2 →L[ℝ] E) a) ((0 : E2 →L[ℝ] E) b)
    simp

end GWMemoir
