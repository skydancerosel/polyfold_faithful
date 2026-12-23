import GWMemoir.P1Frm4

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory
open Polyfold

/-!
# `H²(S²) ≅ ℝ` through the integral

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Q = ℙ¹ = S²`: the invariants depend on the cohomology classes of the forms only, and a class in
`H²(S²)` is determined by its integral.

* `p1fmExt e σ`: the form `e^*σ` extended by `0`, smooth for `σ` smooth of compact support;
* **`p1fmInt_extDeriv`**: `∫_{S²} dβ = 0` for a smooth `1`-form `β` (the cut-off `p1fmRho` and Stokes'
  theorem on `ℝ²` in the two stereographic charts);
* `p1fm_exists_overlap`: a smooth `2`-form of integral `1` supported in the overlap of the charts;
* **`p1fmInt_eq_zero_iff`**: `∫_{S²} α = 0` if and only if `α = dβ` with `β` a smooth `1`-form (the
  Poincaré lemma with compact supports, `GWMemoir.P1Frm3`, in each chart);
* `p1fmInt_eq_iff`: two smooth `2`-forms have the same integral if and only if they differ by `dβ`.
-/

noncomputable section

namespace GWMemoir

variable {e : OpenPartialHomeomorph S2 E2} {k : ℕ}

/-! ## 1. Extension by zero from a chart -/

/-- **The form `e^*σ` on the domain of the chart `e`, extended by `0`.** -/
def p1fmExt (e : OpenPartialHomeomorph S2 E2) (σ : E2 → E2 [⋀^Fin k]→L[ℝ] ℝ) :
    ManifoldForm 𝓘(ℝ, E2) S2 k := by
  classical
  exact fun w => if w ∈ e.source then
    ((σ (e w)).compContinuousLinearMap (chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 w) e w) :
      E2 [⋀^Fin k]→L[ℝ] ℝ) else 0

lemma p1fmExt_of_mem (σ : E2 → E2 [⋀^Fin k]→L[ℝ] ℝ) {w : S2} (hw : w ∈ e.source) :
    p1fmExt e σ w =
      (σ (e w)).compContinuousLinearMap (chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 w) e w) := by
  classical
  exact if_pos hw

lemma p1fmExt_of_notMem (σ : E2 → E2 [⋀^Fin k]→L[ℝ] ℝ) {w : S2} (hw : w ∉ e.source) :
    p1fmExt e σ w = 0 := by
  classical
  exact if_neg hw

/-- In the chart `e` the extension is `σ`. -/
theorem p1fmExt_chartForm (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2)
    (σ : E2 → E2 [⋀^Fin k]→L[ℝ] ℝ) {y : E2} (hy : y ∈ e.target) :
    ManifoldForm.chartForm 𝓘(ℝ, E2) e (p1fmExt e σ) y = σ y := by
  have hw := e.map_target hy
  ext v
  have h1 : ManifoldForm.chartForm 𝓘(ℝ, E2) e (p1fmExt e σ) y v =
      p1fmExt e σ (e.symm y) (p1fmDInv e (e.symm y) ∘ v) := rfl
  rw [h1, p1fmExt_of_mem σ hw]
  change σ (e (e.symm y)) (fun i => chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 (e.symm y)) e (e.symm y)
    (p1fmDInv e (e.symm y) (v i))) = _
  rw [e.right_inv hy]
  congr 1
  funext i
  rw [p1fmDInv, chartChangeDeriv_comp_apply (n := ∞) (by simp) he
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) _) he hw (mem_chart_source E2 _) hw,
    chartChangeDeriv_self hw]
  rfl

/-- The points of the support of the extension. -/
lemma p1fmExt_eq_zero_off (σ : E2 → E2 [⋀^Fin k]→L[ℝ] ℝ) {w : S2}
    (hw : w ∉ e.symm '' tsupport σ) : p1fmExt e σ w = 0 := by
  by_cases h : w ∈ e.source
  · rw [p1fmExt_of_mem σ h, image_eq_zero_of_notMem_tsupport (f := σ) (x := e w)
      (fun hs => hw ⟨_, hs, e.left_inv h⟩)]
    rfl
  · exact p1fmExt_of_notMem σ h

lemma p1fmExt_closed (ht : e.target = univ) {σ : E2 → E2 [⋀^Fin k]→L[ℝ] ℝ}
    (hc : HasCompactSupport σ) : IsClosed (e.symm '' tsupport σ) :=
  (hc.isCompact.image_of_continuousOn (e.continuousOn_symm.mono (by rw [ht]; exact subset_univ _)))
    |>.isClosed

/-- **The extension of a smooth form of compact support is smooth.** -/
theorem p1fmExt_contMDiff (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2) (ht : e.target = univ)
    {σ : E2 → E2 [⋀^Fin k]→L[ℝ] ℝ} (hσ : ContDiff ℝ ∞ σ) (hc : HasCompactSupport σ) :
    ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (p1fmExt e σ) := fun x₀ y hy => by
  set c := chartAt E2 x₀ with hcdef
  have hcm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) (n := ∞) x₀
  have hyt : y ∈ (c.extend 𝓘(ℝ, E2)).target := hy
  set p := (c.extend 𝓘(ℝ, E2)).symm y with hp
  have hpc : p ∈ c.source := by
    rw [← c.extend_source (I := 𝓘(ℝ, E2))]; exact (c.extend 𝓘(ℝ, E2)).map_target hyt
  have hy' : c.extend 𝓘(ℝ, E2) p = y := (c.extend 𝓘(ℝ, E2)).right_inv hyt
  by_cases hps : p ∈ e.source
  · have hev := ManifoldForm.chartForm_eventuallyEq_formPullback hcm he (p1fmExt e σ) hpc hps
    rw [hy'] at hev
    have hφ := 𝓘(ℝ, E2).contDiffWithinAt_extendCoordChange' (n := ∞) hcm he hpc hps
    rw [hy'] at hφ
    have hch : ManifoldForm.chartForm 𝓘(ℝ, E2) e (p1fmExt e σ) = σ :=
      funext fun z => p1fmExt_chartForm he σ (ht ▸ mem_univ z)
    rw [hch] at hev
    have hyI : y ∈ range 𝓘(ℝ, E2) := by simp
    have h1 : ContDiffWithinAt ℝ ∞ (fun z => σ (𝓘(ℝ, E2).extendCoordChange c e z))
        (range 𝓘(ℝ, E2)) y := hσ.contDiffAt.comp_contDiffWithinAt y hφ
    have h2 : ContDiffWithinAt ℝ ∞ (fderivWithin ℝ (𝓘(ℝ, E2).extendCoordChange c e)
        (range 𝓘(ℝ, E2))) (range 𝓘(ℝ, E2)) y :=
      hφ.fderivWithin_right 𝓘(ℝ, E2).uniqueDiffOn (by simp) hyI
    exact ((ContDiffWithinAt.formPullback' h1 h2).congr_of_eventuallyEq hev
      (hev.self_of_nhdsWithin hyI)).mono (by simp)
  · have hcl := p1fmExt_closed (e := e) ht hc
    have hpn : p ∉ e.symm '' tsupport σ := by
      rintro ⟨z, -, hz⟩
      exact hps (hz ▸ e.map_target (ht ▸ mem_univ z))
    have h := ManifoldForm.contDiffWithinAt_chartForm_of_eventually_eq_zero (I := 𝓘(ℝ, E2))
      («ω» := p1fmExt e σ) (p := p) (by
        filter_upwards [hcl.isOpen_compl.mem_nhds hpn] with q hq
        exact p1fmExt_eq_zero_off σ hq) hpc (r := ∞) (s := (extChartAt 𝓘(ℝ, E2) x₀).target)
    rw [hy'] at h
    exact h

/-! ## 2. `d` in a chart -/

lemma p1fm_chartForm_extDeriv (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2)
    (ht : e.target = univ) {β : ManifoldForm 𝓘(ℝ, E2) S2 k}
    (hβ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ β) (y : E2) :
    ManifoldForm.chartForm 𝓘(ℝ, E2) e (ManifoldForm.extDeriv β) y =
      extDeriv (ManifoldForm.chartForm 𝓘(ℝ, E2) e β) y := by
  have ht' : (e.extend 𝓘(ℝ, E2)).target = univ := by simp [ht]
  have h := ManifoldForm.chartForm_extDeriv_of_mem_target he (hβ.of_le (by simp))
    (y := y) (by rw [ht']; trivial)
  rw [h, ht', extDerivWithin_univ]

lemma p1fm_chartForm_contDiff (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2)
    (ht : e.target = univ) {β : ManifoldForm 𝓘(ℝ, E2) S2 k}
    (hβ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ β) :
    ContDiff ℝ ∞ (ManifoldForm.chartForm 𝓘(ℝ, E2) e β) := by
  have h := hβ.contDiffOn_chartForm (by simp) he
  have ht' : (e.extend 𝓘(ℝ, E2)).target = univ := by simp [ht]
  rwa [ht', contDiffOn_univ] at h

/-! ## 3. Exact forms have integral zero -/

/-- **Stokes on `ℝ²`**: `∫ dσ = 0` for a `1`-form of compact support. -/
lemma p1fm_stokes {σ : E2 → E2 [⋀^Fin 1]→L[ℝ] ℝ} (hσ : ContDiff ℝ ∞ σ) (hc : HasCompactSupport σ) :
    ∫ y, extDeriv σ y p1Basis2 = 0 := by
  have h := stokes_quadrant_extDeriv (∅ : Finset (Fin 2)) («ω» := σ) hc.isCompact
    (fun x _ hx => image_eq_zero_of_notMem_tsupport hx)
    (fun x _ => (hσ.of_le (by simp)).contDiffAt)
  have hq : closedQuadrant ((∅ : Finset (Fin 2)) : Set (Fin 2)) = univ := by
    ext x; simp [closedQuadrant]
  rw [hq, Finset.sum_empty, topFormIntegral, setIntegral_univ] at h
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans h
  exact congrArg (extDeriv σ y) coe_basisFun_toBasis

lemma p1fm_int_d_of_support (s : ℝ) (hs : s ^ 2 = 1) {K : Set S2} (hK : IsClosed K)
    (hKs : K ⊆ (p1fmCh s hs).source) {β : ManifoldForm 𝓘(ℝ, E2) S2 1}
    (hβ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ β) (h0 : ∀ w ∉ K, β w = 0) :
    p1fmInt (ManifoldForm.extDeriv β) = 0 := by
  rw [p1fmInt_eq_ch s hs]
  have he := p1fmCh_mem s hs
  have ht := p1fmCh_target s hs
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
    (p1fm_stokes (p1fm_chartForm_contDiff he ht hβ)
      (p1fm_hasCompactSupport _ hK hKs (fun y hy => ?_) ht))
  · exact congrArg (fun f => f p1Basis2) (p1fm_chartForm_extDeriv he ht hβ y)
  · exact ManifoldForm.chartForm_eq_zero_of_notMem h0 _ hy

/-- **`∫_{S²} dβ = 0`.** -/
theorem p1fmInt_extDeriv {β : ManifoldForm 𝓘(ℝ, E2) S2 1}
    (hβ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ β) : p1fmInt (ManifoldForm.extDeriv β) = 0 := by
  have h1 := p1fm_smooth_left hβ
  have h2 := p1fm_smooth_right hβ
  conv_lhs => rw [← p1fm_split β]
  rw [ManifoldForm.extDeriv_add (h1.of_le (by simp)) (h2.of_le (by simp)),
    p1fmInt_add (p1fm_contMDiffForm_extDeriv h1) (p1fm_contMDiffForm_extDeriv h2),
    p1fm_int_d_of_support (-1) (by norm_num) p1fmKm_closed p1fmKm_subset h1
      (fun w hw => by change p1fmRho w • β w = 0; rw [p1fmRho_eq_zero hw, zero_smul]),
    p1fm_int_d_of_support 1 (by norm_num) p1fmKp_closed p1fmKp_subset h2
      (fun w hw => by change (1 - p1fmRho w) • β w = 0; rw [p1fmRho_eq_one hw, zero_smul]),
    add_zero]

/-! ## 4. Forms of integral zero are exact -/

/-- Two `2`-forms with the same coefficient in `e` agree on the domain of `e`. -/
lemma p1fm_eq_of_cf (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2)
    {α β : ManifoldForm 𝓘(ℝ, E2) S2 2} {w : S2} (hw : w ∈ e.source)
    (h : p1fmCf e α (e w) = p1fmCf e β (e w)) : α w = β w := by
  rw [p1fmCf_self e α hw, p1fmCf_self e β hw] at h
  have hd : (p1fmDInv e w).det ≠ 0 :=
    det_chartChangeDeriv_ne_zero (n := ∞) (by simp) he
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) w) hw (mem_chart_source E2 w)
  have h' := mul_left_cancel₀ hd h
  exact (p1fm_eq_co_det (α w)).trans ((congrArg (· • p1Det p1Basis2) h').trans
    (p1fm_eq_co_det (β w)).symm)

/-- **The case of a form supported in the domain of one stereographic chart.** -/
theorem p1fm_exact_of_support (s : ℝ) (hs : s ^ 2 = 1) {K : Set S2} (hK : IsClosed K)
    (hKs : K ⊆ (p1fmCh s hs).source) {α : ManifoldForm 𝓘(ℝ, E2) S2 2}
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α) (h0 : ∀ w ∉ K, α w = 0) (hi : p1fmInt α = 0) :
    ∃ β : ManifoldForm 𝓘(ℝ, E2) S2 1, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ β ∧
      α = ManifoldForm.extDeriv β := by
  have he := p1fmCh_mem s hs
  have ht := p1fmCh_target s hs
  rw [p1fmInt_eq_ch s hs] at hi
  obtain ⟨X, hX, hXc, hdiv⟩ := p1fm_poincare (p1fmCf_contDiff he ht hα)
    (p1fm_hasCompactSupport _ hK hKs (fun y hy => p1fmCf_eq_zero _ (h0 _ hy)) ht) hi
  set σ : E2 → E2 [⋀^Fin 1]→L[ℝ] ℝ := fun y => (p1Det p1Basis2).curryLeft (X y) with hσdef
  have hσ : ContDiff ℝ ∞ σ := (p1Det p1Basis2).curryLeft.contDiff.comp hX
  have hσc : HasCompactSupport σ :=
    hXc.comp_left (g := fun x => (p1Det p1Basis2).curryLeft x) (map_zero _)
  have hβ := p1fmExt_contMDiff he ht hσ hσc
  refine ⟨p1fmExt (p1fmCh s hs) σ, hβ, funext fun w => ?_⟩
  by_cases hw : w ∈ (p1fmCh s hs).source
  · refine p1fm_eq_of_cf he hw ?_
    set y := p1fmCh s hs w
    have h1 := congrArg (fun f => f p1Basis2) (p1fm_chartForm_extDeriv he ht hβ y)
    have h2 : ManifoldForm.chartForm 𝓘(ℝ, E2) (p1fmCh s hs) (p1fmExt (p1fmCh s hs) σ) = σ :=
      funext fun z => p1fmExt_chartForm he σ (ht ▸ mem_univ z)
    rw [h2] at h1
    rw [hdiv y]
    exact ((h1.trans (p1fm_extDeriv_curryLeft p1Basis2 (hX.differentiable (by simp) y)))).symm
  · rw [h0 w (fun h => hw (hKs h))]
    symm
    refine ManifoldForm.extDeriv_eq_zero_of_eventually_eq_zero ?_
    have hn : w ∉ (p1fmCh s hs).symm '' tsupport σ := by
      rintro ⟨z, -, hz⟩
      exact hw (hz ▸ (p1fmCh s hs).map_target (ht ▸ mem_univ z))
    filter_upwards [(p1fmExt_closed (e := p1fmCh s hs) ht hσc).isOpen_compl.mem_nhds hn] with q hq
    exact p1fmExt_eq_zero_off σ hq

/-- **A smooth `2`-form of integral `1` with support in the overlap of the two charts.** -/
theorem p1fm_exists_overlap : ∃ γ : ManifoldForm 𝓘(ℝ, E2) S2 2,
    ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ γ ∧ (∀ w ∉ p1fmKm ∩ p1fmKp, γ w = 0) ∧
      p1fmInt γ = 1 := by
  set κ : S2 → ℝ := fun w => p1fmRho w * (1 - p1fmRho w) with hκ
  have hκs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ κ :=
    p1fmRho_contMDiff.mul (contMDiff_const.sub p1fmRho_contMDiff)
  have hκ0 : ∀ w ∉ p1fmKm ∩ p1fmKp, κ w = 0 := fun w hw => by
    by_cases h : w ∈ p1fmKm
    · have h' : w ∉ p1fmKp := fun h' => hw ⟨h, h'⟩
      simp only [hκ, p1fmRho_eq_one h', mul_zero]
    · simp only [hκ, p1fmRho_eq_zero h, zero_mul]
  have hκn : ∀ w, 0 ≤ κ w := fun w =>
    mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 (Real.smoothTransition.le_one _))
  have hγ := p1fmOm_contMDiff.smulFun le_rfl hκs
  set γ := ManifoldForm.smulFun κ p1fmOm with hγd
  have hγ0 : ∀ w ∉ p1fmKm ∩ p1fmKp, γ w = 0 := fun w hw => by
    change κ w • p1fmOm w = 0
    rw [hκ0 w hw, zero_smul]
  have hpos : 0 < p1fmInt γ := by
    have hc := (p1fmCf_contDiff t4fChi_mem t4fChi_target hγ).continuous
    have hs := p1fm_hasCompactSupport t4fChi p1fmKm_closed p1fmKm_subset
      (g := p1fmCf t4fChi γ) (fun y hy => p1fmCf_eq_zero _ (hγ0 _ fun h => hy h.1)) t4fChi_target
    have hval : ∀ y, p1fmCf t4fChi γ y = κ (t4fChi.symm y) * p1fmDens y := fun y => rfl
    -- the point `e₀`
    set w₀ : S2 := GWMemoir.pt 0 with hw₀
    have hw2 : (w₀ : E3) 2 = 0 := by simp [hw₀, GWMemoir.pt]
    have hw₀s : w₀ ∈ t4fChi.source := p1fmKm_subset (by
      change -(1 / 2) ≤ (w₀ : E3) 2; rw [hw2]; norm_num)
    have hρ : 0 < κ w₀ := by
      have h1 : p1fmRho w₀ = Real.smoothTransition (1 / 2) := by rw [p1fmRho, hw2, zero_add]
      simp only [hκ, h1]
      exact mul_pos (Real.smoothTransition.pos_of_pos (by norm_num))
        (sub_pos.2 (Real.smoothTransition.lt_one_of_lt_one (by norm_num)))
    refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs (fun y => ?_)
      (x := t4fChi w₀) ?_
    · change 0 ≤ p1fmCf t4fChi γ y
      rw [hval]
      exact mul_nonneg (hκn _) (p1fmDens_pos y).le
    · rw [hval, t4fChi.left_inv hw₀s]
      exact (mul_pos hρ (p1fmDens_pos _)).ne'
  refine ⟨(p1fmInt γ)⁻¹ • γ, ?_, fun w hw => ?_, ?_⟩
  · exact hγ.smulFun le_rfl (f := fun _ => (p1fmInt γ)⁻¹) contMDiff_const
  · change (p1fmInt γ)⁻¹ • γ w = 0
    rw [hγ0 w hw, smul_zero]
  · rw [p1fmInt_smul, inv_mul_cancel₀ hpos.ne']

/-- **`H²(S²) ≅ ℝ` through the integral**: for a smooth `2`-form `α` on `S²`, `∫_{S²} α = 0` if and
only if `α = dβ` with `β` a smooth `1`-form. -/
theorem p1fmInt_eq_zero_iff {α : ManifoldForm 𝓘(ℝ, E2) S2 2}
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α) :
    p1fmInt α = 0 ↔ ∃ β : ManifoldForm 𝓘(ℝ, E2) S2 1,
      ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ β ∧ α = ManifoldForm.extDeriv β := by
  constructor
  · intro hi
    obtain ⟨γ, hγ, hγ0, hγ1⟩ := p1fm_exists_overlap
    have h1 := p1fm_smooth_left hα
    have h2 := p1fm_smooth_right hα
    set α₁ := ManifoldForm.smulFun p1fmRho α with hα₁
    set α₂ := ManifoldForm.smulFun (fun w => 1 - p1fmRho w) α with hα₂
    have hα₁0 : ∀ w ∉ p1fmKm, α₁ w = 0 := fun w hw => by
      change p1fmRho w • α w = 0; rw [p1fmRho_eq_zero hw, zero_smul]
    have hα₂0 : ∀ w ∉ p1fmKp, α₂ w = 0 := fun w hw => by
      change (1 - p1fmRho w) • α w = 0; rw [p1fmRho_eq_one hw, zero_smul]
    have hsum : α₁ + α₂ = α := p1fm_split α
    set c := p1fmInt α₂ with hc
    have hcs : ∀ c : ℝ, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (c • γ) := fun c =>
      hγ.smulFun le_rfl (f := fun _ => c) contMDiff_const
    have hI : p1fmInt α₁ + c = 0 := by rw [hc, ← p1fmInt_add h1 h2, hsum, hi]
    obtain ⟨β₁, hβ₁, e₁⟩ := p1fm_exact_of_support (-1) (by norm_num) p1fmKm_closed p1fmKm_subset
      (h1.add (hcs c)) (fun w hw => by
        change α₁ w + c • γ w = 0
        rw [hα₁0 w hw, hγ0 w fun h => hw h.1, smul_zero, add_zero])
      (by rw [p1fmInt_add h1 (hcs c), p1fmInt_smul, hγ1, mul_one, hI])
    obtain ⟨β₂, hβ₂, e₂⟩ := p1fm_exact_of_support 1 (by norm_num) p1fmKp_closed p1fmKp_subset
      (h2.add (hcs (-c))) (fun w hw => by
        change α₂ w + (-c) • γ w = 0
        rw [hα₂0 w hw, hγ0 w fun h => hw h.2, smul_zero, add_zero])
      (by rw [p1fmInt_add h2 (hcs (-c)), p1fmInt_smul, hγ1, mul_one, ← hc, add_neg_cancel])
    refine ⟨β₁ + β₂, hβ₁.add hβ₂, ?_⟩
    rw [ManifoldForm.extDeriv_add (hβ₁.of_le (by simp)) (hβ₂.of_le (by simp)), ← e₁, ← e₂,
      add_add_add_comm, hsum, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  · rintro ⟨β, hβ, rfl⟩
    exact p1fmInt_extDeriv hβ

/-- Two smooth `2`-forms have the same integral if and only if they differ by some `dβ`. -/
theorem p1fmInt_eq_iff {α α' : ManifoldForm 𝓘(ℝ, E2) S2 2}
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α)
    (hα' : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α') :
    p1fmInt α = p1fmInt α' ↔ ∃ β : ManifoldForm 𝓘(ℝ, E2) S2 1,
      ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ β ∧ α = α' + ManifoldForm.extDeriv β := by
  have hn : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ ((-1 : ℝ) • α') :=
    hα'.smulFun le_rfl (f := fun _ => (-1 : ℝ)) contMDiff_const
  have h := p1fmInt_eq_zero_iff (hα.add hn)
  rw [p1fmInt_add hα hn, p1fmInt_smul, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at h
  rw [h]
  refine exists_congr fun β => and_congr_right fun _ => ?_
  rw [neg_smul, one_smul, ← sub_eq_add_neg, sub_eq_iff_eq_add']

end GWMemoir
