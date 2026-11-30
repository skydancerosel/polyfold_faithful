import GWMemoir.AreaPChart
import GWMemoir.AreaPoinc

/-!
# Stokes with punctures: `∫_S v*ω = 0` for maps that are `C¹` off finitely many points

For a compact surface `S` (any `NodalSurface`), a finite set `P ⊂ S` and a continuous map
`v : S → E` into a finite dimensional space which is `C¹` off `P` and, in the chart at each
`p ∈ P`, decays of some order `γ > 0` (`AreaPDecayAt`: `‖v - v(p)‖ ≤ C ‖y - y₀‖^γ` and
`‖Dv‖ ≤ C ‖y - y₀‖^(γ - 1)`, with `v` not assumed differentiable at `p`), the integral of
`v*ω` over `S` vanishes for every field `ω` with a `C¹` primitive (`AreaPrim`).  The integral is
the memoir's (`NodalSurface.surfaceIntegral`).

The proof cuts `v` off near each `p`: `v_ε = v + χ_ε (v(p) - v)` is constant near `p` and equal
to `v` off a ball of radius `ε` in the chart at `p`.  The difference `v*ω - v_ε*ω` is supported in
that ball and is bounded there by `B ‖y - y₀‖^(2γ - 2)`, uniformly in `ε`, which is integrable on
`ℝ²` since `γ > 0`.  Dominated convergence gives `∫ (v*ω - v_ε*ω) → 0`, and induction on `P` with
`surfaceIntegral_hpull_eq_zero` for `C¹` maps closes the argument.  This is the limit of the
boundary terms on shrinking circles, written without boundary integrals.

* `NodalSurface.AreaPAdm P v`: the class of maps above.
* `areaP_chart_estimate`: the uniform bound and the limit in the chart at `p`.
* **`NodalSurface.areaP_stokes`**: the chart densities of `v*ω` are integrable and
  `∫_S v*ω = 0`.
* **`NodalSurface.area_eq_zero_of_punct`**: for a symplectic form on `E` and a map of this
  class, the area `∫_C u*ω` vanishes on every component.
-/

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory

noncomputable section

namespace GWMemoir

lemma AreaPrim.om_self {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : AreaPrim E)
    (p a : E) : A.om p a a = 0 := by
  rw [← A.d_lam p a a, sub_self]

namespace NodalSurface

variable {m : ℕ} {X : NodalSurface m}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

variable (X) in
/-- **The maps of Stokes with punctures**: continuous, `C¹` off the finite set `P`, and decaying
of some order `γ > 0` in the chart at each point of `P`. -/
def AreaPAdm (P : Finset X.S) (v : X.S → E) : Prop :=
  Continuous v ∧ (∀ x ∉ P, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 v x) ∧
    ∀ p ∈ P, AreaPDecayAt (v ∘ X.areaPt p) (extChartAt 𝓘(ℝ, E2) p p)

lemma areaHPull_self (A : AreaPrim E) (v : X.S → E) (x : X.S) (a : E2) :
    X.areaHPull A v x a a = 0 := by
  simp [areaHPull, A.om_self]

lemma areaHPull_congr (A : AreaPrim E) {v w : X.S → E} {x : X.S} (h : v =ᶠ[𝓝 x] w) :
    X.areaHPull A v x = X.areaHPull A w x := by
  simp only [areaHPull, areaMD, h.mfderiv_eq, h.eq_of_nhds]

lemma areaDens_sub (x₀ : X.S) (ρ : X.S → ℝ) (σ τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) (y : E2) :
    X.areaDens x₀ (fun x => ρ x • (σ x - τ x)) y =
      X.areaDens x₀ (fun x => ρ x • σ x) y - X.areaDens x₀ (fun x => ρ x • τ x) y := by
  simp only [areaDens, smul_sub, ContinuousLinearMap.sub_apply]; ring

lemma abs_areaSgn_le (x₀ : X.S) (y : E2) : |X.areaSgn x₀ y| ≤ 1 := by
  unfold areaSgn
  rcases SignType.sign (X.areaJ x₀ y (areaE 0) 1) with _ | _ | _ <;> simp

lemma norm_areaE (i : Fin 2) : ‖areaE i‖ = 1 := by simp [areaE]

/-- The difference `v*ω - v_ε*ω`. -/
def areaPDiff (A : AreaPrim E) (p : X.S) (ε : ℝ) (v : X.S → E) (x : X.S) :
    E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  X.areaHPull A v x - X.areaHPull A (X.areaPCutS p ε v) x

lemma areaPDiff_self (A : AreaPrim E) (p : X.S) (ε : ℝ) (v : X.S → E) (x : X.S) (a : E2) :
    X.areaPDiff A p ε v x a a = 0 := by
  simp [areaPDiff, areaHPull_self]

lemma areaPDiff_eq_zero (A : AreaPrim E) {p : X.S} {ε : ℝ} (hε : 0 < ε)
    (hKt : Metric.closedBall (extChartAt 𝓘(ℝ, E2) p p) ε ⊆ (extChartAt 𝓘(ℝ, E2) p).target)
    (v : X.S → E) {x : X.S} (hx : x ∉ X.areaPK p ε) : X.areaPDiff A p ε v x = 0 := by
  rw [areaPDiff, areaHPull_congr A (areaPCutS_eventuallyEq_of_notMem hε hKt v hx), sub_self]

lemma areaPt_notMem_areaPK {p : X.S} {ε : ℝ}
    (hKt : Metric.closedBall (extChartAt 𝓘(ℝ, E2) p p) ε ⊆ (extChartAt 𝓘(ℝ, E2) p).target)
    {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) p).target)
    (hyε : ε < ‖y - extChartAt 𝓘(ℝ, E2) p p‖) : X.areaPt p y ∉ X.areaPK p ε := by
  rintro ⟨y', hy', he⟩
  have := areaPt_injOn (hKt hy') hy he
  rw [Metric.mem_closedBall, dist_eq_norm, this] at hy'
  linarith

/-! ## The estimate in the chart at a puncture -/

open Classical in
/-- **The estimate at a puncture**: for `v` of class `AreaPAdm (insert p P')`, `p ∉ P'`, and a
continuous `ρ`, the chart density at `p` of `ρ (v*ω - v_ε*ω)` is integrable for small `ε`, and
its integral tends to `0` as `ε → 0`. -/
theorem areaP_chart_estimate (A : AreaPrim E) {P' : Finset X.S} {p : X.S} (hp : p ∉ P')
    {v : X.S → E} (hv : X.AreaPAdm (insert p P') v) {ρ : X.S → ℝ} (hρ : Continuous ρ) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (X.areaDens p fun x => ρ x • X.areaPDiff A p ε v x)
      (extChartAt 𝓘(ℝ, E2) p).target) ∧
    Tendsto (fun ε => X.chartIntegral p fun x => ρ x • X.areaPDiff A p ε v x) (𝓝[>] 0)
      (𝓝 0) := by
  classical
  obtain ⟨γ, hγ, -, C, r, hC, hr, hdec⟩ := hv.2.2 p (Finset.mem_insert_self p P')
  set y₀ := extChartAt 𝓘(ℝ, E2) p p with hy₀
  set U := (extChartAt 𝓘(ℝ, E2) p).target with hU
  have hUo : IsOpen U := isOpen_extChartAt_target p
  set V : E2 → E := v ∘ X.areaPt p with hV
  -- the radius `ε₀`
  have hP'o : ((P' : Set X.S))ᶜ ∈ 𝓝 p :=
    P'.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using hp)
  obtain ⟨ε₀, ⟨⟨hKt₀, hKP₀⟩, hε₀r⟩, hε₀⟩ :=
    (((areaP_closedBall_eventually_subset_target (X := X) (p := p)).and
      (areaPK_eventually_subset (X := X) hP'o)).and (Ioo_mem_nhdsGT hr)).and
      self_mem_nhdsWithin |>.exists
  have hε₀ : (0 : ℝ) < ε₀ := hε₀
  have hε₀r : ε₀ < r := hε₀r.2
  -- bounds
  obtain ⟨Mu, hMu⟩ := isCompact_univ.exists_bound_of_continuousOn hv.1.continuousOn
  obtain ⟨Mρ, hMρ⟩ := isCompact_univ.exists_bound_of_continuousOn hρ.continuousOn
  obtain ⟨Mω, hMω⟩ := (isCompact_closedBall (0 : E) (3 * Mu)).exists_bound_of_continuousOn
    A.cont_om.continuousOn
  obtain ⟨M, hM0, hM⟩ := exists_areaPPsi_fderiv_le
  have hMu0 : 0 ≤ Mu := (norm_nonneg _).trans (hMu p (mem_univ _))
  have hMρ0 : 0 ≤ Mρ := (norm_nonneg _).trans (hMρ p (mem_univ _))
  have hMω0 : 0 ≤ Mω := (norm_nonneg _).trans (hMω 0 (by simp; positivity))
  set B : ℝ := Mρ * Mω * (C ^ 2 + ((2 + M) * C) ^ 2) with hB
  have hB0 : 0 ≤ B := by positivity
  set G : E2 → ℝ := (Metric.ball y₀ ε₀).indicator fun y => B * ‖y - y₀‖ ^ (2 * γ - 2) with hG
  have hG0 : ∀ y, 0 ≤ G y := fun y => by
    rw [hG]
    exact indicator_nonneg (fun y _ => mul_nonneg hB0 (Real.rpow_nonneg (norm_nonneg _) _)) y
  -- points of the punctured ball
  have hpt : ∀ y ∈ U, y ≠ y₀ → ‖y - y₀‖ < ε₀ → X.areaPt p y ∉ insert p P' := by
    intro y hy hne hyε hmem
    rcases Finset.mem_insert.1 hmem with h | h
    · exact hne (areaPt_injOn hy (center_mem_target p) (h.trans (areaPt_center p).symm))
    · exact hKP₀ ⟨y, by rw [Metric.mem_closedBall, dist_eq_norm]; exact hyε.le, rfl⟩ h
  have hVc : ∀ y ∈ U, y ≠ y₀ → ‖y - y₀‖ < ε₀ → ContDiffAt ℝ 1 V y := fun y hy hne hyε =>
    contDiffAt_comp_areaPt hy (hv.2.1 _ (hpt y hy hne hyε))
  -- the expression of the density
  set Ex : ℝ → E2 → ℝ := fun ε y => X.areaSgn p y * (ρ (X.areaPt p y) *
    (A.om (V y) (fderiv ℝ V y (areaE 0)) (fderiv ℝ V y (areaE 1)) -
      A.om (areaPCut ε y₀ V y) (fderiv ℝ (areaPCut ε y₀ V) y (areaE 0))
        (fderiv ℝ (areaPCut ε y₀ V) y (areaE 1)))) with hEx
  set F : ℝ → E2 → ℝ := fun ε => X.areaDens p fun x => ρ x • X.areaPDiff A p ε v x with hF
  have hKt : ∀ ε, ε ≤ ε₀ → Metric.closedBall y₀ ε ⊆ U := fun ε hε =>
    (Metric.closedBall_subset_closedBall hε).trans hKt₀
  have hform : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ y ∈ U, y ≠ y₀ → ‖y - y₀‖ < ε₀ → F ε y = Ex ε y := by
    intro ε hε hεε y hy hne hyε
    have hx := hpt y hy hne hyε
    have hdu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v (X.areaPt p y) :=
      (hv.2.1 _ hx).mdifferentiableAt one_ne_zero
    have hdc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (X.areaPCutS p ε v) (X.areaPt p y) :=
      (areaPCutS_contMDiffAt hε (hKt ε hεε) (hv.2.1 _ hx)).mdifferentiableAt one_ne_zero
    have he := areaPCutS_comp_eventuallyEq (ε := ε) v hy
    simp only [hF, areaPDiff, areaDens_sub, areaDens_smul_hpull A hy hdu,
      areaDens_smul_hpull A hy hdc, he.fderiv_eq, hEx]
    simp only [areaPCutS_areaPt v hy]
    rw [mul_sub, mul_sub]; rfl
  have hzero : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ y ∈ U, ε < ‖y - y₀‖ → F ε y = 0 := by
    intro ε hε hεε y hy hyε
    simp [hF, areaDens, areaPDiff_eq_zero A hε (hKt ε hεε) v
      (areaPt_notMem_areaPK (hKt ε hεε) hy hyε)]
  -- the uniform bound
  have hbound : ∀ ε, 0 < ε → ε < ε₀ → ∀ y ∈ U, y ≠ y₀ → |F ε y| ≤ G y := by
    intro ε hε hεε y hy hne
    by_cases hyε : ‖y - y₀‖ < ε₀
    · rw [hform ε hε hεε.le y hy hne hyε]
      have hd0 : 0 < ‖y - y₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      set d := ‖y - y₀‖
      obtain ⟨-, -, hD⟩ := hdec y hne (hyε.trans hε₀r)
      obtain ⟨-, hDc⟩ := areaP_cut_fderiv_le hC (fun y' hne' hy' => hdec y' hne' hy') hM0 hM hε
        hne (hyε.trans hε₀r)
      have hVy : ‖V y‖ ≤ Mu := hMu _ (mem_univ _)
      have hVy₀ : ‖V y₀‖ ≤ Mu := hMu _ (mem_univ _)
      have hVc' : ‖areaPCut ε y₀ V y‖ ≤ 3 * Mu := by
        refine (norm_areaPCut_le ε y₀ V y).trans ?_
        linarith [norm_sub_le (V y₀) (V y)]
      have hω1 : ‖A.om (V y)‖ ≤ Mω := hMω _ (by
        rw [mem_closedBall_zero_iff]; linarith)
      have hω2 : ‖A.om (areaPCut ε y₀ V y)‖ ≤ Mω :=
        hMω _ (by rw [mem_closedBall_zero_iff]; exact hVc')
      have hpow : 0 ≤ d ^ (γ - 1) := Real.rpow_nonneg hd0.le _
      have hsq : d ^ (γ - 1) * d ^ (γ - 1) = d ^ (2 * γ - 2) := by
        rw [← Real.rpow_add hd0]; congr 1; ring
      have bnd : ∀ (z : E) (L : E2 →L[ℝ] E) (K : ℝ), ‖A.om z‖ ≤ Mω → ‖L‖ ≤ K →
          |A.om z (L (areaE 0)) (L (areaE 1))| ≤ Mω * (K * K) := by
        intro z L K hz hL
        have hL0 : ∀ i, ‖L (areaE i)‖ ≤ K := fun i =>
          (L.le_opNorm _).trans (by rw [norm_areaE, mul_one]; exact hL)
        have hK : 0 ≤ K := (norm_nonneg _).trans (hL0 0)
        rw [← Real.norm_eq_abs]
        refine ((A.om z).le_opNorm₂ _ _).trans ?_
        refine (mul_le_mul (mul_le_mul hz (hL0 0) (norm_nonneg _) hMω0) (hL0 1) (norm_nonneg _)
          (mul_nonneg hMω0 hK)).trans (le_of_eq (by ring))
      have b1 := bnd (V y) (fderiv ℝ V y) _ hω1 hD
      have b2 := bnd _ (fderiv ℝ (areaPCut ε y₀ V) y) _ hω2 hDc
      have hρy : |ρ (X.areaPt p y)| ≤ Mρ := by
        rw [← Real.norm_eq_abs]; exact hMρ _ (mem_univ _)
      rw [hG, indicator_of_mem (by rw [Metric.mem_ball, dist_eq_norm]; exact hyε)]
      simp only [hEx]
      rw [abs_mul, abs_mul]
      calc |X.areaSgn p y| * (|ρ (X.areaPt p y)| * |A.om (V y) (fderiv ℝ V y (areaE 0))
              (fderiv ℝ V y (areaE 1)) - A.om (areaPCut ε y₀ V y)
              (fderiv ℝ (areaPCut ε y₀ V) y (areaE 0)) (fderiv ℝ (areaPCut ε y₀ V) y (areaE 1))|)
          ≤ 1 * (Mρ * (Mω * ((C * d ^ (γ - 1)) * (C * d ^ (γ - 1))) +
              Mω * (((2 + M) * C * d ^ (γ - 1)) * ((2 + M) * C * d ^ (γ - 1))))) := by
            gcongr
            · exact abs_areaSgn_le p y
            · exact (abs_sub _ _).trans (add_le_add b1 b2)
        _ = B * d ^ (2 * γ - 2) := by rw [hB, ← hsq]; ring
    · push Not at hyε
      rw [hzero ε hε hεε.le y hy (hεε.trans_le hyε), abs_zero]
      exact hG0 y
  -- continuity off the centre
  have hcont : ∀ ε, 0 < ε → ε < ε₀ → ContinuousOn (F ε) (U \ {y₀}) := by
    intro ε hε hεε y hy
    have hyU : y ∈ U := hy.1
    have hne : y ≠ y₀ := hy.2
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hyε : ε < ‖y - y₀‖
    · have hev : F ε =ᶠ[𝓝 y] fun _ => 0 := by
        have hm : {y' | ε < ‖y' - y₀‖} ∈ 𝓝 y :=
          (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hyε
        filter_upwards [hm, hUo.mem_nhds hyU] with y' h1 h2
        exact hzero ε hε hεε.le y' h2 h1
      exact continuousAt_const.congr hev.symm
    · push Not at hyε
      have hyε₀ : ‖y - y₀‖ < ε₀ := hyε.trans_lt hεε
      set N : Set E2 := U ∩ {y' | ‖y' - y₀‖ < ε₀} ∩ {y₀}ᶜ with hN
      have hNo : IsOpen N := (hUo.inter (isOpen_lt (continuous_id.sub continuous_const).norm
        continuous_const)).inter isOpen_compl_singleton
      have hyN : y ∈ N := ⟨⟨hyU, hyε₀⟩, hne⟩
      have hNV : ContDiffOn ℝ 1 V N := fun y' hy' =>
        (hVc y' hy'.1.1 hy'.2 hy'.1.2).contDiffWithinAt
      have hNC : ContDiffOn ℝ 1 (areaPCut ε y₀ V) N := fun y' hy' =>
        ((hVc y' hy'.1.1 hy'.2 hy'.1.2).add ((((areaPPsiS_contDiff ε y₀).of_le
          (by simp)).contDiffAt).smul (contDiffAt_const.sub
            (hVc y' hy'.1.1 hy'.2 hy'.1.2)))).contDiffWithinAt
      have hev : F ε =ᶠ[𝓝 y] Ex ε := by
        filter_upwards [hNo.mem_nhds hyN] with y' hy'
        exact hform ε hε hεε.le y' hy'.1.1 hy'.2 hy'.1.2
      refine ContinuousAt.congr ?_ hev.symm
      have hnN : N ∈ 𝓝 y := hNo.mem_nhds hyN
      have c1 : ContinuousAt V y := (hNV.continuousOn).continuousAt hnN
      have c2 : ContinuousAt (fderiv ℝ V) y :=
        (hNV.continuousOn_fderiv_of_isOpen hNo le_rfl).continuousAt hnN
      have c3 : ContinuousAt (areaPCut ε y₀ V) y := (hNC.continuousOn).continuousAt hnN
      have c4 : ContinuousAt (fderiv ℝ (areaPCut ε y₀ V)) y :=
        (hNC.continuousOn_fderiv_of_isOpen hNo le_rfl).continuousAt hnN
      have cs : ContinuousAt (X.areaSgn p) y :=
        (continuousOn_areaSgn p).continuousAt (hUo.mem_nhds hyU)
      have cρ : ContinuousAt (fun y => ρ (X.areaPt p y)) y :=
        hρ.continuousAt.comp (continuousAt_areaPt hyU)
      have ca : ∀ i : Fin 2, ContinuousAt (fun y => fderiv ℝ V y (areaE i)) y := fun i =>
        c2.clm_apply continuousAt_const
      have cb : ∀ i : Fin 2, ContinuousAt (fun y => fderiv ℝ (areaPCut ε y₀ V) y (areaE i)) y :=
        fun i => c4.clm_apply continuousAt_const
      have c5 := ((A.cont_om.continuousAt.comp c1).clm_apply (ca 0)).clm_apply (ca 1)
      have c6 := ((A.cont_om.continuousAt.comp c3).clm_apply (cb 0)).clm_apply (cb 1)
      exact cs.mul (cρ.mul (c5.sub c6))
  -- measure theory
  have hnull : ∀ᵐ y ∂(volume.restrict U), y ≠ y₀ :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (measure_singleton y₀))
  have hrestr : (volume.restrict (U \ {y₀}) : Measure E2) = volume.restrict U :=
    Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton y₀))
  have hmeas : ∀ ε, 0 < ε → ε < ε₀ → AEStronglyMeasurable (F ε) (volume.restrict U) := by
    intro ε hε hεε
    rw [← hrestr]
    exact (hcont ε hε hεε).aestronglyMeasurable (hUo.measurableSet.diff (measurableSet_singleton _))
  have hGi : Integrable G (volume.restrict U) :=
    ((areaP_integrableOn_rpow hγ B y₀ ε₀).integrable_indicator
      Metric.isOpen_ball.measurableSet).restrict
  have hbd : ∀ ε, 0 < ε → ε < ε₀ → ∀ᵐ y ∂(volume.restrict U), ‖F ε y‖ ≤ G y := by
    intro ε hε hεε
    filter_upwards [ae_restrict_mem hUo.measurableSet, hnull] with y hy hne
    rw [Real.norm_eq_abs]; exact hbound ε hε hεε y hy hne
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < ε₀ :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hε₀) fun ε h => h
  refine ⟨hsmall.mono fun ε h => ?_, ?_⟩
  · exact hGi.mono' (hmeas ε h.1 h.2) (hbd ε h.1 h.2)
  · have hT := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
      (μ := volume.restrict U) (F := F) (f := fun _ => (0 : ℝ)) G
      (hsmall.mono fun ε h => hmeas ε h.1 h.2) (hsmall.mono fun ε h => hbd ε h.1 h.2) hGi ?_
    · rw [integral_zero] at hT; exact hT
    · filter_upwards [ae_restrict_mem hUo.measurableSet, hnull] with y hy hne
      have hd0 : 0 < ‖y - y₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min hd0 hε₀)] with ε hε
      exact (hzero ε hε.1 (hε.2.le.trans (min_le_right _ _)) y hy
        (hε.2.trans_le (min_le_left _ _))).symm

/-! ## The induction on the punctures -/

variable (X) in
/-- The conclusion of Stokes with punctures for `v`: integrable chart densities of `ρ v*ω` and
`∫_S v*ω = 0`. -/
def AreaPConcl (A : AreaPrim E) (v : X.S → E) : Prop :=
  (∀ (i : X.S) (ρ : X.S → ℝ), ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ →
      tsupport ρ ⊆ (extChartAt 𝓘(ℝ, E2) i).source →
      IntegrableOn (X.areaDens i fun x => ρ x • X.areaHPull A v x)
        (extChartAt 𝓘(ℝ, E2) i).target) ∧
    X.surfaceIntegral (X.areaHPull A v) = 0

lemma integrableOn_smul_hpull_C1 (A : AreaPrim E) {i : X.S} {ρ : X.S → ℝ}
    (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ) (hsupp : tsupport ρ ⊆ (extChartAt 𝓘(ℝ, E2) i).source)
    {v : X.S → E} (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 v) :
    IntegrableOn (X.areaDens i fun x => ρ x • X.areaHPull A v x)
      (extChartAt 𝓘(ℝ, E2) i).target := by
  have hUo := isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) (M := X.S) i
  refine integrableOn_target ?_ (isClosed_tsupport ρ).isCompact hsupp fun y _ hyK => by
    simp [areaDens, image_eq_zero_of_notMem_tsupport hyK]
  have hFs := contDiffOn_comp_areaPt (WithTop.coe_le_coe.2 le_top) hv i
  have hRs := contDiffOn_comp_areaPt le_rfl hρ i
  have hF4 := hFs.continuousOn_fderiv_of_isOpen hUo le_rfl
  have hFa : ∀ a : Fin 2, ContinuousOn (fun y => fderiv ℝ (v ∘ X.areaPt i) y (areaE a))
      (extChartAt 𝓘(ℝ, E2) i).target := fun a => hF4.clm_apply continuousOn_const
  refine ((continuousOn_areaSgn i).mul (hRs.continuousOn.mul
    (((A.cont_om.comp_continuousOn hFs.continuousOn).clm_apply (hFa 0)).clm_apply
      (hFa 1)))).congr fun y hy => ?_
  exact areaDens_smul_hpull A hy (hv.mdifferentiableAt one_ne_zero)

lemma areaPConcl_of_C1 (A : AreaPrim E) {v : X.S → E} (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 v) :
    X.AreaPConcl A v :=
  ⟨fun _ _ hρ hsupp => integrableOn_smul_hpull_C1 A hρ hsupp hv,
    surfaceIntegral_hpull_eq_zero A hv⟩

open Classical in
/-- **One puncture less**: if the conclusion holds for the maps of class `AreaPAdm P'`, it holds
for those of class `AreaPAdm (insert p P')`. -/
theorem areaP_step (A : AreaPrim E) {P' : Finset X.S} {p : X.S} (hp : p ∉ P')
    (ih : ∀ w : X.S → E, X.AreaPAdm P' w → X.AreaPConcl A w)
    {v : X.S → E} (hv : X.AreaPAdm (insert p P') v) : X.AreaPConcl A v := by
  have hKt := areaP_closedBall_eventually_subset_target (X := X) (p := p)
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hP'o : ((P' : Set X.S))ᶜ ∈ 𝓝 p :=
    P'.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using hp)
  have hKP := areaPK_eventually_subset (X := X) hP'o
  -- the cut-off maps have one puncture less
  have hadm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), X.AreaPAdm P' (X.areaPCutS p ε v) := by
    filter_upwards [hKt, hpos, hKP] with ε hKt hε hKP
    refine ⟨areaPCutS_continuous hε hKt hv.1, fun x hx => ?_, fun q hq => ?_⟩
    · by_cases hxp : x = p
      · subst hxp
        exact contMDiffAt_const.congr_of_eventuallyEq (areaPCutS_eventually_const hε v)
      · exact areaPCutS_contMDiffAt hε hKt (hv.2.1 x (by simp [hxp, hx]))
    · have hqK : q ∉ X.areaPK p ε := fun h => hKP h hq
      have h1 := areaPCutS_eventuallyEq_of_notMem hε hKt v hqK
      have h2 : Tendsto (X.areaPt q) (𝓝 (extChartAt 𝓘(ℝ, E2) q q)) (𝓝 q) := by
        have := continuousAt_areaPt (X := X) (center_mem_target q)
        rwa [ContinuousAt, areaPt_center] at this
      exact (hv.2.2 q (Finset.mem_insert_of_mem hq)).congr (h1.comp_tendsto h2).symm
  -- the pieces near `p`, read in any chart
  have hpiece : ∀ (i : X.S) (ρ : X.S → ℝ), ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ →
      tsupport ρ ⊆ (extChartAt 𝓘(ℝ, E2) i).source →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IntegrableOn (X.areaDens i fun x => ρ x • X.areaPDiff A p ε v x)
          (extChartAt 𝓘(ℝ, E2) i).target ∧
        X.chartIntegral i (fun x => ρ x • X.areaPDiff A p ε v x) =
          X.chartIntegral p (fun x => ρ x • X.areaPDiff A p ε v x) := by
    intro i ρ hρ hsupp
    obtain ⟨hint, -⟩ := areaP_chart_estimate A hp hv hρ.continuous
    by_cases hpi : p ∈ (extChartAt 𝓘(ℝ, E2) i).source
    · have hW : (extChartAt 𝓘(ℝ, E2) i).source ∩ (extChartAt 𝓘(ℝ, E2) p).source ∈ 𝓝 p :=
        Filter.inter_mem ((isOpen_extChartAt_source i).mem_nhds hpi)
          (extChartAt_source_mem_nhds p)
      filter_upwards [hint, hKt, hpos, areaPK_eventually_subset (X := X) hW]
        with ε hI hKt hε hKW
      have halt : ∀ x a, (fun x => ρ x • X.areaPDiff A p ε v x) x a a = 0 := fun x a => by
        simp [areaPDiff_self]
      have h0 : ∀ x ∉ X.areaPK p ε, (fun x => ρ x • X.areaPDiff A p ε v x) x = 0 :=
        fun x hx => by simp [areaPDiff_eq_zero A hε hKt v hx]
      exact ⟨integrableOn_areaDens_change halt (fun x hx => ⟨(hKW hx).2, (hKW hx).1⟩) h0 hI,
        chartIntegral_change halt hKW h0⟩
    · have hpρ : p ∉ tsupport ρ := fun h => hpi (hsupp h)
      filter_upwards [hKt, hpos, areaPK_eventually_subset (X := X)
        ((isClosed_tsupport ρ).isOpen_compl.mem_nhds hpρ)] with ε hKt hε hKW
      have hz : (fun x => ρ x • X.areaPDiff A p ε v x) = fun _ => 0 := by
        funext x
        by_cases hx : x ∈ X.areaPK p ε
        · simp [image_eq_zero_of_notMem_tsupport (hKW hx)]
        · simp [areaPDiff_eq_zero A hε hKt v hx]
      have hd : X.areaDens i (fun _ => (0 : E2 →L[ℝ] E2 →L[ℝ] ℝ)) = fun _ => 0 := by
        funext y; simp [areaDens]
      rw [hz, chartIntegral_zero, chartIntegral_zero, hd]
      exact ⟨integrableOn_zero, rfl⟩
  refine ⟨fun i ρ hρ hsupp => ?_, ?_⟩
  · obtain ⟨ε, hA, hP⟩ := (hadm.and (hpiece i ρ hρ hsupp)).exists
    have h1 := (ih _ hA).1 i ρ hρ hsupp
    have e : X.areaDens i (fun x => ρ x • X.areaHPull A v x) = fun y =>
        X.areaDens i (fun x => ρ x • X.areaHPull A (X.areaPCutS p ε v) x) y +
          X.areaDens i (fun x => ρ x • X.areaPDiff A p ε v x) y := by
      funext y; simp only [areaDens, areaPDiff, smul_sub, ContinuousLinearMap.sub_apply]; ring
    rw [e]; exact h1.add hP.1
  · set Q := (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ, E2) X.S).choose
      with hQdef
    have hQ := (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ, E2)
      X.S).choose_spec
    have hfin := Q.locallyFinite.finite_nonempty_of_compact
    set s := hfin.toFinset with hs
    have hz : ∀ i ∉ s, ∀ x, Q i x = 0 := by
      intro i hi x
      by_contra h
      exact hi (hfin.mem_toFinset.2 ⟨x, h⟩)
    have hsum : ∀ σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ,
        X.surfaceIntegral σ = ∑ i ∈ s, X.chartIntegral i (fun y => Q i y • σ y) := by
      intro σ
      refine finsum_eq_sum_of_support_subset _ ?_
      intro i hi
      by_contra h
      apply hi
      have : (fun y => Q i y • σ y) = fun _ => 0 := by funext y; simp [hz i h y]
      change X.chartIntegral i (fun y => Q i y • σ y) = 0
      rw [this, chartIntegral_zero]
    have hsupp : ∀ i, tsupport (Q i) ⊆ (extChartAt 𝓘(ℝ, E2) i).source := fun i => by
      rw [extChartAt_source]; exact hQ i
    have hsm : ∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (Q i) := fun i => (Q i).contMDiff
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), X.surfaceIntegral (X.areaHPull A v) =
        ∑ i ∈ s, X.chartIntegral p (fun x => Q i x • X.areaPDiff A p ε v x) := by
      filter_upwards [hadm, (Filter.eventually_all_finset s).2 fun i _ =>
        hpiece i (Q i) (hsm i) (hsupp i)] with ε hA hP
      have hIH := ih _ hA
      have h2 := hIH.2
      rw [hsum] at h2
      have e1 : ∀ i ∈ s, X.chartIntegral i (fun y => Q i y • X.areaHPull A v y) =
          X.chartIntegral i (fun y => Q i y • X.areaHPull A (X.areaPCutS p ε v) y) +
            X.chartIntegral p (fun x => Q i x • X.areaPDiff A p ε v x) := by
        intro i hi
        have hfield : (fun y => Q i y • X.areaHPull A v y) = fun y =>
            Q i y • X.areaHPull A (X.areaPCutS p ε v) y + Q i y • X.areaPDiff A p ε v y := by
          funext y; simp [areaPDiff, ← smul_add]
        rw [hfield, chartIntegral_add i (hIH.1 i (Q i) (hsm i) (hsupp i)) (hP i hi).1,
          (hP i hi).2]
      rw [hsum, Finset.sum_congr rfl e1, Finset.sum_add_distrib, h2, zero_add]
    have hT : Tendsto (fun ε => ∑ i ∈ s, X.chartIntegral p (fun x => Q i x • X.areaPDiff A p ε v x))
        (𝓝[>] 0) (𝓝 0) := by
      have := tendsto_finsetSum s fun i _ => (areaP_chart_estimate A hp hv (hsm i).continuous).2
      simpa using this
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hT

/-- **Stokes with punctures**: for a field `ω` with a `C¹` primitive and a map `v` which is
continuous, `C¹` off a finite set `P` and of power decay at the points of `P`, the chart densities
of `ρ v*ω` are integrable and `∫_S v*ω = 0`. -/
theorem areaP_stokes (A : AreaPrim E) (P : Finset X.S) {v : X.S → E} (hv : X.AreaPAdm P v) :
    X.AreaPConcl A v := by
  classical
  induction P using Finset.induction_on generalizing v with
  | empty => exact areaPConcl_of_C1 A fun x => hv.2.1 x (Finset.notMem_empty x)
  | insert p P' hp ih => exact areaP_step A hp (fun w hw => ih hw) hv

/-- **`∫_S v*ω = 0`** for the maps of `AreaPAdm`. -/
theorem surfaceIntegral_hpull_eq_zero_of_punct (A : AreaPrim E) {P : Finset X.S} {v : X.S → E}
    (hv : X.AreaPAdm P v) : X.surfaceIntegral (X.areaHPull A v) = 0 :=
  (areaP_stokes A P hv).2

/-- The class `AreaPAdm` is stable under restriction to a component (extension by `0`). -/
lemma AreaPAdm.indicator {P : Finset X.S} {v : X.S → E} (hv : X.AreaPAdm P v) {C : Set X.S}
    (hCo : IsOpen C) (hCc : IsClosed C) : X.AreaPAdm P (C.indicator v) := by
  classical
  have hC : ∀ y ∈ C, C.indicator v =ᶠ[𝓝 y] v := fun y hy => by
    filter_upwards [hCo.mem_nhds hy] with z hz
    simp [indicator_of_mem hz]
  have hN : ∀ y ∉ C, C.indicator v =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    filter_upwards [hCc.isOpen_compl.mem_nhds hy] with z hz
    simp [indicator_of_notMem hz]
  refine ⟨continuous_iff_continuousAt.2 fun y => ?_, fun y hy => ?_, fun q hq => ?_⟩
  · by_cases h : y ∈ C
    · exact hv.1.continuousAt.congr (hC y h).symm
    · exact continuousAt_const.congr (hN y h).symm
  · by_cases h : y ∈ C
    · exact (hv.2.1 y hy).congr_of_eventuallyEq (hC y h)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hN y h)
  · have h2 : Tendsto (X.areaPt q) (𝓝 (extChartAt 𝓘(ℝ, E2) q q)) (𝓝 q) := by
      have := continuousAt_areaPt (X := X) (center_mem_target q)
      rwa [ContinuousAt, areaPt_center] at this
    by_cases h : q ∈ C
    · exact (hv.2.2 q hq).congr ((hC q h).comp_tendsto h2).symm
    · exact (areaPDecayAt_const (0 : E) _).congr ((hN q h).comp_tendsto h2).symm

end NodalSurface

/-! ## The area -/

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The area of a map with punctures vanishes on every component**: for every symplectic form
`ω` on `E` and every continuous `u : S → E` which is `C¹` off a finite set `P` and of power decay
at the points of `P` (in the chart at each of them), `∫_C u*ω = 0` on every component `C`. -/
theorem NodalSurface.area_eq_zero_of_punct {m : ℕ} (X : NodalSurface m) (om : SymplecticForm F F)
    {P : Finset X.S} {u : X.S → F} (hu : X.AreaPAdm P u) (x : X.S) : X.area om u x = 0 := by
  classical
  haveI : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  set C := connectedComponent x with hC
  have hCo : IsOpen C := isOpen_connectedComponent
  have hCc : IsClosed C := isClosed_connectedComponent
  set uC : X.S → F := C.indicator u with huCdef
  have huC_C : ∀ y ∈ C, uC =ᶠ[𝓝 y] u := fun y hy => by
    filter_upwards [hCo.mem_nhds hy] with z hz
    simp [huCdef, indicator_of_mem hz]
  have huC_N : ∀ y ∉ C, uC =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    filter_upwards [hCc.isOpen_compl.mem_nhds hy] with z hz
    simp [huCdef, indicator_of_notMem hz]
  have key := NodalSurface.surfaceIntegral_hpull_eq_zero_of_punct om.areaPrim
    (hu.indicator hCo hCc)
  unfold NodalSurface.area
  convert key using 2
  funext y
  by_cases hy : y ∈ C
  · rw [indicator_of_mem hy]
    simp only [NodalSurface.areaHPull, NodalSurface.areaMD]
    rw [(huC_C y hy).mfderiv_eq, indicator_of_mem hy]
    rfl
  · rw [indicator_of_notMem hy]
    simp only [NodalSurface.areaHPull, NodalSurface.areaMD]
    rw [(huC_N y hy).mfderiv_eq, mfderiv_const]
    ext a b
    change (0 : ℝ) = om.areaPrim.om (uC y) ((0 : E2 →L[ℝ] F) a) ((0 : E2 →L[ℝ] F) b)
    simp

/-- A stable map into `(E, ω)` whose map is of class `AreaPAdm` has no unstable component. -/
theorem StableMap.not_isUnstableComponent_of_punct {om : SymplecticForm F F} {m k : ℕ} {δ : ℝ}
    (α : StableMap om m k δ) {P : Finset α.dom.S} (hu : α.dom.AreaPAdm P α.u) (x : α.dom.S) :
    ¬ α.dom.IsUnstableComponent x := fun h => by
  have := α.stable x h
  rw [α.dom.area_eq_zero_of_punct om hu] at this
  exact lt_irrefl _ this

end GWMemoir
