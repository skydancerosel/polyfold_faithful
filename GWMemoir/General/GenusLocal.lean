import GWMemoir.General.GenusForms

/-!
# The Poincaré lemmas in small discs of a closed surface

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §1.1 and §2.1; used for the first and second cohomology of the closed surfaces, on which
the genus and the arithmetic genus depend.

* `chartExt x g`: a function on the plane, read in the chart at `x` and extended by `0`.
* `SuppIn D σ`: the `2`-form `σ` vanishes off a closed subset of `D`.
* **`exists_local_exact`**: every point has small open neighbourhoods `D` such that a `2`-form with
  support in `D` and integral `0` is `dλ` for a `1`-form `λ` which vanishes off `D`; and there are
  forms with support in `D` whose integral is not zero.
* `exists_local_potential`, **`exists_smoothCocycle`**: a closed `1`-form is given by smooth local
  primitives.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. Functions in a chart, extended by zero -/

open Classical in
/-- `g ∘ φ_x`, extended by `0`. -/
def chartExt (x : X.S) (g : E2 → ℝ) (z : X.S) : ℝ :=
  if z ∈ (extChartAt 𝓘(ℝ, E2) x).source then g (extChartAt 𝓘(ℝ, E2) x z) else 0

lemma chartExt_of_mem {x z : X.S} (g : E2 → ℝ) (hz : z ∈ (extChartAt 𝓘(ℝ, E2) x).source) :
    chartExt x g z = g (extChartAt 𝓘(ℝ, E2) x z) := if_pos hz

lemma isClosed_areaPt_image {x : X.S} {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt 𝓘(ℝ, E2) x).target) : IsClosed (X.areaPt x '' K) :=
  (hK.image_of_continuousOn fun y hy =>
    (NodalSurface.continuousAt_areaPt (X := X) (hKt hy)).continuousWithinAt).isClosed

lemma chartExt_eq_zero {x z : X.S} {g : E2 → ℝ} {K : Set E2} (h0 : ∀ y ∉ K, g y = 0)
    (hz : z ∉ X.areaPt x '' K) : chartExt x g z = 0 := by
  by_cases h : z ∈ (extChartAt 𝓘(ℝ, E2) x).source
  · rw [chartExt_of_mem g h]
    exact h0 _ fun h1 => hz ⟨_, h1, NodalSurface.areaPt_extChartAt h⟩
  · exact if_neg h

lemma contMDiff_chartExt {x : X.S} {g : E2 → ℝ} (hg : ContDiff ℝ ∞ g) {K : Set E2}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt 𝓘(ℝ, E2) x).target) (h0 : ∀ y ∉ K, g y = 0) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (chartExt x g) := by
  intro z
  by_cases hz : z ∈ (extChartAt 𝓘(ℝ, E2) x).source
  · have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun z => g (extChartAt 𝓘(ℝ, E2) x z)) z :=
      hg.contMDiff.contMDiffAt.comp z (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hz))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) x).mem_nhds hz] with w hw
      using chartExt_of_mem g hw
  · have h1 : z ∉ X.areaPt x '' K := by
      rintro ⟨y, hy, rfl⟩
      exact hz (NodalSurface.areaPt_mem (hKt hy))
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_areaPt_image hK hKt).isOpen_compl.mem_nhds h1] with w hw
      using chartExt_eq_zero h0 hw

/-- The differential in the chart. -/
lemma differential_chartExt {x : X.S} {g : E2 → ℝ}
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (chartExt (X := X) x g)) {y : E2}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x).target) (w : E2) :
    differential (chartExt x g) (X.areaPt x y) (X.areaT x y w) = fderiv ℝ g y w := by
  have h1 := NodalSurface.fderiv_comp_areaPt hy ((hg (X.areaPt x y)).mdifferentiableAt (by simp)) w
  refine h1.trans ?_
  have h2 : chartExt x g ∘ X.areaPt x =ᶠ[𝓝 y] g := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) x).mem_nhds hy] with y' hy'
    rw [comp_apply, chartExt_of_mem g (NodalSurface.areaPt_mem hy'),
      NodalSurface.extChartAt_areaPt hy']
  rw [h2.fderiv_eq]

/-! ## 2. Antisymmetric forms on the plane -/

/-- Two antisymmetric forms which agree on the frame of a chart are equal. -/
lemma form_ext {A B : E2 →L[ℝ] E2 →L[ℝ] ℝ} (hA : ∀ v w, A v w = -A w v) (hB : ∀ v w, B v w = -B w v)
    {x : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x).target)
    (h : A (X.areaT x y (areaE 0)) (X.areaT x y (areaE 1)) =
      B (X.areaT x y (areaE 0)) (X.areaT x y (areaE 1))) : A = B := by
  have h0 : ∀ v, A v v = 0 := fun v => by linarith [hA v v]
  have h0' : ∀ v, B v v = 0 := fun v => by linarith [hB v v]
  have hs : ∀ v : E2, ∃ a b : ℝ, v = a • X.areaT x y (areaE 0) + b • X.areaT x y (areaE 1) :=
    fun v => by
      have h1 := (p1na_areaT_inv X hy v).1
      set w := tangentCoordChange 𝓘(ℝ, E2) (X.areaPt x y) x (X.areaPt x y) v
      refine ⟨w 0, w 1, ?_⟩
      rw [← h1]
      conv_lhs => rw [area_decomp w]
      rw [map_add, map_smul, map_smul]
  ext v w
  obtain ⟨a, b, rfl⟩ := hs v
  obtain ⟨a', b', rfl⟩ := hs w
  have e1 := hA (X.areaT x y (areaE 1)) (X.areaT x y (areaE 0))
  have e2 := hB (X.areaT x y (areaE 1)) (X.areaT x y (areaE 0))
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, h0, h0', e1, e2, h]

/-- Positivity of an antisymmetric form on the complex lines follows from one vector. -/
lemma form_nonneg_of_one {A : E2 →L[ℝ] E2 →L[ℝ] ℝ} (hA : ∀ v w, A v w = -A w v)
    {J : E2 →L[ℝ] E2} (hJ : ∀ v, J (J v) = -v) {u : E2} (hu : u ≠ 0) (v : E2) :
    ∃ c : ℝ, 0 ≤ c ∧ (v ≠ 0 → 0 < c) ∧ A v (J v) = c * A u (J u) := by
  have h0 : ∀ v, A v v = 0 := fun v => by linarith [hA v v]
  have hli : LinearIndependent ℝ ![u, J u] := by
    refine (LinearIndependent.pair_iff' hu).2 fun a ha => ?_
    have h1 : J (a • u) = -u := by rw [ha, hJ]
    rw [map_smul, ← ha, smul_smul] at h1
    have h2 : (a * a + 1) • u = 0 := by rw [add_smul, h1, one_smul, neg_add_cancel]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · nlinarith [mul_self_nonneg a]
    · exact hu h3
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb : ⇑b = ![u, J u] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  have hv : v = b.repr v 0 • u + b.repr v 1 • J u := by
    conv_lhs => rw [← b.sum_repr v]
    rw [Fin.sum_univ_two, hb]; rfl
  set p := b.repr v 0
  set q := b.repr v 1
  refine ⟨p ^ 2 + q ^ 2, by positivity, fun hv0 => ?_, ?_⟩
  · by_contra h
    have hp : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have hq : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    exact hv0 (by rw [hv, hp, hq, zero_smul, zero_smul, add_zero])
  · rw [hv]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hJ, map_neg, h0]
    rw [hA (J u) u]; ring

lemma areaJ_one_ne_zero {i : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target) :
    X.areaJ i y (areaE 0) 1 ≠ 0 := fun h3 => by
  have h4 := NodalSurface.areaJ_sq (X := X) hy (areaE 0)
  have h5 : X.areaJ i y (areaE 0) = X.areaJ i y (areaE 0) 0 • areaE 0 := by
    conv_lhs => rw [area_decomp (X.areaJ i y (areaE 0)), h3, zero_smul, add_zero]
  rw [h5, map_smul, h5, smul_smul] at h4
  have h6 := congrArg (fun w : E2 => w 0) h4
  simp [areaE] at h6
  nlinarith [mul_self_nonneg (X.areaJ i y (areaE 0) 0)]

/-! ## 3. The Poincaré lemma for `2`-forms with support in a small disc -/

/-- The `2`-form `σ` vanishes off a closed subset of `D`. -/
def SuppIn (D : Set X.S) (σ : closedTwoForms E2 X.S) : Prop :=
  ∃ K : Set X.S, IsClosed K ∧ K ⊆ D ∧ ∀ z ∉ K, σ.1 z = 0

lemma SuppIn.mono {D D' : Set X.S} {σ : closedTwoForms E2 X.S} (h : SuppIn D σ) (hD : D ⊆ D') :
    SuppIn D' σ := by
  obtain ⟨K, h1, h2, h3⟩ := h
  exact ⟨K, h1, h2.trans hD, h3⟩

lemma abs_coord_le (v : E2) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  have := EuclideanSpace.norm_eq v
  rw [this, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h1 := Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  simpa using h1

/-- **The Poincaré lemma for `2`-forms in small discs.**  Every point has arbitrarily small open
neighbourhoods `D` such that a `2`-form with support in `D` and integral `0` is `dλ` with a `1`-form
`λ` vanishing off `D`; and the integral is not zero for some forms with support in `D`. -/
theorem exists_local_exact (x : X.S) {O : Set X.S} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ D : Set X.S, IsOpen D ∧ x ∈ D ∧ D ⊆ O ∧
      (∃ τ : closedTwoForms E2 X.S, SuppIn D τ ∧ integral₂ τ ≠ 0) ∧
      ∀ σ : closedTwoForms E2 X.S, SuppIn D σ → integral₂ σ = 0 →
        ∃ lam, IsPrimitive lam σ.1 ∧ ∀ z ∉ D, lam z = 0 := by
  set c := extChartAt 𝓘(ℝ, E2) x x with hc
  have hsrc := isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) x
  have htgt := isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) x
  have hxs : x ∈ (extChartAt 𝓘(ℝ, E2) x).source := mem_extChartAt_source x
  have hct : c ∈ (extChartAt 𝓘(ℝ, E2) x).target := (extChartAt 𝓘(ℝ, E2) x).map_source hxs
  have hpre : (extChartAt 𝓘(ℝ, E2) x).target ∩ X.areaPt x ⁻¹' O ∈ 𝓝 c :=
    inter_mem (htgt.mem_nhds hct)
      ((NodalSurface.continuousAt_areaPt (X := X) hct).preimage_mem_nhds (hO.mem_nhds (by
        rw [NodalSurface.areaPt_extChartAt hxs]; exact hxO)))
  obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.1 hpre
  have hRt : ball c R ⊆ (extChartAt 𝓘(ℝ, E2) x).target := fun y hy => (hRs hy).1
  obtain ⟨χ, hχ, hχ1, K, hKc, hK, hχ0⟩ := exists_bump_ball c (R₁ := R / 2) (R := R)
    (by linarith) (by linarith)
  have hKc' : IsCompact K := (isCompact_closedBall c R).of_isClosed_subset hK
    (hKc.trans ball_subset_closedBall)
  set r := R / 8 with hr
  have hr0 : 0 < r := by positivity
  have hbox : closedPlaneBox c r ⊆ ball c (R / 2) := closedPlaneBox_subset_ball c (by linarith)
  have hboxt : closedPlaneBox c r ⊆ (extChartAt 𝓘(ℝ, E2) x).target :=
    hbox.trans ((ball_subset_ball (by linarith)).trans hRt)
  have hboxc : IsCompact (closedPlaneBox c r) := (isCompact_closedBall c (R / 2)).of_isClosed_subset
    (isClosed_closedPlaneBox c r) (hbox.trans ball_subset_closedBall)
  -- the coordinates, cut off
  let g : Fin 2 → E2 → ℝ := fun i y => χ y * y i
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i => hχ.mul (by fun_prop)
  have hgS : ∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (chartExt (X := X) x (g i)) := fun i =>
    contMDiff_chartExt (hg i) hKc' (hKc.trans hRt) fun y hy => by simp [g, hχ0 y hy]
  have hgd : ∀ i, ∀ y ∈ ball c (R / 2), ∀ w, fderiv ℝ (g i) y w = w i := fun i y hy w => by
    have h1 : g i =ᶠ[𝓝 y] fun y => (EuclideanSpace.proj i : E2 →L[ℝ] ℝ) y := by
      filter_upwards [hχ1 y (by rwa [mem_ball, dist_eq_norm] at hy)] with z hz
      simp [g, hz]
    rw [h1.fderiv_eq, ContinuousLinearMap.fderiv]; rfl
  let ν : closedTwoForms E2 X.S := wedgeForm (differential (chartExt x (g 0)))
    (differential (chartExt x (g 1))) (fun z => (primAt_differential (hgS 0 z)).smooth)
    fun z => (primAt_differential (hgS 1 z)).smooth
  have hball : ∀ y ∈ ball c (R / 2), y ∈ (extChartAt 𝓘(ℝ, E2) x).target := fun y hy =>
    hRt (ball_subset_ball (by linarith) hy)
  have hν : ∀ y ∈ ball c (R / 2), ν.1 (X.areaPt x y) (X.areaT x y (areaE 0)) (X.areaT x y (areaE 1))
      = 1 := fun y hy => by
    change wedge _ _ _ _ = _
    rw [wedge_apply, differential_chartExt (hgS 0) (hball y hy),
      differential_chartExt (hgS 0) (hball y hy), differential_chartExt (hgS 1) (hball y hy),
      differential_chartExt (hgS 1) (hball y hy), hgd 0 y hy, hgd 0 y hy, hgd 1 y hy, hgd 1 y hy]
    simp [areaE]
  -- functions with support in the box
  have hext : ∀ {s : E2 → ℝ}, ContDiff ℝ ∞ s → (∀ y ∉ planeBox c r, s y = 0) →
      ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (chartExt (X := X) x s) := fun hs h0 =>
    contMDiff_chartExt hs hboxc hboxt fun y hy => h0 y fun h => hy (planeBox_subset_closed c r h)
  set D : Set X.S := (extChartAt 𝓘(ℝ, E2) x).source ∩ extChartAt 𝓘(ℝ, E2) x ⁻¹' planeBox c r with hD
  have hDo : IsOpen D := (continuousOn_extChartAt x).isOpen_inter_preimage hsrc (isOpen_planeBox c r)
  have hnot : ∀ {s : E2 → ℝ}, (∀ y ∉ planeBox c r, s y = 0) → ∀ z ∉ D, chartExt x s z = 0 :=
    fun {s} h0 z hz => chartExt_eq_zero h0 (by
      rintro ⟨y, hy, rfl⟩
      have hyt := hboxt (planeBox_subset_closed c r hy)
      refine hz ⟨NodalSurface.areaPt_mem hyt, ?_⟩
      rw [mem_preimage, NodalSurface.extChartAt_areaPt hyt]; exact hy)
  -- the forms `s dx ∧ dy`
  let F : ∀ (s : E2 → ℝ) (_ : ContDiff ℝ ∞ s) (_ : ∀ y ∉ planeBox c r, s y = 0),
    closedTwoForms E2 X.S := fun s hs h0 => mulForm (chartExt x s) (hext hs h0) ν
  -- the exactness for `∫ s = 0`
  have hexact : ∀ (s : E2 → ℝ) (hs : ContDiff ℝ ∞ s) (h0 : ∀ y ∉ planeBox c r, s y = 0),
      ∫ y, s y = 0 → ∃ lam, IsPrimitive lam (F s hs h0).1 ∧ ∀ z ∉ D, lam z = 0 := by
    intro s hs h0 hI
    obtain ⟨L, hL, hL0, hLs⟩ := exists_compact_primitive hs c hr0 h0 hI
    have hP : ∀ i, ContDiff ℝ ∞ fun y => L y (areaE i) := fun i => hL.clm_apply contDiff_const
    have hP0 : ∀ i, ∀ y ∉ planeBox c r, L y (areaE i) = 0 := fun i y hy => by rw [hL0 y hy]; rfl
    have hPd : ∀ i y w, fderiv ℝ (fun y => L y (areaE i)) y w = fderiv ℝ L y w (areaE i) :=
      fun i y w => by
        have h1 := ((hL.differentiable (by simp)) y).hasFDerivAt
        have h2 := ((ContinuousLinearMap.apply ℝ ℝ (areaE i)).hasFDerivAt.comp y h1).fderiv
        exact congrArg (fun T : E2 →L[ℝ] ℝ => T w) h2
    let P : Fin 2 → X.S → ℝ := fun i => chartExt x fun y => L y (areaE i)
    have hPS : ∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (P i) := fun i => hext (hP i) (hP0 i)
    refine ⟨fun z => P 1 z • differential (chartExt x (g 1)) z +
      P 0 z • differential (chartExt x (g 0)) z, isPrimitive_iff.2 fun z => ?_, fun z hz => ?_⟩
    · refine (((primAt_differential (hgS 1 z)).smul_fun (hPS 1 z)).add
        ((primAt_differential (hgS 0 z)).smul_fun (hPS 0 z))).congr (EventuallyEq.refl _ _) ?_
      simp only [smul_zero, add_zero]
      by_cases hz : z ∈ X.areaPt x '' ball c (R / 2)
      · obtain ⟨y, hy, rfl⟩ := hz
        refine form_ext (x := x) (y := y) (closedTwoForms.antisymm _ _) (fun v w => ?_) (hball y hy) ?_
        · simp only [_root_.add_apply, wedge_apply]; ring
        · change chartExt x s (X.areaPt x y) • ν.1 (X.areaPt x y) _ _ = _
          rw [hν y hy, chartExt_of_mem s (NodalSurface.areaPt_mem (hball y hy)),
            NodalSurface.extChartAt_areaPt (hball y hy)]
          simp only [_root_.add_apply, wedge_apply, P]
          rw [differential_chartExt (hPS 0) (hball y hy), differential_chartExt (hPS 0) (hball y hy),
            differential_chartExt (hPS 1) (hball y hy), differential_chartExt (hPS 1) (hball y hy),
            differential_chartExt (hgS 0) (hball y hy), differential_chartExt (hgS 0) (hball y hy),
            differential_chartExt (hgS 1) (hball y hy), differential_chartExt (hgS 1) (hball y hy),
            hgd 0 y hy, hgd 0 y hy, hgd 1 y hy, hgd 1 y hy, hPd, hPd, hPd, hPd, ← hLs y]
          simp [areaE]; ring
      · have hz' : z ∉ X.areaPt x '' closedPlaneBox c r := fun h => hz (image_mono hbox h)
        have hP' : ∀ i, differential (P i) z = 0 := fun i => by
          have h1 : P i =ᶠ[𝓝 z] fun _ => 0 := by
            filter_upwards [(isClosed_areaPt_image hboxc hboxt).isOpen_compl.mem_nhds hz'] with w hw
            exact chartExt_eq_zero (fun y hy => hP0 i y fun h => hy (planeBox_subset_closed c r h)) hw
          exact (differential_congr h1).trans mfderiv_const
        have hs' : chartExt x s z = 0 :=
          chartExt_eq_zero (fun y hy => h0 y fun h => hy (planeBox_subset_closed c r h)) hz'
        change chartExt x s z • ν.1 z = _
        rw [hs', zero_smul, hP', hP']
        ext v w; simp
    · change P 1 z • _ + P 0 z • _ = _
      have h1 : P 1 z = 0 := hnot (hP0 1) z hz
      have h2 : P 0 z = 0 := hnot (hP0 0) z hz
      rw [h1, h2, zero_smul, zero_smul, add_zero]
  -- a positive form
  let b : ContDiffBump c := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hbB : closedBall c (r / 2) ⊆ planeBox c r := fun y hy => by
    rw [mem_closedBall, dist_eq_norm] at hy
    exact ⟨((abs_coord_le (y - c) 0).trans hy).trans_lt (by linarith),
      ((abs_coord_le (y - c) 1).trans hy).trans_lt (by linarith)⟩
  have hb0 : ∀ y ∉ closedBall c (r / 2), b y = 0 := fun y hy => by
    refine b.zero_of_le_dist ?_
    rw [mem_closedBall] at hy; exact (not_le.1 hy).le
  let k : E2 → ℝ := fun y => X.areaJ x y (areaE 0) 1
  have hk : ContDiffOn ℝ ∞ k (extChartAt 𝓘(ℝ, E2) x).target :=
    (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      ((p1so_contDiffOn_areaJ X x).clm_apply contDiffOn_const)
  have hBt : closedBall c (r / 2) ⊆ (extChartAt 𝓘(ℝ, E2) x).target :=
    (hbB.trans (planeBox_subset_closed c r)).trans hboxt
  let s₀ : E2 → ℝ := fun y => b y * k y
  have hs₀ : ContDiff ℝ ∞ s₀ := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ closedBall c (r / 2)
    · exact b.contDiff.contDiffAt.mul (hk.contDiffAt (htgt.mem_nhds (hBt hy)))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      simp [s₀, hb0 z hz]
  have hs₀0 : ∀ y ∉ planeBox c r, s₀ y = 0 := fun y hy => by
    simp [s₀, hb0 y fun h => hy (hbB h)]
  let τ := F s₀ hs₀ hs₀0
  have hτK : SuppIn D τ := by
    refine ⟨X.areaPt x '' closedBall c (r / 2), isClosed_areaPt_image (isCompact_closedBall _ _) hBt,
      ?_, fun z hz => ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨NodalSurface.areaPt_mem (hBt hy), ?_⟩
      rw [mem_preimage, NodalSurface.extChartAt_areaPt (hBt hy)]; exact hbB hy
    · change chartExt x s₀ z • ν.1 z = 0
      rw [chartExt_eq_zero (K := closedBall c (r / 2)) (fun y hy => by simp [s₀, hb0 y hy]) hz,
        zero_smul]
  have hτ : 0 < integral₂ τ := by
    have h1 : ∀ y ∈ closedBall c (r / 2), τ.1 (X.areaPt x y) (X.areaT x y (areaE 0))
        (X.j.J (X.areaPt x y) (X.areaT x y (areaE 0))) = b y * k y ^ 2 := fun y hy => by
      rw [p1na_J_frame X (hBt hy), map_add, map_smul, map_smul, closedTwoForms.self_eq_zero,
        smul_zero, zero_add, smul_eq_mul]
      change k y * (chartExt x s₀ (X.areaPt x y) • ν.1 (X.areaPt x y) _ _) = _
      rw [hν y (hbox (planeBox_subset_closed c r (hbB hy))),
        chartExt_of_mem s₀ (NodalSurface.areaPt_mem (hBt hy)), NodalSurface.extChartAt_areaPt (hBt hy)]
      simp only [s₀, smul_eq_mul]; ring
    refine integral₂_pos τ (fun z v => ?_) (z₀ := X.areaPt x c) fun v hv => ?_
    · by_cases hz : z ∈ X.areaPt x '' closedBall c (r / 2)
      · obtain ⟨y, hy, rfl⟩ := hz
        obtain ⟨a, ha, -, h2⟩ := form_nonneg_of_one (closedTwoForms.antisymm τ (X.areaPt x y))
          (NodalSurface.J_sq (X := X) (X.areaPt x y)) (p1na_areaT_ne X (hBt hy)) v
        rw [h2, h1 y hy]
        exact mul_nonneg ha (mul_nonneg b.nonneg (sq_nonneg _))
      · have h2 : τ.1 z = 0 := by
          change chartExt x s₀ z • ν.1 z = 0
          rw [chartExt_eq_zero (K := closedBall c (r / 2)) (fun y hy => by simp [s₀, hb0 y hy]) hz,
            zero_smul]
        rw [h2]; exact le_rfl
    · have hcB : c ∈ closedBall c (r / 2) := mem_closedBall_self (by linarith)
      obtain ⟨a, -, ha, h2⟩ := form_nonneg_of_one (closedTwoForms.antisymm τ (X.areaPt x c))
        (NodalSurface.J_sq (X := X) (X.areaPt x c)) (p1na_areaT_ne X (hBt hcB)) v
      rw [h2, h1 c hcB]
      have h3 : b c = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by simp [b]; linarith))
      have h4 : k c ≠ 0 := areaJ_one_ne_zero hct
      rw [h3]
      have := ha hv
      positivity
  have hs₀I : ∫ y, s₀ y ≠ 0 := fun h => by
    obtain ⟨lam, h1, -⟩ := hexact s₀ hs₀ hs₀0 h
    exact hτ.ne' (integral₂_eq_zero h1)
  have hint : ∀ {s : E2 → ℝ}, ContDiff ℝ ∞ s → (∀ y ∉ planeBox c r, s y = 0) → Integrable s :=
    fun hs h0 => hs.continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro hboxc
      fun y hy => h0 y fun h => hy (planeBox_subset_closed c r h))
  refine ⟨D, hDo, ⟨hxs, center_mem_planeBox c hr0⟩, fun z hz => ?_, ⟨τ, hτK, hτ.ne'⟩, ?_⟩
  · have h1 := (hRs (ball_subset_ball (by linarith) (hbox (planeBox_subset_closed c r hz.2)))).2
    rwa [mem_preimage, NodalSurface.areaPt_extChartAt hz.1] at h1
  · intro σ ⟨K', hK', hK'D, hσ0⟩ hI
    classical
    let s : E2 → ℝ := fun y => if y ∈ (extChartAt 𝓘(ℝ, E2) x).target then
      inChart σ.1 x y (areaE 0) (areaE 1) else 0
    have hK2 : IsCompact (extChartAt 𝓘(ℝ, E2) x '' K') := hK'.isCompact.image_of_continuousOn
      ((continuousOn_extChartAt x).mono (hK'D.trans inter_subset_left))
    have hs0' : ∀ y ∉ extChartAt 𝓘(ℝ, E2) x '' K', s y = 0 := fun y hy => by
      by_cases hyt : y ∈ (extChartAt 𝓘(ℝ, E2) x).target
      · simp only [s, if_pos hyt]
        have h1 : σ.1 (X.areaPt x y) = 0 := hσ0 _ fun h =>
          hy ⟨_, h, NodalSurface.extChartAt_areaPt hyt⟩
        change σ.1 (X.areaPt x y) _ _ = 0
        rw [h1]; rfl
      · exact if_neg hyt
    have hs0 : ∀ y ∉ planeBox c r, s y = 0 := fun y hy => hs0' y (by
      rintro ⟨z, hz, rfl⟩; exact hy (hK'D hz).2)
    have hs : ContDiff ℝ ∞ s := contDiff_iff_contDiffAt.2 fun y => by
      by_cases hyt : y ∈ (extChartAt 𝓘(ℝ, E2) x).target
      · refine ((((closedTwoForms.smooth σ x).contDiffAt (htgt.mem_nhds hyt)).clm_apply
          contDiffAt_const).clm_apply contDiffAt_const).congr_of_eventuallyEq
            (f := fun y => inChart σ.1 x y (areaE 0) (areaE 1)) ?_
        filter_upwards [htgt.mem_nhds hyt] with z hz using if_pos hz
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        have h1 : y ∉ extChartAt 𝓘(ℝ, E2) x '' K' := by
          rintro ⟨z, hz, rfl⟩
          exact hyt ((extChartAt 𝓘(ℝ, E2) x).map_source (hK'D hz).1)
        filter_upwards [hK2.isClosed.isOpen_compl.mem_nhds h1] with z hz using hs0' z hz
    have hσF : σ = F s hs hs0 := by
      refine Subtype.ext (funext fun z => ?_)
      change σ.1 z = chartExt x s z • ν.1 z
      by_cases hz : z ∈ D
      · have hyt := (extChartAt 𝓘(ℝ, E2) x).map_source hz.1
        set y := extChartAt 𝓘(ℝ, E2) x z with hy
        have e : X.areaPt x y = z := NodalSurface.areaPt_extChartAt hz.1
        have hyb := hbox (planeBox_subset_closed c r hz.2)
        have e3 : chartExt x s z = s y := chartExt_of_mem s hz.1
        rw [e3, ← e]
        refine form_ext (x := x) (y := y) (closedTwoForms.antisymm _ _) (fun v w => ?_) hyt ?_
        · simp only [_root_.smul_apply, smul_eq_mul, closedTwoForms.antisymm ν _ v w]; ring
        · change _ = s y • ν.1 (X.areaPt x y) _ _
          rw [hν y hyb]
          simp only [s, if_pos hyt, smul_eq_mul, mul_one]
          rfl
      · rw [hnot hs0 z hz, zero_smul, hσ0 z fun h => hz (hK'D h)]
    set a : ℝ := (∫ y, s y) / ∫ y, s₀ y with ha
    have h1 : ContDiff ℝ ∞ fun y => s y - a * s₀ y := hs.sub (contDiff_const.mul hs₀)
    have h2 : ∀ y ∉ planeBox c r, s y - a * s₀ y = 0 := fun y hy => by
      rw [hs0 y hy, hs₀0 y hy]; ring
    obtain ⟨lam, h3, h4⟩ := hexact _ h1 h2 (by
      rw [integral_sub (hint hs hs0) ((hint hs₀ hs₀0).const_mul a), integral_const_mul, ha,
        div_mul_cancel₀ _ hs₀I, sub_self])
    have h5 : F _ h1 h2 = σ - a • τ := by
      rw [hσF]
      refine Subtype.ext (funext fun z => ?_)
      change chartExt x (fun y => s y - a * s₀ y) z • ν.1 z =
        chartExt x s z • ν.1 z - a • chartExt x s₀ z • ν.1 z
      rw [smul_smul, ← sub_smul]
      congr 1
      by_cases hz : z ∈ (extChartAt 𝓘(ℝ, E2) x).source
      · rw [chartExt_of_mem _ hz, chartExt_of_mem _ hz, chartExt_of_mem _ hz]
      · have h7 : ∀ g : E2 → ℝ, chartExt x g z = 0 := fun g => if_neg hz
        rw [h7, h7, h7]; ring
    have h6 : integral₂ (σ - a • τ) = 0 := by rw [← h5]; exact integral₂_eq_zero h3
    rw [map_sub, map_smul, hI, zero_sub, neg_eq_zero, smul_eq_mul] at h6
    have h7 : a = 0 := (mul_eq_zero.1 h6).resolve_right hτ.ne'
    rw [h5, h7, zero_smul, sub_zero] at h3
    exact ⟨lam, h3, h4⟩

/-! ## 4. Local primitives of closed `1`-forms -/

/-- A function with zero differential is locally constant. -/
lemma eventually_const_of_differential {f : X.S → ℝ} {p : X.S}
    (h : ∀ᶠ z in 𝓝 p, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) f z ∧ differential f z = 0) :
    ∀ᶠ z in 𝓝 p, f z = f p := by
  have hps := mem_extChartAt_source (I := 𝓘(ℝ, E2)) p
  have hct := (extChartAt 𝓘(ℝ, E2) p).map_source hps
  have h1 := (tendsto_areaPt_of_mem hps).eventually h
  obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.1
    (inter_mem ((isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) p).mem_nhds hct) h1)
  have hd : ∀ y ∈ ball (extChartAt 𝓘(ℝ, E2) p p) R, HasFDerivAt (f ∘ X.areaPt p) (0 : E2 →L[ℝ] ℝ) y :=
    fun y hy => by
      have h2 := NodalSurface.hasFDerivAt_comp_areaPt (hRs hy).1 (hRs hy).2.1
      have h3 : X.areaMD f (X.areaPt p y) = 0 := (hRs hy).2.2
      rwa [h3, ContinuousLinearMap.zero_comp] at h2
  have h3 := (continuousAt_extChartAt (I := 𝓘(ℝ, E2)) p).preimage_mem_nhds (ball_mem_nhds _ hR)
  filter_upwards [h3, (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) p).mem_nhds hps] with z hz hzs
  have h4 := isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_ball _ R).isPreconnected
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hd y hy).fderiv)
    hz (mem_ball_self hR)
  rwa [comp_apply, comp_apply, NodalSurface.areaPt_extChartAt hzs,
    NodalSurface.areaPt_extChartAt hps] at h4

/-- **The Poincaré lemma for `1`-forms**: a form which is closed near `p` has a primitive near `p`. -/
theorem exists_local_potential {lam : X.S → E2 →L[ℝ] ℝ} {p : X.S}
    (h : ∀ᶠ z in 𝓝 p, PrimAt lam (fun _ => 0) z) :
    ∃ g : X.S → ℝ, ∀ᶠ z in 𝓝 p, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ g z ∧ differential g z = lam z := by
  have hps := mem_extChartAt_source (I := 𝓘(ℝ, E2)) p
  have hct := (extChartAt 𝓘(ℝ, E2) p).map_source hps
  obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.1 (inter_mem
    ((isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) p).mem_nhds hct)
      ((tendsto_areaPt_of_mem hps).eventually h))
  set B := ball (extChartAt 𝓘(ℝ, E2) p p) R with hB
  have hsm : ∀ y ∈ B, ContDiffAt ℝ ∞ (formChart lam p) y := fun y hy => by
    have h1 := (hRs hy).2.smooth p (NodalSurface.areaPt_mem (hRs hy).1)
    rwa [NodalSurface.extChartAt_areaPt (hRs hy).1] at h1
  have hdiff : DifferentiableOn ℝ (formChart lam p) B := fun y hy =>
    ((hsm y hy).differentiableAt (by simp)).differentiableWithinAt
  obtain ⟨f, hf⟩ :=
    (convex_ball (extChartAt 𝓘(ℝ, E2) p p) R).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_ball hdiff fun y hy a b => by
      have h1 := (hRs hy).2.eq p (NodalSurface.areaPt_mem (hRs hy).1) a b
      rw [NodalSurface.extChartAt_areaPt (hRs hy).1] at h1
      have h2 : inChart (fun _ : X.S => (0 : E2 →L[ℝ] E2 →L[ℝ] ℝ)) p y a b = 0 := rfl
      rw [h2] at h1; linarith
  have hfs : ContDiffOn ℝ ∞ f B := by
    refine (contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).2
      ⟨fun y hy => (hf y hy).differentiableAt.differentiableWithinAt, ?_⟩
    exact ContDiffOn.congr (fun y hy => (hsm y hy).contDiffWithinAt) fun y hy => (hf y hy).fderiv
  refine ⟨fun z => f (extChartAt 𝓘(ℝ, E2) p z), ?_⟩
  have h3 := (continuousAt_extChartAt (I := 𝓘(ℝ, E2)) p).preimage_mem_nhds (ball_mem_nhds _ hR)
  filter_upwards [h3, (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) p).mem_nhds hps] with z hz hzs
  have hzt := (extChartAt 𝓘(ℝ, E2) p).map_source hzs
  have hc : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun z => f (extChartAt 𝓘(ℝ, E2) p z)) z :=
    (contMDiffAt_iff_contDiffAt.2 (hfs.contDiffAt (isOpen_ball.mem_nhds hz))).comp z
      (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hzs))
  refine ⟨hc, ?_⟩
  set y := extChartAt 𝓘(ℝ, E2) p z with hy
  have e : X.areaPt p y = z := NodalSurface.areaPt_extChartAt hzs
  have h5 := NodalSurface.hasFDerivAt_comp_areaPt (X := X) (x₀ := p) (y := y) hzt
    (by rw [e]; exact hc.mdifferentiableAt (by simp))
  have h6 : HasFDerivAt ((fun z => f (extChartAt 𝓘(ℝ, E2) p z)) ∘ X.areaPt p) (formChart lam p y) y := by
    refine (hf y hz).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) p).mem_nhds hzt] with w hw
    rw [comp_apply, NodalSurface.extChartAt_areaPt hw]
  have h7 := h5.unique h6
  ext v
  have h8 := congrArg (fun T : E2 →L[ℝ] ℝ =>
    T (tangentCoordChange 𝓘(ℝ, E2) (X.areaPt p y) p (X.areaPt p y) v)) h7
  have h9 : formChart lam p y = (lam (X.areaPt p y)).comp (X.areaT p y) := rfl
  rw [h9] at h8
  simp only [ContinuousLinearMap.comp_apply, (p1na_areaT_inv X hzt v).1] at h8
  rw [e] at h8
  exact h8

/-- **A closed `1`-form is given by smooth local primitives.** -/
theorem exists_smoothCocycle {lam : X.S → E2 →L[ℝ] ℝ} (h : ∀ z, PrimAt lam (fun _ => 0) z) :
    ∃ G : X.S → X.S → ℝ, SmoothCocycle G ∧ formOf G = lam := by
  choose G hG using fun p => exists_local_potential (p := p) (Eventually.of_forall h)
  refine ⟨G, ⟨fun p => ?_, fun p => (hG p).self_of_nhds.1⟩, funext fun p => (hG p).self_of_nhds.2⟩
  filter_upwards [eventually_eventually_nhds.2 (hG p)] with z hz
  refine eventually_const_of_differential (f := fun w => G p w - G z w) ?_
  filter_upwards [hz, hG z] with w h1 h2
  have h3 := h1.1.mdifferentiableAt (by simp)
  have h4 := h2.1.mdifferentiableAt (by simp)
  refine ⟨h3.sub h4, ?_⟩
  have h5 := (h3.hasMFDerivAt.sub h4.hasMFDerivAt).mfderiv
  refine h5.trans ?_
  have h6 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (G p) w : E2 →L[ℝ] ℝ) = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (G z) w :=
    h1.2.trans h2.2.symm
  exact sub_eq_zero.2 h6

end GWMemoir.General
