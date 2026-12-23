import GWMemoir.P1Jc1
import GWMemoir.P1NAreaCmp

/-!
# The integrals `∫_C u*(f ω)` for maps into `S²` are proportional

For a noded surface `S`, a map `u : S → S²` which is continuous, `C¹` off a finite set and of
power decay at its points (`P1jcAdm`), an open and closed `C ⊆ S` and a smooth function `f` on
`S²` let `p1jcT X C u f = ∫_C u*(f ω)`, `ω = omS2`.

* `p1jc_integrable`: the chart densities are integrable (`f = ∑ (f x_i) x_i` on `S²`, and `x_i ω`
  is the restriction of a constant form of `ℝ³`).
* `p1jc_T_prim`: `∫_C u*(g ω) = 0` if `g ω` is the restriction of an exact form (Stokes with
  punctures).
* `p1jc_T_mass`: `∫_C u*(f ω) = M(f) ∫_C u*(b ω)` with a reference function `b` and a factor
  `M(f)` which depends on `f` only.
* **`p1jc_T_compare`**: `∫_C u*(f ω) · ∫_D v*ω = ∫_D v*(f ω) · ∫_C u*ω`.
-/

set_option maxSynthPendingDepth 3

open Set Function MeasureTheory Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace GWMemoir

/-! ## 1. The pull-back of `f ω` -/

section Pull

variable {m : ℕ} {X : NodalSurface m}

/-- The differential of `u : S → S²` seen in `ℝ³`; both sides are `0` where `u` is not
differentiable. -/
lemma p1jc_areaMD_coe (u : X.S → S2) (y : X.S) :
    X.areaMD (fun z => (u z : E3)) y =
      (incD (u y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y) := by
  have hc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (u y) :=
    (contMDiff_coe_sphere (m := ∞) (n := 2) (u y)).mdifferentiableAt (by simp)
  by_cases hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y
  · exact mfderiv_comp (I' := 𝓘(ℝ, E2)) y hc hd
  · have hd' : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (fun z => (u z : E3)) y := by
      intro h
      apply hd
      have h1 : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr ((fun z => (u z : E3)) y) :=
        (contMDiffAt_retr (u y)).mdifferentiableAt (by simp)
      have h2 := h1.comp y h
      have e : retr ∘ (fun z => (u z : E3)) = u := funext fun z => retr_coe (u z)
      rwa [e] at h2
    rw [NodalSurface.areaMD, mfderiv_zero_of_not_mdifferentiableAt hd,
      mfderiv_zero_of_not_mdifferentiableAt hd']
    exact ((incD (u y)).comp_zero).symm

/-- `A` restricts to `g ω` on `S²`. -/
def P1jcRestr (A : AreaPrim E3) (g : S2 → ℝ) : Prop :=
  ∀ (q : S2) (v w : E2),
    A.om q (incD q v) (incD q w) = g q * inner ℝ (crossL (q : E3) (incD q v)) (incD q w)

/-- The field `1_C · f(u) · u*ω`. -/
def p1jcFld (X : NodalSurface m) (C : Set X.S) (u : X.S → S2) (f : S2 → ℝ) :
    X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  C.indicator fun y => f (u y) • p1naPull X omS2 u y

/-- `∫_C u*(f ω)`. -/
def p1jcT (X : NodalSurface m) (C : Set X.S) (u : X.S → S2) (f : S2 → ℝ) : ℝ :=
  X.surfaceIntegral (p1jcFld X C u f)

/-- The maps `u : S → S²` of the comparison: seen in `ℝ³`, continuous, `C¹` off a finite set and
of power decay at its points. -/
def P1jcAdm (X : NodalSurface m) (u : X.S → S2) : Prop :=
  ∃ P : Finset X.S, X.AreaPAdm P fun z => (u z : E3)

lemma p1jc_hpull {A : AreaPrim E3} {g : S2 → ℝ} (hA : P1jcRestr A g) {C : Set X.S}
    (hCo : IsOpen C) (hCc : IsClosed C) (u : X.S → S2) :
    X.areaHPull A (C.indicator fun z => (u z : E3)) = p1jcFld X C u g := by
  funext y
  by_cases hy : y ∈ C
  · have hev : (C.indicator fun z => (u z : E3)) =ᶠ[𝓝 y] fun z => (u z : E3) := by
      filter_upwards [hCo.mem_nhds hy] with z hz
      exact indicator_of_mem hz _
    rw [NodalSurface.areaHPull_congr A hev, p1jcFld, indicator_of_mem hy]
    ext a b
    change A.om (u y : E3) (X.areaMD (fun z => (u z : E3)) y a)
      (X.areaMD (fun z => (u z : E3)) y b) = _
    rw [p1jc_areaMD_coe]
    exact hA _ _ _
  · have hev : (C.indicator fun z => (u z : E3)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hCc.isOpen_compl.mem_nhds hy] with z hz
      exact indicator_of_notMem hz _
    rw [NodalSurface.areaHPull_congr A hev, p1jcFld, indicator_of_notMem hy]
    ext a b
    simp only [NodalSurface.areaHPull, NodalSurface.areaMD, mfderiv_const]
    change A.om _ ((0 : E2 →L[ℝ] E3) a) ((0 : E2 →L[ℝ] E3) b) = 0
    simp

/-- The linear primitives of `dx_{i+1} ∧ dx_{i+2}`, which restricts to `x_i ω`. -/
lemma p1jc_coord_prim (i : Fin 3) : ∃ A : AreaPrim E3, P1jcRestr A fun q => (q : E3) i := by
  let pr : Fin 3 → E3 →L[ℝ] ℝ := fun j => EuclideanSpace.proj j
  let L : Fin 3 → Fin 3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun j k => (pr j).smulRight (pr k)
  have hL : ∀ j k p a, L j k p a = p j * a k := fun j k p a => rfl
  let B : Fin 3 → Fin 3 → AreaPrim E3 := fun j k =>
    ⟨fun _ => L j k - (L j k).flip, L j k, fun _ => L j k, fun p => (L j k).hasFDerivAt,
      continuous_const, continuous_const, fun p a b => rfl⟩
  have hB : ∀ j k p a b, (B j k).om p a b = a j * b k - b j * a k := fun j k p a b => rfl
  have key := fun (q : S2) (v w : E2) => p1jc_cross_coord (p1jc_sphere_coord q)
    (p1jc_incD_coord q v) (p1jc_incD_coord q w)
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · refine ⟨B 1 2, fun q v w => ?_⟩
    rw [hB]; linear_combination (key q v w).1
  · refine ⟨B 2 0, fun q v w => ?_⟩
    rw [hB]; linear_combination (key q v w).2.1
  · refine ⟨B 0 1, fun q v w => ?_⟩
    rw [hB]; linear_combination (key q v w).2.2

/-- The chart densities of `ρ 1_C u*(f ω)` are integrable. -/
theorem p1jc_integrable {u : X.S → S2} (hu : P1jcAdm X u) {C : Set X.S} (hCo : IsOpen C)
    (hCc : IsClosed C) {f : S2 → ℝ} (hf : Continuous f) (i : X.S) {ρ : X.S → ℝ}
    (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hsupp : tsupport ρ ⊆ (extChartAt 𝓘(ℝ, E2) i).source) :
    IntegrableOn (X.areaDens i fun x => ρ x • p1jcFld X C u f x)
      (extChartAt 𝓘(ℝ, E2) i).target := by
  obtain ⟨P, hP⟩ := hu
  have huc : Continuous u := continuous_induced_rng.2 hP.1
  have h1 : ∀ j : Fin 3, IntegrableOn
      (X.areaDens i fun x => ρ x • p1jcFld X C u (fun q => (q : E3) j) x)
      (extChartAt 𝓘(ℝ, E2) i).target := fun j => by
    obtain ⟨A, hA⟩ := p1jc_coord_prim j
    have := (NodalSurface.areaP_stokes A P (hP.indicator hCo hCc)).1 i ρ hρ hsupp
    rwa [p1jc_hpull hA hCo hCc] at this
  have h2 : ∀ j : Fin 3, IntegrableOn (fun y => (f (u (X.areaPt i y)) * (u (X.areaPt i y) : E3) j) *
      X.areaDens i (fun x => ρ x • p1jcFld X C u (fun q => (q : E3) j) x) y)
      (extChartAt 𝓘(ℝ, E2) i).target := fun j => by
    have hg : Continuous fun q : S2 => f q * (q : E3) j :=
      hf.mul ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    refine (h1 j).bdd_mul (c := M) ?_ (ae_of_all _ fun y => hM _ (mem_univ _))
    exact ((hg.comp huc).comp_continuousOn (continuousOn_extChartAt_symm i)).aestronglyMeasurable
      (isOpen_extChartAt_target i).measurableSet
  have h3 := (h2 0).add ((h2 1).add (h2 2))
  refine h3.congr_fun (fun y _ => ?_) (isOpen_extChartAt_target i).measurableSet
  simp only [Pi.add_apply, NodalSurface.areaDens, p1jcFld]
  by_cases hy : X.areaPt i y ∈ C
  · simp only [indicator_of_mem hy, smul_apply, smul_eq_mul]
    have hs := p1jc_sphere_coord (u (X.areaPt i y))
    linear_combination (X.areaSgn i y * ρ (X.areaPt i y) * f (u (X.areaPt i y)) *
      p1naPull X omS2 u (X.areaPt i y) (X.areaT i y (areaE 0)) (X.areaT i y (areaE 1))) * hs
  · simp only [indicator_of_notMem hy, smul_zero]
    simp

/-- `∫_C u*(g ω) = 0` if `g ω` is the restriction of an exact form. -/
theorem p1jc_T_prim {u : X.S → S2} (hu : P1jcAdm X u) {C : Set X.S} (hCo : IsOpen C)
    (hCc : IsClosed C) {A : AreaPrim E3} {g : S2 → ℝ} (hA : P1jcRestr A g) :
    p1jcT X C u g = 0 := by
  obtain ⟨P, hP⟩ := hu
  have := (NodalSurface.areaP_stokes A P (hP.indicator hCo hCc)).2
  rwa [p1jc_hpull hA hCo hCc] at this

theorem p1jc_T_add {u : X.S → S2} (hu : P1jcAdm X u) {C : Set X.S} (hCo : IsOpen C)
    (hCc : IsClosed C) {f g : S2 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    p1jcT X C u (fun q => f q + g q) = p1jcT X C u f + p1jcT X C u g := by
  obtain ⟨ρ, s, hs, -, hI⟩ := p1na_surfaceIntegral_eq_sum (X := X)
  unfold p1jcT
  rw [hI, hI, hI, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← NodalSurface.chartIntegral_add i (p1jc_integrable hu hCo hCc hf i (ρ i).contMDiff (hs i))
    (p1jc_integrable hu hCo hCc hg i (ρ i).contMDiff (hs i))]
  congr 1
  funext y
  by_cases hy : y ∈ C
  · simp only [p1jcFld, indicator_of_mem hy, add_smul, smul_add]
  · simp [p1jcFld, indicator_of_notMem hy]

lemma p1jc_T_smul (C : Set X.S) (u : X.S → S2) (c : ℝ) (f : S2 → ℝ) :
    p1jcT X C u (fun q => c * f q) = c * p1jcT X C u f := by
  obtain ⟨ρ, s, -, -, hI⟩ := p1na_surfaceIntegral_eq_sum (X := X)
  unfold p1jcT
  rw [hI, hI, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [NodalSurface.chartIntegral_eq_areaDens, NodalSurface.chartIntegral_eq_areaDens,
    ← integral_const_mul]
  congr 1
  funext y
  by_cases hy : X.areaPt i y ∈ C
  · simp only [NodalSurface.areaDens, p1jcFld, indicator_of_mem hy, smul_apply, smul_eq_mul]
    ring
  · simp [NodalSurface.areaDens, p1jcFld, indicator_of_notMem hy]

end Pull

/-! ## 2. The comparison -/

section Compare

/-- A function of the height `q₂`. -/
lemma p1jc_height {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun q : S2 => g ((q : E3) 2) :=
  (hg.comp (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff).contMDiff.comp
    (contMDiff_coe_sphere (n := 2))

/-- A reference function, with support in the band `|q₂| ≤ 1/2`. -/
def p1jcBand (q : S2) : ℝ := (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) ((q : E3) 2)

lemma p1jc_band_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ p1jcBand :=
  p1jc_height (ContDiffBump.contDiff _)

lemma p1jc_band_off (s : ℝ) (hs : s ^ 2 = 1) : P1jcOff s p1jcBand := by
  refine ⟨1 / 2, by norm_num, fun q hq => ?_⟩
  refine ContDiffBump.zero_of_le_dist _ ?_
  rw [dist_zero_right, Real.norm_eq_abs]
  change (1 / 2 : ℝ) ≤ _
  have h1 : |s| = 1 := 
    (pow_eq_one_iff_of_nonneg (abs_nonneg s) two_ne_zero).1 (by rw [sq_abs, hs])
  calc (1 / 2 : ℝ) ≤ s * (q : E3) 2 := hq
    _ ≤ |s * (q : E3) 2| := le_abs_self _
    _ = |(q : E3) 2| := by rw [abs_mul, h1, one_mul]

lemma p1jc_band_mass (s : ℝ) (hs : s ^ 2 = 1) : 0 < ∫ z, p1jcDens s hs p1jcBand z := by
  have hc : Continuous (p1jcDens s hs p1jcBand) := (p1jc_dens_smooth s hs p1jc_band_smooth).continuous
  have h0 : ∀ z, 0 ≤ p1jcDens s hs p1jcBand z := fun z =>
    mul_nonneg (ContDiffBump.nonneg _) (sq_nonneg _)
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (p1jc_dens_compact s hs (p1jc_band_off s hs)) h0 (x := 1) ?_
  have h2 : (((holChart s hs).symm 1 : S2) : E3) 2 = 0 := by
    change stereoCInv s 1 2 = 0
    rw [(stereoCInv_apply s 1).2.2]; simp
  rw [p1jcDens, h2]
  have : p1jcBand ((holChart s hs).symm 1) = 1 := by
    unfold p1jcBand
    rw [h2]
    exact ContDiffBump.one_of_mem_closedBall _ (by simp)
  rw [this]; norm_num

/-- For `f` vanishing near a pole, `∫_C u*(f ω)` is `M(f)/M(b)` times `∫_C u*(b ω)`, `b` the
reference function. -/
lemma p1jc_T_off (s : ℝ) (hs : s ^ 2 = 1) {f : S2 → ℝ} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f)
    (h0 : P1jcOff s f) {m : ℕ} {X : NodalSurface m} {u : X.S → S2} (hu : P1jcAdm X u)
    {C : Set X.S} (hCo : IsOpen C) (hCc : IsClosed C) :
    p1jcT X C u f = (∫ z, p1jcDens s hs f z) / (∫ z, p1jcDens s hs p1jcBand z) *
      p1jcT X C u p1jcBand := by
  set c := (∫ z, p1jcDens s hs f z) / (∫ z, p1jcDens s hs p1jcBand z) with hc
  have hb := p1jc_band_smooth
  have hcb : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun q => -c * p1jcBand q := contMDiff_const.mul hb
  have hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun q => f q + -c * p1jcBand q := hf.add hcb
  have hg0 : P1jcOff s fun q => f q + -c * p1jcBand q := by
    obtain ⟨c1, h1, h1'⟩ := h0
    obtain ⟨c2, h2, h2'⟩ := p1jc_band_off s hs
    exact ⟨max c1 c2, max_lt h1 h2, fun q hq => by
      change f q + -c * p1jcBand q = 0
      rw [h1' q ((le_max_left _ _).trans hq), h2' q ((le_max_right _ _).trans hq)]; simp⟩
  have hi1 : Integrable (p1jcDens s hs f) :=
    (p1jc_dens_smooth s hs hf).continuous.integrable_of_hasCompactSupport (p1jc_dens_compact s hs h0)
  have hi2 : Integrable (p1jcDens s hs p1jcBand) :=
    (p1jc_dens_smooth s hs hb).continuous.integrable_of_hasCompactSupport
      (p1jc_dens_compact s hs (p1jc_band_off s hs))
  have hm : ∫ z, p1jcDens s hs (fun q => f q + -c * p1jcBand q) z = 0 := by
    have e : p1jcDens s hs (fun q => f q + -c * p1jcBand q) = fun z =>
        p1jcDens s hs f z + -c * p1jcDens s hs p1jcBand z := by
      funext z; simp only [p1jcDens]; ring
    rw [e, integral_add hi1 (hi2.const_mul _), integral_const_mul, hc]
    field_simp [(p1jc_band_mass s hs).ne']
    ring
  obtain ⟨A, hA⟩ := p1jc_prim s hs hg hg0 hm
  have h := p1jc_T_prim hu hCo hCc hA
  rw [p1jc_T_add hu hCo hCc hf.continuous hcb.continuous, p1jc_T_smul] at h
  linarith

/-- The cut-off in the height: `1` for `q₂ ≤ -1/2` and `0` for `q₂ ≥ 1/2`. -/
def p1jcCut (q : S2) : ℝ := Real.smoothTransition (1 / 2 - (q : E3) 2)

lemma p1jc_cut_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ p1jcCut :=
  p1jc_height (g := fun t => Real.smoothTransition (1 / 2 - t))
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- **The integrals `∫_C u*(f ω)` are proportional**: the factor `M(f)` does not depend on the
surface, the component and the map. -/
theorem p1jc_T_mass : ∃ M : (S2 → ℝ) → ℝ, ∀ f : S2 → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f →
    ∀ {m : ℕ} {X : NodalSurface m} {u : X.S → S2}, P1jcAdm X u → ∀ {C : Set X.S}, IsOpen C →
      IsClosed C → p1jcT X C u f = M f * p1jcT X C u p1jcBand := by
  refine ⟨fun f => (∫ z, p1jcDens 1 (by norm_num) (fun q => p1jcCut q * f q) z) /
      (∫ z, p1jcDens 1 (by norm_num) p1jcBand z) +
    (∫ z, p1jcDens (-1) (by norm_num) (fun q => (1 - p1jcCut q) * f q) z) /
      (∫ z, p1jcDens (-1) (by norm_num) p1jcBand z), fun f hf m X u hu C hCo hCc => ?_⟩
  have h1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun q => p1jcCut q * f q := p1jc_cut_smooth.mul hf
  have h2 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun q => (1 - p1jcCut q) * f q :=
    (contMDiff_const.sub p1jc_cut_smooth).mul hf
  have e : f = fun q => p1jcCut q * f q + (1 - p1jcCut q) * f q := by funext q; ring
  have o1 : P1jcOff 1 fun q => p1jcCut q * f q := ⟨1 / 2, by norm_num, fun q hq => by
    change p1jcCut q * f q = 0
    rw [p1jcCut, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]⟩
  have o2 : P1jcOff (-1) fun q => (1 - p1jcCut q) * f q := ⟨1 / 2, by norm_num, fun q hq => by
    change (1 - p1jcCut q) * f q = 0
    rw [p1jcCut, Real.smoothTransition.one_of_one_le (by linarith)]; ring⟩
  conv_lhs => rw [e]
  rw [p1jc_T_add hu hCo hCc h1.continuous h2.continuous, p1jc_T_off 1 (by norm_num) h1 o1 hu hCo hCc,
    p1jc_T_off (-1) (by norm_num) h2 o2 hu hCo hCc]
  ring

/-- **The comparison**: `∫_C u*(f ω) · ∫_D v*ω = ∫_D v*(f ω) · ∫_C u*ω`. -/
theorem p1jc_T_compare {f : S2 → ℝ} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f)
    {m m' : ℕ} {X : NodalSurface m} {Y : NodalSurface m'} {u : X.S → S2} {v : Y.S → S2}
    (hu : P1jcAdm X u) (hv : P1jcAdm Y v) {C : Set X.S} (hCo : IsOpen C) (hCc : IsClosed C)
    {D : Set Y.S} (hDo : IsOpen D) (hDc : IsClosed D) :
    p1jcT X C u f * p1jcT Y D v (fun _ => 1) = p1jcT Y D v f * p1jcT X C u fun _ => 1 := by
  obtain ⟨M, hM⟩ := p1jc_T_mass
  have h1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun _ : S2 => (1 : ℝ) := contMDiff_const
  rw [hM f hf hu hCo hCc, hM _ h1 hv hDo hDc, hM f hf hv hDo hDc, hM _ h1 hu hCo hCc]
  ring

/-- `∫_C u*(1·ω)` is the area on `C`. -/
lemma p1jc_T_one {m : ℕ} (X : NodalSurface m) (u : X.S → S2) (x : X.S) :
    p1jcT X (connectedComponent x) u (fun _ => 1) = X.area omS2 u x := by
  rw [p1na_area_eq]
  unfold p1jcT p1jcFld
  simp

end Compare
end GWMemoir
