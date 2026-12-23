import GWMemoir.P1Jc5

/-!
# The degree formula for maps of the class `(3, δ₀)` into `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.4 and 1.5: the
area `∫_C u*ω` of a map `u : S → S²` on an open and closed set `C` of a noded surface, `ω = omS2`.
The map need not be holomorphic; it is continuous, `C¹` off finitely many points and decays there
(`P1jcAdm`, which the maps of stable maps satisfy).

* `p1hcSgn X u z`: the sign of `ω(du v, du (j v))`, `v ≠ 0`; `p1hc_sgn_eq`: no dependence on `v`.
* `p1hc_dens`: the density of `u*ω` in a chart is the sign times `|det Df| · |W ∘ f|`.
* **`p1hc_T_local`**: on an open set where `u` is injective and of constant sign `ε`, the integral
  of `u*(f ω)` is `ε ∫ f ω`, for `f` supported in the image.
* `p1hc_nhd`: a point where `u` is `C¹` with injective differential has such a neighbourhood.
* `P1hcRegVal`: regular values; `p1hc_fib_finite`: their preimages are finite.
* `p1hc_T_sum`: `∫_C u*(f ω) = (∑ signs) ∫ f ω` for `f` supported near a regular value.
* **`p1hc_degree`**: `∫_C u*ω = (∑_{u(y) = q} sign) · area(S²)`, from `p1hc_T_sum` and the
  comparison `p1jc_T_compare` with the identity of `S²` (Stokes' theorem with punctures).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir

/-! ## 1. The sign of a map at a point -/

section Sign

lemma p1hc_decomp (v : E2) : v = v 0 • areaE 0 + v 1 • areaE 1 := by
  ext i; fin_cases i <;> simp [areaE]

lemma p1hc_alt_two (B : E2 →L[ℝ] E2 →L[ℝ] ℝ) (hB : ∀ a, B a a = 0) (v w : E2) :
    B v w = (v 0 * w 1 - v 1 * w 0) * B (areaE 0) (areaE 1) := by
  have hanti : B (areaE 1) (areaE 0) = - B (areaE 0) (areaE 1) := by
    have := hB (areaE 0 + areaE 1)
    simp only [map_add, _root_.add_apply, hB] at this
    linarith
  conv_lhs => rw [p1hc_decomp v, p1hc_decomp w]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, hB, hanti]
  ring

/-- The sign of `B(v, J v)`, `B` alternating and `J² = -1`, is the same for all `v ≠ 0`. -/
lemma p1hc_alt_sign (B : E2 →L[ℝ] E2 →L[ℝ] ℝ) (hB : ∀ a, B a a = 0) (J : E2 →L[ℝ] E2)
    (hJ : ∀ v, J (J v) = -v) {v w : E2} (hv : v ≠ 0) (hw : w ≠ 0) :
    SignType.sign (B v (J v)) = SignType.sign (B w (J w)) := by
  obtain ⟨h1, h2, h3⟩ := area_J_entries J hJ
  have key : ∀ v : E2, v ≠ 0 → SignType.sign (B v (J v)) =
      SignType.sign (J (areaE 0) 1 * B (areaE 0) (areaE 1)) := fun v hv => by
    have hc : ∀ i : Fin 2, J v i = v 0 * J (areaE 0) i + v 1 * J (areaE 1) i := fun i => by
      conv_lhs => rw [p1hc_decomp v]
      simp
    have hne : 0 < (J (areaE 0) 1 * v 0 - J (areaE 0) 0 * v 1) ^ 2 + v 1 ^ 2 := by
      by_cases h : v 1 = 0
      · have h0 : v 0 ≠ 0 := fun h0 => hv (by rw [p1hc_decomp v, h, h0]; simp)
        rw [h]
        have h4 : 0 < (J (areaE 0) 1 * v 0) ^ 2 := by
          have := mul_ne_zero h3 h0
          positivity
        simpa using h4
      · positivity
    have e : B v (J v) = (((J (areaE 0) 1 * v 0 - J (areaE 0) 0 * v 1) ^ 2 + v 1 ^ 2) /
        J (areaE 0) 1 ^ 2) * (J (areaE 0) 1 * B (areaE 0) (areaE 1)) := by
      rw [p1hc_alt_two B hB, hc, hc]
      field_simp
      have h2' : J (areaE 1) 1 = - J (areaE 0) 0 := by linarith
      rw [h2']
      linear_combination (- v 1 ^ 2 * B (areaE 0) (areaE 1)) * h1
    rw [e, sign_mul, sign_pos (by positivity), one_mul]
  rw [key v hv, key w hw]

variable {m : ℕ} (X : NodalSurface m) (u : X.S → S2)

/-- **The sign of `u` at `z`**: the sign of `ω(du v, du (j v))` for any `v ≠ 0`. -/
def p1hcSgn (z : X.S) : SignType :=
  SignType.sign (omS2.form (u z) (p1soDu X u z (areaE 0)) (p1soDu X u z (X.j.J z (areaE 0))))

lemma p1hc_areaE_ne (i : Fin 2) : areaE i ≠ 0 := fun h => by
  have := NodalSurface.norm_areaE i
  rw [h, norm_zero] at this
  exact zero_ne_one this

variable {X u}

lemma p1hc_sgn_eq (z : X.S) {v : E2} (hv : v ≠ 0) :
    p1hcSgn X u z =
      SignType.sign (omS2.form (u z) (p1soDu X u z v) (p1soDu X u z (X.j.J z v))) := by
  have h := p1hc_alt_sign ((omS2.form (u z)).bilinearComp (p1soDu X u z) (p1soDu X u z))
    (fun a => by
      rw [ContinuousLinearMap.bilinearComp_apply]; exact p1jc_omS2_self (u z) (p1soDu X u z a))
    (X.j.J z) (NodalSurface.J_sq z) (p1hc_areaE_ne 0) hv
  rw [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.bilinearComp_apply] at h
  exact h

/-- **The chart density of `u*ω`** is `± |det Df| · |W ∘ f|`, with the sign of `u`. -/
lemma p1hc_dens {i : X.S} {y : E2}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target)
    (hux : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u (X.areaPt i y))
    (hm : u (X.areaPt i y) ∈ (holChart 1 (by norm_num)).source) :
    ∃ A : E2 →L[ℝ] E2, HasFDerivAt (fun y => p1soPsi (u (X.areaPt i y))) A y ∧
      (∀ v, p1soDTau (p1soPsi (u (X.areaPt i y))) (A v) =
        p1soDu X u (X.areaPt i y) (X.areaT i y v)) ∧
      (p1hcSgn X u (X.areaPt i y) : ℝ) =
        X.areaSgn i y * SignType.sign (A.det * p1soW (p1soPsi (u (X.areaPt i y)))) ∧
      p1soP X u i y = (p1hcSgn X u (X.areaPt i y) : ℝ) *
        (|A.det| * |p1soW (p1soPsi (u (X.areaPt i y)))|) := by
  set x := X.areaPt i y with hx
  have h1s : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hσ := (holChart_holo 1 h1s _ hm).1
  let A : E2 →L[ℝ] E2 := (p1soC.toContinuousLinearEquiv : ℂ →L[ℝ] E2).comp
    ((DsigS 1 h1s (u x)).comp ((p1soDu X u x).comp (X.areaT i y)))
  have hA : HasFDerivAt (fun y => p1soPsi (u (X.areaPt i y))) A y := by
    have h2 := NodalSurface.hasFDerivAt_comp_areaPt (X := X) (g := holChart 1 h1s ∘ u) hy
      (hσ.comp x hux)
    have h3 : X.areaMD (holChart 1 h1s ∘ u) x = (DsigS 1 h1s (u x)).comp (p1soDu X u x) := by
      rw [NodalSurface.areaMD, mfderiv_comp x hσ hux]; rfl
    rw [← hx, h3] at h2
    exact (p1soC.toContinuousLinearEquiv.hasFDerivAt (x := (holChart 1 h1s ∘ u) x)).comp y h2
  have hτ : p1soTau (p1soPsi (u x)) = u x := p1so_tau_psi hm
  have hDA : ∀ v, p1soDTau (p1soPsi (u x)) (A v) = p1soDu X u x (X.areaT i y v) := fun v => by
    change DtauS 1 h1s (p1soC.symm (p1soC (holChart 1 h1s (u x)))) (p1soC.symm (p1soC
      (DsigS 1 h1s (u x) (p1soDu X u x (X.areaT i y v))))) = _
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
    have := DtauS_DsigS 1 h1s (holChart 1 h1s (u x)) (p1soDu X u x (X.areaT i y v))
    rwa [(holChart 1 h1s).left_inv hm] at this
  refine ⟨A, hA, hDA, ?_⟩
  have hB := area_bilin_comp ((omS2.form (u x)).bilinearComp (p1soDTau (p1soPsi (u x)))
    (p1soDTau (p1soPsi (u x)))) (fun a => by
      rw [ContinuousLinearMap.bilinearComp_apply]
      exact p1jc_omS2_self (u x) (p1soDTau (p1soPsi (u x)) a)) A
  simp only [ContinuousLinearMap.bilinearComp_apply, hDA] at hB
  have hW : omS2.form (u x) (p1soDTau (p1soPsi (u x)) (areaE 0))
      (p1soDTau (p1soPsi (u x)) (areaE 1)) = p1soW (p1soPsi (u x)) := by
    rw [p1soW, hτ]
  rw [hW] at hB
  have hP : p1soP X u i y = X.areaSgn i y * (A.det * p1soW (p1soPsi (u x))) := by
    rw [p1soP, ← hx, hB]
  have hs : p1hcSgn X u x =
      SignType.sign (X.areaJ i y (areaE 0) 1) * SignType.sign (A.det * p1soW (p1soPsi (u x))) := by
    rw [p1hc_sgn_eq x (p1na_areaT_ne X hy), ← sign_mul, ← hB]
    exact congrArg SignType.sign (p1na_form_frame X omS2 u hy)
  refine ⟨by rw [hs, NodalSurface.areaSgn, SignType.coe_mul], ?_⟩
  rw [hP, hs, NodalSurface.areaSgn, ← abs_mul, SignType.coe_mul, mul_assoc, sign_mul_abs]

end Sign

/-! ## 2. The integral over a set where the map is injective -/

section Local

variable {m : ℕ} {X : NodalSurface m} {u : X.S → S2}

/-- The mass of `f ω` in the stereographic chart. -/
def p1hcMass (f : S2 → ℝ) : ℝ := ∫ w, f (p1soTau w) * |p1soW w|

/-- The chart density of `ρ 1_V u*(f ω)`. -/
lemma p1hc_fld_dens (V : Set X.S) (f : S2 → ℝ) (i : X.S) (ρ : X.S → ℝ) (y : E2) :
    X.areaDens i (fun z => ρ z • p1jcFld X V u f z) y =
      (X.areaPt i ⁻¹' V).indicator
        (fun y => ρ (X.areaPt i y) * (f (u (X.areaPt i y)) * p1soP X u i y)) y := by
  have e : (fun z => ρ z • p1jcFld X V u f z) =
      fun z => (ρ z * f (u z)) • V.indicator (p1naPull X omS2 u) z := by
    funext z
    by_cases h : z ∈ V
    · rw [p1jcFld, indicator_of_mem h, indicator_of_mem h, smul_smul]
    · rw [p1jcFld, indicator_of_notMem h, indicator_of_notMem h, smul_zero, smul_zero]
  rw [e]
  by_cases h : X.areaPt i y ∈ V
  · rw [indicator_of_mem (show y ∈ X.areaPt i ⁻¹' V from h),
      p1na_dens_eq X omS2 u i (fun z => ρ z * f (u z)) h, mul_assoc]
    rfl
  · rw [indicator_of_notMem (show y ∉ X.areaPt i ⁻¹' V from h),
      p1na_dens_eq_zero X omS2 u i (fun z => ρ z * f (u z)) h]

/-- **On an open set where `u` is injective, open and of constant sign `ε`**, the integral of
`u*(f ω)` is `ε` times the mass of `f ω`, for `f` supported in the image. -/
theorem p1hc_T_local {V : Set X.S} (hV : IsOpen V)
    (hd : ∀ z ∈ V, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u z) (hi : InjOn u V)
    (hop : ∀ z ∈ V, ∀ N ∈ 𝓝 z, u '' N ∈ 𝓝 (u z))
    (hR : ∀ z ∈ V, u z ∈ (holChart 1 (by norm_num)).source)
    {ε : SignType} (hε : ∀ z ∈ V, p1hcSgn X u z = ε) {f : S2 → ℝ}
    (hfi : Integrable fun w => f (p1soTau w) * |p1soW w|) (hfs : ∀ q, f q ≠ 0 → q ∈ u '' V) :
    p1jcT X V u f = (ε : ℝ) * p1hcMass f := by
  classical
  let _ : MeasurableSpace X.S := borel X.S
  have : BorelSpace X.S := ⟨rfl⟩
  obtain ⟨ρ, s, hsupp, h1, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  rw [p1jcT, hsum]
  have hUi : IsOpen (u '' V) := isOpen_iff_mem_nhds.2 fun q ⟨z, hz, e⟩ => e ▸
    hop z hz V (hV.mem_nhds hz)
  by_cases hne : V.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    have hf0 : ∀ q, f q = 0 := fun q => by
      by_contra h
      obtain ⟨z, hz, -⟩ := hfs q h
      exact hz
    have e : ∀ i, X.chartIntegral i (fun z => ρ i z • p1jcFld X ∅ u f z) = 0 := fun i => by
      have : (fun z => ρ i z • p1jcFld X ∅ u f z) = fun _ => 0 := by
        funext z; simp [p1jcFld]
      rw [this, NodalSurface.chartIntegral_zero]
    simp [e, p1hcMass, hf0]
  have : Nonempty X.S := ⟨hne.some⟩
  set k : S2 → X.S := invFunOn u V with hk
  have hku : ∀ y ∈ V, k (u y) = y := fun y hy => hi.leftInvOn_invFunOn hy
  have hkc : ContinuousOn k (u '' V) := by
    rintro _ ⟨y, hy, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, hku y hy]
    refine tendsto_iff_forall_eventually_mem.2 fun N hN => ?_
    filter_upwards [hop y hy _ (inter_mem hN (hV.mem_nhds hy))] with q hq
    obtain ⟨y', hy', rfl⟩ := hq
    rw [hku y' hy'.2]; exact hy'.1
  set G : Set E2 := p1soTau ⁻¹' (u '' V) with hG
  have hGo : IsOpen G := hUi.preimage p1so_continuous_tau
  set F : X.S → E2 → ℝ := fun i z => ρ i (k (p1soTau z)) * (f (p1soTau z) * |p1soW z|) with hF
  have hterm : ∀ i ∈ s, X.chartIntegral i (fun z => ρ i z • p1jcFld X V u f z) =
      (ε : ℝ) * ∫ z in G, F i z := by
    intro i _
    set S := X.areaPt i ⁻¹' V ∩ (extChartAt 𝓘(ℝ, E2) i).target with hS
    set g : E2 → E2 := fun y => p1soPsi (u (X.areaPt i y)) with hg
    have hTm := (isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) i).measurableSet
    have hSm : MeasurableSet S := p1so_measurableSet_pre i hV.measurableSet
    choose! A hA _ _ hPA using fun y (hy : y ∈ S) => p1hc_dens hy.2 (hd _ hy.1) (hR _ hy.1)
    have hinj : InjOn g S := fun y hy y' hy' h => by
      have h2 := congrArg p1soTau h
      simp only [hg] at h2
      rw [p1so_tau_psi (hR _ hy.1), p1so_tau_psi (hR _ hy'.1)] at h2
      have h3 := hi hy.1 hy'.1 h2
      rw [← NodalSurface.extChartAt_areaPt hy.2, ← NodalSurface.extChartAt_areaPt hy'.2, h3]
    have himg : g '' S ⊆ G := by
      rintro _ ⟨y, hy, rfl⟩
      simp only [hG, hg, mem_preimage]
      rw [p1so_tau_psi (hR _ hy.1)]
      exact ⟨_, hy.1, rfl⟩
    have hzero : ∀ z ∈ G, z ∉ g '' S → F i z = 0 := by
      rintro z ⟨y, hy, hyz⟩ hz
      have h2 : k (p1soTau z) = y := by rw [← hyz, hku y hy]
      have h3 : y ∉ (extChartAt 𝓘(ℝ, E2) i).source := fun hys => by
        refine hz ⟨extChartAt 𝓘(ℝ, E2) i y, ⟨?_, (extChartAt 𝓘(ℝ, E2) i).map_source hys⟩, ?_⟩
        · rw [mem_preimage, NodalSurface.areaPt_extChartAt hys]
          exact hy
        · simp only [hg]
          rw [NodalSurface.areaPt_extChartAt hys, hyz, p1so_psi_tau]
      have h4 : ρ i y = 0 := image_eq_zero_of_notMem_tsupport fun h => h3 (hsupp i h)
      simp only [hF, h2, h4, zero_mul]
    have hfm : MeasurableSet (g '' S) :=
      measurable_image_of_fderivWithin hSm (fun y hy => (hA y hy).hasFDerivWithinAt) hinj
    have hG0 : ∫ z in G, F i z = ∫ z in g '' S, F i z :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hGo.measurableSet himg
        fun z hz => hzero z hz.1 hz.2
    rw [hG0, integral_image_eq_integral_abs_det_fderiv_smul volume hSm
      (fun y hy => (hA y hy).hasFDerivWithinAt) hinj, NodalSurface.chartIntegral_eq_areaDens,
      ← integral_const_mul]
    simp only [p1hc_fld_dens]
    rw [← integral_indicator hTm, ← integral_indicator hSm]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases h2 : y ∈ (extChartAt 𝓘(ℝ, E2) i).target
    · rw [indicator_of_mem h2]
      by_cases h3 : y ∈ X.areaPt i ⁻¹' V
      · have hy : y ∈ S := ⟨h3, h2⟩
        rw [indicator_of_mem h3, indicator_of_mem hy, hPA y hy, hε _ hy.1]
        have h5 : p1soTau (g y) = u (X.areaPt i y) := by
          simp only [hg]; rw [p1so_tau_psi (hR _ hy.1)]
        have h6 : F i (g y) = ρ i (X.areaPt i y) * (f (u (X.areaPt i y)) * |p1soW (g y)|) := by
          simp only [hF]; rw [h5, hku _ hy.1]
        have h7 : p1soPsi (u (X.areaPt i y)) = g y := rfl
        rw [h6, h7, smul_eq_mul]
        ring
      · rw [indicator_of_notMem h3, indicator_of_notMem fun h => h3 h.1]
    · rw [indicator_of_notMem h2, indicator_of_notMem fun h => h2 h.2]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← integral_finsetSum]
  · congr 1
    have e : ∀ z, ∑ i ∈ s, F i z = f (p1soTau z) * |p1soW z| := fun z => by
      simp only [hF]
      rw [← Finset.sum_mul, h1, one_mul]
    simp only [e]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have : f (p1soTau z) = 0 := by
      by_contra h
      exact hz (hfs _ h)
    rw [this, zero_mul]
  · intro i _
    have hc : ContinuousOn (fun z => ρ i (k (p1soTau z))) G :=
      (ρ i).contMDiff.continuous.comp_continuousOn (hkc.comp p1so_continuous_tau.continuousOn
        fun z hz => hz)
    refine hfi.integrableOn.bdd_mul (c := 1) (hc.aestronglyMeasurable hGo.measurableSet)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg i _)]
    exact ρ.le_one i _

end Local

/-! ## 3. Near a point where the differential is injective -/

section Near

variable {m : ℕ} {X : NodalSurface m} {u : X.S → S2}

lemma p1hc_psi_contMDiffAt {q : S2} (hq : q ∈ (holChart 1 (by norm_num)).source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ p1soPsi q :=
  ((p1soC.toContinuousLinearEquiv.contDiff (n := ∞)).contMDiff _).comp q
    (contMDiffAt_holChart 1 (by norm_num) hq)

lemma p1hc_areaT_inj {i : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target) :
    Injective (X.areaT i y) := fun v w h => by
  have hi := NodalSurface.areaPt_mem hy
  have hxx := mem_extChartAt_source (I := 𝓘(ℝ, E2)) (X.areaPt i y)
  have key : ∀ v, tangentCoordChange 𝓘(ℝ, E2) (X.areaPt i y) i (X.areaPt i y) (X.areaT i y v) = v :=
    fun v => by
      simp only [NodalSurface.areaT]
      rw [tangentCoordChange_comp ⟨⟨hi, hxx⟩, hi⟩, tangentCoordChange_self hi]
  rw [← key v, h, key]

lemma p1hc_det_ne {A : E2 →L[ℝ] E2} (h : Injective A) : A.det ≠ 0 := fun h0 => by
  have h1 := LinearMap.bot_lt_ker_of_det_eq_zero (f := (A : E2 →ₗ[ℝ] E2)) h0
  exact h1.ne' (LinearMap.ker_eq_bot.2 h)

lemma p1hc_sign_cast_inj {a b : SignType} (h : (a : ℝ) = b) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; norm_num at h)

/-- **Near a point where `u` is `C¹` with injective differential**: an open set on which `u` is
injective, open and of constant sign. -/
lemma p1hc_nhd {y : X.S} (hc : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 u z)
    (hi : Injective (p1soDu X u y)) (hR : u y ∈ (holChart 1 (by norm_num)).source)
    {O : Set X.S} (hO : O ∈ 𝓝 y) :
    ∃ V : Set X.S, IsOpen V ∧ y ∈ V ∧ V ⊆ O ∧
      (∀ z ∈ V, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u z) ∧ InjOn u V ∧
      (∀ z ∈ V, ∀ N ∈ 𝓝 z, u '' N ∈ 𝓝 (u z)) ∧
      (∀ z ∈ V, u z ∈ (holChart 1 (by norm_num)).source) ∧
      ∀ z ∈ V, p1hcSgn X u z = p1hcSgn X u y := by
  set κ := extChartAt 𝓘(ℝ, E2) y with hκ
  set y₀ := κ y with hy₀
  have hy₀t : y₀ ∈ κ.target := mem_extChartAt_target y
  have hpt : X.areaPt y y₀ = y := extChartAt_to_inv y
  set g : E2 → E2 := fun v => p1soPsi (u (X.areaPt y v)) with hg
  have hRo : IsOpen (holChart 1 (by norm_num)).source := (holChart 1 _).open_source
  have hptc : ContinuousAt (X.areaPt y) y₀ := NodalSurface.continuousAt_areaPt hy₀t
  have huc : ContinuousAt u y := hc.self_of_nhds.continuousAt
  -- `g` is `C¹` near `y₀`
  have hgood : ∀ᶠ z in 𝓝 y, z ∈ O ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 u z ∧
      u z ∈ (holChart 1 (by norm_num)).source :=
    (eventually_mem_set.2 hO).and (hc.and (huc.preimage_mem_nhds (hRo.mem_nhds hR)))
  have hgC : ∀ v ∈ κ.target, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 u (X.areaPt y v) →
      u (X.areaPt y v) ∈ (holChart 1 (by norm_num)).source → ContDiffAt ℝ 1 g v := by
    intro v hv h1 h2
    refine contMDiffAt_iff_contDiffAt.1 ?_
    have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (X.areaPt y) v :=
      ((contMDiffOn_extChartAt_symm (n := ∞) y).contMDiffAt
        ((isOpen_extChartAt_target y).mem_nhds hv)).of_le (by simp)
    exact ContMDiffAt.comp (g := p1soPsi) v
      ((p1hc_psi_contMDiffAt h2).of_le (WithTop.coe_le_coe.2 le_top)) (h1.comp v h3)
  have hu1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 u (X.areaPt y y₀) := by
    rw [hpt]; exact hc.self_of_nhds
  have hR' : u (X.areaPt y y₀) ∈ (holChart 1 (by norm_num)).source := by rw [hpt]; exact hR
  have hg0 : ContDiffAt ℝ 1 g y₀ := hgC y₀ hy₀t hu1 hR'
  obtain ⟨A₀, hA₀, hDA₀, -, -⟩ := p1hc_dens hy₀t (hu1.mdifferentiableAt one_ne_zero) hR'
  have hA₀i : Injective A₀ := fun v w h => by
    have h1 := (hDA₀ v).symm.trans ((congrArg _ h).trans (hDA₀ w))
    rw [hpt] at h1
    exact p1hc_areaT_inj hy₀t (hi h1)
  have hdet : A₀.det ≠ 0 := p1hc_det_ne hA₀i
  set A : E2 ≃L[ℝ] E2 := (LinearEquiv.ofInjectiveEndo (A₀ : E2 →ₗ[ℝ] E2)
    hA₀i).toContinuousLinearEquiv with hA
  have hAd : HasFDerivAt g (A : E2 →L[ℝ] E2) y₀ := hA₀
  set e := hg0.toOpenPartialHomeomorph g hAd (by simp) with he
  have hes : y₀ ∈ e.source := hg0.mem_toOpenPartialHomeomorph_source hAd (by simp)
  -- the set
  have hdetc : ∀ᶠ v in 𝓝 y₀, SignType.sign ((fderiv ℝ g v).det * p1soW (g v)) =
      SignType.sign ((fderiv ℝ g y₀).det * p1soW (g y₀)) := by
    have h1 : ContinuousAt (fun v => (fderiv ℝ g v).det * p1soW (g v)) y₀ :=
      (ContinuousLinearMap.continuous_det.continuousAt.comp
        (hg0.fderiv_right (m := 0) (by simp)).continuousAt).mul
        (p1so_continuous_W.continuousAt.comp hg0.continuousAt)
    have h2 : (fderiv ℝ g y₀).det * p1soW (g y₀) ≠ 0 := by
      rw [show fderiv ℝ g y₀ = A₀ from hA₀.fderiv]
      exact mul_ne_zero hdet (p1so_W_ne _)
    rcases lt_or_gt_of_ne h2 with h | h
    · filter_upwards [h1.eventually_lt continuousAt_const h] with v hv
      rw [sign_neg hv, sign_neg h]
    · filter_upwards [continuousAt_const.eventually_lt h1 h] with v hv
      rw [sign_pos hv, sign_pos h]
  have hN : ∀ᶠ v in 𝓝 y₀, v ∈ e.source ∧ v ∈ κ.target ∧ (X.areaPt y v ∈ O ∧
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 u (X.areaPt y v) ∧
      u (X.areaPt y v) ∈ (holChart 1 (by norm_num)).source) ∧
      X.areaSgn y v = X.areaSgn y y₀ ∧ SignType.sign ((fderiv ℝ g v).det * p1soW (g v)) =
      SignType.sign ((fderiv ℝ g y₀).det * p1soW (g y₀)) := by
    refine (eventually_mem_set.2 (e.open_source.mem_nhds hes)).and ((eventually_mem_set.2
      ((isOpen_extChartAt_target y).mem_nhds hy₀t)).and (Filter.Eventually.and ?_
        ((NodalSurface.areaSgn_eventually hy₀t).and hdetc)))
    have h1 : Tendsto (X.areaPt y) (𝓝 y₀) (𝓝 y) := by have := hptc; rwa [ContinuousAt, hpt] at this
    exact h1.eventually hgood
  obtain ⟨N, hNs, hNo, hyN⟩ := _root_.eventually_nhds_iff.1 hN
  have hsgn : ∀ v ∈ N, p1hcSgn X u (X.areaPt y v) = p1hcSgn X u (X.areaPt y y₀) := by
    intro v hv
    obtain ⟨-, h2, ⟨-, h3, h4⟩, h5, h6⟩ := hNs v hv
    obtain ⟨B, hB, -, hs, -⟩ := p1hc_dens h2 (h3.mdifferentiableAt one_ne_zero) h4
    obtain ⟨B', hB', -, hs', -⟩ := p1hc_dens hy₀t (hu1.mdifferentiableAt one_ne_zero) hR'
    refine p1hc_sign_cast_inj ?_
    rw [hs, hs', h5]
    rw [show fderiv ℝ g v = B from hB.fderiv, show fderiv ℝ g y₀ = B' from hB'.fderiv] at h6
    exact congrArg (fun s : SignType => X.areaSgn y y₀ * (s : ℝ)) h6
  have hback : ∀ z ∈ κ.source, X.areaPt y (κ z) = z := fun z hz =>
    NodalSurface.areaPt_extChartAt hz
  refine ⟨κ.source ∩ κ ⁻¹' N, (continuousOn_extChartAt y).isOpen_inter_preimage
    (isOpen_extChartAt_source y) hNo, ⟨mem_extChartAt_source y, hyN⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨hz, hzN⟩
    have := (hNs _ hzN).2.2.1.1
    rwa [hback z hz] at this
  · rintro z ⟨hz, hzN⟩
    have := (hNs _ hzN).2.2.1.2.1
    rw [hback z hz] at this
    exact this.mdifferentiableAt one_ne_zero
  · rintro z ⟨hz, hzN⟩ z' ⟨hz', hzN'⟩ h
    refine (extChartAt 𝓘(ℝ, E2) y).injOn hz hz' (e.injOn (hNs _ hzN).1 (hNs _ hzN').1 ?_)
    change p1soPsi (u (X.areaPt y (κ z))) = p1soPsi (u (X.areaPt y (κ z')))
    rw [hback z hz, hback z' hz', h]
  · rintro z ⟨hz, hzN⟩ M hM
    obtain ⟨h1, h2, ⟨-, h3, h4⟩, -, -⟩ := hNs _ hzN
    have hzc : ContinuousAt (X.areaPt y) (κ z) := NodalSurface.continuousAt_areaPt h2
    have h5 : X.areaPt y ⁻¹' (M ∩ u ⁻¹' (holChart 1 (by norm_num)).source) ∈ 𝓝 (κ z) := by
      refine hzc.preimage_mem_nhds ?_
      rw [hback z hz] at h3 h4 ⊢
      exact inter_mem hM (h3.continuousAt.preimage_mem_nhds (hRo.mem_nhds h4))
    have h6 := e.image_mem_nhds h1 h5
    have h7 : e (κ z) = p1soPsi (u z) := by
      change p1soPsi (u (X.areaPt y (κ z))) = _
      rw [hback z hz]
    rw [hback z hz] at h4
    rw [h7] at h6
    filter_upwards [(p1hc_psi_contMDiffAt h4).continuousAt.preimage_mem_nhds h6,
      hRo.mem_nhds h4] with q ⟨v, ⟨hv1, hv2⟩, hv3⟩ hq
    refine ⟨X.areaPt y v, hv1, ?_⟩
    have h8 : p1soPsi (u (X.areaPt y v)) = p1soPsi q := hv3
    rw [← p1so_tau_psi hv2, h8, p1so_tau_psi hq]
  · rintro z ⟨hz, hzN⟩
    have := (hNs _ hzN).2.2.1.2.2
    rwa [hback z hz] at this
  · rintro z ⟨hz, hzN⟩
    have := hsgn _ hzN
    rwa [hback z hz, hpt] at this

end Near

/-! ## 4. The degree formula -/

section Degree

/-- The area form of `S²` has finite mass. -/
lemma p1hc_W_integrable : Integrable fun w => |p1soW w| := by
  refine ⟨p1so_continuous_W.abs.aestronglyMeasurable, ?_⟩
  have h := p1so_sig_univ
  rw [p1so_sig_apply MeasurableSet.univ, preimage_univ, setLIntegral_univ] at h
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w => abs_nonneg _), h]
  exact ENNReal.ofReal_lt_top

lemma p1hc_mass_integrable {f : S2 → ℝ} (hf : Continuous f) :
    Integrable fun w => f (p1soTau w) * |p1soW w| := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact p1hc_W_integrable.bdd_mul (c := M) (hf.comp p1so_continuous_tau).aestronglyMeasurable
    (ae_of_all _ fun w => hM _ (mem_univ _))

lemma p1hc_mass_pos {f : S2 → ℝ} (hf : Continuous f) (h0 : ∀ q, 0 ≤ f q) {w : E2}
    (hw : f (p1soTau w) ≠ 0) : 0 < p1hcMass f := by
  refine (integral_pos_iff_support_of_nonneg (fun w => mul_nonneg (h0 _) (abs_nonneg _))
    (p1hc_mass_integrable hf)).2 ?_
  exact ((hf.comp p1so_continuous_tau).mul p1so_continuous_W.abs).isOpen_support.measure_pos _
    ⟨w, mul_ne_zero hw (abs_ne_zero.2 (p1so_W_ne w))⟩

variable {m : ℕ} {X : NodalSurface m} {u : X.S → S2}

/-- `q` is a regular value of `u` on `C`: near every preimage in `C` the map is `C¹`, and its
differential is injective there. -/
def P1hcRegVal (X : NodalSurface m) (u : X.S → S2) (C : Set X.S) (q : S2) : Prop :=
  ∀ y ∈ C, u y = q → (∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 u z) ∧
    Injective (p1soDu X u y)

/-- **The preimage of a regular value is finite.** -/
lemma p1hc_fib_finite (huc : Continuous u) {C : Set X.S} (hCc : IsClosed C)
    {q : S2} (hq : q ∈ (holChart 1 (by norm_num)).source) (hr : P1hcRegVal X u C q) :
    {y | y ∈ C ∧ u y = q}.Finite := by
  have hK : IsCompact {y | y ∈ C ∧ u y = q} :=
    (hCc.inter (isClosed_eq huc continuous_const)).isCompact
  have hV : ∀ y : X.S, ∃ V : Set X.S, y ∈ {y | y ∈ C ∧ u y = q} → V ∈ 𝓝 y ∧ InjOn u V ∧ y ∈ V := by
    intro y
    by_cases hy : y ∈ C ∧ u y = q
    · obtain ⟨h1, h2⟩ := hr y hy.1 hy.2
      obtain ⟨V, hVo, hyV, -, -, hi, -⟩ := p1hc_nhd h1 h2 (by rw [hy.2]; exact hq) univ_mem
      exact ⟨V, fun _ => ⟨hVo.mem_nhds hyV, hi, hyV⟩⟩
    · exact ⟨univ, fun h => absurd h hy⟩
  choose V hV using hV
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover V fun y hy => (hV y hy).1
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov hy)
  have hz' := ht z hz
  rwa [(hV z hz').2.1 hyz (hV z hz').2.2 (hy.2.trans hz'.2.symm)]

/-- Restriction of the field to a smaller open set: integrability. -/
lemma p1hc_integrable_sub (hu : P1jcAdm X u) {C V : Set X.S} (hCo : IsOpen C) (hCc : IsClosed C)
    (hVo : IsOpen V) (hVC : V ⊆ C) {f : S2 → ℝ} (hf : Continuous f) (i : X.S) {ρ : X.S → ℝ}
    (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ) (hsupp : tsupport ρ ⊆ (extChartAt 𝓘(ℝ, E2) i).source) :
    IntegrableOn (X.areaDens i fun z => ρ z • p1jcFld X V u f z)
      (extChartAt 𝓘(ℝ, E2) i).target := by
  let _ : MeasurableSpace X.S := borel X.S
  have : BorelSpace X.S := ⟨rfl⟩
  have h1 := p1jc_integrable hu hCo hCc hf i hρ hsupp
  have h2 := p1so_measurableSet_pre i hVo.measurableSet
  refine IntegrableOn.congr_fun (h1.indicator h2) (fun y hy => ?_)
    (isOpen_extChartAt_target i).measurableSet
  rw [p1hc_fld_dens]
  by_cases h : y ∈ X.areaPt i ⁻¹' V
  · rw [indicator_of_mem (show y ∈ X.areaPt i ⁻¹' V ∩ _ from ⟨h, hy⟩), indicator_of_mem h,
      p1hc_fld_dens, indicator_of_mem (show y ∈ X.areaPt i ⁻¹' C from hVC h)]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h h'.1]

/-- **The integral over the preimage of a small set.** -/
theorem p1hc_T_sum (hu : P1jcAdm X u) (huc : Continuous u) {C : Set X.S} (hCo : IsOpen C)
    (hCc : IsClosed C) {q : S2} (hq : q ∈ (holChart 1 (by norm_num)).source)
    (hr : P1hcRegVal X u C q) {F : Finset X.S} (hF : ∀ y, y ∈ F ↔ y ∈ C ∧ u y = q) :
    ∃ B ∈ 𝓝 q, ∀ f : S2 → ℝ, Continuous f → (∀ p, f p ≠ 0 → p ∈ B) →
      p1jcT X C u f = (∑ y ∈ F, (p1hcSgn X u y : ℝ)) * p1hcMass f := by
  classical
  obtain ⟨U, hU, hUd⟩ := F.finite_toSet.t2_separation
  have hV : ∀ y : X.S, ∃ V : Set X.S, y ∈ F → IsOpen V ∧ y ∈ V ∧ V ⊆ U y ∩ C ∧
      (∀ z ∈ V, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u z) ∧ InjOn u V ∧
      (∀ z ∈ V, ∀ N ∈ 𝓝 z, u '' N ∈ 𝓝 (u z)) ∧
      (∀ z ∈ V, u z ∈ (holChart 1 (by norm_num)).source) ∧
      ∀ z ∈ V, p1hcSgn X u z = p1hcSgn X u y := by
    intro y
    by_cases hy : y ∈ F
    · obtain ⟨h1, h2⟩ := (hF y).1 hy
      obtain ⟨h3, h4⟩ := hr y h1 h2
      obtain ⟨V, h⟩ := p1hc_nhd h3 h4 (by rw [h2]; exact hq)
        (inter_mem ((hU y).2.mem_nhds (hU y).1) (hCo.mem_nhds h1))
      exact ⟨V, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hy⟩
  choose V hV using hV
  -- the rest of `C`
  set K : Set X.S := C \ ⋃ y ∈ F, V y with hK
  have hKc : IsCompact (u '' K) := by
    refine ((hCc.sdiff ?_).isCompact).image huc
    exact isOpen_biUnion fun y hy => (hV y hy).1
  have hqK : q ∉ u '' K := by
    rintro ⟨y, ⟨hyC, hy⟩, e⟩
    have hyF := (hF y).2 ⟨hyC, e⟩
    exact hy (mem_iUnion₂.2 ⟨y, hyF, (hV y hyF).2.1⟩)
  refine ⟨(⋂ y ∈ F, u '' V y) ∩ (u '' K)ᶜ,
    inter_mem ((Filter.biInter_finset_mem F).2 fun y hy => ?_)
    (hKc.isClosed.isOpen_compl.mem_nhds hqK), fun f hf hfs => ?_⟩
  · obtain ⟨h1, h2, -, -, -, h3, -⟩ := hV y hy
    have := h3 y h2 _ (h1.mem_nhds h2)
    rwa [((hF y).1 hy).2] at this
  have hsplit : ∀ z, p1jcFld X C u f z = ∑ y ∈ F, p1jcFld X (V y) u f z := by
    intro z
    by_cases hz : ∃ y ∈ F, z ∈ V y
    · obtain ⟨y, hy, hzy⟩ := hz
      rw [Finset.sum_eq_single_of_mem y hy fun y' hy' hne => ?_]
      · simp only [p1jcFld]
        rw [indicator_of_mem hzy, indicator_of_mem ((hV y hy).2.2.1 hzy).2]
      · simp only [p1jcFld]
        refine indicator_of_notMem (fun h => ?_) _
        exact disjoint_left.1 (hUd hy' hy hne) ((hV y' hy').2.2.1 h).1 ((hV y hy).2.2.1 hzy).1
    · push Not at hz
      rw [Finset.sum_eq_zero fun y hy => by
        simp only [p1jcFld]; exact indicator_of_notMem (hz y hy) _]
      by_cases hzC : z ∈ C
      · have h0 : f (u z) = 0 := by
          by_contra h
          refine (hfs _ h).2 ⟨z, ⟨hzC, fun h' => ?_⟩, rfl⟩
          obtain ⟨y, hy, h2⟩ := mem_iUnion₂.1 h'
          exact hz y hy h2
        simp only [p1jcFld]
        rw [indicator_of_mem hzC, h0, zero_smul]
      · simp only [p1jcFld]; exact indicator_of_notMem hzC _
  have hloc : ∀ y ∈ F, p1jcT X (V y) u f = (p1hcSgn X u y : ℝ) * p1hcMass f := fun y hy => by
    obtain ⟨h1, -, -, h2, h3, h4, h5, h6⟩ := hV y hy
    exact p1hc_T_local h1 h2 h3 h4 h5 h6 (p1hc_mass_integrable hf)
      fun p hp => mem_iInter₂.1 (hfs p hp).1 y hy
  obtain ⟨ρ, s, hs, -, hI⟩ := p1na_surfaceIntegral_eq_sum X
  rw [Finset.sum_mul, ← Finset.sum_congr rfl hloc]
  unfold p1jcT
  simp only [hI]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← NodalSurface.chartIntegral_finsetSum F i _ fun y hy => p1hc_integrable_sub hu hCo hCc
    (hV y hy).1 (fun z hz => ((hV y hy).2.2.1 hz).2) hf i (ρ i).contMDiff (hs i)]
  congr 1
  funext z
  rw [hsplit, Finset.smul_sum]

lemma p1hc_sgn_id (y : S2) : p1hcSgn sphere3 (id : S2 → S2) y = 1 := by
  refine sign_pos ?_
  have h : ∀ v, p1soDu sphere3 (id : S2 → S2) y v = v := fun v => by
    have h1 := mfderiv_id (I := 𝓘(ℝ, E2)) (x := y)
    exact congrArg (fun T : E2 →L[ℝ] E2 => T v) h1
  rw [h, h]
  exact p1jc_tame_jStd y _ (p1hc_areaE_ne 0)

lemma p1hc_adm_id : P1jcAdm sphere3 (id : S2 → S2) := p1jc_adm_id jStd

lemma p1hc_T_id {f : S2 → ℝ} (hf : Continuous f)
    (hfs : ∀ p, f p ≠ 0 → p ∈ (holChart 1 (by norm_num)).source) :
    p1jcT sphere3 univ (id : S2 → S2) f = p1hcMass f := by
  have hRo : IsOpen (holChart 1 (by norm_num)).source := (holChart 1 _).open_source
  have e : p1jcFld sphere3 univ (id : S2 → S2) f =
      p1jcFld sphere3 (holChart 1 (by norm_num)).source (id : S2 → S2) f := by
    funext y
    by_cases h : y ∈ (holChart 1 (by norm_num)).source
    · simp only [p1jcFld]; rw [indicator_of_mem h, indicator_of_mem (mem_univ _)]
    · have h0 : f y = 0 := by by_contra h'; exact h (hfs y h')
      simp only [p1jcFld]; rw [indicator_of_notMem h, indicator_of_mem (mem_univ _)]
      change f y • _ = _
      rw [h0, zero_smul]
  have h := p1hc_T_local (X := sphere3) (u := (id : S2 → S2))
    (V := (holChart 1 (by norm_num)).source) hRo (fun z _ => mdifferentiableAt_id)
    (injective_id.injOn) (fun z _ N hN => mem_of_superset hN fun p hp => ⟨p, hp, rfl⟩)
    (fun z hz => hz) (fun z _ => p1hc_sgn_id z)
    (p1hc_mass_integrable hf) (fun p hp => ⟨p, hfs p hp, rfl⟩)
  rw [SignType.coe_one, one_mul] at h
  rw [← h]
  exact congrArg sphere3.surfaceIntegral e

lemma p1hc_T_id_one : p1jcT sphere3 univ (id : S2 → S2) (fun _ => 1) = p1soA := by
  have h : connectedComponent (pt 0 : S2) = univ := PreconnectedSpace.connectedComponent_eq_univ _
  have h1 := p1jc_T_one sphere3 (id : S2 → S2) (pt 0)
  exact (congrArg (fun D => p1jcT sphere3 D (id : S2 → S2) fun _ => 1) h).symm.trans h1

/-- **The degree formula.**  For an admissible map `u`, an open and closed set `C` and a regular
value `q`, `∫_C u*ω` is the area of `S²` times the number of preimages of `q` in `C`, counted with
their signs. -/
theorem p1hc_degree (hu : P1jcAdm X u) (huc : Continuous u) {C : Set X.S} (hCo : IsOpen C)
    (hCc : IsClosed C) {q : S2} (hq : q ∈ (holChart 1 (by norm_num)).source)
    (hr : P1hcRegVal X u C q) {F : Finset X.S} (hF : ∀ y, y ∈ F ↔ y ∈ C ∧ u y = q) :
    p1jcT X C u (fun _ => 1) = ((∑ y ∈ F, (p1hcSgn X u y : ℤ) : ℤ) : ℝ) * p1soA := by
  obtain ⟨B, hB, h⟩ := p1hc_T_sum hu huc hCo hCc hq hr hF
  have hRo : IsOpen (holChart 1 (by norm_num)).source := (holChart 1 _).open_source
  obtain ⟨O, hOB, hOo, hqO⟩ := _root_.mem_nhds_iff.1 (inter_mem hB (hRo.mem_nhds hq))
  obtain ⟨θ, hθ, hθ1, hθO, hθ01⟩ := p1na_exists_cutoff sphere3 (K := {q}) (O := O)
    isClosed_singleton hOo (singleton_subset_iff.2 hqO)
  have hfs : ∀ p, θ p ≠ 0 → p ∈ O := fun p hp => hθO (subset_tsupport θ hp)
  have hθc : Continuous θ := hθ.continuous
  have h1 := h θ hθc fun p hp => (hOB (hfs p hp)).1
  have h2 := p1hc_T_id hθc fun p hp => (hOB (hfs p hp)).2
  have h3 := p1jc_T_compare hθ hu p1hc_adm_id hCo hCc (D := univ) isOpen_univ isClosed_univ
  have hq1 : θ q = 1 := (hθ1 q rfl).self_of_nhds
  have hM : 0 < p1hcMass θ := p1hc_mass_pos hθc (fun p => (hθ01 p).1) (w := p1soPsi q)
    (by rw [p1so_tau_psi hq, hq1]; exact one_ne_zero)
  rw [h1, h2, p1hc_T_id_one] at h3
  have h4 : ((∑ y ∈ F, (p1hcSgn X u y : ℤ) : ℤ) : ℝ) = ∑ y ∈ F, (p1hcSgn X u y : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    cases p1hcSgn X u y <;> simp
  rw [h4]
  have h5 : p1hcMass θ * p1jcT X C u (fun _ => 1) =
      p1hcMass θ * ((∑ y ∈ F, (p1hcSgn X u y : ℝ)) * p1soA) := by rw [← h3]; ring
  exact mul_left_cancel₀ hM.ne' h5

end Degree

end GWMemoir
