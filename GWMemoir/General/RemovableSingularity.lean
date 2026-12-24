import GWMemoir.General.CylinderDecay

/-!
# Removal of singularities of `J`-holomorphic maps of finite energy

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104).  `(Q, ω)` is a closed symplectic manifold, `J` is compatible with
`ω`.

* `IsJHol.comp_hol`, `energyDensity_comp_hol`: composition with holomorphic functions, and the
  conformal transformation of the energy density.
* `exists_pointwise_bound`: if `|z| |du(z)| → 0`, then `|du(z)| ≤ C |z|^{-1/4}` near `0` and `u` maps
  a punctured disc into one chart ball.
* **`exists_extension_of_tendsto`**: if `|z| |du(z)| → 0`, then `u` extends to a `J`-holomorphic map
  of the disc.
* **`removable_singularity`**: a `J`-holomorphic map of finite energy on a punctured disc extends to
  a `J`-holomorphic map of the disc.
* **`removable_singularity_at_infinity`**: a `J`-holomorphic plane of finite energy extends to a
  `J`-holomorphic sphere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}

/-! ## 1. Composition with holomorphic functions -/

lemma du_comp_hol {u : ℂ → Q} {φ : ℂ → ℂ} {z : ℂ} (hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (φ z))
    (hφ : DifferentiableAt ℂ φ z) (w : ℂ) :
    du E (fun z => u (φ z)) z w = du E u (φ z) (deriv φ z * w) := by
  have h1 : HasFDerivAt φ ((ContinuousLinearMap.toSpanSingleton ℂ (deriv φ z)).restrictScalars ℝ)
      z := hφ.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h2 := (HasMFDerivAt.comp z hu.hasMFDerivAt h1.hasMFDerivAt).mfderiv
  have h3 : du E (fun z => u (φ z)) z = (du E u (φ z)).comp
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv φ z)).restrictScalars ℝ) := h2
  rw [h3]
  change du E u (φ z) (w • deriv φ z) = _
  rw [smul_eq_mul, mul_comm]

/-- The composition of a `J`-holomorphic map with a holomorphic function. -/
theorem IsJHol.comp_hol {u : ℂ → Q} {O V : Set ℂ} (hu : IsJHol J u O) (hO : IsOpen O)
    (hV : IsOpen V) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ V) (hm : MapsTo φ V O) :
    IsJHol J (fun z => u (φ z)) V := by
  have h1 : ContDiffOn ℝ ∞ φ V := (hφ.contDiffOn hV).restrict_scalars ℝ
  refine ⟨hu.smooth.comp h1.contMDiffOn hm, fun z hz => ?_⟩
  have hd := hφ.differentiableAt (hV.mem_nhds hz)
  rw [du_comp_hol (hu.mdiff hO (hm hz)) hd, du_comp_hol (hu.mdiff hO (hm hz)) hd, mul_one,
    mul_comm, hu.du_mul_I (hm hz)]

/-- **The conformal transformation of the energy density.** -/
theorem energyDensity_comp_hol {u : ℂ → Q} {O : Set ℂ} (hu : IsJHol J u O) (hO : IsOpen O)
    {φ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℂ φ z) (hz : φ z ∈ O) :
    energyDensity om J (fun z => u (φ z)) z = ‖deriv φ z‖ ^ 2 * energyDensity om J u (φ z) := by
  simp only [energyDensity, du_comp_hol (hu.mdiff hO hz) hφ]
  rw [hu.sqNorm_du hz, hu.sqNorm_du hz]
  simp only [norm_mul, Complex.norm_I, mul_one]
  rw [energyDensity]; ring

lemma sqrt_energyDensity_comp_hol {u : ℂ → Q} {O : Set ℂ} (hu : IsJHol J u O) (hO : IsOpen O)
    {φ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℂ φ z) (hz : φ z ∈ O) :
    Real.sqrt (energyDensity om J (fun z => u (φ z)) z) =
      ‖deriv φ z‖ * Real.sqrt (energyDensity om J u (φ z)) := by
  rw [energyDensity_comp_hol hu hO hφ hz, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-! ## 2. Cylindrical coordinates at the puncture -/

/-- `ζ ↦ e^{-2πζ}`. -/
def cylMap (ζ : ℂ) : ℂ := Complex.exp (-(2 * Real.pi : ℝ) * ζ)

lemma norm_cylMap (ζ : ℂ) : ‖cylMap ζ‖ = Real.exp (-(2 * Real.pi) * ζ.re) := by
  rw [cylMap, Complex.norm_exp, ← Complex.ofReal_neg, Complex.re_ofReal_mul]

lemma cylMap_ne_zero (ζ : ℂ) : cylMap ζ ≠ 0 := Complex.exp_ne_zero _

lemma cylMap_add_I (ζ : ℂ) : cylMap (ζ + Complex.I) = cylMap ζ := by
  have h : -((2 * Real.pi : ℝ) : ℂ) * (ζ + Complex.I) =
      -((2 * Real.pi : ℝ) : ℂ) * ζ - 2 * Real.pi * Complex.I := by push_cast; ring
  rw [cylMap, h, Complex.exp_periodic.sub_eq, cylMap]

lemma hasDerivAt_cylMap (ζ : ℂ) : HasDerivAt cylMap (-(2 * Real.pi : ℝ) * cylMap ζ) ζ := by
  have h1 : HasDerivAt (fun ζ : ℂ => -((2 * Real.pi : ℝ) : ℂ) * ζ) (-((2 * Real.pi : ℝ) : ℂ)) ζ := by
    simpa using (hasDerivAt_id ζ).const_mul (-((2 * Real.pi : ℝ) : ℂ))
  exact h1.cexp.congr_deriv (mul_comm _ _)

lemma exists_cylMap_eq {z : ℂ} (hz : z ≠ 0) :
    ∃ ζ : ℂ, cylMap ζ = z ∧ ‖z‖ = Real.exp (-(2 * Real.pi) * ζ.re) := by
  have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  refine ⟨-(Complex.log z) / ((2 * Real.pi : ℝ) : ℂ), ?_, ?_⟩
  · rw [cylMap, show -((2 * Real.pi : ℝ) : ℂ) * (-(Complex.log z) / ((2 * Real.pi : ℝ) : ℂ)) =
      Complex.log z by field_simp, Complex.exp_log hz]
  · rw [← norm_cylMap, cylMap, show -((2 * Real.pi : ℝ) : ℂ) *
      (-(Complex.log z) / ((2 * Real.pi : ℝ) : ℂ)) = Complex.log z by field_simp,
      Complex.exp_log hz]

/-- **The pointwise estimate at the puncture.** -/
theorem exists_pointwise_bound [CompactSpace Q] [T2Space Q] (Λ : ActionCover om J)
    (hJ : IsCompatible om J) {u : ℂ → Q} {r : ℝ} (hr : 0 < r) (hu : IsJHol J u (ball 0 r \ {0}))
    (h0 : Tendsto (fun z : ℂ => ‖z‖ * Real.sqrt (energyDensity om J u z)) (𝓝[≠] 0) (𝓝 0)) :
    ∃ q ∈ Λ.I, ∃ r₁ C : ℝ, 0 < r₁ ∧ r₁ ≤ 1 ∧ r₁ ≤ r ∧ 0 ≤ C ∧ ∀ z ∈ ball (0 : ℂ) r₁ \ {0},
      u z ∈ Λ.inner q ∧ Real.sqrt (energyDensity om J u z) ≤ C * ‖z‖ ^ (-(1 / 4) : ℝ) := by
  have hπ := Real.pi_pos
  obtain ⟨η₀, C, hη₀, hC, hdec⟩ := Λ.exists_cylinder_decay hJ (μ := 3 * Real.pi / 2)
    (by positivity) (by linarith)
  -- the radius on which `2π |z| |du(z)| ≤ η₀`
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ * Real.sqrt (energyDensity om J u z) < η₀ / (2 * Real.pi) :=
    h0.eventually_lt_const (by positivity)
  obtain ⟨r₀, hr₀, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set r₂ := min (min r₀ r) 1 / 2 with hr₂
  have hm0 : 0 < min (min r₀ r) 1 := lt_min (lt_min hr₀ hr) one_pos
  have hr₂0 : 0 < r₂ := by positivity
  have hr₂a : r₂ < r₀ := by
    have := (min_le_left (min r₀ r) 1).trans (min_le_left r₀ r); linarith
  have hr₂b : r₂ < r := by
    have := (min_le_left (min r₀ r) 1).trans (min_le_right r₀ r); linarith
  have hr₂c : r₂ ≤ 1 := by have := min_le_right (min r₀ r) 1; linarith
  set s₁ := -Real.log r₂ / (2 * Real.pi) with hs₁
  have hs₁e : Real.exp (-(2 * Real.pi) * s₁) = r₂ := by
    rw [hs₁, show -(2 * Real.pi) * (-Real.log r₂ / (2 * Real.pi)) = Real.log r₂ by field_simp,
      Real.exp_log hr₂0]
  set a := -Real.log r / (2 * Real.pi) with ha
  have hae : Real.exp (-(2 * Real.pi) * a) = r := by
    rw [ha, show -(2 * Real.pi) * (-Real.log r / (2 * Real.pi)) = Real.log r by field_simp,
      Real.exp_log hr]
  have hlt : ∀ s s' : ℝ, Real.exp (-(2 * Real.pi) * s) < Real.exp (-(2 * Real.pi) * s') ↔ s' < s :=
    fun s s' => by rw [Real.exp_lt_exp]; constructor <;> intro h <;> nlinarith
  have hle : ∀ s s' : ℝ, Real.exp (-(2 * Real.pi) * s) ≤ Real.exp (-(2 * Real.pi) * s') ↔ s' ≤ s :=
    fun s s' => by rw [Real.exp_le_exp]; constructor <;> intro h <;> nlinarith
  have has₁ : a < s₁ := by rw [← hlt, hae, hs₁e]; exact hr₂b
  set w : ℂ → Q := fun ζ => u (cylMap ζ) with hw
  have hOp := isOpen_puncturedBall r
  have hmaps : ∀ ζ : ℂ, a < ζ.re → cylMap ζ ∈ ball (0 : ℂ) r \ {0} := fun ζ hζ => by
    refine ⟨?_, cylMap_ne_zero ζ⟩
    rw [mem_ball_zero_iff, norm_cylMap, ← hae, hlt]; exact hζ
  have hper : IsPeriodicMap w := fun ζ => by simp only [hw, cylMap_add_I]
  have hderiv : ∀ ζ, ‖deriv cylMap ζ‖ = 2 * Real.pi * ‖cylMap ζ‖ := fun ζ => by
    rw [(hasDerivAt_cylMap ζ).deriv, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hdens : ∀ ζ : ℂ, a < ζ.re → Real.sqrt (energyDensity om J w ζ) =
      2 * Real.pi * ‖cylMap ζ‖ * Real.sqrt (energyDensity om J u (cylMap ζ)) := fun ζ hζ => by
    rw [hw, sqrt_energyDensity_comp_hol hu hOp (hasDerivAt_cylMap ζ).differentiableAt (hmaps ζ hζ),
      hderiv]
  have hsmall : ∀ ζ : ℂ, s₁ ≤ ζ.re → Real.sqrt (energyDensity om J w ζ) ≤ η₀ := fun ζ hζ => by
    have h3 : ‖cylMap ζ‖ ≤ r₂ := by rw [norm_cylMap, ← hs₁e, hle]; exact hζ
    have h4 := h2 (show cylMap ζ ∈ ball (0 : ℂ) r₀ ∩ {0}ᶜ from
      ⟨by rw [mem_ball_zero_iff]; linarith, cylMap_ne_zero ζ⟩)
    rw [mem_ofPred_eq, lt_div_iff₀ (by positivity)] at h4
    rw [hdens ζ (has₁.trans_le hζ)]
    linarith
  obtain ⟨q, hq, hst⟩ := Λ.exists_start (w (pt s₁ 0))
  have key : ∀ ζ : ℂ, s₁ ≤ ζ.re → w ζ ∈ Λ.inner q ∧ Real.sqrt (energyDensity om J w ζ) ≤
      C * η₀ * Real.exp (-(3 * Real.pi / 2 * (ζ.re - s₁))) := fun ζ hζ => by
    have hol : IsJHol J w {z | a < z.re ∧ z.re < 2 * ζ.re - s₁ + 1} :=
      hu.comp_hol hOp (isOpen_strip _ _)
        (fun z _ => (hasDerivAt_cylMap z).differentiableAt.differentiableWithinAt)
        fun z hz => hmaps z hz.1
    have h5 := hdec w a (2 * ζ.re - s₁ + 1) s₁ (2 * ζ.re - s₁) 0 η₀ q hol hper has₁ (by linarith)
      (by linarith) hq hst hη₀.le le_rfl (fun z hz => hsmall z hz.1) ζ ⟨hζ, by linarith⟩
    rwa [show 2 * ζ.re - s₁ - ζ.re = ζ.re - s₁ by ring, min_self] at h5
  set D := C * η₀ * Real.exp (3 * Real.pi / 2 * s₁) / (2 * Real.pi) with hD
  refine ⟨q, hq, r₂, D, hr₂0, hr₂c, hr₂b.le, by positivity, fun z hz => ?_⟩
  obtain ⟨ζ, hζ, hζn⟩ := exists_cylMap_eq (z := z) hz.2
  have hzn : ‖z‖ < r₂ := by simpa using hz.1
  have hζs : s₁ ≤ ζ.re := by rw [← hle, hs₁e, ← hζn]; exact hzn.le
  obtain ⟨h5, h6⟩ := key ζ hζs
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz.2
  rw [hdens ζ (has₁.trans_le hζs), hζ] at h6
  simp only [hw, hζ] at h5
  refine ⟨h5, ?_⟩
  have h7 : Real.exp (-(3 * Real.pi / 2 * (ζ.re - s₁))) =
      Real.exp (3 * Real.pi / 2 * s₁) * (‖z‖ * ‖z‖ ^ (-(1 / 4) : ℝ)) := by
    rw [hζn, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [h7] at h6
  have h8 : 2 * Real.pi * ‖z‖ * Real.sqrt (energyDensity om J u z) ≤
      2 * Real.pi * ‖z‖ * (D * ‖z‖ ^ (-(1 / 4) : ℝ)) := by
    refine h6.trans (le_of_eq ?_)
    rw [hD]; field_simp
  exact le_of_mul_le_mul_left h8 (by positivity)

/-! ## 3. The extension -/

/-- A smooth map on a disc which is a local curve away from the centre is a local curve. -/
lemma isLocalCurve_of_punctured {Jc : E → E →L[ℝ] E} {W : Set E} (hW : IsOpen W)
    (hJc : ContinuousOn Jc W) {f : ℂ → E} {r : ℝ} (hr : 0 < r) (hf : ContDiffOn ℝ ∞ f (ball 0 r))
    (hm : f 0 ∈ W) (h : ∀ z ∈ ball (0 : ℂ) r \ {0}, fderiv ℝ f z Complex.I =
      Jc (f z) (fderiv ℝ f z 1)) : IsLocalCurve Jc (ball 0 r) f := by
  refine ⟨hf, fun z hz => ?_⟩
  by_cases hz0 : z = 0
  swap; · exact h z ⟨hz, hz0⟩
  subst hz0
  have hnhds : ball (0 : ℂ) r ∈ 𝓝 0 := ball_mem_nhds 0 hr
  have hfc : ContinuousAt f 0 := hf.continuousOn.continuousAt hnhds
  have hdc : ContinuousAt (fderiv ℝ f) 0 :=
    (hf.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt hnhds
  have hJ0 : ContinuousAt Jc (f 0) := hJc.continuousAt (hW.mem_nhds hm)
  have h1 : Tendsto (fun z => fderiv ℝ f z Complex.I) (𝓝[≠] 0) (𝓝 (fderiv ℝ f 0 Complex.I)) :=
    (hdc.clm_apply continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z => Jc (f z) (fderiv ℝ f z 1)) (𝓝[≠] 0)
      (𝓝 (Jc (f 0) (fderiv ℝ f 0 1))) :=
    ((ContinuousAt.comp (f := f) (g := Jc) hJ0 hfc).clm_apply
      (hdc.clm_apply continuousAt_const)).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [mem_nhdsWithin_of_mem_nhds hnhds, self_mem_nhdsWithin] with z hz hz0
  exact h z ⟨hz, hz0⟩

/-- **The extension**, under the hypothesis `|z| |du(z)| → 0`. -/
theorem exists_extension_of_tendsto [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    {u : ℂ → Q} {r : ℝ} (hr : 0 < r) (hu : IsJHol J u (ball 0 r \ {0}))
    (h0 : Tendsto (fun z : ℂ => ‖z‖ * Real.sqrt (energyDensity om J u z)) (𝓝[≠] 0) (𝓝 0)) :
    ∃ x : Q, Tendsto u (𝓝[≠] 0) (𝓝 x) ∧ IsJHol J (Function.update u 0 x) (ball 0 r) := by
  obtain ⟨Λ⟩ := exists_actionCover (om := om) (J := J) hJ.isTame
  obtain ⟨q, hq, r₁, C, hr₁, hr₁1, hr₁r, hC, hb⟩ := exists_pointwise_bound Λ hJ hr hu h0
  have hM := Λ.M_pos
  set e := chartAt E q with he
  have hdom := (Λ.dom q hq).dom
  have hhalf := (Λ.dom q hq).half_sub
  have hO₁ := isOpen_puncturedBall r₁
  have hsub : ball (0 : ℂ) r₁ \ {0} ⊆ ball 0 r \ {0} := fun z hz =>
    ⟨ball_subset_ball hr₁r hz.1, hz.2⟩
  have hsrc : MapsTo u (ball 0 r₁ \ {0}) e.source := fun z hz => (hb z hz).1.1
  have hloc := (hu.mono hsub).isLocalCurve hO₁ hsrc
  have hmK : MapsTo (chartRead (E := E) q u) (ball 0 r₁ \ {0})
      (closedBall (chartAt E q q) (Λ.R q / 2)) := fun z hz => HolCover.mem_half hq (hb z hz).1
  set v := frameVec (chartJ J q) (chartAt E q q) (chartRead (E := E) q u) with hv
  obtain ⟨B, hB0, hB⟩ := exists_frameQuad_bound hdom (isCompact_closedBall _ _) hhalf
  have hvb : ∀ z ∈ ball (0 : ℂ) r₁ \ {0}, ‖v z‖ ≤ Λ.M * C * ‖z‖ ^ (-(1 / 4) : ℝ) := fun z hz => by
    refine ((HolCover.frameVec_compare hq (isOpen_puncturedBall r) hu (hsub hz) (hsrc hz)
      (hmK hz)).1).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb z hz).2 hM.le
  have hpow : ∀ z ∈ ball (0 : ℂ) r₁ \ {0},
      (‖z‖ ^ (-(1 / 4) : ℝ)) ^ 2 = ‖z‖ ^ (-(1 / 2) : ℝ) ∧
      ‖z‖ ^ (-(1 / 4) : ℝ) ≤ ‖z‖ ^ (-(1 / 2) : ℝ) := fun z hz => by
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz.2
    have hz1 : ‖z‖ ≤ 1 := by
      have : ‖z‖ < r₁ := by simpa using hz.1
      linarith
    refine ⟨?_, Real.rpow_le_rpow_of_exponent_ge hz0 hz1 (by norm_num)⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le]; norm_num
  set A := Λ.M * C + B * (Λ.M * C) ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨B', -, hB'⟩ := exists_bound_of_singular hdom.sq₀ (f := v) (r' := r₁ / 2) (r := r₁)
    (A := A) (a := 1 / 2) (by linarith) (by norm_num) (by norm_num) hA0
    ((hloc.contDiffOn_frameVec hdom hO₁ fun z hz => hhalf (hmK hz)).of_le (by simp))
    (fun z hz => by
      refine (hvb z hz).trans ?_
      have h1 := (hpow z hz).2
      have h2 : 0 ≤ ‖z‖ ^ (-(1 / 2) : ℝ) := by positivity
      refine mul_le_mul ?_ h1 (by positivity) hA0
      rw [hA]; linarith [show 0 ≤ B * (Λ.M * C) ^ 2 by positivity])
    (fun z hz => by
      rw [hloc.dbar_frameVec hdom hO₁ (fun z hz => hhalf (hmK hz)) hz, norm_smul]
      have h1 := hB _ (hmK hz) (v z)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hvb z hz) 2
      rw [mul_pow, (hpow z hz).1] at h2
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hB0)
      have h4 : 0 ≤ ‖z‖ ^ (-(1 / 2) : ℝ) := by positivity
      have h5 : ‖(1 / 2 : ℝ)‖ ≤ 1 := by norm_num
      refine (mul_le_of_le_one_left (norm_nonneg _) h5).trans (h3.trans ?_)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ h4
      rw [hA]; linarith [show 0 ≤ Λ.M * C by positivity])
  have hr₂ : 0 < r₁ / 2 := by linarith
  have hsub2 : ball (0 : ℂ) (r₁ / 2) \ {0} ⊆ ball 0 r₁ \ {0} := fun z hz =>
    ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  obtain ⟨y, hyK, hy, hsm⟩ := exists_curve_extension hdom (isCompact_closedBall _ _) hhalf hr₂
    (f := chartRead (E := E) q u) ⟨hloc.smooth.mono hsub2, fun z hz => hloc.holo z (hsub2 hz)⟩
    (hmK.mono_left hsub2) hB'
  have hyt : y ∈ e.target := (Λ.dom q hq).sub (hhalf hyK)
  set F := Function.update (chartRead (E := E) q u) 0 y with hF
  have hFz : ∀ z : ℂ, z ≠ 0 → F z = e (u z) := fun z hz => Function.update_of_ne hz _ _
  have hFn : ∀ z : ℂ, z ≠ 0 → F =ᶠ[𝓝 z] chartRead (E := E) q u := fun z hz => by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw using hFz w hw
  have hF0 : F 0 = y := Function.update_self _ _ _
  have hFl : IsLocalCurve (chartJ J q) (ball 0 (r₁ / 2)) F := by
    refine isLocalCurve_of_punctured e.open_target (contDiffOn_chartJ J q).continuousOn hr₂ hsm
      (hF0 ▸ hyt) fun z hz => ?_
    rw [(hFn z hz.2).fderiv_eq, (hFn z hz.2).self_of_nhds]
    exact hloc.holo z (hsub2 hz)
  have hFt : MapsTo F (ball 0 (r₁ / 2)) e.target := fun z hz => by
    by_cases hz0 : z = 0
    · rw [hz0, hF0]; exact hyt
    · rw [hFz z hz0]; exact e.map_source (hsrc (hsub2 ⟨hz, hz0⟩))
  have hext := isJHol_of_isLocalCurve isOpen_ball hFl hFt
  refine ⟨e.symm y, ?_, isJHol_of_local fun z hz => ?_⟩
  · refine ((e.continuousAt_symm hyt).tendsto.comp hy).congr' ?_
    have hn : ball (0 : ℂ) r₁ ∈ 𝓝[≠] (0 : ℂ) := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr₁)
    filter_upwards [hn, self_mem_nhdsWithin] with z hz hz0
    exact e.left_inv (hsrc ⟨hz, hz0⟩)
  · by_cases hz0 : z = 0
    · subst hz0
      refine ⟨ball 0 (r₁ / 2), isOpen_ball, mem_ball_self hr₂, hext.congr isOpen_ball
        fun w hw => ?_⟩
      by_cases hw0 : w = 0
      · subst hw0; simp only [Function.update_self, hF0]; rfl
      · rw [Function.update_of_ne hw0]
        change _ = e.symm (F w)
        rw [hFz w hw0, e.left_inv (hsrc (hsub2 ⟨hw, hw0⟩))]
    · exact ⟨ball 0 r \ {0}, isOpen_puncturedBall r, ⟨hz, hz0⟩,
        hu.congr (isOpen_puncturedBall r) fun w hw => Function.update_of_ne hw.2 _ _⟩

/-! ## 4. Finite energy -/

/-- The mean value inequality on the disc of radius `|z|/2` around `z`. -/
lemma norm_mul_sqrt_le {ε₀ C₀ : ℝ} (hC₀ : 0 < C₀)
    (hmv : ∀ (u : ℂ → Q) (c : ℂ) (r : ℝ), 0 < r → IsJHol J u (ball c r) →
      energy om J u (ball c r) < ENNReal.ofReal ε₀ →
      energyDensity om J u c ≤ C₀ * (energy om J u (ball c r)).toReal / r ^ 2)
    {u : ℂ → Q} {z : ℂ} (hz : z ≠ 0) (hu : IsJHol J u (ball z (‖z‖ / 2))) {T : ℝ≥0∞} {ε : ℝ}
    (hε : 0 < ε) (hT : energy om J u (ball z (‖z‖ / 2)) ≤ T) (h1 : T < ENNReal.ofReal ε₀)
    (h2 : T < ENNReal.ofReal (ε ^ 2 / (4 * C₀))) :
    ‖z‖ * Real.sqrt (energyDensity om J u z) < ε := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h3 := hmv u z (‖z‖ / 2) (by positivity) hu (hT.trans_lt h1)
  have hlt := hT.trans_lt h2
  have h4 : (energy om J u (ball z (‖z‖ / 2))).toReal < ε ^ 2 / (4 * C₀) :=
    (ENNReal.lt_ofReal_iff_toReal_lt (hlt.trans ENNReal.ofReal_lt_top).ne).1 hlt
  rw [le_div_iff₀ (by positivity)] at h3
  rw [lt_div_iff₀ (by positivity)] at h4
  have h5 : ‖z‖ ^ 2 * energyDensity om J u z < ε ^ 2 := by nlinarith
  rw [← Real.sqrt_sq hz0.le, ← Real.sqrt_mul (by positivity), Real.sqrt_lt' hε]
  exact h5

/-- **Removable singularities.**  Let `(Q, ω)` be a closed symplectic manifold with a compatible
smooth almost complex structure `J`.  A `J`-holomorphic map of finite energy on the punctured disc
extends to a `J`-holomorphic map of the disc. -/
theorem removable_singularity [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    {u : ℂ → Q} {r : ℝ} (hr : 0 < r) (hu : IsJHol J u (ball 0 r \ {0}))
    (hE : energy om J u (ball 0 r \ {0}) ≠ ⊤) :
    ∃ x : Q, Tendsto u (𝓝[≠] 0) (𝓝 x) ∧ IsJHol J (Function.update u 0 x) (ball 0 r) := by
  refine exists_extension_of_tendsto (om := om) hJ hr hu ?_
  obtain ⟨ε₀, C₀, hε₀, hC₀, hmv⟩ := exists_mean_value_inequality hJ.isTame
  -- the energy of small punctured discs
  have h1 : Tendsto (fun ρ : ℝ => energy om J u (ball 0 ρ ∩ (ball 0 r \ {0}))) (𝓝 0) (𝓝 0) := by
    have h2 : Tendsto (fun ρ : ℝ => (volume.restrict (ball (0 : ℂ) r \ {0})) (ball 0 ρ)) (𝓝 0)
        (𝓝 0) := by
      have h3 : Tendsto (fun ρ : ℝ => volume (ball (0 : ℂ) ρ)) (𝓝 0) (𝓝 0) := by
        simp only [Complex.volume_ball]
        have h4 : Tendsto (fun ρ : ℝ => ENNReal.ofReal ρ ^ 2 * NNReal.pi) (𝓝 0)
            (𝓝 (ENNReal.ofReal 0 ^ 2 * NNReal.pi)) :=
          ENNReal.Tendsto.mul_const (((ENNReal.continuous_pow 2).tendsto _).comp
            (ENNReal.continuous_ofReal.tendsto 0))
            (Or.inr ENNReal.coe_ne_top)
        simpa using h4
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
        (fun _ => zero_le) fun ρ => Measure.restrict_apply_le _ _
    have h5 := tendsto_setLIntegral_zero (μ := volume.restrict (ball (0 : ℂ) r \ {0}))
      (f := fun z => ENNReal.ofReal (energyDensity om J u z)) hE h2
    refine h5.congr fun ρ => ?_
    rw [Measure.restrict_restrict isOpen_ball.measurableSet]
    rfl
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h6 := (h1.eventually_lt_const (ENNReal.ofReal_pos.2 hε₀)).and
    (h1.eventually_lt_const (ENNReal.ofReal_pos.2 (by positivity : 0 < ε ^ 2 / (4 * C₀))))
  obtain ⟨ρ, hρ, h7⟩ := Metric.eventually_nhds_iff.1 h6
  have hmin : 0 < min (ρ / 4) (r / 2) := by positivity
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hmin), self_mem_nhdsWithin]
    with z hz hz0
  have hz0' : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hzn : ‖z‖ < min (ρ / 4) (r / 2) := by simpa using hz
  have hza := hzn.trans_le (min_le_left _ _)
  have hzb := hzn.trans_le (min_le_right _ _)
  have hsub : ball z (‖z‖ / 2) ⊆ ball 0 (2 * ‖z‖) ∩ (ball 0 r \ {0}) := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    have h8 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
    have h9 : ‖z‖ ≤ ‖w - z‖ + ‖w‖ := by
      have := norm_sub_le w (w - z); rw [sub_sub_cancel] at this; linarith
    refine ⟨by rw [mem_ball_zero_iff]; linarith, by rw [mem_ball_zero_iff]; linarith, ?_⟩
    rintro rfl
    rw [norm_zero] at h9; linarith
  have h10 := h7 (y := 2 * ‖z‖) (by
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]; linarith)
  have h11 := norm_mul_sqrt_le hC₀ hmv hz0 (hu.mono (hsub.trans inter_subset_right)) hε
    (energy_mono u hsub) h10.1 h10.2
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  exact h11

/-- **`J`-holomorphic planes of finite energy extend to spheres**: the map `z ↦ u(1/z)` extends over
`0`. -/
theorem removable_singularity_at_infinity [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    {u : ℂ → Q} (hu : IsJHol J u univ) (hE : energy om J u univ ≠ ⊤) :
    ∃ x : Q, Tendsto u (cocompact ℂ) (𝓝 x) ∧
      IsJHol J (Function.update (fun z => u z⁻¹) 0 x) univ := by
  obtain ⟨ε₀, C₀, hε₀, hC₀, hmv⟩ := exists_mean_value_inequality hJ.isTame
  have hv : IsJHol J (fun z => u z⁻¹) {0}ᶜ :=
    hu.comp_hol isOpen_univ isOpen_compl_singleton
      (fun z hz => (differentiableAt_inv hz).differentiableWithinAt) fun _ _ => mem_univ _
  -- the energy near infinity
  have h1 : Tendsto (fun n : ℕ => energy om J u {w : ℂ | (n : ℝ) ≤ ‖w‖}) atTop (𝓝 0) := by
    set ν := volume.withDensity fun z => ENNReal.ofReal (energyDensity om J u z) with hν
    have hms : ∀ n : ℕ, MeasurableSet {w : ℂ | (n : ℝ) ≤ ‖w‖} := fun n =>
      (isClosed_le continuous_const continuous_norm).measurableSet
    have h2 := tendsto_measure_iInter_atTop (μ := ν) (s := fun n : ℕ => {w : ℂ | (n : ℝ) ≤ ‖w‖})
      (fun n => (hms n).nullMeasurableSet)
      (fun m n hmn w (hw : (n : ℝ) ≤ ‖w‖) => (Nat.cast_le.2 hmn).trans hw)
      ⟨0, by
        rw [hν, withDensity_apply _ (hms 0)]
        exact ne_top_of_le_ne_top hE (energy_mono u (subset_univ _))⟩
    have h3 : (⋂ n : ℕ, {w : ℂ | (n : ℝ) ≤ ‖w‖}) = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt ‖w‖
      exact absurd (mem_iInter.1 hw n) (not_le.2 hn)
    rw [h3, measure_empty] at h2
    refine h2.congr fun n => ?_
    rw [Function.comp, hν, withDensity_apply _ (hms n)]
    rfl
  have h0 : Tendsto (fun z : ℂ => ‖z‖ * Real.sqrt (energyDensity om J (fun z => u z⁻¹) z))
      (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, h6, h7⟩ := ((h1.eventually_lt_const (ENNReal.ofReal_pos.2 hε₀)).and
      (h1.eventually_lt_const (ENNReal.ofReal_pos.2
        (by positivity : 0 < ε ^ 2 / (4 * C₀))))).exists
    have hmin : (0 : ℝ) < 1 / (2 * (n + 1)) := by positivity
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hmin), self_mem_nhdsWithin]
      with z hz hz0
    have hz0' : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hzn : ‖z‖ < 1 / (2 * (n + 1)) := by simpa using hz
    have hzi : (z⁻¹ : ℂ) ≠ 0 := inv_ne_zero hz0
    have hzin : 2 * ((n : ℝ) + 1) < ‖z⁻¹‖ := by
      rw [norm_inv, lt_inv_comm₀ (by positivity) hz0', ← one_div]; exact hzn
    have hsub : ball z⁻¹ (‖z⁻¹‖ / 2) ⊆ {w : ℂ | (n : ℝ) ≤ ‖w‖} := fun w hw => by
      rw [mem_ball, dist_eq_norm] at hw
      have h9 : ‖z⁻¹‖ ≤ ‖w - z⁻¹‖ + ‖w‖ := by
        have := norm_sub_le w (w - z⁻¹); rw [sub_sub_cancel] at this; linarith
      change (n : ℝ) ≤ ‖w‖
      linarith
    have h11 := norm_mul_sqrt_le hC₀ hmv hzi (hu.mono (subset_univ _)) hε
      (energy_mono u hsub) h6 h7
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity),
      sqrt_energyDensity_comp_hol hu isOpen_univ (differentiableAt_inv hz0) (mem_univ _)]
    refine lt_of_eq_of_lt ?_ h11
    rw [deriv_inv, norm_neg, norm_inv, norm_inv, norm_pow]
    field_simp
  obtain ⟨x, hx, hxu⟩ := exists_extension_of_tendsto (om := om) hJ one_pos
    (hv.mono fun z hz => hz.2) h0
  refine ⟨x, ?_, isJHol_of_local fun z _ => ?_⟩
  · have h2 := hx.comp (tendsto_inv₀_cobounded' (α := ℂ))
    rw [← cobounded_eq_cocompact]
    simpa [Function.comp_def] using h2
  · by_cases hz0 : z = 0
    · exact ⟨ball 0 1, isOpen_ball, by rw [hz0]; exact mem_ball_self one_pos, hxu⟩
    · exact ⟨{0}ᶜ, isOpen_compl_singleton, hz0,
        hv.congr isOpen_compl_singleton fun w hw => Function.update_of_ne hw _ _⟩

end GWMemoir.General
