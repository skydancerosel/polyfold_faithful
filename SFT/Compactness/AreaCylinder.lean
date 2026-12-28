import SFT.Compactness.AreaMeasure
import SFT.Compactness.CylinderPoints
import SFT.Compactness.SmallAreaLoops

/-!
# The area of a cylinder in a building

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.3, 5.7 and 10.2.3.

* `planeOm_comp_exp`: the density of `w^*ω` in the coordinate `ζ` with `z = e^{-2π ζ}`.
* **`IsCurveBuilding.areaMeasure_polar`**: the area of the part `I × S¹` of a holomorphic cylinder in a building is the integral of the density `ω(u_s, u_t)` over `I × (0, 1]`.
* `IsCurveBuilding.lintegral_cylOm_le_window`: the form used for the windows of `exists_points_meeting_large_cylinders` and of `exists_loops_near`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Compactness

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [T2Space Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-! ## 1. The change of the coordinate -/

/-- The map `ζ ↦ e^{-2π ζ}`. -/
def expC (ζ : ℂ) : ℂ := Complex.exp (-2 * Real.pi * ζ)

theorem expC_eq (ζ : ℂ) : expC ζ = expPolar (ζ.re, ζ.im) := (expPolar_eq_exp ζ).symm

theorem hasDerivAt_expC (ζ : ℂ) : HasDerivAt expC (expC ζ * (-2 * Real.pi)) ζ := by
  have h := ((hasDerivAt_id ζ).const_mul (-2 * (Real.pi : ℂ))).cexp
  rw [mul_one] at h; exact h

theorem expC_injOn : InjOn expC {ζ : ℂ | ζ.im ∈ Ioc (0 : ℝ) 1} := fun ζ h1 ζ' h2 h => by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h3 : ζ = ζ' - m * Complex.I := by
    have : (-2 * Real.pi : ℂ) * (ζ - ζ' + m * Complex.I) = 0 := by linear_combination hm
    have h4 := (mul_eq_zero.1 this).resolve_left (mul_ne_zero (by norm_num) hπ)
    linear_combination h4
  have h4 : ζ.im = ζ'.im - m := by rw [h3]; simp
  have h5 : m = 0 := by
    have a1 : (m : ℝ) < 1 := by linarith [h1.1, h2.2]
    have a2 : (-1 : ℝ) < m := by linarith [h1.2, h2.1]
    have a3 : m < 1 := by exact_mod_cast a1
    have a4 : -1 < m := by exact_mod_cast a2
    omega
  rw [h3, h5]; simp

private theorem det_mul (c : ℂ) : (c • (1 : ℂ →L[ℝ] ℂ)).det = ‖c‖ ^ 2 := by
  have h : ((c • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = LinearMap.mulLeft ℝ c := rfl
  rw [ContinuousLinearMap.det, h, ← Complex.normSq_eq_norm_sq, ← Algebra.norm_complex_apply]
  rfl

private theorem alt_mul (B : E [⋀^Fin 2]→L[ℝ] ℝ) (D : ℂ →L[ℝ] E) (c : ℂ) : B ![D (c * 1), D (c * Complex.I)] = ‖c‖ ^ 2 * B ![D 1, D Complex.I] := by
  have h4 : c * 1 = c.re • (1 : ℂ) + c.im • Complex.I := by apply Complex.ext <;> simp
  have h5 : c * Complex.I = (-c.im) • (1 : ℂ) + c.re • Complex.I := by apply Complex.ext <;> simp
  have h6 : ∀ x : E, twoL E B x x = 0 := fun x => by
    have := two_swap B x x
    rw [← twoL_apply] at this; linarith
  have h7 : twoL E B (D Complex.I) (D 1) = -twoL E B (D 1) (D Complex.I) := by rw [twoL_apply, twoL_apply]; exact two_swap _ _ _
  rw [h4, h5, ← twoL_apply, ← twoL_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, h6, h7, smul_eq_mul]
  ring

/-- **The density in the coordinate `ζ`** is multiplied by `|dz/dζ|²`. -/
theorem planeOm_comp_exp (om : Form E Q 2) {w : ℂ → Q} {ζ : ℂ} (hw : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) w (expC ζ)) :
    planeOm om (fun ζ => w (expC ζ)) ζ = ‖expC ζ * (-2 * Real.pi)‖ ^ 2 * planeOm om w (expC ζ) := by
  set c : ℂ := expC ζ * (-2 * Real.pi) with hc
  obtain ⟨D, hD⟩ : ∃ D : ℂ →L[ℝ] E, D = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) w (expC ζ) := ⟨_, rfl⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) w (expC ζ) D := hD ▸ hw.hasMFDerivAt
  have h2 := (h1.comp ζ (hasDerivAt_expC ζ).complexToReal_fderiv.hasMFDerivAt).mfderiv
  have h3 : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => w (expC ζ)) ζ : ℂ →L[ℝ] E) v = D (c * v) := fun v => congrArg (fun L : ℂ →L[ℝ] E => L v) h2
  rw [planeOm, planeOm, h3, h3, ← hD]
  exact alt_mul (om (w (expC ζ))) D c

/-! ## 2. The area of a cylinder -/

/-- The density `cylOm` in the coordinate `s + i t`. -/
theorem cylOm_eq_planeOm {u : ℝ × ℝ → Q} {ζ : ℂ} (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u (ζ.re, ζ.im)) : cylOm H u (ζ.re, ζ.im) = planeOm H.om (fun ζ => u (ζ.re, ζ.im)) ζ := by
  have h1 := ((hasMFDerivAt_dPl hu).comp ζ (cylL.hasFDerivAt (x := ζ)).hasMFDerivAt).mfderiv
  have h2 : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ : ℂ => u (ζ.re, ζ.im)) ζ : ℂ →L[ℝ] E) v = dPl (E := E) u (ζ.re, ζ.im) (cylL v) := fun v => congrArg (fun L : ℂ →L[ℝ] E => L v) h1
  rw [planeOm, h2, h2]; rfl

namespace BuildingData

variable [CompactSpace Q] {X : NodedSurface} [MeasurableSpace X.S] [BorelSpace X.S] {B : BuildingData H X}

/-- **The area of a part of a holomorphic cylinder** which avoids the punctures. -/
theorem IsCurveBuilding.areaMeasure_polar (h : B.IsCurveBuilding J) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart X.j φ) {I : Set ℝ} (hI : MeasurableSet I)
    (hIt : ∀ p : ℝ × ℝ, p.1 ∈ I → expPolar p ∈ φ.target ∧ X.polar φ p ∉ B.punct) :
    B.areaMeasure (X.polar φ '' (I ×ˢ univ)) = ∫⁻ p in I ×ˢ Ioc (0 : ℝ) 1, ENNReal.ofReal (cylOm H (fun p => B.u (X.polar φ p)) p) := by
  set S : Set ℂ := {ζ | ζ.re ∈ I ∧ ζ.im ∈ Ioc (0 : ℝ) 1} with hS
  have hSm : MeasurableSet S := (Complex.measurable_re hI).inter (Complex.measurable_im measurableSet_Ioc)
  have hin : ∀ ζ ∈ S, expC ζ ∈ φ.target ∧ φ.symm (expC ζ) ∉ B.punct := fun ζ hζ => by
    have := hIt (ζ.re, ζ.im) hζ.1
    rw [expC_eq]; exact this
  have himg : X.polar φ '' (I ×ˢ univ) = φ.symm '' (expC '' S) := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      -- the angle in `(0, 1]`
      obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ioc (zero_lt_one' ℝ) p.2 0
      rw [zero_add, zsmul_one] at hm
      refine ⟨_, ⟨⟨p.1, p.2 + m⟩, ⟨hp.1, hm⟩, rfl⟩, ?_⟩
      rw [expC_eq]
      have hper : Function.Periodic (fun t => expPolar (p.1, t)) 1 := fun t => expPolar_add_one p.1 t
      have := hper.int_mul m p.2
      rw [mul_one] at this
      exact congrArg φ.symm this
    · rintro ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
      exact ⟨(ζ.re, ζ.im), ⟨hζ.1, mem_univ _⟩, congrArg φ.symm (expC_eq ζ).symm⟩
  have hinj : InjOn expC S := expC_injOn.mono fun ζ hζ => hζ.2
  have hd : ∀ ζ ∈ S, HasFDerivWithinAt expC ((expC ζ * (-2 * Real.pi)) • (1 : ℂ →L[ℝ] ℂ)) S ζ := fun ζ _ => (hasDerivAt_expC ζ).complexToReal_fderiv.hasFDerivWithinAt
  have hEm : MeasurableSet (expC '' S) := measurable_image_of_fderivWithin hSm hd hinj
  have hu : ∀ ζ ∈ S, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z => B.u (φ.symm z)) (expC ζ) := fun ζ hζ =>
    ((h.smooth_u _ (hin ζ hζ).2).comp _ (hφ.smooth_symm _ (hin ζ hζ).1)).mdifferentiableAt (by simp)
  rw [himg, h.areaMeasure_image hφ hEm (by rintro _ ⟨ζ, hζ, rfl⟩; exact (hin ζ hζ).1), lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm hd hinj]
  -- the coordinates `(s, t)`
  have h1 := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding (fun p => ENNReal.ofReal (cylOm H (fun p => B.u (X.polar φ p)) p)) (I ×ˢ Ioc (0 : ℝ) 1)
  rw [← h1]
  refine setLIntegral_congr_fun hSm fun ζ hζ => ?_
  change ENNReal.ofReal |_| * ENNReal.ofReal _ = ENNReal.ofReal (cylOm H _ (ζ.re, ζ.im))
  rw [det_mul, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _), ← planeOm_comp_exp H.om (hu ζ hζ)]
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => expPolar p) ((((expC ζ * (-2 * Real.pi)) • (1 : ℂ →L[ℝ] ℂ))).comp (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) (ζ.re, ζ.im) := by
    have a1 := (hasDerivAt_expC ζ).complexToReal_fderiv
    have a2 : HasFDerivAt (fun p : ℝ × ℝ => (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) p) (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) (ζ.re, ζ.im) := ContinuousLinearMap.hasFDerivAt _
    have a3 := HasFDerivAt.comp (g := expC) (ζ.re, ζ.im) a1 a2
    refine a3.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    exact (expC_eq (Complex.equivRealProdCLM.symm p)).symm
  have h3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun p => B.u (X.polar φ p)) (ζ.re, ζ.im) := by
    have a1 := hu ζ hζ
    rw [expC_eq] at a1
    exact MDifferentiableAt.comp (g := fun z => B.u (φ.symm z)) (ζ.re, ζ.im) a1 h2.differentiableAt.mdifferentiableAt
  rw [cylOm_eq_planeOm h3]
  congr 2
  funext ζ'
  exact congrArg (fun z => B.u (φ.symm z)) (expC_eq ζ')

/-- **The windows**: if the area of the window `{|s - s₀| ≤ L}` is less than `ħ`, then so is the integral over the open window in `exists_loops_near`. -/
theorem IsCurveBuilding.lintegral_cylOm_le_window (h : B.IsCurveBuilding J) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart X.j φ) {s₀ L : ℝ}
    (hIt : ∀ p : ℝ × ℝ, |p.1 - s₀| < L → expPolar p ∈ φ.target ∧ X.polar φ p ∉ B.punct) :
    ∫⁻ p in Ioo (s₀ - L) (s₀ + L) ×ˢ Ioc (0 : ℝ) 1, ENNReal.ofReal (cylOm H (fun p => B.u (X.polar φ p)) p) ≤ B.areaMeasure (X.polar φ '' {p | |p.1 - s₀| ≤ L}) := by
  have hI : ∀ s, s ∈ Ioo (s₀ - L) (s₀ + L) ↔ |s - s₀| < L := fun s => by rw [abs_lt]; exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  rw [← h.areaMeasure_polar hφ measurableSet_Ioo fun p hp => hIt p ((hI _).1 hp)]
  exact measure_mono (image_mono fun p hp => ((hI _).1 hp.1).le)

end BuildingData

end SFT
