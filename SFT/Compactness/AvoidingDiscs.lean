import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.Complex

/-!
# Embedded discs which avoid a net of points

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.1, Lemma 10.7.  There pairs of marked points are added where the gradient of a curve is large, and it is used that afterwards the
injectivity radius of the hyperbolic metric is small near them.  Here this is replaced by a statement on embedded discs, which needs no metric on the surface.  The statement and the proof are ours.

`Y` is a Hausdorff space, `e` and `f` are charts of `Y` with values in `ℂ` and holomorphic change of coordinates.  So `e⁻¹` and `f⁻¹` are holomorphic embeddings of open sets of `ℂ` in a Riemann surface.  Let the disc `f⁻¹(𝔻)` avoid finitely many points
`e⁻¹(q)`, `q ∈ N`.

* `exists_short_arcs`: among the circles about a point there is one on which the part which an injective holomorphic map sends to a given disc has a short image; the proof compares lengths and areas.
* `stays_near`: a path with a short image, as long as it is near its first point, stays near this point.
* **`exists_deriv_le_of_avoids`**: if `N` contains a point near `y`, and is not contained in a small disc, then the derivative of `e ∘ f⁻¹` at a point `s` over `y` is at most `C r / (1 - |s|)`.
* **`exists_net_radius`**: if `N` is a fine net in a disc of radius `3r`, and `f⁻¹(D(7/8))` meets the part of radius `r`, then it is contained in a disc of radius `κ r`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped Real ENNReal

noncomputable section

universe u

namespace SFT.Compactness

/-! ## 1. Short arcs -/

/-- The determinant of a complex multiplication. -/
private theorem det_smul_one (c : ℂ) : (c • (1 : ℂ →L[ℝ] ℂ)).det = ‖c‖ ^ 2 := by
  have h : ((c • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ c := by ext; simp
  rw [ContinuousLinearMap.det, h, ← Complex.normSq_eq_norm_sq, ← Algebra.norm_complex_apply]
  rfl

/-- The area of the image of an injective holomorphic map with values in a disc. -/
theorem lintegral_deriv_sq_le {G G' : ℂ → ℂ} {S : Set ℂ} (hS : MeasurableSet S) (hd : ∀ ζ ∈ S, HasDerivAt G (G' ζ) ζ) (hi : InjOn G S) {y : ℂ} {R : ℝ} (hR : 0 ≤ R) (hG : ∀ ζ ∈ S, G ζ ∈ ball y R) :
    ∫⁻ ζ in S, ENNReal.ofReal (‖G' ζ‖ ^ 2) ≤ ENNReal.ofReal (π * R ^ 2) := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS (fun ζ hζ => (hd ζ hζ).complexToReal_fderiv.hasFDerivWithinAt) hi fun _ => 1
  have h2 : ∫⁻ ζ in S, ENNReal.ofReal (‖G' ζ‖ ^ 2) = volume (G '' S) := by
    rw [setLIntegral_one] at h
    rw [h]
    refine setLIntegral_congr_fun hS fun ζ _ => ?_
    rw [det_smul_one, abs_of_nonneg (sq_nonneg _), mul_one]
  rw [h2]
  refine (measure_mono (image_subset_iff.2 fun ζ hζ => hG ζ hζ : G '' S ⊆ ball y R)).trans (le_of_eq ?_)
  rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ← ENNReal.ofReal_pow hR, mul_comm]
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal]; rfl

/-- **A circle with short arcs.**  For every `η > 0` there is `T` such that for all injective holomorphic maps `h : P → D(y, r)` there is a circle about `s` with radius between `e^{-T} D` and `D` on which the part in `P` has an image of length at most `η r`. -/
theorem exists_short_arcs {η : ℝ} (hη : 0 < η) : ∃ T : ℝ, 0 < T ∧ ∀ (P : Set ℂ) (h : ℂ → ℂ) (y s : ℂ) (r D : ℝ), IsOpen P → DifferentiableOn ℂ h P → InjOn h P → 0 < r → (∀ z ∈ P, h z ∈ ball y r) → 0 < D →
    ∃ ρ ∈ Ioo (Real.exp (-T) * D) D, ∫⁻ t in Icc (-π) π, P.indicator (fun z => ENNReal.ofReal (‖deriv h z‖ * ρ)) (s + ρ * Complex.exp (t * Complex.I)) ≤ ENNReal.ofReal (η * r) := by
  have hπ := Real.pi_pos
  set K : ℝ := π / η with hK
  have hK0 : 0 < K := by positivity
  set T : ℝ := 2 * π * K / η with hT
  have hT0 : 0 < T := by positivity
  refine ⟨T, hT0, fun P h y s r D hP hd hi hr hb hD => ?_⟩
  set l := Real.log D with hl
  let E : ℂ → ℂ := fun ζ => s + Complex.exp ζ
  have hE : Continuous E := by fun_prop
  have hdE : ∀ ζ, HasDerivAt E (Complex.exp ζ) ζ := fun ζ => (Complex.hasDerivAt_exp ζ).const_add s
  let R₀ : Set ℂ := Ioo (l - T) l ×ℂ Ioo (-π) π
  let S : Set ℂ := R₀ ∩ E ⁻¹' P
  have hSm : MeasurableSet S := ((isOpen_Ioo.reProdIm isOpen_Ioo).inter (hP.preimage hE)).measurableSet
  let G' : ℂ → ℂ := fun ζ => deriv h (E ζ) * Complex.exp ζ
  have hG : ∀ ζ ∈ S, HasDerivAt (fun ζ => h (E ζ)) (G' ζ) ζ := fun ζ hζ => ((hd.differentiableAt (hP.mem_nhds hζ.2)).hasDerivAt).comp ζ (hdE ζ)
  have hinj : InjOn (fun ζ => h (E ζ)) S := fun ζ hζ ζ' hζ' e =>
    Complex.exp_inj_of_neg_pi_lt_of_le_pi hζ.1.2.1 hζ.1.2.2.le hζ'.1.2.1 hζ'.1.2.2.le (add_left_cancel (hi hζ.2 hζ'.2 e))
  have harea := lintegral_deriv_sq_le hSm hG hinj hr.le fun ζ hζ => hb _ hζ.2
  -- the density on the rectangle
  let g : ℂ → ℝ := P.indicator fun z => ‖deriv h z‖
  have hgm : Measurable g := (measurable_deriv h).norm.indicator hP.measurableSet
  let q : ℂ → ℝ := fun ζ => g (E ζ) * Real.exp ζ.re
  have hq0 : ∀ ζ, 0 ≤ q ζ := fun ζ => mul_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) _) (Real.exp_pos _).le
  have hqm : Measurable q := (hgm.comp hE.measurable).mul (by fun_prop)
  have h1 : ∫⁻ ζ in R₀, ENNReal.ofReal (q ζ ^ 2) ≤ ENNReal.ofReal (π * r ^ 2) := by
    refine le_trans (le_of_eq ?_) harea
    have e1 : ∀ ζ, ENNReal.ofReal (q ζ ^ 2) = (E ⁻¹' P).indicator (fun ζ => ENNReal.ofReal (‖G' ζ‖ ^ 2)) ζ := fun ζ => by
      by_cases hζ : E ζ ∈ P
      · rw [indicator_of_mem (show ζ ∈ E ⁻¹' P from hζ)]; simp only [q, g, indicator_of_mem hζ, G', norm_mul, Complex.norm_exp]
      · rw [indicator_of_notMem (show ζ ∉ E ⁻¹' P from hζ)]; simp only [q, g, indicator_of_notMem hζ]; simp
    simp only [e1]
    rw [setLIntegral_indicator (hP.preimage hE).measurableSet, inter_comm]
  have h2 : ∫⁻ ζ in R₀, ENNReal.ofReal (q ζ ^ 2) = ∫⁻ σ in Ioo (l - T) l, ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (q (σ + t * Complex.I) ^ 2) := by
    have e1 : R₀ = Complex.measurableEquivRealProd ⁻¹' (Ioo (l - T) l ×ˢ Ioo (-π) π) := rfl
    have e2 := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding (fun p : ℝ × ℝ => ENNReal.ofReal (q (p.1 + p.2 * Complex.I) ^ 2)) (Ioo (l - T) l ×ˢ Ioo (-π) π)
    have e3 : ∫⁻ ζ in R₀, ENNReal.ofReal (q ζ ^ 2) = ∫⁻ ζ in Complex.measurableEquivRealProd ⁻¹' (Ioo (l - T) l ×ˢ Ioo (-π) π), (fun p : ℝ × ℝ => ENNReal.ofReal (q (p.1 + p.2 * Complex.I) ^ 2)) (Complex.measurableEquivRealProd ζ) := by
      rw [e1]
      refine lintegral_congr fun ζ => ?_
      simp only [Complex.measurableEquivRealProd_apply, Complex.re_add_im]
    rw [e3, e2, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact lintegral_prod _ (((hqm.comp (by fun_prop)).pow_const 2).ennreal_ofReal.aemeasurable)
  rw [h2] at h1
  -- a good circle
  obtain ⟨σ, hσ, hle⟩ : ∃ σ ∈ Ioo (l - T) l, ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (q (σ + t * Complex.I) ^ 2) ≤ ENNReal.ofReal (π * r ^ 2 / T) := by
    by_contra hcon
    push Not at hcon
    have h3 : ∫⁻ _ in Ioo (l - T) l, ENNReal.ofReal (π * r ^ 2 / T) < ∫⁻ σ in Ioo (l - T) l, ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (q (σ + t * Complex.I) ^ 2) := by
      refine setLIntegral_strict_mono measurableSet_Ioo (by rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]; linarith) ?_ ?_ (Eventually.of_forall hcon)
      · exact Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => ENNReal.ofReal (q (p.1 + p.2 * Complex.I) ^ 2)) ((hqm.comp (by fun_prop)).pow_const 2).ennreal_ofReal
      · rw [setLIntegral_const, Real.volume_Ioo]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity), show π * r ^ 2 / T * (l - (l - T)) = π * r ^ 2 by field_simp; ring] at h3
    exact absurd h1 (not_le.2 h3)
  have hexp : ∀ t : ℝ, E (σ + t * Complex.I) = s + (Real.exp σ : ℝ) * Complex.exp (t * Complex.I) := fun t => by
    simp only [E, Complex.exp_add, Complex.ofReal_exp]
  refine ⟨Real.exp σ, ⟨?_, ?_⟩, ?_⟩
  · calc Real.exp (-T) * D = Real.exp (l - T) := by rw [Real.exp_sub, hl, Real.exp_log hD, Real.exp_neg]; ring
      _ < Real.exp σ := Real.exp_lt_exp.2 hσ.1
  · calc Real.exp σ < Real.exp l := Real.exp_lt_exp.2 hσ.2
      _ = D := Real.exp_log hD
  have hpt : ∀ t : ℝ, P.indicator (fun z => ENNReal.ofReal (‖deriv h z‖ * Real.exp σ)) (s + (Real.exp σ : ℝ) * Complex.exp (t * Complex.I)) = ENNReal.ofReal (q (σ + t * Complex.I)) := fun t => by
    have hre : ((σ : ℂ) + t * Complex.I).re = σ := by simp
    rw [← hexp]
    by_cases hz : E (σ + t * Complex.I) ∈ P
    · rw [indicator_of_mem hz]; simp only [q, g, indicator_of_mem hz, hre]
    · rw [indicator_of_notMem hz]; simp only [q, g, indicator_of_notMem hz]; simp
  simp only [hpt]
  rw [setLIntegral_congr Ioo_ae_eq_Icc.symm]
  have hle2 : ∀ x : ℝ, x ≤ π / (η * r) * x ^ 2 + η * r / (4 * π) := fun x => by
    have : 0 ≤ π / (η * r) * (x - η * r / (2 * π)) ^ 2 := by positivity
    have e : π / (η * r) * (x - η * r / (2 * π)) ^ 2 = π / (η * r) * x ^ 2 + η * r / (4 * π) - x := by field_simp; ring
    linarith
  calc ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (q (σ + t * Complex.I))
      ≤ ∫⁻ t in Ioo (-π) π, (ENNReal.ofReal (π / (η * r)) * ENNReal.ofReal (q (σ + t * Complex.I) ^ 2) + ENNReal.ofReal (η * r / (4 * π))) := by
        refine lintegral_mono fun t => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hle2 _)
    _ = ENNReal.ofReal (π / (η * r)) * (∫⁻ t in Ioo (-π) π, ENNReal.ofReal (q (σ + t * Complex.I) ^ 2)) + ENNReal.ofReal (η * r / (4 * π)) * ENNReal.ofReal (π - -π) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const, Real.volume_Ioo]
    _ ≤ ENNReal.ofReal (π / (η * r)) * ENNReal.ofReal (π * r ^ 2 / T) + ENNReal.ofReal (η * r / (4 * π)) * ENNReal.ofReal (π - -π) := by gcongr
    _ = ENNReal.ofReal (η * r) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (by linarith))]
        congr 1
        rw [hT, hK]; field_simp; ring

/-! ## 2. Paths with a short image -/

section Charts

variable {Y : Type*} [TopologicalSpace Y] {e f : OpenPartialHomeomorph Y ℂ}

/-- The part of `Y` over `A`, in the chart `e`. -/
def over (e : OpenPartialHomeomorph Y ℂ) (A : Set ℂ) : Set Y := e.source ∩ e ⁻¹' A

theorem mem_over {A : Set ℂ} {x : Y} : x ∈ over e A ↔ x ∈ e.source ∧ e x ∈ A := Iff.rfl

theorem over_mono {A B : Set ℂ} (h : A ⊆ B) : over e A ⊆ over e B := fun _ hx => ⟨hx.1, h hx.2⟩

theorem isOpen_over {A : Set ℂ} (h : IsOpen A) : IsOpen (over e A) := e.isOpen_inter_preimage h

theorem over_eq_image {A : Set ℂ} (h : A ⊆ e.target) : over e A = e.symm '' A := (e.symm_image_eq_source_inter_preimage h).symm

theorem isCompact_over {A : Set ℂ} (h : A ⊆ e.target) (hA : IsCompact A) : IsCompact (over e A) := by
  rw [over_eq_image h]; exact hA.image_of_continuousOn (e.continuousOn_symm.mono h)

theorem symm_mem_over {A : Set ℂ} {z : ℂ} (hz : z ∈ e.target) (h : z ∈ A) : e.symm z ∈ over e A := ⟨e.map_target hz, by rwa [mem_preimage, e.right_inv hz]⟩

/-- The change of coordinates `e ∘ f⁻¹` is holomorphic. -/
def HolChange (e f : OpenPartialHomeomorph Y ℂ) : Prop := ∀ z ∈ f.target, f.symm z ∈ e.source → DifferentiableAt ℂ (fun z => e (f.symm z)) z

/-- **A path which moves only a little as long as it is near its first point.**  Let `c` be a path in the domain of `f⁻¹`, and let the length of the part of its image which lies over `D(w, R)` be at most `L < R`; here `w` is the image of the first
point.  Then the image stays over the closed disc `D(w, L)`. -/
theorem stays_near [T2Space Y] (hef : HolChange e f) {c c' : ℝ → ℂ} {a b : ℝ} (hc : ∀ t, HasDerivAt c (c' t) t) (hc' : Continuous c') (hcf : ∀ t ∈ Icc a b, c t ∈ f.target) {w : ℂ} {R L : ℝ} (hL : 0 ≤ L) (hLR : L < R) (hR : ball w R ⊆ e.target)
    (h0 : f.symm (c a) ∈ e.source) (hw : e (f.symm (c a)) = w) {k : ℝ → ℝ≥0∞} (hk : ∀ t ∈ Icc a b, f.symm (c t) ∈ over e (ball w R) → ENNReal.ofReal (‖deriv (fun z => e (f.symm z)) (c t)‖ * ‖c' t‖) ≤ k t)
    (hkL : ∫⁻ t in Icc a b, k t ≤ ENNReal.ofReal L) : ∀ t ∈ Icc a b, f.symm (c t) ∈ over e (closedBall w L) := by
  classical
  set h : ℂ → ℂ := fun z => e (f.symm z) with hh
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun t => (hc t).continuousAt
  have hV : IsOpen (over e (ball w R)) := isOpen_over isOpen_ball
  have hcl : IsClosed (over e (closedBall w L)) := (isCompact_over ((closedBall_subset_ball hLR).trans hR) (isCompact_closedBall _ _)).isClosed
  have hfc : ContinuousOn (fun t => f.symm (c t)) (Icc a b) := f.continuousOn_symm.comp hcc.continuousOn hcf
  -- as long as the path is over `D(w, R)`, it is over `D(w, L)`
  have key : ∀ t ∈ Icc a b, (∀ u ∈ Icc a t, f.symm (c u) ∈ over e (ball w R)) → f.symm (c t) ∈ over e (closedBall w L) := fun t ht hu => by
    refine ⟨(hu t ⟨ht.1, le_rfl⟩).1, ?_⟩
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hd : ∀ u ∈ Icc a t, HasDerivAt (fun u => h (c u)) (deriv h (c u) * c' u) u := fun u hu' =>
      ((hef _ (hcf u (hsub hu')) (hu u hu').1).hasDerivAt).comp u (hc u)
    -- the derivative is continuous
    let P : Set ℂ := f.target ∩ f.symm ⁻¹' over e (ball w R)
    have hP : IsOpen P := f.symm.isOpen_inter_preimage hV
    have hhP : DifferentiableOn ℂ h P := fun z hz => (hef z hz.1 hz.2.1).differentiableWithinAt
    have hcont : ContinuousOn (fun u => deriv h (c u) * c' u) (Icc a t) :=
      ((hhP.deriv hP).continuousOn.comp hcc.continuousOn fun u hu' => ⟨hcf u (hsub hu'), hu u hu'⟩).mul hc'.continuousOn
    have hint : IntervalIntegrable (fun u => deriv h (c u) * c' u) volume a t := hcont.intervalIntegrable_of_Icc ht.1
    have e1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu' => hd u (by rwa [uIcc_of_le ht.1] at hu')) hint
    have e2 : ‖h (c t) - h (c a)‖ₑ ≤ ENNReal.ofReal L := by
      rw [← e1, intervalIntegral.integral_of_le ht.1]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_trans ?_ hkL)
      refine (lintegral_mono_set (Ioc_subset_Icc_self.trans hsub) |>.trans' ?_)
      refine setLIntegral_mono' measurableSet_Ioc fun u hu' => ?_
      have := hk u (hsub (Ioc_subset_Icc_self hu')) (hu u (Ioc_subset_Icc_self hu'))
      rwa [← norm_mul, ofReal_norm] at this
    rw [mem_preimage, mem_closedBall, dist_eq_norm, ← hw]
    rw [← ofReal_norm] at e2
    exact (ENNReal.ofReal_le_ofReal_iff hL).1 e2
  -- the first point which is not over `D(w, R)`
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, h1⟩ := hcon
  set B : Set ℝ := {t ∈ Icc a b | f.symm (c t) ∉ over e (ball w R)} with hB
  have hBne : B.Nonempty := by
    by_contra hB0
    rw [not_nonempty_iff_eq_empty] at hB0
    refine h1 (key t₁ ht₁ fun u hu => ?_)
    by_contra hu'
    exact (hB0 ▸ (⟨⟨hu.1, hu.2.trans ht₁.2⟩, hu'⟩ : u ∈ B) : u ∈ (∅ : Set ℝ))
  have hBc : IsClosed B := by
    have := hfc.preimage_isClosed_of_isClosed isClosed_Icc hV.isClosed_compl
    exact this
  have hBb : BddBelow B := ⟨a, fun t ht => ht.1.1⟩
  set τ := sInf B with hτ
  have hτB : τ ∈ B := hBc.csInf_mem hBne hBb
  have hlt : ∀ u, a ≤ u → u < τ → f.symm (c u) ∈ over e (ball w R) := fun u hu hu' => by
    by_contra h2
    exact absurd (csInf_le hBb (⟨⟨hu, hu'.le.trans hτB.1.2⟩, h2⟩ : u ∈ B)) (not_le.2 hu')
  have haτ : a < τ := lt_of_le_of_ne hτB.1.1 fun e0 => hτB.2 (e0 ▸ ⟨h0, by rw [mem_preimage, hw]; exact mem_ball_self (hL.trans_lt hLR)⟩)
  have h3 : f.symm (c τ) ∈ over e (closedBall w L) := by
    have h4 : Tendsto (fun t => f.symm (c t)) (𝓝[<] τ) (𝓝 (f.symm (c τ))) := by
      have h5 := hfc τ hτB.1
      refine h5.mono_left ?_
      rw [nhdsWithin_le_iff]
      filter_upwards [Ioo_mem_nhdsLT haτ] with u hu using ⟨hu.1.le, hu.2.le.trans hτB.1.2⟩
    refine hcl.mem_of_tendsto h4 ?_
    filter_upwards [Ioo_mem_nhdsLT haτ] with u hu
    exact key u ⟨hu.1.le, hu.2.le.trans hτB.1.2⟩ fun v hv => hlt v hv.1 (hv.2.trans_lt hu.2)
  exact hτB.2 (over_mono (closedBall_subset_ball hLR) h3)

/-! ## 3. The bound for the derivative -/

/-- A disc without a smaller disc is connected. -/
theorem isPreconnected_ball_diff {y p : ℂ} {r ε : ℝ} (hr : 0 < r) (hε : ε < r) (hp : ‖p - y‖ ≤ r) : IsPreconnected (ball y (3 * r) \ closedBall p ε) := by
  have hS : sphere p (3 / 2 * r) ⊆ ball y (3 * r) \ closedBall p ε := fun z hz => by
    rw [mem_sphere_iff_norm] at hz
    refine ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm]
      calc ‖z - y‖ = ‖(z - p) + (p - y)‖ := by congr 1; ring
        _ ≤ ‖z - p‖ + ‖p - y‖ := norm_add_le _ _
        _ < _ := by rw [hz]; linarith
    · rw [mem_closedBall_iff_norm, hz]; linarith
  have hSc : IsPreconnected (sphere p (3 / 2 * r)) := (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) p _)
  refine isPreconnected_of_forall (p + (3 / 2 * r : ℝ)) fun z hz => ?_
  have hz2 : ε < ‖z - p‖ := by have := hz.2; rwa [mem_closedBall_iff_norm, not_le] at this
  -- the radial segment from `z` to the circle; without a point `z = p` if `ε < 0`
  by_cases hzp : z = p
  · refine ⟨ball y (3 * r) , ?_, ?_, hz.1, (convex_ball _ _).isPreconnected⟩
    · intro x hx
      refine ⟨hx, ?_⟩
      have : ε < 0 := by rw [hzp, sub_self, norm_zero] at hz2; exact hz2
      rw [mem_closedBall_iff_norm, not_le]; exact this.trans_le (norm_nonneg _)
    · exact (hS (by rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)])).1
  have hn : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hzp)
  set v : ℂ := (3 / 2 * r / ‖z - p‖ : ℝ) * (z - p) with hv
  have hvS : p + v ∈ sphere p (3 / 2 * r) := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  refine ⟨sphere p (3 / 2 * r) ∪ segment ℝ (p + v) z, union_subset hS ?_, Or.inl ?_, Or.inr (right_mem_segment _ _ _), hSc.union (p + v) hvS (left_mem_segment _ _ _) (convex_segment _ _).isPreconnected⟩
  · intro x hx
    refine ⟨(convex_ball y (3 * r)).segment_subset (hS hvS).1 hz.1 hx, ?_⟩
    obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hx
    rw [mem_closedBall_iff_norm, not_le]
    have e : α • (p + v) + β • z - p = ((α * (3 / 2 * r / ‖z - p‖) + β : ℝ) : ℂ) * (z - p) := by
      have : (α : ℂ) + β = 1 := by exact_mod_cast hαβ
      rw [hv, Complex.real_smul, Complex.real_smul]
      push_cast
      linear_combination (p : ℂ) * this
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), add_mul, mul_assoc, div_mul_cancel₀ _ hn.ne']
    rcases hα.eq_or_lt with h0 | h0
    · rw [← h0, zero_add] at hαβ; rw [← h0, hαβ]; linarith
    · nlinarith [mul_lt_mul_of_pos_left (show ε < 3 / 2 * r by linarith) h0, mul_le_mul_of_nonneg_left hz2.le hβ, congrArg (· * ε) hαβ]
  · rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **The bound for the derivative of an embedded disc which avoids a set of points.**  Let `f⁻¹` be defined on the unit disc and avoid the points `e⁻¹(q)`, `q ∈ N`, where `N ⊆ D(y, 3r)` contains a point of `D(y, r)`, and for each `p` with
`|p - y| ≤ r` a point at distance more than `r/8` from `p`.  If `f⁻¹(s) = e⁻¹(y)`, then the derivative of `e ∘ f⁻¹` at `s` is at most `C r / (1 - |s|)`, with an absolute constant `C`.
Proof: there is a circle about `s` with a short image near `y`, and radius at least `c (1 - |s|)`.  If its image does not meet the part over `D(y, r)`, the disc covers this part, which contains one of the points.  Otherwise the image lies over a small disc `b`;
the part over `D(y, 3r) ∖ b` is connected and contains one of the points, so it does not meet the image of the disc, and this image lies over `b`. -/
theorem exists_deriv_le_of_avoids : ∃ C : ℝ, 0 < C ∧ ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] (e f : OpenPartialHomeomorph Y ℂ), HolChange e f → ball 0 1 ⊆ f.target → ∀ (y : ℂ) (r : ℝ) (N : Set ℂ), 0 < r → ball y (3 * r) ⊆ e.target →
    N ⊆ ball y (3 * r) → (∃ q ∈ N, ‖q - y‖ ≤ r) → (∀ p, ‖p - y‖ ≤ r → ∃ q ∈ N, r / 8 < ‖q - p‖) → (∀ z ∈ ball (0 : ℂ) 1, ∀ q ∈ N, f.symm z ≠ e.symm q) →
      ∀ s ∈ ball (0 : ℂ) 1, f.symm s = e.symm y → ‖deriv (fun z => e (f.symm z)) s‖ ≤ C * r / (1 - ‖s‖) := by
  obtain ⟨T, hT, H⟩ := exists_short_arcs (η := 1 / 48) (by norm_num)
  refine ⟨Real.exp T, Real.exp_pos _, fun Y _ _ e f hef hf y r N hr hy hN hN1 hN2 hav s hs hsy => ?_⟩
  have hπ := Real.pi_pos
  set h : ℂ → ℂ := fun z => e (f.symm z) with hh
  have hs1 : ‖s‖ < 1 := mem_ball_zero_iff.1 hs
  have hyy : y ∈ ball y (3 * r) := mem_ball_self (by positivity)
  have hyt := hy hyy
  have hhs : h s = y := by simp only [hh]; rw [hsy, e.right_inv hyt]
  -- the part of the disc over `D(y, 3r)`
  let P : Set ℂ := ball 0 1 ∩ (f.target ∩ f.symm ⁻¹' over e (ball y (3 * r)))
  have hP : IsOpen P := isOpen_ball.inter (f.symm.isOpen_inter_preimage (isOpen_over isOpen_ball))
  have hhP : DifferentiableOn ℂ h P := fun z hz => (hef z hz.2.1 hz.2.2.1).differentiableWithinAt
  have hhi : InjOn h P := fun z hz z' hz' e0 => f.symm.injOn hz.2.1 hz'.2.1 (e.injOn hz.2.2.1 hz'.2.2.1 e0)
  obtain ⟨ρ, ⟨hρ1, hρ2⟩, hshort⟩ := H P h y s (3 * r) (1 - ‖s‖) hP hhP hhi (by positivity) (fun z hz => hz.2.2.2) (by linarith)
  have hρ0 : 0 < ρ := lt_trans (mul_pos (Real.exp_pos _) (by linarith)) hρ1
  have hD : closedBall s ρ ⊆ ball 0 1 := fun z hz => by
    rw [mem_closedBall_iff_norm] at hz
    rw [mem_ball_zero_iff]
    calc ‖z‖ = ‖(z - s) + s‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - s‖ + ‖s‖ := norm_add_le _ _
      _ < 1 := by linarith
  -- the image of the disc
  set U : Set Y := f.symm '' ball s ρ with hU
  have hUo : IsOpen U := f.symm.isOpen_image_of_subset_source isOpen_ball ((ball_subset_closedBall.trans hD).trans hf)
  have hKc : IsClosed (f.symm '' closedBall s ρ) := ((isCompact_closedBall _ _).image_of_continuousOn (f.continuousOn_symm.mono (hD.trans hf))).isClosed
  have hUK : closure U ⊆ f.symm '' closedBall s ρ := closure_minimal (image_mono ball_subset_closedBall) hKc
  have hUc : IsPreconnected U := (convex_ball s ρ).isPreconnected.image _ (f.continuousOn_symm.mono ((ball_subset_closedBall.trans hD).trans hf))
  have hyU : f.symm s ∈ U := mem_image_of_mem _ (mem_ball_self hρ0)
  have hyo : ∀ {A : Set ℂ}, y ∈ A → f.symm s ∈ over e A := fun hA => hsy ▸ symm_mem_over hyt hA
  have hNU : ∀ q ∈ N, e.symm q ∉ U := by
    rintro q hq ⟨z, hz, e0⟩
    exact hav z (hD (ball_subset_closedBall hz)) q hq e0
  let c : ℝ → ℂ := fun t => s + ρ * Complex.exp (t * Complex.I)
  have hcS : ∀ t, c t ∈ closedBall s ρ := fun t => by
    rw [mem_closedBall_iff_norm]; simp only [c, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [Real.norm_of_nonneg hρ0.le]
  have hsurj : ∀ z ∈ sphere s ρ, ∃ t ∈ Icc (-π) π, c t = z := fun z hz => by
    rw [mem_sphere_iff_norm] at hz
    refine ⟨(z - s).arg, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
    simp only [c]; rw [← hz, Complex.norm_mul_exp_arg_mul_I]; ring
  -- a point of `closure U` over a set which the circle avoids is in `U`
  have hcl : ∀ x ∈ closure U, (∀ t ∈ Icc (-π) π, f.symm (c t) ≠ x) → x ∈ U := fun x hx hx' => by
    obtain ⟨z, hz, rfl⟩ := hUK hx
    rcases (mem_closedBall_iff_norm.1 hz).lt_or_eq with h1 | h1
    · exact mem_image_of_mem _ (mem_ball_iff_norm.2 h1)
    · obtain ⟨t, ht, rfl⟩ := hsurj z (mem_sphere_iff_norm.2 h1)
      exact absurd rfl (hx' t ht)
  have hsubr : closedBall y r ⊆ ball y (3 * r) := closedBall_subset_ball (by linarith)
  -- the circle meets the part over `D(y, r)`
  obtain ⟨t₀, ht₀, hin⟩ : ∃ t₀ ∈ Icc (-π) π, f.symm (c t₀) ∈ over e (closedBall y r) := by
    by_contra hcon
    push Not at hcon
    have hA : IsPreconnected (over e (closedBall y r)) := by
      rw [over_eq_image (hsubr.trans hy)]
      exact (convex_closedBall y r).isPreconnected.image _ (e.continuousOn_symm.mono (hsubr.trans hy))
    have h1 : over e (closedBall y r) ⊆ U := hA.subset_of_closure_inter_subset hUo ⟨_, hyo (mem_closedBall_self hr.le), hyU⟩ fun x hx =>
      hcl x hx.1 fun t ht e0 => hcon t ht (e0 ▸ hx.2)
    obtain ⟨q, hq, hqy⟩ := hN1
    exact hNU q hq (h1 (symm_mem_over (hy (hN hq)) (mem_closedBall_iff_norm.2 hqy)))
  set p : ℂ := h (c t₀) with hp
  have hpy : ‖p - y‖ ≤ r := mem_closedBall_iff_norm.1 hin.2
  have hpb : ball p (r / 8) ⊆ ball y (3 * r) := fun z hz => by
    rw [mem_ball_iff_norm] at hz ⊢
    calc ‖z - y‖ = ‖(z - p) + (p - y)‖ := by congr 1; ring
      _ ≤ ‖z - p‖ + ‖p - y‖ := norm_add_le _ _
      _ < _ := by linarith
  -- the whole circle lies over a small disc
  have hsmall : ∀ t ∈ Icc (-π) π, f.symm (c t) ∈ over e (closedBall p (r / 16)) := fun t ht => by
    have hdc : ∀ t : ℝ, HasDerivAt c (ρ * (Complex.exp (t * Complex.I) * Complex.I)) t := fun t => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
      exact ((h1.cexp).const_mul (ρ : ℂ)).const_add s
    have hbd : ∀ t, f.symm (c t) ∈ over e (ball p (r / 8)) → ENNReal.ofReal (‖deriv h (c t)‖ * ρ) ≤ P.indicator (fun z => ENNReal.ofReal (‖deriv h z‖ * ρ)) (c t) := fun t h1 => by
      rw [indicator_of_mem (show c t ∈ P from ⟨hD (hcS t), hf (hD (hcS t)), over_mono hpb h1⟩)]
    have hn1 : ∀ t : ℝ, ‖(ρ : ℂ) * (Complex.exp (t * Complex.I) * Complex.I)‖ = ρ := fun t => by
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hρ0.le]; ring
    have hL : 1 / 48 * (3 * r) = r / 16 := by ring
    rw [hL] at hshort
    rcases le_total t₀ t with h1 | h1
    · refine stays_near hef hdc (c' := fun t => ρ * (Complex.exp (t * Complex.I) * Complex.I)) (by fun_prop) (a := t₀) (b := π) (fun t _ => hf (hD (hcS t))) (by positivity) (by linarith : r / 16 < r / 8) (hpb.trans hy) hin.1 rfl (k := fun t => P.indicator (fun z => ENNReal.ofReal (‖deriv h z‖ * ρ)) (c t)) (fun t _ h2 => ?_)
        ((lintegral_mono_set (Icc_subset_Icc_left ht₀.1)).trans hshort) t ⟨h1, ht.2⟩
      rw [hn1]; exact hbd t h2
    · have h3 := stays_near hef (c := fun t => c (-t)) (c' := fun t => -(ρ * (Complex.exp ((-t : ℝ) * Complex.I) * Complex.I))) (a := -t₀) (b := π) (fun t => by have h2 := (hdc (-t)).scomp t (hasDerivAt_neg t); rw [neg_one_smul] at h2; exact h2) (by fun_prop) (fun t _ => hf (hD (hcS _))) (by positivity)
        (by linarith : r / 16 < r / 8) (hpb.trans hy) (w := p) (by simpa using hin.1) (by simp [hp, hh]) (k := fun t => P.indicator (fun z => ENNReal.ofReal (‖deriv h z‖ * ρ)) (c (-t))) (fun t _ h2 => by rw [norm_neg, hn1]; exact hbd _ h2) ?_ (-t) ⟨by linarith, by linarith [ht.1]⟩
      · simpa using h3
      · have e1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t => P.indicator (fun z => ENNReal.ofReal (‖deriv h z‖ * ρ)) (c t)) (Icc (-π) t₀)
        rw [show (fun t : ℝ => -t) ⁻¹' Icc (-π) t₀ = Icc (-t₀) π by ext; simp [and_comm]] at e1
        rw [e1]
        exact (lintegral_mono_set (Icc_subset_Icc_right ht₀.2)).trans hshort
  -- the disc does not meet the part over the annulus
  have hG : ∀ x ∈ over e (ball y (3 * r) \ closedBall p (r / 16)), x ∉ U := by
    have hGt : ball y (3 * r) \ closedBall p (r / 16) ⊆ e.target := sdiff_subset.trans hy
    have hA : IsPreconnected (over e (ball y (3 * r) \ closedBall p (r / 16))) := by
      rw [over_eq_image hGt]
      exact (isPreconnected_ball_diff hr (by linarith) hpy).image _ (e.continuousOn_symm.mono hGt)
    intro x hx hxU
    have h1 := hA.subset_of_closure_inter_subset hUo ⟨x, hx, hxU⟩ fun x hx => hcl x hx.1 fun t ht e0 => hx.2.2.2 (e0 ▸ (hsmall t ht).2)
    obtain ⟨q, hq, hqp⟩ := hN2 p hpy
    exact hNU q hq (h1 (symm_mem_over (hy (hN hq)) ⟨hN hq, by rw [mem_closedBall_iff_norm, not_le]; linarith⟩))
  -- so it lies over the small disc
  have hUs : U ⊆ over e (ball p (r / 8)) := by
    have hct : closedBall p (r / 16) ⊆ e.target := (closedBall_subset_ball (by linarith)).trans (hpb.trans hy)
    have hin' : ∀ x ∈ U, x ∈ over e (ball y (3 * r)) → x ∈ over e (closedBall p (r / 16)) := fun x hx hx' => by
      by_contra h1
      exact hG x ⟨hx'.1, hx'.2, fun h2 => h1 ⟨hx'.1, h2⟩⟩ hx
    refine hUc.subset_of_closure_inter_subset (isOpen_over isOpen_ball) ⟨_, hyU, over_mono (closedBall_subset_ball (by linarith)) (hin' _ hyU (hyo hyy))⟩ ?_
    have hct' : closedBall p (r / 8) ⊆ ball y (3 * r) := fun z hz => by
      rw [mem_closedBall_iff_norm] at hz; rw [mem_ball_iff_norm]
      calc ‖z - y‖ = ‖(z - p) + (p - y)‖ := by congr 1; ring
        _ ≤ ‖z - p‖ + ‖p - y‖ := norm_add_le _ _
        _ < _ := by linarith
    have hcc : closure (over e (ball p (r / 8))) ⊆ over e (closedBall p (r / 8)) :=
      closure_minimal (over_mono ball_subset_closedBall) (isCompact_over (hct'.trans hy) (isCompact_closedBall _ _)).isClosed
    exact fun x hx => over_mono (closedBall_subset_ball (by linarith)) (hin' x hx.2 (over_mono hct' (hcc hx.1)))
  -- Cauchy's estimate
  have hdiff : DifferentiableOn ℂ h (ball s ρ) := fun z hz => (hef z (hf (hD (ball_subset_closedBall hz))) (hUs (mem_image_of_mem _ hz)).1).differentiableWithinAt
  have hmaps : MapsTo h (ball s ρ) (closedBall (h s) (r / 4)) := fun z hz => by
    have h1 := mem_ball_iff_norm.1 (hUs (mem_image_of_mem _ hz)).2
    have h2 := mem_ball_iff_norm.1 (hUs hyU).2
    rw [mem_closedBall_iff_norm]
    calc ‖h z - h s‖ = ‖(h z - p) - (h s - p)‖ := by congr 1; ring
      _ ≤ ‖h z - p‖ + ‖h s - p‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have h4 := Complex.norm_deriv_le_div_of_mapsTo_ball hdiff hmaps hρ0
  refine h4.trans ?_
  rw [div_le_div_iff₀ hρ0 (by linarith)]
  have h5 : 1 - ‖s‖ ≤ Real.exp T * ρ := by
    rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _)] at hρ1; exact hρ1.le
  nlinarith [Real.exp_pos T, mul_pos (Real.exp_pos T) hρ0]

/-! ## 4. Discs which avoid a fine net are small -/

/-- **An embedded disc which avoids a fine net and meets the middle part is small.**  For every `κ > 0` there is `δ > 0`: let `N ⊆ D(z₁, 3r)` have a point at distance less than `δ r` from each point of `D(z₁, 3r)`, let `f⁻¹(𝔻)` avoid the points over
`N`, and let `f⁻¹(t₀) = e⁻¹(w)` with `|t₀| ≤ 7/8`, `w ∈ D(z₁, r)`.  Then `f⁻¹(t)` lies over `D(w, κ r)` for all `|t| ≤ 7/8`.
Proof: by `exists_deriv_le_of_avoids`, used at the scale `δ r`, the derivative of `e ∘ f⁻¹` is small as long as the image lies over `D(z₁, 2r)`, and one goes along segments. -/
theorem exists_net_radius {κ : ℝ} (hκ : 0 < κ) : ∃ δ : ℝ, 0 < δ ∧ ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] (e f : OpenPartialHomeomorph Y ℂ), HolChange e f → ball 0 1 ⊆ f.target → ∀ (z₁ : ℂ) (r : ℝ) (N : Set ℂ), 0 < r →
    ball z₁ (3 * r) ⊆ e.target → N ⊆ ball z₁ (3 * r) → (∀ p ∈ ball z₁ (3 * r), ∃ q ∈ N, ‖q - p‖ < δ * r) → (∀ z ∈ ball (0 : ℂ) 1, ∀ q ∈ N, f.symm z ≠ e.symm q) →
      ∀ t₀ ∈ closedBall (0 : ℂ) (7 / 8), ∀ w ∈ ball z₁ r, f.symm t₀ = e.symm w → ∀ t ∈ closedBall (0 : ℂ) (7 / 8), f.symm t ∈ over e (ball w (κ * r)) := by
  obtain ⟨C, hC, H⟩ := exists_deriv_le_of_avoids
  set κ' := min κ 1 with hκ'
  have hκ0 : 0 < κ' := lt_min hκ one_pos
  -- the scale of the small discs
  set ε : ℝ := min (1 / 3) (κ' / (32 * C)) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 3 := min_le_left _ _
  have hεC : 16 * C * ε ≤ κ' / 2 := by
    have : ε ≤ κ' / (32 * C) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨ε / 2, by positivity, fun Y _ _ e f hef hf z₁ r N hr he hN hnet hav t₀ ht₀ w hw htw t ht => ?_⟩
  set h : ℂ → ℂ := fun z => e (f.symm z) with hh
  have hκr : κ' * r ≤ r := by nlinarith [min_le_right κ 1]
  rw [mem_closedBall_zero_iff] at ht₀ ht
  have hwt : w ∈ e.target := he (ball_subset_ball (by linarith) hw)
  have hw' := mem_ball_iff_norm.1 hw
  -- the bound for the derivative over `D(z₁, 2r)`
  have hder : ∀ s, ‖s‖ ≤ 7 / 8 → f.symm s ∈ over e (ball z₁ (2 * r)) → ‖deriv h s‖ ≤ 8 * C * (ε * r) := fun s hs h1 => by
    have h2 := mem_ball_iff_norm.1 h1.2
    have hsub : ball (h s) (3 * (ε * r)) ⊆ ball z₁ (3 * r) := fun z hz => by
      rw [mem_ball_iff_norm] at hz ⊢
      calc ‖z - z₁‖ = ‖(z - h s) + (h s - z₁)‖ := by congr 1; ring
        _ ≤ ‖z - h s‖ + ‖h s - z₁‖ := norm_add_le _ _
        _ < 3 * (ε * r) + 2 * r := add_lt_add hz h2
        _ ≤ _ := by nlinarith
    have hεr : 0 < ε * r := by positivity
    have hs1 : s ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
    have h3 := H Y e f hef hf (h s) (ε * r) (N ∩ ball (h s) (3 * (ε * r))) hεr (hsub.trans he) inter_subset_right ?_ (fun p hp => ?_) (fun z hz q hq => hav z hz q hq.1) s hs1 (e.left_inv h1.1).symm
    · refine h3.trans ?_
      rw [div_le_iff₀ (by linarith)]
      have : 0 < C * (ε * r) := by positivity
      nlinarith
    · obtain ⟨q, hq, hq'⟩ := hnet (h s) (hsub (mem_ball_self (by positivity)))
      exact ⟨q, ⟨hq, mem_ball_iff_norm.2 (by linarith)⟩, by linarith⟩
    · have hn : ‖((2 * (ε * r) : ℝ) : ℂ)‖ = 2 * (ε * r) := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      obtain ⟨q, hq, hq'⟩ := hnet (h s + (2 * (ε * r) : ℝ)) (hsub (by rw [mem_ball_iff_norm, add_sub_cancel_left, hn]; linarith))
      refine ⟨q, ⟨hq, ?_⟩, ?_⟩
      · rw [mem_ball_iff_norm]
        calc ‖q - h s‖ = ‖(q - (h s + (2 * (ε * r) : ℝ))) + ((2 * (ε * r) : ℝ) : ℂ)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
          _ < _ := by rw [hn]; linarith
      · have h4 : ‖((2 * (ε * r) : ℝ) : ℂ)‖ ≤ ‖q - p‖ + ‖p - h s‖ + ‖q - (h s + (2 * (ε * r) : ℝ))‖ := by
          calc ‖((2 * (ε * r) : ℝ) : ℂ)‖ = ‖(q - p) + (p - h s) - (q - (h s + (2 * (ε * r) : ℝ)))‖ := by congr 1; ring
            _ ≤ ‖(q - p) + (p - h s)‖ + ‖q - (h s + (2 * (ε * r) : ℝ))‖ := norm_sub_le _ _
            _ ≤ _ := by gcongr; exact norm_add_le _ _
        rw [hn] at h4; linarith
  -- the segment
  let c : ℝ → ℂ := fun u => t₀ + u * (t - t₀)
  have hc : ∀ u : ℝ, HasDerivAt c (t - t₀) u := fun u => by
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * (t - t₀)) (t - t₀) u := by simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (t - t₀)
    exact h1.const_add t₀
  have hcn : ∀ u ∈ Icc (0 : ℝ) 1, ‖c u‖ ≤ 7 / 8 := fun u hu => by
    have e1 : c u = (1 - u : ℝ) * t₀ + (u : ℝ) * t := by simp only [c]; push_cast; ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.2]), Real.norm_of_nonneg hu.1]
    nlinarith [hu.1, hu.2]
  have hc0 : c 0 = t₀ := by simp [c]
  have hc1 : c 1 = t := by simp [c]
  have hκw : ball w (κ' * r) ⊆ ball z₁ (2 * r) := fun z hz => by
    rw [mem_ball_iff_norm] at hz ⊢
    calc ‖z - z₁‖ = ‖(z - w) + (w - z₁)‖ := by congr 1; ring
      _ ≤ ‖z - w‖ + ‖w - z₁‖ := norm_add_le _ _
      _ < _ := by linarith
  have hdt : ‖t - t₀‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have h5 := stays_near hef hc continuous_const (a := 0) (b := 1) (fun u hu => hf (mem_ball_zero_iff.2 (by linarith [hcn u hu]))) (w := w) (R := κ' * r) (L := κ' / 2 * r) (by positivity) (by nlinarith)
    ((hκw.trans (ball_subset_ball (by linarith))).trans he) (by rw [hc0, htw]; exact e.map_target hwt) (by rw [hc0, htw, e.right_inv hwt]) (k := fun _ => ENNReal.ofReal (κ' / 2 * r))
    (fun u hu h1 => ENNReal.ofReal_le_ofReal ?_) (by rw [setLIntegral_const, Real.volume_Icc]; simp) 1 ⟨zero_le_one, le_rfl⟩
  · rw [hc1] at h5
    refine over_mono (closedBall_subset_ball ?_) h5
    calc κ' / 2 * r < κ' * r := by nlinarith
      _ ≤ κ * r := by gcongr; exact min_le_left _ _
  · calc ‖deriv h (c u)‖ * ‖t - t₀‖ ≤ (8 * C * (ε * r)) * 2 := mul_le_mul (hder _ (hcn u hu) (over_mono hκw h1)) hdt (norm_nonneg _) (by positivity)
      _ = 16 * C * ε * r := by ring
      _ ≤ _ := by gcongr

end Charts

end SFT.Compactness
