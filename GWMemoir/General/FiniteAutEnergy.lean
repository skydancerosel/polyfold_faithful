import GWMemoir.General.FiniteAutForms
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# The pull-backs of a holomorphic form are uniformly bounded

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Definitions 1.2, 1.3 (p. 3).

Let `α` be a holomorphic form on a component `C`, given by local primitives `P_y`.  The integral
`∫_C |α|²` is finite, and an injective holomorphic map does not increase it.  By the mean value
property the coefficient of `f^*α` in a fixed chart is bounded on compact sets by a constant which
does not depend on `f`.

* `enorm_sq_le_lintegral`: the value of a holomorphic function at the centre of a disc and the
  integral of its square over the disc.
* `lintegral_comp_le`: `∫_A |(g ∘ τ)'|² ≤ ∫_B |g'|²` for `τ : A → B` injective and holomorphic.
* `exists_disc`: a holomorphic disc around a point on which `P_y` is a primitive.
* `pullCoeff P f φ`: the coefficient of `f^*α` in the chart `φ`.
* `exists_area_bound`, **`exists_coeff_bound`**: the bounds which do not depend on `f`.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter MeasureTheory Metric
open Complex (I)

noncomputable section

namespace GWMemoir.General

/-! ## 1. The mean value property and the change of variables -/

lemma polar_symm_eq (c : ℂ) (p : ℝ × ℝ) :
    c + Complex.polarCoord.symm p = circleMap c p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  push_cast
  rfl

/-- The square of the value at the centre and the integral over a circle. -/
lemma enorm_sq_le_circle {h : ℂ → ℂ} {c : ℂ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hh : DifferentiableOn ℂ h (ball c r)) :
    ENNReal.ofReal (2 * Real.pi) * ‖h c‖ₑ ^ 2 ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ‖h (circleMap c ρ θ)‖ₑ ^ 2 := by
  have hpi := Real.pi_pos
  have h1 : DiffContOnCl ℂ (fun z => h z ^ 2) (ball c |ρ|) := by
    rw [abs_of_pos hρ]
    exact ((hh.pow 2).mono (closedBall_subset_ball hρr)).diffContOnCl_ball Subset.rfl
  have h2 := h1.circleAverage
  rw [Real.circleAverage_def] at h2
  have hper : Function.Periodic (fun θ => h (circleMap c ρ θ) ^ 2) (2 * Real.pi) := fun θ => by
    dsimp only; rw [periodic_circleMap c ρ θ]
  have h3 : ∫ θ in (-Real.pi)..Real.pi, h (circleMap c ρ θ) ^ 2 =
      (2 * Real.pi) • h c ^ 2 := by
    have h4 := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h4
    rw [h4, ← h2, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  calc ENNReal.ofReal (2 * Real.pi) * ‖h c‖ₑ ^ 2 = ‖(2 * Real.pi) • h c ^ 2‖ₑ := by
        rw [enorm_smul, enorm_pow, Real.enorm_eq_ofReal (by positivity)]
    _ = ‖∫ θ in Ioo (-Real.pi) Real.pi, h (circleMap c ρ θ) ^ 2‖ₑ := by
        rw [← h3, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    _ ≤ ∫⁻ θ in Ioo (-Real.pi) Real.pi, ‖h (circleMap c ρ θ) ^ 2‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ = _ := by simp only [enorm_pow]

/-- **The value at the centre and the integral over the disc.** -/
theorem enorm_sq_le_lintegral {h : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (ball c r)) :
    ENNReal.ofReal (r / 2) * (ENNReal.ofReal (r / 2) *
      (ENNReal.ofReal (2 * Real.pi) * ‖h c‖ₑ ^ 2)) ≤ ∫⁻ z in ball c r, ‖h z‖ₑ ^ 2 := by
  set G : ℂ → ℝ≥0∞ := (ball c r).indicator fun z => ‖h z‖ₑ ^ 2 with hG
  set A : Set (ℝ × ℝ) := Ioo (r / 2) r ×ˢ Ioo (-Real.pi) Real.pi with hA
  have hAm : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
  have hAt : A ⊆ polarCoord.target := by
    rintro ⟨a, b⟩ ⟨h1, h2⟩
    exact ⟨lt_trans (by linarith) h1.1, h2⟩
  have hmem : ∀ q ∈ A, circleMap c q.1 q.2 ∈ ball c r := by
    rintro ⟨a, b⟩ ⟨h1, -⟩
    rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos]
    exacts [h1.2, lt_trans (by linarith) h1.1]
  have hcont : ContinuousOn (fun q : ℝ × ℝ => ‖h (circleMap c q.1 q.2)‖ₑ ^ 2) A := by
    have h1 : Continuous fun q : ℝ × ℝ => circleMap c q.1 q.2 := by
      unfold circleMap; fun_prop
    exact (ENNReal.continuous_pow 2).comp_continuousOn
      (hh.continuousOn.comp h1.continuousOn hmem).enorm
  calc _ = ∫⁻ _ in Ioo (r / 2) r, ENNReal.ofReal (r / 2) *
          (ENNReal.ofReal (2 * Real.pi) * ‖h c‖ₑ ^ 2) := by
        rw [setLIntegral_const, Real.volume_Ioo, mul_comm (ENNReal.ofReal (r / 2)),
          show r - r / 2 = r / 2 by ring]
    _ ≤ ∫⁻ ρ in Ioo (r / 2) r, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (r / 2) * ‖h (circleMap c ρ θ)‖ₑ ^ 2 := by
        refine setLIntegral_mono' measurableSet_Ioo fun ρ hρ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact enorm_sq_le_circle (lt_trans (by linarith) hρ.1) hρ.2 hh
    _ = ∫⁻ q in A, ENNReal.ofReal (r / 2) * ‖h (circleMap c q.1 q.2)‖ₑ ^ 2 := by
        rw [hA, Measure.volume_eq_prod, setLIntegral_prod]
        exact (hcont.aemeasurable hAm).const_mul _
    _ ≤ ∫⁻ q in A, ENNReal.ofReal q.1 • G (c + Complex.polarCoord.symm q) := by
        refine setLIntegral_mono' hAm fun q hq => ?_
        rw [polar_symm_eq, hG, indicator_of_mem (hmem q hq), smul_eq_mul]
        gcongr
        exact hq.1.1.le
    _ ≤ ∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 • G (c + Complex.polarCoord.symm q) :=
        lintegral_mono_set hAt
    _ = ∫⁻ z, G (c + z) := Complex.lintegral_comp_polarCoord_symm fun z => G (c + z)
    _ = ∫⁻ z, G z := lintegral_add_left_eq_self G c
    _ = _ := lintegral_indicator measurableSet_ball _

/-- **The integral does not increase under an injective holomorphic map.** -/
theorem lintegral_comp_le {τ g : ℂ → ℂ} {A B : Set ℂ} (hA : IsOpen A)
    (hτ : ∀ z ∈ A, DifferentiableAt ℂ τ z) (hi : InjOn τ A) (hAB : MapsTo τ A B)
    (hg : ∀ z ∈ A, DifferentiableAt ℂ g (τ z)) :
    ∫⁻ z in A, ‖deriv (fun w => g (τ w)) z‖ₑ ^ 2 ≤ ∫⁻ w in B, ‖deriv g w‖ₑ ^ 2 := by
  calc _ = ∫⁻ z in A, ENNReal.ofReal |((deriv τ z) • (1 : ℂ →L[ℝ] ℂ)).det| *
        ‖deriv g (τ z)‖ₑ ^ 2 := by
        refine setLIntegral_congr_fun hA.measurableSet fun z hz => ?_
        have h1 : deriv (fun w => g (τ w)) z = deriv g (τ z) * deriv τ z :=
          ((hg z hz).hasDerivAt.comp z (hτ z hz).hasDerivAt).deriv
        rw [h1, p1ua_det, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_mul, mul_pow, mul_comm]
    _ = ∫⁻ w in τ '' A, ‖deriv g w‖ₑ ^ 2 :=
        (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA.measurableSet
          (fun z hz => (hτ z hz).hasDerivAt.complexToReal_fderiv.hasFDerivWithinAt) hi
          fun w => ‖deriv g w‖ₑ ^ 2).symm
    _ ≤ _ := lintegral_mono_set hAB.image_subset

/-! ## 2. Discs -/

variable {m : ℕ} {X : NodalSurface m} {p : X.S} {P : X.S → X.S → ℂ}

/-- **A holomorphic disc around a point on which `P_q` is a primitive.** -/
theorem exists_disc (hP : LocalForm X p P) {q : X.S} (hq : q ∈ connectedComponent p) {V : Set X.S}
    (hV : V ∈ 𝓝 q) : ∃ φ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X φ ∧ q ∈ φ.source ∧
      φ q = 0 ∧ ∃ R > 0, closedBall 0 R ⊆ φ.target ∧ ∀ w ∈ closedBall (0 : ℂ) R,
        φ.symm w ∈ connectedComponent p ∧ IsPrimAt P q (φ.symm w) ∧ φ.symm w ∈ V := by
  obtain ⟨φ, hφ, hqs, h0⟩ := p1so_exists_holChart X q
  have ht : (0 : ℂ) ∈ φ.target := h0 ▸ φ.map_source hqs
  have hs : φ.symm 0 = q := by rw [← h0, φ.left_inv hqs]
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), φ.symm w ∈ connectedComponent p ∧ IsPrimAt P q (φ.symm w) ∧
      φ.symm w ∈ V := by
    have h2 := φ.continuousAt_symm ht
    rw [ContinuousAt, hs] at h2
    exact h2.eventually (((p1ut_isOpen_comp X p).eventually_mem hq).and ((hP.co q hq).and hV))
  obtain ⟨R, hR, h2⟩ := nhds_basis_closedBall.eventually_iff.1
    ((φ.open_target.eventually_mem ht).and h1)
  exact ⟨φ, hφ, hqs, h0, R, hR, fun w hw => (h2 hw).1, fun w hw => (h2 hw).2⟩

/-- A primitive read in a chart is analytic. -/
theorem analyticAt_prim (hP : LocalForm X p P) {q : X.S} {φ : OpenPartialHomeomorph X.S ℂ}
    (hφ : P1soHolChart X φ) {w : ℂ} (hw : w ∈ φ.target) (hC : φ.symm w ∈ connectedComponent p)
    (h : IsPrimAt P q (φ.symm w)) : AnalyticAt ℂ (fun z => P q (φ.symm z)) w := by
  have := (h.hol hP hC).read hφ (φ.map_target hw)
  rwa [φ.right_inv hw] at this

/-! ## 3. The coefficient of the pull-back -/

/-- **The coefficient of `f^*α` in the chart `φ`.** -/
def pullCoeff (P : X.S → X.S → ℂ) (f : X.S → X.S) (φ : OpenPartialHomeomorph X.S ℂ) (z : ℂ) : ℂ :=
  deriv (fun w => P (f (φ.symm z)) (f (φ.symm w))) z

/-- A self-map of the component of `p`. -/
structure IsCompMap (X : NodalSurface m) (p : X.S) (f : X.S → X.S) : Prop
    extends IsHolSelfMap X f where
  maps : MapsTo f (connectedComponent p) (connectedComponent p)

variable {f : X.S → X.S} {φ : OpenPartialHomeomorph X.S ℂ}

/-- A primitive composed with `f` and read in a chart is analytic. -/
theorem analyticAt_pull (hP : LocalForm X p P) (hf : IsCompMap X p f) (hφ : P1soHolChart X φ)
    {q : X.S} {z : ℂ} (hz : z ∈ φ.target) (hC : φ.symm z ∈ connectedComponent p)
    (h : IsPrimAt P q (f (φ.symm z))) : AnalyticAt ℂ (fun w => P q (f (φ.symm w))) z := by
  have := (hf.hol _ _ (h.hol hP (hf.maps hC))).read hφ (φ.map_target hz)
  rwa [φ.right_inv hz] at this

/-- The coefficient, computed with another primitive. -/
theorem pullCoeff_eq (hf : IsCompMap X p f) {q : X.S} {z : ℂ} (hz : z ∈ φ.target)
    (h : IsPrimAt P q (f (φ.symm z))) :
    pullCoeff P f φ z = deriv (fun w => P q (f (φ.symm w))) z := by
  obtain ⟨c, hc⟩ := h
  have h1 : ∀ᶠ w in 𝓝 z, P q (f (φ.symm w)) = P (f (φ.symm z)) (f (φ.symm w)) + c :=
    (hf.cont.continuousAt.comp (φ.continuousAt_symm hz)).eventually hc
  rw [Filter.EventuallyEq.deriv_eq h1, deriv_add_const]
  rfl

/-- The coefficient is a holomorphic function. -/
theorem differentiableAt_pullCoeff (hP : LocalForm X p P) (hf : IsCompMap X p f)
    (hφ : P1soHolChart X φ) {z : ℂ} (hz : z ∈ φ.target) (hC : φ.symm z ∈ connectedComponent p) :
    DifferentiableAt ℂ (pullCoeff P f φ) z := by
  have hself : IsPrimAt P (f (φ.symm z)) (f (φ.symm z)) :=
    ⟨0, Eventually.of_forall fun _ => (add_zero _).symm⟩
  refine (analyticAt_pull hP hf hφ hz hC hself).deriv.differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [φ.open_target.mem_nhds hz, (hf.cont.continuousAt.comp
    (φ.continuousAt_symm hz)).eventually (hP.co _ (hf.maps hC))] with w hw hw'
  exact pullCoeff_eq hf hw hw'

/-- **The bound for the integrals of `|f^*α|²` over the discs in charts**, the same for all `f`. -/
theorem exists_area_bound (hP : LocalForm X p P) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
    ∀ (f : X.S → X.S), IsCompMap X p f → ∀ φ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X φ →
      ∀ D : Set ℂ, IsOpen D → D ⊆ φ.target → (∀ z ∈ D, φ.symm z ∈ connectedComponent p) →
        ∫⁻ z in D, ‖pullCoeff P f φ z‖ₑ ^ 2 ≤ M := by
  classical
  have hd := fun q : connectedComponent p => exists_disc hP q.2 univ_mem
  choose ψ hψ hqs h0 R hR hRt hRp using hd
  set O : connectedComponent p → Set X.S := fun q => (ψ q).source ∩ ψ q ⁻¹' ball 0 (R q) with hO
  have hOo : ∀ q, IsOpen (O q) := fun q => (ψ q).isOpen_inter_preimage isOpen_ball
  obtain ⟨T, hT⟩ := (isClosed_connectedComponent (x := p)).isCompact.elim_finite_subcover O hOo
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hqs ⟨y, hy⟩, by
      rw [mem_preimage, h0 ⟨y, hy⟩]; exact mem_ball_self (hR _)⟩
  set E : connectedComponent p → ℝ≥0∞ := fun q =>
    ∫⁻ w in ball 0 (R q), ‖deriv (fun z => P q.1 ((ψ q).symm z)) w‖ₑ ^ 2 with hE
  have han : ∀ q, ∀ w ∈ closedBall (0 : ℂ) (R q),
      AnalyticAt ℂ (fun z => P q.1 ((ψ q).symm z)) w := fun q w hw =>
    analyticAt_prim hP (hψ q) (hRt q hw) (hRp q w hw).1 (hRp q w hw).2.1
  refine ⟨∑ q ∈ T, E q, ENNReal.sum_ne_top.2 fun q _ => ?_, fun f hf φ hφ D hDo hDt hDC => ?_⟩
  · have hc : ContinuousOn (fun w => ‖deriv (fun z => P q.1 ((ψ q).symm z)) w‖)
        (closedBall 0 (R q)) := fun w hw => (han q w hw).deriv.continuousAt.norm.continuousWithinAt
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) (R q)).exists_bound_of_continuousOn hc
    refine ((setLIntegral_mono' measurableSet_ball (g := fun _ => ENNReal.ofReal K ^ 2)
      fun w hw => ?_).trans_lt ?_).ne
    · have := hK w (ball_subset_closedBall hw)
      rw [norm_norm] at this
      rw [← ofReal_norm]
      gcongr
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) measure_ball_lt_top
  · set A : connectedComponent p → Set ℂ := fun q => D ∩ (fun z => f (φ.symm z)) ⁻¹' O q with hAdef
    have hAo : ∀ q, IsOpen (A q) := fun q => (hf.cont.comp_continuousOn
      (φ.continuousOn_symm.mono hDt)).isOpen_inter_preimage hDo (hOo q)
    have hcov : D ⊆ ⋃ q : T, A q := fun z hz => by
      obtain ⟨q, hq⟩ := mem_iUnion.1 (hT (hf.maps (hDC z hz)))
      obtain ⟨hqT, hq⟩ := mem_iUnion.1 hq
      exact mem_iUnion.2 ⟨⟨q, hqT⟩, hz, hq⟩
    calc _ ≤ ∫⁻ z in ⋃ q : T, A q, ‖pullCoeff P f φ z‖ₑ ^ 2 := lintegral_mono_set hcov
      _ ≤ ∑' q : T, ∫⁻ z in A q, ‖pullCoeff P f φ z‖ₑ ^ 2 := lintegral_iUnion_le _ _
      _ = ∑ q : T, ∫⁻ z in A q, ‖pullCoeff P f φ z‖ₑ ^ 2 := tsum_fintype _
      _ ≤ ∑ q : T, E q := Finset.sum_le_sum fun q _ => ?_
      _ = ∑ q ∈ T, E q := Finset.sum_coe_sort T E
    set τ : ℂ → ℂ := fun z => ψ q (f (φ.symm z)) with hτ
    have hsy : ∀ z ∈ A q, (ψ q).symm (τ z) = f (φ.symm z) := fun z hz => (ψ q).left_inv hz.2.1
    have hball : MapsTo τ (A q) (ball 0 (R q)) := fun z hz => hz.2.2
    have hτd : ∀ z ∈ A q, DifferentiableAt ℂ τ z := fun z hz => by
      have := (hf.hol _ _ (p1ua_hol_chart (hψ q) hz.2.1)).read hφ (φ.map_target (hDt hz.1))
      rw [φ.right_inv (hDt hz.1)] at this
      exact this.differentiableAt
    have hτi : InjOn τ (A q) := fun a ha b hb hab =>
      φ.symm.injOn (hDt ha.1) (hDt hb.1) (hf.inj ((ψ q).injOn ha.2.1 hb.2.1 hab))
    refine le_trans (le_of_eq ?_) (lintegral_comp_le (g := fun z => P q.1.1 ((ψ q).symm z)) (hAo q)
      hτd hτi hball fun z hz => (han q _ (ball_subset_closedBall (hball hz))).differentiableAt)
    refine setLIntegral_congr_fun (hAo q).measurableSet fun z hz => ?_
    have h1 : IsPrimAt P q.1.1 (f (φ.symm z)) := by
      have := (hRp q (τ z) (ball_subset_closedBall (hball hz))).2.1
      rwa [hsy z hz] at this
    rw [pullCoeff_eq hf (hDt hz.1) h1]
    congr 2
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(hAo q).mem_nhds hz] with w hw
    rw [hsy w hw]

/-- **The coefficients of the pull-backs `f^*α` are bounded near a point by a constant which does
not depend on `f`.** -/
theorem exists_coeff_bound (hP : LocalForm X p P) {φ : OpenPartialHomeomorph X.S ℂ}
    (hφ : P1soHolChart X φ) {a : ℂ} {r : ℝ} (hr : 0 < r) (hrt : ball a (2 * r) ⊆ φ.target)
    (hC : ∀ z ∈ ball a (2 * r), φ.symm z ∈ connectedComponent p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f, IsCompMap X p f → ∀ z ∈ ball a r, ‖pullCoeff P f φ z‖ ≤ K := by
  obtain ⟨M, hM, h⟩ := exists_area_bound hP
  set κ : ℝ≥0∞ := ENNReal.ofReal (r / 2) * (ENNReal.ofReal (r / 2) * ENNReal.ofReal (2 * Real.pi))
    with hκ
  have hκ0 : κ ≠ 0 := by
    have := Real.pi_pos
    simp only [hκ, ne_eq, mul_eq_zero, ENNReal.ofReal_eq_zero, not_or, not_le]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hκt : κ ≠ ⊤ := by
    simp only [hκ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  refine ⟨1 + (M / κ).toReal, by positivity, fun f hf z hz => ?_⟩
  have hsub : ball z r ⊆ ball a (2 * r) := ball_subset_ball' (by
    have := mem_ball.1 hz; linarith)
  have h1 := enorm_sq_le_lintegral (h := pullCoeff P f φ) hr fun w hw =>
    (differentiableAt_pullCoeff hP hf hφ (hrt (hsub hw)) (hC w (hsub hw))).differentiableWithinAt
  have h2 := h1.trans (h f hf φ hφ (ball z r) isOpen_ball (hsub.trans hrt)
    fun w hw => hC w (hsub hw))
  have h3 : ‖pullCoeff P f φ z‖ₑ ^ 2 ≤ M / κ := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hκ0) (Or.inl hκt)]
    refine le_trans (le_of_eq ?_) h2
    rw [hκ]; ring
  have hfin : M / κ ≠ ⊤ := ENNReal.div_ne_top hM hκ0
  have h4 := ENNReal.toReal_mono hfin h3
  rw [ENNReal.toReal_pow, toReal_enorm] at h4
  nlinarith [norm_nonneg (pullCoeff P f φ z), sq_nonneg (‖pullCoeff P f φ z‖ - 1)]

end GWMemoir.General
