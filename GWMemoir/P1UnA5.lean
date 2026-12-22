import GWMemoir.P1UnA4
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Poincaré inequality on a component, and limits in `L²` near a point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.2 (p. 3).

`L²` norms on small squares in two holomorphic charts at a point are comparable.  With the
inequality on squares and the connectedness of a component `C` this gives: for `p ∈ C` there is a
linear functional `c` on the smooth functions (the mean value on a square at `p`) such that near
each point of `C` the `L²` norm of `f - c(f)` is bounded by the Dirichlet integral.

* **`p1ua_transfer`**: the comparison of the integrals in two charts.
* `P1uaGood A c y`, `p1ua_good_nhds`, **`p1ua_exists_mean`**: the inequality at all points of `C`.
* `P1uaL2 h U y`: `h_n → U` in `L²` near `y`; `P1uaL2.eventually`, `P1uaL2.unique`,
  `P1uaL2.add_right`.
* `p1ua_L2_lim`, `p1ua_L2_test`: completeness, and convergence of the integrals against a
  continuous function.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Complex (I)

noncomputable section

namespace GWMemoir

/-! ## 1. Squares and integrals of continuous functions on them -/

lemma p1ua_exists_sq {a : ℂ} {N : Set ℂ} (hN : N ∈ 𝓝 a) : ∃ t > 0, p1uaSq a t ⊆ N := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
  exact ⟨r / 2, by positivity, p1ua_sq_sub_ball.trans (by rwa [mul_div_cancel₀ _ two_ne_zero])⟩

lemma p1ua_sq_mono {a : ℂ} {s t : ℝ} (h : t ≤ s) : p1uaSq a t ⊆ p1uaSq a s := fun z hz => by
  rw [p1ua_mem_sq] at hz ⊢
  exact ⟨hz.1.trans h, hz.2.trans h⟩

lemma p1ua_mem_sq_self (a : ℂ) {s : ℝ} (hs : 0 < s) : a ∈ p1uaSq a s := by
  rw [p1ua_mem_sq]; simp [hs.le]

lemma p1ua_sq_nhds (a : ℂ) {s : ℝ} (hs : 0 < s) : p1uaSq a s ∈ 𝓝 a :=
  mem_of_superset (closedBall_mem_nhds a hs) (p1ua_ball_sub_sq a s)

lemma p1ua_sq_vol_pos (a : ℂ) {s : ℝ} (hs : 0 < s) : 0 < volume.real (p1uaSq a s) := by
  refine ENNReal.toReal_pos ?_ (p1ua_sq_compact a s).measure_lt_top.ne
  exact (Measure.measure_pos_of_mem_nhds volume (p1ua_sq_nhds a hs)).ne'

lemma p1ua_int_mono {Q Q' : Set ℂ} (hQ' : IsCompact Q') (h : Q ⊆ Q') {F : ℂ → ℝ}
    (hF : ContinuousOn F Q') (h0 : ∀ z, 0 ≤ F z) : ∫ z in Q, F z ≤ ∫ z in Q', F z :=
  setIntegral_mono_set (hF.integrableOn_compact hQ') (Eventually.of_forall h0) h.eventuallyLE

lemma p1ua_intsq {Q : Set ℂ} (hQ : IsCompact Q) {f g : ℂ → ℝ} (hf : ContinuousOn f Q)
    (hg : ContinuousOn g Q) : IntegrableOn (fun z => (f z - g z) ^ 2) Q :=
  ((hf.sub hg).pow 2).integrableOn_compact hQ

/-- `∫ (f - h)² ≤ 2 ∫ (f - g)² + 2 ∫ (g - h)²`. -/
lemma p1ua_tri {Q : Set ℂ} (hQ : IsCompact Q) {f g h : ℂ → ℝ} (hf : ContinuousOn f Q)
    (hg : ContinuousOn g Q) (hh : ContinuousOn h Q) :
    ∫ z in Q, (f z - h z) ^ 2 ≤
      2 * (∫ z in Q, (f z - g z) ^ 2) + 2 * ∫ z in Q, (g z - h z) ^ 2 := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((p1ua_intsq hQ hf hg).const_mul 2) ((p1ua_intsq hQ hg hh).const_mul 2)]
  refine setIntegral_mono (p1ua_intsq hQ hf hh)
    (((p1ua_intsq hQ hf hg).const_mul 2).add ((p1ua_intsq hQ hg hh).const_mul 2)) fun z => ?_
  simp only
  nlinarith [sq_nonneg ((f z - g z) - (g z - h z))]

/-- The mean value is the best constant. -/
lemma p1ua_mean_le {Q : Set ℂ} (hQ : IsCompact Q) (hv : 0 < volume.real Q) {f : ℂ → ℝ}
    (hf : ContinuousOn f Q) (c : ℝ) :
    ∫ z in Q, (f z - (volume.real Q)⁻¹ * ∫ w in Q, f w) ^ 2 ≤ ∫ z in Q, (f z - c) ^ 2 := by
  have i1 := hf.integrableOn_compact (μ := volume) hQ
  have i2 : IntegrableOn (fun z => f z ^ 2) Q := (hf.pow 2).integrableOn_compact hQ
  have ic : ∀ a : ℝ, IntegrableOn (fun _ : ℂ => a) Q := fun a =>
    integrableOn_const hQ.measure_lt_top.ne
  have e : ∀ a : ℝ, ∫ z in Q, (f z - a) ^ 2 =
      (∫ z in Q, f z ^ 2) - 2 * a * (∫ z in Q, f z) + volume.real Q * a ^ 2 := fun a => by
    have e1 : (fun z => (f z - a) ^ 2) = fun z => f z ^ 2 - 2 * a * f z + a ^ 2 := by
      funext z; ring
    have i3 : IntegrableOn (fun z => 2 * a * f z) Q := i1.const_mul _
    have i4 : IntegrableOn (fun z => f z ^ 2 - 2 * a * f z) Q := i2.sub i3
    rw [e1, integral_add i4 (ic _), integral_sub i2 i3,
      integral_const_mul, setIntegral_const, smul_eq_mul]
  rw [e, e]
  set V := volume.real Q
  set M := ∫ z in Q, f z
  have h1 : V * (V⁻¹ * M - c) ^ 2 = V * (V⁻¹ * M) ^ 2 - 2 * c * M + V * c ^ 2 := by
    field_simp; ring
  have h2 : 2 * (V⁻¹ * M) * M = 2 * (V * (V⁻¹ * M) ^ 2) := by field_simp
  nlinarith [mul_nonneg hv.le (sq_nonneg (V⁻¹ * M - c))]

/-! ## 2. The comparison of two charts -/

variable {m : ℕ} {X : NodalSurface m}

/-- **The integrals of non-negative functions on squares in two charts at a point.** -/
theorem p1ua_transfer {φ ψ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ)
    (hψ : P1soHolChart X ψ) {y : X.S} (hyφ : y ∈ φ.source) (hyψ : y ∈ ψ.source) {Q : Set ℂ}
    (hQc : IsCompact Q) (hQ : Q ∈ 𝓝 (φ y)) {N : Set ℂ} (hN : N ∈ 𝓝 (ψ y)) :
    ∃ t > 0, p1uaSq (ψ y) t ⊆ ψ.target ∧ p1uaSq (ψ y) t ⊆ N ∧
      (∀ w ∈ p1uaSq (ψ y) t, ψ.symm w ∈ φ.source ∧ φ (ψ.symm w) ∈ Q) ∧
      ∃ M, 0 ≤ M ∧ ∀ F : X.S → ℝ, (∀ x, 0 ≤ F x) → ContinuousOn (p1uaRd φ F) Q →
        ∫ w in p1uaSq (ψ y) t, p1uaRd ψ F w ≤ M * ∫ z in Q, p1uaRd φ F z := by
  set σ : ℂ → ℂ := fun z => ψ (φ.symm z) with hσ
  have hσa : AnalyticAt ℂ σ (φ y) :=
    p1ua_trans_analyticAt hφ hψ (φ.map_source hyφ) (by rwa [φ.left_inv hyφ])
  set M := Complex.normSq (deriv σ (φ y)) + 1 with hM
  have hM0 : 0 ≤ M := by have := Complex.normSq_nonneg (deriv σ (φ y)); linarith
  have hB : {z | Complex.normSq (deriv σ z) < M} ∈ 𝓝 (φ y) := by
    have h1 : ContinuousAt (fun z => Complex.normSq (deriv σ z)) (φ y) :=
      Complex.continuous_normSq.continuousAt.comp hσa.deriv.continuousAt
    exact h1.eventually (gt_mem_nhds (lt_add_one _))
  have hyb : ψ.symm (ψ y) = y := ψ.left_inv hyψ
  have hτ : ContinuousAt (fun w => φ (ψ.symm w)) (ψ y) :=
    ContinuousAt.comp (g := φ) (by rw [hyb]; exact φ.continuousAt hyφ)
      (ψ.continuousAt_symm (ψ.map_source hyψ))
  have hW : ψ.target ∩ ψ.symm ⁻¹' φ.source ∩ N ∩
      (fun w => φ (ψ.symm w)) ⁻¹' (Q ∩ {z | Complex.normSq (deriv σ z) < M}) ∈ 𝓝 (ψ y) := by
    refine inter_mem (inter_mem ((p1ua_ov_open ψ φ.open_source).mem_nhds
      ⟨ψ.map_source hyψ, by rwa [mem_preimage, hyb]⟩) hN) (hτ.preimage_mem_nhds ?_)
    rw [hyb]; exact inter_mem hQ hB
  obtain ⟨t, ht, hsub⟩ := p1ua_exists_sq hW
  refine ⟨t, ht, fun w hw => (hsub hw).1.1.1, fun w hw => (hsub hw).1.2,
    fun w hw => ⟨(hsub hw).1.1.2, (hsub hw).2.1⟩, M, hM0, fun F hF0 hFc => ?_⟩
  set T := p1uaSq (ψ y) t with hT
  set O := ψ.symm '' T with hO
  have hOψ : O ⊆ ψ.source := by
    rintro _ ⟨w, hw, rfl⟩; exact ψ.map_target (hsub hw).1.1.1
  have hOφ : O ⊆ φ.source := by
    rintro _ ⟨w, hw, rfl⟩; exact (hsub hw).1.1.2
  have e1 : p1uaOv ψ O = T := by
    ext w
    constructor
    · rintro ⟨hw, w', hw', h⟩
      rwa [← ψ.symm.injOn (hsub hw').1.1.1 hw h]
    · exact fun hw => ⟨(hsub hw).1.1.1, w, hw, rfl⟩
  have e2 : p1uaOv φ O = (fun w => φ (ψ.symm w)) '' T := by
    rw [← p1ua_trans_image hOψ hOφ, e1]
  have hAQ : p1uaOv φ O ⊆ Q ∩ {z | Complex.normSq (deriv σ z) < M} := by
    rw [e2]; rintro _ ⟨w, hw, rfl⟩; exact (hsub hw).2
  have hAm : MeasurableSet (p1uaOv φ O) := by
    rw [e2]
    refine ((p1ua_sq_compact _ _).image_of_continuousOn ?_).isClosed.measurableSet
    exact φ.continuousOn.comp (ψ.continuousOn_symm.mono fun w hw => (hsub hw).1.1.1)
      fun w hw => (hsub hw).1.1.2
  have hint : IntegrableOn (p1uaRd φ F) Q := hFc.integrableOn_compact hQc
  rw [← e1, p1ua_trans_integral hφ hψ hAm hOφ hOψ]
  calc ∫ z in p1uaOv φ O, Complex.normSq (deriv σ z) * p1uaRd ψ F (ψ (φ.symm z))
      ≤ ∫ z in p1uaOv φ O, M * p1uaRd φ F z := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z =>
          mul_nonneg (Complex.normSq_nonneg _) (hF0 _))
          ((hint.mono_set (hAQ.trans inter_subset_left)).const_mul _) ?_
        filter_upwards [ae_restrict_mem hAm] with z hz
        have : p1uaRd ψ F (ψ (φ.symm z)) = p1uaRd φ F z := by
          simp only [p1uaRd]; rw [ψ.left_inv (hOψ hz.2)]
        rw [this]
        exact mul_le_mul_of_nonneg_right (hAQ hz).2.le (hF0 _)
    _ = M * ∫ z in p1uaOv φ O, p1uaRd φ F z := integral_const_mul _ _
    _ ≤ M * ∫ z in Q, p1uaRd φ F z := mul_le_mul_of_nonneg_left
        (p1ua_int_mono hQc (hAQ.trans inter_subset_left) hFc fun z => hF0 _) hM0

/-! ## 3. The Poincaré inequality on a component -/

lemma P1uaV.rd_cont {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) (f : P1uaV X) :
    ContinuousOn (p1uaRd φ f) φ.target :=
  (p1ua_rd_contDiffOn hφ fun x _ => f.sm x).continuousOn

/-- Near `y` the `L²` norm of `f - c(f)` is bounded by the Dirichlet integral. -/
def P1uaGood (A : P1uaAt X) (c : P1uaV X → ℝ) (y : X.S) : Prop :=
  ∃ φ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X φ ∧ y ∈ φ.source ∧ ∃ s > 0,
    p1uaSq (φ y) s ⊆ φ.target ∧ ∃ K, ∀ f : P1uaV X,
      ∫ z in p1uaSq (φ y) s, (p1uaRd φ f z - c f) ^ 2 ≤ K * A.D f f

variable {A : P1uaAt X} {c : P1uaV X → ℝ}

/-- The inequality in any chart, on a small square. -/
lemma P1uaGood.read {y : X.S} (h : P1uaGood A c y) {ψ : OpenPartialHomeomorph X.S ℂ}
    (hψ : P1soHolChart X ψ) (hy : y ∈ ψ.source) {N : Set ℂ} (hN : N ∈ 𝓝 (ψ y)) :
    ∃ t > 0, p1uaSq (ψ y) t ⊆ ψ.target ∧ p1uaSq (ψ y) t ⊆ N ∧ ∃ K, ∀ f : P1uaV X,
      ∫ z in p1uaSq (ψ y) t, (p1uaRd ψ f z - c f) ^ 2 ≤ K * A.D f f := by
  obtain ⟨φ, hφ, hyφ, s, hs, hst, K, hK⟩ := h
  obtain ⟨t, ht, h1, h2, -, M, hM, h3⟩ := p1ua_transfer hφ hψ hyφ hy (p1ua_sq_compact _ s)
    (p1ua_sq_nhds _ hs) hN
  refine ⟨t, ht, h1, h2, M * K, fun f => ?_⟩
  have := h3 (fun x => (f x - c f) ^ 2) (fun x => sq_nonneg _)
    ((((f.rd_cont hφ).mono hst).sub continuousOn_const).pow 2)
  rw [mul_assoc]
  exact this.trans (mul_le_mul_of_nonneg_left (hK f) hM)

/-- **The inequality spreads over a square.** -/
lemma p1ua_good_nhds (y : X.S) :
    ∃ N ∈ 𝓝 y, ∀ z ∈ N, P1uaGood A c z → ∀ z' ∈ N, P1uaGood A c z' := by
  obtain ⟨φ, hφ, hy, -⟩ := p1so_exists_holChart X y
  obtain ⟨s, hs, hst⟩ := p1ua_exists_sq (φ.open_target.mem_nhds (φ.map_source hy))
  set S := p1uaSq (φ y) s with hS
  have hSc := p1ua_sq_compact (φ y) s
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ y) s, inter_mem (φ.open_source.mem_nhds hy)
    ((φ.continuousAt hy).preimage_mem_nhds (ball_mem_nhds _ hs)), fun z hz hzg z' hz' => ?_⟩
  have hbS : ball (φ y) s ⊆ S := ball_subset_closedBall.trans (p1ua_ball_sub_sq _ _)
  obtain ⟨t, ht, -, htS, K, hK⟩ := hzg.read hφ hz.1 (isOpen_ball.mem_nhds hz.2)
  obtain ⟨t', ht', ht'S⟩ := p1ua_exists_sq (isOpen_ball.mem_nhds hz'.2)
  set T := p1uaSq (φ z) t with hT
  have hTS : T ⊆ S := htS.trans hbS
  have hTc := p1ua_sq_compact (φ z) t
  have hTv : 0 < volume.real T := p1ua_sq_vol_pos _ ht
  refine ⟨φ, hφ, hz'.1, t', ht', (ht'S.trans hbS).trans hst,
    2 * (8 * s ^ 2) + 2 * (volume.real S * (2 * (8 * s ^ 2 + K) / volume.real T)), fun f => ?_⟩
  have hfc : ContinuousOn (p1uaRd φ f) S := (f.rd_cont hφ).mono hst
  obtain ⟨c', hc'⟩ := p1ua_poincare hs φ.open_target hst
    ((p1ua_rd_contDiffOn hφ fun x _ => f.sm x).of_le (by simp))
  have hc'' : ∫ z in S, (p1uaRd φ f z - c') ^ 2 ≤ 8 * s ^ 2 * A.D f f :=
    hc'.trans (mul_le_mul_of_nonneg_left (A.D_ge hφ f hSc hst) (by positivity))
  -- the two constants
  have h1 : volume.real T * (c' - c f) ^ 2 ≤ 2 * (8 * s ^ 2 + K) * A.D f f := by
    have h2 := p1ua_tri hTc (f := fun _ => c') (g := p1uaRd φ f) (h := fun _ => c f)
      continuousOn_const (hfc.mono hTS) continuousOn_const
    rw [setIntegral_const, smul_eq_mul] at h2
    have h3 : ∫ z in T, (c' - p1uaRd φ f z) ^ 2 ≤ 8 * s ^ 2 * A.D f f := by
      have e : (fun z => (c' - p1uaRd φ f z) ^ 2) = fun z => (p1uaRd φ f z - c') ^ 2 := by
        funext z; ring
      rw [e]
      exact (p1ua_int_mono hSc hTS ((hfc.sub continuousOn_const).pow 2)
        fun z => sq_nonneg _).trans hc''
    linarith [hK f]
  have h4 : (c' - c f) ^ 2 ≤ 2 * (8 * s ^ 2 + K) / volume.real T * A.D f f := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hTv]; linarith
  have h5 := p1ua_tri hSc (f := p1uaRd φ f) (g := fun _ => c') (h := fun _ => c f)
    hfc continuousOn_const continuousOn_const
  rw [setIntegral_const, smul_eq_mul] at h5
  have h6 := mul_le_mul_of_nonneg_left h4 (measureReal_nonneg (μ := volume) (s := S))
  calc _ ≤ ∫ z in S, (p1uaRd φ f z - c f) ^ 2 := p1ua_int_mono hSc (ht'S.trans hbS)
        ((hfc.sub continuousOn_const).pow 2) fun z => sq_nonneg _
    _ ≤ _ := by nlinarith

/-- **The Poincaré inequality on a component**: there is a linear functional `c` such that near
each point of the component of `p` the `L²` norm of `f - c(f)` is bounded by the Dirichlet
integral. -/
theorem p1ua_exists_mean (A : P1uaAt X) (p : X.S) : ∃ c : P1uaV X → ℝ,
    (∀ f g, c (f - g) = c f - c g) ∧ ∀ y ∈ connectedComponent p, P1uaGood A c y := by
  obtain ⟨φ, hφ, hp, -⟩ := p1so_exists_holChart X p
  obtain ⟨s, hs, hst⟩ := p1ua_exists_sq (φ.open_target.mem_nhds (φ.map_source hp))
  set S := p1uaSq (φ p) s with hS
  have hSc := p1ua_sq_compact (φ p) s
  have hfc : ∀ f : P1uaV X, ContinuousOn (p1uaRd φ f) S := fun f => (f.rd_cont hφ).mono hst
  refine ⟨fun f => (volume.real S)⁻¹ * ∫ w in S, p1uaRd φ f w, fun f g => ?_, ?_⟩
  · rw [← mul_sub, ← integral_sub ((hfc f).integrableOn_compact hSc)
      ((hfc g).integrableOn_compact hSc)]
    rfl
  · set c : P1uaV X → ℝ := fun f => (volume.real S)⁻¹ * ∫ w in S, p1uaRd φ f w with hc
    have h0 : P1uaGood A c p := by
      refine ⟨φ, hφ, hp, s, hs, hst, 8 * s ^ 2, fun f => ?_⟩
      obtain ⟨c', hc'⟩ := p1ua_poincare hs φ.open_target hst
        ((p1ua_rd_contDiffOn hφ fun x _ => f.sm x).of_le (by simp))
      exact (p1ua_mean_le hSc (p1ua_sq_vol_pos _ hs) (hfc f) c').trans
        (hc'.trans (mul_le_mul_of_nonneg_left (A.D_ge hφ f hSc hst) (by positivity)))
    have hcl : IsClopen {y | P1uaGood A c y} := by
      constructor
      · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
        intro y hy
        obtain ⟨N, hN, h⟩ := p1ua_good_nhds (A := A) (c := c) y
        filter_upwards [hN] with z hz hzg using hy (h z hz hzg y (mem_of_mem_nhds hN))
      · rw [isOpen_iff_mem_nhds]
        intro y hy
        obtain ⟨N, hN, h⟩ := p1ua_good_nhds (A := A) (c := c) y
        filter_upwards [hN] with z hz using h y (mem_of_mem_nhds hN) hy z hz
    exact fun y hy => hcl.connectedComponent_subset h0 hy

/-! ## 4. Convergence in `L²` near a point -/

/-- `h_n → U` in `L²` on a square in the chart `φ`, all functions being continuous there. -/
structure P1uaL2On (φ : OpenPartialHomeomorph X.S ℂ) (Q : Set ℂ) (h : ℕ → X.S → ℝ)
    (U : X.S → ℝ) : Prop where
  cU : ContinuousOn (p1uaRd φ U) Q
  ch : ∀ n, ContinuousOn (p1uaRd φ (h n)) Q
  lim : Tendsto (fun n => ∫ z in Q, (p1uaRd φ (h n) z - p1uaRd φ U z) ^ 2) atTop (𝓝 0)

/-- **`h_n → U` in `L²` near `y`.** -/
def P1uaL2 (h : ℕ → X.S → ℝ) (U : X.S → ℝ) (y : X.S) : Prop :=
  ∃ φ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X φ ∧ y ∈ φ.source ∧ ∃ s > 0,
    p1uaSq (φ y) s ⊆ φ.target ∧ P1uaL2On φ (p1uaSq (φ y) s) h U

variable {h : ℕ → X.S → ℝ} {U U' : X.S → ℝ} {y : X.S}

lemma P1uaL2On.mono {φ : OpenPartialHomeomorph X.S ℂ} {Q Q' : Set ℂ} (hh : P1uaL2On φ Q h U)
    (hQ : IsCompact Q) (hs : Q' ⊆ Q) : P1uaL2On φ Q' h U where
  cU := hh.cU.mono hs
  ch n := (hh.ch n).mono hs
  lim := squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun n => p1ua_int_mono hQ hs (((hh.ch n).sub hh.cU).pow 2) fun _ => sq_nonneg _) hh.lim

/-- The convergence in any chart, on a small square. -/
lemma P1uaL2.read (hh : P1uaL2 h U y) {ψ : OpenPartialHomeomorph X.S ℂ} (hψ : P1soHolChart X ψ)
    (hy : y ∈ ψ.source) {N : Set ℂ} (hN : N ∈ 𝓝 (ψ y)) :
    ∃ t > 0, p1uaSq (ψ y) t ⊆ ψ.target ∧ p1uaSq (ψ y) t ⊆ N ∧
      P1uaL2On ψ (p1uaSq (ψ y) t) h U := by
  obtain ⟨φ, hφ, hyφ, s, hs, hst, hL⟩ := hh
  obtain ⟨t, ht, h1, h2, h2', M, hM, h3⟩ := p1ua_transfer hφ hψ hyφ hy (p1ua_sq_compact _ s)
    (p1ua_sq_nhds _ hs) hN
  have hc : ∀ F : X.S → ℝ, ContinuousOn (p1uaRd φ F) (p1uaSq (φ y) s) →
      ContinuousOn (p1uaRd ψ F) (p1uaSq (ψ y) t) := fun F hF => by
    have h4 : ContinuousOn (fun w => φ (ψ.symm w)) (p1uaSq (ψ y) t) :=
      φ.continuousOn.comp (ψ.continuousOn_symm.mono h1) fun w hw => (h2' w hw).1
    refine (hF.comp h4 fun w hw => (h2' w hw).2).congr fun w hw => ?_
    simp only [p1uaRd, comp_apply]
    rw [φ.left_inv (h2' w hw).1]
  refine ⟨t, ht, h1, h2, hc _ hL.cU, fun n => hc _ (hL.ch n), ?_⟩
  have h5 := hL.lim.const_mul M
  rw [mul_zero] at h5
  exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun n => h3 (fun x => (h n x - U x) ^ 2) (fun _ => sq_nonneg _)
      (((hL.ch n).sub hL.cU).pow 2)) h5

lemma P1uaL2.eventually (hh : P1uaL2 h U y) : ∀ᶠ z in 𝓝 y, P1uaL2 h U z := by
  obtain ⟨φ, hφ, hyφ, s, hs, hst, hL⟩ := hh
  filter_upwards [φ.open_source.mem_nhds hyφ,
    (φ.continuousAt hyφ).preimage_mem_nhds (ball_mem_nhds _ hs)] with z hz hz'
  obtain ⟨t, ht, h1⟩ := p1ua_exists_sq (isOpen_ball.mem_nhds hz')
  have h2 := h1.trans (ball_subset_closedBall.trans (p1ua_ball_sub_sq _ _))
  exact ⟨φ, hφ, hz, t, ht, h2.trans hst, hL.mono (p1ua_sq_compact _ _) h2⟩

/-- **The limit is unique.** -/
theorem P1uaL2.unique (hh : P1uaL2 h U y) (hh' : P1uaL2 h U' y) : U y = U' y := by
  obtain ⟨φ, hφ, hyφ, s, hs, hst, hL⟩ := hh
  obtain ⟨t, ht, h1, h2, hL'⟩ := hh'.read hφ hyφ (p1ua_sq_nhds _ hs)
  set T := p1uaSq (φ y) t with hT
  have hTc := p1ua_sq_compact (φ y) t
  have hL := hL.mono (p1ua_sq_compact _ _) h2
  have h3 : ∫ z in T, (p1uaRd φ U z - p1uaRd φ U' z) ^ 2 ≤ 0 := by
    have h4 : Tendsto (fun n => 2 * (∫ z in T, (p1uaRd φ (h n) z - p1uaRd φ U z) ^ 2) +
        2 * ∫ z in T, (p1uaRd φ (h n) z - p1uaRd φ U' z) ^ 2) atTop (𝓝 0) := by
      simpa using (hL.lim.const_mul 2).add (hL'.lim.const_mul 2)
    refine ge_of_tendsto' h4 fun n => ?_
    have h5 := p1ua_tri hTc hL.cU (hL.ch n) hL'.cU
    have e : (fun z => (p1uaRd φ U z - p1uaRd φ (h n) z) ^ 2) =
        fun z => (p1uaRd φ (h n) z - p1uaRd φ U z) ^ 2 := by funext z; ring
    rwa [e] at h5
  by_contra hne
  set ε := (U y - U' y) ^ 2 / 2 with hε
  have hε0 : 0 < ε := by have := sub_ne_zero.2 hne; positivity
  have hc : ContinuousAt (fun z => (p1uaRd φ U z - p1uaRd φ U' z) ^ 2) (φ y) :=
    ((hL.cU.sub hL'.cU).pow 2).continuousAt (p1ua_sq_nhds _ ht)
  have hv : (p1uaRd φ U (φ y) - p1uaRd φ U' (φ y)) ^ 2 = 2 * ε := by
    simp only [p1uaRd]; rw [φ.left_inv hyφ, hε]; ring
  obtain ⟨r, hr, h6⟩ := p1ua_exists_sq (inter_mem (p1ua_sq_nhds (φ y) ht)
    (hc.eventually (lt_mem_nhds
      (show ε < (p1uaRd φ U (φ y) - p1uaRd φ U' (φ y)) ^ 2 by rw [hv]; linarith))))
  have h7 : ∫ _ in p1uaSq (φ y) r, ε ≤ ∫ z in p1uaSq (φ y) r,
      (p1uaRd φ U z - p1uaRd φ U' z) ^ 2 := by
    refine setIntegral_mono_on (integrableOn_const (p1ua_sq_compact _ _).measure_lt_top.ne)
      ((((hL.cU.sub hL'.cU).pow 2).mono fun z hz => (h6 hz).1).integrableOn_compact
        (p1ua_sq_compact _ _)) (p1ua_sq_measurable _ _) fun z hz => (h6 hz).2.le
  have h8 : ∫ z in p1uaSq (φ y) r, (p1uaRd φ U z - p1uaRd φ U' z) ^ 2 ≤
      ∫ z in T, (p1uaRd φ U z - p1uaRd φ U' z) ^ 2 :=
    p1ua_int_mono hTc (fun z hz => (h6 hz).1) ((hL.cU.sub hL'.cU).pow 2) fun z => sq_nonneg _
  rw [setIntegral_const, smul_eq_mul] at h7
  have := mul_pos (p1ua_sq_vol_pos (φ y) hr) hε0
  linarith

/-- Adding a function which is continuous near `y`. -/
lemma P1uaL2.add_right (hh : P1uaL2 h U y) {H : X.S → ℝ} (hH : ∀ᶠ z in 𝓝 y, ContinuousAt H z) :
    P1uaL2 (fun n x => h n x + H x) (fun x => U x + H x) y := by
  have hh0 := hh
  obtain ⟨φ, hφ, hyφ, -⟩ := hh0
  have hN : φ.target ∩ φ.symm ⁻¹' {z | ContinuousAt H z} ∈ 𝓝 (φ y) := by
    refine inter_mem (φ.open_target.mem_nhds (φ.map_source hyφ))
      ((φ.continuousAt_symm (φ.map_source hyφ)).preimage_mem_nhds ?_)
    rw [φ.left_inv hyφ]; exact hH
  obtain ⟨t, ht, h1, h2, hL⟩ := hh.read hφ hyφ hN
  have hc : ContinuousOn (p1uaRd φ H) (p1uaSq (φ y) t) := fun z hz =>
    (ContinuousAt.comp (g := H) (h2 hz).2 (φ.continuousAt_symm (h2 hz).1)).continuousWithinAt
  refine ⟨φ, hφ, hyφ, t, ht, h1, hL.cU.add hc, fun n => (hL.ch n).add hc, ?_⟩
  refine hL.lim.congr fun n => integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [p1uaRd]; ring

lemma P1uaL2.congr (hh : P1uaL2 h U y) (hU : U =ᶠ[𝓝 y] U') : P1uaL2 h U' y := by
  have hh0 := hh
  obtain ⟨φ, hφ, hyφ, -⟩ := hh0
  obtain ⟨t, ht, h1, h2, hL⟩ := hh.read hφ hyφ (p1ua_comp_symm hyφ hU)
  have e : EqOn (p1uaRd φ U) (p1uaRd φ U') (p1uaSq (φ y) t) := fun z hz => h2 hz
  refine ⟨φ, hφ, hyφ, t, ht, h1, hL.cU.congr e.symm, hL.ch, hL.lim.congr fun n => ?_⟩
  exact setIntegral_congr_fun (p1ua_sq_measurable _ _) fun z hz => by rw [e hz]

/-! ## 5. Completeness -/

section Lim

variable {Q : Set ℂ} (hQ : IsCompact Q) {g : ℕ → ℂ → ℝ} (hg : ∀ n, ContinuousOn (g n) Q)

include hQ in
lemma p1ua_memLp {f : ℂ → ℝ} (hf : ContinuousOn f Q) : MemLp f 2 (volume.restrict Q) :=
  (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable hQ.isClosed.measurableSet)).2
    ((hf.pow 2).integrableOn_compact hQ)

lemma p1ua_norm_sq {μ : Measure ℂ} {f : ℂ → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, f z ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz]; simp [sq]

include hQ hg

/-- **Completeness**: a sequence which is Cauchy in `L²(Q)` has a limit. -/
theorem p1ua_L2_lim {K : ℝ}
    (hc : ∀ n k : ℕ, ∫ z in Q, (g n z - g k z) ^ 2 ≤ K * (2 / (n + 1) + 2 / (k + 1))) :
    ∃ v : ℂ → ℝ, MemLp v 2 (volume.restrict Q) ∧
      Tendsto (fun n => ∫ z in Q, (g n z - v z) ^ 2) atTop (𝓝 0) := by
  have hm : ∀ n, MemLp (g n) 2 (volume.restrict Q) := fun n => p1ua_memLp hQ (hg n)
  set G : ℕ → Lp ℝ 2 (volume.restrict Q) := fun n => (hm n).toLp (g n) with hG
  have e : ∀ n k, ‖G n - G k‖ ^ 2 = ∫ z in Q, (g n z - g k z) ^ 2 := fun n k => by
    rw [hG]
    simp only
    rw [← MemLp.toLp_sub, p1ua_norm_sq]
    rfl
  have hCau : CauchySeq G := by
    have h0 : Tendsto (fun n : ℕ => √(|K| * (4 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (|K| * 4)
      rw [mul_zero] at h1
      have h2 := h1.sqrt
      rw [Real.sqrt_zero] at h2
      refine h2.congr fun n => ?_
      congr 1; ring
    refine cauchySeq_of_le_tendsto_0 _ (fun n k N hn hk => ?_) h0
    rw [dist_eq_norm]
    refine Real.le_sqrt_of_sq_le ?_
    rw [e]
    refine (hc n k).trans ?_
    have hn' : (2 : ℝ) / (n + 1) ≤ 2 / (N + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hn)
    have hk' : (2 : ℝ) / (k + 1) ≤ 2 / (N + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hk)
    have e4 : (4 : ℝ) / (N + 1) = 2 / (N + 1) + 2 / (N + 1) := by ring
    rw [e4]
    exact mul_le_mul (le_abs_self K) (add_le_add hn' hk') (by positivity) (abs_nonneg K)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hCau
  refine ⟨v, Lp.memLp v, ?_⟩
  have h1 := ((tendsto_iff_norm_sub_tendsto_zero.1 hv).pow 2)
  rw [zero_pow two_ne_zero] at h1
  refine h1.congr fun n => ?_
  have h2 : G n - v = ((hm n).sub (Lp.memLp v)).toLp (g n - ⇑v) := by
    rw [MemLp.toLp_sub (hm n) (Lp.memLp v), Lp.toLp_coeFn]
  rw [h2, p1ua_norm_sq]
  rfl

/-- Convergence of the integrals against a continuous function. -/
theorem p1ua_L2_test {v : ℂ → ℝ} (hv : MemLp v 2 (volume.restrict Q))
    (hl : Tendsto (fun n => ∫ z in Q, (g n z - v z) ^ 2) atTop (𝓝 0)) {η : ℂ → ℝ}
    (hη : ContinuousOn η Q) :
    Tendsto (fun n => ∫ z in Q, g n z * η z) atTop (𝓝 (∫ z in Q, v z * η z)) := by
  have hm : ∀ n, MemLp (g n) 2 (volume.restrict Q) := fun n => p1ua_memLp hQ (hg n)
  have hηm := p1ua_memLp hQ hη
  have e : ∀ {f : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict Q)),
      inner ℝ (hηm.toLp η) (hf.toLp f) = ∫ z in Q, f z * η z := fun {f} hf => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hηm.coeFn_toLp] with z h1 h2
    rw [h1, h2]; simp
  have hG : Tendsto (fun n => (hm n).toLp (g n)) atTop (𝓝 (hv.toLp v)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 := hl.sqrt
    rw [Real.sqrt_zero] at h1
    refine h1.congr fun n => ?_
    rw [← MemLp.toLp_sub, ← Real.sqrt_sq (norm_nonneg _), p1ua_norm_sq]
    rfl
  have h2 := (tendsto_const_nhds (x := hηm.toLp η)).inner (𝕜 := ℝ) hG
  rw [e hv] at h2
  exact h2.congr fun n => e (hm n)

end Lim

end GWMemoir
