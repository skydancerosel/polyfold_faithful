import GWMemoir.G2B1
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Fourier series on the torus and the equation `∂̄ f = g` for smooth `g`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.1 (pp. 102–121), for the
torus of shape `τ`, `Re τ > 0`.

* `g2b_ch k`, `k ∈ ℤ × ℤ`: the characters of `S¹ × S¹`; `g2b_co f k = ∫ e_{-k} f`: the Fourier
  coefficients; **`g2b_co_D`**: `c_k(∂_v f) = 2πi (k₁ v₁ + k₂ v₂) c_k(f)` for `f` of class `C¹`;
  `g2b_co_inv`: the inversion formula for summable coefficients.
* `G2bRap a`: the families decreasing faster than every power; `g2b_co_rap`: the coefficients of a
  smooth function are of this kind; **`g2b_ser_smooth`**, `g2b_ser_D`: the series with such
  coefficients is smooth, and may be differentiated term by term.
* `g2b_mul τ k = πi (k₁/Re τ - (Im τ/Re τ) k₂ + i k₂)`: the multiplier of `½ (∂_s + i ∂_t)`; it is
  bounded below for `k ≠ 0` (`g2b_mul_inv_le`).
* **`g2b_solve_c`**: for `g : S¹ × S¹ → ℂ` smooth there is `f` smooth with
  `½ (∂_s + i∂_t) f = g - c_0(g)`.
* **`g2b_solve`**: the same with values in `(E, J)`: for `g` smooth there are `f` smooth and `v ∈ E`
  with `D_τ f + v = g`.
* **`g2b_ker`**: `D_τ f + v = 0` with `f` of class `C¹` holds only for `v = 0` and `f` constant.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter MeasureTheory

noncomputable section

namespace GWMemoir

/-- On `ℝ / ℤ` the Haar measure of total mass `1` is used, as for `UnitAddTorus.mFourierCoeff`. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ## 1. Characters and coefficients -/

section Coeff

/-- The character `e_k (t) = e^{2πi (k₁ t₁ + k₂ t₂)}` of `S¹ × S¹`. -/
def g2b_ch (k : ℤ × ℤ) (t : G1yaT) : ℂ := fourier k.1 t.1 * fourier k.2 t.2

lemma g2b_ch_continuous (k : ℤ × ℤ) : Continuous (g2b_ch k) :=
  ((fourier k.1).continuous.comp continuous_fst).mul ((fourier k.2).continuous.comp continuous_snd)

lemma g2b_ch_norm (k : ℤ × ℤ) (t : G1yaT) : ‖g2b_ch k t‖ = 1 := by
  rw [g2b_ch, norm_mul, fourier_apply, fourier_apply, Circle.norm_coe, Circle.norm_coe, one_mul]

lemma g2b_ch_add (k : ℤ × ℤ) (s t : G1yaT) : g2b_ch k (s + t) = g2b_ch k s * g2b_ch k t := by
  have h : ∀ (n : ℤ) (x y : UnitAddCircle), (fourier n (x + y) : ℂ) = fourier n x * fourier n y :=
    fun n x y => by
      rw [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]; rfl
  rw [g2b_ch, g2b_ch, g2b_ch, Prod.fst_add, Prod.snd_add, h, h]
  ring

/-- The linear form `2πi (k₁ p + k₂ q)`. -/
def g2b_lin (k : ℤ × ℤ) (p : ℝ × ℝ) : ℂ := 2 * Real.pi * Complex.I * (k.1 * p.1 + k.2 * p.2)

lemma g2b_ch_mk (k : ℤ × ℤ) (p : ℝ × ℝ) : g2b_ch k (g1ya_mk p) = Complex.exp (g2b_lin k p) := by
  change (fourier k.1 (p.1 : UnitAddCircle) : ℂ) * fourier k.2 (p.2 : UnitAddCircle) = _
  rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add, g2b_lin]
  congr 1
  push_cast
  ring

lemma g2b_ch_neg_mul (k : ℤ × ℤ) (t : G1yaT) : g2b_ch (-k) t * g2b_ch k t = 1 := by
  obtain ⟨p, rfl⟩ := g1ya_mk_surjective t
  rw [g2b_ch_mk, g2b_ch_mk, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  simp only [g2b_lin, Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

lemma g2b_ch_zero (t : G1yaT) : g2b_ch 0 t = 1 := by
  obtain ⟨p, rfl⟩ := g1ya_mk_surjective t
  rw [g2b_ch_mk, ← Complex.exp_zero]
  congr 1
  simp [g2b_lin]

local instance g2b_prob : IsProbabilityMeasure (volume : Measure G1yaT) :=
  inferInstanceAs (IsProbabilityMeasure
    ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)))

local instance g2b_inv : (volume : Measure G1yaT).IsAddLeftInvariant :=
  inferInstanceAs (Measure.IsAddLeftInvariant
    ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)))

/-- **The Fourier coefficients** of `f : S¹ × S¹ → ℂ`. -/
def g2b_co (f : G1yaT → ℂ) (k : ℤ × ℤ) : ℂ := ∫ t, g2b_ch (-k) t * f t

lemma g2b_integrable {X : Type*} [NormedAddCommGroup X] {f : G1yaT → X} (hf : Continuous f) :
    Integrable f (volume : Measure G1yaT) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma g2b_co_norm_le {f : G1yaT → ℂ} {C : ℝ} (h : ∀ t, ‖f t‖ ≤ C) (k : ℤ × ℤ) :
    ‖g2b_co f k‖ ≤ C := by
  have h1 := norm_integral_le_of_norm_le_const (μ := (volume : Measure G1yaT))
    (f := fun t => g2b_ch (-k) t * f t) (C := C)
    (ae_of_all _ fun t => by rw [norm_mul, g2b_ch_norm, one_mul]; exact h t)
  unfold g2b_co
  simpa using h1

lemma g2b_co_add {f g : G1yaT → ℂ} (hf : Continuous f) (hg : Continuous g) (k : ℤ × ℤ) :
    g2b_co (fun t => f t + g t) k = g2b_co f k + g2b_co g k := by
  unfold g2b_co
  refine Eq.trans ?_ (integral_add (g2b_integrable ((g2b_ch_continuous (-k)).mul hf))
    (g2b_integrable ((g2b_ch_continuous (-k)).mul hg)))
  exact integral_congr_ae (ae_of_all _ fun t => mul_add _ _ _)

lemma g2b_co_mul (c : ℂ) (f : G1yaT → ℂ) (k : ℤ × ℤ) :
    g2b_co (fun t => c * f t) k = c * g2b_co f k := by
  unfold g2b_co
  rw [← integral_const_mul]
  congr 1
  funext t; ring

/-- **The coefficients of a translate.** -/
lemma g2b_co_transl (f : G1yaT → ℂ) (s : G1yaT) (k : ℤ × ℤ) :
    ∫ t, g2b_ch (-k) t * f (t + s) = g2b_ch k s * g2b_co f k := by
  have e : ∀ t, g2b_ch (-k) t * f (t + s) = g2b_ch k s * (g2b_ch (-k) (t + s) * f (t + s)) := by
    intro t
    rw [g2b_ch_add, ← mul_assoc, ← mul_assoc]
    congr 1
    calc g2b_ch (-k) t = g2b_ch (-k) t * (g2b_ch (-k) s * g2b_ch k s) := by
          rw [g2b_ch_neg_mul, mul_one]
      _ = _ := by ring
  simp_rw [e]
  rw [integral_const_mul]
  congr 1
  simp_rw [add_comm _ s]
  exact integral_add_left_eq_self (μ := (volume : Measure G1yaT))
    (fun t => g2b_ch (-k) t * f t) s

/-- The derivative of `f` along the line `t + [s v]`. -/
lemma g2b_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : G1yaT → F}
    (hf : G2bC1 f) (v : ℝ × ℝ) (t : G1yaT) (s : ℝ) :
    HasDerivAt (fun s : ℝ => f (t + g1ya_mk (s • v))) (g2b_D v f (t + g1ya_mk (s • v))) s := by
  obtain ⟨p, rfl⟩ := g1ya_mk_surjective t
  have h1 : HasDerivAt (fun s : ℝ => p + s • v) v s := by
    have := ((hasDerivAt_id s).smul_const v).const_add p
    simpa using this
  have h2 := (hf.diff (p + s • v)).hasFDerivAt.comp_hasDerivAt s h1
  simp only [← g1ya_mk_add, g2b_D_mk]
  exact h2

/-- **Fourier coefficients and derivatives**: `c_k(∂_v f) = 2πi (k₁ v₁ + k₂ v₂) c_k(f)`. -/
theorem g2b_co_D {f : G1yaT → ℂ} (hf : G2bC1 f) (v : ℝ × ℝ) (k : ℤ × ℤ) :
    g2b_co (g2b_D v f) k = g2b_lin k v * g2b_co f k := by
  have hDc := hf.D_cont v
  obtain ⟨C, hC⟩ := (isCompact_range hDc).isBounded.exists_norm_le
  have hC' : ∀ t, ‖g2b_D v f t‖ ≤ C := fun t => hC _ (mem_range_self t)
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure G1yaT))
    (F := fun (s : ℝ) t => g2b_ch (-k) t * f (t + g1ya_mk (s • v)))
    (F' := fun (s : ℝ) t => g2b_ch (-k) t * g2b_D v f (t + g1ya_mk (s • v)))
    (x₀ := 0) (bound := fun _ => C) (s := univ) univ_mem
    (Eventually.of_forall fun s => ((g2b_ch_continuous _).mul
      (hf.cont.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
    (g2b_integrable ((g2b_ch_continuous _).mul (hf.cont.comp (continuous_id.add continuous_const))))
    ((g2b_ch_continuous _).mul
      (hDc.comp (continuous_id.add continuous_const))).aestronglyMeasurable
    (ae_of_all _ fun t s _ => by rw [norm_mul, g2b_ch_norm, one_mul]; exact hC' _)
    (integrable_const _)
    (ae_of_all _ fun t s _ => (g2b_line hf v t s).const_mul _)).2
  have e0 : g1ya_mk ((0 : ℝ) • v) = 0 := by rw [zero_smul]; rfl
  simp only [e0, add_zero] at h1
  have h2 : HasDerivAt (fun s : ℝ => Complex.exp (s * g2b_lin k v) * g2b_co f k)
      (g2b_lin k v * g2b_co f k) 0 := by
    have h3 : HasDerivAt (fun s : ℝ => (s : ℂ) * g2b_lin k v) (g2b_lin k v) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (g2b_lin k v)
    have h4 := (h3.cexp).mul_const (g2b_co f k)
    simpa using h4
  have e : (fun s : ℝ => ∫ t, g2b_ch (-k) t * f (t + g1ya_mk (s • v))) =
      fun s : ℝ => Complex.exp (s * g2b_lin k v) * g2b_co f k := by
    funext s
    rw [g2b_co_transl, g2b_ch_mk]
    congr 2
    simp only [g2b_lin, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    push_cast
    ring
  rw [e] at h1
  exact h1.unique h2

/-- **The inversion formula** for summable coefficients. -/
theorem g2b_co_inv {f : G1yaT → ℂ} (hf : Continuous f) (hs : Summable (g2b_co f)) (t : G1yaT) :
    HasSum (fun k => g2b_co f k * g2b_ch k t) (f t) := by
  let e : (Fin 2 → UnitAddCircle) ≃ᵐ G1yaT := MeasurableEquiv.finTwoArrow
  have hec : Continuous (e : (Fin 2 → UnitAddCircle) → G1yaT) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  let g : C(UnitAddTorus (Fin 2), ℂ) := ⟨fun x => f (e x), hf.comp hec⟩
  have hch : ∀ (n : Fin 2 → ℤ) (x : UnitAddTorus (Fin 2)),
      UnitAddTorus.mFourier n x = g2b_ch (n 0, n 1) (e x) := fun n x => by
    change ∏ i : Fin 2, (fourier (n i) (x i) : ℂ) = _
    rw [Fin.prod_univ_two]
    rfl
  have hco : ∀ n : Fin 2 → ℤ, UnitAddTorus.mFourierCoeff g n = g2b_co f (n 0, n 1) := fun n => by
    change ∫ x : Fin 2 → UnitAddCircle, UnitAddTorus.mFourier (-n) x • f (e x) =
      ∫ t : G1yaT, g2b_ch (-(n 0, n 1)) t * f t
    refine Eq.trans ?_ ((volume_preserving_finTwoArrow UnitAddCircle).integral_comp'
      (fun t : UnitAddCircle × UnitAddCircle => g2b_ch (-(n 0, n 1)) t * f t))
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change UnitAddTorus.mFourier (-n) x • f (e x) = g2b_ch (-(n 0, n 1)) (e x) * f (e x)
    rw [hch]
    rfl
  let q : (Fin 2 → ℤ) ≃ ℤ × ℤ := finTwoArrowEquiv ℤ
  have hs' : Summable (UnitAddTorus.mFourierCoeff g) :=
    ((q.summable_iff (f := g2b_co f)).2 hs).congr fun n => (hco n).symm
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs' (e.symm t)
  have h1 : (fun n => UnitAddTorus.mFourierCoeff g n • UnitAddTorus.mFourier n (e.symm t)) =
      (fun k => g2b_co f k * g2b_ch k t) ∘ q := by
    funext n
    rw [hco, hch, e.apply_symm_apply]
    rfl
  rw [h1, q.hasSum_iff] at h
  have h2 : g (e.symm t) = f t := congrArg f (e.apply_symm_apply t)
  rwa [h2] at h

/-- A continuous function with `c_k = 0` for `k ≠ 0` is constant. -/
lemma g2b_const_of_co {f : G1yaT → ℂ} (hf : Continuous f) (h : ∀ k ≠ 0, g2b_co f k = 0)
    (t : G1yaT) : f t = g2b_co f 0 := by
  have hs : Summable (g2b_co f) := summable_of_ne_finset_zero (s := {0}) fun k hk =>
    h k (by simpa using hk)
  have h1 := g2b_co_inv hf hs t
  have h2 := hasSum_single (f := fun k => g2b_co f k * g2b_ch k t) 0 fun k hk => by
    rw [h k hk, zero_mul]
  rw [h1.unique h2, g2b_ch_zero, mul_one]

end Coeff

/-! ## 2. Rapidly decreasing families -/

section Rapid

/-- The weight `1 + |k₁| + |k₂|`. -/
def g2b_w (k : ℤ × ℤ) : ℝ := 1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|

lemma g2b_w_one_le (k : ℤ × ℤ) : 1 ≤ g2b_w k := by
  have := abs_nonneg (k.1 : ℝ); have := abs_nonneg (k.2 : ℝ); unfold g2b_w; linarith

lemma g2b_w_pos (k : ℤ × ℤ) : 0 < g2b_w k := zero_lt_one.trans_le (g2b_w_one_le k)

/-- **Rapidly decreasing families** on `ℤ × ℤ`. -/
def G2bRap (a : ℤ × ℤ → ℂ) : Prop := ∀ N : ℕ, ∃ C : ℝ, ∀ k, ‖a k‖ * g2b_w k ^ N ≤ C

lemma g2b_w_summable : Summable fun k : ℤ × ℤ => (g2b_w k ^ 4)⁻¹ := by
  have h1 : Summable fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).2 one_lt_two
    have h' : Summable fun n : ℕ => ((1 + |((n : ℤ) : ℝ)|) ^ 2)⁻¹ := by
      refine ((summable_nat_add_iff 1).2 h).congr fun n => ?_
      rw [Int.cast_natCast, Nat.abs_cast, one_div]
      push_cast
      ring_nf
    refine Summable.of_nat_of_neg h' (h'.congr fun n => ?_)
    simp
  refine Summable.of_nonneg_of_le (fun k => by have := g2b_w_pos k; positivity) (fun k => ?_)
    (h1.mul_of_nonneg h1 (fun _ => by positivity) fun _ => by positivity)
  rw [← mul_inv]
  have ha := abs_nonneg (k.1 : ℝ)
  have hb := abs_nonneg (k.2 : ℝ)
  refine inv_anti₀ (by positivity) ?_
  calc (1 + |(k.1 : ℝ)|) ^ 2 * (1 + |(k.2 : ℝ)|) ^ 2 ≤ g2b_w k ^ 2 * g2b_w k ^ 2 := by
        have e1 : 1 + |(k.1 : ℝ)| ≤ g2b_w k := by unfold g2b_w; linarith
        have e2 : 1 + |(k.2 : ℝ)| ≤ g2b_w k := by unfold g2b_w; linarith
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) e1 2)
          (pow_le_pow_left₀ (by positivity) e2 2) (by positivity) (by positivity)
    _ = _ := by ring

lemma G2bRap.summable {a : ℤ × ℤ → ℂ} (ha : G2bRap a) : Summable fun k => ‖a k‖ := by
  obtain ⟨C, hC⟩ := ha 4
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (g2b_w_summable.mul_left C)
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (g2b_w_pos k) 4)]
  exact hC k

/-- A factor of polynomial growth is allowed. -/
lemma G2bRap.mul {a b : ℤ × ℤ → ℂ} (ha : G2bRap a) {B : ℝ} {M : ℕ}
    (hb : ∀ k, ‖b k‖ ≤ B * g2b_w k ^ M) : G2bRap fun k => b k * a k := fun N => by
  obtain ⟨C, hC⟩ := ha (M + N)
  have hB : 0 ≤ B := by
    have h := (norm_nonneg _).trans (hb 0)
    exact nonneg_of_mul_nonneg_left h (pow_pos (g2b_w_pos 0) M)
  refine ⟨B * C, fun k => ?_⟩
  have hw := g2b_w_pos k
  calc ‖b k * a k‖ * g2b_w k ^ N ≤ (B * g2b_w k ^ M) * ‖a k‖ * g2b_w k ^ N := by
        rw [norm_mul]; gcongr; exact hb k
    _ = B * (‖a k‖ * g2b_w k ^ (M + N)) := by ring
    _ ≤ B * C := mul_le_mul_of_nonneg_left (hC k) hB

lemma g2b_lin_norm_le (k : ℤ × ℤ) (v : ℝ × ℝ) :
    ‖g2b_lin k v‖ ≤ (2 * Real.pi * ‖v‖) * g2b_w k := by
  have h1 : |v.1| ≤ ‖v‖ := norm_fst_le v
  have h2 : |v.2| ≤ ‖v‖ := norm_snd_le v
  have hp := Real.pi_pos
  have h3 : ‖((k.1 : ℂ) * v.1 + k.2 * v.2)‖ ≤ ‖v‖ * g2b_w k := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_intCast,
      Complex.norm_intCast, Real.norm_eq_abs, Real.norm_eq_abs]
    have h4 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (k.1 : ℝ))
    have h5 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (k.2 : ℝ))
    have h6 := norm_nonneg v
    unfold g2b_w
    nlinarith
  have h7 : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    simp
  rw [g2b_lin, norm_mul, h7]
  calc 2 * Real.pi * ‖(k.1 : ℂ) * v.1 + k.2 * v.2‖ ≤ 2 * Real.pi * (‖v‖ * g2b_w k) := by gcongr
    _ = _ := by ring

/-- **The coefficients of a smooth function are rapidly decreasing.** -/
theorem g2b_co_rap {f : G1yaT → ℂ} (hf : G2bSm f) : G2bRap (g2b_co f) := fun N => by
  have hit : ∀ (v : ℝ × ℝ) (n : ℕ), G2bSm ((g2b_D v)^[n] f) ∧
      ∀ k, g2b_co ((g2b_D v)^[n] f) k = g2b_lin k v ^ n * g2b_co f k := by
    intro v n
    induction n with
    | zero => exact ⟨hf, fun k => by simp⟩
    | succ n ih =>
      rw [iterate_succ_apply']
      exact ⟨ih.1.D v, fun k => by rw [g2b_co_D ih.1.c1, ih.2, pow_succ]; ring⟩
  have hbd : ∀ v : ℝ × ℝ, ∃ C, ∀ k, ‖g2b_lin k v‖ ^ N * ‖g2b_co f k‖ ≤ C := fun v => by
    obtain ⟨C, hC⟩ := (isCompact_range (hit v N).1.c1.cont).isBounded.exists_norm_le
    refine ⟨C, fun k => ?_⟩
    rw [← norm_pow, ← norm_mul, ← (hit v N).2]
    exact g2b_co_norm_le (fun t => hC _ (mem_range_self t)) k
  obtain ⟨C₀, hC₀⟩ := (isCompact_range hf.c1.cont).isBounded.exists_norm_le
  obtain ⟨C₁, hC₁⟩ := hbd (1, 0)
  obtain ⟨C₂, hC₂⟩ := hbd (0, 1)
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have n1 : ∀ k : ℤ × ℤ, |(k.1 : ℝ)| ≤ ‖g2b_lin k (1, 0)‖ := fun k => by
    have e : ‖g2b_lin k (1, 0)‖ = 2 * Real.pi * |(k.1 : ℝ)| := by
      simp [g2b_lin, abs_of_pos Real.pi_pos]
    rw [e]; nlinarith [abs_nonneg (k.1 : ℝ)]
  have n2 : ∀ k : ℤ × ℤ, |(k.2 : ℝ)| ≤ ‖g2b_lin k (0, 1)‖ := fun k => by
    have e : ‖g2b_lin k (0, 1)‖ = 2 * Real.pi * |(k.2 : ℝ)| := by
      simp [g2b_lin, abs_of_pos Real.pi_pos]
    rw [e]; nlinarith [abs_nonneg (k.2 : ℝ)]
  refine ⟨3 ^ N * (C₀ + C₁ + C₂), fun k => ?_⟩
  have a1 := abs_nonneg (k.1 : ℝ)
  have a2 := abs_nonneg (k.2 : ℝ)
  -- the weight is at most three times the largest of its terms
  have hw : g2b_w k ^ N ≤ 3 ^ N * (1 + |(k.1 : ℝ)| ^ N + |(k.2 : ℝ)| ^ N) := by
    set M := max 1 (max |(k.1 : ℝ)| |(k.2 : ℝ)|) with hM
    have m0 : 1 ≤ M := le_max_left _ _
    have m1 : |(k.1 : ℝ)| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have m2 : |(k.2 : ℝ)| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have m3 : M ^ N ≤ 1 + |(k.1 : ℝ)| ^ N + |(k.2 : ℝ)| ^ N := by
      have p1 := pow_nonneg a1 N
      have p2 := pow_nonneg a2 N
      rcases max_choice 1 (max |(k.1 : ℝ)| |(k.2 : ℝ)|) with h | h
      · rw [hM, h, one_pow]; linarith
      · rcases max_choice |(k.1 : ℝ)| |(k.2 : ℝ)| with h' | h' <;> rw [hM, h, h'] <;> linarith
    calc g2b_w k ^ N ≤ (3 * M) ^ N :=
          pow_le_pow_left₀ (g2b_w_pos k).le (by unfold g2b_w; linarith) N
      _ = 3 ^ N * M ^ N := mul_pow _ _ _
      _ ≤ _ := by gcongr
  have b0 : ‖g2b_co f k‖ ≤ C₀ := g2b_co_norm_le (fun t => hC₀ _ (mem_range_self t)) k
  have b1 : |(k.1 : ℝ)| ^ N * ‖g2b_co f k‖ ≤ C₁ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a1 (n1 k) N) (norm_nonneg _)).trans (hC₁ k)
  have b2 : |(k.2 : ℝ)| ^ N * ‖g2b_co f k‖ ≤ C₂ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a2 (n2 k) N) (norm_nonneg _)).trans (hC₂ k)
  calc ‖g2b_co f k‖ * g2b_w k ^ N ≤
        ‖g2b_co f k‖ * (3 ^ N * (1 + |(k.1 : ℝ)| ^ N + |(k.2 : ℝ)| ^ N)) := by gcongr
    _ = 3 ^ N * (‖g2b_co f k‖ + |(k.1 : ℝ)| ^ N * ‖g2b_co f k‖ +
        |(k.2 : ℝ)| ^ N * ‖g2b_co f k‖) := by ring
    _ ≤ _ := by gcongr

/-- The series with coefficients `a`. -/
def g2b_ser (a : ℤ × ℤ → ℂ) (t : G1yaT) : ℂ := ∑' k, a k * g2b_ch k t

lemma g2b_ser_summable {a : ℤ × ℤ → ℂ} (ha : G2bRap a) (t : G1yaT) :
    Summable fun k => a k * g2b_ch k t :=
  Summable.of_norm (ha.summable.congr fun k => by rw [norm_mul, g2b_ch_norm, mul_one])

/-- `g2b_lin k` as a continuous linear map. -/
def g2b_linL (k : ℤ × ℤ) : ℝ × ℝ →L[ℝ] ℂ :=
  (2 * Real.pi * Complex.I : ℂ) •
    ((k.1 : ℂ) • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (k.2 : ℂ) • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

lemma g2b_linL_apply (k : ℤ × ℤ) (v : ℝ × ℝ) : g2b_linL k v = g2b_lin k v := rfl

lemma g2b_lin_rap {a : ℤ × ℤ → ℂ} (ha : G2bRap a) (v : ℝ × ℝ) :
    G2bRap fun k => g2b_lin k v * a k :=
  ha.mul (M := 1) fun k => by rw [pow_one]; exact g2b_lin_norm_le k v

/-- **Term by term differentiation.** -/
theorem g2b_ser_hasFDerivAt {a : ℤ × ℤ → ℂ} (ha : G2bRap a) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun q => g2b_ser a (g1ya_mk q)) p ∧ ∀ v,
      fderiv ℝ (fun q => g2b_ser a (g1ya_mk q)) p v =
        g2b_ser (fun k => g2b_lin k v * a k) (g1ya_mk p) := by
  obtain ⟨C, hC⟩ := ha 5
  have hd : ∀ (k : ℤ × ℤ) (q : ℝ × ℝ), HasFDerivAt (fun q => a k * g2b_ch k (g1ya_mk q))
      ((a k * g2b_ch k (g1ya_mk q)) • g2b_linL k) q := fun k q => by
    have h1 : HasFDerivAt (fun q => Complex.exp (g2b_linL k q))
        (Complex.exp (g2b_linL k q) • g2b_linL k) q := (g2b_linL k).hasFDerivAt.cexp
    have h2 := h1.const_mul (a k)
    rw [smul_smul] at h2
    simpa only [g2b_ch_mk, ← g2b_linL_apply] using h2
  have hb : ∀ (k : ℤ × ℤ) (q : ℝ × ℝ),
      ‖(a k * g2b_ch k (g1ya_mk q)) • g2b_linL k‖ ≤ (2 * Real.pi * C) * (g2b_w k ^ 4)⁻¹ := by
    intro k q
    have hw := g2b_w_pos k
    have h1 : ‖g2b_linL k‖ ≤ 2 * Real.pi * g2b_w k :=
      ContinuousLinearMap.opNorm_le_bound _ (by have := Real.pi_pos; positivity) fun v => by
        rw [g2b_linL_apply]
        exact (g2b_lin_norm_le k v).trans (le_of_eq (by ring))
    rw [norm_smul, norm_mul, g2b_ch_norm, mul_one, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos hw 4)]
    have hp := Real.pi_pos
    calc ‖a k‖ * ‖g2b_linL k‖ * g2b_w k ^ 4 ≤ ‖a k‖ * (2 * Real.pi * g2b_w k) * g2b_w k ^ 4 := by
          gcongr
      _ = 2 * Real.pi * (‖a k‖ * g2b_w k ^ 5) := by ring
      _ ≤ _ := by gcongr; exact hC k
  have key := hasFDerivAt_tsum (𝕜 := ℝ) (x₀ := (0 : ℝ × ℝ))
    (g2b_w_summable.mul_left (2 * Real.pi * C)) hd hb (g2b_ser_summable ha _) p
  refine ⟨key.differentiableAt, fun v => ?_⟩
  have hs : Summable fun k => (a k * g2b_ch k (g1ya_mk p)) • g2b_linL k :=
    Summable.of_norm_bounded (g2b_w_summable.mul_left (2 * Real.pi * C)) fun k => hb k p
  change fderiv ℝ (fun q => ∑' k, a k * g2b_ch k (g1ya_mk q)) p v = _
  rw [key.fderiv, ← ContinuousLinearMap.apply_apply (𝕜 := ℝ) v (∑' k, _),
    ContinuousLinearMap.map_tsum _ hs, g2b_ser]
  refine tsum_congr fun k => ?_
  change (a k * g2b_ch k (g1ya_mk p)) * g2b_lin k v = _
  ring

/-- **The series of a rapidly decreasing family is smooth.** -/
theorem g2b_ser_smooth {a : ℤ × ℤ → ℂ} (ha : G2bRap a) : G2bSm (g2b_ser a) := by
  have key : ∀ (n : ℕ) (a : ℤ × ℤ → ℂ), G2bRap a →
      ContDiff ℝ n fun q => g2b_ser a (g1ya_mk q) := by
    intro n
    induction n with
    | zero =>
      intro a ha
      exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun p =>
        (g2b_ser_hasFDerivAt ha p).1.continuousAt)
    | succ n ih =>
      intro a ha
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
      refine ⟨fun p => (g2b_ser_hasFDerivAt ha p).1, by simp, fun v => ?_⟩
      have h2 := ih _ (g2b_lin_rap ha v)
      simpa only [(g2b_ser_hasFDerivAt ha _).2] using h2
  exact contDiff_infty.2 fun n => key n a ha

/-- The derivatives of the series. -/
theorem g2b_ser_D {a : ℤ × ℤ → ℂ} (ha : G2bRap a) (v : ℝ × ℝ) :
    g2b_D v (g2b_ser a) = g2b_ser fun k => g2b_lin k v * a k := by
  funext t
  obtain ⟨p, rfl⟩ := g1ya_mk_surjective t
  rw [g2b_D_mk, (g2b_ser_hasFDerivAt ha p).2]

lemma g2b_ser_co {f : G1yaT → ℂ} (hf : G2bSm f) : g2b_ser (g2b_co f) = f := by
  funext t
  exact (g2b_co_inv hf.c1.cont (Summable.of_norm (g2b_co_rap hf).summable) t).tsum_eq

end Rapid

/-! ## 3. The scalar equation -/

section Scalar

/-- Multiplication by `i` on `ℂ`, as a real linear map. -/
def g2b_I : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) Complex.I

lemma g2b_I_apply (z : ℂ) : g2b_I z = Complex.I * z := rfl

/-- **The multiplier of `½ (∂_s + i ∂_t)`** on the torus of shape `τ`. -/
def g2b_mul (τ : ℂ) (k : ℤ × ℤ) : ℂ :=
  (1 / 2 : ℝ) • (τ.re⁻¹ • g2b_lin k (1, 0) - (τ.im / τ.re) • g2b_lin k (0, 1) +
    Complex.I * g2b_lin k (0, 1))

lemma g2b_mul_eq (τ : ℂ) (k : ℤ × ℤ) :
    g2b_mul τ k = ⟨-(Real.pi * k.2), Real.pi * (k.1 / τ.re - τ.im / τ.re * k.2)⟩ := by
  apply Complex.ext
  · simp [g2b_mul, g2b_lin]; ring
  · simp [g2b_mul, g2b_lin]; ring

lemma g2b_mul_zero (τ : ℂ) : g2b_mul τ 0 = 0 := by
  rw [g2b_mul_eq]; apply Complex.ext <;> simp

/-- The multiplier is bounded below off `k = 0`. -/
lemma g2b_mul_ge {τ : ℂ} (hτ : 0 < τ.re) {k : ℤ × ℤ} (hk : k ≠ 0) :
    (1 + τ.re)⁻¹ ≤ ‖g2b_mul τ k‖ := by
  have hpi := Real.pi_gt_three
  have h1 : ∀ n : ℤ, n ≠ 0 → (1 : ℝ) ≤ |(n : ℝ)| := fun n hn => by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  by_cases h2 : k.2 = 0
  · have hk1 : k.1 ≠ 0 := fun h => hk (Prod.ext h h2)
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [g2b_mul_eq, h2]
    simp only [Int.cast_zero, mul_zero, sub_zero]
    rw [abs_mul, abs_div, abs_of_pos hτ, abs_of_pos Real.pi_pos, ← mul_div_assoc,
      inv_eq_one_div, div_le_div_iff₀ (by linarith) hτ]
    have := h1 _ hk1
    nlinarith [mul_le_mul (by linarith : (1 : ℝ) ≤ Real.pi) this zero_le_one Real.pi_pos.le]
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [g2b_mul_eq]
    simp only [abs_neg]
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have h3 : (1 + τ.re)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have := h1 _ h2
    nlinarith

lemma g2b_mul_ne {τ : ℂ} (hτ : 0 < τ.re) {k : ℤ × ℤ} (hk : k ≠ 0) : g2b_mul τ k ≠ 0 := by
  have h := g2b_mul_ge hτ hk
  have h0 : (0 : ℝ) < (1 + τ.re)⁻¹ := by positivity
  exact norm_pos_iff.1 (h0.trans_le h)

lemma g2b_mul_inv_le {τ : ℂ} (hτ : 0 < τ.re) (k : ℤ × ℤ) : ‖(g2b_mul τ k)⁻¹‖ ≤ 1 + τ.re := by
  by_cases hk : k = 0
  · rw [hk, g2b_mul_zero, inv_zero, norm_zero]; linarith
  · rw [norm_inv]
    exact inv_le_of_inv_le₀ (by linarith) (g2b_mul_ge hτ hk)

/-- **The coefficients of `½ (∂_s + i∂_t) f`.** -/
theorem g2b_co_dbar (τ : ℂ) {f : G1yaT → ℂ} (hf : G2bC1 f) (k : ℤ × ℤ) :
    g2b_co (g2b_dbar τ g2b_I f) k = g2b_mul τ k * g2b_co f k := by
  have e : g2b_dbar τ g2b_I f = fun t =>
      ((1 / 2 * τ.re⁻¹ : ℝ) : ℂ) * g2b_D (1, 0) f t +
        ((-(1 / 2 * (τ.im / τ.re)) : ℝ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) * g2b_D (0, 1) f t := by
    funext t
    rw [g2b_dbar, g2b_I_apply]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [e]
  refine (g2b_co_add (f := fun t => _ * g2b_D (1, 0) f t) (g := fun t => _ * g2b_D (0, 1) f t)
    (continuous_const.mul (hf.D_cont _)) (continuous_const.mul (hf.D_cont _)) k).trans ?_
  rw [g2b_co_mul, g2b_co_mul, g2b_co_D hf, g2b_co_D hf, g2b_mul]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- **The scalar equation**: `½ (∂_s + i∂_t) f = g - c_0(g)` for `g` smooth. -/
theorem g2b_solve_c {τ : ℂ} (hτ : 0 < τ.re) {g : G1yaT → ℂ} (hg : G2bSm g) :
    ∃ f : G1yaT → ℂ, G2bSm f ∧ ∀ t, g2b_dbar τ g2b_I f t = g t - g2b_co g 0 := by
  have ha : G2bRap fun k => (g2b_mul τ k)⁻¹ * g2b_co g k :=
    (g2b_co_rap hg).mul (M := 0) fun k => by rw [pow_zero, mul_one]; exact g2b_mul_inv_le hτ k
  set a := fun k => (g2b_mul τ k)⁻¹ * g2b_co g k with hadef
  have hs := g2b_ser_smooth ha
  refine ⟨g2b_ser a, hs, ?_⟩
  have hgc := hg.c1.cont
  have hc0 : Continuous fun t => g t - g2b_co g 0 := hgc.sub continuous_const
  have hu : Continuous (g2b_dbar τ g2b_I (g2b_ser a)) := hs.c1.dbar_cont τ g2b_I
  -- the coefficients of the series
  have key : ∀ t, g2b_dbar τ g2b_I (g2b_ser a) t =
      ∑' k, (g2b_mul τ k * a k) * g2b_ch k t := by
    intro t
    have s1 := g2b_ser_summable (g2b_lin_rap ha (1, 0)) t
    have s2 := g2b_ser_summable (g2b_lin_rap ha (0, 1)) t
    rw [g2b_dbar, g2b_ser_D ha, g2b_ser_D ha, g2b_I_apply, g2b_ser, g2b_ser,
      ← tsum_const_smul'' (τ.re⁻¹), ← tsum_const_smul'' (τ.im / τ.re), ← tsum_mul_left,
      ← (s1.const_smul _).tsum_sub (s2.const_smul _),
      ← ((s1.const_smul _).sub (s2.const_smul _)).tsum_add (s2.mul_left _),
      ← tsum_const_smul'']
    refine tsum_congr fun k => ?_
    rw [g2b_mul]
    simp only [Complex.real_smul]
    ring
  intro t
  have h1 := g2b_co_inv hgc (Summable.of_norm (g2b_co_rap hg).summable) t
  have h2 := h1.sub (hasSum_ite_eq (0 : ℤ × ℤ) (g2b_co g 0))
  rw [key]
  refine HasSum.tsum_eq (h2.congr_fun fun k => ?_)
  by_cases hk : k = 0
  · subst hk
    simp [g2b_mul_zero, g2b_ch_zero]
  · rw [if_neg hk, sub_zero, hadef]
    simp only
    rw [mul_inv_cancel_left₀ (g2b_mul_ne hτ hk)]

end Scalar

/-! ## 4. The equation in `(E, J)` -/

section Vector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : E →L[ℝ] E) (hJ : ∀ x, J (J x) = -x) {τ : ℂ} (hτ : 0 < τ.re)

/-- `z ↦ Re z · e + Im z · J e`, complex linear from `ℂ` to `(E, J)`. -/
def g2b_T (e : E) : ℂ →L[ℝ] E := Complex.reCLM.smulRight e + Complex.imCLM.smulRight (J e)

lemma g2b_T_apply (e : E) (z : ℂ) : g2b_T J e z = z.re • e + z.im • J e := rfl

include hJ in
lemma g2b_T_I (e : E) (z : ℂ) : g2b_T J e (g2b_I z) = J (g2b_T J e z) := by
  simp [g2b_T_apply, g2b_I_apply, hJ]
  abel

/-- `x ↦ ℓ(x) - i ℓ(J x)`, complex linear from `(E, J)` to `ℂ`. -/
def g2b_Λ (l : E →L[ℝ] ℝ) : E →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp l - g2b_I.comp (Complex.ofRealCLM.comp (l.comp J))

lemma g2b_Λ_apply (l : E →L[ℝ] ℝ) (x : E) : g2b_Λ J l x = l x - Complex.I * l (J x) := rfl

lemma g2b_Λ_re (l : E →L[ℝ] ℝ) (x : E) : (g2b_Λ J l x).re = l x := by
  simp [g2b_Λ_apply]

include hJ in
lemma g2b_Λ_J (l : E →L[ℝ] ℝ) (x : E) : g2b_Λ J l (J x) = g2b_I (g2b_Λ J l x) := by
  rw [g2b_I_apply, g2b_Λ_apply, g2b_Λ_apply, hJ, map_neg, mul_sub, ← mul_assoc, Complex.I_mul_I]
  push_cast
  ring

/-- Continuous linear forms separate the points of `E`. -/
lemma g2b_sep {x y : E} (h : ∀ l : E →L[ℝ] ℝ, l x = l y) : x = y := by
  rw [← p1wiCo_sum x, ← p1wiCo_sum y]
  exact Finset.sum_congr rfl fun i _ => by rw [h]

include hJ hτ in
/-- **The equation `D_τ f + v = g`** has a smooth solution for every smooth `g`. -/
theorem g2b_solve {g : G1yaT → E} (hg : G2bSm g) :
    ∃ (f : G1yaT → E) (v : E), G2bSm f ∧ ∀ t, g2b_dbar τ J f t + v = g t := by
  classical
  have h1 : ∀ i, ∃ u : G1yaT → ℂ, G2bSm u ∧ ∀ t, g2b_dbar τ g2b_I u t =
      ((p1wiCo E i (g t) : ℝ) : ℂ) - g2b_co (fun t => ((p1wiCo E i (g t) : ℝ) : ℂ)) 0 := fun i =>
    g2b_solve_c hτ (hg.clm (Complex.ofRealCLM.comp (p1wiCo E i)))
  choose u hu hue using h1
  set b := Module.finBasis ℝ E
  set c : Fin (Module.finrank ℝ E) → ℂ :=
    fun i => g2b_co (fun t => ((p1wiCo E i (g t) : ℝ) : ℂ)) 0
  have hsum : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      G2bSm (fun t => ∑ i ∈ s, g2b_T J (b i) (u i t)) ∧ ∀ t,
        g2b_dbar τ J (fun t => ∑ i ∈ s, g2b_T J (b i) (u i t)) t =
          ∑ i ∈ s, g2b_T J (b i) (((p1wiCo E i (g t) : ℝ) : ℂ) - c i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨contDiff_const, fun t => ?_⟩
      simpa using congrFun (g2b_dbar_const τ J (0 : E)) t
    | insert i s hi ih =>
      have e1 : (fun t => ∑ i ∈ insert i s, g2b_T J (b i) (u i t)) =
          (fun t => g2b_T J (b i) (u i t)) + fun t => ∑ i ∈ s, g2b_T J (b i) (u i t) := by
        funext t; simp [Finset.sum_insert hi]
      have h2 := (hu i).clm (g2b_T J (b i))
      rw [e1]
      refine ⟨ContDiff.add h2 ih.1, fun t => ?_⟩
      rw [g2b_dbar_add τ J h2.c1 ih.1.c1, Pi.add_apply, ih.2, Finset.sum_insert hi,
        g2b_dbar_clm τ g2b_I (g2b_T J (b i)) (g2b_T_I J hJ (b i)) (hu i).c1, hue]
  refine ⟨_, ∑ i, g2b_T J (b i) (c i), (hsum Finset.univ).1, fun t => ?_⟩
  rw [(hsum Finset.univ).2, ← Finset.sum_add_distrib]
  conv_rhs => rw [← p1wiCo_sum (g t)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, sub_add_cancel, g2b_T_apply]
  simp [b]

include hJ hτ in
/-- **`D_τ f + v = 0` only for `v = 0` and `f` constant**, `f` of class `C¹`. -/
theorem g2b_ker {f : G1yaT → E} (hf : G2bC1 f) {v : E} (h : ∀ t, g2b_dbar τ J f t + v = 0) :
    v = 0 ∧ ∀ s t, f s = f t := by
  have key : ∀ l : E →L[ℝ] ℝ, ∀ k, g2b_mul τ k * g2b_co (fun t => g2b_Λ J l (f t)) k +
      g2b_co (fun _ => g2b_Λ J l v) k = 0 := fun l k => by
    have h1 := hf.clm (g2b_Λ J l)
    rw [← g2b_co_dbar τ h1, ← g2b_co_add (h1.dbar_cont τ _) continuous_const]
    have e : (fun t => g2b_dbar τ g2b_I (fun t => g2b_Λ J l (f t)) t + g2b_Λ J l v) = 0 := by
      funext t
      rw [g2b_dbar_clm τ J (g2b_Λ J l) (g2b_Λ_J J hJ l) hf, ← map_add, h, map_zero]
      rfl
    rw [e]
    simp [g2b_co]
  have hc : ∀ (z : ℂ), g2b_co (fun _ => z) 0 = z := fun z => by simp [g2b_co, g2b_ch_zero]
  have hv : v = 0 := g2b_sep fun l => by
    have h1 := key l 0
    rw [g2b_mul_zero, zero_mul, zero_add, hc] at h1
    rw [← g2b_Λ_re J l v, h1, map_zero, Complex.zero_re]
  refine ⟨hv, fun s t => g2b_sep fun l => ?_⟩
  have h1 : ∀ k ≠ 0, g2b_co (fun t => g2b_Λ J l (f t)) k = 0 := fun k hk => by
    have h2 := key l k
    have e : g2b_co (fun _ => g2b_Λ J l v) k = 0 := by rw [hv]; simp [g2b_co]
    rw [e, add_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left (g2b_mul_ne hτ hk)
  have h2 := g2b_const_of_co (hf.clm (g2b_Λ J l)).cont h1
  rw [← g2b_Λ_re J l (f s), ← g2b_Λ_re J l (f t), h2 s, h2 t]

end Vector

end GWMemoir
