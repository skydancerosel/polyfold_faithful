import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The derivative on `L²(S¹, F)` with domain `H¹(S¹, F)`

Preparation for the asymptotic operator of Fish–Hofer, *Lectures on Polyfolds and Symplectic Field
Theory*, §18.3.2: `F` is a finite-dimensional real inner product space (`F = ℝ^{2n-2}`), `S¹ = ℝ/ℤ`.

## Main definitions

* `L2 F = L²(S¹, F)`.
* `IsDeriv u g`: `u : S¹ → F` is continuous, `g ∈ L²(S¹, F)`, and `u(t) - u(s) = ∫_s^t g`; so `u` is
  absolutely continuous with derivative `g`, that is, `u ∈ H¹(S¹, F)` and `u' = g`.
* `H1 F ⊂ L²(S¹, F)`: the subspace of such `u`, and `derivH1 : H1 F → L²(S¹, F)`.

## Main results

* `IsDeriv.unique`: `u' ` is determined by `u`.
* `solveOp : L² → C(S¹, F)`: `u = solveOp f` is the solution of `u' + u = f`
  (`isDeriv_solveOp`, `solveOp_of_isDeriv`), and **`isCompactOperator_solveOp`**.
* `IsDeriv.inner_add`: `⟨u', v⟩ + ⟨u, v'⟩ = 0`.
* `H1.exists_rep`: the continuous representative.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable (F) in
/-- `L²(S¹, F)`. -/
abbrev L2 : Type _ := Lp F 2 (volume : Measure S¹)

variable (F) in
/-- `C(S¹, F) → L²(S¹, F)`. -/
abbrev toL2 : C(S¹, F) →L[ℝ] L2 F := ContinuousMap.toLp 2 volume ℝ

theorem coeFn_toL2 [SecondCountableTopologyEither S¹ F] (u : C(S¹, F)) :
    (toL2 F u : S¹ → F) =ᵐ[volume] u := ContinuousMap.coeFn_toLp _ _

/-! ### Integrals of `L²` functions over intervals -/

section Prim

theorem ae_comp_coe {p : S¹ → Prop} (h : ∀ᵐ x ∂(volume : Measure S¹), p x) :
    ∀ᵐ t : ℝ, p (t : S¹) := by
  have h1 : ∀ n : ℤ, ∀ᵐ t : ℝ ∂((volume : Measure ℝ).restrict (Ioc (n : ℝ) (n + 1))),
      p (t : S¹) := fun n => by
    have h2 := (AddCircle.measurePreserving_mk (1 : ℝ) n).quasiMeasurePreserving.ae h
    exact h2
  have h2 : (⋃ n : ℤ, Ioc (n : ℝ) (n + 1)) = univ := iUnion_Ioc_intCast ℝ
  have h3 : ∀ᵐ t : ℝ ∂((volume : Measure ℝ).restrict (⋃ n : ℤ, Ioc (n : ℝ) (n + 1))), p (t : S¹) := by
    rw [ae_restrict_iUnion_eq, eventually_iSup]; exact h1
  rwa [h2, Measure.restrict_univ] at h3

theorem L2.memLp_restrict (g : L2 F) (s : ℝ) :
    MemLp (fun t : ℝ => g (t : S¹)) 2 (volume.restrict (Ioc s (s + 1))) :=
  (Lp.memLp g).comp_measurePreserving (AddCircle.measurePreserving_mk (1 : ℝ) s)

theorem L2.intervalIntegrable (g : L2 F) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => g (t : S¹)) volume a b := by
  have hp : Periodic (fun t : ℝ => g (t : S¹)) 1 := fun t => by
    simp only [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  refine hp.intervalIntegrable one_ne_zero (t := 0) ?_ a b
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by simp)]
  exact (g.memLp_restrict 0).integrable (by norm_num)

/-- `|∫_s^t g| ≤ |t - s|^{1/2} ‖g‖_{L²}` for `s ≤ t ≤ s + 1`. -/
theorem norm_prim_le (g : L2 F) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ s + 1) :
    ‖∫ r in s..t, g (r : S¹)‖ ≤ Real.sqrt (t - s) * ‖g‖ := by
  rw [intervalIntegral.integral_of_le hst]
  have hsub : Ioc s t ⊆ Ioc s (s + 1) := Ioc_subset_Ioc_right ht
  have hm : MemLp (fun r : ℝ => g (r : S¹)) 2 (volume.restrict (Ioc s t)) :=
    (g.memLp_restrict s).mono_measure (Measure.restrict_mono hsub le_rfl)
  have h1 : eLpNorm (fun r : ℝ => g (r : S¹)) 1 (volume.restrict (Ioc s t)) ≤
      eLpNorm (fun r : ℝ => g (r : S¹)) 2 (volume.restrict (Ioc s t)) *
        ENNReal.ofReal (t - s) ^ (1 / 2 : ℝ) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (Ioc s t))
      (p := 1) (q := 2) (by norm_num) hm.1
    rw [Measure.restrict_apply_univ, Real.volume_Ioc] at h
    convert h using 3
    norm_num
  have h2 : eLpNorm (fun r : ℝ => g (r : S¹)) 2 (volume.restrict (Ioc s t)) ≤
      eLpNorm g 2 volume := by
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans (le_of_eq ?_)
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable g)
      (AddCircle.measurePreserving_mk (1 : ℝ) s)
  have h3 : ‖∫ r in Ioc s t, g (r : S¹)‖ ≤
      (eLpNorm (fun r : ℝ => g (r : S¹)) 1 (volume.restrict (Ioc s t))).toReal := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [eLpNorm_one_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm hm.1]
  have hfin : eLpNorm g 2 volume * ENNReal.ofReal (t - s) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top g) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp))
  refine h3.trans ((ENNReal.toReal_mono hfin (h1.trans (mul_le_mul_left h2 _))).trans (le_of_eq ?_))
  rw [ENNReal.toReal_mul, ← Lp.norm_def, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (by linarith), Real.sqrt_eq_rpow, mul_comm]

/-- `g ↦ ∫_s^t g` on `L²(S¹, F)`. -/
def primL {s t : ℝ} (hst : s ≤ t) (ht : t ≤ s + 1) : L2 F →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ r in s..t, g (r : S¹)
      map_add' := fun g h => by
        rw [← intervalIntegral.integral_add (g.intervalIntegrable s t) (h.intervalIntegrable s t)]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_comp_coe (Lp.coeFn_add g h)] with r hr _
        exact hr
      map_smul' := fun c g => by
        rw [RingHom.id_apply, ← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_comp_coe (Lp.coeFn_smul c g)] with r hr _
        exact hr }
    (Real.sqrt (t - s)) fun g => norm_prim_le g hst ht

theorem primL_apply {s t : ℝ} (hst : s ≤ t) (ht : t ≤ s + 1) (g : L2 F) :
    primL hst ht g = ∫ r in s..t, g (r : S¹) := rfl

theorem primL_toL2 {s t : ℝ} (hst : s ≤ t) (ht : t ≤ s + 1) (u : C(S¹, F)) :
    primL hst ht (toL2 F u) = ∫ r in s..t, u (r : S¹) := by
  rw [primL_apply]
  refine intervalIntegral.integral_congr_ae ?_
  have h := ae_comp_coe (p := fun x => (toL2 F u : S¹ → F) x = u x) (coeFn_toL2 u)
  filter_upwards [h] with r hr _
  exact hr

end Prim

/-! ### The derivative -/

/-- **`u ∈ H¹(S¹, F)` with derivative `u' = g ∈ L²(S¹, F)`**: `u` is continuous and
`u(t) - u(s) = ∫_s^t g` for `s ≤ t ≤ s + 1`. -/
def IsDeriv (u : C(S¹, F)) (g : L2 F) : Prop :=
  ∀ s t : ℝ, s ≤ t → t ≤ s + 1 → u (t : S¹) - u (s : S¹) = ∫ r in s..t, g (r : S¹)

theorem isDeriv_iff {u : C(S¹, F)} {g : L2 F} :
    IsDeriv u g ↔ ∀ s t : ℝ, ∀ (hst : s ≤ t) (ht : t ≤ s + 1),
      u (t : S¹) - u (s : S¹) = primL hst ht g := Iff.rfl

theorem IsDeriv.add {u v : C(S¹, F)} {g h : L2 F} (hu : IsDeriv u g) (hv : IsDeriv v h) :
    IsDeriv (u + v) (g + h) := isDeriv_iff.2 fun s t hst ht => by
  rw [map_add, ← isDeriv_iff.1 hu s t hst ht, ← isDeriv_iff.1 hv s t hst ht]
  simp only [ContinuousMap.add_apply]; abel

theorem IsDeriv.smul {u : C(S¹, F)} {g : L2 F} (hu : IsDeriv u g) (c : ℝ) :
    IsDeriv (c • u) (c • g) := isDeriv_iff.2 fun s t hst ht => by
  rw [map_smul, ← isDeriv_iff.1 hu s t hst ht]
  simp only [ContinuousMap.smul_apply, smul_sub]

theorem IsDeriv.sub {u v : C(S¹, F)} {g h : L2 F} (hu : IsDeriv u g) (hv : IsDeriv v h) :
    IsDeriv (u - v) (g - h) := by
  have := hu.add (hv.smul (-1))
  simpa [sub_eq_add_neg] using this

theorem isDeriv_zero : IsDeriv (0 : C(S¹, F)) 0 := isDeriv_iff.2 fun s t hst ht => by
  rw [map_zero]; simp

/-- A function whose integrals over intervals vanish is zero. -/
theorem eq_zero_of_isDeriv_zero {g : L2 F} (h : IsDeriv (0 : C(S¹, F)) g) : g = 0 := by
  have h1 : ∀ s t : ℝ, s ≤ t → t ≤ s + 1 → ∫ r in s..t, g (r : S¹) = 0 := fun s t hst ht => by
    rw [← h s t hst ht]; simp
  have hloc : LocallyIntegrable (fun r : ℝ => g (r : S¹)) volume := by
    rw [locallyIntegrable_iff]
    intro k hk
    obtain ⟨N, hN⟩ := hk.isBounded.subset_closedBall 0
    rw [Real.closedBall_eq_Icc] at hN
    have := (g.intervalIntegrable (0 - N) (0 + N))
    rcases le_total (0 - N) (0 + N) with h0 | h0
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le h0] at this
      exact this.mono_set hN
    · have hN' : k ⊆ {0 - N} := fun x hx => by
        have := hN hx; exact le_antisymm (this.2.trans h0) this.1
      refine IntegrableOn.mono_set (t := {0 - N}) ?_ hN'
      rw [IntegrableOn, Measure.restrict_singleton, Real.volume_singleton, zero_smul]
      exact integrable_zero_measure
  have h2 := LocallyIntegrable.ae_hasDerivAt_integral hloc
  have h3 : ∀ᵐ t : ℝ, g (t : S¹) = 0 := by
    filter_upwards [h2] with t ht
    have h4 := ht (t - 1 / 2)
    have h5 : (fun u : ℝ => ∫ r in (t - 1 / 2)..u, g (r : S¹)) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds (show t - 1 / 2 < t by linarith) (show t < t + 1 / 2 by linarith)]
        with u hu
      exact h1 _ _ hu.1.le (by linarith [hu.2])
    exact h4.unique ((hasDerivAt_const t (0 : F)).congr_of_eventuallyEq h5)
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  have h6 := (AddCircle.measurePreserving_mk (1 : ℝ) 0)
  have h7 : ∀ᵐ x ∂(Measure.map (fun t : ℝ => (t : S¹)) (volume.restrict (Ioc 0 (0 + 1)))),
      g x = 0 := by
    rw [ae_map_iff h6.aemeasurable]
    · exact ae_restrict_of_ae h3
    · borelize F
      exact (Lp.stronglyMeasurable g).measurable (measurableSet_singleton 0)
  rw [h6.map_eq] at h7
  exact h7

/-- **The derivative is determined by the function.** -/
theorem IsDeriv.unique {u : C(S¹, F)} {g h : L2 F} (hg : IsDeriv u g) (hh : IsDeriv u h) : g = h := by
  have := hg.sub hh
  rw [sub_self] at this
  exact sub_eq_zero.1 (eq_zero_of_isDeriv_zero this)

/-! ### The equation `u' + u = f` for continuous `f` -/

/-- A solution of `w' = -w` on `S¹` vanishes. -/
theorem eq_zero_of_neg_deriv {w : C(S¹, F)} (h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => w (t : S¹))
    (-w (t : S¹)) t) : w = 0 := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp t • w (t : S¹)) 0 t := fun t => by
    refine ((Real.hasDerivAt_exp t).smul (h t)).congr_deriv ?_
    rw [smul_neg, neg_add_cancel]
  have h2 : ∀ s t : ℝ, Real.exp s • w (s : S¹) = Real.exp t • w (t : S¹) :=
    is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) fun t => (h1 t).deriv
  ext x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h3 := h2 (t + 1) t
  rw [show ((t + 1 : ℝ) : S¹) = (t : S¹) by simp] at h3
  rw [← sub_eq_zero, ← sub_smul] at h3
  refine (smul_eq_zero.1 h3).resolve_left ?_
  have : Real.exp t < Real.exp (t + 1) := Real.exp_lt_exp.2 (by linarith)
  exact (sub_pos.2 this).ne'

/-- The solution of `u' + u = f` on `S¹` for continuous `f`, with a bound by `‖f‖_{L²}`. -/
theorem exists_solve (f : C(S¹, F)) : ∃ u : C(S¹, F),
    (∀ t : ℝ, HasDerivAt (fun t : ℝ => u (t : S¹)) (f (t : S¹) - u (t : S¹)) t) ∧
      ‖u‖ ≤ (Real.exp 1 / (Real.exp 1 - 1) + 1) * Real.exp 1 * ‖toL2 F f‖ := by
  have he : 1 < Real.exp 1 := by have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have hfc : Continuous fun s : ℝ => Real.exp s • f (s : S¹) :=
    Real.continuous_exp.smul (f.continuous.comp (AddCircle.continuous_mk' 1))
  let G : ℝ → F := fun t => ∫ s in (0 : ℝ)..t, Real.exp s • f (s : S¹)
  have hG : ∀ t : ℝ, HasDerivAt G (Real.exp t • f (t : S¹)) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable _ _)
      hfc.aestronglyMeasurable.stronglyMeasurableAtFilter hfc.continuousAt
  let c : F := (Real.exp 1 - 1)⁻¹ • G 1
  let v : ℝ → F := fun t => Real.exp (-t) • (c + G t)
  have hv : ∀ t : ℝ, HasDerivAt v (f (t : S¹) - v t) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
      have := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      rw [mul_neg_one] at this
      exact this
    refine (h1.smul ((hG t).const_add c)).congr_deriv ?_
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, neg_smul]
    exact (sub_eq_add_neg _ _).symm
  -- periodicity
  have hper : Periodic v 1 := fun t => by
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp t • (v (t + 1) - v t)) 0 t := fun t => by
      have h1 : HasDerivAt (fun t : ℝ => v (t + 1)) (f (t : S¹) - v (t + 1)) t := by
        have := (hv (t + 1)).comp_add_const t 1
        rwa [show ((t + 1 : ℝ) : S¹) = (t : S¹) by simp] at this
      refine ((Real.hasDerivAt_exp t).smul (h1.sub (hv t))).congr_deriv ?_
      have h2 : f (t : S¹) - v (t + 1) - (f (t : S¹) - v t) + (v (t + 1) - v t) = 0 := by abel
      rw [← smul_add]
      exact (congrArg (fun z => Real.exp t • z) h2).trans (smul_zero _)
    have h2 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) t 0
    have h3 : v (0 + 1) - v 0 = 0 := by
      have hG0 : G 0 = 0 := intervalIntegral.integral_same
      simp only [v, zero_add, neg_zero, Real.exp_zero, one_smul, hG0, add_zero]
      have h4 : c + G 1 = Real.exp 1 • c := by
        have : G 1 = (Real.exp 1 - 1) • c := by
          rw [smul_smul, mul_inv_cancel₀ (sub_pos.2 he).ne', one_smul]
        rw [this, sub_smul, one_smul]; abel
      rw [h4, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, sub_self]
    rw [h3, smul_zero] at h2
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left (Real.exp_pos t).ne')
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  let u : C(S¹, F) := ⟨hper.lift, continuous_coinduced_dom.2 hvc⟩
  have hu : ∀ t : ℝ, u (t : S¹) = v t := fun t => hper.lift_coe t
  refine ⟨u, fun t => ?_, ?_⟩
  · simp only [hu]; exact hv t
  · -- the bound
    have hGb : ∀ t ∈ Icc (0 : ℝ) 1, ‖G t‖ ≤ Real.exp 1 * ‖toL2 F f‖ := fun t ht => by
      have h1 : ‖G t‖ ≤ ∫ s in (0 : ℝ)..t, Real.exp 1 * ‖f (s : S¹)‖ := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun s hs => ?_)
          ((continuous_const.mul
            (f.continuous.comp (AddCircle.continuous_mk' 1)).norm).intervalIntegrable _ _)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hs.2.trans ht.2)) (norm_nonneg _)
      refine h1.trans ?_
      rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
      -- `∫_0^t |f| ≤ ‖f‖_{L²}`
      let fn : C(S¹, ℝ) := ⟨fun x => ‖f x‖, f.continuous.norm⟩
      have h2 := norm_prim_le (toL2 ℝ fn) ht.1 (by linarith [ht.2])
      rw [← primL_apply ht.1 (by linarith [ht.2]), primL_toL2] at h2
      have h3 : ‖toL2 ℝ fn‖ ≤ ‖toL2 F f‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [coeFn_toL2 fn, coeFn_toL2 f] with x h4 h5
        rw [h4, h5]
        change ‖‖f x‖‖ ≤ _
        rw [norm_norm]
      have h6 : Real.sqrt (t - 0) ≤ 1 := by
        exact Real.sqrt_le_one.2 (by linarith [ht.2])
      calc ∫ s in (0 : ℝ)..t, ‖f (s : S¹)‖ ≤ ‖∫ s in (0 : ℝ)..t, fn (s : S¹)‖ := Real.le_norm_self _
        _ ≤ Real.sqrt (t - 0) * ‖toL2 ℝ fn‖ := h2
        _ ≤ 1 * ‖toL2 F f‖ := mul_le_mul h6 h3 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hE : 0 < Real.exp 1 - 1 := sub_pos.2 he
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) 1, (t : S¹) = x := by
      have := AddCircle.coe_image_Ico_eq (1 : ℝ) 0
      rw [zero_add] at this
      exact (this ▸ mem_univ x : x ∈ (fun t : ℝ => (t : S¹)) '' Ico 0 1)
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    rw [hu]
    have h7 : ‖c‖ ≤ (Real.exp 1 - 1)⁻¹ * (Real.exp 1 * ‖toL2 F f‖) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hE.le)]
      exact mul_le_mul_of_nonneg_left (hGb 1 ⟨zero_le_one, le_rfl⟩) (inv_nonneg.2 hE.le)
    have h8 : ‖v t‖ ≤ ‖c‖ + ‖G t‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
      calc _ ≤ 1 * ‖c + G t‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact norm_add_le _ _
    refine h8.trans ((add_le_add h7 (hGb t ht')).trans ?_)
    have h9 : (Real.exp 1 - 1)⁻¹ ≤ Real.exp 1 / (Real.exp 1 - 1) := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right he.le hE.le
    calc _ = ((Real.exp 1 - 1)⁻¹ + 1) * Real.exp 1 * ‖toL2 F f‖ := by ring
      _ ≤ _ := by gcongr

/-- A continuous function with continuous derivative in the sense of `IsDeriv`. -/
theorem isDeriv_toL2_iff {u k : C(S¹, F)} : IsDeriv u (toL2 F k) ↔
    ∀ t : ℝ, HasDerivAt (fun t : ℝ => u (t : S¹)) (k (t : S¹)) t := by
  have hkc : Continuous fun s : ℝ => k (s : S¹) := k.continuous.comp (AddCircle.continuous_mk' 1)
  constructor
  · intro h t
    have h1 : HasDerivAt (fun r : ℝ => ∫ s in (t - 1 / 2)..r, k (s : S¹)) (k (t : S¹)) t :=
      intervalIntegral.integral_hasDerivAt_right (hkc.intervalIntegrable _ _)
        hkc.aestronglyMeasurable.stronglyMeasurableAtFilter hkc.continuousAt
    refine (h1.add_const (u ((t - 1 / 2 : ℝ) : S¹))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show t - 1 / 2 < t by linarith) (show t < t + 1 / 2 by linarith)]
      with r hr
    have h2 := isDeriv_iff.1 h (t - 1 / 2) r hr.1.le (by linarith [hr.2])
    rw [primL_toL2] at h2
    rw [← h2, sub_add_cancel]
  · intro h
    refine isDeriv_iff.2 fun s t hst ht => ?_
    rw [primL_toL2]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h r)
      (hkc.intervalIntegrable _ _)).symm

/-! ### The operator `f ↦ u`, `u' + u = f` -/

/-- `C(S¹, F) ∋ f ↦ u`, `u' + u = f`. -/
def solveC : C(S¹, F) →ₗ[ℝ] C(S¹, F) where
  toFun f := (exists_solve f).choose
  map_add' f g := by
    have h := (exists_solve (f + g)).choose_spec.1
    have h1 := (exists_solve f).choose_spec.1
    have h2 := (exists_solve g).choose_spec.1
    refine sub_eq_zero.1 (eq_zero_of_neg_deriv fun t => ?_)
    refine ((h t).sub ((h1 t).add (h2 t))).congr_deriv ?_
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply]; abel
  map_smul' c f := by
    have h := (exists_solve (c • f)).choose_spec.1
    have h1 := (exists_solve f).choose_spec.1
    refine sub_eq_zero.1 (eq_zero_of_neg_deriv fun t => ?_)
    refine ((h t).sub ((h1 t).const_smul c)).congr_deriv ?_
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, RingHom.id_apply, smul_sub]; abel

theorem solveC_spec (f : C(S¹, F)) : IsDeriv (solveC f) (toL2 F (f - solveC f)) :=
  isDeriv_toL2_iff.2 fun t => (exists_solve f).choose_spec.1 t

theorem denseRange_toL2 : DenseRange (toL2 F) :=
  ContinuousMap.toLp_denseRange F volume ℝ (by norm_num)

/-- **The solution operator** `L²(S¹, F) → C(S¹, F)`, `f ↦ u`, of `u' + u = f`. -/
def solveOp : L2 F →L[ℝ] C(S¹, F) := solveC.extendOfNorm (toL2 F).toLinearMap

theorem solveOp_toL2 (f : C(S¹, F)) : solveOp (toL2 F f) = solveC f :=
  LinearMap.extendOfNorm_eq (f := solveC (F := F)) (e := (toL2 F).toLinearMap) denseRange_toL2
    ⟨_, fun f => (exists_solve f).choose_spec.2⟩ f

/-- **`u = solveOp f` lies in `H¹` and `u' = f - u`.** -/
theorem isDeriv_solveOp (f : L2 F) : IsDeriv (solveOp f) (f - toL2 F (solveOp f)) := by
  refine isDeriv_iff.2 fun s t hst ht => ?_
  refine denseRange_toL2.induction_on (p := fun f => solveOp f (t : S¹) - solveOp f (s : S¹) =
    primL hst ht (f - toL2 F (solveOp f))) f ?_ fun f => ?_
  · refine isClosed_eq ?_ ?_
    · exact ((continuous_eval_const _).comp solveOp.continuous).sub
        ((continuous_eval_const _).comp solveOp.continuous)
    · exact (primL hst ht).continuous.comp
        (continuous_id.sub ((toL2 F).continuous.comp solveOp.continuous))
  · rw [solveOp_toL2]
    refine (isDeriv_iff.1 (solveC_spec f) s t hst ht).trans ?_
    rw [map_sub (toL2 F)]

/-- If `u' = -u` then `u = 0`. -/
theorem eq_zero_of_isDeriv_neg {w : C(S¹, F)} (h : IsDeriv w (-toL2 F w)) : w = 0 := by
  rw [← map_neg] at h
  exact eq_zero_of_neg_deriv fun t => isDeriv_toL2_iff.1 h t

/-- **`u ∈ H¹` is recovered from `u' + u`.** -/
theorem solveOp_of_isDeriv {u : C(S¹, F)} {g : L2 F} (h : IsDeriv u g) :
    solveOp (g + toL2 F u) = u := by
  refine (sub_eq_zero.1 (eq_zero_of_isDeriv_neg ?_)).symm
  have h1 := h.sub (isDeriv_solveOp (g + toL2 F u))
  convert h1 using 1
  rw [map_sub]; abel

/-- `|u(t) - u(s)| ≤ |t - s|^{1/2} ‖u'‖`. -/
theorem IsDeriv.dist_le {u : C(S¹, F)} {g : L2 F} (h : IsDeriv u g) {s t : ℝ} (hst : |t - s| ≤ 1) :
    dist (u (t : S¹)) (u (s : S¹)) ≤ Real.sqrt |t - s| * ‖g‖ := by
  rcases le_total s t with h1 | h1
  · rw [abs_of_nonneg (sub_nonneg.2 h1)] at hst ⊢
    rw [dist_eq_norm, h s t h1 (by linarith)]
    exact norm_prim_le g h1 (by linarith)
  · rw [abs_of_nonpos (sub_nonpos.2 h1)] at hst ⊢
    rw [dist_comm, dist_eq_norm, h t s h1 (by linarith), neg_sub]
    exact norm_prim_le g h1 (by linarith)

/-- **The solution operator `L² → C(S¹, F)` is compact** (Arzelà–Ascoli). -/
theorem isCompactOperator_solveOp : IsCompactOperator (solveOp : L2 F →L[ℝ] C(S¹, F)) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact S¹ F
  refine (isCompactOperator_iff_image_closedBall_subset_compact
    (solveOp : L2 F →L[ℝ] C(S¹, F)).toLinearMap one_pos).2 ?_
  let A : Set (BoundedContinuousFunction S¹ F) := e '' (solveOp '' Metric.closedBall 0 1)
  have hb : ∀ f ∈ Metric.closedBall (0 : L2 F) 1, ‖solveOp f‖ ≤ ‖(solveOp : L2 F →L[ℝ] C(S¹, F))‖ :=
    fun f hf => (solveOp.le_opNorm f).trans
      (mul_le_of_le_one_right (norm_nonneg _) (by simpa using hf))
  have hcomp : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall (0 : F) ‖(solveOp : L2 F →L[ℝ] C(S¹, F))‖) (isCompact_closedBall _ _) A ?_ ?_
    · rintro _ x ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact (ContinuousMap.norm_coe_le_norm (solveOp f) x).trans (hb f hf)
    · intro x
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
      let C : ℝ := 1 + ‖(toL2 F).comp solveOp‖
      have hC : ∀ f ∈ Metric.closedBall (0 : L2 F) 1, ‖f - toL2 F (solveOp f)‖ ≤ C := fun f hf => by
        have h1 : ‖f‖ ≤ 1 := by simpa using hf
        refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
        exact (((toL2 F).comp solveOp).le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg _) h1)
      have hev : ∀ᶠ t : ℝ in 𝓝 s, |t - s| ≤ 1 ∧ Real.sqrt |t - s| * C < ε := by
        have h1 : Tendsto (fun t : ℝ => |t - s|) (𝓝 s) (𝓝 0) := by
          have : Continuous fun t : ℝ => |t - s| := (continuous_id.sub continuous_const).abs
          simpa using this.tendsto s
        have h2 : Tendsto (fun t : ℝ => Real.sqrt |t - s| * C) (𝓝 s) (𝓝 0) := by
          have : Continuous fun t : ℝ => Real.sqrt |t - s| * C :=
            ((continuous_id.sub continuous_const).abs.sqrt).mul continuous_const
          simpa using this.tendsto s
        exact ((h1.eventually (gt_mem_nhds one_pos)).mono fun t ht => ht.le).and
          (h2.eventually (gt_mem_nhds hε))
      have hopen : IsOpenMap (fun t : ℝ => (t : S¹)) := QuotientAddGroup.isOpenMap_coe
      refine hopen.nhds_le s (Filter.mem_map.2 ?_)
      filter_upwards [hev] with t ht
      rintro ⟨_, _, ⟨f, hf, rfl⟩, rfl⟩
      rw [dist_comm]
      refine lt_of_le_of_lt ((isDeriv_solveOp f).dist_le ht.1) (lt_of_le_of_lt ?_ ht.2)
      exact mul_le_mul_of_nonneg_left (hC f hf) (Real.sqrt_nonneg _)
  refine ⟨e.symm '' closure A, hcomp.image e.symm.continuous, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨e (solveOp f), subset_closure ⟨_, ⟨f, hf, rfl⟩, rfl⟩, e.symm_apply_apply _⟩

/-! ### Integration by parts -/

theorem inner_toL2 (u v : C(S¹, F)) :
    ⟪toL2 F u, toL2 F v⟫ = ∫ t in (0 : ℝ)..1, ⟪u (t : S¹), v (t : S¹)⟫ := by
  have h1 : ⟪toL2 F u, toL2 F v⟫ = ∫ x : S¹, ⟪u x, v x⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toL2 u, coeFn_toL2 v] with x h1 h2
    rw [h1, h2]
  rw [h1, ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0 (fun x : S¹ => ⟪u x, v x⟫), zero_add]

/-- **Integration by parts**: `⟨u', v⟩ + ⟨u, v'⟩ = 0` for `u, v ∈ H¹(S¹, F)`. -/
theorem IsDeriv.inner_add {u v : C(S¹, F)} {g h : L2 F} (hu : IsDeriv u g) (hv : IsDeriv v h) :
    ⟪g, toL2 F v⟫ + ⟪toL2 F u, h⟫ = 0 := by
  have key : ∀ a b : L2 F, ⟪a - toL2 F (solveOp a), toL2 F (solveOp b)⟫ +
      ⟪toL2 F (solveOp a), b - toL2 F (solveOp b)⟫ = 0 := fun a b => by
    have hc : Continuous fun a : L2 F => toL2 F (solveOp a) :=
      (toL2 F).continuous.comp solveOp.continuous
    refine denseRange_toL2.induction_on₂ (p := fun a b => ⟪a - toL2 F (solveOp a),
      toL2 F (solveOp b)⟫ + ⟪toL2 F (solveOp a), b - toL2 F (solveOp b)⟫ = 0) ?_ (fun a b => ?_) a b
    · refine isClosed_eq ?_ continuous_const
      exact ((continuous_fst.sub (hc.comp continuous_fst)).inner (hc.comp continuous_snd)).add
        ((hc.comp continuous_fst).inner (continuous_snd.sub (hc.comp continuous_snd)))
    · rw [solveOp_toL2, solveOp_toL2, ← map_sub, ← map_sub, inner_toL2, inner_toL2]
      have h1 := isDeriv_toL2_iff.1 (solveC_spec a)
      have h2 := isDeriv_toL2_iff.1 (solveC_spec b)
      have hcc : ∀ w : C(S¹, F), Continuous fun t : ℝ => w (t : S¹) := fun w =>
        w.continuous.comp (AddCircle.continuous_mk' 1)
      rw [← intervalIntegral.integral_add
        (((hcc _).inner (hcc _)).intervalIntegrable _ _)
        (((hcc _).inner (hcc _)).intervalIntegrable _ _)]
      have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (fun t _ => (h1 t).inner ℝ (h2 t))
        ((((hcc _).inner (hcc _)).add ((hcc _).inner (hcc _))).intervalIntegrable _ _)
      have h4 : ((1 : ℝ) : S¹) = ((0 : ℝ) : S¹) := by simp
      rw [h4, sub_self] at h3
      refine Eq.trans ?_ h3
      refine intervalIntegral.integral_congr fun t _ => ?_
      exact add_comm (inner ℝ ((a - solveC a) (t : S¹)) (solveC b (t : S¹)))
        (inner ℝ (solveC a (t : S¹)) ((b - solveC b) (t : S¹)))
  have h1 := key (g + toL2 F u) (h + toL2 F v)
  rw [solveOp_of_isDeriv hu, solveOp_of_isDeriv hv, add_sub_cancel_right, add_sub_cancel_right] at h1
  exact h1

/-! ### The space `H¹(S¹, F)` -/

theorem toL2_injective : Injective (toL2 F) := ContinuousMap.toLp_injective volume

variable (F) in
/-- **`H¹(S¹, F) ⊂ L²(S¹, F)`**: the classes of absolutely continuous loops with derivative in
`L²`. -/
def H1 : Submodule ℝ (L2 F) where
  carrier := {h | ∃ (u : C(S¹, F)) (g : L2 F), IsDeriv u g ∧ toL2 F u = h}
  add_mem' := by
    rintro _ _ ⟨u, g, hu, rfl⟩ ⟨v, k, hv, rfl⟩
    exact ⟨u + v, g + k, hu.add hv, map_add _ _ _⟩
  zero_mem' := ⟨0, 0, isDeriv_zero, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨u, g, hu, rfl⟩
    exact ⟨c • u, c • g, hu.smul c, map_smul _ _ _⟩

/-- **The derivative** `d/dt : H¹(S¹, F) → L²(S¹, F)`. -/
def derivH1 : H1 F →ₗ[ℝ] L2 F where
  toFun h := h.2.choose_spec.choose
  map_add' h k := by
    obtain ⟨h1, e1⟩ := h.2.choose_spec.choose_spec
    obtain ⟨h2, e2⟩ := k.2.choose_spec.choose_spec
    obtain ⟨h3, e3⟩ := (h + k).2.choose_spec.choose_spec
    have e : (h + k).2.choose = h.2.choose + k.2.choose := toL2_injective (by
      rw [e3, map_add, e1, e2]; rfl)
    have h4 := h1.add h2
    rw [← e] at h4
    exact h3.unique h4
  map_smul' c h := by
    obtain ⟨h1, e1⟩ := h.2.choose_spec.choose_spec
    obtain ⟨h3, e3⟩ := (c • h).2.choose_spec.choose_spec
    have e : (c • h).2.choose = c • h.2.choose := toL2_injective (by
      rw [e3, map_smul, e1]; rfl)
    have h4 := h1.smul c
    rw [← e] at h4
    exact h3.unique h4

theorem IsDeriv.mem_H1 {u : C(S¹, F)} {g : L2 F} (h : IsDeriv u g) : toL2 F u ∈ H1 F :=
  ⟨u, g, h, rfl⟩

theorem derivH1_eq {u : C(S¹, F)} {g : L2 F} (h : IsDeriv u g) {k : H1 F}
    (hk : (k : L2 F) = toL2 F u) : derivH1 k = g := by
  obtain ⟨h1, e1⟩ := k.2.choose_spec.choose_spec
  have e : k.2.choose = u := toL2_injective (e1.trans hk)
  exact h1.unique (e.symm ▸ h)

/-- Every element of `H¹` has a continuous representative. -/
theorem H1.exists_rep (h : H1 F) : ∃ u : C(S¹, F), toL2 F u = h ∧ IsDeriv u (derivH1 h) :=
  ⟨h.2.choose, h.2.choose_spec.choose_spec.2, h.2.choose_spec.choose_spec.1⟩

end SFT
