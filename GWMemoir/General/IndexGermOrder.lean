import GWMemoir.General.IndexElementary

/-!
# The order of a meromorphic germ of matrices

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11): the
local part of the index formula.  Germs at `0 ∈ ℂ` of functions `Q` with values in `End W`,
holomorphic and invertible off `0` and meromorphic at `0`.

* `stepC p w = w p + (1 - p)`; `GermOrd Q d`: the germ `Q` has order `d`, the order of `det Q`,
  defined by the elementary modifications.
* **`exists_germOrd`**: every meromorphic germ which is invertible off `0` has an order.
* **`GermOrd.trace_logDeriv`**: `tr (Q⁻¹ Q') = d / w + ` a holomorphic function.
* `FrameSystem.mulGerm`, **`FrameSystem.mulGerm_index`**: multiplying the frame at `σ` by `Q` lowers
  the index by `d`; **`FrameSystem.mulGerms_index`**: at all points of `T`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-! ## 1. The elementary germ -/

/-- The germ `w p + (1 - p)`. -/
def stepC (p : W →L[ℂ] W) (w : ℂ) : W →L[ℂ] W := w • p + (1 - p)

section StepC

variable {p : W →L[ℂ] W}

lemma stepC_mul (hp : p * p = p) (a b : ℂ) : stepC p a * stepC p b = stepC p (a * b) := by
  have h1 : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have h2 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  have h3 : (1 - p) * (1 - p) = 1 - p := by rw [mul_sub, mul_one, h1, sub_zero]
  simp only [stepC, mul_add, add_mul, hp, smul_mul_assoc, mul_smul_comm, h1, h2,
    h3, smul_zero, add_zero, zero_add]
  rw [smul_smul, mul_comm]

lemma stepC_one : stepC p 1 = 1 := by rw [stepC, one_smul, add_sub_cancel]

lemma stepC_mul_inv (hp : p * p = p) {w : ℂ} (h : w ≠ 0) : stepC p w * stepC p w⁻¹ = 1 := by
  rw [stepC_mul hp, mul_inv_cancel₀ h, stepC_one]

lemma stepC_inv_mul (hp : p * p = p) {w : ℂ} (h : w ≠ 0) : stepC p w⁻¹ * stepC p w = 1 := by
  rw [stepC_mul hp, inv_mul_cancel₀ h, stepC_one]

/-- The elementary germ as a unit. -/
def stepU (hp : p * p = p) {w : ℂ} (h : w ≠ 0) : (W →L[ℂ] W)ˣ :=
  ⟨_, _, stepC_mul_inv hp h, stepC_inv_mul hp h⟩

lemma isUnit_stepC (hp : p * p = p) {w : ℂ} (h : w ≠ 0) : IsUnit (stepC p w) := ⟨stepU hp h, rfl⟩

lemma analyticAt_stepC (w : ℂ) : AnalyticAt ℂ (stepC p) w :=
  (analyticAt_id.smul analyticAt_const).add analyticAt_const

lemma hasDerivAt_stepC (w : ℂ) : HasDerivAt (stepC p) p w := by
  have h := ((hasDerivAt_id w).smul_const p).add_const (1 - p)
  rwa [one_smul] at h

lemma stepC_inv_mul_self (hp : p * p = p) (w : ℂ) : stepC p w * p = w • p := by
  rw [stepC, add_mul, sub_mul, one_mul, smul_mul_assoc, hp, sub_self, add_zero]

/-- The rank of an idempotent. -/
def rk (p : W →L[ℂ] W) : ℤ := finrank ℂ (LinearMap.range (p : W →ₗ[ℂ] W))

end StepC

/-! ## 2. The order -/

/-- **The germ `Q` at `0` has order `d`.** -/
inductive GermOrd : (ℂ → W →L[ℂ] W) → ℤ → Prop
  | unit {Q : ℂ → W →L[ℂ] W} (h : AnalyticAt ℂ Q 0) (hu : IsUnit (Q 0)) : GermOrd Q 0
  | step {Q : ℂ → W →L[ℂ] W} {d : ℤ} {p : W →L[ℂ] W} (hp : p * p = p) (h : GermOrd Q d) :
      GermOrd (fun w => Q w * stepC p w) (d + rk p)
  | unstep {Q : ℂ → W →L[ℂ] W} {d : ℤ} {p : W →L[ℂ] W} (hp : p * p = p)
      (h : GermOrd (fun w => Q w * stepC p w) d) : GermOrd Q (d - rk p)
  | congr {Q Q' : ℂ → W →L[ℂ] W} {d : ℤ} (h : GermOrd Q d) (he : Q =ᶠ[𝓝[≠] 0] Q') : GermOrd Q' d

/-- The germ `Q` is holomorphic and invertible off `0`. -/
def RegularOff (Q : ℂ → W →L[ℂ] W) : Prop := ∀ᶠ w in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ Q w ∧ IsUnit (Q w)

lemma eventually_nhdsNE {P : ℂ → Prop} (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), P w) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ᶠ x in 𝓝 w, P x := eventually_nhdsNE_eventually_nhds_iff.2 h

lemma RegularOff.congr {Q Q' : ℂ → W →L[ℂ] W} (h : RegularOff Q) (he : Q =ᶠ[𝓝[≠] 0] Q') :
    RegularOff Q' := by
  filter_upwards [h, eventually_nhdsNE he] with w h1 h2
  exact ⟨h1.1.congr h2, h2.self_of_nhds ▸ h1.2⟩

lemma ne_zero_nhdsNE : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0 := eventually_mem_nhdsWithin

lemma RegularOff.step {Q : ℂ → W →L[ℂ] W} (h : RegularOff Q) {p : W →L[ℂ] W} (hp : p * p = p) :
    RegularOff fun w => Q w * stepC p w := by
  filter_upwards [h, ne_zero_nhdsNE] with w h1 h2
  exact ⟨h1.1.mul (analyticAt_stepC w), h1.2.mul (isUnit_stepC hp h2)⟩

lemma RegularOff.unstep {Q : ℂ → W →L[ℂ] W} {p : W →L[ℂ] W} (hp : p * p = p)
    (h : RegularOff fun w => Q w * stepC p w) : RegularOff Q := by
  have h1 : RegularOff fun w => (Q w * stepC p w) * stepC p w⁻¹ := by
    filter_upwards [h, ne_zero_nhdsNE] with w h1 h2
    refine ⟨h1.1.mul ?_, h1.2.mul (isUnit_stepC hp (inv_ne_zero h2))⟩
    exact AnalyticAt.fun_comp (g := stepC p) (analyticAt_stepC _) (analyticAt_id.inv h2)
  refine h1.congr ?_
  filter_upwards [ne_zero_nhdsNE] with w h2
  rw [mul_assoc, stepC_mul_inv hp h2, mul_one]

lemma GermOrd.regularOff [CompleteSpace W] {Q : ℂ → W →L[ℂ] W} {d : ℤ} (h : GermOrd Q d) :
    RegularOff Q := by
  induction h with
  | unit h hu =>
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [h.eventually_analyticAt, h.continuousAt.eventually (Units.isOpen.mem_nhds hu)]
      with w h1 h2 using ⟨h1, h2⟩
  | step hp _ ih => exact ih.step hp
  | unstep hp _ ih => exact ih.unstep hp
  | congr _ he ih => exact ih.congr he

/-! ## 3. Existence -/

section Finite

variable [FiniteDimensional ℂ W]

lemma isUnit_iff_det {A : W →L[ℂ] W} : IsUnit A ↔ LinearMap.det (A : W →ₗ[ℂ] W) ≠ 0 := by
  constructor
  · rintro ⟨U, rfl⟩
    have h : ((U : W →L[ℂ] W) : W →ₗ[ℂ] W) * ((U⁻¹ : (W →L[ℂ] W)ˣ) : W →L[ℂ] W) = 1 := by
      have := congrArg (fun L : W →L[ℂ] W => (L : W →ₗ[ℂ] W)) U.mul_inv
      exact this
    have h2 := congrArg LinearMap.det h
    rw [map_mul, map_one] at h2
    exact left_ne_zero_of_mul_eq_one h2
  · intro h
    obtain ⟨U, hU⟩ := (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
    refine ⟨⟨A, LinearMap.toContinuousLinearMap ((U⁻¹ : (W →ₗ[ℂ] W)ˣ) : W →ₗ[ℂ] W), ?_, ?_⟩, rfl⟩
    · ext v
      have := congrArg (fun L : W →ₗ[ℂ] W => L v) U.mul_inv
      rw [hU] at this
      exact this
    · ext v
      have := congrArg (fun L : W →ₗ[ℂ] W => L v) U.inv_mul
      rw [hU] at this
      exact this

lemma analyticAt_det {H : ℂ → W →L[ℂ] W} {z : ℂ} (h : AnalyticAt ℂ H z) :
    AnalyticAt ℂ (fun w => LinearMap.det (H w : W →ₗ[ℂ] W)) z := by
  let b := finBasis ℂ W
  have e : (fun w => LinearMap.det (H w : W →ₗ[ℂ] W)) =
      fun w => ∑ s : Equiv.Perm (Fin (finrank ℂ W)), ((Equiv.Perm.sign s : ℤ) : ℂ) *
        ∏ i, b.repr (H w (b i)) (s i) := by
    funext w
    rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [LinearMap.toMatrix_apply, Units.smul_def, zsmul_eq_mul]
    rfl
  rw [e]
  refine Finset.analyticAt_fun_sum _ fun s _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => ?_)
  have h1 : AnalyticAt ℂ (fun w => H w (b i)) z :=
    AnalyticAt.fun_comp (g := ContinuousLinearMap.apply ℂ W (b i))
      (ContinuousLinearMap.analyticAt _ _) h
  let c : W →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (b.coord (s i))
  exact AnalyticAt.fun_comp (g := c) (c.analyticAt _) h1

lemma det_stepC_rankOne {f : W →L[ℂ] ℂ} {c : W} (hf : f c = 1) (w : ℂ) :
    LinearMap.det (stepC (f.smulRight c) w : W →ₗ[ℂ] W) = w := by
  have e : (stepC (f.smulRight c) w : W →ₗ[ℂ] W) =
      LinearMap.transvection ((w - 1) • (f : W →ₗ[ℂ] ℂ)) c := by
    ext v
    change w • f v • c + (v - f v • c) = v + ((w - 1) • f v) • c
    rw [smul_eq_mul, sub_mul, sub_smul, one_mul, smul_smul]; abel
  rw [e, LinearMap.transvection.det]
  change 1 + (w - 1) * f c = w
  rw [hf]; ring

/-- A holomorphic germ with invertible values off `0` has an order. -/
theorem exists_germOrd_analytic (k : ℕ) : ∀ H : ℂ → W →L[ℂ] W, AnalyticAt ℂ H 0 →
    analyticOrderAt (fun w => LinearMap.det (H w : W →ₗ[ℂ] W)) 0 = k → ∃ d, GermOrd H d := by
  induction k with
  | zero =>
    intro H hH hk
    exact ⟨0, .unit hH (isUnit_iff_det.2 ((analyticAt_det hH).analyticOrderAt_eq_zero.1 hk))⟩
  | succ k ih =>
    intro H hH hk
    have h0 : LinearMap.det (H 0 : W →ₗ[ℂ] W) = 0 :=
      ((analyticAt_det hH).analyticOrderAt_ne_zero).1 (by rw [hk]; exact_mod_cast k.succ_ne_zero)
    obtain ⟨c, hc, hc0⟩ : ∃ c : W, H 0 c = 0 ∧ c ≠ 0 := by
      have := LinearMap.bot_lt_ker_of_det_eq_zero h0
      obtain ⟨c, hc, hc'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this.ne'
      exact ⟨c, hc, hc'⟩
    obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℂ) hc0
    let p : W →L[ℂ] W := f.smulRight c
    have hp : p * p = p := by
      ext v
      change f (f v • c) • c = f v • c
      rw [map_smul, hf, smul_eq_mul, mul_one]
    have hHp : H 0 * p = 0 := by
      ext v
      change H 0 (f v • c) = 0
      rw [map_smul, hc, smul_zero]
    have h1 : AnalyticAt ℂ (fun w => H w * p) 0 := hH.mul analyticAt_const
    obtain ⟨K, hK, hK'⟩ : ∃ K : ℂ → W →L[ℂ] W, AnalyticAt ℂ K 0 ∧ ∀ᶠ w in 𝓝 0, H w * p = w • K w := by
      obtain ⟨K, hK, hK'⟩ := (natCast_le_analyticOrderAt h1 (n := 1)).1 (by
        rw [Nat.cast_one, Order.one_le_iff_ne_zero]
        exact fun h => (h1.analyticOrderAt_eq_zero.1 h) hHp)
      exact ⟨K, hK, hK'.mono fun w hw => by rw [hw, sub_zero, pow_one]⟩
    let H₁ : ℂ → W →L[ℂ] W := fun w => K w * p + H w * (1 - p)
    have hH₁ : AnalyticAt ℂ H₁ 0 := (hK.mul analyticAt_const).add (hH.mul analyticAt_const)
    have h2 : (fun w => H₁ w * stepC p w) =ᶠ[𝓝 0] H := by
      filter_upwards [hK'] with w hw
      have h3 : (1 - p) * stepC p w = 1 - p := by
        rw [stepC, mul_add, mul_smul_comm, sub_mul, one_mul, hp, sub_self, smul_zero, zero_add,
          mul_sub, mul_one, sub_mul, one_mul, hp, sub_self, sub_zero]
      have h4 : p * stepC p w = w • p := by
        rw [stepC, mul_add, mul_smul_comm, mul_sub, mul_one, hp, sub_self, add_zero]
      change (K w * p + H w * (1 - p)) * stepC p w = H w
      rw [add_mul, mul_assoc, mul_assoc, h3, h4, mul_smul_comm, ← smul_mul_assoc, ← hw, mul_assoc,
        hp, mul_sub, mul_one, add_sub_cancel]
    have h5 : analyticOrderAt (fun w => LinearMap.det (H₁ w : W →ₗ[ℂ] W)) 0 = k := by
      have e : (fun w => LinearMap.det (H w : W →ₗ[ℂ] W)) =ᶠ[𝓝 0]
          (fun w => LinearMap.det (H₁ w : W →ₗ[ℂ] W)) * id := by
        filter_upwards [h2] with w hw
        rw [← hw]
        change LinearMap.det ((H₁ w : W →ₗ[ℂ] W) * (stepC p w : W →ₗ[ℂ] W)) = _
        rw [map_mul, det_stepC_rankOne hf]; rfl
      rw [analyticOrderAt_congr e, analyticOrderAt_mul (analyticAt_det hH₁) analyticAt_id,
        analyticOrderAt_id, Nat.cast_succ] at hk
      exact (ENat.add_left_injective_of_ne_top ENat.one_ne_top) hk
    obtain ⟨d, hd⟩ := ih H₁ hH₁ h5
    exact ⟨d + rk p, (hd.step hp).congr (h2.filter_mono nhdsWithin_le_nhds)⟩

lemma GermOrd.of_pow_smul (N : ℕ) : ∀ {Q : ℂ → W →L[ℂ] W} {d : ℤ},
    GermOrd (fun w => w ^ N • Q w) d → ∃ d', GermOrd Q d' := by
  induction N with
  | zero =>
    intro Q d h
    exact ⟨d, h.congr (Eventually.of_forall fun w => by simp)⟩
  | succ N ih =>
    intro Q d h
    refine ih (d := d - rk (1 : W →L[ℂ] W)) (GermOrd.unstep (one_mul 1) (h.congr
      (Eventually.of_forall fun w => ?_)))
    beta_reduce
    rw [stepC, sub_self, add_zero, mul_smul_comm, mul_one, smul_smul, pow_succ']

/-- **Every meromorphic germ which is invertible off `0` has an order.** -/
theorem exists_germOrd {Q : ℂ → W →L[ℂ] W} (hm : MeromorphicAt Q 0)
    (hu : ∀ᶠ w in 𝓝[≠] 0, IsUnit (Q w)) : ∃ d, GermOrd Q d := by
  obtain ⟨N, hN⟩ := hm
  simp only [sub_zero] at hN
  have h1 : analyticOrderAt (fun w : ℂ => LinearMap.det ((w ^ N • Q w : W →L[ℂ] W) : W →ₗ[ℂ] W)) 0
      ≠ ⊤ := by
    intro h
    rw [analyticOrderAt_eq_top] at h
    obtain ⟨w, h2, h3, h4⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (hu.and ne_zero_nhdsNE)).exists
    exact isUnit_iff_det.1 (h3.smul (Units.mk0 _ (pow_ne_zero N h4))) h2
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 h1
  obtain ⟨d, hd⟩ := exists_germOrd_analytic k _ hN hk.symm
  exact hd.of_pow_smul N

/-! ## 4. The logarithmic derivative -/

/-- The trace over `ℂ`. -/
def trC (A : W →L[ℂ] W) : ℂ := LinearMap.trace ℂ W (A : W →ₗ[ℂ] W)

lemma trC_add (A B : W →L[ℂ] W) : trC (A + B) = trC A + trC B := by
  rw [trC, ContinuousLinearMap.toLinearMap_add, map_add]; rfl

lemma trC_smul (c : ℂ) (A : W →L[ℂ] W) : trC (c • A) = c * trC A := by
  rw [trC, ContinuousLinearMap.toLinearMap_smul, map_smul]; rfl

lemma trC_mul_comm (A B : W →L[ℂ] W) : trC (A * B) = trC (B * A) :=
  LinearMap.trace_mul_comm ℂ (A : W →ₗ[ℂ] W) (B : W →ₗ[ℂ] W)

lemma trC_idem {p : W →L[ℂ] W} (hp : p * p = p) : trC p = rk p := by
  have h : LinearMap.IsProj (LinearMap.range (p : W →ₗ[ℂ] W)) (p : W →ₗ[ℂ] W) :=
    ⟨fun x => ⟨x, rfl⟩, by
      rintro _ ⟨x, rfl⟩
      exact congrArg (fun L : W →L[ℂ] W => L x) hp⟩
  rw [trC, h.trace, rk, Int.cast_natCast]

/-- `tr (Q⁻¹ Q')`. -/
def trLog (Q : ℂ → W →L[ℂ] W) (w : ℂ) : ℂ := trC (Ring.inverse (Q w) * deriv Q w)

lemma trLog_step {Q : ℂ → W →L[ℂ] W} {p : W →L[ℂ] W} (hp : p * p = p) {w : ℂ} (hw : w ≠ 0)
    (hQ : DifferentiableAt ℂ Q w) (hu : IsUnit (Q w)) :
    trLog (fun x => Q x * stepC p x) w = trLog Q w + rk p / w := by
  have h1 : deriv (fun x => Q x * stepC p x) w = deriv Q w * stepC p w + Q w * p :=
    (hQ.hasDerivAt.mul (hasDerivAt_stepC w)).deriv
  obtain ⟨U, hU⟩ := hu
  have h2 : Ring.inverse (Q w * stepC p w) = stepC p w⁻¹ * Ring.inverse (Q w) := by
    rw [← hU, Ring.inverse_unit]
    exact Ring.inverse_unit (U * stepU hp hw)
  have h3 : Ring.inverse (Q w) * Q w = 1 := Ring.inverse_mul_cancel _ ⟨U, hU⟩
  rw [trLog, h1, h2, mul_add, trC_add]
  congr 1
  · rw [trC_mul_comm, mul_assoc, ← mul_assoc (stepC p w), stepC_mul_inv hp hw, one_mul,
      trC_mul_comm]; rfl
  · rw [mul_assoc, ← mul_assoc (Ring.inverse (Q w)), h3, one_mul, stepC_inv_mul_self hp, trC_smul,
      trC_idem hp, div_eq_inv_mul]

/-- **`tr (Q⁻¹ Q') = d / w + h` with `h` holomorphic at `0`.** -/
theorem GermOrd.trace_logDeriv {Q : ℂ → W →L[ℂ] W} {d : ℤ} (h : GermOrd Q d) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ᶠ w in 𝓝[≠] 0, trLog Q w = d / w + H w := by
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  induction h with
  | @unit Q h hu =>
    obtain ⟨U, hU⟩ := hu
    let T : (W →L[ℂ] W) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := trC, map_add' := trC_add, map_smul' := trC_smul }
    have h1 : AnalyticAt ℂ (fun w => Ring.inverse (Q w)) 0 :=
      AnalyticAt.fun_comp (g := Ring.inverse) (hU ▸ analyticAt_inverse U) h
    refine ⟨trLog Q, AnalyticAt.fun_comp (g := T) (T.analyticAt _) (h1.mul h.deriv),
      Eventually.of_forall fun w => ?_⟩
    rw [Int.cast_zero, zero_div, zero_add]
  | @step Q d p hp h ih =>
    obtain ⟨H, hH, h1⟩ := ih
    refine ⟨H, hH, ?_⟩
    filter_upwards [h1, h.regularOff, ne_zero_nhdsNE] with w h2 h3 h4
    rw [trLog_step hp h4 h3.1.differentiableAt h3.2, h2]; push_cast; ring
  | @unstep Q d p hp h ih =>
    obtain ⟨H, hH, h1⟩ := ih
    refine ⟨H, hH, ?_⟩
    filter_upwards [h1, h.regularOff.unstep hp, ne_zero_nhdsNE] with w h2 h3 h4
    rw [trLog_step hp h4 h3.1.differentiableAt h3.2] at h2
    rw [eq_sub_of_add_eq h2]; push_cast; ring
  | @congr Q Q' d h he ih =>
    obtain ⟨H, hH, h1⟩ := ih
    refine ⟨H, hH, ?_⟩
    filter_upwards [h1, eventually_nhdsNE he] with w h2 h3
    rw [← h2, trLog, trLog, EventuallyEq.deriv_eq h3, h3.self_of_nhds]

end Finite

/-! ## 5. The index of a system whose frames are multiplied by germs -/

namespace FrameSystem

variable {m : ℕ} {X : NodalSurface m} [CompleteSpace W] {𝔤 : FrameSystem X W} {σ : X.S}

/-- A property of the coordinate off `0` holds near `σ` off `T`. -/
lemma eventually_ctr_off {T : Finset X.S} (hσ : σ ∈ T) {P : ℂ → Prop}
    (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), P w) : ∀ᶠ z in 𝓝 σ, z ∉ T → P (ctr σ z) := by
  rw [eventually_nhdsWithin_iff, ← ctr_self σ] at h
  filter_upwards [(eventually_chart (mem_ctr σ)).2 h, eventually_mem_ctr σ] with z h1 h2 h3
  refine h1 fun h => ctr_ne_zero h2 (fun h => h3 (h ▸ hσ)) ?_
  rwa [ctr_self] at h

lemma holAtW_comp_ctr {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {Q : ℂ → V} {z : X.S} (hz : z ∈ (ctr σ).source) (hQ : AnalyticAt ℂ Q (ctr σ z)) :
    HolAtW (fun x => Q (ctr σ x)) z := by
  refine (holAtW_iff (ctr_hol σ) hz).2 (hQ.congr ?_)
  filter_upwards [(ctr σ).open_target.mem_nhds ((ctr σ).map_source hz)] with w hw
  rw [(ctr σ).right_inv hw]

variable (𝔤) in
/-- **The frame at `σ` is multiplied by the germ `Q`.** -/
def mulGerm (hσ : σ ∈ 𝔤.T) (Q : ℂ → W →L[ℂ] W) (hQ : RegularOff Q) : FrameSystem X W :=
  𝔤.withFrame hσ (fun z => 𝔤.g σ z * Q (ctr σ z))
    (by filter_upwards [𝔤.unit σ, eventually_ctr_off hσ hQ] with z h1 h2 h3
        exact (h1 h3).mul (h2 h3).2)
    (by filter_upwards [𝔤.hol σ, eventually_ctr_off hσ hQ, eventually_mem_ctr σ] with z h1 h2 h3 h4
        exact ((h1 h4).mul (holAtW_comp_ctr h3 (h2 h4).1)).congr
          (Eventually.of_forall fun x => mul_assoc _ _ _))

lemma mulGerm_T (hσ : σ ∈ 𝔤.T) {Q : ℂ → W →L[ℂ] W} (hQ : RegularOff Q) :
    (𝔤.mulGerm hσ Q hQ).T = 𝔤.T := rfl

lemma mulGerm_g_self (hσ : σ ∈ 𝔤.T) {Q : ℂ → W →L[ℂ] W} (hQ : RegularOff Q) (z : X.S) :
    (𝔤.mulGerm hσ Q hQ).g σ z = 𝔤.g σ z * Q (ctr σ z) := congrFun withFrame_g_self z

lemma mulGerm_g_of_ne (hσ : σ ∈ 𝔤.T) {Q : ℂ → W →L[ℂ] W} (hQ : RegularOff Q) {y : X.S}
    (hy : y ≠ σ) : (𝔤.mulGerm hσ Q hQ).g y = 𝔤.g y := withFrame_g_of_ne hy

lemma mulGerm_step_g (hσ : σ ∈ 𝔤.T) {Q : ℂ → W →L[ℂ] W} (hQ : RegularOff Q) {p : W →L[ℂ] W}
    (hp : p * p = p) (hσ' : σ ∈ (𝔤.mulGerm hσ Q hQ).T) (y z : X.S) :
    ((𝔤.mulGerm hσ Q hQ).step hσ' hp).g y z =
      (𝔤.mulGerm hσ (fun w => Q w * stepC p w) (hQ.step hp)).g y z := by
  by_cases hy : y = σ
  · subst hy
    rw [mulGerm_g_self, step_g_self, mulGerm_g_self, mul_assoc]; rfl
  · rw [mulGerm_g_of_ne _ _ hy, step_g_of_ne _ _ hy, mulGerm_g_of_ne _ _ hy]

/-- Two systems with the same frames, off the exceptional set, have the same index. -/
lemma index_eq_of_eq {𝔤 𝔤' : FrameSystem X W} (h : 𝔤.IsFinite) (hT : 𝔤.T = 𝔤'.T)
    (hf : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → 𝔤'.g y z = 𝔤.g y z) :
    𝔤'.IsFinite ∧ 𝔤'.index = 𝔤.index :=
  index_eq_of_frames h hT fun y => ⟨fun _ => 1, HolAtW.const _, isUnit_one,
    (hf y).mono fun z hz hzT => by rw [hz hzT, mul_one]⟩

variable [FiniteDimensional ℂ W]

/-- **Multiplying a frame by a germ of order `d` lowers the index by `d`.** -/
theorem mulGerm_index (h : 𝔤.IsFinite) (hσ : σ ∈ 𝔤.T) {Q : ℂ → W →L[ℂ] W} {d : ℤ}
    (hQ : GermOrd Q d) : (𝔤.mulGerm hσ Q hQ.regularOff).IsFinite ∧
      (𝔤.mulGerm hσ Q hQ.regularOff).index = 𝔤.index - d := by
  induction hQ with
  | @unit Q h1 hu =>
    rw [sub_zero]
    refine index_eq_of_frames h rfl fun y => ?_
    by_cases hy : y = σ
    · subst hy
      refine ⟨fun z => Q (ctr y z), holAtW_comp_ctr (mem_ctr y) (by rwa [ctr_self]),
        by beta_reduce; rwa [ctr_self], Eventually.of_forall fun z _ => mulGerm_g_self _ _ _⟩
    · rw [mulGerm_g_of_ne _ _ hy]
      exact exists_frame_refl y _ _
  | @step Q d p hp h1 ih =>
    obtain ⟨h2, h3⟩ := ih
    have hσ' : σ ∈ (𝔤.mulGerm hσ Q h1.regularOff).T := hσ
    obtain ⟨h4, h5⟩ := index_step (𝔤 := 𝔤.mulGerm hσ Q h1.regularOff) hσ' hp
    obtain ⟨h6, h7⟩ := index_eq_of_eq (𝔤' := 𝔤.mulGerm hσ (fun w => Q w * stepC p w)
      (h1.step hp).regularOff) (h4.1 h2) rfl (fun y => Eventually.of_forall fun z _ =>
        (mulGerm_step_g hσ h1.regularOff hp hσ' y z).symm)
    refine ⟨h6, ?_⟩
    have h8 := h5 (h4.1 h2)
    rw [h7]
    rw [h3] at h8
    rw [rk]; linarith
  | @unstep Q d p hp h1 ih =>
    obtain ⟨h2, h3⟩ := ih
    have hR := h1.regularOff.unstep hp
    have hσ' : σ ∈ (𝔤.mulGerm hσ Q hR).T := hσ
    obtain ⟨h4, h5⟩ := index_step (𝔤 := 𝔤.mulGerm hσ Q hR) hσ' hp
    obtain ⟨h6, h7⟩ := index_eq_of_eq (𝔤' := (𝔤.mulGerm hσ Q hR).step hσ' hp) h2 rfl
      (fun y => Eventually.of_forall fun z _ => mulGerm_step_g hσ hR hp hσ' y z)
    refine ⟨h4.2 h6, ?_⟩
    have h8 := h5 h6
    rw [h8, h7, h3, rk]; ring
  | @congr Q Q' d h1 he ih =>
    obtain ⟨h2, h3⟩ := ih
    rw [← h3]
    refine index_eq_of_eq h2 rfl fun y => ?_
    by_cases hy : y = σ
    · subst hy
      filter_upwards [eventually_ctr_off hσ he] with z h4 h5
      rw [mulGerm_g_self, mulGerm_g_self, h4 h5]
    · exact Eventually.of_forall fun z _ => by rw [mulGerm_g_of_ne _ _ hy, mulGerm_g_of_ne _ _ hy]

/-- The converse of the finiteness in `mulGerm_index`. -/
theorem finite_of_mulGerm (hσ : σ ∈ 𝔤.T) {Q : ℂ → W →L[ℂ] W} {d : ℤ}
    (hQ : GermOrd Q d) (h : (𝔤.mulGerm hσ Q hQ.regularOff).IsFinite) : 𝔤.IsFinite := by
  induction hQ with
  | @unit Q h1 hu =>
    refine finite_of_frames h rfl fun y => ?_
    by_cases hy : y = σ
    · subst hy
      refine ⟨fun z => Q (ctr y z), holAtW_comp_ctr (mem_ctr y) (by rwa [ctr_self]),
        by beta_reduce; rwa [ctr_self], Eventually.of_forall fun z _ => mulGerm_g_self _ _ _⟩
    · rw [mulGerm_g_of_ne _ _ hy]
      exact exists_frame_refl y _ _
  | @step Q d p hp h1 ih =>
    have hσ' : σ ∈ (𝔤.mulGerm hσ Q h1.regularOff).T := hσ
    refine ih ((index_step (𝔤 := 𝔤.mulGerm hσ Q h1.regularOff) hσ' hp).1.2
      (index_eq_of_eq (𝔤' := (𝔤.mulGerm hσ Q h1.regularOff).step hσ' hp) h rfl fun y =>
        Eventually.of_forall fun z _ => mulGerm_step_g hσ h1.regularOff hp hσ' y z).1)
  | @unstep Q d p hp h1 ih =>
    have hR := h1.regularOff.unstep hp
    have hσ' : σ ∈ (𝔤.mulGerm hσ Q hR).T := hσ
    refine ih (index_eq_of_eq (𝔤' := 𝔤.mulGerm hσ (fun w => Q w * stepC p w) (hR.step hp))
      ((index_step (𝔤 := 𝔤.mulGerm hσ Q hR) hσ' hp).1.1 h) rfl
      fun y => Eventually.of_forall fun z _ => (mulGerm_step_g hσ hR hp hσ' y z).symm).1
  | @congr Q Q' d h1 he ih =>
    refine ih (index_eq_of_eq (𝔤' := 𝔤.mulGerm hσ Q h1.regularOff) h rfl fun y => ?_).1
    by_cases hy : y = σ
    · subst hy
      filter_upwards [eventually_ctr_off hσ he] with z h4 h5
      rw [mulGerm_g_self, mulGerm_g_self, h4 h5]
    · exact Eventually.of_forall fun z _ => by rw [mulGerm_g_of_ne _ _ hy, mulGerm_g_of_ne _ _ hy]

/-- **The index after multiplying the frames at the points of `T` by germs.** -/
theorem mulGerms_index {Q : X.S → ℂ → W →L[ℂ] W} {d : X.S → ℤ}
    (hQ : ∀ σ ∈ 𝔤.T, GermOrd (Q σ) (d σ)) {𝔤' : FrameSystem X W} (hT : 𝔤'.T = 𝔤.T)
    (hself : ∀ σ ∈ 𝔤.T, ∀ᶠ z in 𝓝 σ, z ∉ 𝔤.T → 𝔤'.g σ z = 𝔤.g σ z * Q σ (ctr σ z))
    (hne : ∀ y ∉ 𝔤.T, ∃ h : X.S → W →L[ℂ] W, HolAtW h y ∧ IsUnit (h y) ∧
      ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → 𝔤'.g y z = 𝔤.g y z * h z) :
    (𝔤'.IsFinite ↔ 𝔤.IsFinite) ∧ (𝔤.IsFinite → 𝔤'.index = 𝔤.index - ∑ σ ∈ 𝔤.T, d σ) := by
  classical
  have key : ∀ A : Finset X.S, A ⊆ 𝔤.T → ∃ 𝔥 : FrameSystem X W, 𝔥.T = 𝔤.T ∧
      (𝔥.IsFinite ↔ 𝔤.IsFinite) ∧ (𝔤.IsFinite → 𝔥.index = 𝔤.index - ∑ σ ∈ A, d σ) ∧
      (∀ y ∈ A, ∀ z, 𝔥.g y z = 𝔤.g y z * Q y (ctr y z)) ∧ ∀ y ∉ A, 𝔥.g y = 𝔤.g y := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact fun _ => ⟨𝔤, rfl, Iff.rfl, by simp, by simp, fun _ _ => rfl⟩
    | insert a A ha ih =>
      intro hA
      obtain ⟨𝔥, h1, h2, h3, h4, h5⟩ := ih fun x hx => hA (Finset.mem_insert_of_mem hx)
      have haT : a ∈ 𝔥.T := h1 ▸ hA (Finset.mem_insert_self a A)
      have hQa := hQ a (hA (Finset.mem_insert_self a A))
      refine ⟨𝔥.mulGerm haT (Q a) hQa.regularOff, h1,
        ⟨fun h => h2.1 (finite_of_mulGerm haT hQa h), fun h => (mulGerm_index (h2.2 h) haT hQa).1⟩,
        fun h => ?_, fun y hy z => ?_, fun y hy => ?_⟩
      · rw [(mulGerm_index (h2.2 h) haT hQa).2, h3 h, Finset.sum_insert ha]; ring
      · by_cases hya : y = a
        · subst hya
          rw [mulGerm_g_self, h5 _ ha]
        · rw [mulGerm_g_of_ne _ _ hya]
          exact h4 y ((Finset.mem_insert.1 hy).resolve_left hya) z
      · rw [Finset.mem_insert, not_or] at hy
        rw [mulGerm_g_of_ne _ _ hy.1, h5 _ hy.2]
  obtain ⟨𝔥, h1, h2, h3, h4, h5⟩ := key 𝔤.T subset_rfl
  have hf : ∀ y, ∃ h : X.S → W →L[ℂ] W, HolAtW h y ∧ IsUnit (h y) ∧
      ∀ᶠ z in 𝓝 y, z ∉ 𝔥.T → 𝔤'.g y z = 𝔥.g y z * h z := by
    intro y
    rw [h1]
    by_cases hy : y ∈ 𝔤.T
    · refine ⟨fun _ => 1, HolAtW.const _, isUnit_one, ?_⟩
      filter_upwards [hself y hy] with z h6 h7
      rw [h6 h7, h4 y hy, mul_one]
    · rw [h5 y hy]; exact hne y hy
  refine ⟨⟨fun h => h2.1 (finite_of_frames h (h1.trans hT.symm) hf), fun h =>
    (index_eq_of_frames (h2.2 h) (h1.trans hT.symm) hf).1⟩, fun h => ?_⟩
  rw [← h3 h]
  exact (index_eq_of_frames (h2.2 h) (h1.trans hT.symm) hf).2

end FrameSystem

end GWMemoir.General
