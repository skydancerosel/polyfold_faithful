import SFT.Orbit.CylinderDecayWindow

/-!
# Uniform exponential decay of holomorphic cylinders near a loop

Hofer–Wysocki–Zehnder, *Finite energy cylinders of small area*, Ergodic Theory Dynam. Systems 22 (2002); Fish–Hofer, *Lectures on Polyfolds and Symplectic
Field Theory*, arXiv 1808.07147, §18.3.  The argument below is ours.

The cylinder is `(s₁, s₂) × S¹` with `-∞ ≤ s₁ < s₂ ≤ ∞`.

* `cylI s₁ s₂`, `inn a s₁ s₂`: the interval, and the points at distance `≥ a` from its ends; `wL`, `wR`: the weights `e^{-μ(x - s₁)}` and `e^{-μ(s₂ - x)}`, which are
  `0` at an infinite end.
* `OrbitLoop.Near`: every loop `w(s, ·)` is `C¹`-near a loop `Z_c(s, ·)`, where `c` may depend on `s`.
* **`OrbitLoop.exists_decay`**: there are `ρ > 0` and constants `C_k` such that for all `s₁, s₂` and every solution which is `ε`-near, `ε ≤ ρ`, there is **one** constant `c`
  such that all derivatives of order `k` of `w - Z_c` are at most `C_k ε (e^{-μ(s - s₁)} + e^{-μ(s₂ - s)})` at distance `≥ 3` from the ends.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module Metric
open scoped RealInnerProductSpace ContDiff
open GWMemoir GWMemoir.General SFT.Fredholm

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

/-! ## 1. Cylinders of finite or infinite length -/

/-- The interval `(s₁, s₂)`, `-∞ ≤ s₁`, `s₂ ≤ ∞`. -/
def cylI (s₁ : WithBot ℝ) (s₂ : WithTop ℝ) : Set ℝ := {x | s₁ < (x : WithBot ℝ) ∧ (x : WithTop ℝ) < s₂}

/-- The points of `(s₁, s₂)` at distance at least `a` from the ends. -/
def inn (a : ℝ) (s₁ : WithBot ℝ) (s₂ : WithTop ℝ) : Set ℝ := {x | s₁ ≤ ((x - a : ℝ) : WithBot ℝ) ∧ ((x + a : ℝ) : WithTop ℝ) ≤ s₂}

/-- `e^{-μ(x - s₁)}`, and `0` for `s₁ = -∞`. -/
def wL (μ : ℝ) (s₁ : WithBot ℝ) (x : ℝ) : ℝ := WithBot.recBotCoe 0 (fun r => Real.exp (-(μ * (x - r)))) s₁

/-- `e^{-μ(s₂ - x)}`, and `0` for `s₂ = ∞`. -/
def wR (μ : ℝ) (s₂ : WithTop ℝ) (x : ℝ) : ℝ := WithTop.recTopCoe 0 (fun r => Real.exp (-(μ * (r - x)))) s₂

@[simp] theorem wL_bot (μ x : ℝ) : wL μ ⊥ x = 0 := rfl
@[simp] theorem wL_coe (μ r x : ℝ) : wL μ (r : WithBot ℝ) x = Real.exp (-(μ * (x - r))) := rfl
@[simp] theorem wR_top (μ x : ℝ) : wR μ ⊤ x = 0 := rfl
@[simp] theorem wR_coe (μ r x : ℝ) : wR μ (r : WithTop ℝ) x = Real.exp (-(μ * (r - x))) := rfl

theorem wL_nonneg (μ : ℝ) (s₁ : WithBot ℝ) (x : ℝ) : 0 ≤ wL μ s₁ x := by
  induction s₁ using WithBot.recBotCoe with
  | bot => simp
  | coe r => exact (Real.exp_pos _).le

theorem wR_nonneg (μ : ℝ) (s₂ : WithTop ℝ) (x : ℝ) : 0 ≤ wR μ s₂ x := by
  induction s₂ using WithTop.recTopCoe with
  | top => simp
  | coe r => exact (Real.exp_pos _).le

theorem wL_le {μ : ℝ} (hμ : 0 ≤ μ) (s₁ : WithBot ℝ) (x y : ℝ) : wL μ s₁ y ≤ Real.exp (μ * |y - x|) * wL μ s₁ x := by
  induction s₁ using WithBot.recBotCoe with
  | bot => simp
  | coe r => rw [wL_coe, wL_coe, ← Real.exp_add, Real.exp_le_exp]; nlinarith [neg_abs_le (y - x)]

theorem wR_le {μ : ℝ} (hμ : 0 ≤ μ) (s₂ : WithTop ℝ) (x y : ℝ) : wR μ s₂ y ≤ Real.exp (μ * |y - x|) * wR μ s₂ x := by
  induction s₂ using WithTop.recTopCoe with
  | top => simp
  | coe r => rw [wR_coe, wR_coe, ← Real.exp_add, Real.exp_le_exp]; nlinarith [le_abs_self (y - x)]

theorem wL_le_one {μ a : ℝ} (hμ : 0 ≤ μ) (ha : 0 ≤ a) {s₁ : WithBot ℝ} {s₂ : WithTop ℝ} {x : ℝ} (hx : x ∈ inn a s₁ s₂) : wL μ s₁ x ≤ 1 := by
  induction s₁ using WithBot.recBotCoe with
  | bot => simp
  | coe r => rw [wL_coe, Real.exp_le_one_iff]; have := WithBot.coe_le_coe.1 hx.1; nlinarith

theorem wR_le_one {μ a : ℝ} (hμ : 0 ≤ μ) (ha : 0 ≤ a) {s₁ : WithBot ℝ} {s₂ : WithTop ℝ} {x : ℝ} (hx : x ∈ inn a s₁ s₂) : wR μ s₂ x ≤ 1 := by
  induction s₂ using WithTop.recTopCoe with
  | top => simp
  | coe r => rw [wR_coe, Real.exp_le_one_iff]; have := WithTop.coe_le_coe.1 hx.2; nlinarith

theorem isOpen_cylI (s₁ : WithBot ℝ) (s₂ : WithTop ℝ) : IsOpen (cylI s₁ s₂) := by
  have h1 : IsOpen {x : ℝ | s₁ < (x : WithBot ℝ)} := by
    induction s₁ using WithBot.recBotCoe with
    | bot => rw [show {x : ℝ | (⊥ : WithBot ℝ) < (x : WithBot ℝ)} = univ from eq_univ_of_forall fun x => WithBot.bot_lt_coe x]; exact isOpen_univ
    | coe r => rw [show {x : ℝ | (r : WithBot ℝ) < (x : WithBot ℝ)} = Ioi r from Set.ext fun x => WithBot.coe_lt_coe]; exact isOpen_Ioi
  have h2 : IsOpen {x : ℝ | (x : WithTop ℝ) < s₂} := by
    induction s₂ using WithTop.recTopCoe with
    | top => rw [show {x : ℝ | (x : WithTop ℝ) < (⊤ : WithTop ℝ)} = univ from eq_univ_of_forall fun x => WithTop.coe_lt_top x]; exact isOpen_univ
    | coe r => rw [show {x : ℝ | (x : WithTop ℝ) < (r : WithTop ℝ)} = Iio r from Set.ext fun x => WithTop.coe_lt_coe]; exact isOpen_Iio
  exact h1.inter h2

/-- The points at distance `< a` from a point of `inn a s₁ s₂` belong to the interval. -/
theorem mem_cylI {a : ℝ} {s₁ : WithBot ℝ} {s₂ : WithTop ℝ} {x y : ℝ} (hx : x ∈ inn a s₁ s₂) (hy : |y - x| < a) : y ∈ cylI s₁ s₂ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  exact ⟨hx.1.trans_lt (WithBot.coe_lt_coe.2 (by linarith)), (WithTop.coe_lt_coe.2 (by linarith)).trans_le hx.2⟩

theorem inn_shift {a b : ℝ} {s₁ : WithBot ℝ} {s₂ : WithTop ℝ} {x y : ℝ} (hx : x ∈ inn a s₁ s₂) (hy : |y - x| ≤ a - b) : y ∈ inn b s₁ s₂ := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  exact ⟨hx.1.trans (WithBot.coe_le_coe.2 (by linarith)), (WithTop.coe_le_coe.2 (by linarith)).trans hx.2⟩

/-- **Exhaustion by finite cylinders**, with convergence of the weights. -/
theorem exists_exhaustion {μ : ℝ} (hμ : 0 < μ) (s₁ : WithBot ℝ) (s₂ : WithTop ℝ) : ∃ a b : ℕ → ℝ, (∀ n, Ioo (a n) (b n) ⊆ cylI s₁ s₂) ∧
    ∀ x ∈ inn 2 s₁ s₂, (∀ᶠ n in atTop, x ∈ Icc (a n + 2) (b n - 2)) ∧ Tendsto (fun n => OrbitLoop.dw μ (a n) (b n) x) atTop (𝓝 (wL μ s₁ x + wR μ s₂ x)) := by
  have hexp : ∀ y : ℝ, Tendsto (fun n : ℕ => Real.exp (-(μ * (y + n)))) atTop (𝓝 0) := fun y =>
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_atTop_add_const_left _ y tendsto_natCast_atTop_atTop).const_mul_atTop hμ)
  obtain ⟨a, ha1, ha2⟩ : ∃ a : ℕ → ℝ, (∀ n y, a n < y → s₁ < (y : WithBot ℝ)) ∧ ∀ x : ℝ, s₁ ≤ ((x - 2 : ℝ) : WithBot ℝ) →
      (∀ᶠ n in atTop, a n + 2 ≤ x) ∧ Tendsto (fun n => Real.exp (-(μ * (x - a n)))) atTop (𝓝 (wL μ s₁ x)) := by
    induction s₁ using WithBot.recBotCoe with
    | bot =>
      refine ⟨fun n => -n, fun n y _ => WithBot.bot_lt_coe y, fun x _ => ⟨?_, ?_⟩⟩
      · filter_upwards [eventually_ge_atTop ⌈2 - x⌉₊] with n hn
        have := Nat.ceil_le.1 hn; linarith
      · simpa only [sub_neg_eq_add, wL_bot] using hexp x
    | coe r =>
      refine ⟨fun _ => r, fun n y hy => WithBot.coe_lt_coe.2 hy, fun x hx => ⟨Eventually.of_forall fun _ => ?_, by rw [wL_coe]; exact tendsto_const_nhds⟩⟩
      have := WithBot.coe_le_coe.1 hx; linarith
  obtain ⟨b, hb1, hb2⟩ : ∃ b : ℕ → ℝ, (∀ (n : ℕ) (y : ℝ), y < b n → (y : WithTop ℝ) < s₂) ∧ ∀ x : ℝ, ((x + 2 : ℝ) : WithTop ℝ) ≤ s₂ →
      (∀ᶠ n in atTop, x ≤ b n - 2) ∧ Tendsto (fun n => Real.exp (-(μ * (b n - x)))) atTop (𝓝 (wR μ s₂ x)) := by
    induction s₂ using WithTop.recTopCoe with
    | top =>
      refine ⟨fun n => n, fun n y _ => WithTop.coe_lt_top y, fun x _ => ⟨?_, ?_⟩⟩
      · filter_upwards [eventually_ge_atTop ⌈x + 2⌉₊] with n hn
        have := Nat.ceil_le.1 hn; linarith
      · rw [wR_top]; refine (hexp (-x)).congr fun n => ?_
        congr 3; ring
    | coe r =>
      refine ⟨fun _ => r, fun n y hy => WithTop.coe_lt_coe.2 hy, fun x hx => ⟨Eventually.of_forall fun _ => ?_, by rw [wR_coe]; exact tendsto_const_nhds⟩⟩
      have := WithTop.coe_le_coe.1 hx; linarith
  refine ⟨a, b, fun n y hy => ⟨ha1 n y hy.1, hb1 n y hy.2⟩, fun x hx => ⟨?_, (ha2 x hx.1).2.add (hb2 x hx.2).2⟩⟩
  filter_upwards [(ha2 x hx.1).1, (hb2 x hx.2).1] with n h1 h2 using ⟨h1, h2⟩

namespace OrbitLoop

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {J₀ : ComplexStr E} {S : C(S¹, E →L[ℝ] E)} (Γ : OrbitLoop E F J₀ S)

/-! ## 2. Nearness of the loops -/

/-- **Every loop `w(s, ·)` is `C¹`-near a loop `Z_c(s, ·)`**, `c` depending on `s`. -/
def Near (I : Set ℝ) (w : ℝ × ℝ → F) (ε : ℝ) : Prop :=
  ∀ s ∈ I, ∃ c : ℝ × ℝ, ∀ t, ‖w (s, t) - Γ.Z c (s, t)‖ ≤ ε ∧ ‖fderiv ℝ w (s, t) (0, 1) - deriv Γ.q (t + c.2)‖ ≤ ε

/-- A solution with loops near the given one has bounded derivatives, and it is near some `Z_c` on every window. -/
theorem exists_near_window : ∃ B C : ℝ, 0 < C ∧ ∀ (w : ℝ × ℝ → F) (I : Set ℝ) (ε : ℝ), IsOpen I → 0 < ε → ε ≤ 1 → Γ.IsSol I w → Γ.Near I w ε →
    (∀ x ∈ I ×ˢ (univ : Set ℝ), ‖fderiv ℝ w x‖ ≤ B) ∧ ∀ x, (∀ y, |y - x| ≤ 1 → y ∈ I) → ∃ c, Γ.Win w x c (C * ε) := by
  obtain ⟨CT, hCT, hT⟩ := Γ.exists_taylor
  obtain ⟨Bq, hBq, hdq⟩ := exists_bound_q Γ.smooth_dq.continuous Γ.per_dq
  set A := CT + CT * Bq with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨(|Γ.T| * ‖Γ.e‖ + A) + (Bq + 1), 1 + A, by positivity, fun w I ε hI hε hε1 hw hn => ?_⟩
  have hs : ∀ s ∈ I, ∀ t, ‖fderiv ℝ w (s, t) (1, 0) - Γ.T • Γ.e‖ ≤ A * ε := fun s hs t => by
    obtain ⟨c, hc⟩ := hn s hs
    obtain ⟨h1, h2⟩ := hc t
    set h := w (s, t) - Γ.Z c (s, t) with hh
    obtain ⟨t0, t1, -⟩ := hT (t + c.2) h (h1.trans hε1)
    have e1 := eq_neg_of_add_eq_zero_left (hw.eq (s, t) ⟨hs, mem_univ _⟩)
    have e2 := eq_neg_of_add_eq_zero_left (Γ.hol (t + c.2))
    have e3 : Γ.J (w (s, t)) = Γ.J (Γ.q (t + c.2) + h) := by
      have := Γ.J_Z c (s, t) h
      rwa [hh, add_sub_cancel] at this
    have e4 : fderiv ℝ w (s, t) (1, 0) - Γ.T • Γ.e = -(Γ.J (Γ.q (t + c.2) + h) (fderiv ℝ w (s, t) (0, 1) - deriv Γ.q (t + c.2)) +
        (Γ.J (Γ.q (t + c.2) + h) - Γ.J (Γ.q (t + c.2))) (deriv Γ.q (t + c.2))) := by
      rw [e1, e2, e3, map_sub, sub_apply]; abel
    rw [e4, norm_neg]
    refine (norm_add_le _ _).trans ((add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul t0 h2 (norm_nonneg _) hCT))
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (t1.trans (mul_le_mul_of_nonneg_left h1 hCT)) (hdq _) (norm_nonneg _) (by positivity)))).trans (le_of_eq ?_))
    rw [hA]; ring
  constructor
  · rintro ⟨s, t⟩ ⟨hsI, -⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have b1 : ‖fderiv ℝ w (s, t) (1, 0)‖ ≤ |Γ.T| * ‖Γ.e‖ + A := by
      have h1 := norm_add_le (fderiv ℝ w (s, t) (1, 0) - Γ.T • Γ.e) (Γ.T • Γ.e)
      rw [sub_add_cancel, norm_smul, Real.norm_eq_abs] at h1
      have h2 := hs s hsI t
      have h3 : A * ε ≤ A := mul_le_of_le_one_right hA0 hε1
      linarith
    have b2 : ‖fderiv ℝ w (s, t) (0, 1)‖ ≤ Bq + 1 := by
      obtain ⟨c, hc⟩ := hn s hsI
      have h1 := norm_add_le (fderiv ℝ w (s, t) (0, 1) - deriv Γ.q (t + c.2)) (deriv Γ.q (t + c.2))
      rw [sub_add_cancel] at h1
      linarith [(hc t).2, hdq (t + c.2)]
    conv_lhs => rw [e, map_add, map_smul, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, add_mul]
    refine add_le_add ?_ ?_
    · rw [mul_comm]; exact mul_le_mul b1 (norm_fst_le v) (norm_nonneg _) (by positivity)
    · rw [mul_comm]; exact mul_le_mul b2 (norm_snd_le v) (norm_nonneg _) (by positivity)
  · intro x hx
    obtain ⟨c, hc⟩ := hn x (hx x (by simp))
    refine ⟨c, fun s t hsx => ?_⟩
    have hsub : uIcc x s ⊆ I := fun y hy => hx y ((abs_sub_left_of_mem_uIcc hy).trans hsx)
    have hd : ∀ y ∈ uIcc x s, HasDerivWithinAt (fun y => w (y, t) - Γ.Z c (y, t)) (fderiv ℝ w (y, t) (1, 0) - Γ.T • Γ.e) (uIcc x s) y := fun y hy => by
      have d1 := ((hw.smooth.contDiffAt ((hI.prod isOpen_univ).mem_nhds (show (y, t) ∈ I ×ˢ (univ : Set ℝ) from ⟨hsub hy, mem_univ _⟩))).differentiableAt (by simp)).hasFDerivAt
      have d2 := d1.sub (((Γ.contDiff_Z c).differentiable (by simp)) (y, t)).hasFDerivAt
      have d3 : HasDerivAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ)) y := (hasDerivAt_id y).prodMk (hasDerivAt_const y t)
      have d4 := HasFDerivAt.comp_hasDerivAt (l := fun p => w p - Γ.Z c p) y d2 d3
      refine (d4.congr_deriv ?_).hasDerivWithinAt
      rw [sub_apply, Γ.fderiv_Z]; simp
    have h1 := (convex_uIcc x s).norm_image_sub_le_of_norm_hasDerivWithin_le hd (fun y hy => hs y (hsub hy) t) left_mem_uIcc right_mem_uIcc
    have h2 := (hc t).1
    have h3 := norm_add_le ((w (s, t) - Γ.Z c (s, t)) - (w (x, t) - Γ.Z c (x, t))) (w (x, t) - Γ.Z c (x, t))
    rw [sub_add_cancel] at h3
    rw [Real.norm_eq_abs] at h1
    have h4 : A * ε * |s - x| ≤ A * ε := mul_le_of_le_one_right (by positivity) hsx
    linarith

/-! ## 3. The theorem -/

theorem e_pos : 0 < ‖Γ.e‖ := by
  have := Γ.le_ind 1 0 0
  simp only [abs_one, abs_zero, add_zero, mul_one, one_smul, zero_smul] at this
  exact Γ.ind_pos.trans_le this

/-- The phase can be chosen in `[0, 1]`. -/
theorem Z_fract (c p : ℝ × ℝ) : Γ.Z (c.1, Int.fract c.2) p = Γ.Z c p := by
  have := (show Function.Periodic Γ.q 1 from Γ.per_q).sub_zsmul_eq ⌊c.2⌋ (x := p.2 + c.2)
  rw [zsmul_eq_mul, mul_one] at this
  simp only [Z]
  rw [← this, Int.fract, add_sub_assoc]

theorem continuous_Z_const (p : ℝ × ℝ) : Continuous fun c => Γ.Z c p :=
  ((continuous_const.add continuous_fst).smul continuous_const).add (Γ.smooth_q.continuous.comp (continuous_const.add continuous_snd))

/-- **Decay of the values**, for cylinders of finite or infinite length. -/
theorem exists_decay_zero (hS : IsSymm S) (hs : IsLoopSmooth S) {μ δ : ℝ} (hμ0 : 0 < μ) (hμ : μ < δ) (h0 : ∀ ν ∈ specSet (SFT.Fredholm.asymOp J₀ S), |ν| ≤ δ → ν = 0) :
    ∃ ρ, 0 < ρ ∧ ∃ C, 0 < C ∧ ∀ (w : ℝ × ℝ → F) (s₁ : WithBot ℝ) (s₂ : WithTop ℝ) (ε : ℝ), 0 < ε → ε ≤ ρ → Γ.IsSol (cylI s₁ s₂) w → Γ.Near (cylI s₁ s₂) w ε →
      ∃ c, ∀ x ∈ inn 2 s₁ s₂, ∀ t, ‖w (x, t) - Γ.Z c (x, t)‖ ≤ C * ε * (wL μ s₁ x + wR μ s₂ x) := by
  obtain ⟨B, A, hA, hN⟩ := Γ.exists_near_window
  obtain ⟨ρ, hρ, C, hC, h⟩ := Γ.exists_const hS hs hμ0 hμ h0 B
  refine ⟨min 1 (ρ / A), by positivity, C * A, by positivity, fun w s₁ s₂ ε hε hερ hw hn => ?_⟩
  rcases (inn 2 s₁ s₂).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => absurd (he ▸ hx) (notMem_empty x)⟩
  have hεA : A * ε ≤ ρ := by have := (le_div_iff₀ hA).1 (hερ.trans (min_le_right _ _)); linarith
  obtain ⟨hB, hwin⟩ := hN w _ ε (isOpen_cylI s₁ s₂) hε (hερ.trans (min_le_left _ _)) hw hn
  obtain ⟨a, b, hab, hlim⟩ := exists_exhaustion hμ0 s₁ s₂
  have h1 : ∀ n, ∃ c, ∀ x ∈ Icc (a n + 2) (b n - 2), ∀ t, ‖w (x, t) - Γ.Z c (x, t)‖ ≤ C * (A * ε) * dw μ (a n) (b n) x := fun n =>
    h w (a n) (b n) (A * ε) (by positivity) hεA (hw.mono (hab n)) (fun x hx => hB x ⟨hab n hx.1, hx.2⟩) fun x hx => hwin x fun y hy => hab n (by
      obtain ⟨h1, h2⟩ := abs_le.1 hy
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  choose c hc using h1
  let c' : ℕ → ℝ × ℝ := fun n => ((c n).1, Int.fract (c n).2)
  have hc' : ∀ n, ∀ x ∈ Icc (a n + 2) (b n - 2), ∀ t, ‖w (x, t) - Γ.Z (c' n) (x, t)‖ ≤ C * (A * ε) * dw μ (a n) (b n) x := fun n x hx t => by
    rw [show Γ.Z (c' n) (x, t) = Γ.Z (c n) (x, t) from Γ.Z_fract _ _]; exact hc n x hx t
  -- the constants are bounded
  obtain ⟨Bq, hBq, hq⟩ := exists_bound_q Γ.smooth_q.continuous Γ.per_q
  set R := (C * (A * ε) * (wL μ s₁ x₀ + wR μ s₂ x₀ + 1) + ‖w (x₀, 0)‖ + Bq) / ‖Γ.e‖ + |Γ.T * x₀| with hR
  have hbd : ∀ᶠ n in atTop, c' n ∈ Icc (-R) R ×ˢ Icc (0 : ℝ) 1 := by
    obtain ⟨g1, g2⟩ := hlim x₀ hx₀
    filter_upwards [g1, g2.eventually_le_const (lt_add_one _)] with n h2 h3
    refine ⟨abs_le.1 ?_, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have h4 := (hc' n x₀ h2 0).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have h5 : ‖(Γ.T * x₀ + (c' n).1) • Γ.e‖ ≤ C * (A * ε) * (wL μ s₁ x₀ + wR μ s₂ x₀ + 1) + ‖w (x₀, 0)‖ + Bq := by
      have e : (Γ.T * x₀ + (c' n).1) • Γ.e = -(w (x₀, 0) - Γ.Z (c' n) (x₀, 0)) + w (x₀, 0) - Γ.q (0 + (c' n).2) := by simp only [Z]; abel
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ le_rfl)) (hq _))
      rw [norm_neg]; exact h4
    rw [norm_smul, Real.norm_eq_abs, ← le_div_iff₀ Γ.e_pos] at h5
    have h6 := abs_sub (Γ.T * x₀ + (c' n).1) (Γ.T * x₀)
    rw [add_sub_cancel_left] at h6
    linarith
  obtain ⟨c₀, -, φ, hφ, hφc⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' hbd.frequently
  refine ⟨c₀, fun x hx t => ?_⟩
  obtain ⟨g1, g2⟩ := hlim x hx
  have l1 : Tendsto (fun n => ‖w (x, t) - Γ.Z (c' (φ n)) (x, t)‖) atTop (𝓝 ‖w (x, t) - Γ.Z c₀ (x, t)‖) :=
    (tendsto_const_nhds.sub (((Γ.continuous_Z_const (x, t)).tendsto c₀).comp hφc)).norm
  have l2 : Tendsto (fun n => C * (A * ε) * dw μ (a (φ n)) (b (φ n)) x) atTop (𝓝 (C * (A * ε) * (wL μ s₁ x + wR μ s₂ x))) :=
    (g2.comp hφ.tendsto_atTop).const_mul _
  rw [mul_assoc C A ε]
  refine le_of_tendsto_of_tendsto l1 l2 ?_
  filter_upwards [hφ.tendsto_atTop.eventually g1] with n hn' using hc' _ x hn' t

/-- **Uniform exponential decay of all derivatives.**  The constants do not depend on the length of the cylinder, which may be infinite, and the bound `ρ` for the nearness
does not depend on the order of the derivatives. -/
theorem exists_decay (hS : IsSymm S) (hs : IsLoopSmooth S) {μ δ : ℝ} (hμ0 : 0 < μ) (hμ : μ < δ) (h0 : ∀ ν ∈ specSet (SFT.Fredholm.asymOp J₀ S), |ν| ≤ δ → ν = 0) :
    ∃ ρ, 0 < ρ ∧ ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ (w : ℝ × ℝ → F) (s₁ : WithBot ℝ) (s₂ : WithTop ℝ) (ε : ℝ), 0 < ε → ε ≤ ρ →
      Γ.IsSol (cylI s₁ s₂) w → Γ.Near (cylI s₁ s₂) w ε →
      ∃ c, ∀ (k : ℕ) (p : ℝ × ℝ), p.1 ∈ inn 3 s₁ s₂ → ‖iteratedFDeriv ℝ k (fun x => w x - Γ.Z c x) p‖ ≤ C k * ε * (wL μ s₁ p.1 + wR μ s₂ p.1) := by
  obtain ⟨B, A, hA, hN⟩ := Γ.exists_near_window
  obtain ⟨ρ, hρ, C, hC, h⟩ := Γ.exists_decay_zero hS hs hμ0 hμ h0
  obtain ⟨ρc, hρc, -, -, hcmp⟩ := Γ.exists_compare B
  choose D hD0 hD using hcmp
  set X := Real.exp μ with hX
  have hX0 : 0 < X := Real.exp_pos _
  refine ⟨min 1 (min ρ (ρc / (3 * (C * X)))), by positivity, fun k => D k * (C * X), fun k => mul_nonneg (hD0 k) (by positivity), fun w s₁ s₂ ε hε hερ hw hn => ?_⟩
  obtain ⟨hB, -⟩ := hN w _ ε (isOpen_cylI s₁ s₂) hε (hερ.trans (min_le_left _ _)) hw hn
  obtain ⟨c, hc⟩ := h w s₁ s₂ ε hε (hερ.trans ((min_le_right _ _).trans (min_le_left _ _))) hw hn
  have hε3 : ε * (3 * (C * X)) ≤ ρc := (le_div_iff₀ (by positivity)).1 (hερ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨c, fun k p hp => ?_⟩
  set W := wL μ s₁ p.1 + wR μ s₂ p.1 with hW
  have hW0 : 0 ≤ W := add_nonneg (wL_nonneg _ _ _) (wR_nonneg _ _ _)
  have hW2 : W ≤ 2 := by linarith [wL_le_one hμ0.le (by norm_num) hp, wR_le_one hμ0.le (by norm_num) hp]
  have hsub : ball p.1 (1 / 2) ⊆ cylI s₁ s₂ := fun y hy => mem_cylI hp (by
    have : |y - p.1| < 1 / 2 := by simpa [Real.dist_eq] using hy
    linarith)
  have hval : ∀ s t, |s - p.1| < 1 / 2 → ‖w (s, t) - Γ.Z c (s, t)‖ ≤ C * ε * X * W := fun s t hst => by
    refine (hc s (inn_shift hp (by linarith)) t).trans ?_
    have e1 : Real.exp (μ * |s - p.1|) ≤ X := Real.exp_le_exp.2 (mul_le_of_le_one_right hμ0.le (by linarith))
    have e2 := (wL_le hμ0.le s₁ p.1 s).trans (mul_le_mul_of_nonneg_right e1 (wL_nonneg _ _ _))
    have e3 := (wR_le hμ0.le s₂ p.1 s).trans (mul_le_mul_of_nonneg_right e1 (wR_nonneg _ _ _))
    calc _ ≤ C * ε * (X * W) := mul_le_mul_of_nonneg_left (by rw [hW, mul_add]; exact add_le_add e2 e3) (by positivity)
      _ = _ := by ring
  -- the bound for every number slightly larger than the supremum
  refine le_of_forall_pos_le_add fun η hη => ?_
  set η' := min (C * ε * X) (η / (D k + 1)) with hη'
  have hη'0 : 0 < η' := lt_min (by positivity) (div_pos hη (by linarith [hD0 k]))
  have hle : C * ε * X * W + η' ≤ ρc := by
    have := min_le_left (C * ε * X) (η / (D k + 1))
    have h3 : 0 < C * ε * X := by positivity
    nlinarith
  have h1 := hD k w c p (C * ε * X * W + η') (by positivity) hle (hw.mono hsub) (fun x hx => hB x ⟨hsub hx.1, hx.2⟩) fun s t hst =>
    (hval s t hst).trans (le_add_of_nonneg_right hη'0.le)
  refine h1.trans ?_
  have h2 : D k * η' ≤ η := by
    have h3 := (le_div_iff₀ (by linarith [hD0 k])).1 (min_le_right (C * ε * X) (η / (D k + 1)))
    nlinarith
  calc _ = D k * (C * X) * ε * W + D k * η' := by ring
    _ ≤ _ := by linarith

end OrbitLoop

end SFT
